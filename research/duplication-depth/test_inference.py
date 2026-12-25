"""Regression tests for notification order and sparse object dependencies."""
from itertools import product
import unittest

from depth import Analysis, Tag, scalar
from export import parse
from compare_inference import sparse


class InferenceTests(unittest.TestCase):
    def test_pairs_delivered_once(self):
        a = Analysis(parse("0"), 3)
        a.emit(("left",), scalar(0))
        a.emit(("right",), scalar(1))
        found = []
        a.pairs(("left",), ("right",), lambda x, y: found.append((x, y)))
        a.emit(("right",), scalar(1))
        a.emit(("left",), scalar(2))
        a.emit(("right",), scalar(3))
        a.run()
        self.assertCountEqual(found, product([scalar(0), scalar(2)], [scalar(1), scalar(3)]))

    def test_same_port_and_reentrant_delivery(self):
        a = Analysis(parse("0"), 1)
        port = ("test",)
        found = []

        def record(x, y):
            found.append((x, y))
            a.emit(port, scalar(1))

        a.pairs(port, port, record)
        a.emit(port, scalar(0))
        a.run()
        self.assertCountEqual(found, product([scalar(0), scalar(1)], repeat=2))

    def test_old_and_new_fields(self):
        a = Analysis(parse("0"), 3)
        obj = Tag("O", 1, ())
        a.emit((obj, "k"), scalar(0))
        seen = []
        a.fields(obj, seen.append)
        a.emit((obj, "k"), scalar(1))
        a.emit((obj, "late"), scalar(1))
        a.emit((obj, None), scalar(2))
        a.emit((obj, "k"), scalar(1))
        a.run()
        self.assertCountEqual(seen, [("k", scalar(0)), ("k", scalar(1)),
                                     ("late", scalar(1)), (None, scalar(2))])

    def test_copy_and_lookup_follow_late_merge(self):
        a = Analysis(parse("0"), 3)
        left, right = Tag("O", 1, ()), Tag("O", 2, ())
        copy = a.copy(left, 1)
        answer = a.call(copy, scalar(0))
        a.merge(left, right)
        a.emit((right, "added"), scalar(1))
        a.emit((right, None), scalar(0))
        a.run()
        self.assertEqual(a.facts[copy, "added"], {scalar(2)})
        self.assertEqual(a.facts[copy, None], {scalar(1)})
        self.assertEqual(a.facts[answer], {scalar(2)})
        self.assertIn(("call", scalar(1), scalar(0)), a.done)

    def test_disjoint_keys(self):
        n = 64
        a = Analysis(parse(sparse(n)), 0)
        self.assertEqual(a.run(), 0)
        self.assertEqual(sum(map(len, a.field_readers.values())), n)
        self.assertFalse(any(isinstance(p[0], Tag) and p[0].kind == "O" for p in a.readers))
        self.assertEqual(len(a.keys), n)
