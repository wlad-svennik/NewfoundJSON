"""Instrument native/Engine.lean without altering its branches or recursive calls."""
from pathlib import Path
import sys
src = Path(sys.argv[1]).read_text()
src = src[src.index('abbrev Result'):src.index('/-- The cache')]
# Reuse Native.Frame, its termination proof, and the non-recursive helpers.
src = src[:src.index('/-- Recognise')] + src[src.index('/-- Both ordinary'):]
src = src[:src.index('structure Frame')] + src[src.index('def evaluate'):]
src = src.replace('deriving instance DecidableEq for K','')
src = src.replace('Except String', 'Count').replace('throw "', 'Count.error "')
# Calls to scalarEval still return Except. All terminals in Engine are
# .ok or .error. Each bind concatenates the child traces, retaining failures.
old = '  step frm.term (fun c h => evaluate ⟨c,frm.ok.inv h⟩)'
assert src.count(old) == 1
src = src.replace(old, '  Count.add [frm.term] ('+old.strip()+')')
# Join can emit a token wider than every operand. Account for each emitted
# byte in the general token-width lemma, even for uncertified programs.
# No successful depth certificate currently admits the Join primitive.
joined = '.ok ⟨.lit "str" s,.join h⟩'
assert src.count(joined) == 1
src = src.replace(joined, 'Count.add (List.replicate s.utf8ByteSize .nil) (' + joined + ')')
# Also account for the evaluated operands of every strict dispatch.
dispatch = 'dispatch g u (fun c hc => go c (.eager h hu hc))'
assert src.count(dispatch) == 1
src = src.replace(dispatch, 'Count.add [.ap g u] (' + dispatch + ')')
print("""import Main
namespace Clock
open Bridge NewfoundJSON NewfoundJSON.Language
open Native (Frame arrayLoop asArray asFields asTable)

inductive Count (α : Type) where
  | done (ticks : List E) (v : α)
  | fail (ticks : List E) (e : String)

namespace Count
variable {α β : Type}

def ok (a : α) : Count α := .done [] a
def error (s : String) : Count α := .fail [] s

def add (k : List E) : Count α → Count α
  | .done n v => .done (k++n) v
  | .fail n e => .fail (k++n) e

def seq (x : Count α) (f : α → Count β) : Count β :=
  match x with
  | .fail n e => .fail n e
  | .done n a => add n (f a)

instance : Monad Count where
  pure := ok
  bind := seq

def erase : Count α → Except String α
  | .done _ v => .ok v
  | .fail _ s => .error s
end Count
""")
print(src)
print('end Clock')
# Count the same evaluator entries when the cache driver is used.
driver = Path(sys.argv[1]).read_text()
driver = driver[driver.index('def execute '):driver.index('/-- Soundness of the *executable*')]
driver = driver.replace('Except String','Count').replace('| .ok v => .ok v.val',
    '| .done n v => .done n v.val').replace('| .error msg => .error msg',
    '| .fail n msg => .fail n msg')
print("""namespace Clock
open Bridge NewfoundJSON NewfoundJSON.Language
open Native (Exec save accessible cache)""")
print(driver)
print("end Clock")
