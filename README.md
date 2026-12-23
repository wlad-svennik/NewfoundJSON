# NewfoundJSON

NewfoundJSON extends JSON with functions, object lookups and configuration
overlays. The interpreter is a [single Python file](NewfoundJSON.py) and uses
only the standard library. Its rules for higher-order functions draw on
Quine’s New Foundations (NF) and the Axiom of Counting (AxCount).

## Quick start

Run these commands from the directory containing `NewfoundJSON.py` with Python 3.10 or later.

```bash
python3 NewfoundJSON.py -e '<{p: {"host": "localhost", "port": p}}> 8080' --pretty
python3 NewfoundJSON.py --sandbox --check-only examples/overlay.sj
python3 NewfoundJSON.py --sandbox --pretty examples/overlay.sj
python3 NewfoundJSON.py --self-test
python3 -m unittest discover -s tests
```

The first command binds `p` to `8080` and prints the resulting object.

```json
{
  "host": "localhost",
  "port": 8080
}
```

Supply a file, use `-e`, or pipe a program to standard input. Ordinary JSON
works directly, subject to Python’s nesting and numeric limits. The interpreter
rejects non-finite numbers. A program can also begin with definitions such as
`PORT = 8080;` followed by one final expression. Each definition can refer
to earlier definitions and built-ins. A double hyphen starts a line comment
outside a string.

## Functions and lookups

| Expression | Result | Operation |
| --- | --- | --- |
| `<{x: x + 1}> 4` | `5` | Apply a function |
| `<{"prod": 443, env: 8080}> "dev"` | `8080` | Use a fallback for a missing key |
| `<{[x,y]: x - y}> [5,2]` | `3` | Bind the elements of a pair |
| `<<Map> {x: x * x}> [2,3]` | `[4,9]` | Apply a function to each element |
| `{"a":1} <Merge> {"a":2}` | `{"a":2}` | Merge objects recursively, giving the right side priority |
| `<If> [true, 7, 1/0]` | `7` | Evaluate only the selected branch |

The infix form `a <f> b` abbreviates `<f> [a,b]`. From lowest to highest
precedence, the operators are `<Or>`, `<And>`, comparisons (`==`, `!=`, `<LT>`,
`<GT>`, `<LE>`, `<GE>`), addition and subtraction, multiplication and division,
other infix calls, then prefix calls and unary minus. Use `<Not> x` to negate
a Boolean. Both `And` and `Or` short-circuit.

## Stratification

The following program evaluates to `42`. The outer function receives a
function as its argument. The inner function applies it to a value.

```text
APPLY = {$f: {$x: <$f> $x}};
INC = {n: n + 1};
<<APPLY> INC> 41
```

Inside `APPLY`, the first opening brace binds `$f` at depth 1. The next
brace binds `$x` at depth 2. In `<$f> $x`, the angle brackets bring the
depth back to 1 for the use of `$f`, then restore it to 2 for `$x`.
In contrast, `{$x: <$x> $x}` uses the same variable at two depths and fails
the check.

| Name | Values | Rule |
| --- | --- | --- |
| `x`, `cfg` | Pure JSON data (the Cantorian part) | May occur at any depth within scope |
| `$f`, `$x` | Any value, including a function | Every use must match its binding depth |
| `BASE`, `If` | Top-level definition or built-in | Independent of local depth |

Only braces and angle brackets change depth. The stratification pass scans
the tokens once and keeps a stack of binding depths per name. With expected
constant-time dictionary operations this pass takes linear time in the input
size. Evaluation can take much longer.

## A configuration for two services

[The runnable example](examples/overlay.sj) starts from service defaults,
applies service-specific settings, then applies the environment overlay.
`Map` calls `RENDER` once per service. Both production services use TLS on
port 443. The gateway receives a rate limit of 5000 and the canary worker
receives 250.

```text
BASE_SVC = {
  "replicas": 1,
  "net": {"host": "0.0.0.0", "port": 8080, "tls": false},
  "features": {"canary": false, "rate_limit": 100}
};

ENV_OVERLAY = {
  "prod":    {"replicas": 6, "net": {"port": 443, "tls": true}},
  "staging": {"replicas": 2, "net": {"port": 8443, "tls": true}},
  env:       {"replicas": 1}
};

SERVICES = [
  {"name": "gateway"},
  {"name": "canary-worker", "features": {"canary": true}}
];

RENDER = {[env, svc]:
  <{m:
    m <Merge> {
      "env": env,
      "secure": <<m> "net"> "tls"
                <And> (<<m> "net"> "port" == 443 <Or> <<m> "net"> "port" == 8443),
      "features": {
        "rate_limit": <If> [
          env == "prod" <And> <Not> (<<m> "features"> "canary"),
          5000,
          250
        ]
      }
    }
  }> (BASE_SVC <Merge> svc <Merge> (<ENV_OVERLAY> env))
};

<<Map> {s: <RENDER> ["prod", s]}> SERVICES
```

## Checks and limits

`--check-only` parses the whole program and checks scope, stratification
and purity without evaluating definitions or the final expression. It prints
`OK` on success. Division by zero and missing keys can still fail at runtime.

The static purity check records one bit per expression. It checks both
branches of `If`, even when one is unreachable. Objects with a fallback
contain a function and cannot be passed as plain data. The checker is
conservative, so `<{n: n+1}> (<{$x: $x}> 42)` fails even though the inner
identity would return a number. Conversely, an indirect call can hide the
callee until runtime. For example, `<<{$f: {z: <$f> {y:y}}}> {x:x}> null`
passes the static checks, then fails when the plain binder `x` receives a
function.

`--sandbox` forbids `$` variables and enables the following limits. To set
individual limits in Python, pass a fresh `Budget` to `run` for each program.

| Resource | Default | Python field | CLI override |
| --- | ---: | --- | --- |
| Tokens | 2,000 | `max_tokens` | |
| Delimiter nesting | 64 | `max_nesting` | |
| Evaluation steps | 5,000 | `max_steps` | `--max-steps` |
| Counted allocations in nodes | 20,000 | `max_alloc_nodes` | |
| Output nodes | 2,000 | `max_output_nodes` | `--max-output` |
| Evaluation depth | 128 | `max_eval_depth` | |
| Integer bits | 128 | `max_int_bits` | |

Repeatedly applying `{x: [x,x]}` doubles the number of leaves each time,
even without higher-order variables. The limits constrain this growth.
They do not cap input bytes, string length, total memory or elapsed time.
Use separate process limits for untrusted input. This implementation makes
no claim of a strong normalization proof for the full language.

## License and credit

Copyright © 2026 R. Gutin. NewfoundJSON is distributed under the
[BSD 3-Clause License](LICENSE).

If you use NewfoundJSON in a project or publication, a credit to
[NewfoundJSON by R. Gutin](https://github.com/wlad-svennik/NewfoundJSON)
is appreciated. This request is voluntary. The license sets out the notices
required when redistributing the software.
