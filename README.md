# [NewfoundJSON](https://github.com/wlad-svennik/NewfoundJSON)

A functional extension of JSON with a Quine *New Foundations*–inspired stratification checker.

## Objects as functions

JSON objects are callable. `<MANAGER> "Ada"` looks up Ada’s manager.
To look up her manager’s manager, write `<MANAGER> <MANAGER> "Ada"`.

**Prefix application associates to the right.** `<f> <g> x` means `<f> (<g> x)`.
To apply `f` to `g` first and then apply the result to `x`, write `<<f> g> x`.

The Church numeral `TWICE` expresses the same two lookups by taking
`MANAGER` as an argument. Applying `TWICE` to itself gives four lookups.

```text
TWICE = {$f: {$x: <$f> <$f> $x}};

MANAGER = {
  "Ada": "Grace",
  "Grace": "Edsger",
  "Edsger": "Alan",
  "Alan": "Emmy"
};

[
  <MANAGER> <MANAGER> "Ada",      -- "Edsger"
  <<TWICE> MANAGER> "Ada",        -- "Edsger"
  <<<TWICE> TWICE> MANAGER> "Ada" -- "Emmy"
]
```

Starting from `"Grace"` in the last expression fails on the fourth lookup with `missing JSON key 'Emmy'`. Adding a fallback `x: x` returns unmatched keys unchanged (including typos).

```text
TWICE = {$f: {$x: <$f> <$f> $x}};
MANAGER = {
  "Ada": "Grace",
  "Grace": "Edsger",
  "Edsger": "Alan",
  "Alan": "Emmy",
  x: x
};

<<<<TWICE> TWICE> TWICE> MANAGER> "Ada" -- "Emmy" (2^4 = 16 lookups)
```

### Why `TWICE` accepts itself

```text
TWICE = {$f: {$x: <$f> <$f> $x}};
<<<TWICE> TWICE> {n: n+1}> 0  -- 4
```

Trying the same thing with `{$t: <<$t> $t> {n: n+1}}` produces a stratification clash.
Each use of a global (`TWICE`) can start at its own level. Both uses of a local (`$t`) must share one level, which fails when one sits inside an extra `<...>`. See [level polymorphism](#level-polymorphism).

## The pico-type system

NewfoundJSON enforces an integer-level **pico-type system** in a single $O(N)$ left-to-right pass.

Variables are **high** (`$x`), **global** (`UPPER`), or **low** (`x`). Scanning left-to-right (ignoring strings and comments):

- `{` decrements the level; `}` increments it.
- `<` increments the level; `>` decrements it.

**Rule:** Every occurrence of a `$high` variable must sit at the same integer level.

- `{"key": expr}` — standard JSON (when `expr` is a JSON value).
- `{x: expr}` — low lambda (accepts only pure, closure-free JSON; analogous to strongly Cantorian sets in NF, exempt from the level rule).
- `{$x: expr}` — `$high` lambda (accepts any value, including lambdas, subject to the level rule).
- `<f> x` — applies `f` (a lambda or JSON object) to `x`.

Top-level globals are defined in an acyclic sequence and are **level-polymorphic** (in the spirit of Quine’s *typical ambiguity*): their internal levels shift uniformly to fit any call site.

Try each line separately.

```text
{$x: <$x> $x}                           -- REJECTED: $x bound at -1, used at 0
{$f: {$x: <$f> <$f> $x}}                -- ACCEPTED: $f at -1, $x at -2 (Church 2)
<{p: {"host": "api", "port": p}}> 8080  -- ACCEPTED: low var p ignores level shifts
```

## Quick start

Requires Python 3.10+ (standard library only). From the directory containing [NewfoundJSON.py](NewfoundJSON.py):

```bash
python3 NewfoundJSON.py -e '<{p: {"host": "localhost", "port": p}}> 8080' --pretty
python3 NewfoundJSON.py --sandbox --check-only examples/overlay.sj
python3 NewfoundJSON.py --sandbox --pretty examples/overlay.sj
python3 NewfoundJSON.py --self-test
python3 -m unittest discover -s tests
```

The first command outputs:

```json
{
  "host": "localhost",
  "port": 8080
}
```

Pass a file, `-e`, or stdin. Standard JSON is valid (subject to Python’s nesting/numeric limits; non-finite numbers are rejected). Programs consist of optional definitions (`PORT = 8080;`) followed by one expression. `--` starts a line comment outside strings.

## Functions and lookups

| Expression | Result | Operation |
| --- | --- | --- |
| `<{x: x + 1}> 4` | `5` | Function application |
| `<{"prod": 443, env: 8080}> "dev"` | `8080` | Object lookup with fallback |
| `<{[x,y]: x - y}> [5,2]` | `3` | Pair destructuring |
| `<<Map> {x: x * x}> [2,3]` | `[4,9]` | Map over array |
| `{"a":1} <Merge> {"a":2}` | `{"a":2}` | Recursive right-biased merge |
| `<If> [true, 7, 1/0]` | `7` | Lazy conditional |

`a <f> b` desugars to `<f> [a,b]`. Precedence (lowest to highest): `<Or>`, `<And>`, comparisons (`==`, `!=`, `<LT>`, `<GT>`, `<LE>`, `<GE>`), `+`/`-`, `*`/`/`, other infix calls, prefix calls and unary `-`. Negate booleans with `<Not> x`. `And` and `Or` short-circuit.

`==` and `!=` ignore object key order (recursively) and use the last value for duplicate keys. Arrays are ordered; booleans and numbers are distinct.

```text
[
  {"a":1,"b":2} == {"b":2,"a":1},  -- true
  [1,2] == [2,1],                  -- false
  [true] == [1]                    -- false
]
```

## Stratification

Stratification starts at level `0`; only `{`, `}`, `<`, and `>` change it.

```text
APPLY = {$f: {$x: <$f> $x}};
INC = {n: n + 1};
<<APPLY> INC> 41 -- 42
```

Here `$f` is bound at `−1` and `$x` at `−2`. In `<$f> $x`, `<` raises the level to `−1` for `$f`, and `>` returns it to `−2` for `$x`. Low variables ignore level shifts: `{x: {"copy": x}}` is valid, while `{$x: {"copy": $x}}` is rejected.

### Level polymorphism

Self-application fails for locals (`{$x: <$x> $x}` uses `$x` at `0` and `−1`) but works for globals:

```text
ID = {$x: $x};
<ID> ID -- {$x: $x}
```

In `<ID> ID`, the first `ID` is at level `1` and the second at `0`. Because globals have no free locals, adding a constant to all internal levels preserves every equality, allowing each occurrence to start at its own level.

### Complexity and sign convention

Level checking runs in $O(N)$ expected time using a per-name stack of binding levels (purity checking is a separate pass; evaluation can take much longer). Internally, the interpreter tracks `depth = -level`, so its error for `{$x: <$x> $x}` reports `bound at 1, used at 0` rather than `−1` and `0`.

## Configuration example

[examples/overlay.sj](examples/overlay.sj) merges service defaults, per-service overrides, and an environment overlay, then maps `RENDER` over each service. Both production services use TLS on port 443; `gateway` gets a rate limit of `5000` and `canary-worker` gets `250`.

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

- **`--check-only`**: Parses and verifies scope, stratification, and purity without evaluating, printing `OK` on success. Runtime errors (division by zero, missing keys, calling non-functions like `<3> 4`) still raise `EvalErr` (stderr, exit 1).
- **Functions & laziness**: Programs can return functions (e.g., `{x: x+1}`). Unchosen `If` branches are not evaluated (`<If> [true, 42, <3> 4]` → `42`).
- **Static purity check**: Tracks one bit per expression and checks both `If` branches. Objects with fallbacks contain a function and are not plain data. The check is conservative—`<{n: n+1}> (<{$x:$x}> 42)` is rejected even though the inner call returns a number—while indirect calls can defer failure to runtime (`<<{$f: {z: <$f> {y:y}}}> {x:x}> null` passes static checks, then fails when low binder `x` receives a function).
- **`--sandbox`**: Disallows `$` variables and enforces the defaults below. In Python, pass a fresh `Budget` to `run` per program to customize limits.

| Resource | Default | Python field | CLI override |
| --- | ---: | --- | --- |
| Tokens | 2,000 | `max_tokens` | |
| Delimiter nesting | 64 | `max_nesting` | |
| Evaluation steps | 5,000 | `max_steps` | `--max-steps` |
| Counted allocations in nodes | 20,000 | `max_alloc_nodes` | |
| Output nodes | 2,000 | `max_output_nodes` | `--max-output` |
| Evaluation depth | 128 | `max_eval_depth` | |
| Integer bits | 128 | `max_int_bits` | |

Repeatedly applying `{x: [x,x]}` doubles leaves per step even without `$` variables. These limits bound that growth, but do not cap input bytes, string length, total memory, or wall-clock time—use OS-level process limits for untrusted input. No strong normalization proof is claimed for the full language.

## License and credit

Copyright © 2026 R. Gutin. Distributed under the [BSD 3-Clause License](LICENSE). Voluntary attribution to [NewfoundJSON by R. Gutin](https://github.com/wlad-svennik/NewfoundJSON) is appreciated in projects or publications.
