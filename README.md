# Introducing my creation: [NewfoundJSON](https://github.com/wlad-svennik/NewfoundJSON)

Summary of NewfoundJSON: New Foundations (Quine) and JSON had a baby.

The idea is that it's got a **pico-type system** (a concept I've invented for your edification).
Type checking for the integer levels takes $O(N)$ time—literally a single left-to-right pass.

The "high" variables have got `$` signs before them. The others are "global" (capitalised) or "low" (lowercase without `$`).

As you scan left-to-right:

- When you see `{`, the "type" (which is an integer only!) decrements.
- When you see `}`, the "type" increments.
- When you see `<`, the "type" increments.
- When you see `>`, the "type" decrements.

The cardinal rule is that, given a `$high` variable, **every occurrence of it must be at the same "type" level** (an integer!).

- `{"key": expr}` is ordinary JSON when `expr` is a JSON value.
- `{x: expr}` is a "low" lambda (only accepts pure, closure-free JSON).
- `{$x: expr}` is a `$high` lambda (accepts anything, including other lambdas, subject to the level rule).
- `<f> x` means apply `f` to `x`, where `f` can be either a JSON object (key lookup) or a lambda.

You can also define global variables in an acyclic sequence at the top level.

The low variables are inspired by the strongly Cantorian sets in New Foundations (flat pure JSON, exempt from the level rule). The `$high` ones are the general (not necessarily Cantorian) objects.

And every global definition is **level-polymorphic**—in the spirit of Quine's *typical ambiguity*—meaning you can drop it into any integer level and its internal levels shift uniformly to fit.

Try these three examples one line at a time.

```text
{$x: <$x> $x}                           -- REJECTED: $x bound at -1, used at 0 inside <...>
{$f: {$x: <$f> (<$f> $x)}}              -- ACCEPTED: $f always at -1, $x always at -2 (Church 2)
<{p: {"host": "api", "port": p}}> 8080  -- ACCEPTED: low var p ignores level shifts => {"host": "api", "port": 8080}
```

## Who is Ada’s manager’s manager?

You can apply a JSON object just like a function. So what happens if
you give an ordinary JSON object to the Church numeral two?

```text
TWICE = {$f: {$x: <$f> (<$f> $x)}};

MANAGER = {
  "Ada": "Grace",
  "Grace": "Edsger",
  "Edsger": "Alan",
  "Alan": "Emmy"
};

<<TWICE> MANAGER> "Ada"
```

You get `"Edsger"`. The first lookup takes you from Ada to Grace and
the second from Grace to Edsger.

Now replace just the last line with

```text
<<<TWICE> TWICE> MANAGER> "Ada"
```

You get `"Emmy"`. Applying `TWICE` to itself gives you four lookups.
The two occurrences of the global `TWICE` sit at different levels, which
is allowed by [level polymorphism](#in-what-sense-are-globals-polymorphic).

## Quick start

The [interpreter](NewfoundJSON.py) uses only the Python standard library. Run these commands from the directory containing `NewfoundJSON.py` with Python 3.10 or later.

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
rejects non-finite numbers. A program consists of optional definitions such as
`PORT = 8080;` followed by one expression. A double hyphen starts a line
comment outside a string.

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

Start at level zero. Ignore brackets inside strings and comments.
All tokens apart from the four brackets above leave the level alone.

Try it on `APPLY`. This program returns `42`.

```text
APPLY = {$f: {$x: <$f> $x}};
INC = {n: n + 1};
<<APPLY> INC> 41
```

The two opening braces bind `$f` at −1 and `$x` at −2. In `<$f> $x`, the
`<` takes you back up to −1 just in time for `$f`. The `>` takes you down
to −2 again for `$x`.

A low variable can occur at any level in its scope. For instance,
`{x: {"copy": x}}` works even though the second brace takes you down a
level. Try `{$x: {"copy": $x}}` and you’ll get a stratification error.

### In what sense are globals polymorphic?

You can define globals in sequence at the top of a program, each using
any of the ones before it.

Here’s the bit I like. Can you apply a function to itself? Try
`{$x: <$x> $x}` and the checker objects. The two uses of `$x` in the body
are at levels 0 and −1.

Now give the identity function a global name and apply it to itself.

```text
ID = {$x: $x};
<ID> ID
```

This returns `{$x: $x}`. In `<ID> ID`, the first `ID` occurs at level 1
and the second at level 0. Why is that all right? A global definition has
no free local variables. Add the same integer to all its levels and
every equality of levels still holds. Each occurrence of `ID` can therefore
start at its own level. That’s what I mean by **polymorphic in its level**.

### What takes linear time?

For an input of length $N$, inferring and checking the integer levels
takes $O(N)$ expected time. The checker keeps a stack of binding levels for
each name, with expected constant-time dictionary lookups. Purity checking
is a separate pass, and evaluation can take much longer.

If you read the code, you’ll see that the interpreter tracks `depth`,
the negative of the level used here. Its error message for
`{$x: <$x> $x}` says `bound at 1, used at 0`. In my convention those
numbers are −1 and 0. Either way, they’re unequal.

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
