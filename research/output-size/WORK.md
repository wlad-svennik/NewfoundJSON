# Execution costs for all fourteen transformations

Each bound comes from the transformation and its schema alone. The two measured columns use the same certified evaluator, with the example input and a larger test input. All three columns use [work units](README.md#execution-cost). The final column asks whether any tested input attained the bound.

| Transformation | Sample | Stress test | Proved upper bound | Attained |
|---|---:|---:|---:|:---:|
| [01-orders](examples/01-orders/transform.nfj) | 200 | 1,231,234 | 3,285,783 | — |
| [02-payments](examples/02-payments/transform.nfj) | 163 | 2,431 | 6,289 | — |
| [03-alerts](examples/03-alerts/transform.nfj) | 92 | 92 | 92 | Yes |
| [04-stock](examples/04-stock/transform.nfj) | 305 | 271,587 | 271,587 | Yes |
| [05-shipments](examples/05-shipments/transform.nfj) | 424 | 51,232 | 51,232 | Yes |
| [06-consent](examples/06-consent/transform.nfj) | 55 | 12,048 | 32,060 | — |
| [07-sensors](examples/07-sensors/transform.nfj) | 283 | 17,113 | 17,113 | Yes |
| [08-tickets](examples/08-tickets/transform.nfj) | 94 | 94 | 94 | Yes |
| [09-accounts](examples/09-accounts/transform.nfj) | 126 | 126 | 126 | Yes |
| [10-returns](examples/10-returns/transform.nfj) | 310 | 4,747 | 5,122 | — |
| [11-line-totals](examples/11-line-totals/transform.nfj) | 360 | 18,610 | 18,710 | — |
| [12-region-routing](examples/12-region-routing/transform.nfj) | 129 | 330 | 330 | Yes |
| [13-service-overlay](examples/13-service-overlay/transform.nfj) | 1,765 | 2,305 | 2,305 | Yes |
| [14-tenant-gateway](examples/14-tenant-gateway/transform.nfj) | 545 | 550 | 550 | Yes |

## Moving a lookup out of a loop

In [stock](examples/04-stock/transform.nfj), each callback contains a reference to the entire input, including all stock rows. Substitution and evaluation revisit that value. With a cap of n rows the inferred formula simplifies to `18n² + 103n + 27`. The [alternative](examples/04-stock/cached.nfj) binds the warehouse once before the loop. Its formula is `95n + 39`.

At 120 rows the measured charges reach the respective bounds of 271,587 and 11,439. A 12,000-unit quota admits the second version. Their output bytes match on both test inputs. This comparison measures work units only.

## Inputs and precision

The [generator](work_demo.py) fills bounded arrays and uses long scalar fields. Orders, payments and consent use opaque objects with many small entries. Their schemas cap encoded bytes, so the checker allows more nodes than these examples contain. Returns combines a worst-case comparison with the more expensive branch even though those costs can occur on different inputs. Routing and the gateway exercise missing keys with fallbacks.

## Reproduce

```bash
python3 work_demo.py --compare-native
```

### 01-orders

[Program](examples/01-orders/transform.nfj) · [Schema](examples/01-orders/schema.json) · [Input](examples/01-orders/input.json)

The inferred work formula is

```text
((6 * INPUT.order.bytes) + (4 * (INPUT.items.maxItems * ((2 * INPUT.items[].bytes) + 2))) + (INPUT.items.maxItems * ((6 * INPUT.items[].bytes) + (4 * INPUT.order.bytes) + 20)) + 39)
INPUT.order.bytes = 1,024
INPUT.items.maxItems = 100
INPUT.items[].bytes = 2,048
```

```bash
d=examples/01-orders
python3 size.py "$d/transform.nfj" "$d/schema.json" --work-limit 3285783 --input "$d/input.json"
```

### 02-payments

[Program](examples/02-payments/transform.nfj) · [Schema](examples/02-payments/schema.json) · [Input](examples/02-payments/input.json)

The inferred work formula is

```text
((12 * INPUT.data.payment.billing.bytes) + 145)
INPUT.data.payment.billing.bytes = 512
```

```bash
d=examples/02-payments
python3 size.py "$d/transform.nfj" "$d/schema.json" --work-limit 6289 --input "$d/input.json"
```

### 03-alerts

[Program](examples/03-alerts/transform.nfj) · [Schema](examples/03-alerts/schema.json) · [Input](examples/03-alerts/input.json)

The inferred work formula is

```text
92
```

```bash
d=examples/03-alerts
python3 size.py "$d/transform.nfj" "$d/schema.json" --work-limit 92 --input "$d/input.json"
```

### 04-stock

[Program](examples/04-stock/transform.nfj) · [Schema](examples/04-stock/schema.json) · [Input](examples/04-stock/input.json)

The inferred work formula is

```text
((18 * INPUT.stock.maxItems) + (INPUT.stock.maxItems * ((18 * INPUT.stock.maxItems) + 85)) + 27)
INPUT.stock.maxItems = 120
```

```bash
d=examples/04-stock
python3 size.py "$d/transform.nfj" "$d/schema.json" --work-limit 271587 --input "$d/input.json"
```

### 05-shipments

[Program](examples/05-shipments/transform.nfj) · [Schema](examples/05-shipments/schema.json) · [Input](examples/05-shipments/input.json)

The inferred work formula is

```text
((2 * (INPUT.maxItems * ((5 * INPUT[].parcels.maxItems) + 9))) + (INPUT.maxItems * ((20 * INPUT[].parcels.maxItems) + (INPUT[].parcels.maxItems * ((10 * INPUT[].parcels.maxItems) + 55)) + 83)) + 12)
INPUT.maxItems = 20
INPUT[].parcels.maxItems = 12
```

```bash
d=examples/05-shipments
python3 size.py "$d/transform.nfj" "$d/schema.json" --work-limit 51232 --input "$d/input.json"
```

### 06-consent

[Program](examples/06-consent/transform.nfj) · [Schema](examples/06-consent/schema.json) · [Input](examples/06-consent/input.json)

The inferred work formula is

```text
((6 * INPUT.profile.bytes) + max(((2 * INPUT.profile.bytes) + 15), 1) + 45)
INPUT.profile.bytes = 4,000
```

```bash
d=examples/06-consent
python3 size.py "$d/transform.nfj" "$d/schema.json" --work-limit 32060 --input "$d/input.json"
```

### 07-sensors

[Program](examples/07-sensors/transform.nfj) · [Schema](examples/07-sensors/schema.json) · [Input](examples/07-sensors/input.json)

The inferred work formula is

```text
((85 * INPUT.inside.maxItems) + (85 * INPUT.outside.maxItems) + 113)
INPUT.inside.maxItems = 100
INPUT.outside.maxItems = 100
```

```bash
d=examples/07-sensors
python3 size.py "$d/transform.nfj" "$d/schema.json" --work-limit 17113 --input "$d/input.json"
```

### 08-tickets

[Program](examples/08-tickets/transform.nfj) · [Schema](examples/08-tickets/schema.json) · [Input](examples/08-tickets/input.json)

The inferred work formula is

```text
94
```

```bash
d=examples/08-tickets
python3 size.py "$d/transform.nfj" "$d/schema.json" --work-limit 94 --input "$d/input.json"
```

### 09-accounts

[Program](examples/09-accounts/transform.nfj) · [Schema](examples/09-accounts/schema.json) · [Input](examples/09-accounts/input.json)

The inferred work formula is

```text
126
```

```bash
d=examples/09-accounts
python3 size.py "$d/transform.nfj" "$d/schema.json" --work-limit 126 --input "$d/input.json"
```

### 10-returns

[Program](examples/10-returns/transform.nfj) · [Schema](examples/10-returns/schema.json) · [Input](examples/10-returns/input.json)

The inferred work formula is

```text
((18 * INPUT.returns.maxItems) + (INPUT.returns.maxItems * (INPUT.returns[].reason.bytes + 126)) + 22)
INPUT.returns.maxItems = 25
INPUT.returns[].reason.bytes = 60
```

```bash
d=examples/10-returns
python3 size.py "$d/transform.nfj" "$d/schema.json" --work-limit 5122 --input "$d/input.json"
```

### 11-line-totals

[Program](examples/11-line-totals/transform.nfj) · [Schema](examples/11-line-totals/schema.json) · [Input](examples/11-line-totals/input.json)

The inferred work formula is

```text
((22 * INPUT.maxItems) + (INPUT.maxItems * (INPUT[].units.bytes + INPUT[].unitCents.bytes + max(1, INPUT[].units.bytes) + max(1, INPUT[].unitCents.bytes) + INPUT[].discountCents.bytes + 143)) + 10)
INPUT.maxItems = 100
INPUT[].units.bytes = 3
INPUT[].unitCents.bytes = 6
INPUT[].discountCents.bytes = 4
```

```bash
d=examples/11-line-totals
python3 size.py "$d/transform.nfj" "$d/schema.json" --work-limit 18710 --input "$d/input.json"
```

### 12-region-routing

[Program](examples/12-region-routing/transform.nfj) · [Schema](examples/12-region-routing/schema.json) · [Input](examples/12-region-routing/input.json)

The inferred work formula is

```text
((39 * INPUT.maxItems) + 18)
INPUT.maxItems = 8
```

```bash
d=examples/12-region-routing
python3 size.py "$d/transform.nfj" "$d/schema.json" --work-limit 330 --input "$d/input.json"
```

### 13-service-overlay

[Program](examples/13-service-overlay/transform.nfj) · [Schema](examples/13-service-overlay/schema.json) · [Input](examples/13-service-overlay/input.json)

The inferred work formula is

```text
((4 * INPUT.hosts.maxItems) + (((2 * INPUT.hosts.maxItems) + 39) * ((2 * INPUT.hosts.maxItems) + 39)) + 80)
INPUT.hosts.maxItems = 4
```

```bash
d=examples/13-service-overlay
python3 size.py "$d/transform.nfj" "$d/schema.json" --work-limit 2305 --input "$d/input.json"
```

### 14-tenant-gateway

[Program](examples/14-tenant-gateway/transform.nfj) · [Schema](examples/14-tenant-gateway/schema.json) · [Input](examples/14-tenant-gateway/input.json)

The inferred work formula is

```text
(INPUT.seats.bytes + 546)
INPUT.seats.bytes = 4
```

```bash
d=examples/14-tenant-gateway
python3 size.py "$d/transform.nfj" "$d/schema.json" --work-limit 550 --input "$d/input.json"
```
