# Ten payload transformations

All sizes count bytes in the compact native JSON payload. Each example includes a normal request and a generated request that reaches the bound exactly. The limits illustrate deployment choices. Change them to match the receiving system.

| Transformation | Sample | Bound | Witness | Limit | Decision |
|---|---:|---:|---:|---:|---|
| [01-orders](examples/01-orders/transform.nfj) | 166 | 309,500 | 309,500 | 262,144 | Over |
| [02-payments](examples/02-payments/transform.nfj) | 86 | 172 | 172 | 256 | Fits |
| [03-alerts](examples/03-alerts/transform.nfj) | 107 | 877 | 877 | 1,024 | Fits |
| [04-stock](examples/04-stock/transform.nfj) | 94 | 13,440 | 13,440 | 16,384 | Fits |
| [05-shipments](examples/05-shipments/transform.nfj) | 146 | 28,420 | 28,420 | 32,768 | Fits |
| [06-consent](examples/06-consent/transform.nfj) | 39 | 4,105 | 4,105 | 4,096 | Over |
| [07-sensors](examples/07-sensors/transform.nfj) | 61 | 5,225 | 5,225 | 8,192 | Fits |
| [08-tickets](examples/08-tickets/transform.nfj) | 138 | 1,921 | 1,921 | 2,048 | Fits |
| [09-accounts](examples/09-accounts/transform.nfj) | 174 | 1,270 | 1,270 | 3,072 | Fits |
| [10-returns](examples/10-returns/transform.nfj) | 103 | 9,425 | 9,425 | 8,192 | Over |

A limit applies to the whole input contract. In the consent example, the 39-byte redacted sample fits, but the consented profile can produce 4,105 bytes. Lowering the profile cap from 4,000 to 3,991 bytes is sufficient for the 4,096-byte budget.

## Attach shared order metadata to every line item

[Schema](examples/01-orders/schema.json) · [Sample](examples/01-orders/input.json) · [Expected result](examples/01-orders/expected.json)

```text
ORDER := <INPUT> "order";
ITEMS := <INPUT> "items";
<<Map> {item: {"order": ORDER, "item": item}}> ITEMS
```

The inferred bound is `max(2, (INPUT.items.maxItems * (INPUT.order.bytes + INPUT.items[].bytes + 23)))`.

Reducing `INPUT.items.maxItems` from 100 to 84 suffices with the other caps fixed.

```bash
python3 size.py examples/01-orders/transform.nfj examples/01-orders/schema.json --limit 262144
```

## Project a payment event without the billing address or token

[Schema](examples/02-payments/schema.json) · [Sample](examples/02-payments/input.json) · [Expected result](examples/02-payments/expected.json)

```text
PAYMENT := <<INPUT> "data"> "payment";
{
  "event_id": <INPUT> "event",
  "charge_id": <PAYMENT> "id",
  "amount_minor": <PAYMENT> "amount",
  "currency": <PAYMENT> "currency"
}
```

The inferred bound is `(INPUT.event.bytes + INPUT.data.payment.id.bytes + INPUT.data.payment.amount.bytes + INPUT.data.payment.currency.bytes + 61)`.

```bash
python3 size.py examples/02-payments/transform.nfj examples/02-payments/schema.json --limit 256
```

## Route failed builds to on-call and all others to the project feed

[Schema](examples/03-alerts/schema.json) · [Sample](examples/03-alerts/input.json) · [Expected result](examples/03-alerts/expected.json)

```text
{
  "channel": <If> [<INPUT> "failed", "#build-on-call", "#builds"],
  "build": <INPUT> "run",
  "repository": <INPUT> "repo",
  "url": <INPUT> "link"
}
```

The inferred bound is `(max(16, 9) + INPUT.run.bytes + INPUT.repo.bytes + INPUT.link.bytes + 49)`.

```bash
python3 size.py examples/03-alerts/transform.nfj examples/03-alerts/schema.json --limit 1024
```

## Export warehouse stock levels while omitting supplier costs

[Schema](examples/04-stock/schema.json) · [Sample](examples/04-stock/input.json) · [Expected result](examples/04-stock/expected.json)

```text
EXPORT := {row: {
  "sku": <row> "product",
  "available": <row> "count",
  "site": <INPUT> "warehouse"
}};
<<Map> EXPORT> <INPUT> "stock"
```

The inferred bound is `max(2, (INPUT.stock.maxItems * (INPUT.stock[].product.bytes + INPUT.stock[].count.bytes + INPUT.warehouse.bytes + 36)))`.

```bash
python3 size.py examples/04-stock/transform.nfj examples/04-stock/schema.json --limit 16384
```

## Group parcel tracking events by shipment and carrier

[Schema](examples/05-shipments/schema.json) · [Sample](examples/05-shipments/input.json) · [Expected result](examples/05-shipments/expected.json)

```text
SHIPMENT := {s: {
  "reference": <s> "ref",
  "tracking": <<Map> {p: {
    "carrier": <s> "carrier",
    "code": <p> "barcode"
  }}> <s> "parcels"
}};
<<Map> SHIPMENT> INPUT
```

The inferred bound is `max(2, (INPUT.maxItems * (INPUT[].ref.bytes + max(2, (INPUT[].parcels.maxItems * (INPUT[].carrier.bytes + INPUT[].parcels[].barcode.bytes + 25))) + 31)))`.

```bash
python3 size.py examples/05-shipments/transform.nfj examples/05-shipments/schema.json --limit 32768
```

## Redact customer details unless consent is present

[Schema](examples/06-consent/schema.json) · [Sample](examples/06-consent/input.json) · [Expected result](examples/06-consent/expected.json)

```text
{
  "event": <INPUT> "event",
  "customer": <If> [<INPUT> "consent", <INPUT> "profile", null]
}
```

The inferred bound is `(INPUT.event.bytes + max(INPUT.profile.bytes, 4) + 25)`.

```bash
python3 size.py examples/06-consent/transform.nfj examples/06-consent/schema.json --limit 4096
```

## Reuse a higher-order batch formatter for two sensor feeds

[Schema](examples/07-sensors/schema.json) · [Sample](examples/07-sensors/input.json) · [Expected result](examples/07-sensors/expected.json)

```text
BATCH := {$format: {rows: <<Map> $format> rows}};
READING := {r: [<r> "timestamp", <r> "value"]};
SERIES := <BATCH> READING;
{
  "indoor": <SERIES> <INPUT> "inside",
  "outdoor": <SERIES> <INPUT> "outside"
}
```

The inferred bound is `(max(2, (INPUT.inside.maxItems * (INPUT.inside[].timestamp.bytes + INPUT.inside[].value.bytes + 6))) + max(2, (INPUT.outside.maxItems * (INPUT.outside[].timestamp.bytes + INPUT.outside[].value.bytes + 6))) + 25)`.

```bash
python3 size.py examples/07-sensors/transform.nfj examples/07-sensors/schema.json --limit 8192
```

## Create a JSON Patch for a support ticket with a Unicode note

[Schema](examples/08-tickets/schema.json) · [Sample](examples/08-tickets/input.json) · [Expected result](examples/08-tickets/expected.json)

```text
ticket := <INPUT> "ticket";
[
  {"op": "replace", "path": "/status", "value": <ticket> "status"},
  {"op": "add", "path": "/notes/-", "value": <ticket> "note"}
]
```

The inferred bound is `(INPUT.ticket.status.bytes + INPUT.ticket.note.bytes + 95)`.

```bash
python3 size.py examples/08-tickets/transform.nfj examples/08-tickets/schema.json --limit 2048
```

## Build an account provisioning request from an HR event

[Schema](examples/09-accounts/schema.json) · [Sample](examples/09-accounts/input.json) · [Expected result](examples/09-accounts/expected.json)

```text
EMPLOYEE := <INPUT> "employee";
ADDRESS := <EMPLOYEE> "email";
{
  "userName": ADDRESS,
  "active": <EMPLOYEE> "enabled",
  "name": {"givenName": <EMPLOYEE> "first", "familyName": <EMPLOYEE> "last"},
  "emails": [{"type": "work", "value": ADDRESS, "primary": true}]
}
```

The inferred bound is `(INPUT.employee.email.bytes + INPUT.employee.first.bytes + INPUT.employee.last.bytes + INPUT.employee.email.bytes + 130)`.

```bash
python3 size.py examples/09-accounts/transform.nfj examples/09-accounts/schema.json --limit 3072
```

## Split return records into refund or inspection instructions

[Schema](examples/10-returns/schema.json) · [Sample](examples/10-returns/input.json) · [Expected result](examples/10-returns/expected.json)

```text
ACTION := {r: <If> [
  <r> "reason" == "damaged",
  {"task": "inspect", "id": <r> "id", "evidence": <r> "photo"},
  {"task": "refund", "id": <r> "id"}
]};
<<Map> ACTION> <INPUT> "returns"
```

The inferred bound is `max(2, (INPUT.returns.maxItems * (max((INPUT.returns[].id.bytes + INPUT.returns[].photo.bytes + 41), (INPUT.returns[].id.bytes + 26)) + 2)))`.

Reducing `INPUT.returns.maxItems` from 25 to 21 suffices with the other caps fixed.

```bash
python3 size.py examples/10-returns/transform.nfj examples/10-returns/schema.json --limit 8192
```
