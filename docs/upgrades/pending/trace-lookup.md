# Query log lookup uses PolyFun traces

In `OracleSpec.QueryLog`, use the two directions of `getQueryValue?_eq_some_iff`
for the link between a lookup and the filtered list.

| Previous lemma | Replacement with the same arguments |
|---|---|
| `getQ_getElem?_eq_of_getQueryValue?_eq_some log t n u h` | `(getQueryValue?_eq_some_iff log t n u).mp h` |
| `getQueryValue?_eq_some_of_getQ_getElem? log t n u h` | `(getQueryValue?_eq_some_iff log t n u).mpr h` |

Proofs that unfold `getQueryValue?` can use this equivalence or `getQueryValue?_eq_getAt?`.
For the list of matching queries use `getQ_cons` or unfold `getQ` to `List.filter`.
