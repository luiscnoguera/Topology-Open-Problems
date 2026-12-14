# Optimal two-bit incidence coding for m821

Luis Noguera — 2026-12-14. This is compression of the fixed three-type incidence table of the seven-point example, not a bound for arbitrary posets or a claim that six bits alone encode the entire map.

| Type | a | b | L0 | L1 | H0 | H1 |
|---|---|---|---|---|---|---|
| A | 0 | 0 | 1 | 1 | 1 | 0 |
| B | 0 | 1 | 1 | 0 | 1 | 1 |
| C | 1 | 0 | 0 | 1 | 0 | 1 |

The valid codes are 00, 01, 10 (11 unused). Decode with L0=not a, L1=not b, H0=not a, H1=a or b. The truth table proves exact recovery. Consequently every chain witness or grouping obstruction of the original proof is unchanged. One bit cannot distinguish three distinct incidence types, by pigeonhole; two bits are sufficient. This is six raw code bits versus twelve incidence bits, given the fixed decoder and fixed labels; no assertion about total file size, Kolmogorov complexity or decoder overhead. See [factor proof](FACTOR.md), [Lean kernel](../TwoEdgeRecovery/TwoEdgeCore.lean), [audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49413638524).