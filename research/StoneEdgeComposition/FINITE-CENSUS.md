# Finite spectrum census (partial m1502)

Executed the C++17 enumeration on 2026-12-14. For a finite set, every quasi-uniformity is principal at a preorder. Two preorders are complementary iff their intersection is diagonal and the transitive closure of their union is the full relation (order-reversal of the lattice operations). Warshall closure tests transitivity and the complement condition exactly. The code enumerates every reflexive relation, retains every preorder, and counts every unordered pair including the one-element degenerate case.

| n | labelled preorders | min | max |
|---|---:|---:|---:|
|1|1|1|1|
|2|4|1|1|
|3|29|1|4|
|4|355|1|38|
|5|6942|1|632|

Full output: each c:h means h labelled preorders have exactly c complements.

```
1 1 1:1
2 4 1:4
3 29 1:2 2:3 3:12 4:12
4 355 1:2 3:4 4:6 7:8 12:12 14:24 15:6 18:15 20:24 21:24 22:36 25:36 27:24 29:8 30:24 34:90 38:12
5 6942 1:2 4:5 8:10 9:10 15:10 47:40 63:20 72:25 73:20 76:20 82:40 87:60 94:20 108:40 109:50 142:60 150:60 154:30 155:60 159:60 162:120 166:60 179:60 189:120 193:120 205:120 209:60 218:60 236:60 241:60 242:120 254:40 268:180 270:120 275:120 278:120 279:20 280:120 282:60 285:30 294:120 298:360 308:30 318:120 320:60 322:60 324:120 326:120 327:120 338:60 350:120 355:10 358:60 370:30 376:240 380:160 386:120 404:240 418:120 440:180 443:240 452:260 453:120 466:120 473:120 475:120 477:120 486:240 494:240 500:120 502:120 524:120 544:120 632:20
```

Reproduce with [finite_complements.cpp](finite_complements.cpp). This is an exhaustive finite computation for n<=5, not a proof of the infinite-cardinal spectrum.
