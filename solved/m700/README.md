# m700 — Chapter 35 Problem 12

**Visual proof**

- [m700: Finite periodic sets on trees](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/863ace3fa72c4e3fed83ab3a756af421da2fcdd7/media/proof-series/m700-visual-proof.mp4)


[Draft statement, printed p.324](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=334). **Negative in ZFC.** A finite tree map cannot have infinitely many nonwandering points and finitely many periodic points.

Let f be a continuous tree self-map and assume P(f) is finite. For any nonwandering x and epsilon>0, continuity gives delta<epsilon/2 with d(f(x),f(y))<epsilon/2 whenever d(x,y)<delta. Nonwandering gives y with d(x,y)<delta and d(f^n(y),x)<delta for n≥1. If n≥2, x,f(y),...,f^(n-1)(y),x is an epsilon-chain. If n=1 the triangle inequality gives the one-step chain x,x. Thus every nonwandering point is chain recurrent. Since P(f) is closed, Li–Ye (1999) gives CR(f)=P(f), whence Omega(f)=P(f), finite.

Credit Tao Li and Xiangdong Ye, *Chain recurrent points of a tree map*, Bull. Austral. Math. Soc. 59 (1999), 181–186, DOI https://doi.org/10.1017/S0004972700032809. The published theorem is used as an input, not reproved. [Shared research notes](../../research/CantorOrbits/README.md). Independent transfer, not another application of the odometer witness.

[Local Lean audit 49326669599](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49326669599) at fc6b3a45b01d2f1b34942de0444cc81da38cc9f6. Four shared declarations and independent detector replay passed; full proof written, not formalized end to end. No priority claim.
