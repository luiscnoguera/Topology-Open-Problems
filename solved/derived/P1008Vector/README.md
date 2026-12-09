# P1008 — negative answer to the vector-space variant

The [Lviv chapter version](https://www.academia.edu/79534214/Problems_from_the_Lviv_topological_seminar) asks for linear extension of metrics to left-invariant metrics on a free topological group, and additionally asks an analogous question for norms on the free linear space. The following proves the vector-space variant negatively for a four-point compact discrete space, even with additivity alone. The original left-invariant nonabelian question is NOT answered by this theorem. Scientific priority remains unverified.

## Proof

Let A={0,1,2,3}, let d be the equilateral metric of distance one, and let c_0,...,c_3 be the singleton cut pseudometrics. Let c_4,c_5,c_6 be the cuts of {0,1}, {0,2}, {0,3} against their complements. Put p_i=c_i+d/8 for i<4, and p_i=c_i+d/6 otherwise. All seven are genuine metrics. The sum of the four singleton cuts and the sum of the three balanced cuts both equal 2d, so p_0+p_1+p_2+p_3=p_4+p_5+p_6.

Suppose that every genuine metric p is assigned a symmetric subadditive length N_p on an abelian group with labelled points v_0,...,v_3, such that N_p(v_a-v_b)=p(a,b), additively in p. Evaluate at z=v_0+v_1-v_2-v_3. From z=(v_0-v_2)+(v_1-v_3), the reverse triangle inequality gives N_{p_i}(z)>=1 for each singleton cut i<4, because the two summands have lengths 1+1/8 and 1/8 in some order. Hence the sum on the left is >=4. For p_4, the same expression gives N_{p_4}(z)<=2+1/3. For p_5 it gives <=1/3. For p_6 use z=(v_0-v_3)+(v_1-v_2), giving <=1/3. Thus the sum on the right is <=3. Additivity and the metric identity demand equality, a contradiction.

A real vector norm is a symmetric subadditive length on its additive abelian group. No continuity, scalar homogeneity, nondegeneracy of the output lengths, or passage to pseudometrics is needed. The input metrics are compatible with the discrete compact topology.

## Verification

[Lean](SevenMetricObstruction.lean) · [CI 48398716428](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48398716428), exact commit 24aaf23b89147dfb37471fc5e08268101245262f. Two audited theorems: seven_identity and no_additive_length_extension. Only propext, Classical.choice, Quot.sound; no sorryAx.

This is a project-developed proof of a complete variant, not a resolution of the full numbered question. The finite cut identity was extracted from the P1010 simplex obstruction. A separate experimental branch tests the bi-invariant nonabelian extension; left invariance alone does not imply conjugation invariance.
