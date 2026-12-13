# Fast pass over the numbered questions in Open Problems in Topology II

This is a short-pass triage, not a solution audit of all questions. The uploaded 760-page prepublication matches SHA-256 317ea9d39aa8df4b40f2cc7189eb03352627840e31afce17f028b68889d4a02d. Its PDF is not redistributed. The result is based on detector 16f177aeb6c95e46960547de080a3ec3c0bcb098, solution index 5a28f7efb4ee4b116b958fdea6b3fe48d3a414fc, and reviewed register 977aeb354bae7a9213797f70c9ccd57d11e58147.

## Coverage and scope

- 1,613 numbered marginal locators found; 50 classified as resolved in the main index were excluded after a mapping correction. 1,563 remaining marginal locators and 50 separate reviewed/focus rows were fed through the same reader. The second group overlaps the first and is not an extra set of distinct book problems. The focus rows include P42, P92, P1144, Ch. 49 Q5.6, m459 and m460.
- The initial import misplaced the P82/P83 exclusion: draft PDF p.34 puts P82 at m81 and P83 at m82; the distinct P84 starts at m83 on PDF p.35. The corrected run excludes m81/m82 and includes m83. This branch records the correction without editing the main index.
- The corrected run executed 1,939 catalogue queries without errors; 10 short or symbolic entries could not generate usable lexical terms from the window. The [targeted supplement](symbolic-followup-results.json) sends a contextual query for each of these ten. There were no automated problem closures. The raw reader admitted seven reviewed rows and returned candidate routes for four; it admitted no raw marginal window on this pass. This is a limitation of the input grammar, not a mathematical finding.
- The [machine summary](summary.json) and numbered ledgers give PDF locators, normalized queries, actual catalogue hits and reader states. The procedure reads bounded windows around marginals; some groups share a locator or continue on the next page. That is not a full semantic transcription of all subquestions or a comprehensive literature review. A lexical match is not a proof or necessarily a relevant lemma.

## Short follow-up results

### P71 / draft m70: affirmative, by reusing the fan from P72–P73

The first existence question in Chapter 3, Q13 asks for a completely regular real-harmonic space that is not locally compact. Use the same countable sequential fan already established to be completely regular and real-harmonic in [P72–P73](https://github.com/luiscnoguera/Topology-Open-Problems/blob/5a28f7efb4ee4b116b958fdea6b3fe48d3a414fc/solved/P72-P73/README.md). Every neighborhood of the vertex meets every arm, whereas a compact set meets only finitely many arms off the vertex. Consequently no compact set is a neighborhood of the vertex. This settles the stated existence question by transfer; it is not an original solution claim. [Jordan (2010)](https://www.sciencedirect.com/science/article/pii/S016686410900426X) already reports a real-harmonic non-locally compact example.

[P71Fan.lean](P71Fan.lean) verifies the new conclusion of nonlocal compactness for the actual fan topology, reusing its finite compact arm support. The [detector trace](P71-discover.json) found `exists_compact_mem_nhds` automatically and the exact term was replayed inside the direct proof. Real-harmonicity and complete regularity are the existing written proof, not newly formalized here.

### Draft m302: affirmative by the published equality of cardinal invariants

On PDF p.114, Chapter 9, Problem 11.4 asks whether the intermediate invariant in the displayed hierarchy equals the tower number. The paragraph itself gives p ≤ p_p ≤ t. The theorem p=t of [Malliaris–Shelah](https://shelah.logic.at/files/95324/998.pdf) collapses the bounds, giving p_p=t. This is a deduction from literature, not a new proof of their result. [M302Sandwich.lean](M302Sandwich.lean) checks the deduction with the two bounds and published equality as inputs, not the forcing or model theory behind that equality.

### P42 / draft m41: a uniform partial result

For any integer m≥2, metacompactness plus m-sr-paracompactness implies (m−1/2)-sr-paracompactness. The earlier [P42 sharp-shell note](https://github.com/luiscnoguera/Topology-Open-Problems/blob/977aeb354bae7a9213797f70c9ccd57d11e58147/research/P42-sharp-shells.md) used m=3. For an arbitrary open cover take a point-finite open refinement W. Each point-star of order m is the union of the cover-member stars of order m−1 for members of W through that point. Split each piece of the locally finite open refinement along those finitely many stars. This preserves openness, coverage and local finiteness, and each star of the refining cover lies in the corresponding star of the original cover. [P42HalfStep.lean](P42HalfStep.lean) verifies the general implication, including that transport back to the original cover. It excludes metacompact witnesses at these integer levels; it does not classify the whole hierarchy.

### Other short routes (not promoted)

- **P60:** the reader requires local pair contraction for Scott families. The previously diagnosed failure of that proof method is not a counterexample to Isbell regularity.
- **P85:** the Fréchet-to-Lašnev route requires a σ-HCP k-network on the same space. The supplied point-countable k-network does not supply that condition automatically.
- **P86:** the reader recovers the known closed g-metrizable image → k-space with a σ-HCP k-network direction. It does not construct a source in the opposite direction.
- **P92:** the reader again asks for finite fiber boundaries or a uniform point of lifting in each fiber. These are sufficient hypotheses, not consequences established here.
- **P1144, Q5.6, m459 and m460** were submitted in the supplementary reviewed group. Their short catalogue pass produced no certified new bridge. This does not supersede the research branches.
- The literature lead for **P69** still only supplies restricted or consistent forms, rather than an unconditional non-completely-metrizable metrizable consonant example verified on this pass. Draft m90 cites Liu for a negative result about weak bases; that citation alone is not sufficient to certify the exact weakly first-countable scope of project P91.

## Reproduce

Fetch the two source refs as named remote-tracking refs and use the exact book PDF locally:

```sh
git fetch origin main:refs/remotes/origin/main research-fifty-recovery-triangles:refs/remotes/origin/research-fifty-recovery-triangles
python3 research/fast-scan/prepare.py /path/to/open2.pdf /tmp/fast-scan-private-input.json
node research/fast-scan/run.mjs /tmp/fast-scan-private-input.json /tmp/fast-scan-private-results.json
python3 research/fast-scan/compact-ledger.py /tmp/fast-scan-private-results.json
node research/fast-scan/symbolic-followup.mjs
node research/BridgeProIntake.mjs --frontier-report research/fast-scan/P71Discover.lean
lake env lean -DwarningAsError=true research/fast-scan/P71Fan.lean
lake env lean -DwarningAsError=true research/fast-scan/M302Sandwich.lean
lake env lean -DwarningAsError=true research/fast-scan/P42HalfStep.lean
```

For exact reproduction the refs read by prepare.py must point to the two source SHAs above. Keep raw extracted text local. No changes were made to main or the official counter.
