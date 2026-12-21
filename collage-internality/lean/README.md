# Lean supplement for collage-system minimization

Anonymous verification supplement

The eleven Lean sources in this supplement use Lean 4.36.0 and its bundled standard library.

| Paper result | Lean files | Scope |
|---|---|---|
| Ordered-sample reconstruction | Order.lean | Increasing reconstructed positions, preservation of letters and adjacency, cut endpoints, and recovery of the root word |
| Direct sum and the internality gap | Seam.lean, Gap.lean, LongGap.lean | Structural graph and projection costs, finite exclusions for the two binary examples, and ratio arithmetic |
| Growing binary gap | Charge.lean, Paths.lean | Local gap separation, path and slot lemmas, and the final counts under stated premises |
| Conversion bound | Period.lean, Exposure.lean, Cost.lean | Periodic slice identities, reachability and acyclicity under substitution, and rule bounds derived from a certified run |
| Auxiliary analysis | Normalize.lean | Cut composition, pruning and slot counts, and numerical corollaries for a separate analysis of Faro's algorithm |

For the 22-letter word, `LongGap.lean` checks two separate exclusions after the two terminals. With only the requirement that every expansion be a factor of the target, `noFive` excludes five more rules including the root. With the additional test for an uncut parent, `noSix` excludes six more rules including the root.

The manuscript supplies the grammar-to-certificate argument, the CNF compilation, the connection from grammars to the finite searches, and the construction of a certified conversion run for arbitrary input grammars. For the binary family the written proof also supplies the path and slot premises for arbitrary histories and proves the matching constructions. In particular, the Lean theorem `Round31.Cost.factor` takes a `Run` hypothesis.

`Main.lean` proves `CollageInternality.main_result`, collecting the checked
ordered-sample reconstruction, projection accounting, finite exclusions,
binary gap bounds, and conversion accounting under their stated premises.

## Check the archive

Run the following from the extracted `lean` directory with elan installed.

~~~sh
bash check.sh
~~~

The script compiles into a fresh temporary directory and compares the reported axiom dependencies with `expected-axioms.txt`, which records the reports for the checked declarations. `LongGap.lean` performs a larger kernel computation and can take several minutes. Use `bash check.sh --quick` to check nine modules, skipping `LongGap.lean` and the main statement that imports it.
