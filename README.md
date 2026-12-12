# Ma–Tang Sidon paper: selected verified results (partial paper formalization)

**Selected results, not a complete paper formalization.** The formalization now
includes the two-sided bound in Theorem 1.6 and the general transversal bound in
Theorem 5.3. The existing Palomar configuration still selects the earlier subset.

Source: Jie Ma and Quanyu Tang, *Largest Sidon Subsets in Weak Sidon Sets*,
arXiv:2602.23282v2, 6 March 2026, 15pages, no appendices. Both uploaded copies:
SHA256 51929e5f6794f12b972e005cf7c57467a5ca7b121fd86b5b2be377b13f4ce374.

## Main statements

| Source | Verified status |
|---|---|
| Theorem1.2 | COMPLETE: `theorem_1_2`, normalized g tends to1/2 |
| Theorem1.3 | COMPLETE: `theorem_1_3`, exact ceiling formula for every positive n |
| Theorem1.5 | COMPLETE: `theorem_1_5`, convergence and optimal-constant infimum identity |
| Theorem 1.6 | `SidonPaper.theorem_1_6`: both bounds, $9/17 \le c_* \le 4/7$ |
| Theorem4.6 | COMPLETE: `FiniteHypergraph.transversal_four`, every finite3uniform H |
| Theorem 5.3 | `FiniteHypergraph.transversal_seventeen`: $17\tau \le 5n+3m$ for finite 3-uniform linear $F_7$-free hypergraphs |

The `Theorem_1_*` definitions are specifications. The corresponding proof
declarations are separate. The proof of 5.3 specializes the
[vendored Henning–Yeo proof](SidonPaper/Vendor/HenningYeo/README.md) by Christopher
Gilson and Open Problems Lab. The adapter makes explicit why isolated vertices
do not invalidate the bound. The 1.6 lower bound uses the AP hypergraph and the
infimum characterization of `cStar`; the upper bound retains the existing witness.

## Retry proof of Theorem4.6

The complete proof uses the finite hypergraph model already constructed:

1. Delete high-degree vertices, isolated vertices, isolated edges, and mixed
   degree-one/two edges. Exact transversal extension and cardinal accounting
   show a minimal counterexample must be two-regular.
2. Two edges meeting in two vertices also give a valid reduction, so the minimal
   counterexample is linear.
3. The incidence dual is a SIMPLE cubic graph. Original vertices give distinct
   dual two-element edges by linearity; dual edge count equals original n.
4. A maximum matching in any simple subcubic graph has at least one quarter
   of its edges. The formal proof excludes length-three augmenting paths,
   bounds external edges by twice the matching size, and double-counts degrees.
   It uses neither Shannon nor Vizing nor an assumed cycle theorem.
5. Pull back the matching to original vertices P, hitting exactly2|P| edges.
   Then tau+|P|≤m; incidence counting gives3m=2n and n≤4|P|, hence4tau≤n+m.
6. The hypothetical minimal counterexample is contradicted. No regularity or
   linearity hypothesis remains on the final theorem.

`MainExact.lean` uses4.6, APedge count and alpha+tau=n to prove the lower bound
for g, handles n=1 separately, combines it with `g_upper`, and transports the
unconditional ceiling-sequence limit to prove1.2. The ceiling is `(n+2)/2`, not
natural division `(n+1)/2`; n=0 is correctly excluded from1.3.

## Remaining scope

Literal all-assertions coverage remains incomplete: the recalled historical
inequality (1) and explicit weak-Sidon nonlinearity witness remain outside the
proved scope. Neither the sharp value of `cStar` nor Erdős 757 is claimed.

## Other verified development

Sections2–4 include the Sidon/(4,5)/weak implications, strict inclusions,
APfree equivalence, midpoint and edge bounds, linearity, affine invariance,
finite gluing including empty inputs, attained extrema, f/g subadditivity,
corrected Fekete applications, all construction uniqueness and APclassification,
and maximum Sidon size n+1. Section5 includes full real14point Lemma5.1,
F7avoidance Lemma5.2, and cStar≤4/7. The generic hypergraph machinery includes
attained alpha/tau, alpha+tau=n, and every AP correspondence used by the proofs.

The printed Fekete real-limit statement needs a bounded-below ratio hypothesis;
our applications prove nonnegativity and the zero-index subadditivity cases.

## Build, audit and reproduction

Pinned Lean:v4.35.0-rc4. Pinned Mathlib:
49fd9dee36e7bbf345fe7981d2de6aeeb591f75b.

Historical module-system rebuild (before the Henning–Yeo integration): verification/module-build.log.
Earlier public theorem types/axioms: verification/AuditAll.lean and module-audit.log.
Historical source hashes: verification/module-port-report.json.
Independent mathematical/source review: research/retry-referee.txt.

The entry point `bash scripts/check.sh` also invokes
`verification/HenningYeoAudit.lean` for Theorems 5.3 and 1.6. The proof dependency
audit allows only `propext`, `Classical.choice` and `Quot.sound`. No proof uses sorry, admit, new mathematical axioms, unsafe,
native_decide or Lean.ofReduceBool. Finite checks use decide+kernel.

On a normal elan installation run `lake update`, `lake exe cache get`, then
`bash scripts/check.sh`. The portable Lakefile pins the same Mathlib revision
that was used locally. A readlink compatibility shim was needed only on this
host; it did not alter Lean's compiler or kernel.

Independent agents checked the reduction, dual, matching, packing and exact
main-statement proofs. No novelty or registry verification is claimed.
The literature inventory records actual reading; a100paper review is not done.
Downloaded external PDFs and extracted fulltexts are not redistributed here.

## Palomar selection and statement boundary

`Challenge.lean` imports Mathlib only and contains explicit definitions and five
statements: Theorems1.2,1.3,1.5, upper1.6 and4.6. Its five deliberate proof holes
are statement placeholders, never imported by Solution. `Solution.lean` proves
the identical statements using this substantive development. The comparator
configuration permits only propext, Classical.choice and Quot.sound.

The original source logs are historical evidence for the pre-module checkpoint.
`verification/module-build.log` and `module-audit.log` record the current port;
`submission-audit.log` records the exact public compared theorem types/axioms.
This selection was not expanded to include 5.3 or the full 1.6 in this integration.
A separate Palomar mechanical preflight is configured in GitHub Actions using
a pinned official reusable workflow. Local builds alone are not Palomar acceptance.

The formalization was produced by Codex agents under AItoBit's direction.
Independent AI agents reviewed the main proof chains; there has been no
independent human mathematical review. No novelty is claimed.
The repository snapshot is licensed Apache-2.0; cited papers retain their own
rights. The source-to-Lean correspondence is in research/coverage.tsv.

## Submission state

No Palomar submission or registration has been completed. The first two
mechanical preflight attempts stopped in preparation/reporting before checking
Lean. The caller's request identifier was longer than the pipeline's required
12 lowercase alphanumeric characters; this has been corrected.
The reusable workflow now runs manually, after the human maintainer confirms
their authorization relationship. Run the Palomar mechanical preflight workflow
at this exact commit with the confirmed relationship, and require its full
mechanical report to say pass before intake. The browser authorization flow
must be completed by the human submitter. See verification/palomar-preparation-status.json.
