# Henning–Yeo theorem 6 and theorem 7

This directory vendors the dependency closure of Christopher Gilson and the Open
Problems Lab authors' [Henning–Yeo formalization](https://github.com/kyleglsn22-spec/open-problems-lab/tree/fe9f14889fbc6274c1eddd67692e3d750474b152/Lab/HenningYeo)
at commit `fe9f14889fbc6274c1eddd67692e3d750474b152`, under Apache-2.0 (see LICENSE).

The integration adds Lean module headers, changes import paths, and uses
focused Mathlib imports. The dependencies of independent finite certificate
files are grouped to permit parallel builds. These are packaging changes, not
a new proof of Henning and Yeo's theorem. The definitions, target inequalities,
and original `decide +kernel` checks are retained; no trust in an external
computation is assumed. The adapter in `SidonPaper/HenningYeo.lean` relates
the two hypergraph models without excluding isolated vertices.

Source: M. A. Henning and A. Yeo, *Affine Planes and Transversals in
3-Uniform Linear Hypergraphs*, Graphs and Combinatorics 37 (2021), 867–890,
DOI 10.1007/s00373-021-02285-x, Theorems 6 and 7.
