module

public import SidonPaper.HypergraphBridge
public import SidonPaper.Attainment
public import SidonPaper.UpperBound
public import SidonPaper.Vendor.HenningYeo.Theorem6
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace SidonPaper

/-- The vertex-union version implies the transversal bound even with isolated vertices. -/
private theorem transversal_seventeen_of_hy {α : Type*} [DecidableEq α]
    {H : FiniteHypergraph α} (h6 : OpenProblemsLab.HY.Theorem6Bound α)
    (hu : H.ThreeUniform) (hl : H.Linear) (hf : ¬ H.ContainsF7) :
    17 * H.tau ≤ 5 * H.vertices.card + 3 * H.edges.card := by
  let hL : OpenProblemsLab.HY.IsL3 H.edges := ⟨hu, hl⟩
  have hF : OpenProblemsLab.HY.F7Free H.edges := by
    intro g hg he
    obtain ⟨h012, h034, h056, h135, h246⟩ := he
    refine hf ⟨g, hg, ?_, h012, h034, h056, h135, h246⟩
    intro i
    fin_cases i
    · exact H.edge_subset _ h012 (by simp)
    · exact H.edge_subset _ h012 (by simp)
    · exact H.edge_subset _ h012 (by simp)
    · exact H.edge_subset _ h034 (by simp)
    · exact H.edge_subset _ h034 (by simp)
    · exact H.edge_subset _ h056 (by simp)
    · exact H.edge_subset _ h056 (by simp)
  obtain ⟨T, hTverts, hT, hbound⟩ := OpenProblemsLab.HY.theorem7_of_theorem6 h6 H.edges hL hF
  have hs : OpenProblemsLab.HY.verts H.edges ⊆ H.vertices := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := OpenProblemsLab.HY.mem_verts.mp hx
    exact H.edge_subset e he hxe
  have ht : H.Transversal T := by
    intro e he
    obtain ⟨x, hx⟩ := hT e he
    exact ⟨x, (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩
  have htcard := H.tau_le_card (hTverts.trans hs) ht
  have hvcard := Finset.card_le_card hs
  omega

private theorem singleton_bound {A : Finset ℝ} (hA : A.Nonempty) : 1 ≤ h A := by
  classical
  obtain ⟨a,ha⟩ := hA
  have hsingle : IsSidon (({a}:Finset ℝ) : Set ℝ) := by
    intro x y z w hx hy hz hw hxy hzw hs
    simp only [Finset.mem_coe,Finset.mem_singleton] at hx hy hz hw
    exact ⟨hx.trans hz.symm,hy.trans hw.symm⟩
  have hc := card_le_h (A := A) (B := {a}) (by simpa using ha) hsingle
  simpa only [Finset.card_singleton] using hc

private theorem nine_seventeenths_card_le_h {A : Finset ℝ} (h6 : OpenProblemsLab.HY.Theorem6Bound ℝ)
    (hA : IsFourFive A) : (9 / 17 : ℝ) * (A.card : ℝ) ≤ (h A : ℝ) := by
  classical
  suffices hb : 9 * A.card ≤ 17 * h A by
    have hb' : (9 : ℝ) * (A.card : ℝ) ≤ 17 * (h A : ℝ) := by exact_mod_cast hb
    linarith
  by_cases hc : 2 ≤ A.card
  · have he := apHypergraph_edges_card_le hA.weakSidon hc
    have ht := transversal_seventeen_of_hy h6 (apHypergraph_uniform A)
      (apHypergraph_linear hA) (fourFive_apHypergraph_F7_free hA)
    have ha := h_add_hypergraph_tau hA.weakSidon
    change 17 * (apHypergraph A).tau ≤ 5 * A.card + 3 * (apHypergraph A).edges.card at ht
    omega
  · by_cases hpos : 0 < A.card
    · have hh := singleton_bound (Finset.card_pos.mp hpos)
      omega
    · omega

private theorem lower_bound_adapter (h6 : OpenProblemsLab.HY.Theorem6Bound ℝ) : Theorem_1_6 := by
  refine ⟨?_, cStar_le_four_sevenths⟩
  rw [cStar_eq_inf_f_ratio]
  have hne : {r : ℝ | ∃ n : ℕ, 1 ≤ n ∧ r = (f n : ℝ) / (n : ℝ)}.Nonempty :=
    ⟨(f 1 : ℝ) / (1 : ℝ), 1, by omega, by simp⟩
  apply le_csInf hne
  rintro r ⟨n, hn, rfl⟩
  obtain ⟨A, hcard, hfour, hh⟩ := f_attained n
  apply (le_div_iff₀ (Nat.cast_pos.mpr (show 0 < n by omega))).mpr
  simpa only [hcard, hh] using nine_seventeenths_card_le_h h6 hfour

/-- Ma–Tang Theorem 5.3 using the exact Henning–Yeo formalization of Christopher Gilson. -/
theorem FiniteHypergraph.transversal_seventeen {α : Type*} [DecidableEq α]
    {H : FiniteHypergraph α} (hu : H.ThreeUniform) (hl : H.Linear) (hf : ¬ H.ContainsF7) :
    17 * H.tau ≤ 5 * H.vertices.card + 3 * H.edges.card :=
  transversal_seventeen_of_hy OpenProblemsLab.HY.theorem6 hu hl hf

/-- Ma–Tang Theorem 1.6, using Christopher Gilson's exact Henning–Yeo proof. -/
theorem theorem_1_6 : Theorem_1_6 :=
  lower_bound_adapter OpenProblemsLab.HY.theorem6

end SidonPaper
