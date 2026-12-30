module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open Filter SimpleGraph

namespace Erdos133LowerBound

private def starGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := (u.val = 0 ∧ v.val ≠ 0) ∨ (v.val = 0 ∧ u.val ≠ 0)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

private lemma starGraph_cliqueFree_three (n : ℕ) : (starGraph n).CliqueFree 3 := by
  intro s hs
  rcases hs with ⟨hcliq, hcard⟩
  by_cases hn : n = 0
  · subst hn
    have h0 : s.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty s)
    omega
  · let z : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    have herase : 2 ≤ (s.erase z).card := by
      have h1 : s.card - 1 ≤ (s.erase z).card := Finset.pred_card_le_card_erase
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (s.erase z).card)
    have ha' := Finset.mem_erase.mp ha
    have hb' := Finset.mem_erase.mp hb
    have hadj : (starGraph n).Adj a b := hcliq ha'.2 hb'.2 hab
    have haz : a.val ≠ 0 := fun h => ha'.1 (Fin.ext h)
    have hbz : b.val ≠ 0 := fun h => hb'.1 (Fin.ext h)
    rcases hadj with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact haz h1
    · exact hbz h1

private lemma starGraph_ediam_eq_two {n : ℕ} (hn : 3 ≤ n) : (starGraph n).ediam = 2 := by
  let z : Fin n := ⟨0, by omega⟩
  apply le_antisymm
  · rw [SimpleGraph.ediam_le_iff]
    intro u v
    by_cases huv : u = v
    · subst huv; simp
    · by_cases hu : u.val = 0
      · have hv : v.val ≠ 0 := fun h => huv (Fin.ext (hu.trans h.symm))
        have hadj : (starGraph n).Adj u v := Or.inl ⟨hu, hv⟩
        exact (SimpleGraph.edist_le (Walk.cons hadj Walk.nil)).trans (by simp)
      · by_cases hv : v.val = 0
        · have hadj : (starGraph n).Adj u v := Or.inr ⟨hv, hu⟩
          exact (SimpleGraph.edist_le (Walk.cons hadj Walk.nil)).trans (by simp)
        · have h1 : (starGraph n).Adj u z := Or.inr ⟨rfl, hu⟩
          have h2 : (starGraph n).Adj z v := Or.inl ⟨rfl, hv⟩
          exact (SimpleGraph.edist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))).trans (by simp)
  · let z : Fin n := ⟨0, by omega⟩
    let u : Fin n := ⟨1, by omega⟩
    let v : Fin n := ⟨2, by omega⟩
    have h1 : (starGraph n).Adj u z := Or.inr ⟨rfl, by simp [u]⟩
    have h2 : (starGraph n).Adj z v := Or.inl ⟨rfl, by simp [v]⟩
    have hle : (starGraph n).edist u v ≤ (starGraph n).ediam := SimpleGraph.edist_le_ediam
    refine le_trans ?_ hle
    rw [SimpleGraph.edist_eq_sInf]
    refine le_csInf ?_ ?_
    · exact ⟨(2 : ℕ∞), Walk.cons h1 (Walk.cons h2 Walk.nil), rfl⟩
    · have hne : u ≠ v := fun h => by
        have := congrArg Fin.val h
        simp [u, v] at this
      have hnadj : ¬ (starGraph n).Adj u v := by
        rintro (⟨h0, _⟩ | ⟨h0, _⟩) <;> simp [u, v] at h0
      have hlen : ∀ {a b : Fin n} (p : (starGraph n).Walk a b),
          a ≠ b → ¬ (starGraph n).Adj a b → 2 ≤ p.length := by
        intro a b p hab hna
        cases p with
        | nil => exact (hab rfl).elim
        | cons ha p' =>
          cases p' with
          | nil => exact (hna ha).elim
          | cons _ _ => simp only [Walk.length_cons]; omega
      rintro _ ⟨p, rfl⟩
      dsimp only
      exact_mod_cast hlen p hne hnadj

private lemma starGraph_diam_eq_two {n : ℕ} (hn : 3 ≤ n) : (starGraph n).diam = 2 := by
  rw [SimpleGraph.diam, starGraph_ediam_eq_two hn]
  rfl

open scoped Classical in
private lemma exists_star_witness {n : ℕ} (hn : 3 ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.diam = 2 ∧
      ∀ v, G.degree v ≤ n := by
  refine ⟨starGraph n, starGraph_cliqueFree_three n, starGraph_diam_eq_two hn, fun v => ?_⟩
  exact ((starGraph n).degree_lt_card_verts v).le.trans (by simp)

private lemma card_le_sq_add_one_of_diam_two {n d : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdiam : G.diam = 2) (hdeg : ∀ v, G.degree v ≤ d) :
    n ≤ d ^ 2 + 1 := by
  have hediam : G.ediam = 2 := by
    have hne : G.diam ≠ 0 := by omega
    have hntop : G.ediam ≠ ⊤ := SimpleGraph.ediam_ne_top_of_diam_ne_zero hne
    have hcoe : ((G.diam : ℕ) : ℕ∞) = G.ediam := ENat.natCast_toNat hntop
    rw [← hcoe, hdiam]
    rfl
  let v₀ : Fin n := ⟨0, by omega⟩
  let S : Finset (Fin n) :=
    insert v₀ (G.neighborFinset v₀ ∪
      (G.neighborFinset v₀).biUnion (fun u => (G.neighborFinset u).erase v₀))
  have huniv : (Finset.univ : Finset (Fin n)) ⊆ S := by
    intro w _
    have hed : G.edist v₀ w ≤ 2 := SimpleGraph.edist_le_ediam.trans_eq hediam
    have hntop : G.edist v₀ w ≠ ⊤ := ne_top_of_le_ne_top (by simp) hed
    have hreach : G.Reachable v₀ w := SimpleGraph.edist_ne_top_iff_reachable.mp hntop
    obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
    have hplen : p.length ≤ 2 := by
      have hd : G.dist v₀ w = (G.edist v₀ w).toNat := rfl
      have hle2 : (G.edist v₀ w).toNat ≤ 2 := by
        have hcoe : ((G.edist v₀ w).toNat : ℕ∞) = G.edist v₀ w := ENat.natCast_toNat hntop
        have h2 : ((G.edist v₀ w).toNat : ℕ∞) ≤ (2 : ℕ) := by simpa [hcoe] using hed
        exact_mod_cast h2
      omega
    have hwalk : ∀ {a b : Fin n} (q : G.Walk a b), q.length ≤ 2 →
        b = a ∨ G.Adj a b ∨ ∃ u, G.Adj a u ∧ G.Adj u b := by
      intro a b q hq
      cases q with
      | nil => exact Or.inl rfl
      | cons h1 q1 =>
        cases q1 with
        | nil => exact Or.inr (Or.inl h1)
        | cons h2 q2 =>
          cases q2 with
          | nil => exact Or.inr (Or.inr ⟨_, h1, h2⟩)
          | cons _ _ => simp only [Walk.length_cons] at hq; omega
    rcases hwalk p hplen with rfl | h1 | ⟨u, h1, h2⟩
    · exact Finset.mem_insert_self v₀ _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
        ((G.mem_neighborFinset v₀ w).mpr h1))
    · by_cases hw : w = v₀
      · subst hw
        exact Finset.mem_insert_self v₀ _
      · apply Finset.mem_insert_of_mem
        apply Finset.mem_union_right
        refine Finset.mem_biUnion.mpr ⟨u, (G.mem_neighborFinset v₀ u).mpr h1, ?_⟩
        exact Finset.mem_erase.mpr ⟨hw, (G.mem_neighborFinset u w).mpr h2⟩
  have hcard_univ : n ≤ S.card := by
    simpa [Fintype.card_fin] using Finset.card_le_card huniv
  have hbi : ((G.neighborFinset v₀).biUnion (fun u => (G.neighborFinset u).erase v₀)).card ≤
      ∑ u ∈ G.neighborFinset v₀, ((G.neighborFinset u).erase v₀).card :=
    Finset.card_biUnion_le
  have hsum : ∑ u ∈ G.neighborFinset v₀, ((G.neighborFinset u).erase v₀).card ≤
      G.degree v₀ * (d - 1) := by
    calc ∑ u ∈ G.neighborFinset v₀, ((G.neighborFinset u).erase v₀).card
        ≤ ∑ _u ∈ G.neighborFinset v₀, (d - 1) := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hv0 : v₀ ∈ G.neighborFinset u :=
            (G.mem_neighborFinset u v₀).mpr ((G.mem_neighborFinset v₀ u).mp hu).symm
          rw [Finset.card_erase_of_mem hv0, SimpleGraph.card_neighborFinset_eq_degree]
          have := hdeg u
          omega
      _ = (G.neighborFinset v₀).card * (d - 1) := by simp
      _ = G.degree v₀ * (d - 1) := by rw [SimpleGraph.card_neighborFinset_eq_degree]
  have hS : S.card ≤ 1 + G.degree v₀ + G.degree v₀ * (d - 1) := by
    dsimp only [S]
    have h1 := Finset.card_insert_le v₀ (G.neighborFinset v₀ ∪
      (G.neighborFinset v₀).biUnion (fun u => (G.neighborFinset u).erase v₀))
    have h2 := Finset.card_union_le (G.neighborFinset v₀)
      ((G.neighborFinset v₀).biUnion (fun u => (G.neighborFinset u).erase v₀))
    rw [SimpleGraph.card_neighborFinset_eq_degree] at h2
    omega
  have hd0 : G.degree v₀ ≤ d := hdeg v₀
  have hmul : G.degree v₀ * (d - 1) ≤ d * (d - 1) := Nat.mul_le_mul_right (d - 1) hd0
  have hbound : 1 + d + d * (d - 1) = d ^ 2 + 1 := by
    cases d with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring
  omega

open scoped Classical in
theorem main (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (1 - ε) * √n ≤
        ((sInf {d | ∃ G : SimpleGraph (Fin n),
          G.CliqueFree 3 ∧ G.diam = 2 ∧ ∀ v, G.degree v ≤ d} : ℕ) : ℝ) := by
  by_cases hε1 : 1 ≤ ε
  · refine Filter.Eventually.of_forall fun n => ?_
    have h1 : (1 - ε) * √n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)
    exact h1.trans (Nat.cast_nonneg _)
  · push Not at hε1
    let N : ℕ := max 3 (Nat.ceil (1 / ε) + 2)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
    set S : Set ℕ := {d | ∃ G : SimpleGraph (Fin n),
      G.CliqueFree 3 ∧ G.diam = 2 ∧ ∀ v, G.degree v ≤ d}
    have hne : S.Nonempty := ⟨n, exists_star_witness hn3⟩
    obtain ⟨G, -, hdiam, hdeg⟩ := Nat.sInf_mem hne
    have hmoore : n ≤ (sInf S) ^ 2 + 1 :=
      card_le_sq_add_one_of_diam_two (by omega) G hdiam hdeg
    have hceil : 1 / ε ≤ (n : ℝ) - 1 := by
      have h1 : Nat.ceil (1 / ε) + 2 ≤ n := le_trans (le_max_right _ _) hn
      have h2 : (Nat.ceil (1 / ε) : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast h1
      linarith [Nat.le_ceil (1 / ε)]
    have hεn : 1 ≤ ε * (n : ℝ) := by
      have h1 : 1 / ε ≤ (n : ℝ) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hε.le
      rwa [mul_one_div_cancel hε.ne'] at h2
    have hsq : ((1 - ε) * √(n : ℝ)) ^ 2 ≤ ((sInf S : ℕ) : ℝ) ^ 2 := by
      have hmooreR : (n : ℝ) - 1 ≤ ((sInf S : ℕ) : ℝ) ^ 2 := by
        have h' : (n : ℝ) ≤ ((sInf S : ℕ) : ℝ) ^ 2 + 1 := by exact_mod_cast hmoore
        linarith
      have hdiff : (1 - ε) ^ 2 * (n : ℝ) ≤ (n : ℝ) - 1 := by
        have : (2 * ε - ε ^ 2) * (n : ℝ) ≥ 1 := by
          have h2e : 1 ≤ 2 - ε := by linarith
          have hmul : ε * (n : ℝ) ≤ (2 - ε) * (ε * (n : ℝ)) := by nlinarith
          nlinarith
        nlinarith
      calc ((1 - ε) * √(n : ℝ)) ^ 2
          = (1 - ε) ^ 2 * (√(n : ℝ)) ^ 2 := by ring
        _ = (1 - ε) ^ 2 * (n : ℝ) := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]
        _ ≤ (n : ℝ) - 1 := hdiff
        _ ≤ ((sInf S : ℕ) : ℝ) ^ 2 := hmooreR
    have hnonneg : 0 ≤ (1 - ε) * √(n : ℝ) :=
      mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    have hSnn : (0 : ℝ) ≤ ((sInf S : ℕ) : ℝ) := Nat.cast_nonneg (sInf S)
    nlinarith [sq_nonneg (((sInf S : ℕ) : ℝ) - (1 - ε) * √(n : ℝ))]

end Erdos133LowerBound
