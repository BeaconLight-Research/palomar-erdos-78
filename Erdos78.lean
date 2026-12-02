/-
Copyright 2026 Drew Garman / BeaconLight Research.
Licensed under the MIT License; see LICENSE.
-/
module

public import Erdos78.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic

@[expose] public section

namespace Erdos78

open Filter SimpleGraph

/-! ### Section 1: Clique characterization of `completeGraph (Fin k) ⊑ C` -/

private lemma completeGraph_isContained_iff {n k : ℕ} (C : SimpleGraph (Fin n)) :
    (completeGraph (Fin k)).IsContained C ↔
      ∃ s : Finset (Fin n), s.card = k ∧ ∀ u ∈ s, ∀ v ∈ s, u ≠ v → C.Adj u v := by
  constructor
  · rintro ⟨f⟩
    refine ⟨Finset.univ.image f, ?_, ?_⟩
    · have hfinj : Function.Injective (fun x : Fin k => f x) := fun _ _ h => f.injective h
      rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
    · intro u hu v hv huv
      rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
      have hij : i ≠ j := fun h => huv (congrArg f h)
      exact f.toHom.map_rel hij
  · rintro ⟨s, hs, hclique⟩
    let e : Fin k ↪o Fin n := s.orderEmbOfFin hs
    refine ⟨⟨⟨e, ?_⟩, e.injective⟩⟩
    intro i j hij
    exact hclique (e i) (Finset.orderEmbOfFin_mem s hs i)
      (e j) (Finset.orderEmbOfFin_mem s hs j) (fun h => hij (e.injective h))

/-! ### Section 2: Finite Ramsey theorem (nonemptiness of the Ramsey set) -/

private lemma ramsey_exists_aux :
    ∀ m k l : ℕ, k + l = m →
      ∃ N : ℕ, ∀ (C : SimpleGraph (Fin N)),
        (completeGraph (Fin k)).IsContained C ∨ (completeGraph (Fin l)).IsContained Cᶜ := by
  intro m
  induction m with
  | zero =>
    intro k l hkl
    have hk : k = 0 := by omega
    subst hk
    refine ⟨0, fun C => Or.inl ?_⟩
    rw [completeGraph_isContained_iff]
    exact ⟨∅, rfl, by simp⟩
  | succ m ih =>
    intro k l hkl
    rcases k with _ | k'
    · refine ⟨0, fun C => Or.inl ?_⟩
      rw [completeGraph_isContained_iff]
      exact ⟨∅, rfl, by simp⟩
    rcases l with _ | l'
    · refine ⟨0, fun C => Or.inr ?_⟩
      rw [completeGraph_isContained_iff]
      exact ⟨∅, rfl, by simp⟩
    obtain ⟨N₁, hN₁⟩ := ih k' (l' + 1) (by omega)
    obtain ⟨N₂, hN₂⟩ := ih (k' + 1) l' (by omega)
    refine ⟨N₁ + N₂ + 1, fun C => ?_⟩
    classical
    let v₀ : Fin (N₁ + N₂ + 1) := ⟨0, by omega⟩
    let rest : Finset (Fin (N₁ + N₂ + 1)) := Finset.univ.erase v₀
    let A : Finset (Fin (N₁ + N₂ + 1)) := rest.filter (fun v => C.Adj v₀ v)
    let B : Finset (Fin (N₁ + N₂ + 1)) := rest.filter (fun v => ¬ C.Adj v₀ v)
    have hrest : rest.card = N₁ + N₂ := by
      simp [rest, Finset.card_erase_of_mem]
    have hAB : A.card + B.card = N₁ + N₂ := by
      have hpart := Finset.card_filter_add_card_filter_not (s := rest) (p := fun v => C.Adj v₀ v)
      change A.card + B.card = rest.card at hpart
      omega
    rcases le_or_gt N₁ A.card with hA | hA
    · obtain ⟨A', hA'sub, hA'card⟩ := Finset.exists_subset_card_eq hA
      let e : Fin N₁ ↪o Fin (N₁ + N₂ + 1) := A'.orderEmbOfFin hA'card
      let C' : SimpleGraph (Fin N₁) := C.comap e
      rcases hN₁ C' with h1 | h2
      · left
        rw [completeGraph_isContained_iff] at h1 ⊢
        obtain ⟨s, hs, hcl⟩ := h1
        have hv₀_not_mem : v₀ ∉ s.image e := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
          have hiA : e i ∈ A := hA'sub (Finset.orderEmbOfFin_mem A' hA'card i)
          have hirest : e i ∈ rest := (Finset.mem_filter.mp hiA).1
          rw [hi] at hirest
          exact (Finset.mem_erase.mp hirest).1 rfl
        refine ⟨insert v₀ (s.image e), ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hv₀_not_mem,
            Finset.card_image_of_injective _ e.injective, hs]
        · intro u hu v hv huv
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · rcases Finset.mem_insert.mp hv with rfl | hv'
            · exact (huv rfl).elim
            · rcases Finset.mem_image.mp hv' with ⟨j, _, rfl⟩
              exact (Finset.mem_filter.mp (hA'sub (Finset.orderEmbOfFin_mem A' hA'card j))).2
          · rcases Finset.mem_insert.mp hv with rfl | hv'
            · rcases Finset.mem_image.mp hu' with ⟨i, _, rfl⟩
              exact (C.adj_comm _ _).mp
                (Finset.mem_filter.mp (hA'sub (Finset.orderEmbOfFin_mem A' hA'card i))).2
            · rcases Finset.mem_image.mp hu' with ⟨i, hi, rfl⟩
              rcases Finset.mem_image.mp hv' with ⟨j, hj, rfl⟩
              exact hcl i hi j hj (fun h => huv (congrArg e h))
      · right
        rw [completeGraph_isContained_iff] at h2 ⊢
        obtain ⟨s, hs, hcl⟩ := h2
        refine ⟨s.image e, ?_, ?_⟩
        · rw [Finset.card_image_of_injective _ e.injective, hs]
        · intro u hu v hv huv
          rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
          rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
          have hij : i ≠ j := fun h => huv (congrArg e h)
          have hcomp := hcl i hi j hj hij
          rw [SimpleGraph.compl_adj] at hcomp ⊢
          exact ⟨huv, hcomp.2⟩
    · have hB : N₂ ≤ B.card := by omega
      obtain ⟨B', hB'sub, hB'card⟩ := Finset.exists_subset_card_eq hB
      let e : Fin N₂ ↪o Fin (N₁ + N₂ + 1) := B'.orderEmbOfFin hB'card
      let C' : SimpleGraph (Fin N₂) := C.comap e
      rcases hN₂ C' with h1 | h2
      · left
        rw [completeGraph_isContained_iff] at h1 ⊢
        obtain ⟨s, hs, hcl⟩ := h1
        refine ⟨s.image e, ?_, ?_⟩
        · rw [Finset.card_image_of_injective _ e.injective, hs]
        · intro u hu v hv huv
          rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
          rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
          exact hcl i hi j hj (fun h => huv (congrArg e h))
      · right
        rw [completeGraph_isContained_iff] at h2 ⊢
        obtain ⟨s, hs, hcl⟩ := h2
        have hv₀_not_mem : v₀ ∉ s.image e := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
          have hiB : e i ∈ B := hB'sub (Finset.orderEmbOfFin_mem B' hB'card i)
          have hirest : e i ∈ rest := (Finset.mem_filter.mp hiB).1
          rw [hi] at hirest
          exact (Finset.mem_erase.mp hirest).1 rfl
        refine ⟨insert v₀ (s.image e), ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hv₀_not_mem,
            Finset.card_image_of_injective _ e.injective, hs]
        · intro u hu v hv huv
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · rcases Finset.mem_insert.mp hv with rfl | hv'
            · exact (huv rfl).elim
            · rcases Finset.mem_image.mp hv' with ⟨j, _, rfl⟩
              rw [SimpleGraph.compl_adj]
              exact ⟨huv, (Finset.mem_filter.mp (hB'sub (Finset.orderEmbOfFin_mem B' hB'card j))).2⟩
          · rcases Finset.mem_insert.mp hv with rfl | hv'
            · rcases Finset.mem_image.mp hu' with ⟨i, _, rfl⟩
              rw [SimpleGraph.compl_adj]
              refine ⟨huv, fun h => ?_⟩
              exact (Finset.mem_filter.mp (hB'sub (Finset.orderEmbOfFin_mem B' hB'card i))).2
                ((C.adj_comm _ _).mp h)
            · rcases Finset.mem_image.mp hu' with ⟨i, hi, rfl⟩
              rcases Finset.mem_image.mp hv' with ⟨j, hj, rfl⟩
              have hij : i ≠ j := fun h => huv (congrArg e h)
              have hcomp := hcl i hi j hj hij
              rw [SimpleGraph.compl_adj] at hcomp ⊢
              exact ⟨huv, hcomp.2⟩

private lemma ramsey_set_nonempty (k : ℕ) :
    { n : ℕ | ∀ (C : SimpleGraph (Fin n)),
      (completeGraph (Fin k)).IsContained C ∨ (completeGraph (Fin k)).IsContained Cᶜ }.Nonempty :=
  ramsey_exists_aux (k + k) k k rfl

private lemma lt_diagonalRamsey_of_counterexample {n k : ℕ}
    (C : SimpleGraph (Fin n))
    (h1 : ¬ (completeGraph (Fin k)).IsContained C)
    (h2 : ¬ (completeGraph (Fin k)).IsContained Cᶜ) :
    n < SimpleGraph.diagonalRamsey k := by
  unfold SimpleGraph.diagonalRamsey SimpleGraph.classicalRamsey SimpleGraph.graphRamsey
  have hne := ramsey_set_nonempty k
  have hmem := Nat.sInf_mem hne
  by_contra hle
  push Not at hle
  let m := sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)),
    (completeGraph (Fin k)).IsContained C ∨ (completeGraph (Fin k)).IsContained Cᶜ }
  change m ≤ n at hle
  let ι : Fin m ↪ Fin n := Fin.castLEEmb hle
  let C' : SimpleGraph (Fin m) := C.comap ι
  rcases hmem C' with hc1 | hc2
  · apply h1
    rw [completeGraph_isContained_iff] at hc1 ⊢
    obtain ⟨s, hs, hcl⟩ := hc1
    refine ⟨s.image ι, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ ι.injective, hs]
    · intro u hu v hv huv
      rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
      exact hcl i hi j hj (fun h => huv (congrArg ι h))
  · apply h2
    rw [completeGraph_isContained_iff] at hc2 ⊢
    obtain ⟨s, hs, hcl⟩ := hc2
    refine ⟨s.image ι, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ ι.injective, hs]
    · intro u hu v hv huv
      rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
      have hcomp := hcl i hi j hj (fun h => huv (congrArg ι h))
      rw [SimpleGraph.compl_adj] at hcomp ⊢
      exact ⟨huv, hcomp.2⟩

/-! ### Section 3: Erdős (1947) counting lower bound -/

private def upperEdges (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => p.1 < p.2)

private lemma card_upperEdges (n : ℕ) : (upperEdges n).card = n.choose 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hsplit : upperEdges (n + 1) =
        (upperEdges n).image (fun p => (p.1.castSucc, p.2.castSucc)) ∪
        (Finset.univ : Finset (Fin n)).image (fun i => (i.castSucc, Fin.last n)) := by
      ext ⟨u, v⟩
      simp only [upperEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · intro huv
        by_cases hv : v = Fin.last n
        · subst hv
          right
          refine ⟨u.castPred (ne_of_lt huv), ?_, rfl⟩
          exact Fin.castSucc_castPred u (ne_of_lt huv)
        · left
          have hu_ne : u ≠ Fin.last n := by
            intro h
            subst h
            exact not_lt_of_ge (Fin.le_last v) huv
          refine ⟨(u.castPred hu_ne, v.castPred hv), ?_,
            Fin.castSucc_castPred u hu_ne, Fin.castSucc_castPred v hv⟩
          rw [← Fin.castSucc_lt_castSucc_iff, Fin.castSucc_castPred, Fin.castSucc_castPred]
          exact huv
      · rintro (⟨⟨a, b⟩, hab, rfl, rfl⟩ | ⟨a, rfl, rfl⟩)
        · exact Fin.castSucc_lt_castSucc_iff.mpr hab
        · exact Fin.castSucc_lt_last a
    have hdisj : Disjoint
        ((upperEdges n).image (fun p => (p.1.castSucc, p.2.castSucc)))
        ((Finset.univ : Finset (Fin n)).image (fun i => (i.castSucc, Fin.last n))) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨⟨a, b⟩, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨c, _, hc⟩
      have hlast : b.castSucc = Fin.last n := (congrArg Prod.snd hc).symm
      exact (ne_of_lt (Fin.castSucc_lt_last b)) hlast
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    have hinj1 : Function.Injective (fun p : Fin n × Fin n => (p.1.castSucc, p.2.castSucc)) := by
      intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      simp only [Prod.mk.injEq, Fin.castSucc_inj] at h
      exact Prod.ext h.1 h.2
    have hinj2 : Function.Injective (fun i : Fin n => (i.castSucc, Fin.last n)) := by
      intro a b h
      simp only [Prod.mk.injEq, Fin.castSucc_inj] at h
      exact h.1
    rw [Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2,
      ih, Finset.card_univ, Fintype.card_fin]
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private def edgesOn {n : ℕ} (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (upperEdges n).filter (fun p => p.1 ∈ S ∧ p.2 ∈ S)

private lemma edgesOn_subset {n : ℕ} (S : Finset (Fin n)) : edgesOn S ⊆ upperEdges n :=
  Finset.filter_subset _ _

private lemma card_edgesOn {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k) :
    (edgesOn S).card = k.choose 2 := by
  let e : Fin k ↪o Fin n := S.orderEmbOfFin hS
  have heq : edgesOn S = (upperEdges k).image (fun p => (e p.1, e p.2)) := by
    ext ⟨u, v⟩
    simp only [edgesOn, upperEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨huv, hu, hv⟩
      have hu' : u ∈ Set.range e := by
        simpa [e, Finset.range_orderEmbOfFin] using hu
      have hv' : v ∈ Set.range e := by
        simpa [e, Finset.range_orderEmbOfFin] using hv
      rcases hu' with ⟨i, rfl⟩
      rcases hv' with ⟨j, rfl⟩
      exact ⟨(i, j), e.lt_iff_lt.mp huv, rfl, rfl⟩
    · rintro ⟨⟨i, j⟩, hij, rfl, rfl⟩
      exact ⟨e.lt_iff_lt.mpr hij,
        Finset.orderEmbOfFin_mem S hS i,
        Finset.orderEmbOfFin_mem S hS j⟩
  have hinj : Function.Injective (fun p : Fin k × Fin k => (e p.1, e p.2)) := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (e.injective h.1) (e.injective h.2)
  rw [heq, Finset.card_image_of_injective _ hinj, card_upperEdges]

private def graphOfEdges {n : ℕ} (G : Finset (Fin n × Fin n)) (hG : G ⊆ upperEdges n) :
    SimpleGraph (Fin n) where
  Adj u v := (u, v) ∈ G ∨ (v, u) ∈ G
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    rcases h with h | h
    · exact lt_irrefl u (Finset.mem_filter.mp (hG h)).2
    · exact lt_irrefl u (Finset.mem_filter.mp (hG h)).2⟩

private lemma card_powerset_superset {α : Type*} [DecidableEq α] (U A : Finset α) (hA : A ⊆ U) :
    (U.powerset.filter (fun G => A ⊆ G)).card = 2 ^ (U.card - A.card) := by
  have heq : U.powerset.filter (fun G => A ⊆ G) =
      (U \ A).powerset.image (fun H => A ∪ H) := by
    ext G
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨hGU, hAG⟩
      refine ⟨G \ A, Finset.sdiff_subset_sdiff hGU (Finset.Subset.refl A), ?_⟩
      exact Finset.union_sdiff_of_subset hAG
    · rintro ⟨H, hH, rfl⟩
      refine ⟨Finset.union_subset hA (hH.trans Finset.sdiff_subset), Finset.subset_union_left⟩
  rw [heq, Finset.card_image_of_injOn]
  · rw [Finset.card_powerset, Finset.card_sdiff_of_subset hA]
  · intro H₁ hH₁ H₂ hH₂ heq'
    dsimp only at heq'
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff] at hH₁ hH₂
    have hd1 : Disjoint A H₁ := Finset.disjoint_sdiff.mono_right hH₁
    have hd2 : Disjoint A H₂ := Finset.disjoint_sdiff.mono_right hH₂
    calc H₁ = (A ∪ H₁) \ A := (Finset.union_sdiff_cancel_left hd1).symm
      _ = (A ∪ H₂) \ A := by rw [heq']
      _ = H₂ := Finset.union_sdiff_cancel_left hd2

private lemma card_powerset_disjoint {α : Type*} [DecidableEq α] (U A : Finset α) (hA : A ⊆ U) :
    (U.powerset.filter (fun G => Disjoint A G)).card = 2 ^ (U.card - A.card) := by
  have heq : U.powerset.filter (fun G => Disjoint A G) = (U \ A).powerset := by
    ext G
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩⟩
  rw [heq, Finset.card_powerset, Finset.card_sdiff_of_subset hA]

private lemma erdos_1947_counting {n k : ℕ} (hbound : 2 * n.choose k < 2 ^ k.choose 2) :
    n < SimpleGraph.diagonalRamsey k := by
  let U := upperEdges n
  let cliqueBad (S : Finset (Fin n)) := U.powerset.filter (fun G => edgesOn S ⊆ G)
  let indepBad (S : Finset (Fin n)) := U.powerset.filter (fun G => Disjoint (edgesOn S) G)
  let allBad := ((Finset.univ : Finset (Fin n)).powersetCard k).biUnion
    (fun S => cliqueBad S ∪ indepBad S)
  have hbad_lt : allBad.card < U.powerset.card := by
    rcases lt_or_ge n k with hnk | hkn
    · have hempty : ((Finset.univ : Finset (Fin n)).powersetCard k) = ∅ := by
        rw [Finset.powersetCard_eq_empty]
        simp [hnk]
      simp [allBad, hempty, Finset.card_powerset]
    · have hle_edges : k.choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 hkn
      have hcard_allBad : allBad.card ≤
          n.choose k * (2 * 2 ^ (n.choose 2 - k.choose 2)) := by
        calc allBad.card
            ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
                (cliqueBad S ∪ indepBad S).card := Finset.card_biUnion_le
          _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
                (2 * 2 ^ (n.choose 2 - k.choose 2)) := by
              apply Finset.sum_le_sum
              intro S hS
              have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
              have h1 := card_powerset_superset U (edgesOn S) (edgesOn_subset S)
              have h2 := card_powerset_disjoint U (edgesOn S) (edgesOn_subset S)
              rw [card_upperEdges, card_edgesOn S hScard] at h1 h2
              calc (cliqueBad S ∪ indepBad S).card
                  ≤ (cliqueBad S).card + (indepBad S).card := Finset.card_union_le _ _
                _ = 2 * 2 ^ (n.choose 2 - k.choose 2) := by rw [h1, h2]; ring
          _ = n.choose k * (2 * 2 ^ (n.choose 2 - k.choose 2)) := by
              rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
                smul_eq_mul]
      calc allBad.card
          ≤ n.choose k * (2 * 2 ^ (n.choose 2 - k.choose 2)) := hcard_allBad
        _ = (2 * n.choose k) * 2 ^ (n.choose 2 - k.choose 2) := by ring
        _ < 2 ^ k.choose 2 * 2 ^ (n.choose 2 - k.choose 2) :=
            Nat.mul_lt_mul_of_pos_right hbound (by positivity)
        _ = 2 ^ (k.choose 2 + (n.choose 2 - k.choose 2)) := (pow_add 2 _ _).symm
        _ = 2 ^ n.choose 2 := by rw [Nat.add_sub_of_le hle_edges]
        _ = U.powerset.card := by rw [Finset.card_powerset, card_upperEdges]
  have hsub : allBad ⊆ U.powerset := by
    intro G hG
    simp only [allBad, Finset.mem_biUnion, Finset.mem_union, cliqueBad, indepBad,
      Finset.mem_filter] at hG
    rcases hG with ⟨_, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> exact h1
  have hne : (U.powerset \ allBad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hcard_sdiff := Finset.card_sdiff_of_subset hsub
    rw [hemp, Finset.card_empty] at hcard_sdiff
    omega
  obtain ⟨G, hG⟩ := hne
  rw [Finset.mem_sdiff, Finset.mem_powerset] at hG
  obtain ⟨hGU, hGnot⟩ := hG
  apply lt_diagonalRamsey_of_counterexample (graphOfEdges G hGU)
  · rw [completeGraph_isContained_iff]
    rintro ⟨S, hS, hcl⟩
    apply hGnot
    simp only [allBad, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    refine ⟨S, hS, Finset.mem_union_left _ ?_⟩
    simp only [cliqueBad, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨hGU, fun ⟨u, v⟩ huv => ?_⟩
    simp only [edgesOn, upperEdges, Finset.mem_filter, Finset.mem_univ, true_and] at huv
    rcases hcl u huv.2.1 v huv.2.2 (ne_of_lt huv.1) with h1 | h2
    · exact h1
    · exfalso
      have hvu : v < u := (Finset.mem_filter.mp (hGU h2)).2
      exact lt_asymm huv.1 hvu
  · rw [completeGraph_isContained_iff]
    rintro ⟨S, hS, hcl⟩
    apply hGnot
    simp only [allBad, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    refine ⟨S, hS, Finset.mem_union_right _ ?_⟩
    simp only [indepBad, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨hGU, Finset.disjoint_left.mpr fun ⟨u, v⟩ huv hGuv => ?_⟩
    simp only [edgesOn, upperEdges, Finset.mem_filter, Finset.mem_univ, true_and] at huv
    have hcomp := hcl u huv.2.1 v huv.2.2 (ne_of_lt huv.1)
    rw [SimpleGraph.compl_adj] at hcomp
    exact hcomp.2 (Or.inl hGuv)

/-! ### Section 4: Arithmetic for `k ≥ 3` and main theorems -/

private lemma two_pow_add_two_lt_factorial_sq : ∀ k : ℕ, 4 ≤ k → 2 ^ (k + 2) < (k.factorial) ^ 2 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    calc 2 ^ (k + 1 + 2)
        = 2 * 2 ^ (k + 2) := by ring
      _ < 2 * (k.factorial) ^ 2 := by omega
      _ ≤ (k + 1) ^ 2 * (k.factorial) ^ 2 := by
          apply Nat.mul_le_mul_right
          nlinarith
      _ = ((k + 1).factorial) ^ 2 := by
          rw [Nat.factorial_succ]
          ring

theorem erdos_1947_proved (k : ℕ) (hk : 3 ≤ k) :
    (Real.sqrt 2) ^ k < (SimpleGraph.diagonalRamsey k : ℝ) := by
  rcases eq_or_lt_of_le hk with rfl | hk4
  · have h3 : 3 < SimpleGraph.diagonalRamsey 3 :=
      erdos_1947_counting (n := 3) (k := 3) (by decide)
    have h4 : (4 : ℝ) ≤ (SimpleGraph.diagonalRamsey 3 : ℝ) := by exact_mod_cast h3
    have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hlt : (Real.sqrt 2) ^ 3 < 4 := by
      have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      have hlt2 : Real.sqrt 2 < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      calc (Real.sqrt 2) ^ 3 = (Real.sqrt 2) ^ 2 * Real.sqrt 2 := by ring
        _ = 2 * Real.sqrt 2 := by rw [hsq]
        _ < 2 * 2 := by linarith
        _ = 4 := by norm_num
    linarith
  · have hk4' : 4 ≤ k := hk4
    let n : ℕ := ⌊(Real.sqrt 2) ^ k⌋₊
    have hpow_nonneg : 0 ≤ (Real.sqrt 2) ^ k := pow_nonneg (Real.sqrt_nonneg 2) k
    have hn_le : (n : ℝ) ≤ (Real.sqrt 2) ^ k := Nat.floor_le hpow_nonneg
    have hlt_n1 : (Real.sqrt 2) ^ k < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hn_sq : n ^ 2 ≤ 2 ^ k := by
      have hr : ((n ^ 2 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
        push_cast
        calc (n : ℝ) ^ 2 ≤ ((Real.sqrt 2) ^ k) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le 2
          _ = ((Real.sqrt 2) ^ 2) ^ k := by rw [← pow_mul, mul_comm, pow_mul]
          _ = (2 : ℝ) ^ k := by rw [Real.sq_sqrt (by norm_num)]
      exact_mod_cast hr
    have hchoose : n.choose k * k.factorial ≤ n ^ k := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n k
    have hfact_pos : 0 < k.factorial := Nat.factorial_pos k
    have h2choose : 2 * n.choose k < 2 ^ k.choose 2 := by
      suffices h : (2 * n.choose k * k.factorial) ^ 2 < (2 ^ k.choose 2 * k.factorial) ^ 2 by
        have h1 : 2 * n.choose k * k.factorial < 2 ^ k.choose 2 * k.factorial := by
          by_contra hle
          push Not at hle
          exact absurd (Nat.pow_le_pow_left hle 2) (not_le_of_gt h)
        exact Nat.lt_of_mul_lt_mul_right h1
      have hchoose2 : 2 * k.choose 2 = k * (k - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
      calc (2 * n.choose k * k.factorial) ^ 2
          = 4 * (n.choose k * k.factorial) ^ 2 := by ring
        _ ≤ 4 * (n ^ k) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hchoose 2)
        _ = 4 * (n ^ 2) ^ k := by rw [← pow_mul, mul_comm k 2, pow_mul]
        _ ≤ 4 * (2 ^ k) ^ k := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hn_sq k)
        _ = 2 ^ (k * k + 2) := by rw [← pow_mul]; ring
        _ = 2 ^ (k * (k - 1)) * 2 ^ (k + 2) := by
            rw [← pow_add]
            congr 1
            have : k * (k - 1) + k = k * k := by
              cases k with
              | zero => omega
              | succ m => simp [Nat.mul_succ]
            omega
        _ < 2 ^ (k * (k - 1)) * (k.factorial) ^ 2 :=
            Nat.mul_lt_mul_of_pos_left (two_pow_add_two_lt_factorial_sq k hk4') (by positivity)
        _ = 2 ^ (2 * k.choose 2) * (k.factorial) ^ 2 := by rw [hchoose2]
        _ = (2 ^ k.choose 2 * k.factorial) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm (k.choose 2) 2]
    have hlt_ram : n < SimpleGraph.diagonalRamsey k := erdos_1947_counting h2choose
    have hle_ram : (n : ℝ) + 1 ≤ (SimpleGraph.diagonalRamsey k : ℝ) := by exact_mod_cast hlt_ram
    linarith

theorem nonconstructive_proved :
    ∃ C > (1 : ℝ), ∀ᶠ k in atTop, C ^ k < (SimpleGraph.diagonalRamsey k : ℝ) := by
  refine ⟨Real.sqrt 2, ?_, Filter.eventually_atTop.mpr ⟨3, erdos_1947_proved⟩⟩
  show (1 : ℝ) < Real.sqrt 2
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

end Erdos78
