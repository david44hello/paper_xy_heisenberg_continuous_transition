-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

@[expose] public section

/-!
# Finite Trifurcation Counting Lemma

In a finite graph `G` with a boundary vertex set `B` and a family `S` of pairwise disjoint,
nonempty, internally connected blocks disjoint from `B`, if deleting any block `b ∈ S` splits
the connected component of `b` in `G` into at least three pieces meeting `B`, then
`S.card ≤ B.card` (and `S.card + 2 ≤ B.card` whenever `S` is nonempty).
-/

namespace XYHeisenberg

section Definitions

variable {V : Type*}

/-- Graph obtained from `G` by deleting all vertices in `A` (making vertices of `A` isolated). -/
def deleteSet (G : SimpleGraph V) (A : Finset V) : SimpleGraph V where
  Adj u v := u ∉ A ∧ v ∉ A ∧ G.Adj u v
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => G.ne_of_adj h.2.2 rfl⟩

/-- Graph obtained from `G` by keeping only edges with both endpoints inside `A`. -/
def restrictSet (G : SimpleGraph V) (A : Finset V) : SimpleGraph V where
  Adj u v := u ∈ A ∧ v ∈ A ∧ G.Adj u v
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => G.ne_of_adj h.2.2 rfl⟩

/-- `b` is a nonempty internally connected block of `G`. -/
def IsConnectedBlock (G : SimpleGraph V) (b : Finset V) : Prop :=
  b.Nonempty ∧ ∀ u ∈ b, ∀ v ∈ b, (restrictSet G b).Reachable u v

/-- Deleting `b` splits the component of `b` in `G` into at least three pieces meeting `B`. -/
def IsTrifurcationBlock (G : SimpleGraph V) (B b : Finset V) : Prop :=
  ∃ x₁ ∈ B, ∃ x₂ ∈ B, ∃ x₃ ∈ B,
    (∃ u ∈ b, G.Reachable u x₁) ∧
    (∃ u ∈ b, G.Reachable u x₂) ∧
    (∃ u ∈ b, G.Reachable u x₃) ∧
    ¬ (deleteSet G b).Reachable x₁ x₂ ∧
    ¬ (deleteSet G b).Reachable x₁ x₃ ∧
    ¬ (deleteSet G b).Reachable x₂ x₃

end Definitions

section WalkHelpers

variable {V : Type*}

lemma restrictSet_le (G : SimpleGraph V) (A : Finset V) : restrictSet G A ≤ G :=
  fun _ _ h => h.2.2

lemma deleteSet_le (G : SimpleGraph V) (A : Finset V) : deleteSet G A ≤ G :=
  fun _ _ h => h.2.2

lemma restrictSet_le_deleteSet (G : SimpleGraph V) {b A : Finset V} (hd : Disjoint b A) :
    restrictSet G b ≤ deleteSet G A :=
  fun _ _ h => ⟨Finset.disjoint_left.mp hd h.1, Finset.disjoint_left.mp hd h.2.1, h.2.2⟩

lemma not_mem_of_deleteSet_reachable {G : SimpleGraph V} {A : Finset V} {u v : V}
    (hr : (deleteSet G A).Reachable u v) (hv : v ∉ A) : u ∉ A := by
  obtain ⟨p⟩ := hr
  cases p with
  | nil => exact hv
  | cons h _ => exact h.1

lemma walk_suffix_avoiding_aux {G : SimpleGraph V} {A : Finset V} {u x : V}
    (p : G.Walk u x) (hx : x ∉ A) :
    (∃ u' ∈ A, ∃ w ∉ A, G.Adj u' w ∧ (deleteSet G A).Reachable w x) ∨
      (deleteSet G A).Reachable u x := by
  induction p with
  | nil => exact Or.inr (SimpleGraph.Reachable.refl _)
  | @cons u v _ h q ih =>
    rcases ih hx with hfound | hreach
    · exact Or.inl hfound
    · have hv : v ∉ A := not_mem_of_deleteSet_reachable hreach hx
      by_cases hu : u ∈ A
      · exact Or.inl ⟨u, hu, v, hv, h, hreach⟩
      · have hadj : (deleteSet G A).Adj u v := ⟨hu, hv, h⟩
        exact Or.inr (hadj.reachable.trans hreach)

lemma walk_suffix_avoiding {G : SimpleGraph V} {A : Finset V} {u x : V}
    (hr : G.Reachable u x) (hu : u ∈ A) (hx : x ∉ A) :
    ∃ u' ∈ A, ∃ w ∉ A, G.Adj u' w ∧ (deleteSet G A).Reachable w x := by
  obtain ⟨p⟩ := hr
  rcases walk_suffix_avoiding_aux p hx with hfound | hreach
  · exact hfound
  · exact absurd hu (not_mem_of_deleteSet_reachable hreach hx)

lemma walk_prefix_avoiding {G : SimpleGraph V} {A : Finset V} {u v : V}
    (hr : G.Reachable u v) (hu : u ∉ A) (hv : v ∈ A) :
    ∃ w ∉ A, ∃ z ∈ A, (deleteSet G A).Reachable u w ∧ G.Adj w z := by
  obtain ⟨z, hz, w, hw, hadj, hreach⟩ := walk_suffix_avoiding hr.symm hv hu
  exact ⟨w, hw, z, hz, hreach.symm, hadj.symm⟩

/-- If a walk in `G \ b` reaches `x`, and `x` is not reachable from `v₀ ∈ b₀` in `G \ b`
where `b₀` is connected and disjoint from `b`, then the walk avoids `b₀`. -/
lemma reachable_deleteSet_of_disjoint_block {G : SimpleGraph V} {b b₀ : Finset V} {v₀ w x : V}
    (hb₀_conn : IsConnectedBlock G b₀) (hdisj : Disjoint b₀ b) (hv₀ : v₀ ∈ b₀)
    (hr : (deleteSet G b).Reachable w x) (hno : ¬ (deleteSet G b).Reachable v₀ x) :
    (deleteSet G b₀).Reachable w x := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a c y h q ih =>
    have hq_reach : (deleteSet G b).Reachable c y := ⟨q⟩
    have ha_not : a ∉ b₀ := by
      intro ha
      have hva : (deleteSet G b).Reachable v₀ a :=
        SimpleGraph.Reachable.mono (restrictSet_le_deleteSet G hdisj) (hb₀_conn.2 v₀ hv₀ a ha)
      exact hno (hva.trans (h.reachable.trans hq_reach))
    have hc_not : c ∉ b₀ := by
      intro hc
      have hvc : (deleteSet G b).Reachable v₀ c :=
        SimpleGraph.Reachable.mono (restrictSet_le_deleteSet G hdisj) (hb₀_conn.2 v₀ hv₀ c hc)
      exact hno (hvc.trans hq_reach)
    have hadj : (deleteSet G b₀).Adj a c := ⟨ha_not, hc_not, h.2.2⟩
    exact hadj.reachable.trans (ih hno)

end WalkHelpers

section MainInduction

open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Contract `b₀` to a chosen representative `v₀ ∈ b₀` adjacent to all neighbors of `b₀` in `C`,
keeping only edges inside `C` and these contracted edges. -/
private def contractedGraph (G : SimpleGraph V) (C b₀ : Finset V) (v₀ : V)
    (hv₀ : v₀ ∉ C) : SimpleGraph V where
  Adj u w :=
    (u ∈ C ∧ w ∈ C ∧ G.Adj u w) ∨
    (u = v₀ ∧ w ∈ C ∧ ∃ z ∈ b₀, G.Adj z w) ∨
    (w = v₀ ∧ u ∈ C ∧ ∃ z ∈ b₀, G.Adj z u)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨hu, hw, hG⟩ | ⟨hu, hw, hz⟩ | ⟨hw, hu, hz⟩
    · exact Or.inl ⟨hw, hu, hG.symm⟩
    · exact Or.inr (Or.inr ⟨hu, hw, hz⟩)
    · exact Or.inr (Or.inl ⟨hw, hu, hz⟩)⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨_, _, hG⟩ | ⟨hu, hC, _⟩ | ⟨hu, hC, _⟩
    · exact G.ne_of_adj hG rfl
    · exact hv₀ (hu ▸ hC)
    · exact hv₀ (hu ▸ hC)⟩

omit [DecidableEq V] in
private lemma contractedGraph_reachable_of_comp {G : SimpleGraph V} {b₀ C : Finset V} {v₀ x : V}
    (hv₀ : v₀ ∉ C) (hC : C = Finset.univ.filter (fun y => (deleteSet G b₀).Reachable x y))
    {u w : V} (hu : u ∈ C) (hr : (deleteSet G b₀).Reachable u w) :
    (contractedGraph G C b₀ v₀ hv₀).Reachable u w := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a c _ h q ih =>
    have hxa : (deleteSet G b₀).Reachable x a := by
      rw [hC, Finset.mem_filter] at hu
      exact hu.2
    have hc : c ∈ C := by
      rw [hC, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hxa.trans h.reachable⟩
    have hadj : (contractedGraph G C b₀ v₀ hv₀).Adj a c := Or.inl ⟨hu, hc, h.2.2⟩
    exact hadj.reachable.trans (ih hc)

omit [Fintype V] [DecidableEq V] in
private lemma deleteSet_contractedGraph_lift {G : SimpleGraph V} {b₀ C b : Finset V} {v₀ : V}
    (hv₀ : v₀ ∉ C) (hb₀_conn : IsConnectedBlock G b₀) (hdisj : Disjoint b₀ b) (hv₀_mem : v₀ ∈ b₀)
    {u w : V} (hr : (deleteSet (contractedGraph G C b₀ v₀ hv₀) b).Reachable u w) :
    (deleteSet G b).Reachable u w := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a c _ h q ih =>
    have hstep : (deleteSet G b).Reachable a c := by
      rcases h with ⟨ha_not, hc_not, hG⟩
      rcases hG with ⟨_, _, hAdj⟩ | ⟨ha_eq, _, z, hz, hAdj⟩ | ⟨hc_eq, _, z, hz, hAdj⟩
      · have hadj : (deleteSet G b).Adj a c := ⟨ha_not, hc_not, hAdj⟩
        exact hadj.reachable
      · rw [ha_eq]
        have hz_not : z ∉ b := Finset.disjoint_left.mp hdisj hz
        have hvz : (deleteSet G b).Reachable v₀ z :=
          SimpleGraph.Reachable.mono (restrictSet_le_deleteSet G hdisj) (hb₀_conn.2 v₀ hv₀_mem z hz)
        have hzc : (deleteSet G b).Adj z c := ⟨hz_not, hc_not, hAdj⟩
        exact hvz.trans hzc.reachable
      · rw [hc_eq]
        have hz_not : z ∉ b := Finset.disjoint_left.mp hdisj hz
        have hzv : (deleteSet G b).Reachable z v₀ :=
          SimpleGraph.Reachable.mono (restrictSet_le_deleteSet G hdisj) (hb₀_conn.2 z hz v₀ hv₀_mem)
        have haz : (deleteSet G b).Adj a z := ⟨ha_not, hz_not, hAdj.symm⟩
        exact haz.reachable.trans hzv
    exact hstep.trans ih

/-- Core per-component bound: if all blocks in a nonempty family `S` lie in the same connected
component of `G`, then the boundary vertices in that component number at least `S.card + 2`. -/
theorem card_blocks_add_two_le_of_same_component
    (G : SimpleGraph V) (B : Finset V) (S : Finset (Finset V))
    (hS_ne : S.Nonempty)
    (hS_conn : ∀ b ∈ S, IsConnectedBlock G b)
    (hS_disj_B : ∀ b ∈ S, Disjoint b B)
    (hS_pw : (S : Set (Finset V)).PairwiseDisjoint id)
    (hS_trif : ∀ b ∈ S, IsTrifurcationBlock G B b)
    (hS_same : ∀ b₁ ∈ S, ∀ b₂ ∈ S, ∀ u ∈ b₁, ∀ v ∈ b₂, G.Reachable u v) :
    S.card + 2 ≤ (B.filter (fun x => ∃ b ∈ S, ∃ u ∈ b, G.Reachable u x)).card := by
  suffices h : ∀ n : ℕ, ∀ (G : SimpleGraph V) (B : Finset V) (S : Finset (Finset V)),
      S.card = n →
      S.Nonempty →
      (∀ b ∈ S, IsConnectedBlock G b) →
      (∀ b ∈ S, Disjoint b B) →
      (S : Set (Finset V)).PairwiseDisjoint id →
      (∀ b ∈ S, IsTrifurcationBlock G B b) →
      (∀ b₁ ∈ S, ∀ b₂ ∈ S, ∀ u ∈ b₁, ∀ v ∈ b₂, G.Reachable u v) →
      S.card + 2 ≤ (B.filter (fun x => ∃ b ∈ S, ∃ u ∈ b, G.Reachable u x)).card by
    exact h S.card G B S rfl hS_ne hS_conn hS_disj_B hS_pw hS_trif hS_same
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G B S hcard hS_ne hS_conn hS_disj_B hS_pw hS_trif hS_same
    obtain ⟨b₀, hb₀⟩ := hS_ne
    obtain ⟨v₀, hv₀⟩ := (hS_conn b₀ hb₀).1
    set B_C : Finset V := B.filter (fun x => ∃ b ∈ S, ∃ u ∈ b, G.Reachable u x)
    set S' : Finset (Finset V) := S.erase b₀
    set comp : V → Finset V := fun x => Finset.univ.filter (fun y => (deleteSet G b₀).Reachable x y)
    set 𝒞 : Finset (Finset V) := B_C.image comp
    have hBC_not_b₀ : ∀ x ∈ B_C, x ∉ b₀ := fun x hx =>
      Finset.disjoint_right.mp (hS_disj_B b₀ hb₀) (Finset.mem_filter.mp hx).1
    have h𝒞_not_v₀ : ∀ C ∈ 𝒞, v₀ ∉ C := by
      intro C hC hv₀C
      rcases Finset.mem_image.mp hC with ⟨x, hx, rfl⟩
      have hreach : (deleteSet G b₀).Reachable x v₀ := (Finset.mem_filter.mp hv₀C).2
      exact absurd hv₀ (not_mem_of_deleteSet_reachable hreach.symm (hBC_not_b₀ x hx))
    have h𝒞_pw : (𝒞 : Set (Finset V)).PairwiseDisjoint id := by
      intro C₁ hC₁ C₂ hC₂ hne
      rcases Finset.mem_image.mp hC₁ with ⟨x₁, _, rfl⟩
      rcases Finset.mem_image.mp hC₂ with ⟨x₂, _, rfl⟩
      change Disjoint (comp x₁) (comp x₂)
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      have hr₁ : (deleteSet G b₀).Reachable x₁ y := (Finset.mem_filter.mp hy₁).2
      have hr₂ : (deleteSet G b₀).Reachable x₂ y := (Finset.mem_filter.mp hy₂).2
      have h12 : (deleteSet G b₀).Reachable x₁ x₂ := hr₁.trans hr₂.symm
      apply hne
      ext z
      simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h12.symm.trans h, fun h => h12.trans h⟩
    have h𝒞_card : 3 ≤ 𝒞.card := by
      obtain ⟨y₁, hy₁, y₂, hy₂, y₃, hy₃, hr₁, hr₂, hr₃, h12, h13, h23⟩ := hS_trif b₀ hb₀
      have hy₁C : y₁ ∈ B_C := Finset.mem_filter.mpr ⟨hy₁, b₀, hb₀, hr₁⟩
      have hy₂C : y₂ ∈ B_C := Finset.mem_filter.mpr ⟨hy₂, b₀, hb₀, hr₂⟩
      have hy₃C : y₃ ∈ B_C := Finset.mem_filter.mpr ⟨hy₃, b₀, hb₀, hr₃⟩
      have hne12 : comp y₁ ≠ comp y₂ := by
        intro heq
        have : y₂ ∈ comp y₁ := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl _⟩
        exact h12 (Finset.mem_filter.mp this).2
      have hne13 : comp y₁ ≠ comp y₃ := by
        intro heq
        have : y₃ ∈ comp y₁ := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl _⟩
        exact h13 (Finset.mem_filter.mp this).2
      have hne23 : comp y₂ ≠ comp y₃ := by
        intro heq
        have : y₃ ∈ comp y₂ := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl _⟩
        exact h23 (Finset.mem_filter.mp this).2
      have hsub : ({comp y₁, comp y₂, comp y₃} : Finset (Finset V)) ⊆ 𝒞 := by
        intro C hC
        simp only [Finset.mem_insert, Finset.mem_singleton] at hC
        rcases hC with rfl | rfl | rfl
        · exact Finset.mem_image_of_mem comp hy₁C
        · exact Finset.mem_image_of_mem comp hy₂C
        · exact Finset.mem_image_of_mem comp hy₃C
      have hcard3 : ({comp y₁, comp y₂, comp y₃} : Finset (Finset V)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hne23]
        · simp [hne12, hne13]
      calc 3 = ({comp y₁, comp y₂, comp y₃} : Finset (Finset V)).card := hcard3.symm
        _ ≤ 𝒞.card := Finset.card_le_card hsub
    have h_two_away : ∀ b ∈ S',
        ∃ a₁ ∈ B_C, ∃ a₂ ∈ B_C,
          (∃ u ∈ b, (deleteSet G b₀).Reachable u a₁) ∧
          (∃ u ∈ b, (deleteSet G b₀).Reachable u a₂) ∧
          ¬ (deleteSet G b).Reachable v₀ a₁ ∧
          ¬ (deleteSet G b).Reachable v₀ a₂ ∧
          ¬ (deleteSet G b).Reachable a₁ a₂ := by
      intro b hb
      have hbS : b ∈ S := Finset.mem_of_mem_erase hb
      have hne_b : b ≠ b₀ := Finset.ne_of_mem_erase hb
      have hdisj_b₀_b : Disjoint b₀ b := hS_pw hb₀ hbS hne_b.symm
      obtain ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, hr₁, hr₂, hr₃, h12, h13, h23⟩ := hS_trif b hbS
      have mk_reach : ∀ {x : V}, x ∈ B → (∃ u ∈ b, G.Reachable u x) →
          ¬ (deleteSet G b).Reachable v₀ x →
          x ∈ B_C ∧ ∃ u ∈ b, (deleteSet G b₀).Reachable u x := by
        intro x hxB ⟨u, hu, hux⟩ hno
        have hxBC : x ∈ B_C := Finset.mem_filter.mpr ⟨hxB, b, hbS, u, hu, hux⟩
        have hx_not_b : x ∉ b := Finset.disjoint_right.mp (hS_disj_B b hbS) hxB
        obtain ⟨u', hu', w, hw, hadj, hwx⟩ := walk_suffix_avoiding hux hu hx_not_b
        have hwx₀ : (deleteSet G b₀).Reachable w x :=
          reachable_deleteSet_of_disjoint_block (hS_conn b₀ hb₀) hdisj_b₀_b hv₀ hwx hno
        have hu'_not : u' ∉ b₀ := Finset.disjoint_right.mp hdisj_b₀_b hu'
        have hw_not : w ∉ b₀ := not_mem_of_deleteSet_reachable hwx₀ (hBC_not_b₀ x hxBC)
        have hstep : (deleteSet G b₀).Adj u' w := ⟨hu'_not, hw_not, hadj⟩
        exact ⟨hxBC, u', hu', hstep.reachable.trans hwx₀⟩
      by_cases h01 : (deleteSet G b).Reachable v₀ x₁
      · have h02 : ¬ (deleteSet G b).Reachable v₀ x₂ := fun h => h12 (h01.symm.trans h)
        have h03 : ¬ (deleteSet G b).Reachable v₀ x₃ := fun h => h13 (h01.symm.trans h)
        obtain ⟨hx₂C, hr₂'⟩ := mk_reach hx₂ hr₂ h02
        obtain ⟨hx₃C, hr₃'⟩ := mk_reach hx₃ hr₃ h03
        exact ⟨x₂, hx₂C, x₃, hx₃C, hr₂', hr₃', h02, h03, h23⟩
      · by_cases h02 : (deleteSet G b).Reachable v₀ x₂
        · have h03 : ¬ (deleteSet G b).Reachable v₀ x₃ := fun h => h23 (h02.symm.trans h)
          obtain ⟨hx₁C, hr₁'⟩ := mk_reach hx₁ hr₁ h01
          obtain ⟨hx₃C, hr₃'⟩ := mk_reach hx₃ hr₃ h03
          exact ⟨x₁, hx₁C, x₃, hx₃C, hr₁', hr₃', h01, h03, h13⟩
        · obtain ⟨hx₁C, hr₁'⟩ := mk_reach hx₁ hr₁ h01
          obtain ⟨hx₂C, hr₂'⟩ := mk_reach hx₂ hr₂ h02
          exact ⟨x₁, hx₁C, x₂, hx₂C, hr₁', hr₂', h01, h02, h12⟩
    have hS'_cov : S' ⊆ 𝒞.biUnion (fun C => S'.filter (fun b => b ⊆ C)) := by
      intro b hb
      have hbS : b ∈ S := Finset.mem_of_mem_erase hb
      have hdisj_b₀_b : Disjoint b₀ b := hS_pw hb₀ hbS (Finset.ne_of_mem_erase hb).symm
      obtain ⟨a₁, ha₁C, _, _, ⟨u, hu, hua₁⟩, _, _, _, _⟩ := h_two_away b hb
      rw [Finset.mem_biUnion]
      refine ⟨comp a₁, Finset.mem_image_of_mem comp ha₁C, Finset.mem_filter.mpr ⟨hb, ?_⟩⟩
      intro w hw
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have huw : (deleteSet G b₀).Reachable u w :=
        SimpleGraph.Reachable.mono (restrictSet_le_deleteSet G hdisj_b₀_b.symm)
          ((hS_conn b hbS).2 u hu w hw)
      exact hua₁.symm.trans huw
    have hC_bound : ∀ C ∈ 𝒞, (S'.filter (fun b => b ⊆ C)).card + 1 ≤ (B_C ∩ C).card := by
      intro C hC
      set S_C : Finset (Finset V) := S'.filter (fun b => b ⊆ C)
      rcases Finset.mem_image.mp hC with ⟨x₀, hx₀C, hC_eq⟩
      by_cases hSC_ne : S_C.Nonempty
      · have hv₀C : v₀ ∉ C := h𝒞_not_v₀ C hC
        set G_C : SimpleGraph V := contractedGraph G C b₀ v₀ hv₀C
        set B'_C : Finset V := insert v₀ (B_C ∩ C)
        have hSC_lt : S_C.card < n := by
          rw [← hcard]
          calc S_C.card ≤ S'.card := Finset.card_le_card (Finset.filter_subset _ _)
            _ < S.card := Finset.card_erase_lt_of_mem hb₀
        have hSC_conn : ∀ b ∈ S_C, IsConnectedBlock G_C b := by
          intro b hb
          have hbS : b ∈ S := Finset.mem_of_mem_erase (Finset.mem_filter.mp hb).1
          have hbC : b ⊆ C := (Finset.mem_filter.mp hb).2
          refine ⟨(hS_conn b hbS).1, fun u hu v hv => ?_⟩
          refine SimpleGraph.Reachable.mono ?_ ((hS_conn b hbS).2 u hu v hv)
          intro p q hpq
          exact ⟨hpq.1, hpq.2.1, Or.inl ⟨hbC hpq.1, hbC hpq.2.1, hpq.2.2⟩⟩
        have hSC_disj_B' : ∀ b ∈ S_C, Disjoint b B'_C := by
          intro b hb
          have hbS : b ∈ S := Finset.mem_of_mem_erase (Finset.mem_filter.mp hb).1
          have hbC : b ⊆ C := (Finset.mem_filter.mp hb).2
          rw [Finset.disjoint_right]
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact fun hv => hv₀C (hbC hv)
          · exact Finset.disjoint_right.mp (hS_disj_B b hbS)
              (Finset.mem_filter.mp (Finset.mem_inter.mp hy').1).1
        have hSC_pw : (S_C : Set (Finset V)).PairwiseDisjoint id :=
          hS_pw.subset (fun b hb => Finset.mem_of_mem_erase (Finset.mem_filter.mp hb).1)
        have hSC_same : ∀ b₁ ∈ S_C, ∀ b₂ ∈ S_C, ∀ u ∈ b₁, ∀ v ∈ b₂, G_C.Reachable u v := by
          intro b₁ hb₁ b₂ hb₂ u hu v hv
          have huC : u ∈ C := (Finset.mem_filter.mp hb₁).2 hu
          have hvC : v ∈ C := (Finset.mem_filter.mp hb₂).2 hv
          have hr₁ : (deleteSet G b₀).Reachable x₀ u := by
            rw [← hC_eq, Finset.mem_filter] at huC; exact huC.2
          have hr₂ : (deleteSet G b₀).Reachable x₀ v := by
            rw [← hC_eq, Finset.mem_filter] at hvC; exact hvC.2
          exact contractedGraph_reachable_of_comp hv₀C hC_eq.symm huC (hr₁.symm.trans hr₂)
        have hSC_trif : ∀ b ∈ S_C, IsTrifurcationBlock G_C B'_C b := by
          intro b hb
          have hb' : b ∈ S' := (Finset.mem_filter.mp hb).1
          have hbS : b ∈ S := Finset.mem_of_mem_erase hb'
          have hbC : b ⊆ C := (Finset.mem_filter.mp hb).2
          have hdisj_b₀_b : Disjoint b₀ b := hS_pw hb₀ hbS (Finset.ne_of_mem_erase hb').symm
          obtain ⟨a₁, ha₁C, a₂, ha₂C, ⟨u₁, hu₁, hr₁⟩, ⟨u₂, hu₂, hr₂⟩, h01, h02, h12⟩ :=
            h_two_away b hb'
          have ha₁_in_C : a₁ ∈ C := by
            have hu₁C : u₁ ∈ C := hbC hu₁
            rw [← hC_eq, Finset.mem_filter] at hu₁C ⊢
            exact ⟨Finset.mem_univ _, hu₁C.2.trans hr₁⟩
          have ha₂_in_C : a₂ ∈ C := by
            have hu₂C : u₂ ∈ C := hbC hu₂
            rw [← hC_eq, Finset.mem_filter] at hu₂C ⊢
            exact ⟨Finset.mem_univ _, hu₂C.2.trans hr₂⟩
          have ha₁_B' : a₁ ∈ B'_C := Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨ha₁C, ha₁_in_C⟩)
          have ha₂_B' : a₂ ∈ B'_C := Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨ha₂C, ha₂_in_C⟩)
          have hv₀_B' : v₀ ∈ B'_C := Finset.mem_insert_self _ _
          have hr₁_GC : G_C.Reachable u₁ a₁ :=
            contractedGraph_reachable_of_comp hv₀C hC_eq.symm (hbC hu₁) hr₁
          have hr₂_GC : G_C.Reachable u₂ a₂ :=
            contractedGraph_reachable_of_comp hv₀C hC_eq.symm (hbC hu₂) hr₂
          have hr₀_GC : ∃ u ∈ b, G_C.Reachable u v₀ := by
            obtain ⟨u, hu⟩ := (hS_conn b hbS).1
            have hu_not : u ∉ b₀ := Finset.disjoint_right.mp hdisj_b₀_b hu
            have huv₀ : G.Reachable u v₀ := hS_same b hbS b₀ hb₀ u hu v₀ hv₀
            obtain ⟨w, _, z, hz, huw, hwz⟩ := walk_prefix_avoiding huv₀ hu_not hv₀
            have hwC : w ∈ C := by
              have huC : u ∈ C := hbC hu
              rw [← hC_eq, Finset.mem_filter] at huC ⊢
              exact ⟨Finset.mem_univ _, huC.2.trans huw⟩
            have huw_GC : G_C.Reachable u w :=
              contractedGraph_reachable_of_comp hv₀C hC_eq.symm (hbC hu) huw
            have hwv₀ : G_C.Adj w v₀ := Or.inr (Or.inr ⟨rfl, hwC, z, hz, hwz.symm⟩)
            exact ⟨u, hu, huw_GC.trans hwv₀.reachable⟩
          have h12_GC : ¬ (deleteSet G_C b).Reachable a₁ a₂ := fun hr =>
            h12 (deleteSet_contractedGraph_lift hv₀C (hS_conn b₀ hb₀) hdisj_b₀_b hv₀ hr)
          have h10_GC : ¬ (deleteSet G_C b).Reachable a₁ v₀ := fun hr =>
            h01 (deleteSet_contractedGraph_lift hv₀C (hS_conn b₀ hb₀) hdisj_b₀_b hv₀ hr.symm)
          have h20_GC : ¬ (deleteSet G_C b).Reachable a₂ v₀ := fun hr =>
            h02 (deleteSet_contractedGraph_lift hv₀C (hS_conn b₀ hb₀) hdisj_b₀_b hv₀ hr.symm)
          exact ⟨a₁, ha₁_B', a₂, ha₂_B', v₀, hv₀_B', ⟨u₁, hu₁, hr₁_GC⟩, ⟨u₂, hu₂, hr₂_GC⟩,
            hr₀_GC, h12_GC, h10_GC, h20_GC⟩
        have hih := ih S_C.card hSC_lt G_C B'_C S_C rfl hSC_ne hSC_conn hSC_disj_B' hSC_pw
          hSC_trif hSC_same
        have hB'_card : B'_C.card = (B_C ∩ C).card + 1 := by
          apply Finset.card_insert_of_notMem
          intro hmem
          exact hv₀C (Finset.mem_inter.mp hmem).2
        have hfilt_le :
            (B'_C.filter (fun x => ∃ b ∈ S_C, ∃ u ∈ b, G_C.Reachable u x)).card ≤ B'_C.card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hSC_ne
        rw [hSC_ne, Finset.card_empty, zero_add]
        have hx₀_in : x₀ ∈ B_C ∩ C := by
          rw [Finset.mem_inter, ← hC_eq]
          exact ⟨hx₀C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl _⟩⟩
        exact Finset.card_pos.mpr ⟨x₀, hx₀_in⟩
    have hS'_le_sum : S'.card ≤ ∑ C ∈ 𝒞, (S'.filter (fun b => b ⊆ C)).card :=
      (Finset.card_le_card hS'_cov).trans Finset.card_biUnion_le
    have hsum_add : (∑ C ∈ 𝒞, (S'.filter (fun b => b ⊆ C)).card) + 𝒞.card ≤
        ∑ C ∈ 𝒞, (B_C ∩ C).card := by
      have : (∑ C ∈ 𝒞, (S'.filter (fun b => b ⊆ C)).card) + 𝒞.card =
          ∑ C ∈ 𝒞, ((S'.filter (fun b => b ⊆ C)).card + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      rw [this]
      exact Finset.sum_le_sum (fun C hC => hC_bound C hC)
    have hsum_BC : ∑ C ∈ 𝒞, (B_C ∩ C).card ≤ B_C.card := by
      have hpw' : (𝒞 : Set (Finset V)).PairwiseDisjoint (fun C => B_C ∩ C) :=
        fun C₁ h₁ C₂ h₂ hne => (h𝒞_pw h₁ h₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
      rw [← Finset.card_biUnion hpw']
      refine Finset.card_le_card ?_
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨_, _, hx'⟩
      exact (Finset.mem_inter.mp hx').1
    have hS_card_eq : S'.card + 1 = S.card := Finset.card_erase_add_one hb₀
    omega

/-- **Finite Trifurcation Counting Lemma** (strong form for nonempty block family). -/
theorem trifurcation_card_add_two_le_boundary
    (G : SimpleGraph V) (B : Finset V) (S : Finset (Finset V))
    (hS_ne : S.Nonempty)
    (hS_conn : ∀ b ∈ S, IsConnectedBlock G b)
    (hS_disj_B : ∀ b ∈ S, Disjoint b B)
    (hS_pw : (S : Set (Finset V)).PairwiseDisjoint id)
    (hS_trif : ∀ b ∈ S, IsTrifurcationBlock G B b) :
    S.card + 2 ≤ B.card := by
  set compG : V → Finset V := fun x => Finset.univ.filter (fun y => G.Reachable x y)
  have hblk_comp : ∀ b ∈ S, ∃ K : Finset V,
      (∃ x ∈ B, K = compG x) ∧ b ⊆ K := by
    intro b hb
    obtain ⟨x₁, hx₁, _, _, _, _, ⟨u, hu, hux₁⟩, _⟩ := hS_trif b hb
    refine ⟨compG x₁, ⟨x₁, hx₁, rfl⟩, ?_⟩
    intro w hw
    rw [Finset.mem_filter]
    have huw : G.Reachable u w :=
      SimpleGraph.Reachable.mono (restrictSet_le G b) ((hS_conn b hb).2 u hu w hw)
    exact ⟨Finset.mem_univ _, hux₁.symm.trans huw⟩
  set 𝒦 : Finset (Finset V) := (B.image compG).filter (fun K => (S.filter (fun b => b ⊆ K)).Nonempty)
  have h𝒦_ne : 𝒦.Nonempty := by
    obtain ⟨b, hb⟩ := hS_ne
    obtain ⟨K, ⟨x, hx, rfl⟩, hbK⟩ := hblk_comp b hb
    exact ⟨compG x, Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem compG hx, ⟨b, Finset.mem_filter.mpr ⟨hb, hbK⟩⟩⟩⟩
  have h𝒦_pw : (𝒦 : Set (Finset V)).PairwiseDisjoint id := by
    intro K₁ hK₁ K₂ hK₂ hne
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hK₁).1 with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hK₂).1 with ⟨x₂, _, rfl⟩
    change Disjoint (compG x₁) (compG x₂)
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    have h12 : G.Reachable x₁ x₂ :=
      (Finset.mem_filter.mp hy₁).2.trans (Finset.mem_filter.mp hy₂).2.symm
    apply hne
    ext z
    simp only [compG, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h12.symm.trans h, fun h => h12.trans h⟩
  have hS_cov : S ⊆ 𝒦.biUnion (fun K => S.filter (fun b => b ⊆ K)) := by
    intro b hb
    obtain ⟨K, ⟨x, hx, rfl⟩, hbK⟩ := hblk_comp b hb
    rw [Finset.mem_biUnion]
    refine ⟨compG x, Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem compG hx, ⟨b, Finset.mem_filter.mpr ⟨hb, hbK⟩⟩⟩,
      Finset.mem_filter.mpr ⟨hb, hbK⟩⟩
  have hK_bound : ∀ K ∈ 𝒦, (S.filter (fun b => b ⊆ K)).card + 2 ≤ (B ∩ K).card := by
    intro K hK
    set S_K := S.filter (fun b => b ⊆ K)
    have hSK_ne : S_K.Nonempty := (Finset.mem_filter.mp hK).2
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hK).1 with ⟨x₀, _, hK_eq⟩
    have hsame : ∀ b₁ ∈ S_K, ∀ b₂ ∈ S_K, ∀ u ∈ b₁, ∀ v ∈ b₂, G.Reachable u v := by
      intro b₁ hb₁ b₂ hb₂ u hu v hv
      have huK : u ∈ K := (Finset.mem_filter.mp hb₁).2 hu
      have hvK : v ∈ K := (Finset.mem_filter.mp hb₂).2 hv
      rw [← hK_eq, Finset.mem_filter] at huK hvK
      exact huK.2.symm.trans hvK.2
    have hmain := card_blocks_add_two_le_of_same_component G B S_K hSK_ne
      (fun b hb => hS_conn b (Finset.mem_filter.mp hb).1)
      (fun b hb => hS_disj_B b (Finset.mem_filter.mp hb).1)
      (hS_pw.subset (Finset.filter_subset _ _))
      (fun b hb => hS_trif b (Finset.mem_filter.mp hb).1)
      hsame
    refine hmain.trans (Finset.card_le_card ?_)
    intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyB, b, hbSK, u, hu, huy⟩
    have huK : u ∈ K := (Finset.mem_filter.mp hbSK).2 hu
    rw [Finset.mem_inter]
    refine ⟨hyB, ?_⟩
    rw [← hK_eq, Finset.mem_filter] at huK ⊢
    exact ⟨Finset.mem_univ _, huK.2.trans huy⟩
  have hS_le : S.card ≤ ∑ K ∈ 𝒦, (S.filter (fun b => b ⊆ K)).card :=
    (Finset.card_le_card hS_cov).trans Finset.card_biUnion_le
  have hsum_add : (∑ K ∈ 𝒦, (S.filter (fun b => b ⊆ K)).card) + 2 * 𝒦.card ≤
      ∑ K ∈ 𝒦, (B ∩ K).card := by
    have : (∑ K ∈ 𝒦, (S.filter (fun b => b ⊆ K)).card) + 2 * 𝒦.card =
        ∑ K ∈ 𝒦, ((S.filter (fun b => b ⊆ K)).card + 2) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [this]
    exact Finset.sum_le_sum (fun K hK => hK_bound K hK)
  have hsum_B : ∑ K ∈ 𝒦, (B ∩ K).card ≤ B.card := by
    have hpw' : (𝒦 : Set (Finset V)).PairwiseDisjoint (fun K => B ∩ K) :=
      fun K₁ h₁ K₂ h₂ hne => (h𝒦_pw h₁ h₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
    rw [← Finset.card_biUnion hpw']
    refine Finset.card_le_card ?_
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨_, _, hx'⟩
    exact (Finset.mem_inter.mp hx').1
  have h𝒦_pos : 1 ≤ 𝒦.card := Finset.card_pos.mpr h𝒦_ne
  omega

/-- **Finite Trifurcation Counting Lemma**: the number of trifurcation blocks is at most
the size of the boundary set `B`. -/
theorem trifurcation_card_le_boundary
    (G : SimpleGraph V) (B : Finset V) (S : Finset (Finset V))
    (hS_conn : ∀ b ∈ S, IsConnectedBlock G b)
    (hS_disj_B : ∀ b ∈ S, Disjoint b B)
    (hS_pw : (S : Set (Finset V)).PairwiseDisjoint id)
    (hS_trif : ∀ b ∈ S, IsTrifurcationBlock G B b) :
    S.card ≤ B.card := by
  by_cases hne : S.Nonempty
  · have h := trifurcation_card_add_two_le_boundary G B S hne hS_conn hS_disj_B hS_pw hS_trif
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne]

end MainInduction

section ConcreteWitness

/-- A 4-vertex star graph on `Fin 4` with center `0` and leaves `1, 2, 3`. -/
def starGraph : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨fun _ _ h => by tauto⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

/-- Concrete non-vacuous witness: in the 4-vertex star graph with boundary `{1, 2, 3}` and
trifurcation block `{0}`, all hypotheses of `trifurcation_card_le_boundary` hold simultaneously. -/
theorem trifurcation_witness_star :
    let B : Finset (Fin 4) := {1, 2, 3}
    let S : Finset (Finset (Fin 4)) := {{0}}
    (∀ b ∈ S, IsConnectedBlock starGraph b) ∧
    (∀ b ∈ S, Disjoint b B) ∧
    (S : Set (Finset (Fin 4))).PairwiseDisjoint id ∧
    (∀ b ∈ S, IsTrifurcationBlock starGraph B b) ∧
    S.card + 2 ≤ B.card := by
  intro B S
  have hconn : ∀ b ∈ S, IsConnectedBlock starGraph b := by
    intro b hb
    rw [Finset.mem_singleton] at hb
    subst hb
    refine ⟨⟨0, Finset.mem_singleton_self 0⟩, fun u hu v hv => ?_⟩
    rw [Finset.mem_singleton] at hu hv
    subst hu; subst hv
    exact SimpleGraph.Reachable.refl _
  have hdisj : ∀ b ∈ S, Disjoint b B := by
    intro b hb
    rw [Finset.mem_singleton] at hb
    subst hb
    decide
  have hpw : (S : Set (Finset (Fin 4))).PairwiseDisjoint id := by
    intro a ha b hb hab
    simp [S] at ha hb
    exact absurd (ha.trans hb.symm) hab
  have htrif : ∀ b ∈ S, IsTrifurcationBlock starGraph B b := by
    intro b hb
    rw [Finset.mem_singleton] at hb
    subst hb
    have hno : ∀ i j : Fin 4, i ≠ j → i ≠ 0 → j ≠ 0 →
        ¬ (deleteSet starGraph {0}).Reachable i j := by
      intro i j hij hi _ hr
      obtain ⟨p⟩ := hr
      cases p with
      | nil => exact hij rfl
      | cons h _ =>
        rcases h with ⟨h1, h2, hAdj⟩
        rcases hAdj with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hi rfl
        · exact h2 (Finset.mem_singleton_self 0)
    refine ⟨1, by decide, 2, by decide, 3, by decide,
      ⟨0, by decide, SimpleGraph.Adj.reachable (G := starGraph) (Or.inl ⟨rfl, by decide⟩)⟩,
      ⟨0, by decide, SimpleGraph.Adj.reachable (G := starGraph) (Or.inl ⟨rfl, by decide⟩)⟩,
      ⟨0, by decide, SimpleGraph.Adj.reachable (G := starGraph) (Or.inl ⟨rfl, by decide⟩)⟩,
      hno 1 2 (by decide) (by decide) (by decide),
      hno 1 3 (by decide) (by decide) (by decide),
      hno 2 3 (by decide) (by decide) (by decide)⟩
  exact ⟨hconn, hdisj, hpw, htrif,
    trifurcation_card_add_two_le_boundary starGraph B S ⟨{0}, Finset.mem_singleton_self _⟩
      hconn hdisj hpw htrif⟩

end ConcreteWitness

end XYHeisenberg
