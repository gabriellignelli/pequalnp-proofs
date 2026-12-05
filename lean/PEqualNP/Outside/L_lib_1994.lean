import Mathlib

namespace PEqualNP.Outside.L_lib_1994

noncomputable def filterC {α : Type*} (s : Finset α) (p : α → Prop) : Finset α :=
  @Finset.filter α p (fun x => Classical.propDecidable (p x)) s

noncomputable def iteC {α : Type*} (p : Prop) (a b : α) : α :=
  @ite α p (Classical.propDecidable p) a b

lemma mem_filterC {α : Type*} {s : Finset α} {p : α → Prop} {x : α} :
    x ∈ filterC s p ↔ x ∈ s ∧ p x :=
  @Finset.mem_filter α p (fun y => Classical.propDecidable (p y)) s x

lemma iteC_pos {α : Type*} {p : Prop} (h : p) (a b : α) : iteC p a b = a := by
  simp [iteC, h]

lemma iteC_neg {α : Type*} {p : Prop} (h : ¬ p) (a b : α) : iteC p a b = b := by
  simp [iteC, h]

lemma mem_filter_any {α : Type*} {p : α → Prop} (d : DecidablePred p) (s : Finset α) (a : α) :
    a ∈ @Finset.filter α p d s ↔ a ∈ s ∧ p a := @Finset.mem_filter α p d s a

lemma mem_univ_any {α : Type*} (inst : Fintype α) (a : α) : a ∈ @Finset.univ α inst :=
  @Finset.mem_univ α inst a

lemma mem_inter_any {α : Type*} (d : DecidableEq α) (s t : Finset α) (a : α) :
    (letI := d; a ∈ s ∩ t) ↔ a ∈ s ∧ a ∈ t :=
  @Finset.mem_inter α d a s t

lemma card_eq_of_mem_iff {α : Type*} {s t : Finset α} (h : ∀ x, x ∈ s ↔ x ∈ t) :
    s.card = t.card := by
  congr 1
  ext x
  exact h x

def edge (x y : Nat) : Nat × Nat := (min x y, max x y)

lemma edge_comm (x y : Nat) : edge x y = edge y x := by
  simp [edge, min_comm, max_comm]

def suffPaths : Nat → Nat → Finset (List Bool)
  | 0, 0 => {[]}
  | a + 1, 0 => (suffPaths a 0).image (List.cons true)
  | 0, c + 1 => (suffPaths 0 c).image (List.cons false)
  | a + 1, c + 1 =>
      (suffPaths a (c + 1)).image (List.cons true) ∪
      (suffPaths (a + 1) c).image (List.cons false)

lemma mem_suffPaths_nil {a c : Nat} : [] ∈ suffPaths a c ↔ a = 0 ∧ c = 0 := by
  cases a <;> cases c <;> simp [suffPaths]

lemma mem_suffPaths_cons_true {a c : Nat} {tl : List Bool} :
    (true :: tl) ∈ suffPaths a c ↔ 0 < a ∧ tl ∈ suffPaths (a - 1) c := by
  cases a <;> cases c <;> simp [suffPaths]

lemma mem_suffPaths_cons_false {a c : Nat} {tl : List Bool} :
    (false :: tl) ∈ suffPaths a c ↔ 0 < c ∧ tl ∈ suffPaths a (c - 1) := by
  cases a <;> cases c <;> simp [suffPaths]

lemma sum_suffPaths_zero_zero {K : Type} [CommSemiring K] (f : List Bool → K) :
    ∑ w ∈ suffPaths 0 0, f w = f [] := by
  simp [suffPaths]

lemma sum_suffPaths_succ_zero {K : Type} [CommSemiring K] (a : Nat) (f : List Bool → K) :
    ∑ w ∈ suffPaths (a + 1) 0, f w = ∑ w ∈ suffPaths a 0, f (true :: w) := by
  rw [suffPaths, Finset.sum_image]
  intro x _ y _ h
  exact (List.cons.inj h).2

lemma sum_suffPaths_zero_succ {K : Type} [CommSemiring K] (c : Nat) (f : List Bool → K) :
    ∑ w ∈ suffPaths 0 (c + 1), f w = ∑ w ∈ suffPaths 0 c, f (false :: w) := by
  rw [suffPaths, Finset.sum_image]
  intro x _ y _ h
  exact (List.cons.inj h).2

lemma sum_suffPaths_succ_succ {K : Type} [CommSemiring K] (a c : Nat) (f : List Bool → K) :
    ∑ w ∈ suffPaths (a + 1) (c + 1), f w =
      (∑ w ∈ suffPaths a (c + 1), f (true :: w)) +
      (∑ w ∈ suffPaths (a + 1) c, f (false :: w)) := by
  rw [suffPaths, Finset.sum_union]
  · rw [Finset.sum_image, Finset.sum_image]
    · intro x _ y _ h; exact (List.cons.inj h).2
    · intro x _ y _ h; exact (List.cons.inj h).2
  · rw [Finset.disjoint_left]
    intro w hw1 hw2
    rcases Finset.mem_image.mp hw1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hw2 with ⟨_, _, h⟩
    cases h

def pathPairs (r s : Nat) : Nat → Nat → Nat → List Bool → List (Nat × Nat)
  | _, _, x, [] => [(x, 2 * r + 1)]
  | i, j, x, true :: tl =>
      (x, 2 * i + 1) :: pathPairs r s (i + 1) j (2 * (i + 1)) tl
  | i, j, x, false :: tl =>
      (x, 2 * (r + s + 1) - 2 * j - 1) ::
        pathPairs r s i (j + 1) (2 * (r + s + 1) - 2 * (j + 1)) tl

def pathWeight {K : Type} [CommSemiring K] (r s : Nat) (W : Nat × Nat → K) :
    Nat → Nat → Nat → List Bool → K
  | _, _, x, [] => W (edge x (2 * r + 1))
  | i, j, x, true :: tl =>
      W (edge x (2 * i + 1)) * pathWeight r s W (i + 1) j (2 * (i + 1)) tl
  | i, j, x, false :: tl =>
      W (edge x (2 * (r + s + 1) - 2 * j - 1)) *
        pathWeight r s W i (j + 1) (2 * (r + s + 1) - 2 * (j + 1)) tl

lemma pathWeight_eq_prod {K : Type} [CommSemiring K] (r s : Nat) (W : Nat × Nat → K) :
    ∀ (w : List Bool) (i j x : Nat),
      pathWeight r s W i j x w =
        ((pathPairs r s i j x w).map (fun e => W (edge e.1 e.2))).prod
  | [], _, _, _ => by simp [pathWeight, pathPairs]
  | true :: tl, i, j, x => by
      simp [pathWeight, pathPairs, pathWeight_eq_prod r s W tl (i + 1) j (2 * (i + 1))]
  | false :: tl, i, j, x => by
      simp [pathWeight, pathPairs,
        pathWeight_eq_prod r s W tl i (j + 1) (2 * (r + s + 1) - 2 * (j + 1))]

def suffixSum {K : Type} [CommSemiring K] (r s : Nat) (W : Nat × Nat → K)
    (i j x : Nat) : K :=
  ∑ w ∈ suffPaths (r - i) (s - j), pathWeight r s W i j x w

def L0 {K : Type} [CommSemiring K] (r s : Nat) (W : Nat × Nat → K) (i j : Nat) : K :=
  suffixSum r s W i j (2 * i)

def R0 {K : Type} [CommSemiring K] (r s : Nat) (W : Nat × Nat → K) (i j : Nat) : K :=
  suffixSum r s W i j (2 * (r + s + 1) - 2 * j)

lemma suffixSum_eq_value {K : Type} [CommSemiring K] (r s : Nat) (W : Nat × Nat → K)
    (i j x : Nat) (hi : i ≤ r) (hj : j ≤ s) :
    suffixSum r s W i j x =
      iteC (i = r ∧ j = s) (W (edge x (2 * r + 1)))
        (iteC (i < r) (W (edge x (2 * i + 1)) * L0 r s W (i + 1) j) 0 +
         iteC (j < s) (W (edge x (2 * (r + s + 1) - 2 * j - 1)) * R0 r s W i (j + 1)) 0) := by
  unfold suffixSum L0 R0
  rcases hri : r - i with _ | a
  · rcases hsj : s - j with _ | c
    · have hir : i = r := by omega
      have hjs : j = s := by omega
      rw [iteC_pos ⟨hir, hjs⟩, sum_suffPaths_zero_zero, pathWeight]
    · have hir : i = r := by omega
      have hjs : j < s := by omega
      have hc : s - (j + 1) = c := by omega
      have hne : ¬ (i = r ∧ j = s) := by omega
      have hlt : ¬ (i < r) := by omega
      rw [iteC_neg hne, iteC_neg hlt, iteC_pos hjs, zero_add, sum_suffPaths_zero_succ]
      simp only [pathWeight, ← Finset.mul_sum, suffixSum, hri, hc]
  · rcases hsj : s - j with _ | c
    · have hir : i < r := by omega
      have hjs : j = s := by omega
      have ha : r - (i + 1) = a := by omega
      have hne : ¬ (i = r ∧ j = s) := by omega
      have hlt : ¬ (j < s) := by omega
      rw [iteC_neg hne, iteC_pos hir, iteC_neg hlt, add_zero, sum_suffPaths_succ_zero]
      simp only [pathWeight, ← Finset.mul_sum, suffixSum, ha, hsj]
    · have hir : i < r := by omega
      have hjs : j < s := by omega
      have ha : r - (i + 1) = a := by omega
      have hc : s - (j + 1) = c := by omega
      have hne : ¬ (i = r ∧ j = s) := by omega
      rw [iteC_neg hne, iteC_pos hir, iteC_pos hjs, sum_suffPaths_succ_succ]
      simp only [pathWeight, ← Finset.mul_sum, suffixSum, ha, hc, hri, hsj]

lemma spec_unique {K : Type} [CommSemiring K] (r s : Nat) (W : Nat × Nat → K)
    (L R : Nat → Nat → K)
    (hspec : ∀ i j, i ≤ r → j ≤ s →
      ((0 < i ∨ j = 0) →
        L i j =
          iteC (i = r ∧ j = s) (W (edge (2 * i) (2 * r + 1)))
            (iteC (i < r) (W (edge (2 * i) (2 * i + 1)) * L (i + 1) j) 0 +
             iteC (j < s) (W (edge (2 * i) (2 * (r + s + 1) - 2 * j - 1)) * R i (j + 1)) 0)) ∧
      (0 < j →
        R i j =
          iteC (i = r ∧ j = s) (W (edge (2 * (r + s + 1) - 2 * j) (2 * r + 1)))
            (iteC (i < r) (W (edge (2 * (r + s + 1) - 2 * j) (2 * i + 1)) * L (i + 1) j) 0 +
             iteC (j < s) (W (edge (2 * (r + s + 1) - 2 * j) (2 * (r + s + 1) - 2 * j - 1)) *
               R i (j + 1)) 0))) :
    ∀ d i j, i ≤ r → j ≤ s → (r - i) + (s - j) = d →
      ((0 < i ∨ j = 0) → L i j = L0 r s W i j) ∧
      (0 < j → R i j = R0 r s W i j) := by
  intro d
  induction d with
  | zero =>
      intro i j hi hj hd
      have hir : i = r := by omega
      have hjs : j = s := by omega
      have hs := hspec i j hi hj
      constructor
      · intro h0
        rw [hs.1 h0, L0, suffixSum_eq_value r s W i j (2 * i) hi hj, iteC_pos ⟨hir, hjs⟩,
          iteC_pos ⟨hir, hjs⟩]
      · intro h0
        rw [hs.2 h0, R0, suffixSum_eq_value r s W i j (2 * (r + s + 1) - 2 * j) hi hj,
          iteC_pos ⟨hir, hjs⟩, iteC_pos ⟨hir, hjs⟩]
  | succ d ih =>
      intro i j hi hj hd
      have hs := hspec i j hi hj
      have hL_next : i < r → L (i + 1) j = L0 r s W (i + 1) j := fun hir =>
        (ih (i + 1) j (by omega) hj (by omega)).1 (Or.inl (by omega))
      have hR_next : j < s → R i (j + 1) = R0 r s W i (j + 1) := fun hjs =>
        (ih i (j + 1) hi (by omega) (by omega)).2 (by omega)
      have hne : ¬ (i = r ∧ j = s) := by omega
      constructor
      · intro h0
        rw [hs.1 h0, L0, suffixSum_eq_value r s W i j (2 * i) hi hj, iteC_neg hne, iteC_neg hne]
        congr 1
        · by_cases hir : i < r
          · rw [iteC_pos hir, iteC_pos hir, hL_next hir]
          · rw [iteC_neg hir, iteC_neg hir]
        · by_cases hjs : j < s
          · rw [iteC_pos hjs, iteC_pos hjs, hR_next hjs]
          · rw [iteC_neg hjs, iteC_neg hjs]
      · intro h0
        rw [hs.2 h0, R0, suffixSum_eq_value r s W i j (2 * (r + s + 1) - 2 * j) hi hj,
          iteC_neg hne, iteC_neg hne]
        congr 1
        · by_cases hir : i < r
          · rw [iteC_pos hir, iteC_pos hir, hL_next hir]
          · rw [iteC_neg hir, iteC_neg hir]
        · by_cases hjs : j < s
          · rw [iteC_pos hjs, iteC_pos hjs, hR_next hjs]
          · rw [iteC_neg hjs, iteC_neg hjs]

def flatPairs : List (Nat × Nat) → List Nat
  | [] => []
  | (u, v) :: rest => u :: v :: flatPairs rest

def lookupPair : List (Nat × Nat) → Nat → Nat
  | [], z => z
  | (u, v) :: rest, z => if z = u then v else if z = v then u else lookupPair rest z

lemma mem_flatPairs_iff {L : List (Nat × Nat)} {z : Nat} :
    z ∈ flatPairs L ↔ ∃ e ∈ L, z = e.1 ∨ z = e.2 := by
  induction L with
  | nil => simp [flatPairs]
  | cons p rest ih =>
      rcases p with ⟨u, v⟩
      simp [flatPairs, ih, or_assoc]

lemma lookupPair_left {L : List (Nat × Nat)} (hnd : (flatPairs L).Nodup)
    {u v : Nat} (h : (u, v) ∈ L) : lookupPair L u = v := by
  induction L with
  | nil => cases h
  | cons p rest ih =>
      rcases p with ⟨a, b⟩
      simp only [flatPairs, List.nodup_cons, List.mem_cons, not_or] at hnd
      rcases hnd with ⟨⟨hab, ha⟩, hb, hnd'⟩
      rcases List.mem_cons.mp h with hEq | hMem
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        simp [lookupPair]
      · have hu : u ∈ flatPairs rest := mem_flatPairs_iff.mpr ⟨(u, v), hMem, Or.inl rfl⟩
        have hua : u ≠ a := fun h' => ha (h' ▸ hu)
        have hub : u ≠ b := fun h' => hb (h' ▸ hu)
        simp [lookupPair, hua, hub, ih hnd' hMem]

lemma lookupPair_right {L : List (Nat × Nat)} (hnd : (flatPairs L).Nodup)
    {u v : Nat} (h : (u, v) ∈ L) : lookupPair L v = u := by
  induction L with
  | nil => cases h
  | cons p rest ih =>
      rcases p with ⟨a, b⟩
      simp only [flatPairs, List.nodup_cons, List.mem_cons, not_or] at hnd
      rcases hnd with ⟨⟨hab, ha⟩, hb, hnd'⟩
      rcases List.mem_cons.mp h with hEq | hMem
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        have hba : v ≠ u := Ne.symm hab
        simp [lookupPair, hba]
      · have hv : v ∈ flatPairs rest := mem_flatPairs_iff.mpr ⟨(u, v), hMem, Or.inr rfl⟩
        have hva : v ≠ a := fun h' => ha (h' ▸ hv)
        have hvb : v ≠ b := fun h' => hb (h' ▸ hv)
        simp [lookupPair, hva, hvb, ih hnd' hMem]

lemma pair_ne_of_nodup {L : List (Nat × Nat)} (hnd : (flatPairs L).Nodup)
    {u v : Nat} (h : (u, v) ∈ L) : u ≠ v := by
  induction L with
  | nil => cases h
  | cons p rest ih =>
      rcases p with ⟨a, b⟩
      simp only [flatPairs, List.nodup_cons, List.mem_cons, not_or] at hnd
      rcases List.mem_cons.mp h with hEq | hMem
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact hnd.1.1
      · exact ih hnd.2.2 hMem

lemma lookupPair_props {L : List (Nat × Nat)} (hnd : (flatPairs L).Nodup)
    {z : Nat} (hz : z ∈ flatPairs L) :
    lookupPair L z ∈ flatPairs L ∧
    lookupPair L (lookupPair L z) = z ∧
    lookupPair L z ≠ z ∧
    ((z, lookupPair L z) ∈ L ∨ (lookupPair L z, z) ∈ L) := by
  rcases mem_flatPairs_iff.mp hz with ⟨⟨u, v⟩, huv, hzu | hzv⟩
  · subst hzu
    have h1 := lookupPair_left hnd huv
    have h2 := lookupPair_right hnd huv
    have hne := pair_ne_of_nodup hnd huv
    refine ⟨?_, ?_, ?_, Or.inl ?_⟩
    · rw [h1]; exact mem_flatPairs_iff.mpr ⟨(z, v), huv, Or.inr rfl⟩
    · rw [h1, h2]
    · rw [h1]; exact Ne.symm hne
    · rw [h1]; exact huv
  · subst hzv
    have h1 := lookupPair_right hnd huv
    have h2 := lookupPair_left hnd huv
    have hne := pair_ne_of_nodup hnd huv
    refine ⟨?_, ?_, ?_, Or.inr ?_⟩
    · rw [h1]; exact mem_flatPairs_iff.mpr ⟨(u, z), huv, Or.inl rfl⟩
    · rw [h1, h2]
    · rw [h1]; exact hne
    · rw [h1]; exact huv

lemma mem_flatPairs_pathPairs (r s : Nat) :
    ∀ (w : List Bool) (i j x z : Nat),
      i ≤ r → j ≤ s → w ∈ suffPaths (r - i) (s - j) →
      (z ∈ flatPairs (pathPairs r s i j x w) ↔
        z = x ∨ (2 * i + 1 ≤ z ∧ z ≤ 2 * (r + s + 1) - 2 * j - 1))
  | [], i, j, x, z, hi, hj, hw => by
      rcases mem_suffPaths_nil.mp hw with ⟨h1, h2⟩
      have hir : i = r := by omega
      have hjs : j = s := by omega
      simp [pathPairs, flatPairs]
      omega
  | true :: tl, i, j, x, z, hi, hj, hw => by
      rcases mem_suffPaths_cons_true.mp hw with ⟨hpos, htl⟩
      have hi' : i + 1 ≤ r := by omega
      have hsub : r - (i + 1) = r - i - 1 := by omega
      rw [← hsub] at htl
      have ih := mem_flatPairs_pathPairs r s tl (i + 1) j (2 * (i + 1)) z hi' hj htl
      simp only [pathPairs, flatPairs, List.mem_cons]
      rw [ih]
      omega
  | false :: tl, i, j, x, z, hi, hj, hw => by
      rcases mem_suffPaths_cons_false.mp hw with ⟨hpos, htl⟩
      have hj' : j + 1 ≤ s := by omega
      have hsub : s - (j + 1) = s - j - 1 := by omega
      rw [← hsub] at htl
      have ih := mem_flatPairs_pathPairs r s tl i (j + 1)
        (2 * (r + s + 1) - 2 * (j + 1)) z hi hj' htl
      simp only [pathPairs, flatPairs, List.mem_cons]
      rw [ih]
      omega

lemma nodup_flatPairs_pathPairs (r s : Nat) :
    ∀ (w : List Bool) (i j x : Nat),
      i ≤ r → j ≤ s → w ∈ suffPaths (r - i) (s - j) →
      (x ≤ 2 * i ∨ 2 * (r + s + 1) - 2 * j ≤ x) →
      (flatPairs (pathPairs r s i j x w)).Nodup
  | [], i, j, x, hi, hj, hw, hx => by
      rcases mem_suffPaths_nil.mp hw with ⟨h1, h2⟩
      simp [pathPairs, flatPairs]
      omega
  | true :: tl, i, j, x, hi, hj, hw, hx => by
      rcases mem_suffPaths_cons_true.mp hw with ⟨hpos, htl⟩
      have hi' : i + 1 ≤ r := by omega
      have hsub : r - (i + 1) = r - i - 1 := by omega
      rw [← hsub] at htl
      have hnd := nodup_flatPairs_pathPairs r s tl (i + 1) j (2 * (i + 1)) hi' hj htl (Or.inl le_rfl)
      simp only [pathPairs, flatPairs, List.nodup_cons, List.mem_cons, not_or]
      refine ⟨⟨by omega, ?_⟩, ?_, hnd⟩
      · rw [mem_flatPairs_pathPairs r s tl (i + 1) j (2 * (i + 1)) x hi' hj htl]
        omega
      · rw [mem_flatPairs_pathPairs r s tl (i + 1) j (2 * (i + 1)) (2 * i + 1) hi' hj htl]
        omega
  | false :: tl, i, j, x, hi, hj, hw, hx => by
      rcases mem_suffPaths_cons_false.mp hw with ⟨hpos, htl⟩
      have hj' : j + 1 ≤ s := by omega
      have hsub : s - (j + 1) = s - j - 1 := by omega
      rw [← hsub] at htl
      have hnd := nodup_flatPairs_pathPairs r s tl i (j + 1)
        (2 * (r + s + 1) - 2 * (j + 1)) hi hj' htl (Or.inr le_rfl)
      simp only [pathPairs, flatPairs, List.nodup_cons, List.mem_cons, not_or]
      refine ⟨⟨by omega, ?_⟩, ?_, hnd⟩
      · rw [mem_flatPairs_pathPairs r s tl i (j + 1) (2 * (r + s + 1) - 2 * (j + 1)) x hi hj' htl]
        omega
      · rw [mem_flatPairs_pathPairs r s tl i (j + 1) (2 * (r + s + 1) - 2 * (j + 1))
          (2 * (r + s + 1) - 2 * j - 1) hi hj' htl]
        omega

def NoCrossPairs (L : List (Nat × Nat)) : Prop :=
  ∀ e1 ∈ L, ∀ e2 ∈ L, ∀ a b c d : Nat,
    a < b → b < c → c < d →
    ((e1.1 = a ∧ e1.2 = c) ∨ (e1.1 = c ∧ e1.2 = a)) →
    ¬ ((e2.1 = b ∧ e2.2 = d) ∨ (e2.1 = d ∧ e2.2 = b))

lemma noCross_cons {x y : Nat} {rest : List (Nat × Nat)}
    (hrest : NoCrossPairs rest)
    (hsep :
      (∀ z ∈ flatPairs rest, max x y < z) ∨
      (∀ z ∈ flatPairs rest, z < min x y) ∨
      (∀ z ∈ flatPairs rest, min x y < z ∧ z < max x y)) :
    NoCrossPairs ((x, y) :: rest) := by
  intro e1 he1 e2 he2 a b c d hab hbc hcd h1 h2
  rcases List.mem_cons.mp he1 with rfl | he1' <;>
  rcases List.mem_cons.mp he2 with rfl | he2'
  · omega
  · have hb : b ∈ flatPairs rest := by
      rcases h2 with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact mem_flatPairs_iff.mpr ⟨e2, he2', Or.inl rfl⟩
      · exact mem_flatPairs_iff.mpr ⟨e2, he2', Or.inr rfl⟩
    have hd : d ∈ flatPairs rest := by
      rcases h2 with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact mem_flatPairs_iff.mpr ⟨e2, he2', Or.inr rfl⟩
      · exact mem_flatPairs_iff.mpr ⟨e2, he2', Or.inl rfl⟩
    rcases hsep with h | h | h
    · have := h b hb; have := h d hd; omega
    · have := h b hb; have := h d hd; omega
    · have := h b hb; have := h d hd; omega
  · have ha : a ∈ flatPairs rest := by
      rcases h1 with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact mem_flatPairs_iff.mpr ⟨e1, he1', Or.inl rfl⟩
      · exact mem_flatPairs_iff.mpr ⟨e1, he1', Or.inr rfl⟩
    have hc : c ∈ flatPairs rest := by
      rcases h1 with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact mem_flatPairs_iff.mpr ⟨e1, he1', Or.inr rfl⟩
      · exact mem_flatPairs_iff.mpr ⟨e1, he1', Or.inl rfl⟩
    rcases hsep with h | h | h
    · have := h a ha; have := h c hc; omega
    · have := h a ha; have := h c hc; omega
    · have := h a ha; have := h c hc; omega
  · exact hrest e1 he1' e2 he2' a b c d hab hbc hcd h1 h2

lemma noCross_pathPairs (r s : Nat) :
    ∀ (w : List Bool) (i j x : Nat),
      i ≤ r → j ≤ s → w ∈ suffPaths (r - i) (s - j) →
      (x ≤ 2 * i ∨ 2 * (r + s + 1) - 2 * j ≤ x) →
      NoCrossPairs (pathPairs r s i j x w)
  | [], i, j, x, hi, hj, hw, hx => by
      intro e1 he1 e2 he2 a b c d hab hbc hcd h1 h2
      simp only [pathPairs, List.mem_singleton] at he1 he2
      subst he1; subst he2
      omega
  | true :: tl, i, j, x, hi, hj, hw, hx => by
      rcases mem_suffPaths_cons_true.mp hw with ⟨hpos, htl⟩
      have hi' : i + 1 ≤ r := by omega
      have hsub : r - (i + 1) = r - i - 1 := by omega
      rw [← hsub] at htl
      have ih := noCross_pathPairs r s tl (i + 1) j (2 * (i + 1)) hi' hj htl (Or.inl le_rfl)
      apply noCross_cons ih
      rcases hx with hxl | hxr
      · left
        intro z hz
        rw [mem_flatPairs_pathPairs r s tl (i + 1) j (2 * (i + 1)) z hi' hj htl] at hz
        omega
      · right; right
        intro z hz
        rw [mem_flatPairs_pathPairs r s tl (i + 1) j (2 * (i + 1)) z hi' hj htl] at hz
        omega
  | false :: tl, i, j, x, hi, hj, hw, hx => by
      rcases mem_suffPaths_cons_false.mp hw with ⟨hpos, htl⟩
      have hj' : j + 1 ≤ s := by omega
      have hsub : s - (j + 1) = s - j - 1 := by omega
      rw [← hsub] at htl
      have ih := noCross_pathPairs r s tl i (j + 1)
        (2 * (r + s + 1) - 2 * (j + 1)) hi hj' htl (Or.inr le_rfl)
      apply noCross_cons ih
      rcases hx with hxl | hxr
      · right; right
        intro z hz
        rw [mem_flatPairs_pathPairs r s tl i (j + 1) (2 * (r + s + 1) - 2 * (j + 1)) z hi hj' htl] at hz
        omega
      · right; left
        intro z hz
        rw [mem_flatPairs_pathPairs r s tl i (j + 1) (2 * (r + s + 1) - 2 * (j + 1)) z hi hj' htl] at hz
        omega

lemma erasure_pathPairs (r s : Nat)
    (starts : Finset (Fin (2 * (r + s + 1))))
    (hstarts : ∀ u : Fin (2 * (r + s + 1)), u ∈ starts ↔
      (0 < u.val ∧ u.val < 2 * r + 1 ∧ u.val % 2 = 1) ∨
      (2 * r + 1 < u.val ∧ u.val % 2 = 0))
    (D : Finset (Fin (2 * (r + s + 1)))) :
    ∀ (w : List Bool) (i j x : Nat) (hxlt : x < 2 * (r + s + 1)),
      i ≤ r → j ≤ s → w ∈ suffPaths (r - i) (s - j) →
      (x ≤ 2 * i ∨ 2 * (r + s + 1) - 2 * j ≤ x) →
      (∀ e ∈ pathPairs r s i j x w, ∀ u v : Fin (2 * (r + s + 1)),
        u.val = e.1 → v.val = e.2 → (u ∈ D ↔ v ∈ D)) →
      let cnt :=
        (if (⟨2 * r + 1, by omega⟩ : Fin (2 * (r + s + 1))) ∈ D then 1 else 0) +
        (filterC starts (fun u : Fin (2 * (r + s + 1)) =>
          2 * i + 1 ≤ u.val ∧ u.val + 1 ≤ 2 * (r + s + 1) - 2 * j - 1 ∧
          ∃ y : Fin (2 * (r + s + 1)), y.val = u.val + 1 ∧ ¬ (u ∈ D ↔ y ∈ D))).card
      ((⟨x, hxlt⟩ : Fin (2 * (r + s + 1))) ∈ D → 1 ≤ cnt) ∧
      ((⟨x, hxlt⟩ : Fin (2 * (r + s + 1))) ∉ D →
        (∃ z : Fin (2 * (r + s + 1)), z.val ∈ flatPairs (pathPairs r s i j x w) ∧ z ∈ D) →
        2 ≤ cnt) := by
  intro w
  induction w with
  | nil =>
      intro i j x hxlt hi hj hw hx hcl
      rcases mem_suffPaths_nil.mp hw with ⟨h1, h2⟩
      have hxb : (⟨x, hxlt⟩ : Fin (2 * (r + s + 1))) ∈ D ↔
          (⟨2 * r + 1, by omega⟩ : Fin (2 * (r + s + 1))) ∈ D :=
        hcl (x, 2 * r + 1) (by simp [pathPairs]) ⟨x, hxlt⟩ ⟨2 * r + 1, by omega⟩ rfl rfl
      constructor
      · intro hxD
        have hbD : (⟨2 * r + 1, by omega⟩ : Fin (2 * (r + s + 1))) ∈ D := hxb.mp hxD
        simp [hbD]
      · intro hxND ⟨z, hz, hzD⟩
        simp only [pathPairs, flatPairs, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with hzx | hzb
        · have hEq : (⟨x, hxlt⟩ : Fin (2 * (r + s + 1))) = z := Fin.ext hzx.symm
          exact False.elim (hxND (hEq ▸ hzD))
        · have hEq : (⟨2 * r + 1, by omega⟩ : Fin (2 * (r + s + 1))) = z := Fin.ext hzb.symm
          exact False.elim (hxND (hxb.mpr (hEq ▸ hzD)))
  | cons dir tl ih =>
      intro i j x hxlt hi hj hw hx hcl
      cases dir with
      | true =>
          rcases mem_suffPaths_cons_true.mp hw with ⟨hpos, htl⟩
          have hi' : i + 1 ≤ r := by omega
          have hsub : r - (i + 1) = r - i - 1 := by omega
          rw [← hsub] at htl
          have hx'lt : 2 * (i + 1) < 2 * (r + s + 1) := by omega
          have hylt : 2 * i + 1 < 2 * (r + s + 1) := by omega
          have hcl' : ∀ e ∈ pathPairs r s (i + 1) j (2 * (i + 1)) tl,
              ∀ u v : Fin (2 * (r + s + 1)), u.val = e.1 → v.val = e.2 → (u ∈ D ↔ v ∈ D) :=
            fun e he => hcl e (List.mem_cons_of_mem _ he)
          have hIH := ih (i + 1) j (2 * (i + 1)) hx'lt hi' hj htl (Or.inl le_rfl) hcl'
          have hxy : (⟨x, hxlt⟩ : Fin (2 * (r + s + 1))) ∈ D ↔
              (⟨2 * i + 1, hylt⟩ : Fin (2 * (r + s + 1))) ∈ D :=
            hcl (x, 2 * i + 1) List.mem_cons_self _ _ rfl rfl
          let n := 2 * (r + s + 1)
          let S_big := filterC starts (fun u : Fin n =>
            2 * i + 1 ≤ u.val ∧ u.val + 1 ≤ n - 2 * j - 1 ∧
            ∃ y : Fin n, y.val = u.val + 1 ∧ ¬ (u ∈ D ↔ y ∈ D))
          let S_sub := filterC starts (fun u : Fin n =>
            2 * (i + 1) + 1 ≤ u.val ∧ u.val + 1 ≤ n - 2 * j - 1 ∧
            ∃ y : Fin n, y.val = u.val + 1 ∧ ¬ (u ∈ D ↔ y ∈ D))
          have hsub_le : S_sub ⊆ S_big := by
            intro u hu
            simp only [S_sub, S_big, mem_filterC] at hu ⊢
            exact ⟨hu.1, by omega, hu.2.2.1, hu.2.2.2⟩
          have hcard_le : S_sub.card ≤ S_big.card := Finset.card_le_card hsub_le
          have hnot_in_sub : (⟨2 * i + 1, hylt⟩ : Fin n) ∉ S_sub := by
            simp only [S_sub, mem_filterC]
            intro h; omega
          have hin_big_of_split : ¬ ((⟨2 * i + 1, hylt⟩ : Fin n) ∈ D ↔
              (⟨2 * (i + 1), hx'lt⟩ : Fin n) ∈ D) → (⟨2 * i + 1, hylt⟩ : Fin n) ∈ S_big := by
            intro hsp
            simp only [S_big, mem_filterC]
            refine ⟨(hstarts ⟨2 * i + 1, hylt⟩).mpr
                (Or.inl ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩),
              by omega, by omega, ⟨2 * (i + 1), hx'lt⟩,
              by dsimp only; omega, hsp⟩
          constructor
          · intro hxD
            have hyD : (⟨2 * i + 1, hylt⟩ : Fin n) ∈ D := hxy.mp hxD
            show 1 ≤ (if (⟨2 * r + 1, by omega⟩ : Fin n) ∈ D then 1 else 0) + S_big.card
            by_cases hx'D : (⟨2 * (i + 1), hx'lt⟩ : Fin n) ∈ D
            · have h1 : 1 ≤ (if (⟨2 * r + 1, by omega⟩ : Fin n) ∈ D then 1 else 0) + S_sub.card :=
                hIH.1 hx'D
              omega
            · have hmem : (⟨2 * i + 1, hylt⟩ : Fin n) ∈ S_big :=
                hin_big_of_split (fun h => hx'D (h.mp hyD))
              have hlt : S_sub.card < S_big.card :=
                Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_le, fun hEq =>
                  hnot_in_sub (hEq ▸ hmem)⟩)
              omega
          · intro hxND ⟨z, hz, hzD⟩
            have hyND : (⟨2 * i + 1, hylt⟩ : Fin n) ∉ D := fun h => hxND (hxy.mpr h)
            have hz' : z.val ∈ flatPairs (pathPairs r s (i + 1) j (2 * (i + 1)) tl) := by
              simp only [pathPairs, flatPairs, List.mem_cons] at hz
              rcases hz with h1 | h2 | h3
              · have hEq : (⟨x, hxlt⟩ : Fin n) = z := Fin.ext h1.symm
                exact absurd (hEq ▸ hzD) hxND
              · have hEq : (⟨2 * i + 1, hylt⟩ : Fin n) = z := Fin.ext h2.symm
                exact absurd (hEq ▸ hzD) hyND
              · exact h3
            show 2 ≤ (if (⟨2 * r + 1, by omega⟩ : Fin n) ∈ D then 1 else 0) + S_big.card
            by_cases hx'D : (⟨2 * (i + 1), hx'lt⟩ : Fin n) ∈ D
            · have hmem : (⟨2 * i + 1, hylt⟩ : Fin n) ∈ S_big :=
                hin_big_of_split (fun h => hyND (h.mpr hx'D))
              have hlt : S_sub.card < S_big.card :=
                Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_le, fun hEq =>
                  hnot_in_sub (hEq ▸ hmem)⟩)
              have h1 : 1 ≤ (if (⟨2 * r + 1, by omega⟩ : Fin n) ∈ D then 1 else 0) + S_sub.card :=
                hIH.1 hx'D
              omega
            · have h2 : 2 ≤ (if (⟨2 * r + 1, by omega⟩ : Fin n) ∈ D then 1 else 0) + S_sub.card :=
                hIH.2 hx'D ⟨z, hz', hzD⟩
              omega
      | false =>
          rcases mem_suffPaths_cons_false.mp hw with ⟨hpos, htl⟩
          have hj' : j + 1 ≤ s := by omega
          have hsub : s - (j + 1) = s - j - 1 := by omega
          rw [← hsub] at htl
          let n := 2 * (r + s + 1)
          have hx'lt : n - 2 * (j + 1) < n := by omega
          have hylt : n - 2 * j - 1 < n := by omega
          have hcl' : ∀ e ∈ pathPairs r s i (j + 1) (n - 2 * (j + 1)) tl,
              ∀ u v : Fin n, u.val = e.1 → v.val = e.2 → (u ∈ D ↔ v ∈ D) :=
            fun e he => hcl e (List.mem_cons_of_mem _ he)
          have hIH := ih i (j + 1) (n - 2 * (j + 1)) hx'lt hi hj' htl (Or.inr le_rfl) hcl'
          have hxy : (⟨x, hxlt⟩ : Fin n) ∈ D ↔ (⟨n - 2 * j - 1, hylt⟩ : Fin n) ∈ D :=
            hcl (x, n - 2 * j - 1) List.mem_cons_self _ _ rfl rfl
          let S_big := filterC starts (fun u : Fin n =>
            2 * i + 1 ≤ u.val ∧ u.val + 1 ≤ n - 2 * j - 1 ∧
            ∃ y : Fin n, y.val = u.val + 1 ∧ ¬ (u ∈ D ↔ y ∈ D))
          let S_sub := filterC starts (fun u : Fin n =>
            2 * i + 1 ≤ u.val ∧ u.val + 1 ≤ n - 2 * (j + 1) - 1 ∧
            ∃ y : Fin n, y.val = u.val + 1 ∧ ¬ (u ∈ D ↔ y ∈ D))
          have hsub_le : S_sub ⊆ S_big := by
            intro u hu
            simp only [S_sub, S_big, mem_filterC] at hu ⊢
            exact ⟨hu.1, hu.2.1, by omega, hu.2.2.2⟩
          have hcard_le : S_sub.card ≤ S_big.card := Finset.card_le_card hsub_le
          have hnot_in_sub : (⟨n - 2 * (j + 1), hx'lt⟩ : Fin n) ∉ S_sub := by
            simp only [S_sub, mem_filterC]
            intro h; omega
          have hin_big_of_split : ¬ ((⟨n - 2 * (j + 1), hx'lt⟩ : Fin n) ∈ D ↔
              (⟨n - 2 * j - 1, hylt⟩ : Fin n) ∈ D) → (⟨n - 2 * (j + 1), hx'lt⟩ : Fin n) ∈ S_big := by
            intro hsp
            simp only [S_big, mem_filterC]
            refine ⟨(hstarts ⟨n - 2 * (j + 1), hx'lt⟩).mpr
                (Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩),
              by omega, by omega, ⟨n - 2 * j - 1, hylt⟩,
              by dsimp only; omega, hsp⟩
          constructor
          · intro hxD
            have hyD : (⟨n - 2 * j - 1, hylt⟩ : Fin n) ∈ D := hxy.mp hxD
            show 1 ≤ (if (⟨2 * r + 1, by omega⟩ : Fin n) ∈ D then 1 else 0) + S_big.card
            by_cases hx'D : (⟨n - 2 * (j + 1), hx'lt⟩ : Fin n) ∈ D
            · have h1 : 1 ≤ (if (⟨2 * r + 1, by omega⟩ : Fin n) ∈ D then 1 else 0) + S_sub.card :=
                hIH.1 hx'D
              omega
            · have hmem : (⟨n - 2 * (j + 1), hx'lt⟩ : Fin n) ∈ S_big :=
                hin_big_of_split (fun h => hx'D (h.mpr hyD))
              have hlt : S_sub.card < S_big.card :=
                Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_le, fun hEq =>
                  hnot_in_sub (hEq ▸ hmem)⟩)
              omega
          · intro hxND ⟨z, hz, hzD⟩
            have hyND : (⟨n - 2 * j - 1, hylt⟩ : Fin n) ∉ D := fun h => hxND (hxy.mpr h)
            have hz' : z.val ∈ flatPairs (pathPairs r s i (j + 1) (n - 2 * (j + 1)) tl) := by
              simp only [pathPairs, flatPairs, List.mem_cons] at hz
              rcases hz with h1 | h2 | h3
              · have hEq : (⟨x, hxlt⟩ : Fin n) = z := Fin.ext h1.symm
                exact absurd (hEq ▸ hzD) hxND
              · have hEq : (⟨n - 2 * j - 1, hylt⟩ : Fin n) = z := Fin.ext h2.symm
                exact absurd (hEq ▸ hzD) hyND
              · exact h3
            show 2 ≤ (if (⟨2 * r + 1, by omega⟩ : Fin n) ∈ D then 1 else 0) + S_big.card
            by_cases hx'D : (⟨n - 2 * (j + 1), hx'lt⟩ : Fin n) ∈ D
            · have hmem : (⟨n - 2 * (j + 1), hx'lt⟩ : Fin n) ∈ S_big :=
                hin_big_of_split (fun h => hyND (h.mp hx'D))
              have hlt : S_sub.card < S_big.card :=
                Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_le, fun hEq =>
                  hnot_in_sub (hEq ▸ hmem)⟩)
              have h1 : 1 ≤ (if (⟨2 * r + 1, by omega⟩ : Fin n) ∈ D then 1 else 0) + S_sub.card :=
                hIH.1 hx'D
              omega
            · have h2 : 2 ≤ (if (⟨2 * r + 1, by omega⟩ : Fin n) ∈ D then 1 else 0) + S_sub.card :=
                hIH.2 hx'D ⟨z, hz', hzD⟩
              omega

def pathMate (r s : Nat) (w : List Bool) (z : Fin (2 * (r + s + 1))) :
    Fin (2 * (r + s + 1)) :=
  let v := lookupPair (pathPairs r s 0 0 0 w) z.val
  if h : v < 2 * (r + s + 1) then ⟨v, h⟩ else z

lemma pathMate_val {r s : Nat} {w : List Bool} (hw : w ∈ suffPaths r s)
    (z : Fin (2 * (r + s + 1))) :
    (pathMate r s w z).val = lookupPair (pathPairs r s 0 0 0 w) z.val := by
  have hmem : z.val ∈ flatPairs (pathPairs r s 0 0 0 w) := by
    rw [mem_flatPairs_pathPairs r s w 0 0 0 z.val (Nat.zero_le _) (Nat.zero_le _) (by simpa using hw)]
    omega
  have hnd : (flatPairs (pathPairs r s 0 0 0 w)).Nodup :=
    nodup_flatPairs_pathPairs r s w 0 0 0 (Nat.zero_le _) (Nat.zero_le _)
      (by simpa using hw) (Or.inl le_rfl)
  have hvmem := (lookupPair_props hnd hmem).1
  rw [mem_flatPairs_pathPairs r s w 0 0 0 _ (Nat.zero_le _) (Nat.zero_le _) (by simpa using hw)] at hvmem
  have hvlt : lookupPair (pathPairs r s 0 0 0 w) z.val < 2 * (r + s + 1) := by omega
  simp [pathMate, hvlt]

lemma pathMate_valid {r s : Nat} {w : List Bool} (hw : w ∈ suffPaths r s)
    (singles starts : Finset (Fin (2 * (r + s + 1))))
    (hsingles : ∀ x : Fin (2 * (r + s + 1)), x ∈ singles ↔ x.val = 0 ∨ x.val = 2 * r + 1)
    (hstarts : ∀ u : Fin (2 * (r + s + 1)), u ∈ starts ↔
      (0 < u.val ∧ u.val < 2 * r + 1 ∧ u.val % 2 = 1) ∨
      (2 * r + 1 < u.val ∧ u.val % 2 = 0)) :
    (∀ x, pathMate r s w (pathMate r s w x) = x ∧ pathMate r s w x ≠ x) ∧
    (∀ i j k l, i < j → j < k → k < l → pathMate r s w i = k → pathMate r s w j ≠ l) ∧
    ∀ D : Finset (Fin (2 * (r + s + 1))), D.Nonempty → (∀ x, x ∈ D ↔ pathMate r s w x ∈ D) →
      2 ≤ (D ∩ singles).card + (filterC starts (fun x => ∃ y : Fin (2 * (r + s + 1)),
        y.val = x.val + 1 ∧ ¬ (x ∈ D ↔ y ∈ D))).card := by
  let n := 2 * (r + s + 1)
  let L := pathPairs r s 0 0 0 w
  have hw0 : w ∈ suffPaths (r - 0) (s - 0) := by simpa using hw
  have hflat : ∀ z : Nat, z ∈ flatPairs L ↔ z < n := by
    intro z
    rw [mem_flatPairs_pathPairs r s w 0 0 0 z (Nat.zero_le _) (Nat.zero_le _) hw0]
    omega
  have hnd : (flatPairs L).Nodup :=
    nodup_flatPairs_pathPairs r s w 0 0 0 (Nat.zero_le _) (Nat.zero_le _) hw0 (Or.inl le_rfl)
  have hnc : NoCrossPairs L :=
    noCross_pathPairs r s w 0 0 0 (Nat.zero_le _) (Nat.zero_le _) hw0 (Or.inl le_rfl)
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have hp := lookupPair_props hnd ((hflat x.val).mpr x.isLt)
    constructor
    · apply Fin.ext
      rw [pathMate_val hw, pathMate_val hw]
      exact hp.2.1
    · intro hEq
      apply hp.2.2.1
      have := congrArg Fin.val hEq
      rwa [pathMate_val hw] at this
  · intro i j k l hij hjk hkl hik hjl
    have hpi := lookupPair_props hnd ((hflat i.val).mpr i.isLt)
    have hpj := lookupPair_props hnd ((hflat j.val).mpr j.isLt)
    have hki : lookupPair L i.val = k.val := by
      have := congrArg Fin.val hik; rwa [pathMate_val hw] at this
    have hlj : lookupPair L j.val = l.val := by
      have := congrArg Fin.val hjl; rwa [pathMate_val hw] at this
    have he1 : (i.val, k.val) ∈ L ∨ (k.val, i.val) ∈ L := by
      rw [← hki]; exact hpi.2.2.2
    have he2 : (j.val, l.val) ∈ L ∨ (l.val, j.val) ∈ L := by
      rw [← hlj]; exact hpj.2.2.2
    rcases he1 with h1 | h1 <;> rcases he2 with h2 | h2
    · exact hnc _ h1 _ h2 i.val j.val k.val l.val hij hjk hkl (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
    · exact hnc _ h1 _ h2 i.val j.val k.val l.val hij hjk hkl (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
    · exact hnc _ h1 _ h2 i.val j.val k.val l.val hij hjk hkl (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
    · exact hnc _ h1 _ h2 i.val j.val k.val l.val hij hjk hkl (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
  · intro D hDne hDcl
    have hcl_pairs : ∀ e ∈ L, ∀ u v : Fin n, u.val = e.1 → v.val = e.2 → (u ∈ D ↔ v ∈ D) := by
      intro ⟨a, b⟩ hab u v hu hv
      have hlu : lookupPair L u.val = v.val := by rw [hu, hv]; exact lookupPair_left hnd hab
      have hm : pathMate r s w u = v := Fin.ext (by rw [pathMate_val hw, hlu])
      rw [← hm]
      exact hDcl u
    have her := erasure_pathPairs r s starts hstarts D w 0 0 0 (by omega)
      (Nat.zero_le _) (Nat.zero_le _) hw0 (Or.inl le_rfl) hcl_pairs
    let S_all := filterC starts (fun x : Fin n => ∃ y : Fin n, y.val = x.val + 1 ∧ ¬ (x ∈ D ↔ y ∈ D))
    let S_in := filterC starts (fun u : Fin n =>
      2 * 0 + 1 ≤ u.val ∧ u.val + 1 ≤ n - 2 * 0 - 1 ∧
      ∃ y : Fin n, y.val = u.val + 1 ∧ ¬ (u ∈ D ↔ y ∈ D))
    have hSin_le : S_in.card ≤ S_all.card := by
      apply Finset.card_le_card
      intro u hu
      simp only [S_in, S_all, mem_filterC] at hu ⊢
      exact ⟨hu.1, hu.2.2.2⟩
    let z0 : Fin n := ⟨0, by omega⟩
    let zb : Fin n := ⟨2 * r + 1, by omega⟩
    have h0b : z0 ≠ zb := by intro h; have := congrArg Fin.val h; dsimp [z0, zb] at this; omega
    have hz0s : z0 ∈ singles := (hsingles z0).mpr (Or.inl rfl)
    have hzbs : zb ∈ singles := (hsingles zb).mpr (Or.inr rfl)
    by_cases h0D : z0 ∈ D
    · have h1 := her.1 h0D
      by_cases hbD : zb ∈ D
      · have h2 : ({z0, zb} : Finset (Fin n)) ⊆ D ∩ singles := by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨h0D, hz0s⟩
          · exact Finset.mem_inter.mpr ⟨hbD, hzbs⟩
        have hcard : 2 ≤ (D ∩ singles).card := by
          calc 2 = ({z0, zb} : Finset (Fin n)).card := by rw [Finset.card_pair h0b]
            _ ≤ (D ∩ singles).card := Finset.card_le_card h2
        omega
      · have h0mem : z0 ∈ D ∩ singles := Finset.mem_inter.mpr ⟨h0D, hz0s⟩
        have hsing1 : 1 ≤ (D ∩ singles).card := Finset.card_pos.mpr ⟨z0, h0mem⟩
        have h1' : 1 ≤ (if zb ∈ D then 1 else 0) + S_in.card := h1
        simp only [hbD, ↓reduceIte, zero_add] at h1'
        show 2 ≤ (D ∩ singles).card + S_all.card
        omega
    · rcases hDne with ⟨z, hzD⟩
      have h2 := her.2 h0D ⟨z, (hflat z.val).mpr z.isLt, hzD⟩
      by_cases hbD : zb ∈ D
      · have hbmem : zb ∈ D ∩ singles := Finset.mem_inter.mpr ⟨hbD, hzbs⟩
        have hsing1 : 1 ≤ (D ∩ singles).card := Finset.card_pos.mpr ⟨zb, hbmem⟩
        have h2' : 2 ≤ (if zb ∈ D then 1 else 0) + S_in.card := h2
        simp only [hbD, ↓reduceIte] at h2'
        show 2 ≤ (D ∩ singles).card + S_all.card
        omega
      · have h2' : 2 ≤ (if zb ∈ D then 1 else 0) + S_in.card := h2
        simp only [hbD, ↓reduceIte, zero_add] at h2'
        show 2 ≤ (D ∩ singles).card + S_all.card
        omega

lemma prod_pairs_eq_finset {K : Type} [CommSemiring K] {n : Nat} (W : Nat × Nat → K)
    (mate : Fin n → Fin n) :
    ∀ (L : List (Nat × Nat)),
      (flatPairs L).Nodup →
      (∀ z ∈ flatPairs L, z < n) →
      (∀ e ∈ L, ∀ u v : Fin n, u.val = e.1 → v.val = e.2 → mate u = v ∧ mate v = u) →
      (∏ x ∈ (Finset.univ : Finset (Fin n)).filter (fun x => x.val ∈ flatPairs L ∧ x < mate x),
        W (edge x.val (mate x).val)) =
      (L.map (fun e => W (edge e.1 e.2))).prod
  | [], _, _, _ => by simp [flatPairs]
  | (a, b) :: rest, hnd, hlt, hmate => by
      simp only [flatPairs, List.nodup_cons, List.mem_cons, not_or] at hnd
      rcases hnd with ⟨⟨hab, ha⟩, hb, hnd'⟩
      have halt : a < n := hlt a (by simp [flatPairs])
      have hblt : b < n := hlt b (by simp [flatPairs])
      have hlt' : ∀ z ∈ flatPairs rest, z < n :=
        fun z hz => hlt z (by simp [flatPairs, hz])
      have hmate' : ∀ e ∈ rest, ∀ u v : Fin n, u.val = e.1 → v.val = e.2 → mate u = v ∧ mate v = u :=
        fun e he => hmate e (List.mem_cons_of_mem _ he)
      have ih := prod_pairs_eq_finset W mate rest hnd' hlt' hmate'
      have hmab := hmate (a, b) List.mem_cons_self ⟨a, halt⟩ ⟨b, hblt⟩ rfl rfl
      let S_big := (Finset.univ : Finset (Fin n)).filter
        (fun x => x.val ∈ flatPairs ((a, b) :: rest) ∧ x < mate x)
      let S_sub := (Finset.univ : Finset (Fin n)).filter
        (fun x => x.val ∈ flatPairs rest ∧ x < mate x)
      by_cases hltab : a < b
      · let x0 : Fin n := ⟨a, halt⟩
        have hEq : S_big = insert x0 S_sub := by
          ext x
          simp only [S_big, S_sub, flatPairs, List.mem_cons, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_insert]
          constructor
          · rintro ⟨hx1 | hx2 | hx3, hxlt⟩
            · left; exact Fin.ext hx1
            · exfalso
              have hxEq : x = ⟨b, hblt⟩ := Fin.ext hx2
              rw [hxEq, hmab.2] at hxlt
              exact Nat.not_lt.mpr hltab.le hxlt
            · right; exact ⟨hx3, hxlt⟩
          · rintro (rfl | ⟨hx3, hxlt⟩)
            · refine ⟨Or.inl rfl, ?_⟩
              show (⟨a, halt⟩ : Fin n) < mate ⟨a, halt⟩
              rw [hmab.1]; exact hltab
            · exact ⟨Or.inr (Or.inr hx3), hxlt⟩
        have hx0not : x0 ∉ S_sub := by
          simp only [S_sub, Finset.mem_filter, x0]; intro h; exact ha h.2.1
        show ∏ x ∈ S_big, W (edge x.val (mate x).val) =
          W (edge a b) * (rest.map (fun e => W (edge e.1 e.2))).prod
        rw [hEq, Finset.prod_insert hx0not, ih]
        congr 1
        have : (mate x0).val = b := by
          show (mate ⟨a, halt⟩).val = b; rw [hmab.1]
        rw [this]
      · have hltba : b < a := by omega
        let x0 : Fin n := ⟨b, hblt⟩
        have hEq : S_big = insert x0 S_sub := by
          ext x
          simp only [S_big, S_sub, flatPairs, List.mem_cons, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_insert]
          constructor
          · rintro ⟨hx1 | hx2 | hx3, hxlt⟩
            · exfalso
              have hxEq : x = ⟨a, halt⟩ := Fin.ext hx1
              rw [hxEq, hmab.1] at hxlt
              exact Nat.not_lt.mpr hltba.le hxlt
            · left; exact Fin.ext hx2
            · right; exact ⟨hx3, hxlt⟩
          · rintro (rfl | ⟨hx3, hxlt⟩)
            · refine ⟨Or.inr (Or.inl rfl), ?_⟩
              show (⟨b, hblt⟩ : Fin n) < mate ⟨b, hblt⟩
              rw [hmab.2]; exact hltba
            · exact ⟨Or.inr (Or.inr hx3), hxlt⟩
        have hx0not : x0 ∉ S_sub := by
          simp only [S_sub, Finset.mem_filter, x0]; intro h; exact hb h.2.1
        show ∏ x ∈ S_big, W (edge x.val (mate x).val) =
          W (edge a b) * (rest.map (fun e => W (edge e.1 e.2))).prod
        rw [hEq, Finset.prod_insert hx0not, ih]
        congr 1
        have : (mate x0).val = a := by
          show (mate ⟨b, hblt⟩).val = a; rw [hmab.2]
        rw [this, edge_comm]

lemma pathMate_weight {K : Type} [CommSemiring K] {r s : Nat} (W : Nat × Nat → K)
    {w : List Bool} (hw : w ∈ suffPaths r s) :
    (∏ x ∈ (Finset.univ : Finset (Fin (2 * (r + s + 1)))).filter
        (fun x => x < pathMate r s w x),
      W (edge x.val (pathMate r s w x).val)) =
    pathWeight r s W 0 0 0 w := by
  let n := 2 * (r + s + 1)
  let L := pathPairs r s 0 0 0 w
  have hw0 : w ∈ suffPaths (r - 0) (s - 0) := by simpa using hw
  have hflat : ∀ z : Nat, z ∈ flatPairs L ↔ z < n := by
    intro z
    rw [mem_flatPairs_pathPairs r s w 0 0 0 z (Nat.zero_le _) (Nat.zero_le _) hw0]
    omega
  have hnd : (flatPairs L).Nodup :=
    nodup_flatPairs_pathPairs r s w 0 0 0 (Nat.zero_le _) (Nat.zero_le _) hw0 (Or.inl le_rfl)
  have hmate : ∀ e ∈ L, ∀ u v : Fin n, u.val = e.1 → v.val = e.2 →
      pathMate r s w u = v ∧ pathMate r s w v = u := by
    intro ⟨a, b⟩ hab u v hu hv
    constructor
    · apply Fin.ext; rw [pathMate_val hw, hu, hv]; exact lookupPair_left hnd hab
    · apply Fin.ext; rw [pathMate_val hw, hu, hv]; exact lookupPair_right hnd hab
  have hfilt : (Finset.univ : Finset (Fin n)).filter (fun x => x < pathMate r s w x) =
      (Finset.univ : Finset (Fin n)).filter (fun x => x.val ∈ flatPairs L ∧ x < pathMate r s w x) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨(hflat x.val).mpr x.isLt, h⟩, fun h => h.2⟩
  rw [hfilt, prod_pairs_eq_finset W (pathMate r s w) L hnd (fun z hz => (hflat z).mp hz) hmate,
    pathWeight_eq_prod]

lemma pathPairs_injective (r s : Nat) :
    ∀ (w1 w2 : List Bool) (i j x : Nat),
      i ≤ r → j ≤ s →
      w1 ∈ suffPaths (r - i) (s - j) →
      w2 ∈ suffPaths (r - i) (s - j) →
      (x ≤ 2 * i ∨ 2 * (r + s + 1) - 2 * j ≤ x) →
      (∀ z, z ∈ flatPairs (pathPairs r s i j x w1) →
        lookupPair (pathPairs r s i j x w1) z = lookupPair (pathPairs r s i j x w2) z) →
      w1 = w2
  | [], [], _, _, _, _, _, _, _, _, _ => rfl
  | [], true :: _, i, j, _, hi, hj, hw1, hw2, _, _ => by
      rcases mem_suffPaths_nil.mp hw1 with ⟨h1, _⟩
      rcases mem_suffPaths_cons_true.mp hw2 with ⟨h2, _⟩
      omega
  | [], false :: _, i, j, _, hi, hj, hw1, hw2, _, _ => by
      rcases mem_suffPaths_nil.mp hw1 with ⟨_, h1⟩
      rcases mem_suffPaths_cons_false.mp hw2 with ⟨h2, _⟩
      omega
  | true :: _, [], i, j, _, hi, hj, hw1, hw2, _, _ => by
      rcases mem_suffPaths_cons_true.mp hw1 with ⟨h1, _⟩
      rcases mem_suffPaths_nil.mp hw2 with ⟨h2, _⟩
      omega
  | false :: _, [], i, j, _, hi, hj, hw1, hw2, _, _ => by
      rcases mem_suffPaths_cons_false.mp hw1 with ⟨h1, _⟩
      rcases mem_suffPaths_nil.mp hw2 with ⟨h2, _⟩
      omega
  | true :: tl1, false :: tl2, i, j, x, hi, hj, hw1, hw2, hx, heq => by
      rcases mem_suffPaths_cons_true.mp hw1 with ⟨h1, _⟩
      rcases mem_suffPaths_cons_false.mp hw2 with ⟨h2, _⟩
      have hxmem : x ∈ flatPairs (pathPairs r s i j x (true :: tl1)) := by
        simp [pathPairs, flatPairs]
      have hEqx := heq x hxmem
      simp only [pathPairs, lookupPair, ↓reduceIte] at hEqx
      omega
  | false :: tl1, true :: tl2, i, j, x, hi, hj, hw1, hw2, hx, heq => by
      rcases mem_suffPaths_cons_false.mp hw1 with ⟨h1, _⟩
      rcases mem_suffPaths_cons_true.mp hw2 with ⟨h2, _⟩
      have hxmem : x ∈ flatPairs (pathPairs r s i j x (false :: tl1)) := by
        simp [pathPairs, flatPairs]
      have hEqx := heq x hxmem
      simp only [pathPairs, lookupPair, ↓reduceIte] at hEqx
      omega
  | true :: tl1, true :: tl2, i, j, x, hi, hj, hw1, hw2, hx, heq => by
      rcases mem_suffPaths_cons_true.mp hw1 with ⟨h1, htl1⟩
      rcases mem_suffPaths_cons_true.mp hw2 with ⟨h2, htl2⟩
      have hi' : i + 1 ≤ r := by omega
      have hsub : r - (i + 1) = r - i - 1 := by omega
      rw [← hsub] at htl1 htl2
      congr 1
      apply pathPairs_injective r s tl1 tl2 (i + 1) j (2 * (i + 1)) hi' hj htl1 htl2 (Or.inl le_rfl)
      intro z hz
      have hz1 : z ∈ flatPairs (pathPairs r s i j x (true :: tl1)) := by
        simp [pathPairs, flatPairs, hz]
      have hEqz := heq z hz1
      rw [mem_flatPairs_pathPairs r s tl1 (i + 1) j (2 * (i + 1)) z hi' hj htl1] at hz
      have hzx : z ≠ x := by omega
      have hzy : z ≠ 2 * i + 1 := by omega
      simp only [pathPairs, lookupPair, hzx, hzy, ↓reduceIte] at hEqz
      exact hEqz
  | false :: tl1, false :: tl2, i, j, x, hi, hj, hw1, hw2, hx, heq => by
      rcases mem_suffPaths_cons_false.mp hw1 with ⟨h1, htl1⟩
      rcases mem_suffPaths_cons_false.mp hw2 with ⟨h2, htl2⟩
      have hj' : j + 1 ≤ s := by omega
      have hsub : s - (j + 1) = s - j - 1 := by omega
      rw [← hsub] at htl1 htl2
      congr 1
      apply pathPairs_injective r s tl1 tl2 i (j + 1)
        (2 * (r + s + 1) - 2 * (j + 1)) hi hj' htl1 htl2 (Or.inr le_rfl)
      intro z hz
      have hz1 : z ∈ flatPairs (pathPairs r s i j x (false :: tl1)) := by
        simp [pathPairs, flatPairs, hz]
      have hEqz := heq z hz1
      rw [mem_flatPairs_pathPairs r s tl1 i (j + 1)
        (2 * (r + s + 1) - 2 * (j + 1)) z hi hj' htl1] at hz
      have hzx : z ≠ x := by omega
      have hzy : z ≠ 2 * (r + s + 1) - 2 * j - 1 := by omega
      simp only [pathPairs, lookupPair, hzx, hzy, ↓reduceIte] at hEqz
      exact hEqz

lemma pathMate_inj {r s : Nat} {w1 w2 : List Bool}
    (hw1 : w1 ∈ suffPaths r s) (hw2 : w2 ∈ suffPaths r s)
    (heq : pathMate r s w1 = pathMate r s w2) : w1 = w2 := by
  have hw1' : w1 ∈ suffPaths (r - 0) (s - 0) := by simpa using hw1
  have hw2' : w2 ∈ suffPaths (r - 0) (s - 0) := by simpa using hw2
  apply pathPairs_injective r s w1 w2 0 0 0 (Nat.zero_le _) (Nat.zero_le _) hw1' hw2' (Or.inl le_rfl)
  intro z hz
  rw [mem_flatPairs_pathPairs r s w1 0 0 0 z (Nat.zero_le _) (Nat.zero_le _) hw1'] at hz
  have hzlt : z < 2 * (r + s + 1) := by omega
  have h := congrArg (fun f => (f ⟨z, hzlt⟩).val) heq
  rwa [pathMate_val hw1, pathMate_val hw2] at h

lemma card_even_of_fpf_invol {n : Nat} (mate : Fin n → Fin n)
    (hinv : ∀ x, mate (mate x) = x ∧ mate x ≠ x)
    (D : Finset (Fin n)) (hD : ∀ x, x ∈ D ↔ mate x ∈ D) :
    D.card % 2 = 0 := by
  let A := D.filter (fun x => x < mate x)
  let B := D.filter (fun x => mate x < x)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hA hB
    simp only [A, B, Finset.mem_filter] at hA hB
    exact lt_asymm hA.2 hB.2
  have hunion : A ∪ B = D := by
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hx
      rcases lt_trichotomy x (mate x) with h1 | h2 | h3
      · exact Or.inl ⟨hx, h1⟩
      · exact absurd h2.symm (hinv x).2
      · exact Or.inr ⟨hx, h3⟩
  have hcard : A.card = B.card := by
    apply Finset.card_bij (fun x _ => mate x)
    · intro x hx
      simp only [A, B, Finset.mem_filter] at hx ⊢
      refine ⟨(hD x).mp hx.1, ?_⟩
      rw [(hinv x).1]
      exact hx.2
    · intro x1 _ x2 _ h
      have := congrArg mate h
      rwa [(hinv x1).1, (hinv x2).1] at this
    · intro y hy
      simp only [A, B, Finset.mem_filter] at hy ⊢
      refine ⟨mate y, ⟨(hD y).mp hy.1, ?_⟩, (hinv y).1⟩
      rw [(hinv y).1]
      exact hy.2
  have htot : D.card = A.card + B.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  omega

lemma card_fin_interval {n a b : Nat} (hbn : b ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter (fun z : Fin n => a ≤ z.val ∧ z.val < b)).card = b - a := by
  have hbij :
      ((Finset.univ : Finset (Fin n)).filter (fun z : Fin n => a ≤ z.val ∧ z.val < b)).card =
      (Finset.Ico a b).card := by
    apply Finset.card_bij (fun z _ => z.val)
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hz ⊢
      exact hz
    · intro z1 _ z2 _ h; exact Fin.ext h
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      refine ⟨⟨k, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hk
  rw [hbij, Nat.card_Ico]

lemma mate_decompose {r s : Nat}
    (singles starts : Finset (Fin (2 * (r + s + 1))))
    (hsingles : ∀ x : Fin (2 * (r + s + 1)), x ∈ singles ↔ x.val = 0 ∨ x.val = 2 * r + 1)
    (hstarts : ∀ u : Fin (2 * (r + s + 1)), u ∈ starts ↔
      (0 < u.val ∧ u.val < 2 * r + 1 ∧ u.val % 2 = 1) ∨
      (2 * r + 1 < u.val ∧ u.val % 2 = 0))
    (mate : Fin (2 * (r + s + 1)) → Fin (2 * (r + s + 1)))
    (hinv : ∀ x, mate (mate x) = x ∧ mate x ≠ x)
    (hnc : ∀ i j k l, i < j → j < k → k < l → mate i = k → mate j ≠ l)
    (her : ∀ D : Finset (Fin (2 * (r + s + 1))), D.Nonempty → (∀ x, x ∈ D ↔ mate x ∈ D) →
      2 ≤ (D ∩ singles).card + (filterC starts (fun x => ∃ y : Fin (2 * (r + s + 1)),
        y.val = x.val + 1 ∧ ¬ (x ∈ D ↔ y ∈ D))).card) :
    ∀ d i j x (_hxlt : x < 2 * (r + s + 1)),
      i ≤ r → j ≤ s → (r - i) + (s - j) = d →
      (x ≤ 2 * i ∨ 2 * (r + s + 1) - 2 * j ≤ x) →
      (∀ z : Fin (2 * (r + s + 1)),
        (z.val = x ∨ (2 * i + 1 ≤ z.val ∧ z.val ≤ 2 * (r + s + 1) - 2 * j - 1)) ↔
        ((mate z).val = x ∨
          (2 * i + 1 ≤ (mate z).val ∧ (mate z).val ≤ 2 * (r + s + 1) - 2 * j - 1))) →
      ∃ w ∈ suffPaths (r - i) (s - j),
        ∀ e ∈ pathPairs r s i j x w, ∀ u v : Fin (2 * (r + s + 1)),
          u.val = e.1 → v.val = e.2 → mate u = v := by
  let n := 2 * (r + s + 1)
  intro d
  induction d with
  | zero =>
      intro i j x hxlt hi hj hd hx hcl
      have hir : i = r := by omega
      have hjs : j = s := by omega
      have hxU : (mate ⟨x, hxlt⟩).val = x ∨
          (2 * i + 1 ≤ (mate ⟨x, hxlt⟩).val ∧ (mate ⟨x, hxlt⟩).val ≤ n - 2 * j - 1) :=
        (hcl ⟨x, hxlt⟩).mp (Or.inl rfl)
      have hxne : (mate ⟨x, hxlt⟩).val ≠ x := fun h => (hinv ⟨x, hxlt⟩).2 (Fin.ext h)
      have hmb : (mate ⟨x, hxlt⟩).val = 2 * r + 1 := by omega
      refine ⟨[], ?_, ?_⟩
      · rw [mem_suffPaths_nil]; omega
      · intro e he u v hu hv
        simp only [pathPairs, List.mem_singleton] at he
        rcases he with rfl
        have hu' : u = ⟨x, hxlt⟩ := Fin.ext hu
        rw [hu']
        exact Fin.ext (hmb.trans hv.symm)
  | succ d ih =>
      intro i j x hxlt hi hj hd hx hcl
      let yFin := mate ⟨x, hxlt⟩
      let y := yFin.val
      have hyU : y = x ∨ (2 * i + 1 ≤ y ∧ y ≤ n - 2 * j - 1) :=
        (hcl ⟨x, hxlt⟩).mp (Or.inl rfl)
      have hyne : y ≠ x := fun h => (hinv ⟨x, hxlt⟩).2 (Fin.ext h)
      have hy_lo : 2 * i + 1 ≤ y := by omega
      have hy_hi : y ≤ n - 2 * j - 1 := by omega
      let U1 : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter
        (fun z => 2 * i + 1 ≤ z.val ∧ z.val < y)
      let U2 : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter
        (fun z => y < z.val ∧ z.val ≤ n - 2 * j - 1)
      have hU1_cl : ∀ z : Fin n, z ∈ U1 ↔ mate z ∈ U1 := by
        have hdir : ∀ z : Fin n, z ∈ U1 → mate z ∈ U1 := by
          intro z hz
          simp only [U1, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          have hmz := (hcl z).mp (Or.inr ⟨hz.1, by omega⟩)
          have hmz_ne_x : (mate z).val ≠ x := by
            intro h
            have : z = yFin := by
              have h1 : mate z = ⟨x, hxlt⟩ := Fin.ext h
              have := congrArg mate h1
              rwa [(hinv z).1] at this
            have : z.val = y := congrArg Fin.val this
            omega
          have hmz_ne_y : (mate z).val ≠ y := by
            intro h
            have h1 : mate z = yFin := Fin.ext h
            have : z = ⟨x, hxlt⟩ := by
              have := congrArg mate h1
              rwa [(hinv z).1, (hinv ⟨x, hxlt⟩).1] at this
            have : z.val = x := congrArg Fin.val this
            omega
          have hmz_lo : 2 * i + 1 ≤ (mate z).val := by omega
          have hmz_hi : (mate z).val ≤ n - 2 * j - 1 := by omega
          refine ⟨hmz_lo, ?_⟩
          by_contra hge
          have hlt_y : y < (mate z).val := by omega
          rcases hx with hxl | hxr
          · exact hnc ⟨x, hxlt⟩ z yFin (mate z)
              (by show x < z.val; omega)
              (by show z.val < y; exact hz.2)
              (by show y < (mate z).val; exact hlt_y)
              rfl rfl
          · exact hnc z yFin (mate z) ⟨x, hxlt⟩
              (by show z.val < y; exact hz.2)
              (by show y < (mate z).val; exact hlt_y)
              (by show (mate z).val < x; omega)
              rfl (hinv ⟨x, hxlt⟩).1
        intro z
        exact ⟨hdir z, fun h => by have := hdir (mate z) h; rwa [(hinv z).1] at this⟩
      have hU2_cl : ∀ z : Fin n, z ∈ U2 ↔ mate z ∈ U2 := by
        have hdir : ∀ z : Fin n, z ∈ U2 → mate z ∈ U2 := by
          intro z hz
          simp only [U2, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          have hmz := (hcl z).mp (Or.inr ⟨by omega, hz.2⟩)
          have hmz_ne_x : (mate z).val ≠ x := by
            intro h
            have : z = yFin := by
              have h1 : mate z = ⟨x, hxlt⟩ := Fin.ext h
              have := congrArg mate h1
              rwa [(hinv z).1] at this
            have : z.val = y := congrArg Fin.val this
            omega
          have hmz_ne_y : (mate z).val ≠ y := by
            intro h
            have h1 : mate z = yFin := Fin.ext h
            have : z = ⟨x, hxlt⟩ := by
              have := congrArg mate h1
              rwa [(hinv z).1, (hinv ⟨x, hxlt⟩).1] at this
            have : z.val = x := congrArg Fin.val this
            omega
          have hmz_lo : 2 * i + 1 ≤ (mate z).val := by omega
          have hmz_hi : (mate z).val ≤ n - 2 * j - 1 := by omega
          refine ⟨?_, hmz_hi⟩
          by_contra hle
          have hlt_y : (mate z).val < y := by omega
          rcases hx with hxl | hxr
          · exact hnc ⟨x, hxlt⟩ (mate z) yFin z
              (by show x < (mate z).val; omega)
              (by show (mate z).val < y; exact hlt_y)
              (by show y < z.val; exact hz.1)
              rfl (hinv z).1
          · exact hnc (mate z) yFin z ⟨x, hxlt⟩
              (by show (mate z).val < y; exact hlt_y)
              (by show y < z.val; exact hz.1)
              (by show z.val < x; omega)
              (hinv z).1 (hinv ⟨x, hxlt⟩).1
        intro z
        exact ⟨hdir z, fun h => by have := hdir (mate z) h; rwa [(hinv z).1] at this⟩
      have hU1_even : U1.card % 2 = 0 := card_even_of_fpf_invol mate hinv U1 hU1_cl
      have hU1_card : U1.card = y - (2 * i + 1) :=
        card_fin_interval (by omega)
      have hy_odd : y % 2 = 1 := by omega
      by_cases hyb : y ≤ 2 * r + 1
      · have hU1_empty : U1 = ∅ := by
          by_contra hne
          have h2 := her U1 (Finset.nonempty_iff_ne_empty.mpr hne) hU1_cl
          have hS0 : U1 ∩ singles = ∅ := by
            ext z
            simp only [U1, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false, not_and]
            intro hz hs
            have := (hsingles z).mp hs
            omega
          have hT0 : filterC starts (fun u => ∃ v : Fin n, v.val = u.val + 1 ∧ ¬ (u ∈ U1 ↔ v ∈ U1)) = ∅ := by
            ext u
            simp only [mem_filterC, Finset.notMem_empty, iff_false, not_and, not_exists]
            intro hu v hv hdiff
            have hst := (hstarts u).mp hu
            apply hdiff
            simp only [U1, Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          rw [hS0, hT0] at h2
          simp at h2
        have hy_eq : y = 2 * i + 1 := by
          have : U1.card = 0 := by rw [hU1_empty]; rfl
          omega
        have hi_lt : i < r := by
          by_contra hge
          have hir : i = r := by omega
          have hy_is_b : y = 2 * r + 1 := by omega
          have hU2_empty : U2 = ∅ := by
            by_contra hne
            have h2 := her U2 (Finset.nonempty_iff_ne_empty.mpr hne) hU2_cl
            have hS0 : U2 ∩ singles = ∅ := by
              ext z
              simp only [U2, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.notMem_empty, iff_false, not_and]
              intro hz hs
              have := (hsingles z).mp hs
              omega
            have hT0 : filterC starts (fun u => ∃ v : Fin n, v.val = u.val + 1 ∧ ¬ (u ∈ U2 ↔ v ∈ U2)) = ∅ := by
              ext u
              simp only [mem_filterC, Finset.notMem_empty, iff_false, not_and, not_exists]
              intro hu v hv hdiff
              have hst := (hstarts u).mp hu
              apply hdiff
              simp only [U2, Finset.mem_filter, Finset.mem_univ, true_and]
              omega
            rw [hS0, hT0] at h2
            simp at h2
          have hmem : (⟨2 * r + 2, by omega⟩ : Fin n) ∈ U2 := by
            simp only [U2, Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          rw [hU2_empty] at hmem
          exact Finset.notMem_empty _ hmem
        have hcl_next : ∀ z : Fin n,
            (z.val = 2 * (i + 1) ∨ (2 * (i + 1) + 1 ≤ z.val ∧ z.val ≤ n - 2 * j - 1)) ↔
            ((mate z).val = 2 * (i + 1) ∨
              (2 * (i + 1) + 1 ≤ (mate z).val ∧ (mate z).val ≤ n - 2 * j - 1)) := by
          intro z
          have h1 : z ∈ U2 ↔ z.val = 2 * (i + 1) ∨
              (2 * (i + 1) + 1 ≤ z.val ∧ z.val ≤ n - 2 * j - 1) := by
            simp only [U2, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          have h2 : mate z ∈ U2 ↔ (mate z).val = 2 * (i + 1) ∨
              (2 * (i + 1) + 1 ≤ (mate z).val ∧ (mate z).val ≤ n - 2 * j - 1) := by
            simp only [U2, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [← h1, ← h2]
          exact hU2_cl z
        obtain ⟨tl, htl, htl_eq⟩ := ih (i + 1) j (2 * (i + 1)) (by omega)
          (by omega) hj (by omega) (Or.inl le_rfl) hcl_next
        refine ⟨true :: tl, ?_, ?_⟩
        · rw [mem_suffPaths_cons_true]
          exact ⟨by omega, by rw [show r - i - 1 = r - (i + 1) by omega]; exact htl⟩
        · intro e he u v hu hv
          rcases List.mem_cons.mp he with rfl | he'
          · have hu' : u = ⟨x, hxlt⟩ := Fin.ext hu
            rw [hu']
            exact Fin.ext (hy_eq.trans hv.symm)
          · exact htl_eq e he' u v hu hv
      · have hU2_empty : U2 = ∅ := by
          by_contra hne
          have h2 := her U2 (Finset.nonempty_iff_ne_empty.mpr hne) hU2_cl
          have hS0 : U2 ∩ singles = ∅ := by
            ext z
            simp only [U2, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false, not_and]
            intro hz hs
            have := (hsingles z).mp hs
            omega
          have hT0 : filterC starts (fun u => ∃ v : Fin n, v.val = u.val + 1 ∧ ¬ (u ∈ U2 ↔ v ∈ U2)) = ∅ := by
            ext u
            simp only [mem_filterC, Finset.notMem_empty, iff_false, not_and, not_exists]
            intro hu v hv hdiff
            have hst := (hstarts u).mp hu
            apply hdiff
            simp only [U2, Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          rw [hS0, hT0] at h2
          simp at h2
        have hy_eq : y = n - 2 * j - 1 := by
          by_contra hne
          have hmem : (⟨n - 2 * j - 1, by omega⟩ : Fin n) ∈ U2 := by
            simp only [U2, Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          rw [hU2_empty] at hmem
          exact Finset.notMem_empty _ hmem
        have hj_lt : j < s := by omega
        have hcl_next : ∀ z : Fin n,
            (z.val = n - 2 * (j + 1) ∨ (2 * i + 1 ≤ z.val ∧ z.val ≤ n - 2 * (j + 1) - 1)) ↔
            ((mate z).val = n - 2 * (j + 1) ∨
              (2 * i + 1 ≤ (mate z).val ∧ (mate z).val ≤ n - 2 * (j + 1) - 1)) := by
          intro z
          have h1 : z ∈ U1 ↔ z.val = n - 2 * (j + 1) ∨
              (2 * i + 1 ≤ z.val ∧ z.val ≤ n - 2 * (j + 1) - 1) := by
            simp only [U1, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          have h2 : mate z ∈ U1 ↔ (mate z).val = n - 2 * (j + 1) ∨
              (2 * i + 1 ≤ (mate z).val ∧ (mate z).val ≤ n - 2 * (j + 1) - 1) := by
            simp only [U1, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [← h1, ← h2]
          exact hU1_cl z
        obtain ⟨tl, htl, htl_eq⟩ := ih i (j + 1) (n - 2 * (j + 1)) (by omega)
          hi (by omega) (by omega) (Or.inr le_rfl) hcl_next
        refine ⟨false :: tl, ?_, ?_⟩
        · rw [mem_suffPaths_cons_false]
          exact ⟨by omega, by rw [show s - j - 1 = s - (j + 1) by omega]; exact htl⟩
        · intro e he u v hu hv
          rcases List.mem_cons.mp he with rfl | he'
          · have hu' : u = ⟨x, hxlt⟩ := Fin.ext hu
            rw [hu']
            exact Fin.ext (hy_eq.trans hv.symm)
          · exact htl_eq e he' u v hu hv

lemma mate_surj {r s : Nat}
    (singles starts : Finset (Fin (2 * (r + s + 1))))
    (hsingles : ∀ x : Fin (2 * (r + s + 1)), x ∈ singles ↔ x.val = 0 ∨ x.val = 2 * r + 1)
    (hstarts : ∀ u : Fin (2 * (r + s + 1)), u ∈ starts ↔
      (0 < u.val ∧ u.val < 2 * r + 1 ∧ u.val % 2 = 1) ∨
      (2 * r + 1 < u.val ∧ u.val % 2 = 0))
    (mate : Fin (2 * (r + s + 1)) → Fin (2 * (r + s + 1)))
    (hinv : ∀ x, mate (mate x) = x ∧ mate x ≠ x)
    (hnc : ∀ i j k l, i < j → j < k → k < l → mate i = k → mate j ≠ l)
    (her : ∀ D : Finset (Fin (2 * (r + s + 1))), D.Nonempty → (∀ x, x ∈ D ↔ mate x ∈ D) →
      2 ≤ (D ∩ singles).card + (filterC starts (fun x => ∃ y : Fin (2 * (r + s + 1)),
        y.val = x.val + 1 ∧ ¬ (x ∈ D ↔ y ∈ D))).card) :
    ∃ w ∈ suffPaths r s, pathMate r s w = mate := by
  let n := 2 * (r + s + 1)
  have hcl0 : ∀ z : Fin n,
      (z.val = 0 ∨ (2 * 0 + 1 ≤ z.val ∧ z.val ≤ n - 2 * 0 - 1)) ↔
      ((mate z).val = 0 ∨ (2 * 0 + 1 ≤ (mate z).val ∧ (mate z).val ≤ n - 2 * 0 - 1)) := by
    intro z; constructor <;> intro _ <;> omega
  obtain ⟨w, hw0, hweq⟩ := mate_decompose singles starts hsingles hstarts mate hinv hnc her
    ((r - 0) + (s - 0)) 0 0 0 (by omega) (Nat.zero_le _) (Nat.zero_le _) rfl (Or.inl le_rfl) hcl0
  have hw : w ∈ suffPaths r s := by simpa using hw0
  refine ⟨w, hw, ?_⟩
  funext z
  have hflat : ∀ t : Nat, t ∈ flatPairs (pathPairs r s 0 0 0 w) ↔ t < n := by
    intro t
    rw [mem_flatPairs_pathPairs r s w 0 0 0 t (Nat.zero_le _) (Nat.zero_le _) hw0]
    omega
  have hnd : (flatPairs (pathPairs r s 0 0 0 w)).Nodup :=
    nodup_flatPairs_pathPairs r s w 0 0 0 (Nat.zero_le _) (Nat.zero_le _) hw0 (Or.inl le_rfl)
  rcases mem_flatPairs_iff.mp ((hflat z.val).mpr z.isLt) with ⟨⟨a, b⟩, hab, hza | hzb⟩
  · have halt : a < n := (hflat a).mp (mem_flatPairs_iff.mpr ⟨(a, b), hab, Or.inl rfl⟩)
    have hblt : b < n := (hflat b).mp (mem_flatPairs_iff.mpr ⟨(a, b), hab, Or.inr rfl⟩)
    have hmz : mate z = ⟨b, hblt⟩ := hweq (a, b) hab z ⟨b, hblt⟩ hza rfl
    apply Fin.ext
    rw [pathMate_val hw, hza, lookupPair_left hnd hab, hmz]
  · have halt : a < n := (hflat a).mp (mem_flatPairs_iff.mpr ⟨(a, b), hab, Or.inl rfl⟩)
    have hblt : b < n := (hflat b).mp (mem_flatPairs_iff.mpr ⟨(a, b), hab, Or.inr rfl⟩)
    have hma : mate ⟨a, halt⟩ = z := hweq (a, b) hab ⟨a, halt⟩ z rfl hzb
    have hmz : mate z = ⟨a, halt⟩ := by
      have := congrArg mate hma
      rw [(hinv ⟨a, halt⟩).1] at this
      exact this.symm
    apply Fin.ext
    rw [pathMate_val hw, hzb, lookupPair_right hnd hab, hmz]

end PEqualNP.Outside.L_lib_1994

theorem PEqualNP.Outside.L_lib_1994 : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (r s : Nat) (K : Type) [CommSemiring K] (W : Nat × Nat → K),
  let n := 2*(r+s+1)
  let b := 2*r+1
  let sites := (Finset.univ : Finset (Fin n))
  let singles := sites.filter (fun x => x.val = 0 ∨ x.val = b)
  let starts := sites.filter (fun x =>
    (0 < x.val ∧ x.val < b ∧ x.val % 2 = 1) ∨ (b < x.val ∧ x.val % 2 = 0))
  let layouts := (Finset.univ : Finset (Fin n → Fin n)).filter (fun mate =>
    (∀ x, mate (mate x) = x ∧ mate x ≠ x) ∧
    (∀ i j k l, i < j → j < k → k < l → mate i = k → mate j ≠ l) ∧
    ∀ D : Finset (Fin n), D.Nonempty → (∀ x, x ∈ D ↔ mate x ∈ D) →
      2 ≤ (D ∩ singles).card + (starts.filter (fun x => ∃ y : Fin n,
        y.val = x.val+1 ∧ ¬ (x ∈ D ↔ y ∈ D))).card)
  let edge := fun x y : Nat => (min x y, max x y)
  let Z : K :=
    ∑ mate ∈ layouts, ∏ x ∈ sites.filter (fun x => x < mate x), W (edge x.val (mate x).val)
  let value := fun (L R : Nat → Nat → K) (i j x : Nat) =>
    if i = r ∧ j = s then W (edge x b) else
      (if i < r then W (edge x (2*i+1)) * L (i+1) j else 0) +
      (if j < s then W (edge x (n-2*j-1)) * R i (j+1) else 0)
  let spec := fun L R : Nat → Nat → K => ∀ i j, i ≤ r → j ≤ s →
    ((0 < i ∨ j = 0) → L i j = value L R i j (2*i)) ∧
    (0 < j → R i j = value L R i j (n-2*j))
  (∃ L R, spec L R) ∧ (∀ L R, spec L R → L 0 0 = Z) := by
  intro r s K _ W n b sites singles starts layouts edg Z value spec
  have hsingles : ∀ x : Fin n, x ∈ singles ↔ x.val = 0 ∨ x.val = 2 * r + 1 := by
    intro x
    simp only [singles, sites, b, Finset.mem_filter, Finset.mem_univ, true_and]
  have hstarts : ∀ u : Fin n, u ∈ starts ↔
      (0 < u.val ∧ u.val < 2 * r + 1 ∧ u.val % 2 = 1) ∨
      (2 * r + 1 < u.val ∧ u.val % 2 = 0) := by
    intro u
    simp only [starts, sites, b, Finset.mem_filter, Finset.mem_univ, true_and]
  have hL0_spec : spec (PEqualNP.Outside.L_lib_1994.L0 r s W)
      (PEqualNP.Outside.L_lib_1994.R0 r s W) := by
    intro i j hi hj
    constructor
    · intro _
      exact PEqualNP.Outside.L_lib_1994.suffixSum_eq_value r s W i j (2 * i) hi hj
    · intro _
      exact PEqualNP.Outside.L_lib_1994.suffixSum_eq_value r s W i j (n - 2 * j) hi hj
  have hL0_eq_Z : PEqualNP.Outside.L_lib_1994.L0 r s W 0 0 = Z := by
    unfold PEqualNP.Outside.L_lib_1994.L0 PEqualNP.Outside.L_lib_1994.suffixSum
    dsimp only [Z]
    simp only [Nat.sub_zero, Nat.mul_zero]
    apply Finset.sum_bij (fun w _ => PEqualNP.Outside.L_lib_1994.pathMate r s w)
    · intro w hw
      rw [PEqualNP.Outside.L_lib_1994.mem_filter_any]
      refine ⟨PEqualNP.Outside.L_lib_1994.mem_univ_any _ _, ?_⟩
      have hv := PEqualNP.Outside.L_lib_1994.pathMate_valid hw singles starts hsingles hstarts
      refine ⟨hv.1, hv.2.1, ?_⟩
      intro D hDne hDcl
      have h2 := hv.2.2 D hDne hDcl
      refine le_trans h2 (Nat.add_le_add ?_ ?_)
      · exact le_of_eq (PEqualNP.Outside.L_lib_1994.card_eq_of_mem_iff fun x =>
          (PEqualNP.Outside.L_lib_1994.mem_inter_any _ D singles x).trans
            (PEqualNP.Outside.L_lib_1994.mem_inter_any _ D singles x).symm)
      · exact le_of_eq (PEqualNP.Outside.L_lib_1994.card_eq_of_mem_iff fun x => by
          rw [PEqualNP.Outside.L_lib_1994.mem_filterC,
            PEqualNP.Outside.L_lib_1994.mem_filter_any _ starts])
    · intro w1 hw1 w2 hw2 heq
      exact PEqualNP.Outside.L_lib_1994.pathMate_inj hw1 hw2 heq
    · intro mate hmate
      rw [PEqualNP.Outside.L_lib_1994.mem_filter_any] at hmate
      rcases hmate.2 with ⟨hinv, hnc, her⟩
      have her' : ∀ D : Finset (Fin n), D.Nonempty → (∀ x, x ∈ D ↔ mate x ∈ D) →
          2 ≤ (D ∩ singles).card + (PEqualNP.Outside.L_lib_1994.filterC starts
            (fun x => ∃ y : Fin n, y.val = x.val + 1 ∧ ¬ (x ∈ D ↔ y ∈ D))).card := by
        intro D hDne hDcl
        have h2 := her D hDne hDcl
        refine le_trans h2 (Nat.add_le_add ?_ ?_)
        · exact le_of_eq (PEqualNP.Outside.L_lib_1994.card_eq_of_mem_iff fun x =>
            (PEqualNP.Outside.L_lib_1994.mem_inter_any _ D singles x).trans
              (PEqualNP.Outside.L_lib_1994.mem_inter_any _ D singles x).symm)
        · exact le_of_eq (PEqualNP.Outside.L_lib_1994.card_eq_of_mem_iff fun x => by
            rw [PEqualNP.Outside.L_lib_1994.mem_filter_any _ starts,
              PEqualNP.Outside.L_lib_1994.mem_filterC])
      obtain ⟨w, hw, heq⟩ :=
        PEqualNP.Outside.L_lib_1994.mate_surj singles starts hsingles hstarts mate hinv hnc her'
      exact ⟨w, hw, heq⟩
    · intro w hw
      have hwt := PEqualNP.Outside.L_lib_1994.pathMate_weight W hw
      rw [← hwt]
      congr 1
      ext x
      simp only [sites, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨⟨PEqualNP.Outside.L_lib_1994.L0 r s W, PEqualNP.Outside.L_lib_1994.R0 r s W, hL0_spec⟩,
    fun L R hspec => by
      have h := (PEqualNP.Outside.L_lib_1994.spec_unique r s W L R hspec
        ((r - 0) + (s - 0)) 0 0 (Nat.zero_le _) (Nat.zero_le _) rfl).1 (Or.inr rfl)
      exact h.trans hL0_eq_Z⟩
