import Mathlib

namespace PEqualNP.Outside.L_lib_2080

noncomputable def filterC {α : Type*} (s : Finset α) (p : α → Prop) : Finset α :=
  @Finset.filter α p (fun x => Classical.propDecidable (p x)) s

lemma mem_filterC {α : Type*} {s : Finset α} {p : α → Prop} {x : α} :
    x ∈ filterC s p ↔ x ∈ s ∧ p x :=
  @Finset.mem_filter α p (fun y => Classical.propDecidable (p y)) s x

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

lemma mem_suffPaths_zero_right {a : Nat} {w : List Bool} :
    w ∈ suffPaths a 0 ↔ w = List.replicate a true := by
  induction a generalizing w with
  | zero =>
      cases w with
      | nil => simp [suffPaths]
      | cons b tl => cases b <;> simp [suffPaths]
  | succ a ih =>
      cases w with
      | nil => simp [suffPaths]
      | cons b tl =>
          cases b with
          | true =>
              rw [mem_suffPaths_cons_true]
              simp only [Nat.succ_pos, Nat.add_sub_cancel, true_and, ih, List.replicate_succ,
                List.cons.injEq, true_and]
          | false =>
              rw [mem_suffPaths_cons_false]
              simp [List.replicate_succ]

lemma mem_suffPaths_zero_left {c : Nat} {w : List Bool} :
    w ∈ suffPaths 0 c ↔ w = List.replicate c false := by
  induction c generalizing w with
  | zero =>
      cases w with
      | nil => simp [suffPaths]
      | cons b tl => cases b <;> simp [suffPaths]
  | succ c ih =>
      cases w with
      | nil => simp [suffPaths]
      | cons b tl =>
          cases b with
          | true =>
              rw [mem_suffPaths_cons_true]
              simp [List.replicate_succ]
          | false =>
              rw [mem_suffPaths_cons_false]
              simp only [Nat.succ_pos, Nat.add_sub_cancel, true_and, ih, List.replicate_succ,
                List.cons.injEq, true_and]

def pathPairs (r s : Nat) : Nat → Nat → Nat → List Bool → List (Nat × Nat)
  | _, _, x, [] => [(x, 2 * r + 1)]
  | i, j, x, true :: tl =>
      (x, 2 * i + 1) :: pathPairs r s (i + 1) j (2 * (i + 1)) tl
  | i, j, x, false :: tl =>
      (x, 2 * (r + s + 1) - 2 * j - 1) ::
        pathPairs r s i (j + 1) (2 * (r + s + 1) - 2 * (j + 1)) tl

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

lemma pathPairs_parity (r s : Nat) :
    ∀ (w : List Bool) (i j x : Nat),
      i ≤ r → j ≤ s → w ∈ suffPaths (r - i) (s - j) → x % 2 = 0 →
      ∀ e ∈ pathPairs r s i j x w, e.1 % 2 = 0 ∧ e.2 % 2 = 1
  | [], i, j, x, hi, hj, hw, hx, e, he => by
      simp only [pathPairs, List.mem_singleton] at he
      rcases he with rfl
      omega
  | true :: tl, i, j, x, hi, hj, hw, hx, e, he => by
      rcases mem_suffPaths_cons_true.mp hw with ⟨hpos, htl⟩
      have hi' : i + 1 ≤ r := by omega
      have hsub : r - (i + 1) = r - i - 1 := by omega
      rw [← hsub] at htl
      rcases List.mem_cons.mp he with rfl | he'
      · omega
      · exact pathPairs_parity r s tl (i + 1) j (2 * (i + 1)) hi' hj htl (by omega) e he'
  | false :: tl, i, j, x, hi, hj, hw, hx, e, he => by
      rcases mem_suffPaths_cons_false.mp hw with ⟨hpos, htl⟩
      have hj' : j + 1 ≤ s := by omega
      have hsub : s - (j + 1) = s - j - 1 := by omega
      rw [← hsub] at htl
      rcases List.mem_cons.mp he with rfl | he'
      · omega
      · exact pathPairs_parity r s tl i (j + 1) (2 * (r + s + 1) - 2 * (j + 1))
          hi hj' htl (by omega) e he'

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
      have hU1_card : U1.card = y - (2 * i + 1) := card_fin_interval (by omega)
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

def curX : Nat → Nat → Nat → Nat → Bool → Nat
  | _, _, i, _, true => i
  | r, s, _, j, false => r + s + 1 - j

def pathH_aux (r s : Nat) : Nat → Nat → Bool → List Bool → Nat × Nat → Nat
  | i, j, isL, [], p => if p = (curX r s i j isL, r) then 1 else 0
  | i, j, isL, true :: tl, p =>
      (if p = (curX r s i j isL, i) then 1 else 0) + pathH_aux r s (i + 1) j true tl p
  | i, j, isL, false :: tl, p =>
      (if p = (curX r s i j isL, r + s - j) then 1 else 0) +
        pathH_aux r s i (j + 1) false tl p

def pathH (r s : Nat) (w : List Bool) (p : Nat × Nat) : Nat :=
  pathH_aux r s 0 0 true w p

def pathFL_aux (r s : Nat) : Nat → Nat → Bool → List Bool → Nat → Nat → Nat
  | _, _, _, [], _, _ => 0
  | i, j, isL, true :: tl, k, j0 =>
      (if isL = true ∧ 0 < i ∧ i = k ∧ j = j0 then 1 else 0) +
        pathFL_aux r s (i + 1) j true tl k j0
  | i, j, _, false :: tl, k, j0 =>
      pathFL_aux r s i (j + 1) false tl k j0

def pathFL (r s : Nat) (w : List Bool) (k j0 : Nat) : Nat :=
  pathFL_aux r s 0 0 true w k j0

def pathFR_aux (r s : Nat) : Nat → Nat → Bool → List Bool → Nat → Nat → Nat
  | _, _, _, [], _, _ => 0
  | i, j, _, true :: tl, k, i0 =>
      pathFR_aux r s (i + 1) j true tl k i0
  | i, j, isL, false :: tl, k, i0 =>
      (if isL = false ∧ 0 < j ∧ j = k ∧ i = i0 then 1 else 0) +
        pathFR_aux r s i (j + 1) false tl k i0

def pathFR (r s : Nat) (w : List Bool) (k i0 : Nat) : Nat :=
  pathFR_aux r s 0 0 true w k i0

lemma ite_t {α : Sort*} {P : Prop} {d : Decidable P} {a b : α} (h : P) :
    @ite α P d a b = a := by
  cases d with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

lemma ite_f {α : Sort*} {P : Prop} {d : Decidable P} {a b : α} (h : ¬ P) :
    @ite α P d a b = b := by
  cases d with
  | isTrue hp => exact absurd hp h
  | isFalse _ => rfl

lemma pathH_aux_eq_mem (r s : Nat) :
    ∀ (w : List Bool) (i j : Nat) (isL : Bool) (x y : Nat),
      i ≤ r → j ≤ s → w ∈ suffPaths (r - i) (s - j) →
      (isL = false → 0 < j) →
      pathH_aux r s i j isL w (x, y) =
        if (2 * x, 2 * y + 1) ∈ pathPairs r s i j (2 * curX r s i j isL) w then 1 else 0
  | [], i, j, isL, x, y, hi, hj, hw, hne => by
      rcases mem_suffPaths_nil.mp hw with ⟨h1, h2⟩
      simp only [pathH_aux, pathPairs, List.mem_singleton, Prod.mk.injEq]
      split_ifs with hA hB
      · rfl
      · exfalso; apply hB; omega
      · exfalso; apply hA; omega
      · rfl
  | true :: tl, i, j, isL, x, y, hi, hj, hw, hne => by
      rcases mem_suffPaths_cons_true.mp hw with ⟨hpos, htl⟩
      have hi' : i + 1 ≤ r := by omega
      have hsub : r - (i + 1) = r - i - 1 := by omega
      rw [← hsub] at htl
      have ih := pathH_aux_eq_mem r s tl (i + 1) j true x y hi' hj htl (by simp)
      have hcur : 2 * curX r s (i + 1) j true = 2 * (i + 1) := by simp [curX]
      rw [hcur] at ih
      simp only [pathH_aux, pathPairs, List.mem_cons, Prod.mk.injEq]
      rw [ih]
      have hnd := nodup_flatPairs_pathPairs r s (true :: tl) i j (2 * curX r s i j isL) hi hj hw
        (by cases isL with | true => simp [curX] | false => simp [curX]; omega)
      simp only [pathPairs, flatPairs, List.nodup_cons, List.mem_cons, not_or] at hnd
      by_cases hhead : x = curX r s i j isL ∧ y = i
      · have hnot2 : ¬ (2 * x, 2 * y + 1) ∈ pathPairs r s (i + 1) j (2 * (i + 1)) tl := by
          intro hmem
          have h0 := mem_flatPairs_iff.mpr ⟨(2 * x, 2 * y + 1), hmem, Or.inl rfl⟩
          rw [show 2 * x = 2 * curX r s i j isL by omega] at h0
          exact hnd.1.2 h0
        have h1 : 2 * x = 2 * curX r s i j isL ∧ 2 * y + 1 = 2 * i + 1 := by omega
        rw [ite_t hhead, ite_f hnot2, ite_t (Or.inl h1)]
      · have h1 : ¬ (2 * x = 2 * curX r s i j isL ∧ 2 * y + 1 = 2 * i + 1) := by omega
        rw [ite_f hhead, zero_add]
        by_cases hm : (2 * x, 2 * y + 1) ∈ pathPairs r s (i + 1) j (2 * (i + 1)) tl
        · rw [ite_t hm, ite_t (Or.inr hm)]
        · rw [ite_f hm, ite_f (by tauto)]
  | false :: tl, i, j, isL, x, y, hi, hj, hw, hne => by
      rcases mem_suffPaths_cons_false.mp hw with ⟨hpos, htl⟩
      have hj' : j + 1 ≤ s := by omega
      have hsub : s - (j + 1) = s - j - 1 := by omega
      rw [← hsub] at htl
      have ih := pathH_aux_eq_mem r s tl i (j + 1) false x y hi hj' htl (by omega)
      have hcur : 2 * curX r s i (j + 1) false = 2 * (r + s + 1) - 2 * (j + 1) := by
        simp [curX]; omega
      rw [hcur] at ih
      simp only [pathH_aux, pathPairs, List.mem_cons, Prod.mk.injEq]
      rw [ih]
      have hnd := nodup_flatPairs_pathPairs r s (false :: tl) i j (2 * curX r s i j isL) hi hj hw
        (by cases isL with | true => simp [curX] | false => simp [curX]; omega)
      simp only [pathPairs, flatPairs, List.nodup_cons, List.mem_cons, not_or] at hnd
      by_cases hhead : x = curX r s i j isL ∧ y = r + s - j
      · have hnot2 : ¬ (2 * x, 2 * y + 1) ∈
            pathPairs r s i (j + 1) (2 * (r + s + 1) - 2 * (j + 1)) tl := by
          intro hmem
          have h0 := mem_flatPairs_iff.mpr ⟨(2 * x, 2 * y + 1), hmem, Or.inl rfl⟩
          rw [show 2 * x = 2 * curX r s i j isL by omega] at h0
          exact hnd.1.2 h0
        have h1 : 2 * x = 2 * curX r s i j isL ∧ 2 * y + 1 = 2 * (r + s + 1) - 2 * j - 1 := by omega
        rw [ite_t hhead, ite_f hnot2, ite_t (Or.inl h1)]
      · have h1 : ¬ (2 * x = 2 * curX r s i j isL ∧ 2 * y + 1 = 2 * (r + s + 1) - 2 * j - 1) := by
          omega
        rw [ite_f hhead, zero_add]
        by_cases hm : (2 * x, 2 * y + 1) ∈
            pathPairs r s i (j + 1) (2 * (r + s + 1) - 2 * (j + 1)) tl
        · rw [ite_t hm, ite_t (Or.inr hm)]
        · rw [ite_f hm, ite_f (by tauto)]

lemma pathH_eq_mate_ind {r s : Nat} {w : List Bool} (hw : w ∈ suffPaths r s) (x y : Nat) :
    pathH r s w (x, y) =
      @ite Nat (∃ z : Fin (2 * (r + s + 1)), z.val = 2 * x ∧ (pathMate r s w z).val = 2 * y + 1)
        (Classical.propDecidable _) 1 0 := by
  have hw0 : w ∈ suffPaths (r - 0) (s - 0) := by simpa using hw
  have h1 := pathH_aux_eq_mem r s w 0 0 true x y (Nat.zero_le _) (Nat.zero_le _) hw0 (by simp)
  have hcur0 : 2 * curX r s 0 0 true = 0 := by simp [curX]
  rw [hcur0] at h1
  change pathH_aux r s 0 0 true w (x, y) = _
  rw [h1]
  have hnd := nodup_flatPairs_pathPairs r s w 0 0 0 (Nat.zero_le _) (Nat.zero_le _) hw0 (Or.inl le_rfl)
  have hflat : ∀ t, t ∈ flatPairs (pathPairs r s 0 0 0 w) ↔ t < 2 * (r + s + 1) := by
    intro t
    rw [mem_flatPairs_pathPairs r s w 0 0 0 t (Nat.zero_le _) (Nat.zero_le _) hw0]
    omega
  have hpar := pathPairs_parity r s w 0 0 0 (Nat.zero_le _) (Nat.zero_le _) hw0 rfl
  have hiff : (2 * x, 2 * y + 1) ∈ pathPairs r s 0 0 0 w ↔
      ∃ z : Fin (2 * (r + s + 1)), z.val = 2 * x ∧ (pathMate r s w z).val = 2 * y + 1 := by
    constructor
    · intro hmem
      have hxlt : 2 * x < 2 * (r + s + 1) :=
        (hflat (2 * x)).mp (mem_flatPairs_iff.mpr ⟨(2 * x, 2 * y + 1), hmem, Or.inl rfl⟩)
      refine ⟨⟨2 * x, hxlt⟩, rfl, ?_⟩
      rw [pathMate_val hw]
      exact lookupPair_left hnd hmem
    · rintro ⟨z, hzx, hzy⟩
      rw [pathMate_val hw, hzx] at hzy
      have hp := lookupPair_props hnd ((hflat (2 * x)).mpr (hzx ▸ z.isLt))
      rw [hzy] at hp
      rcases hp.2.2.2 with hA | hB
      · exact hA
      · exfalso
        have := (hpar (2 * y + 1, 2 * x) hB).1
        omega
  by_cases h : (2 * x, 2 * y + 1) ∈ pathPairs r s 0 0 0 w
  · rw [ite_t h, ite_t (hiff.mp h)]
  · rw [ite_f h, ite_f (fun h' => h (hiff.mpr h'))]

def allowed (r s x y : Nat) : Prop :=
  (x = 0 ∧ (y = 0 ∨ y = r + s + 1 - 1)) ∨
  (0 < x ∧ x ≤ r ∧ (y = x ∨ (r < y ∧ y < r + s + 1))) ∨
  (r < x ∧ x < r + s + 1 ∧ (y + 1 = x ∨ y < r))

def leftIn (r s : Nat) (H : Nat × Nat → Nat) (t j : Nat) : Nat :=
  if j = 0 then (if t = 0 then H (0, 0) else 0) else H (r + s + 1 - j, t)

def leftOut (r s : Nat) (H : Nat × Nat → Nat) (t j : Nat) : Nat :=
  if j = s then (if t + 1 = r then H (t + 1, r) else 0) else H (t + 1, r + s + 1 - j - 1)

def rightIn (r s : Nat) (H : Nat × Nat → Nat) (t i : Nat) : Nat :=
  if i = 0 then (if t = 0 then H (0, r + s + 1 - 1) else 0) else H (i, r + s + 1 - t - 1)

def rightOut (r s : Nat) (H : Nat × Nat → Nat) (t i : Nat) : Nat :=
  if i = r then (if t + 1 = s then H (r + s + 1 - t - 1, r) else 0) else H (r + s + 1 - t - 1, i)

def ValidFlow (r s N : Nat) (H : Nat × Nat → Nat) (fL fR : Nat → Nat → Nat) : Prop :=
  (∀ x y, H (x, y) ≠ 0 → allowed r s x y) ∧
  H (0, 0) + H (0, r + s + 1 - 1) = N ∧
  H (r, r) + H (r + 1, r) = N ∧
  (∀ j ≤ s, fL 0 j = 0 ∧ fL r j = 0) ∧
  (∀ i ≤ r, fR 0 i = 0 ∧ fR s i = 0) ∧
  (∀ t < r, ∀ j ≤ s, fL (t + 1) j + leftOut r s H t j = fL t j + leftIn r s H t j) ∧
  (∀ t < s, ∀ i ≤ r, fR (t + 1) i + rightOut r s H t i = fR t i + rightIn r s H t i) ∧
  (∀ k, 0 < k → k < r → (∑ j ∈ Finset.range (s + 1), fL k j) = H (k, k)) ∧
  (∀ k, 0 < k → k < s → (∑ i ∈ Finset.range (r + 1), fR k i) = H (r + s + 1 - k, r + s + 1 - k - 1))

lemma pathH_aux_allowed (r s : Nat) (hr : 0 < r) (hs : 0 < s) :
    ∀ (w : List Bool) (i j : Nat) (isL : Bool),
      i ≤ r → j ≤ s → w ∈ suffPaths (r - i) (s - j) →
      (isL = true → i = 0 → j = 0) →
      (isL = false → 0 < j) →
      ∀ x y, pathH_aux r s i j isL w (x, y) ≠ 0 → allowed r s x y
  | [], i, j, isL, hi, hj, hw, hL0, hR0, x, y, hne => by
      rcases mem_suffPaths_nil.mp hw with ⟨h1, h2⟩
      simp only [pathH_aux, Prod.mk.injEq] at hne
      split_ifs at hne with hEq
      · rcases hEq with ⟨rfl, rfl⟩
        cases isL <;> simp only [curX, allowed] <;> omega
      · exact absurd rfl hne
  | true :: tl, i, j, isL, hi, hj, hw, hL0, hR0, x, y, hne => by
      rcases mem_suffPaths_cons_true.mp hw with ⟨hpos, htl⟩
      have hi' : i + 1 ≤ r := by omega
      have hsub : r - (i + 1) = r - i - 1 := by omega
      rw [← hsub] at htl
      simp only [pathH_aux, Prod.mk.injEq] at hne
      by_cases hEq : x = curX r s i j isL ∧ y = i
      · rcases hEq with ⟨hx, hy⟩
        rw [hx, hy]
        cases isL with
        | true =>
            simp only [curX]
            by_cases hi0 : i = 0
            · rw [hi0]; exact Or.inl ⟨rfl, Or.inl rfl⟩
            · exact Or.inr (Or.inl ⟨by omega, hi, Or.inl rfl⟩)
        | false =>
            have hj0 := hR0 rfl
            simp only [curX]
            exact Or.inr (Or.inr ⟨by omega, by omega, Or.inr (by omega)⟩)
      · simp only [hEq, ↓reduceIte, zero_add] at hne
        exact pathH_aux_allowed r s hr hs tl (i + 1) j true hi' hj htl
          (fun _ h => by omega) (by simp) x y hne
  | false :: tl, i, j, isL, hi, hj, hw, hL0, hR0, x, y, hne => by
      rcases mem_suffPaths_cons_false.mp hw with ⟨hpos, htl⟩
      have hj' : j + 1 ≤ s := by omega
      have hsub : s - (j + 1) = s - j - 1 := by omega
      rw [← hsub] at htl
      simp only [pathH_aux, Prod.mk.injEq] at hne
      by_cases hEq : x = curX r s i j isL ∧ y = r + s - j
      · rcases hEq with ⟨rfl, rfl⟩
        cases isL with
        | true =>
            by_cases hi0 : i = 0
            · have hj0 := hL0 rfl hi0
              rw [hi0, hj0]; exact Or.inl ⟨rfl, Or.inr (by omega)⟩
            · simp only [curX, allowed]; omega
        | false =>
            have hj0 := hR0 rfl
            simp only [curX, allowed]; omega
      · simp only [hEq, ↓reduceIte, zero_add] at hne
        exact pathH_aux_allowed r s hr hs tl i (j + 1) false hi hj' htl
          (by simp) (fun _ => by omega) x y hne

lemma leftIn_add (r s : Nat) (H1 H2 : Nat × Nat → Nat) (t j : Nat) :
    leftIn r s (fun p => H1 p + H2 p) t j = leftIn r s H1 t j + leftIn r s H2 t j := by
  simp only [leftIn]; split_ifs <;> simp

lemma leftOut_add (r s : Nat) (H1 H2 : Nat × Nat → Nat) (t j : Nat) :
    leftOut r s (fun p => H1 p + H2 p) t j = leftOut r s H1 t j + leftOut r s H2 t j := by
  simp only [leftOut]; split_ifs <;> simp

lemma rightIn_add (r s : Nat) (H1 H2 : Nat × Nat → Nat) (t i : Nat) :
    rightIn r s (fun p => H1 p + H2 p) t i = rightIn r s H1 t i + rightIn r s H2 t i := by
  simp only [rightIn]; split_ifs <;> simp

lemma rightOut_add (r s : Nat) (H1 H2 : Nat × Nat → Nat) (t i : Nat) :
    rightOut r s (fun p => H1 p + H2 p) t i = rightOut r s H1 t i + rightOut r s H2 t i := by
  simp only [rightOut]; split_ifs <;> simp

lemma ite_one_zero_eq {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then 1 else 0) = (if Q then 1 else 0) := by
  by_cases hp : P
  · simp [hp, h.mp hp]
  · simp [hp, mt h.mpr hp]

lemma path_aux_flow_props (r s : Nat) (hr : 0 < r) (hs : 0 < s) :
    ∀ (w : List Bool) (i j : Nat) (isL : Bool),
      i ≤ r → j ≤ s → w ∈ suffPaths (r - i) (s - j) →
      (isL = true → 0 < i) → (isL = false → 0 < j) →
      let H := pathH_aux r s i j isL w
      let fL := pathFL_aux r s i j isL w
      let fR := pathFR_aux r s i j isL w
      H (0, 0) = 0 ∧ H (0, r + s) = 0 ∧
      H (r, r) + H (r + 1, r) = 1 ∧
      (∀ j0 ≤ s, fL 0 j0 = 0 ∧ fL r j0 = 0) ∧
      (∀ i0 ≤ r, fR 0 i0 = 0 ∧ fR s i0 = 0) ∧
      (∀ t < r, ∀ j0 ≤ s,
        fL (t + 1) j0 + leftOut r s H t j0 =
          fL t j0 + leftIn r s H t j0 + (if isL = true ∧ i = t + 1 ∧ j = j0 then 1 else 0)) ∧
      (∀ t < s, ∀ i0 ≤ r,
        fR (t + 1) i0 + rightOut r s H t i0 =
          fR t i0 + rightIn r s H t i0 + (if isL = false ∧ j = t + 1 ∧ i = i0 then 1 else 0)) ∧
      (∀ k, 0 < k → k < r → (∑ j0 ∈ Finset.range (s + 1), fL k j0) = H (k, k)) ∧
      (∀ k, 0 < k → k < s →
        (∑ i0 ∈ Finset.range (r + 1), fR k i0) = H (r + s + 1 - k, r + s - k)) := by
  intro w
  induction w with
  | nil =>
      intro i j isL hi hj hw hL0 hR0
      rcases mem_suffPaths_nil.mp hw with ⟨h1, h2⟩
      have hir : i = r := by omega
      have hjs : j = s := by omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · cases isL <;> simp only [pathH_aux, curX, Prod.mk.injEq, show ¬ (0 = i ∧ 0 = r) by omega,
          show ¬ (0 = r + s + 1 - j ∧ 0 = r) by omega, ↓reduceIte]
      · cases isL <;> simp only [pathH_aux, curX, Prod.mk.injEq, show ¬ (0 = i ∧ r + s = r) by omega,
          show ¬ (0 = r + s + 1 - j ∧ r + s = r) by omega, ↓reduceIte]
      · cases isL with
        | true =>
            simp only [pathH_aux, curX, Prod.mk.injEq, hir, show r + 1 ≠ r by omega,
              false_and, ↓reduceIte, add_zero]
        | false =>
            simp only [pathH_aux, curX, Prod.mk.injEq, hjs,
              show r + s + 1 - s = r + 1 by omega, show r ≠ r + 1 by omega,
              false_and, ↓reduceIte, zero_add]
      · intro j0 _; simp [pathFL_aux]
      · intro i0 _; simp [pathFR_aux]
      · intro t ht j0 hj0
        have hli : leftIn r s (pathH_aux r s i j isL []) t j0 = 0 := by
          simp only [leftIn, pathH_aux, Prod.mk.injEq]
          by_cases h0 : j0 = 0
          · simp only [h0, ↓reduceIte]
            by_cases ht0 : t = 0
            · simp only [ht0, ↓reduceIte]; exact ite_f (by omega)
            · simp only [ht0, ↓reduceIte]
          · simp only [h0, ↓reduceIte]
            exact ite_f (by omega)
        simp only [pathFL_aux, zero_add, hli]
        simp only [leftOut, pathH_aux, Prod.mk.injEq]
        by_cases hjs0 : j0 = s
        · simp only [hjs0, ↓reduceIte]
          by_cases htr : t + 1 = r
          · simp only [htr, ↓reduceIte]
            cases isL with
            | true => simp [curX, hir, hjs]
            | false =>
                simp only [curX, hjs, show r + s + 1 - s = r + 1 by omega,
                  Bool.false_eq_true, false_and, ↓reduceIte]
                exact ite_f (by omega)
          · simp only [htr, ↓reduceIte]
            exact (ite_f (by omega)).symm
        · simp only [hjs0, ↓reduceIte]
          rw [ite_f (by omega), ite_f (by omega)]
      · intro t ht i0 hi0
        have hri : rightIn r s (pathH_aux r s i j isL []) t i0 = 0 := by
          simp only [rightIn, pathH_aux, Prod.mk.injEq]
          by_cases h0 : i0 = 0
          · simp only [h0, ↓reduceIte]
            by_cases ht0 : t = 0
            · simp only [ht0, ↓reduceIte]; exact ite_f (by omega)
            · simp only [ht0, ↓reduceIte]
          · simp only [h0, ↓reduceIte]
            exact ite_f (by omega)
        simp only [pathFR_aux, zero_add, hri]
        simp only [rightOut, pathH_aux, Prod.mk.injEq]
        by_cases hir0 : i0 = r
        · simp only [hir0, ↓reduceIte]
          by_cases hts : t + 1 = s
          · simp only [hts, ↓reduceIte]
            cases isL with
            | true =>
                simp only [curX, hir, Bool.true_eq_false, false_and, ↓reduceIte]
                exact ite_f (by omega)
            | false =>
                simp only [curX, hir, hjs,
                  show r + s + 1 - t - 1 = r + 1 by omega,
                  show r + s + 1 - s = r + 1 by omega, and_self, ↓reduceIte]
          · simp only [hts, ↓reduceIte]
            exact (ite_f (by omega)).symm
        · simp only [hir0, and_false, ↓reduceIte]
          exact (ite_f (by omega)).symm
      · intro k hk1 hk2
        simp only [pathFL_aux, Finset.sum_const_zero, pathH_aux, Prod.mk.injEq]
        exact (ite_eq_right_iff.mpr (fun h => by omega)).symm
      · intro k hk1 hk2
        simp only [pathFR_aux, Finset.sum_const_zero, pathH_aux, Prod.mk.injEq]
        exact (ite_eq_right_iff.mpr (fun h => by omega)).symm
  | cons dir tl ih =>
      intro i j isL hi hj hw hL0 hR0
      cases dir with
      | true =>
          rcases mem_suffPaths_cons_true.mp hw with ⟨hpos, htl⟩
          have hi' : i + 1 ≤ r := by omega
          have hsub : r - (i + 1) = r - i - 1 := by omega
          rw [← hsub] at htl
          obtain ⟨hH00, hH0m, hEnd, hfL0, hfR0, hconsL, hconsR, hdiagL, hdiagR⟩ :=
            ih (i + 1) j true hi' hj htl (fun _ => by omega) (by simp)
          let δ : Nat × Nat → Nat := fun p => if p = (curX r s i j isL, i) then 1 else 0
          have hStepH : pathH_aux r s i j isL (true :: tl) =
              fun p => δ p + pathH_aux r s (i + 1) j true tl p := rfl
          have hStepFL : ∀ k j0, pathFL_aux r s i j isL (true :: tl) k j0 =
              (if isL = true ∧ 0 < i ∧ i = k ∧ j = j0 then 1 else 0) +
                pathFL_aux r s (i + 1) j true tl k j0 := fun _ _ => rfl
          have hStepFR : ∀ k i0, pathFR_aux r s i j isL (true :: tl) k i0 =
              pathFR_aux r s (i + 1) j true tl k i0 := fun _ _ => rfl
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · change δ (0, 0) + pathH_aux r s (i + 1) j true tl (0, 0) = 0
            rw [hH00, add_zero]
            cases isL with
            | true =>
                have := hL0 rfl
                exact ite_eq_right_iff.mpr (fun h => by have := Prod.mk.inj h; simp only [curX] at this; omega)
            | false =>
                have := hR0 rfl
                exact ite_eq_right_iff.mpr (fun h => by have := Prod.mk.inj h; simp only [curX] at this; omega)
          · change δ (0, r + s) + pathH_aux r s (i + 1) j true tl (0, r + s) = 0
            rw [hH0m, add_zero]
            exact ite_eq_right_iff.mpr (fun h => by have := Prod.mk.inj h; omega)
          · change (δ (r, r) + pathH_aux r s (i + 1) j true tl (r, r)) +
              (δ (r + 1, r) + pathH_aux r s (i + 1) j true tl (r + 1, r)) = 1
            have h1 : δ (r, r) = 0 :=
              ite_eq_right_iff.mpr (fun h => by have := Prod.mk.inj h; omega)
            have h2 : δ (r + 1, r) = 0 :=
              ite_eq_right_iff.mpr (fun h => by have := Prod.mk.inj h; omega)
            rw [h1, h2, zero_add, zero_add]
            exact hEnd
          · intro j0 hj0
            have h0 := hfL0 j0 hj0
            rw [hStepFL, hStepFL, h0.1, h0.2, add_zero, add_zero]
            exact ⟨ite_eq_right_iff.mpr (fun h => by omega),
              ite_eq_right_iff.mpr (fun h => by omega)⟩
          · intro i0 hi0
            exact hfR0 i0 hi0
          · intro t ht j0 hj0
            have hc := hconsL t ht j0 hj0
            rw [hStepFL, hStepFL, hStepH, leftOut_add, leftIn_add]
            have hlo : leftOut r s δ t j0 = 0 := by
              simp only [leftOut, δ, Prod.mk.injEq]
              by_cases hjs0 : j0 = s
              · simp only [hjs0, ↓reduceIte]
                by_cases htr : t + 1 = r
                · simp only [htr, ↓reduceIte]; exact ite_f (by omega)
                · simp only [htr, ↓reduceIte]
              · simp only [hjs0, ↓reduceIte]
                exact ite_f (by omega)
            have hd1 : (if isL = true ∧ 0 < i ∧ i = t + 1 ∧ j = j0 then 1 else 0) =
                (if isL = true ∧ i = t + 1 ∧ j = j0 then 1 else 0) :=
              ite_one_zero_eq ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hL0 h.1, h.2⟩⟩
            have hd2 : (if isL = true ∧ 0 < i ∧ i = t ∧ j = j0 then 1 else 0) + leftIn r s δ t j0 =
                (if true = true ∧ i + 1 = t + 1 ∧ j = j0 then 1 else 0) := by
              cases isL with
              | true =>
                  have hi0 := hL0 rfl
                  have hli : leftIn r s δ t j0 = 0 := by
                    simp only [leftIn, δ, curX, Prod.mk.injEq]
                    by_cases h0 : j0 = 0
                    · simp only [h0, ↓reduceIte]
                      by_cases ht0 : t = 0
                      · simp only [ht0, ↓reduceIte]; exact ite_f (by omega)
                      · simp only [ht0, ↓reduceIte]
                    · simp only [h0, ↓reduceIte]
                      exact ite_f (by omega)
                  rw [hli, add_zero]
                  exact ite_one_zero_eq ⟨fun h => ⟨rfl, by omega, h.2.2.2⟩,
                    fun h => ⟨rfl, hi0, by omega, h.2.2⟩⟩
              | false =>
                  have hj0' := hR0 rfl
                  simp only [Bool.false_eq_true, false_and, ↓reduceIte, zero_add]
                  simp only [leftIn, δ, curX, Prod.mk.injEq, true_and]
                  by_cases h0 : j0 = 0
                  · simp only [h0, ↓reduceIte]
                    rw [ite_f (show ¬ (i + 1 = t + 1 ∧ j = 0) by omega)]
                    by_cases ht0 : t = 0
                    · simp only [ht0, ↓reduceIte]; exact ite_f (by omega)
                    · simp only [ht0, ↓reduceIte]
                  · simp only [h0, ↓reduceIte]
                    exact ite_one_zero_eq ⟨fun h => ⟨by omega, by omega⟩,
                      fun h => ⟨by omega, by omega⟩⟩
            omega
          · intro t ht i0 hi0
            have hc := hconsR t ht i0 hi0
            rw [hStepFR, hStepFR, hStepH, rightOut_add, rightIn_add]
            have hri : rightIn r s δ t i0 = 0 := by
              simp only [rightIn, δ, Prod.mk.injEq]
              by_cases h0 : i0 = 0
              · simp only [h0, ↓reduceIte]
                by_cases ht0 : t = 0
                · simp only [ht0, ↓reduceIte]; exact ite_f (by omega)
                · simp only [ht0, ↓reduceIte]
              · simp only [h0, ↓reduceIte]
                exact ite_f (by omega)
            have hro : rightOut r s δ t i0 =
                (if isL = false ∧ j = t + 1 ∧ i = i0 then 1 else 0) := by
              simp only [rightOut, δ, Prod.mk.injEq]
              by_cases hir0 : i0 = r
              · simp only [hir0, ↓reduceIte]
                rw [ite_f (show ¬ (isL = false ∧ j = t + 1 ∧ i = r) by omega)]
                by_cases hts : t + 1 = s
                · simp only [hts, ↓reduceIte]; exact ite_f (by omega)
                · simp only [hts, ↓reduceIte]
              · simp only [hir0, ↓reduceIte]
                cases isL with
                | true =>
                    simp only [curX, Bool.true_eq_false, false_and, ↓reduceIte]
                    exact ite_f (by omega)
                | false =>
                    have hj0' := hR0 rfl
                    simp only [curX, true_and]
                    exact ite_one_zero_eq ⟨fun h => ⟨by omega, by omega⟩,
                      fun h => ⟨by omega, by omega⟩⟩
            have hzero_ih : (if true = false ∧ j = t + 1 ∧ i + 1 = i0 then 1 else 0) = 0 := by simp
            rw [hzero_ih, add_zero] at hc
            omega
          · intro k hk1 hk2
            have hd := hdiagL k hk1 hk2
            simp only [hStepFL, Finset.sum_add_distrib, hd, hStepH, δ, Prod.mk.injEq]
            cases isL with
            | true =>
                have hi0 := hL0 rfl
                simp only [curX, true_and]
                have hsum : (∑ j0 ∈ Finset.range (s + 1),
                    if 0 < i ∧ i = k ∧ j = j0 then 1 else 0) =
                    if k = i ∧ k = i then 1 else 0 := by
                  by_cases hik : k = i
                  · subst hik
                    rw [Finset.sum_eq_single j]
                    · simp [hi0]
                    · intro b _ hb; simp [Ne.symm hb]
                    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
                  · rw [Finset.sum_eq_zero]
                    · simp [hik]
                    · intro b _; simp [Ne.symm hik]
                rw [hsum]
                congr 1
            | false =>
                have hj0 := hR0 rfl
                simp only [curX, Bool.false_eq_true, false_and, ↓reduceIte, Finset.sum_const_zero]
                simp only [show ¬ (k = r + s + 1 - j ∧ k = i) by omega, ↓reduceIte]
          · intro k hk1 hk2
            have hd := hdiagR k hk1 hk2
            simp only [hStepFR, hd, hStepH, δ, Prod.mk.injEq]
            rw [ite_f (by omega), zero_add]
      | false =>
          rcases mem_suffPaths_cons_false.mp hw with ⟨hpos, htl⟩
          have hj' : j + 1 ≤ s := by omega
          have hsub : s - (j + 1) = s - j - 1 := by omega
          rw [← hsub] at htl
          obtain ⟨hH00, hH0m, hEnd, hfL0, hfR0, hconsL, hconsR, hdiagL, hdiagR⟩ :=
            ih i (j + 1) false hi hj' htl (by simp) (fun _ => by omega)
          let δ : Nat × Nat → Nat := fun p => if p = (curX r s i j isL, r + s - j) then 1 else 0
          have hStepH : pathH_aux r s i j isL (false :: tl) =
              fun p => δ p + pathH_aux r s i (j + 1) false tl p := rfl
          have hStepFL : ∀ k j0, pathFL_aux r s i j isL (false :: tl) k j0 =
              pathFL_aux r s i (j + 1) false tl k j0 := fun _ _ => rfl
          have hStepFR : ∀ k i0, pathFR_aux r s i j isL (false :: tl) k i0 =
              (if isL = false ∧ 0 < j ∧ j = k ∧ i = i0 then 1 else 0) +
                pathFR_aux r s i (j + 1) false tl k i0 := fun _ _ => rfl
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · change δ (0, 0) + pathH_aux r s i (j + 1) false tl (0, 0) = 0
            rw [hH00, add_zero]
            exact ite_eq_right_iff.mpr (fun h => by have := Prod.mk.inj h; omega)
          · change δ (0, r + s) + pathH_aux r s i (j + 1) false tl (0, r + s) = 0
            rw [hH0m, add_zero]
            cases isL with
            | true =>
                have := hL0 rfl
                exact ite_eq_right_iff.mpr (fun h => by have := Prod.mk.inj h; simp only [curX] at this; omega)
            | false =>
                have := hR0 rfl
                exact ite_eq_right_iff.mpr (fun h => by have := Prod.mk.inj h; simp only [curX] at this; omega)
          · change (δ (r, r) + pathH_aux r s i (j + 1) false tl (r, r)) +
              (δ (r + 1, r) + pathH_aux r s i (j + 1) false tl (r + 1, r)) = 1
            have h1 : δ (r, r) = 0 :=
              ite_eq_right_iff.mpr (fun h => by have := Prod.mk.inj h; omega)
            have h2 : δ (r + 1, r) = 0 :=
              ite_eq_right_iff.mpr (fun h => by have := Prod.mk.inj h; omega)
            rw [h1, h2, zero_add, zero_add]
            exact hEnd
          · intro j0 hj0
            exact hfL0 j0 hj0
          · intro i0 hi0
            have h0 := hfR0 i0 hi0
            rw [hStepFR, hStepFR, h0.1, h0.2, add_zero, add_zero]
            exact ⟨ite_eq_right_iff.mpr (fun h => by omega),
              ite_eq_right_iff.mpr (fun h => by omega)⟩
          · intro t ht j0 hj0
            have hc := hconsL t ht j0 hj0
            rw [hStepFL, hStepFL, hStepH, leftOut_add, leftIn_add]
            have hli : leftIn r s δ t j0 = 0 := by
              simp only [leftIn, δ, Prod.mk.injEq]
              by_cases h0 : j0 = 0
              · simp only [h0, ↓reduceIte]
                by_cases ht0 : t = 0
                · simp only [ht0, ↓reduceIte]; exact ite_f (by omega)
                · simp only [ht0, ↓reduceIte]
              · simp only [h0, ↓reduceIte]
                exact ite_f (by omega)
            have hlo : leftOut r s δ t j0 =
                (if isL = true ∧ i = t + 1 ∧ j = j0 then 1 else 0) := by
              simp only [leftOut, δ, Prod.mk.injEq]
              by_cases hjs0 : j0 = s
              · simp only [hjs0, ↓reduceIte]
                rw [ite_f (show ¬ (isL = true ∧ i = t + 1 ∧ j = s) by omega)]
                by_cases htr : t + 1 = r
                · simp only [htr, ↓reduceIte]; exact ite_f (by omega)
                · simp only [htr, ↓reduceIte]
              · simp only [hjs0, ↓reduceIte]
                cases isL with
                | true =>
                    have hi0 := hL0 rfl
                    simp only [curX, true_and]
                    exact ite_one_zero_eq ⟨fun h => ⟨by omega, by omega⟩,
                      fun h => ⟨by omega, by omega⟩⟩
                | false =>
                    simp only [curX, Bool.false_eq_true, false_and, ↓reduceIte]
                    exact ite_f (by omega)
            have hzero_ih : (if false = true ∧ i = t + 1 ∧ j + 1 = j0 then 1 else 0) = 0 := by simp
            rw [hzero_ih, add_zero] at hc
            omega
          · intro t ht i0 hi0
            have hc := hconsR t ht i0 hi0
            rw [hStepFR, hStepFR, hStepH, rightOut_add, rightIn_add]
            have hro : rightOut r s δ t i0 = 0 := by
              simp only [rightOut, δ, Prod.mk.injEq]
              by_cases hir0 : i0 = r
              · simp only [hir0, ↓reduceIte]
                by_cases hts : t + 1 = s
                · simp only [hts, ↓reduceIte]; exact ite_f (by omega)
                · simp only [hts, ↓reduceIte]
              · simp only [hir0, ↓reduceIte]
                exact ite_f (by omega)
            have hd1 : (if isL = false ∧ 0 < j ∧ j = t + 1 ∧ i = i0 then 1 else 0) =
                (if isL = false ∧ j = t + 1 ∧ i = i0 then 1 else 0) :=
              ite_one_zero_eq ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hR0 h.1, h.2⟩⟩
            have hd2 : (if isL = false ∧ 0 < j ∧ j = t ∧ i = i0 then 1 else 0) + rightIn r s δ t i0 =
                (if false = false ∧ j + 1 = t + 1 ∧ i = i0 then 1 else 0) := by
              cases isL with
              | true =>
                  have hi0 := hL0 rfl
                  simp only [Bool.true_eq_false, false_and, ↓reduceIte, zero_add]
                  simp only [rightIn, δ, curX, Prod.mk.injEq, true_and]
                  by_cases h0 : i0 = 0
                  · simp only [h0, ↓reduceIte]
                    rw [ite_f (show ¬ (j + 1 = t + 1 ∧ i = 0) by omega)]
                    by_cases ht0 : t = 0
                    · simp only [ht0, ↓reduceIte]; exact ite_f (by omega)
                    · simp only [ht0, ↓reduceIte]
                  · simp only [h0, ↓reduceIte]
                    exact ite_one_zero_eq ⟨fun h => ⟨by omega, by omega⟩,
                      fun h => ⟨by omega, by omega⟩⟩
              | false =>
                  have hj0' := hR0 rfl
                  have hri : rightIn r s δ t i0 = 0 := by
                    simp only [rightIn, δ, curX, Prod.mk.injEq]
                    by_cases h0 : i0 = 0
                    · simp only [h0, ↓reduceIte]
                      by_cases ht0 : t = 0
                      · simp only [ht0, ↓reduceIte]; exact ite_f (by omega)
                      · simp only [ht0, ↓reduceIte]
                    · simp only [h0, ↓reduceIte]
                      exact ite_f (by omega)
                  rw [hri, add_zero]
                  exact ite_one_zero_eq ⟨fun h => ⟨rfl, by omega, h.2.2.2⟩,
                    fun h => ⟨rfl, hj0', by omega, h.2.2⟩⟩
            omega
          · intro k hk1 hk2
            have hd := hdiagL k hk1 hk2
            simp only [hStepFL, hd, hStepH, δ, Prod.mk.injEq]
            rw [ite_f (by omega), zero_add]
          · intro k hk1 hk2
            have hd := hdiagR k hk1 hk2
            simp only [hStepFR, Finset.sum_add_distrib, hd, hStepH, δ, Prod.mk.injEq]
            cases isL with
            | true =>
                have hi0 := hL0 rfl
                simp only [curX, Bool.true_eq_false, false_and, ↓reduceIte, Finset.sum_const_zero]
                simp only [show ¬ (r + s + 1 - k = i ∧ r + s - k = r + s - j) by omega, ↓reduceIte]
            | false =>
                have hj0 := hR0 rfl
                simp only [curX, true_and]
                have hsum : (∑ i0 ∈ Finset.range (r + 1),
                    if 0 < j ∧ j = k ∧ i = i0 then 1 else 0) =
                    if r + s + 1 - k = r + s + 1 - j ∧ r + s - k = r + s - j then 1 else 0 := by
                  by_cases hjk : j = k
                  · subst hjk
                    rw [Finset.sum_eq_single i]
                    · simp [hj0]
                    · intro b _ hb; simp [Ne.symm hb]
                    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
                  · rw [Finset.sum_eq_zero]
                    · exact (ite_f (by omega)).symm
                    · intro b _; simp [hjk]
                rw [hsum]
                congr 1

lemma path_validFlow (r s : Nat) (hr : 0 < r) (hs : 0 < s)
    {w : List Bool} (hw : w ∈ suffPaths r s) :
    ValidFlow r s 1 (pathH r s w) (pathFL r s w) (pathFR r s w) := by
  have hw0 : w ∈ suffPaths (r - 0) (s - 0) := by simpa using hw
  have hall := pathH_aux_allowed r s hr hs w 0 0 true (Nat.zero_le _) (Nat.zero_le _) hw0
    (fun _ _ => rfl) (by simp)
  cases w with
  | nil =>
      rcases mem_suffPaths_nil.mp hw with ⟨h1, _⟩; omega
  | cons dir tl =>
      cases dir with
      | true =>
          rcases mem_suffPaths_cons_true.mp hw with ⟨_, htl⟩
          obtain ⟨hH00, hH0m, hEnd, hfL0, hfR0, hconsL, hconsR, hdiagL, hdiagR⟩ :=
            path_aux_flow_props r s hr hs tl 1 0 true (by omega) (Nat.zero_le _)
              (by simpa using htl) (fun _ => by omega) (by simp)
          let δ : Nat × Nat → Nat := fun p => if p = (0, 0) then 1 else 0
          have hH : pathH r s (true :: tl) = fun p => δ p + pathH_aux r s 1 0 true tl p := rfl
          have hFL : ∀ k j0, pathFL r s (true :: tl) k j0 = pathFL_aux r s 1 0 true tl k j0 := by
            intro k j0; simp [pathFL, pathFL_aux]
          have hFR : ∀ k i0, pathFR r s (true :: tl) k i0 = pathFR_aux r s 1 0 true tl k i0 :=
            fun _ _ => rfl
          refine ⟨hall, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [show r + s + 1 - 1 = r + s by omega, hH]
            dsimp only
            rw [hH00, hH0m]
            simp only [δ, Prod.mk.injEq, show r + s ≠ 0 by omega,
              and_false, ↓reduceIte, add_zero]
          · rw [hH]; dsimp only
            have h1 : δ (r, r) = 0 :=
              ite_f (fun h => by have := Prod.mk.inj h; omega)
            have h2 : δ (r + 1, r) = 0 :=
              ite_f (fun h => by have := Prod.mk.inj h; omega)
            rw [h1, h2, zero_add, zero_add]
            exact hEnd
          · intro j0 hj0; rw [hFL, hFL]; exact hfL0 j0 hj0
          · intro i0 hi0; rw [hFR, hFR]; exact hfR0 i0 hi0
          · intro t ht j0 hj0
            have hc := hconsL t ht j0 hj0
            rw [hFL, hFL, hH, leftOut_add, leftIn_add]
            have hlo : leftOut r s δ t j0 = 0 := by
              simp only [leftOut, δ, Prod.mk.injEq]
              by_cases hjs0 : j0 = s
              · simp only [hjs0, ↓reduceIte]
                by_cases htr : t + 1 = r
                · simp only [htr, ↓reduceIte]; exact ite_f (by omega)
                · simp only [htr, ↓reduceIte]
              · simp only [hjs0, ↓reduceIte]
                exact ite_f (by omega)
            have hli : leftIn r s δ t j0 = (if true = true ∧ 1 = t + 1 ∧ 0 = j0 then 1 else 0) := by
              simp only [leftIn, δ, Prod.mk.injEq]
              by_cases h0 : j0 = 0
              · simp only [h0, ↓reduceIte]
                by_cases ht0 : t = 0
                · simp [ht0]
                · simp only [ht0, ↓reduceIte]
                  exact (ite_f (by omega)).symm
              · simp only [h0, ↓reduceIte]
                rw [ite_f (by omega), ite_f (by omega)]
            omega
          · intro t ht i0 hi0
            have hc := hconsR t ht i0 hi0
            rw [hFR, hFR, hH, rightOut_add, rightIn_add]
            have hro : rightOut r s δ t i0 = 0 := by
              simp only [rightOut, δ, Prod.mk.injEq]
              by_cases hir0 : i0 = r
              · simp only [hir0, ↓reduceIte]
                by_cases hts : t + 1 = s
                · simp only [hts, ↓reduceIte]; exact ite_f (by omega)
                · simp only [hts, ↓reduceIte]
              · simp only [hir0, ↓reduceIte]
                exact ite_f (by omega)
            have hri : rightIn r s δ t i0 = 0 := by
              simp only [rightIn, δ, Prod.mk.injEq]
              by_cases h0 : i0 = 0
              · simp only [h0, ↓reduceIte]
                by_cases ht0 : t = 0
                · simp only [ht0, ↓reduceIte]; exact ite_f (by omega)
                · simp only [ht0, ↓reduceIte]
              · simp only [h0, ↓reduceIte]
                exact ite_f (by omega)
            have hzero_ih : (if true = false ∧ 0 = t + 1 ∧ 1 = i0 then 1 else 0) = 0 := by simp
            rw [hzero_ih, add_zero] at hc
            omega
          · intro k hk1 hk2
            have hd := hdiagL k hk1 hk2
            simp only [hFL, hd, hH, δ, Prod.mk.injEq]
            rw [ite_f (by omega), zero_add]
          · intro k hk1 hk2
            have hd := hdiagR k hk1 hk2
            rw [show r + s + 1 - k - 1 = r + s - k by omega]
            simp only [hFR, hd, hH, δ, Prod.mk.injEq]
            rw [ite_f (by omega), zero_add]
      | false =>
          rcases mem_suffPaths_cons_false.mp hw with ⟨_, htl⟩
          obtain ⟨hH00, hH0m, hEnd, hfL0, hfR0, hconsL, hconsR, hdiagL, hdiagR⟩ :=
            path_aux_flow_props r s hr hs tl 0 1 false (Nat.zero_le _) (by omega)
              (by simpa using htl) (by simp) (fun _ => by omega)
          let δ : Nat × Nat → Nat := fun p => if p = (0, r + s) then 1 else 0
          have hH : pathH r s (false :: tl) = fun p => δ p + pathH_aux r s 0 1 false tl p := rfl
          have hFL : ∀ k j0, pathFL r s (false :: tl) k j0 = pathFL_aux r s 0 1 false tl k j0 :=
            fun _ _ => rfl
          have hFR : ∀ k i0, pathFR r s (false :: tl) k i0 = pathFR_aux r s 0 1 false tl k i0 := by
            intro k i0; simp [pathFR, pathFR_aux]
          refine ⟨hall, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [show r + s + 1 - 1 = r + s by omega, hH]
            dsimp only
            rw [hH00, hH0m]
            simp only [δ, Prod.mk.injEq, show 0 ≠ r + s by omega,
              and_false, ↓reduceIte, add_zero, zero_add]
          · rw [hH]; dsimp only
            have h1 : δ (r, r) = 0 :=
              ite_f (fun h => by have := Prod.mk.inj h; omega)
            have h2 : δ (r + 1, r) = 0 :=
              ite_f (fun h => by have := Prod.mk.inj h; omega)
            rw [h1, h2, zero_add, zero_add]
            exact hEnd
          · intro j0 hj0; rw [hFL, hFL]; exact hfL0 j0 hj0
          · intro i0 hi0; rw [hFR, hFR]; exact hfR0 i0 hi0
          · intro t ht j0 hj0
            have hc := hconsL t ht j0 hj0
            rw [hFL, hFL, hH, leftOut_add, leftIn_add]
            have hlo : leftOut r s δ t j0 = 0 := by
              simp only [leftOut, δ, Prod.mk.injEq]
              by_cases hjs0 : j0 = s
              · simp only [hjs0, ↓reduceIte]
                by_cases htr : t + 1 = r
                · simp only [htr, ↓reduceIte]; exact ite_f (by omega)
                · simp only [htr, ↓reduceIte]
              · simp only [hjs0, ↓reduceIte]
                exact ite_f (by omega)
            have hli : leftIn r s δ t j0 = 0 := by
              simp only [leftIn, δ, Prod.mk.injEq]
              by_cases h0 : j0 = 0
              · simp only [h0, ↓reduceIte]
                by_cases ht0 : t = 0
                · simp only [ht0, ↓reduceIte]; exact ite_f (by omega)
                · simp only [ht0, ↓reduceIte]
              · simp only [h0, ↓reduceIte]
                exact ite_f (by omega)
            have hzero_ih : (if false = true ∧ 0 = t + 1 ∧ 1 = j0 then 1 else 0) = 0 := by simp
            rw [hzero_ih, add_zero] at hc
            omega
          · intro t ht i0 hi0
            have hc := hconsR t ht i0 hi0
            rw [hFR, hFR, hH, rightOut_add, rightIn_add]
            have hro : rightOut r s δ t i0 = 0 := by
              simp only [rightOut, δ, Prod.mk.injEq]
              by_cases hir0 : i0 = r
              · simp only [hir0, ↓reduceIte]
                by_cases hts : t + 1 = s
                · simp only [hts, ↓reduceIte]; exact ite_f (by omega)
                · simp only [hts, ↓reduceIte]
              · simp only [hir0, ↓reduceIte]
                exact ite_f (by omega)
            have hri : rightIn r s δ t i0 = (if false = false ∧ 1 = t + 1 ∧ 0 = i0 then 1 else 0) := by
              simp only [rightIn, δ, Prod.mk.injEq, true_and]
              by_cases h0 : i0 = 0
              · simp only [h0, ↓reduceIte]
                by_cases ht0 : t = 0
                · simp [ht0]
                · simp only [ht0, ↓reduceIte]
                  exact (ite_f (by omega)).symm
              · simp only [h0, false_and, ↓reduceIte]
                exact (ite_f (by omega)).symm
            omega
          · intro k hk1 hk2
            have hd := hdiagL k hk1 hk2
            simp only [hFL, hd, hH, δ, Prod.mk.injEq]
            rw [ite_f (by omega), zero_add]
          · intro k hk1 hk2
            have hd := hdiagR k hk1 hk2
            rw [show r + s + 1 - k - 1 = r + s - k by omega]
            simp only [hFR, hd, hH, δ, Prod.mk.injEq]
            rw [ite_f (by omega), zero_add]

lemma sum_leftIn_prefix_le {r s : Nat} {H : Nat × Nat → Nat} {fL : Nat → Nat → Nat}
    (hf0 : ∀ j ≤ s, fL 0 j = 0)
    (hcons : ∀ t < r, ∀ j ≤ s, fL (t + 1) j + leftOut r s H t j = fL t j + leftIn r s H t j) :
    ∀ k j, k ≤ r → j ≤ s →
      fL k j + ∑ t ∈ Finset.range k, leftOut r s H t j =
        ∑ t ∈ Finset.range k, leftIn r s H t j := by
  intro k j hk hj
  induction k with
  | zero => simp [hf0 j hj]
  | succ k ih =>
      have hk' : k < r := by omega
      have h1 := ih (by omega)
      have h2 := hcons k hk' j hj
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      omega

lemma sum_rightIn_prefix_le {r s : Nat} {H : Nat × Nat → Nat} {fR : Nat → Nat → Nat}
    (hf0 : ∀ i ≤ r, fR 0 i = 0)
    (hcons : ∀ t < s, ∀ i ≤ r, fR (t + 1) i + rightOut r s H t i = fR t i + rightIn r s H t i) :
    ∀ k i, k ≤ s → i ≤ r →
      fR k i + ∑ t ∈ Finset.range k, rightOut r s H t i =
        ∑ t ∈ Finset.range k, rightIn r s H t i := by
  intro k i hk hi
  induction k with
  | zero => simp [hf0 i hi]
  | succ k ih =>
      have hk' : k < s := by omega
      have h1 := ih (by omega)
      have h2 := hcons k hk' i hi
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      omega


def initFn {d : Nat} (f : Fin (d + 1) → Bool) : Fin d → Bool :=
  fun k => f ⟨k.val, by omega⟩

def snocFn {d : Nat} (f : Fin d → Bool) (b : Bool) : Fin (d + 1) → Bool :=
  fun k => if h : k.val < d then f ⟨k.val, h⟩ else b

lemma initFn_snocFn {d : Nat} (f : Fin d → Bool) (b : Bool) :
    initFn (snocFn f b) = f := by
  funext k
  simp [initFn, snocFn, k.isLt]

lemma snocFn_last {d : Nat} (f : Fin d → Bool) (b : Bool) :
    snocFn f b ⟨d, by omega⟩ = b := by
  simp [snocFn]

lemma snocFn_initFn {d : Nat} (g : Fin (d + 1) → Bool) :
    snocFn (initFn g) (g ⟨d, by omega⟩) = g := by
  funext k
  dsimp only [snocFn, initFn]
  split_ifs with h
  · rfl
  · congr 1; apply Fin.ext; dsimp only; omega

def pref (L k : Nat) (hk : k ≤ L) (f : Fin L → Bool) : Fin k → Bool :=
  fun a => f ⟨a.val, by omega⟩

def prefState : ∀ d, (Fin d → Bool) → Nat × Nat × Bool
  | 0, _ => (0, 0, true)
  | d + 1, f =>
      let st := prefState d (initFn f)
      if f ⟨d, by omega⟩ then (st.1 + 1, st.2.1, true) else (st.1, st.2.1 + 1, false)

lemma prefState_pref_congr {L k1 k2 : Nat} (hk1 : k1 ≤ L) (hk2 : k2 ≤ L) (hEq : k1 = k2)
    (f : Fin L → Bool) :
    prefState k1 (pref L k1 hk1 f) = prefState k2 (pref L k2 hk2 f) := by
  subst hEq; rfl

lemma prefState_sum : ∀ d (f : Fin d → Bool),
    (prefState d f).1 + (prefState d f).2.1 = d
  | 0, _ => rfl
  | d + 1, f => by
      have ih := prefState_sum d (initFn f)
      simp only [prefState]
      cases f ⟨d, by omega⟩ <;> simp <;> omega

lemma prefState_pos {d : Nat} (hd : 0 < d) (f : Fin d → Bool) :
    ((prefState d f).2.2 = true → 0 < (prefState d f).1) ∧
    ((prefState d f).2.2 = false → 0 < (prefState d f).2.1) := by
  cases d with
  | zero => omega
  | succ d =>
      simp only [prefState]
      cases f ⟨d, by omega⟩ <;> simp

lemma prefState_mono {L : Nat} : ∀ (k : Nat) (hk : k ≤ L) (f : Fin L → Bool),
    (prefState k (pref L k hk f)).1 ≤ (prefState L f).1 ∧
    (prefState k (pref L k hk f)).2.1 ≤ (prefState L f).2.1 := by
  intro k hk f
  have hgen : ∀ n (hkn : k + n ≤ L),
      (prefState k (pref L k hk f)).1 ≤ (prefState (k + n) (pref L (k + n) hkn f)).1 ∧
      (prefState k (pref L k hk f)).2.1 ≤ (prefState (k + n) (pref L (k + n) hkn f)).2.1 := by
    intro n
    induction n with
    | zero => intro _; exact ⟨le_rfl, le_rfl⟩
    | succ n ih =>
        intro hkn
        have h1 := ih (by omega)
        have hcongr := prefState_pref_congr (L := L) hkn (show k + n + 1 ≤ L by omega) (by omega) f
        rw [hcongr]
        have hstep : prefState (k + n + 1) (pref L (k + n + 1) (by omega) f) =
            let st := prefState (k + n) (pref L (k + n) (by omega) f)
            if f ⟨k + n, by omega⟩ then (st.1 + 1, st.2.1, true)
            else (st.1, st.2.1 + 1, false) := rfl
        rw [hstep]
        cases f ⟨k + n, by omega⟩ <;> simp <;> omega
  have h := hgen (L - k) (by omega)
  have hEq : k + (L - k) = L := by omega
  have hst : prefState (k + (L - k)) (pref L (k + (L - k)) (by omega) f) = prefState L f :=
    prefState_pref_congr (by omega) le_rfl hEq f
  rw [hst] at h
  exact h

def toListTail (L : Nat) (f : Fin L → Bool) : ∀ n, n ≤ L → List Bool
  | 0, _ => []
  | n + 1, hn => f ⟨L - (n + 1), by omega⟩ :: toListTail L f n (by omega)

def toList {L : Nat} (f : Fin L → Bool) : List Bool :=
  toListTail L f L le_rfl

lemma toListTail_length (L : Nat) (f : Fin L → Bool) : ∀ n (hn : n ≤ L),
    (toListTail L f n hn).length = n
  | 0, _ => rfl
  | n + 1, hn => by simp [toListTail, toListTail_length L f n (by omega)]

lemma toListTail_get (L : Nat) (f : Fin L → Bool) : ∀ n (hn : n ≤ L) (a : Nat) (ha : a < n),
    (toListTail L f n hn)[a]'(by rw [toListTail_length]; exact ha) = f ⟨L - n + a, by omega⟩
  | 0, _, _, ha => by omega
  | n + 1, hn, 0, _ => by
      simp only [toListTail, List.getElem_cons_zero]
      rfl
  | n + 1, hn, a + 1, ha => by
      simp only [toListTail, List.getElem_cons_succ]
      rw [toListTail_get L f n (by omega) a (by omega)]
      congr 1; apply Fin.ext; dsimp only; omega

lemma toList_inj {L : Nat} {f1 f2 : Fin L → Bool} (h : toList f1 = toList f2) : f1 = f2 := by
  funext k
  have h1 := toListTail_get L f1 L le_rfl k.val k.isLt
  have h2 := toListTail_get L f2 L le_rfl k.val k.isLt
  have heq : (toList f1)[k.val]'(by rw [toList, toListTail_length]; exact k.isLt) =
      (toList f2)[k.val]'(by rw [toList, toListTail_length]; exact k.isLt) := by
    simp [h]
  change (toListTail L f1 L le_rfl)[k.val]'(by rw [toListTail_length]; exact k.isLt) =
      (toListTail L f2 L le_rfl)[k.val]'(by rw [toListTail_length]; exact k.isLt) at heq
  rw [h1, h2] at heq
  have h1' : f1 ⟨L - L + k.val, by omega⟩ = f1 k := by
    congr 1; apply Fin.ext; dsimp only; omega
  have h2' : f2 ⟨L - L + k.val, by omega⟩ = f2 k := by
    congr 1; apply Fin.ext; dsimp only; omega
  rw [h1', h2'] at heq
  exact heq

lemma toList_surj {L : Nat} (w : List Bool) (hw : w.length = L) :
    ∃ f : Fin L → Bool, toList f = w := by
  refine ⟨fun k => w[k.val]'(by omega), ?_⟩
  apply List.ext_getElem
  · rw [toList, toListTail_length, hw]
  · intro a h1 h2
    have hlt : a < L := by rw [← hw]; exact h2
    have hg := toListTail_get L (fun k : Fin L => w[k.val]'(by omega)) L le_rfl a hlt
    change (toListTail L (fun k : Fin L => w[k.val]'(by omega)) L le_rfl)[a]'(by
      rw [toListTail_length]; exact hlt) = _
    rw [hg]
    dsimp only; congr 1; omega

lemma suffPaths_length {r s : Nat} {w : List Bool} (hw : w ∈ suffPaths r s) :
    w.length = r + s := by
  induction w generalizing r s with
  | nil => rcases mem_suffPaths_nil.mp hw with ⟨rfl, rfl⟩; rfl
  | cons b tl ih =>
      cases b with
      | true =>
          rcases mem_suffPaths_cons_true.mp hw with ⟨hr, htl⟩
          have := ih htl; simp; omega
      | false =>
          rcases mem_suffPaths_cons_false.mp hw with ⟨hs, htl⟩
          have := ih htl; simp; omega

lemma toListTail_mem_suffPaths_iff {r s : Nat} (f : Fin (r + s) → Bool) :
    ∀ n (hn : n ≤ r + s) (a b : Nat),
      toListTail (r + s) f n hn ∈ suffPaths a b ↔
        (prefState (r + s) f).1 = (prefState (r + s - n) (pref (r + s) (r + s - n) (by omega) f)).1 + a ∧
        (prefState (r + s) f).2.1 = (prefState (r + s - n) (pref (r + s) (r + s - n) (by omega) f)).2.1 + b := by
  intro n
  induction n with
  | zero =>
      intro hn a b
      simp only [toListTail, mem_suffPaths_nil, Nat.sub_zero]
      have hpf : pref (r + s) (r + s) (by omega) f = f := rfl
      rw [hpf]
      omega
  | succ n ih =>
      intro hn a b
      have hidx : r + s - n = (r + s - (n + 1)) + 1 := by omega
      have hst_step : prefState (r + s - n) (pref (r + s) (r + s - n) (by omega) f) =
          let st := prefState (r + s - (n + 1)) (pref (r + s) (r + s - (n + 1)) (by omega) f)
          if f ⟨r + s - (n + 1), by omega⟩ then (st.1 + 1, st.2.1, true)
          else (st.1, st.2.1 + 1, false) := by
        have h1 : prefState (r + s - n) (pref (r + s) (r + s - n) (by omega) f) =
            prefState ((r + s - (n + 1)) + 1) (pref (r + s) ((r + s - (n + 1)) + 1) (by omega) f) :=
          prefState_pref_congr (by omega) (by omega) hidx f
        rw [h1]
        rfl
      have hmono := prefState_mono (r + s - n) (by omega) f
      simp only [toListTail]
      cases hb : f ⟨r + s - (n + 1), by omega⟩ with
      | true =>
          rw [mem_suffPaths_cons_true, ih (by omega) (a - 1) b]
          rw [hst_step, hb] at hmono ⊢
          simp only [↓reduceIte] at hmono ⊢
          omega
      | false =>
          rw [mem_suffPaths_cons_false, ih (by omega) a (b - 1)]
          rw [hst_step, hb] at hmono ⊢
          simp only [Bool.false_eq_true, ↓reduceIte] at hmono ⊢
          omega

lemma toList_mem_suffPaths_iff {r s : Nat} (f : Fin (r + s) → Bool) :
    toList f ∈ suffPaths r s ↔ (prefState (r + s) f).1 = r := by
  have h := toListTail_mem_suffPaths_iff f (r + s) le_rfl r s
  have h0 : prefState (r + s - (r + s)) (pref (r + s) (r + s - (r + s)) (by omega) f) = (0, 0, true) :=
    prefState_pref_congr (by omega) (Nat.zero_le _) (Nat.sub_self _) f
  rw [h0] at h
  have hsum := prefState_sum (r + s) f
  change toListTail (r + s) f (r + s) le_rfl ∈ suffPaths r s ↔ _
  rw [h]
  simp only [Nat.zero_add]
  omega

def stepPair (r s d : Nat) (f : Fin (d + 1) → Bool) : Nat × Nat :=
  let st := prefState d (initFn f)
  if f ⟨d, by omega⟩ then (curX r s st.1 st.2.1 st.2.2, st.1)
  else (curX r s st.1 st.2.1 st.2.2, r + s - st.2.1)

def endPair (r s : Nat) (f : Fin (r + s) → Bool) : Nat × Nat :=
  let st := prefState (r + s) f
  (curX r s st.1 st.2.1 st.2.2, r)

lemma stepPair_pref (r s : Nat) (f : Fin (r + s) → Bool) (k : Nat) (hk : k < r + s) :
    stepPair r s k (pref (r + s) (k + 1) (by omega) f) =
      let st := prefState k (pref (r + s) k (by omega) f)
      if f ⟨k, hk⟩ then (curX r s st.1 st.2.1 st.2.2, st.1)
      else (curX r s st.1 st.2.1 st.2.2, r + s - st.2.1) := rfl

lemma stepPair_pref_fin (r s : Nat) (f : Fin (r + s) → Bool) (k : Fin (r + s)) :
    stepPair r s k.val (pref (r + s) (k.val + 1) (by omega) f) =
      let st := prefState k.val (pref (r + s) k.val (by omega) f)
      if f k then (curX r s st.1 st.2.1 st.2.2, st.1)
      else (curX r s st.1 st.2.1 st.2.2, r + s - st.2.1) := rfl

lemma pathH_aux_toListTail (r s : Nat) (f : Fin (r + s) → Bool) (p : Nat × Nat) :
    ∀ n (hn : n ≤ r + s),
      let k := r + s - n
      let st := prefState k (pref (r + s) k (by omega) f)
      pathH_aux r s st.1 st.2.1 st.2.2 (toListTail (r + s) f n hn) p =
        (∑ j ∈ Finset.Ico k (r + s),
          if hj : j < r + s then
            (if p = stepPair r s j (pref (r + s) (j + 1) (by omega) f) then 1 else 0)
          else 0) +
        (if p = endPair r s f then 1 else 0) := by
  intro n
  induction n with
  | zero =>
      intro hn
      simp only [Nat.sub_zero, Finset.Ico_self, Finset.sum_empty, zero_add, toListTail, pathH_aux]
      have hpf : pref (r + s) (r + s) (by omega) f = f := rfl
      rw [hpf]
      rfl
  | succ n ih =>
      intro hn
      have hih := ih (by omega)
      have hidx : r + s - n = (r + s - (n + 1)) + 1 := by omega
      have hst_next : prefState (r + s - n) (pref (r + s) (r + s - n) (by omega) f) =
          let st := prefState (r + s - (n + 1)) (pref (r + s) (r + s - (n + 1)) (by omega) f)
          if f ⟨r + s - (n + 1), by omega⟩ then (st.1 + 1, st.2.1, true)
          else (st.1, st.2.1 + 1, false) := by
        have h1 : prefState (r + s - n) (pref (r + s) (r + s - n) (by omega) f) =
            prefState ((r + s - (n + 1)) + 1) (pref (r + s) ((r + s - (n + 1)) + 1) (by omega) f) :=
          prefState_pref_congr (by omega) (by omega) hidx f
        rw [h1]; rfl
      dsimp only at hih ⊢
      rw [Finset.sum_eq_sum_Ico_succ_bot (show r + s - (n + 1) < r + s by omega)]
      simp only [show r + s - (n + 1) < r + s by omega, ↓reduceDIte]
      have hIco : Finset.Ico (r + s - (n + 1) + 1) (r + s) = Finset.Ico (r + s - n) (r + s) := by
        congr 1; omega
      rw [hIco]
      simp only [toListTail]
      rw [stepPair_pref r s f (r + s - (n + 1)) (by omega)]
      dsimp only
      cases hb : f ⟨r + s - (n + 1), by omega⟩ with
      | true =>
          simp only [pathH_aux, ↓reduceIte]
          rw [hst_next, hb] at hih
          simp only [↓reduceIte] at hih
          rw [hih, add_assoc]
      | false =>
          simp only [pathH_aux, Bool.false_eq_true, ↓reduceIte]
          rw [hst_next, hb] at hih
          simp only [Bool.false_eq_true, ↓reduceIte] at hih
          rw [hih, add_assoc]

lemma pathH_toList_eq_sum (r s : Nat) (f : Fin (r + s) → Bool) (p : Nat × Nat) :
    pathH r s (toList f) p =
      (∑ k : Fin (r + s),
        if p = stepPair r s k.val (pref (r + s) (k.val + 1) (by omega) f) then 1 else 0) +
      (if p = endPair r s f then 1 else 0) := by
  have h := pathH_aux_toListTail r s f p (r + s) le_rfl
  dsimp only at h
  have h0 : prefState (r + s - (r + s)) (pref (r + s) (r + s - (r + s)) (by omega) f) = (0, 0, true) :=
    prefState_pref_congr (by omega) (Nat.zero_le _) (Nat.sub_self _) f
  rw [h0, Nat.sub_self] at h
  change pathH_aux r s 0 0 true (toListTail (r + s) f (r + s) le_rfl) p = _
  rw [h]
  congr 1
  symm
  apply Finset.sum_bij (fun (k : Fin (r + s)) _ => k.val)
  · intro k _; simp [k.isLt]
  · intro k1 _ k2 _ hEq; exact Fin.ext hEq
  · intro j hj
    simp only [Finset.mem_Ico] at hj
    exact ⟨⟨j, hj.2⟩, Finset.mem_univ _, rfl⟩
  · intro k _; simp [k.isLt]

lemma stepPair_bounds {r s : Nat} (_hr : 0 < r) (_hs : 0 < s)
    {f : Fin (r + s) → Bool} (hf : (prefState (r + s) f).1 = r) (k : Fin (r + s)) :
    let st := prefState k.val (pref (r + s) k.val (by omega) f)
    st.1 ≤ r ∧ st.2.1 ≤ s ∧
    (f k = true → st.1 < r) ∧ (f k = false → st.2.1 < s) := by
  have hsum := prefState_sum (r + s) f
  have hmono := prefState_mono k.val (by omega) f
  have hmono1 := prefState_mono (k.val + 1) (by omega) f
  have hstep : prefState (k.val + 1) (pref (r + s) (k.val + 1) (by omega) f) =
      let st := prefState k.val (pref (r + s) k.val (by omega) f)
      if f k then (st.1 + 1, st.2.1, true) else (st.1, st.2.1 + 1, false) := rfl
  rw [hstep] at hmono1
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro ht; rw [ht] at hmono1; simp only [↓reduceIte] at hmono1; omega
  · intro hfl; rw [hfl] at hmono1; simp only [Bool.false_eq_true, ↓reduceIte] at hmono1; omega

lemma pathH_toList_zero_zero {r s : Nat} (hr : 0 < r) (hs : 0 < s)
    {f : Fin (r + s) → Bool} (hf : (prefState (r + s) f).1 = r) :
    pathH r s (toList f) (0, 0) = if f ⟨0, by omega⟩ = true then 1 else 0 := by
  rw [pathH_toList_eq_sum]
  have hend : (0, 0) ≠ endPair r s f := by
    intro h; have := Prod.mk.inj h; omega
  rw [ite_f hend, add_zero]
  rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (r + s))]
  · rw [stepPair_pref r s f 0 (by omega)]
    dsimp only [prefState]
    cases f ⟨0, by omega⟩
    · simp [curX, show 0 ≠ r + s by omega]
    · simp [curX]
  · intro k _ hkne
    apply ite_f
    intro hEq
    have hkpos : 0 < k.val := Nat.pos_of_ne_zero (fun h => hkne (Fin.ext h))
    have hpos := prefState_pos hkpos (pref (r + s) k.val (by omega) f)
    have hbd := stepPair_bounds hr hs hf k
    dsimp only at hbd
    rw [stepPair_pref_fin] at hEq
    dsimp only at hEq
    cases hfk : f k <;> rw [hfk] at hEq <;> simp only [↓reduceIte, Bool.false_eq_true] at hEq
    · have hp := Prod.mk.inj hEq
      cases hisL : (prefState k.val (pref (r + s) k.val (by omega) f)).2.2
      · have := hpos.2 hisL; rw [hisL] at hp; simp only [curX] at hp; omega
      · have := hpos.1 hisL; rw [hisL] at hp; simp only [curX] at hp; omega
    · have hp := Prod.mk.inj hEq
      cases hisL : (prefState k.val (pref (r + s) k.val (by omega) f)).2.2
      · have := hpos.2 hisL; rw [hisL] at hp; simp only [curX] at hp; omega
      · have := hpos.1 hisL; rw [hisL] at hp; simp only [curX] at hp; omega
  · intro h; exact absurd (Finset.mem_univ _) h

lemma pathH_toList_zero_end {r s : Nat} (hr : 0 < r) (hs : 0 < s)
    {f : Fin (r + s) → Bool} (hf : (prefState (r + s) f).1 = r) :
    pathH r s (toList f) (0, r + s) = if f ⟨0, by omega⟩ = false then 1 else 0 := by
  rw [pathH_toList_eq_sum]
  have hend : (0, r + s) ≠ endPair r s f := by
    intro h; have := Prod.mk.inj h; omega
  rw [ite_f hend, add_zero]
  rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (r + s))]
  · rw [stepPair_pref r s f 0 (by omega)]
    dsimp only [prefState]
    cases f ⟨0, by omega⟩
    · simp [curX]
    · simp [curX]; omega
  · intro k _ hkne
    apply ite_f
    intro hEq
    have hkpos : 0 < k.val := Nat.pos_of_ne_zero (fun h => hkne (Fin.ext h))
    have hpos := prefState_pos hkpos (pref (r + s) k.val (by omega) f)
    have hbd := stepPair_bounds hr hs hf k
    dsimp only at hbd
    rw [stepPair_pref_fin] at hEq
    dsimp only at hEq
    cases hfk : f k <;> rw [hfk] at hEq <;> simp only [↓reduceIte, Bool.false_eq_true] at hEq
    · have hp := Prod.mk.inj hEq
      cases hisL : (prefState k.val (pref (r + s) k.val (by omega) f)).2.2
      · have := hpos.2 hisL; rw [hisL] at hp; simp only [curX] at hp; omega
      · have := hpos.1 hisL; rw [hisL] at hp; simp only [curX] at hp; omega
    · have hp := Prod.mk.inj hEq
      cases hisL : (prefState k.val (pref (r + s) k.val (by omega) f)).2.2
      · have := hpos.2 hisL; rw [hisL] at hp; simp only [curX] at hp; omega
      · have := hpos.1 hisL; rw [hisL] at hp; simp only [curX] at hp; omega
  · intro h; exact absurd (Finset.mem_univ _) h

lemma pathH_toList_end_L {r s : Nat} (hr : 0 < r) (hs : 0 < s)
    {f : Fin (r + s) → Bool} (hf : (prefState (r + s) f).1 = r) :
    pathH r s (toList f) (r, r) = if (prefState (r + s) f).2.2 = true then 1 else 0 := by
  rw [pathH_toList_eq_sum]
  have hzero : (∑ k : Fin (r + s),
      if (r, r) = stepPair r s k.val (pref (r + s) (k.val + 1) (by omega) f) then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    apply ite_f
    intro hEq
    have hbd := stepPair_bounds hr hs hf k
    dsimp only at hbd
    rw [stepPair_pref_fin] at hEq
    dsimp only at hEq
    cases hfk : f k <;> rw [hfk] at hEq <;> simp only [↓reduceIte, Bool.false_eq_true] at hEq
    · have := Prod.mk.inj hEq; have := hbd.2.2.2 hfk; omega
    · have := Prod.mk.inj hEq; have := hbd.2.2.1 hfk; omega
  rw [hzero, zero_add]
  have hsum := prefState_sum (r + s) f
  simp only [endPair, Prod.mk.injEq]
  cases hisL : (prefState (r + s) f).2.2
  · simp [curX, show r ≠ r + s + 1 - (prefState (r + s) f).2.1 by omega]
  · simp [curX, hf]

lemma pathH_toList_end_R {r s : Nat} (hr : 0 < r) (hs : 0 < s)
    {f : Fin (r + s) → Bool} (hf : (prefState (r + s) f).1 = r) :
    pathH r s (toList f) (r + 1, r) = if (prefState (r + s) f).2.2 = false then 1 else 0 := by
  rw [pathH_toList_eq_sum]
  have hzero : (∑ k : Fin (r + s),
      if (r + 1, r) = stepPair r s k.val (pref (r + s) (k.val + 1) (by omega) f) then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    apply ite_f
    intro hEq
    have hbd := stepPair_bounds hr hs hf k
    dsimp only at hbd
    rw [stepPair_pref_fin] at hEq
    dsimp only at hEq
    cases hfk : f k <;> rw [hfk] at hEq <;> simp only [↓reduceIte, Bool.false_eq_true] at hEq
    · have := Prod.mk.inj hEq; have := hbd.2.2.2 hfk; omega
    · have := Prod.mk.inj hEq; have := hbd.2.2.1 hfk; omega
  rw [hzero, zero_add]
  have hsum := prefState_sum (r + s) f
  simp only [endPair, Prod.mk.injEq]
  cases hisL : (prefState (r + s) f).2.2
  · simp [curX, show r + 1 = r + s + 1 - (prefState (r + s) f).2.1 by omega]
  · simp [curX, hf]

lemma pathH_toList_leftOut {r s : Nat} (hr : 0 < r) (hs : 0 < s)
    {f : Fin (r + s) → Bool} (hf : (prefState (r + s) f).1 = r)
    {t j : Nat} (ht : t < r) (hj : j < s) :
    pathH r s (toList f) (t + 1, r + s - j) =
      if prefState (t + 1 + j) (pref (r + s) (t + 1 + j) (by omega) f) = (t + 1, j, true) ∧
          f ⟨t + 1 + j, by omega⟩ = false then 1 else 0 := by
  rw [pathH_toList_eq_sum]
  have hend : (t + 1, r + s - j) ≠ endPair r s f := by
    intro h; have := Prod.mk.inj h; omega
  rw [ite_f hend, add_zero]
  rw [Finset.sum_eq_single (⟨t + 1 + j, by omega⟩ : Fin (r + s))]
  · have hbd := stepPair_bounds hr hs hf ⟨t + 1 + j, by omega⟩
    dsimp only at hbd
    have hsumk := prefState_sum (t + 1 + j) (pref (r + s) (t + 1 + j) (by omega) f)
    apply ite_one_zero_eq
    rw [stepPair_pref r s f (t + 1 + j) (by omega)]
    dsimp only
    constructor
    · intro hEq
      cases hfk : f ⟨t + 1 + j, by omega⟩
      · rw [hfk] at hEq; simp only [Bool.false_eq_true, ↓reduceIte] at hEq
        have hp := Prod.mk.inj hEq
        cases hisL : (prefState (t + 1 + j) (pref (r + s) (t + 1 + j) (by omega) f)).2.2
        · rw [hisL] at hp; simp only [curX] at hp; omega
        · rw [hisL] at hp; simp only [curX] at hp
          refine ⟨Prod.ext hp.1.symm (Prod.ext (by dsimp only; omega) hisL), rfl⟩
      · rw [hfk] at hEq; simp only [↓reduceIte] at hEq
        have hp := Prod.mk.inj hEq; omega
    · rintro ⟨hst, hfk⟩
      rw [hfk, hst]; simp [curX]
  · intro k _ hkne
    apply ite_f
    intro hEq
    have hbd := stepPair_bounds hr hs hf k
    dsimp only at hbd
    have hsumk := prefState_sum k.val (pref (r + s) k.val (by omega) f)
    rw [stepPair_pref_fin] at hEq
    dsimp only at hEq
    cases hfk : f k
    · rw [hfk] at hEq; simp only [Bool.false_eq_true, ↓reduceIte] at hEq
      have hp := Prod.mk.inj hEq
      cases hisL : (prefState k.val (pref (r + s) k.val (by omega) f)).2.2 <;>
        rw [hisL] at hp <;> simp only [curX] at hp
      · omega
      · apply hkne; apply Fin.ext; dsimp only; omega
    · rw [hfk] at hEq; simp only [↓reduceIte] at hEq
      have hp := Prod.mk.inj hEq; omega
  · intro h; exact absurd (Finset.mem_univ _) h

lemma pathH_toList_rightOut {r s : Nat} (hr : 0 < r) (hs : 0 < s)
    {f : Fin (r + s) → Bool} (hf : (prefState (r + s) f).1 = r)
    {t i : Nat} (ht : t < s) (hi : i < r) :
    pathH r s (toList f) (r + s - t, i) =
      if prefState (i + t + 1) (pref (r + s) (i + t + 1) (by omega) f) = (i, t + 1, false) ∧
          f ⟨i + t + 1, by omega⟩ = true then 1 else 0 := by
  rw [pathH_toList_eq_sum]
  have hend : (r + s - t, i) ≠ endPair r s f := by
    intro h; have := Prod.mk.inj h; omega
  rw [ite_f hend, add_zero]
  rw [Finset.sum_eq_single (⟨i + t + 1, by omega⟩ : Fin (r + s))]
  · have hbd := stepPair_bounds hr hs hf ⟨i + t + 1, by omega⟩
    dsimp only at hbd
    have hsumk := prefState_sum (i + t + 1) (pref (r + s) (i + t + 1) (by omega) f)
    apply ite_one_zero_eq
    rw [stepPair_pref r s f (i + t + 1) (by omega)]
    dsimp only
    constructor
    · intro hEq
      cases hfk : f ⟨i + t + 1, by omega⟩
      · rw [hfk] at hEq; simp only [Bool.false_eq_true, ↓reduceIte] at hEq
        have hp := Prod.mk.inj hEq; omega
      · rw [hfk] at hEq; simp only [↓reduceIte] at hEq
        have hp := Prod.mk.inj hEq
        cases hisL : (prefState (i + t + 1) (pref (r + s) (i + t + 1) (by omega) f)).2.2
        · rw [hisL] at hp; simp only [curX] at hp
          refine ⟨Prod.ext hp.2.symm (Prod.ext (by dsimp only; omega) hisL), rfl⟩
        · rw [hisL] at hp; simp only [curX] at hp; omega
    · rintro ⟨hst, hfk⟩
      rw [hfk, hst]; simp only [curX, ↓reduceIte, Prod.mk.injEq, and_true]; omega
  · intro k _ hkne
    apply ite_f
    intro hEq
    have hbd := stepPair_bounds hr hs hf k
    dsimp only at hbd
    have hsumk := prefState_sum k.val (pref (r + s) k.val (by omega) f)
    rw [stepPair_pref_fin] at hEq
    dsimp only at hEq
    cases hfk : f k
    · rw [hfk] at hEq; simp only [Bool.false_eq_true, ↓reduceIte] at hEq
      have hp := Prod.mk.inj hEq; omega
    · rw [hfk] at hEq; simp only [↓reduceIte] at hEq
      have hp := Prod.mk.inj hEq
      cases hisL : (prefState k.val (pref (r + s) k.val (by omega) f)).2.2 <;>
        rw [hisL] at hp <;> simp only [curX] at hp
      · apply hkne; apply Fin.ext; dsimp only; omega
      · omega
  · intro h; exact absurd (Finset.mem_univ _) h

lemma pathH_toList_diagL {r s : Nat} (hr : 0 < r) (hs : 0 < s)
    {f : Fin (r + s) → Bool} (hf : (prefState (r + s) f).1 = r)
    {k0 : Nat} (hk1 : 0 < k0) (hk2 : k0 < r) :
    pathH r s (toList f) (k0, k0) =
      ∑ j : Fin (s + 1),
        if prefState (k0 + j.val) (pref (r + s) (k0 + j.val) (by omega) f) = (k0, j.val, true) ∧
            f ⟨k0 + j.val, by omega⟩ = true then 1 else 0 := by
  rw [pathH_toList_eq_sum]
  have hend : (k0, k0) ≠ endPair r s f := by
    intro h; have := Prod.mk.inj h; omega
  rw [ite_f hend, add_zero]
  have hsub :
      (∑ k : Fin (r + s),
        if (k0, k0) = stepPair r s k.val (pref (r + s) (k.val + 1) (by omega) f) then 1 else 0) =
      ∑ k ∈ (Finset.univ : Finset (Fin (r + s))).filter (fun k => k0 ≤ k.val ∧ k.val ≤ k0 + s),
        if (k0, k0) = stepPair r s k.val (pref (r + s) (k.val + 1) (by omega) f) then 1 else 0 := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro k _ hnot
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    apply ite_f
    intro hEq
    have hbd := stepPair_bounds hr hs hf k
    dsimp only at hbd
    have hsumk := prefState_sum k.val (pref (r + s) k.val (by omega) f)
    rw [stepPair_pref_fin] at hEq
    dsimp only at hEq
    cases hfk : f k <;> rw [hfk] at hEq <;> simp only [↓reduceIte, Bool.false_eq_true] at hEq
    · have hp := Prod.mk.inj hEq; omega
    · have hp := Prod.mk.inj hEq; omega
  rw [hsub]
  apply Finset.sum_bij (fun k hk => ⟨k.val - k0, by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; omega⟩)
  · intro _ _; exact Finset.mem_univ _
  · intro k1 hk1' k2 hk2' hEq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1' hk2'
    have := congrArg Fin.val hEq
    dsimp only at this
    apply Fin.ext; omega
  · intro j _
    refine ⟨⟨k0 + j.val, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · apply Fin.ext; simp
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hkEq : k0 + (k.val - k0) = k.val := by omega
    have hstEq : prefState (k0 + (k.val - k0)) (pref (r + s) (k0 + (k.val - k0)) (by omega) f) =
        prefState k.val (pref (r + s) k.val (by omega) f) :=
      prefState_pref_congr (by omega) (by omega) hkEq f
    have hfEq : f ⟨k0 + (k.val - k0), by omega⟩ = f k := by
      congr 1; apply Fin.ext; dsimp only; omega
    rw [hstEq, hfEq]
    have hbd := stepPair_bounds hr hs hf k
    dsimp only at hbd
    have hsumk := prefState_sum k.val (pref (r + s) k.val (by omega) f)
    apply ite_one_zero_eq
    rw [stepPair_pref_fin]
    dsimp only
    constructor
    · intro hEq
      cases hfk : f k
      · rw [hfk] at hEq; simp only [Bool.false_eq_true, ↓reduceIte] at hEq
        have hp := Prod.mk.inj hEq; omega
      · rw [hfk] at hEq; simp only [↓reduceIte] at hEq
        have hp := Prod.mk.inj hEq
        cases hisL : (prefState k.val (pref (r + s) k.val (by omega) f)).2.2
        · rw [hisL] at hp; simp only [curX] at hp; omega
        · rw [hisL] at hp; simp only [curX] at hp
          refine ⟨Prod.ext hp.2.symm (Prod.ext (by dsimp only; omega) hisL), rfl⟩
    · rintro ⟨hst, hfk⟩
      rw [hfk, hst]; simp [curX]

lemma pathH_toList_diagR {r s : Nat} (hr : 0 < r) (hs : 0 < s)
    {f : Fin (r + s) → Bool} (hf : (prefState (r + s) f).1 = r)
    {k0 : Nat} (_hk1 : 0 < k0) (hk2 : k0 < s) :
    pathH r s (toList f) (r + s + 1 - k0, r + s - k0) =
      ∑ i : Fin (r + 1),
        if prefState (i.val + k0) (pref (r + s) (i.val + k0) (by omega) f) = (i.val, k0, false) ∧
            f ⟨i.val + k0, by omega⟩ = false then 1 else 0 := by
  rw [pathH_toList_eq_sum]
  have hend : (r + s + 1 - k0, r + s - k0) ≠ endPair r s f := by
    intro h; have := Prod.mk.inj h; omega
  rw [ite_f hend, add_zero]
  have hsub :
      (∑ k : Fin (r + s),
        if (r + s + 1 - k0, r + s - k0) = stepPair r s k.val (pref (r + s) (k.val + 1) (by omega) f)
        then 1 else 0) =
      ∑ k ∈ (Finset.univ : Finset (Fin (r + s))).filter (fun k => k0 ≤ k.val ∧ k.val ≤ r + k0),
        if (r + s + 1 - k0, r + s - k0) = stepPair r s k.val (pref (r + s) (k.val + 1) (by omega) f)
        then 1 else 0 := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro k _ hnot
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    apply ite_f
    intro hEq
    have hbd := stepPair_bounds hr hs hf k
    dsimp only at hbd
    have hsumk := prefState_sum k.val (pref (r + s) k.val (by omega) f)
    rw [stepPair_pref_fin] at hEq
    dsimp only at hEq
    cases hfk : f k <;> rw [hfk] at hEq <;> simp only [↓reduceIte, Bool.false_eq_true] at hEq
    · have hp := Prod.mk.inj hEq; omega
    · have hp := Prod.mk.inj hEq; omega
  rw [hsub]
  apply Finset.sum_bij (fun k hk => ⟨k.val - k0, by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; omega⟩)
  · intro _ _; exact Finset.mem_univ _
  · intro k1 hk1' k2 hk2' hEq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1' hk2'
    have := congrArg Fin.val hEq
    dsimp only at this
    apply Fin.ext; omega
  · intro i _
    refine ⟨⟨i.val + k0, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · apply Fin.ext; simp
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hkEq : (k.val - k0) + k0 = k.val := by omega
    have hstEq : prefState ((k.val - k0) + k0) (pref (r + s) ((k.val - k0) + k0) (by omega) f) =
        prefState k.val (pref (r + s) k.val (by omega) f) :=
      prefState_pref_congr (by omega) (by omega) hkEq f
    have hfEq : f ⟨(k.val - k0) + k0, by omega⟩ = f k := by
      congr 1; apply Fin.ext; dsimp only; omega
    rw [hstEq, hfEq]
    have hbd := stepPair_bounds hr hs hf k
    dsimp only at hbd
    have hsumk := prefState_sum k.val (pref (r + s) k.val (by omega) f)
    apply ite_one_zero_eq
    rw [stepPair_pref_fin]
    dsimp only
    constructor
    · intro hEq
      cases hfk : f k
      · rw [hfk] at hEq; simp only [Bool.false_eq_true, ↓reduceIte] at hEq
        have hp := Prod.mk.inj hEq
        cases hisL : (prefState k.val (pref (r + s) k.val (by omega) f)).2.2
        · rw [hisL] at hp; simp only [curX] at hp
          refine ⟨Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) hisL), rfl⟩
        · rw [hisL] at hp; simp only [curX] at hp; omega
      · rw [hfk] at hEq; simp only [↓reduceIte] at hEq
        have hp := Prod.mk.inj hEq; omega
    · rintro ⟨hst, hfk⟩
      rw [hfk, hst]; simp [curX]

lemma sum_validFlow_of_pool {r s N : Nat} (hr : 0 < r) (hs : 0 < s)
    (H : Nat × Nat → Nat) (W : Fin N → List Bool)
    (hWmem : ∀ u, W u ∈ suffPaths r s)
    (hWH : ∀ x y, H (x, y) = ∑ u : Fin N, pathH r s (W u) (x, y)) :
    ValidFlow r s N H
      (fun k j => ∑ u : Fin N, pathFL r s (W u) k j)
      (fun k i => ∑ u : Fin N, pathFR r s (W u) k i) := by
  have hvf : ∀ u : Fin N, ValidFlow r s 1 (pathH r s (W u)) (pathFL r s (W u)) (pathFR r s (W u)) :=
    fun u => path_validFlow r s hr hs (hWmem u)
  have hLI : ∀ t j, leftIn r s H t j = ∑ u : Fin N, leftIn r s (pathH r s (W u)) t j := by
    intro t j; simp only [leftIn]; split_ifs
    · exact hWH 0 0
    · simp
    · exact hWH (r + s + 1 - j) t
  have hLO : ∀ t j, leftOut r s H t j = ∑ u : Fin N, leftOut r s (pathH r s (W u)) t j := by
    intro t j; simp only [leftOut]; split_ifs
    · exact hWH (t + 1) r
    · simp
    · exact hWH (t + 1) (r + s + 1 - j - 1)
  have hRI : ∀ t i, rightIn r s H t i = ∑ u : Fin N, rightIn r s (pathH r s (W u)) t i := by
    intro t i; simp only [rightIn]; split_ifs
    · exact hWH 0 (r + s + 1 - 1)
    · simp
    · exact hWH i (r + s + 1 - t - 1)
  have hRO : ∀ t i, rightOut r s H t i = ∑ u : Fin N, rightOut r s (pathH r s (W u)) t i := by
    intro t i; simp only [rightOut]; split_ifs
    · exact hWH (r + s + 1 - t - 1) r
    · simp
    · exact hWH (r + s + 1 - t - 1) i
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hne
    rw [hWH x y] at hne
    obtain ⟨u, _, hune⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact (hvf u).1 x y hune
  · rw [hWH 0 0, hWH 0 (r + s + 1 - 1), ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (fun u _ => (hvf u).2.1)]
    simp
  · rw [hWH r r, hWH (r + 1) r, ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (fun u _ => (hvf u).2.2.1)]
    simp
  · intro j hj
    exact ⟨Finset.sum_eq_zero (fun u _ => ((hvf u).2.2.2.1 j hj).1),
      Finset.sum_eq_zero (fun u _ => ((hvf u).2.2.2.1 j hj).2)⟩
  · intro i hi
    exact ⟨Finset.sum_eq_zero (fun u _ => ((hvf u).2.2.2.2.1 i hi).1),
      Finset.sum_eq_zero (fun u _ => ((hvf u).2.2.2.2.1 i hi).2)⟩
  · intro t ht j hj
    rw [hLO, hLI, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _; exact (hvf u).2.2.2.2.2.1 t ht j hj
  · intro t ht i hi
    rw [hRO, hRI, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _; exact (hvf u).2.2.2.2.2.2.1 t ht i hi
  · intro k hk1 hk2
    rw [Finset.sum_comm, hWH k k]
    apply Finset.sum_congr rfl
    intro u _; exact (hvf u).2.2.2.2.2.2.2.1 k hk1 hk2
  · intro k hk1 hk2
    rw [Finset.sum_comm, hWH (r + s + 1 - k) (r + s + 1 - k - 1)]
    apply Finset.sum_congr rfl
    intro u _; exact (hvf u).2.2.2.2.2.2.2.2 k hk1 hk2

lemma card_filter_fiber_counts {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (cls : α → β) (want : β → Bool) (target : β → Nat) :
    (Finset.univ.filter (fun g : α → Bool =>
      ∀ b : β, (Finset.univ.filter (fun u : α => cls u = b ∧ g u = want b)).card = target b)).card =
    ∏ b : β, ((Finset.univ.filter (fun u : α => cls u = b)).card).choose (target b) := by
  let S := Fintype.piFinset (fun b : β =>
    (Finset.univ.filter (fun u : α => cls u = b)).powersetCard (target b))
  have hbij :
      (Finset.univ.filter (fun g : α → Bool =>
        ∀ b : β, (Finset.univ.filter (fun u : α => cls u = b ∧ g u = want b)).card = target b)).card =
      S.card := by
    apply Finset.card_bij
      (fun g _ b => Finset.univ.filter (fun u : α => cls u = b ∧ g u = want b))
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      simp only [S, Fintype.mem_piFinset, Finset.mem_powersetCard]
      intro b
      refine ⟨?_, hg b⟩
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact hu.1
    · intro g1 _ g2 _ hEq
      funext u
      have hmem : u ∈ Finset.univ.filter (fun v : α => cls v = cls u ∧ g1 v = want (cls u)) ↔
          u ∈ Finset.univ.filter (fun v : α => cls v = cls u ∧ g2 v = want (cls u)) := by
        rw [congrFun hEq (cls u)]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      cases h1 : g1 u <;> cases h2 : g2 u <;> cases hw : want (cls u) <;>
        simp [h1, h2, hw] at hmem ⊢
    · intro F hF
      simp only [S, Fintype.mem_piFinset, Finset.mem_powersetCard] at hF
      let g : α → Bool := fun u => if u ∈ F (cls u) then want (cls u) else !(want (cls u))
      have hF_eq : ∀ b : β,
          Finset.univ.filter (fun u : α => cls u = b ∧ g u = want b) = F b := by
        intro b
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨rfl, hgu⟩
          dsimp only [g] at hgu
          by_cases hu : u ∈ F (cls u)
          · exact hu
          · rw [ite_f hu] at hgu
            cases hw : want (cls u) <;> simp [hw] at hgu
        · intro hu
          have hcls : cls u = b := by
            have := (hF b).1 hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
            exact this
          refine ⟨hcls, ?_⟩
          dsimp only [g]
          rw [hcls, ite_t hu]
      refine ⟨g, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro b
        rw [hF_eq b]
        exact (hF b).2
      · funext b
        exact hF_eq b
  rw [hbij, Fintype.card_piFinset]
  apply Finset.prod_congr rfl
  intro b _
  exact Finset.card_powersetCard _ _

def GoodPrefix (r s N : Nat) (H : Nat × Nat → Nat) : ∀ d, (Fin N → Fin d → Bool) → Prop
  | 0, _ => True
  | 1, P => (Finset.univ.filter (fun u : Fin N => P u ⟨0, by omega⟩ = true)).card = H (0, 0)
  | d + 2, P =>
      GoodPrefix r s N H (d + 1) (fun u => initFn (P u)) ∧
      (∀ t < r, ∀ j ≤ s, t + 1 + j = d + 1 →
        (Finset.univ.filter (fun u : Fin N =>
          prefState (d + 1) (initFn (P u)) = (t + 1, j, true) ∧ P u ⟨d + 1, by omega⟩ = false)).card =
          leftOut r s H t j) ∧
      (∀ t < s, ∀ i ≤ r, i + t + 1 = d + 1 →
        (Finset.univ.filter (fun u : Fin N =>
          prefState (d + 1) (initFn (P u)) = (i, t + 1, false) ∧ P u ⟨d + 1, by omega⟩ = true)).card =
          rightOut r s H t i)

noncomputable def goodPrefixes (r s N : Nat) (H : Nat × Nat → Nat) (d : Nat) :
    Finset (Fin N → Fin d → Bool) :=
  filterC Finset.univ (GoodPrefix r s N H d)

lemma mem_goodPrefixes {r s N d : Nat} {H : Nat × Nat → Nat} {P : Fin N → Fin d → Bool} :
    P ∈ goodPrefixes r s N H d ↔ GoodPrefix r s N H d P := by
  simp [goodPrefixes, mem_filterC]

lemma goodPrefix_pref {r s N : Nat} {H : Nat × Nat → Nat} :
    ∀ {L k : Nat} (hk : k ≤ L) {W : Fin N → Fin L → Bool},
      GoodPrefix r s N H L W → GoodPrefix r s N H k (fun u => pref L k hk (W u)) := by
  intro L
  induction L with
  | zero =>
      intro k hk W _
      have hk0 : k = 0 := by omega
      subst hk0; trivial
  | succ L ih =>
      intro k hk W hW
      by_cases hEq : k = L + 1
      · subst hEq; exact hW
      · have hle : k ≤ L := by omega
        cases L with
        | zero =>
            have hk0 : k = 0 := by omega
            subst hk0; trivial
        | succ d =>
            exact ih hle hW.1

lemma goodPrefix_leftOut_eq {r s N : Nat} {H : Nat × Nat → Nat}
    {W : Fin N → Fin (r + s) → Bool} (hW : GoodPrefix r s N H (r + s) W)
    {t j k : Nat} (ht : t < r) (hj : j ≤ s) (hk : t + 1 + j = k) (hlt : k < r + s) :
    (Finset.univ.filter (fun u : Fin N =>
      prefState k (pref (r + s) k (by omega) (W u)) = (t + 1, j, true) ∧
        W u ⟨k, hlt⟩ = false)).card = leftOut r s H t j := by
  have hPd := goodPrefix_pref (show t + j + 2 ≤ r + s by omega) hW
  have hex := hPd.2.1 t ht j hj (by omega)
  rw [← hex]
  congr 1; ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hst : prefState k (pref (r + s) k (by omega) (W u)) =
      prefState (t + j + 1) (initFn (pref (r + s) (t + j + 2) (by omega) (W u))) :=
    prefState_pref_congr (by omega) (by omega) (by omega) (W u)
  have hf : W u ⟨k, hlt⟩ = pref (r + s) (t + j + 2) (by omega) (W u) ⟨t + j + 1, by omega⟩ := by
    dsimp only [pref]; congr 1; apply Fin.ext; dsimp only; omega
  rw [hst, hf]

lemma goodPrefix_rightOut_eq {r s N : Nat} {H : Nat × Nat → Nat}
    {W : Fin N → Fin (r + s) → Bool} (hW : GoodPrefix r s N H (r + s) W)
    {t i k : Nat} (ht : t < s) (hi : i ≤ r) (hk : i + t + 1 = k) (hlt : k < r + s) :
    (Finset.univ.filter (fun u : Fin N =>
      prefState k (pref (r + s) k (by omega) (W u)) = (i, t + 1, false) ∧
        W u ⟨k, hlt⟩ = true)).card = rightOut r s H t i := by
  have hPd := goodPrefix_pref (show i + t + 2 ≤ r + s by omega) hW
  have hex := hPd.2.2 t ht i hi (by omega)
  rw [← hex]
  congr 1; ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hst : prefState k (pref (r + s) k (by omega) (W u)) =
      prefState (i + t + 1) (initFn (pref (r + s) (i + t + 2) (by omega) (W u))) :=
    prefState_pref_congr (by omega) (by omega) (by omega) (W u)
  have hf : W u ⟨k, hlt⟩ = pref (r + s) (i + t + 2) (by omega) (W u) ⟨i + t + 1, by omega⟩ := by
    dsimp only [pref]; congr 1; apply Fin.ext; dsimp only; omega
  rw [hst, hf]

lemma goodPrefix_state_counts {r s N : Nat} (hr : 0 < r) (hs : 0 < s)
    {H : Nat × Nat → Nat} {fL fR : Nat → Nat → Nat}
    (hv : ValidFlow r s N H fL fR) :
    ∀ k, 1 ≤ k → k ≤ r + s → ∀ P : Fin N → Fin k → Bool,
      GoodPrefix r s N H k P →
      (∀ u : Fin N, (prefState k (P u)).1 ≤ r ∧ (prefState k (P u)).2.1 ≤ s) ∧
      (∀ t < r, ∀ j ≤ s, t + 1 + j = k →
        (Finset.univ.filter (fun u : Fin N => prefState k (P u) = (t + 1, j, true))).card =
          fL t j + leftIn r s H t j) ∧
      (∀ t < s, ∀ i ≤ r, i + t + 1 = k →
        (Finset.univ.filter (fun u : Fin N => prefState k (P u) = (i, t + 1, false))).card =
          fR t i + rightIn r s H t i) := by
  obtain ⟨_, hstart, _, hfL0, hfR0, hconsL, hconsR, _, _⟩ := hv
  intro k
  induction k with
  | zero => intro h1; omega
  | succ k ih =>
      cases k with
      | zero =>
          intro _ _ P hP
          have hP1 : (Finset.univ.filter (fun u : Fin N => P u ⟨0, by omega⟩ = true)).card = H (0, 0) := hP
          refine ⟨?_, ?_, ?_⟩
          · intro u
            simp only [prefState]
            cases P u ⟨0, by omega⟩ <;> simp <;> omega
          · intro t ht j hj hsum
            have ht0 : t = 0 := by omega
            have hj0 : j = 0 := by omega
            subst ht0; subst hj0
            have hEq : Finset.univ.filter (fun u : Fin N => prefState 1 (P u) = (1, 0, true)) =
                Finset.univ.filter (fun u : Fin N => P u ⟨0, by omega⟩ = true) := by
              ext u
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              dsimp only [prefState]
              cases P u ⟨0, by omega⟩ <;> simp
            rw [hEq, hP1, (hfL0 0 (Nat.zero_le _)).1, zero_add]
            simp [leftIn]
          · intro t ht i hi hsum
            have ht0 : t = 0 := by omega
            have hi0 : i = 0 := by omega
            subst ht0; subst hi0
            have hEq : Finset.univ.filter (fun u : Fin N => prefState 1 (P u) = (0, 1, false)) =
                Finset.univ.filter (fun u : Fin N => ¬ (P u ⟨0, by omega⟩ = true)) := by
              ext u
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              dsimp only [prefState]
              cases P u ⟨0, by omega⟩ <;> simp
            have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
              (p := fun u : Fin N => P u ⟨0, by omega⟩ = true)
            rw [Finset.card_univ, Fintype.card_fin, hP1] at htot
            rw [hEq, (hfR0 0 (Nat.zero_le _)).1]
            simp only [rightIn, ↓reduceIte]
            omega
      | succ d =>
          intro _ hle P hP
          rcases hP with ⟨hP0, hL_exit, hR_exit⟩
          let P0 : Fin N → Fin (d + 1) → Bool := fun u => initFn (P u)
          obtain ⟨hbd0, hcntL0, hcntR0⟩ := ih (by omega) (by omega) P0 hP0
          have hL_stay : ∀ t < r, ∀ j ≤ s, t + 1 + j = d + 1 →
              (Finset.univ.filter (fun u : Fin N =>
                prefState (d + 1) (P0 u) = (t + 1, j, true) ∧ P u ⟨d + 1, by omega⟩ = true)).card =
                fL (t + 1) j := by
            intro t ht j hj hsum
            let A := Finset.univ.filter (fun u : Fin N => prefState (d + 1) (P0 u) = (t + 1, j, true))
            have htot := Finset.card_filter_add_card_filter_not (s := A)
              (p := fun u : Fin N => P u ⟨d + 1, by omega⟩ = true)
            have hA : A.card = fL t j + leftIn r s H t j := hcntL0 t ht j hj hsum
            have h1 : A.filter (fun u => P u ⟨d + 1, by omega⟩ = true) =
                Finset.univ.filter (fun u =>
                  prefState (d + 1) (P0 u) = (t + 1, j, true) ∧ P u ⟨d + 1, by omega⟩ = true) := by
              ext u; simp [A, Finset.mem_filter]
            have h2 : A.filter (fun u => ¬ (P u ⟨d + 1, by omega⟩ = true)) =
                Finset.univ.filter (fun u =>
                  prefState (d + 1) (P0 u) = (t + 1, j, true) ∧ P u ⟨d + 1, by omega⟩ = false) := by
              ext u; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
              cases P u ⟨d + 1, by omega⟩ <;> simp
            rw [h1, h2, hA, hL_exit t ht j hj hsum] at htot
            have hc := hconsL t ht j hj
            omega
          have hR_stay : ∀ t < s, ∀ i ≤ r, i + t + 1 = d + 1 →
              (Finset.univ.filter (fun u : Fin N =>
                prefState (d + 1) (P0 u) = (i, t + 1, false) ∧ P u ⟨d + 1, by omega⟩ = false)).card =
                fR (t + 1) i := by
            intro t ht i hi hsum
            let A := Finset.univ.filter (fun u : Fin N => prefState (d + 1) (P0 u) = (i, t + 1, false))
            have htot := Finset.card_filter_add_card_filter_not (s := A)
              (p := fun u : Fin N => P u ⟨d + 1, by omega⟩ = true)
            have hA : A.card = fR t i + rightIn r s H t i := hcntR0 t ht i hi hsum
            have h1 : A.filter (fun u => P u ⟨d + 1, by omega⟩ = true) =
                Finset.univ.filter (fun u =>
                  prefState (d + 1) (P0 u) = (i, t + 1, false) ∧ P u ⟨d + 1, by omega⟩ = true) := by
              ext u; simp [A, Finset.mem_filter]
            have h2 : A.filter (fun u => ¬ (P u ⟨d + 1, by omega⟩ = true)) =
                Finset.univ.filter (fun u =>
                  prefState (d + 1) (P0 u) = (i, t + 1, false) ∧ P u ⟨d + 1, by omega⟩ = false) := by
              ext u; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
              cases P u ⟨d + 1, by omega⟩ <;> simp
            rw [h1, h2, hA, hR_exit t ht i hi hsum] at htot
            have hc := hconsR t ht i hi
            omega
          refine ⟨?_, ?_, ?_⟩
          · intro u
            have hbu := hbd0 u
            have hsumu := prefState_sum (d + 1) (P0 u)
            have hposu := prefState_pos (Nat.succ_pos d) (P0 u)
            simp only [prefState]
            change (if P u ⟨d + 1, by omega⟩ then ((prefState (d + 1) (P0 u)).1 + 1, (prefState (d + 1) (P0 u)).2.1, true)
              else ((prefState (d + 1) (P0 u)).1, (prefState (d + 1) (P0 u)).2.1 + 1, false)).1 ≤ r ∧
              (if P u ⟨d + 1, by omega⟩ then ((prefState (d + 1) (P0 u)).1 + 1, (prefState (d + 1) (P0 u)).2.1, true)
              else ((prefState (d + 1) (P0 u)).1, (prefState (d + 1) (P0 u)).2.1 + 1, false)).2.1 ≤ s
            cases hst_isL : (prefState (d + 1) (P0 u)).2.2 with
            | true =>
                have hi1 : 0 < (prefState (d + 1) (P0 u)).1 := hposu.1 hst_isL
                have hstEq : prefState (d + 1) (P0 u) =
                    ((prefState (d + 1) (P0 u)).1 - 1 + 1, (prefState (d + 1) (P0 u)).2.1, true) :=
                  Prod.ext (by dsimp only; omega) (Prod.ext rfl hst_isL)
                cases hbu' : P u ⟨d + 1, by omega⟩ with
                | true =>
                    simp only [↓reduceIte]
                    have hpos : 0 < fL ((prefState (d + 1) (P0 u)).1 - 1 + 1) (prefState (d + 1) (P0 u)).2.1 := by
                      rw [← hL_stay ((prefState (d + 1) (P0 u)).1 - 1) (by omega)
                        (prefState (d + 1) (P0 u)).2.1 hbu.2 (by omega)]
                      exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hstEq, hbu'⟩⟩
                    have hne : (prefState (d + 1) (P0 u)).1 ≠ r := by
                      intro hrEq
                      have := (hfL0 (prefState (d + 1) (P0 u)).2.1 hbu.2).2
                      rw [show (prefState (d + 1) (P0 u)).1 - 1 + 1 = r by omega] at hpos
                      omega
                    omega
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    have hpos : 0 < leftOut r s H ((prefState (d + 1) (P0 u)).1 - 1) (prefState (d + 1) (P0 u)).2.1 := by
                      rw [← hL_exit ((prefState (d + 1) (P0 u)).1 - 1) (by omega)
                        (prefState (d + 1) (P0 u)).2.1 hbu.2 (by omega)]
                      exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hstEq, hbu'⟩⟩
                    have hne : (prefState (d + 1) (P0 u)).2.1 ≠ s := by
                      intro hsEq
                      rw [hsEq] at hpos
                      simp only [leftOut, ↓reduceIte] at hpos
                      rw [ite_f (show (prefState (d + 1) (P0 u)).1 - 1 + 1 ≠ r by omega)] at hpos
                      omega
                    omega
            | false =>
                have hj1 : 0 < (prefState (d + 1) (P0 u)).2.1 := hposu.2 hst_isL
                have hstEq : prefState (d + 1) (P0 u) =
                    ((prefState (d + 1) (P0 u)).1, (prefState (d + 1) (P0 u)).2.1 - 1 + 1, false) :=
                  Prod.ext rfl (Prod.ext (by dsimp only; omega) hst_isL)
                cases hbu' : P u ⟨d + 1, by omega⟩ with
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    have hpos : 0 < fR ((prefState (d + 1) (P0 u)).2.1 - 1 + 1) (prefState (d + 1) (P0 u)).1 := by
                      rw [← hR_stay ((prefState (d + 1) (P0 u)).2.1 - 1) (by omega)
                        (prefState (d + 1) (P0 u)).1 hbu.1 (by omega)]
                      exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hstEq, hbu'⟩⟩
                    have hne : (prefState (d + 1) (P0 u)).2.1 ≠ s := by
                      intro hsEq
                      have := (hfR0 (prefState (d + 1) (P0 u)).1 hbu.1).2
                      rw [show (prefState (d + 1) (P0 u)).2.1 - 1 + 1 = s by omega] at hpos
                      omega
                    omega
                | true =>
                    simp only [↓reduceIte]
                    have hpos : 0 < rightOut r s H ((prefState (d + 1) (P0 u)).2.1 - 1) (prefState (d + 1) (P0 u)).1 := by
                      rw [← hR_exit ((prefState (d + 1) (P0 u)).2.1 - 1) (by omega)
                        (prefState (d + 1) (P0 u)).1 hbu.1 (by omega)]
                      exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hstEq, hbu'⟩⟩
                    have hne : (prefState (d + 1) (P0 u)).1 ≠ r := by
                      intro hrEq
                      rw [hrEq] at hpos
                      simp only [rightOut, ↓reduceIte] at hpos
                      rw [ite_f (show (prefState (d + 1) (P0 u)).2.1 - 1 + 1 ≠ s by omega)] at hpos
                      omega
                    omega
          · intro t ht j hj hsum
            let S1 := Finset.univ.filter (fun u : Fin N =>
              prefState (d + 1) (P0 u) = (t, j, true) ∧ P u ⟨d + 1, by omega⟩ = true)
            let S2 := Finset.univ.filter (fun u : Fin N =>
              prefState (d + 1) (P0 u) = (t, j, false) ∧ P u ⟨d + 1, by omega⟩ = true)
            have hunion :
                Finset.univ.filter (fun u : Fin N => prefState (d + 2) (P u) = (t + 1, j, true)) =
                S1 ∪ S2 := by
              ext u
              simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              have hstep : prefState (d + 2) (P u) =
                  if P u ⟨d + 1, by omega⟩ then ((prefState (d + 1) (P0 u)).1 + 1, (prefState (d + 1) (P0 u)).2.1, true)
                  else ((prefState (d + 1) (P0 u)).1, (prefState (d + 1) (P0 u)).2.1 + 1, false) := rfl
              rw [hstep]
              cases P u ⟨d + 1, by omega⟩
              · simp
              · simp only [↓reduceIte, Prod.mk.injEq, Nat.add_right_cancel_iff, and_true]
                cases hisL : (prefState (d + 1) (P0 u)).2.2 <;>
                  simp [Prod.ext_iff, hisL]
            have hdisj : Disjoint S1 S2 := by
              rw [Finset.disjoint_left]
              intro u h1 h2
              simp only [S1, S2, Finset.mem_filter] at h1 h2
              rw [h1.2.1] at h2
              simp at h2
            have hS1 : S1.card = fL t j := by
              by_cases ht0 : t = 0
              · subst ht0
                rw [(hfL0 j hj).1, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
                intro u hu
                simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hu
                have hpos := (prefState_pos (Nat.succ_pos d) (P0 u)).1
                rw [hu.1] at hpos
                have := hpos rfl
                dsimp only at this; omega
              · have h := hL_stay (t - 1) (by omega) j hj (by omega)
                rw [show t - 1 + 1 = t by omega] at h
                exact h
            have hS2 : S2.card = leftIn r s H t j := by
              by_cases hj0 : j = 0
              · subst hj0
                have h0 : S2.card = 0 := by
                  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
                  intro u hu
                  simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hu
                  have hpos := (prefState_pos (Nat.succ_pos d) (P0 u)).2
                  rw [hu.1] at hpos
                  have := hpos rfl
                  dsimp only at this; omega
                rw [h0]; simp [leftIn, show t ≠ 0 by omega]
              · have h := hR_exit (j - 1) (by omega) t (by omega) (by omega)
                rw [show j - 1 + 1 = j by omega] at h
                rw [h]
                simp only [rightOut, leftIn, hj0, show t ≠ r by omega, ↓reduceIte,
                  show r + s + 1 - (j - 1) - 1 = r + s + 1 - j by omega]
            rw [hunion, Finset.card_union_of_disjoint hdisj, hS1, hS2]
          · intro t ht i hi hsum
            let S1 := Finset.univ.filter (fun u : Fin N =>
              prefState (d + 1) (P0 u) = (i, t, false) ∧ P u ⟨d + 1, by omega⟩ = false)
            let S2 := Finset.univ.filter (fun u : Fin N =>
              prefState (d + 1) (P0 u) = (i, t, true) ∧ P u ⟨d + 1, by omega⟩ = false)
            have hunion :
                Finset.univ.filter (fun u : Fin N => prefState (d + 2) (P u) = (i, t + 1, false)) =
                S1 ∪ S2 := by
              ext u
              simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              have hstep : prefState (d + 2) (P u) =
                  if P u ⟨d + 1, by omega⟩ then ((prefState (d + 1) (P0 u)).1 + 1, (prefState (d + 1) (P0 u)).2.1, true)
                  else ((prefState (d + 1) (P0 u)).1, (prefState (d + 1) (P0 u)).2.1 + 1, false) := rfl
              rw [hstep]
              cases P u ⟨d + 1, by omega⟩
              · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, Nat.add_right_cancel_iff, and_true]
                cases hisL : (prefState (d + 1) (P0 u)).2.2 <;>
                  simp [Prod.ext_iff, hisL]
              · simp
            have hdisj : Disjoint S1 S2 := by
              rw [Finset.disjoint_left]
              intro u h1 h2
              simp only [S1, S2, Finset.mem_filter] at h1 h2
              rw [h1.2.1] at h2
              simp at h2
            have hS1 : S1.card = fR t i := by
              by_cases ht0 : t = 0
              · subst ht0
                rw [(hfR0 i hi).1, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
                intro u hu
                simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hu
                have hpos := (prefState_pos (Nat.succ_pos d) (P0 u)).2
                rw [hu.1] at hpos
                have := hpos rfl
                dsimp only at this; omega
              · have h := hR_stay (t - 1) (by omega) i hi (by omega)
                rw [show t - 1 + 1 = t by omega] at h
                exact h
            have hS2 : S2.card = rightIn r s H t i := by
              by_cases hi0 : i = 0
              · subst hi0
                have h0 : S2.card = 0 := by
                  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
                  intro u hu
                  simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hu
                  have hpos := (prefState_pos (Nat.succ_pos d) (P0 u)).1
                  rw [hu.1] at hpos
                  have := hpos rfl
                  dsimp only at this; omega
                rw [h0]; simp [rightIn, show t ≠ 0 by omega]
              · have h := hL_exit (i - 1) (by omega) t (by omega) (by omega)
                rw [show i - 1 + 1 = i by omega] at h
                rw [h]
                simp only [leftOut, rightIn, hi0, show t ≠ s by omega, ↓reduceIte,
                  show i - 1 + 1 = i by omega]
            rw [hunion, Finset.card_union_of_disjoint hdisj, hS1, hS2]

lemma goodPrefix_iff_realizes {r s N : Nat} (hr : 0 < r) (hs : 0 < s)
    {H : Nat × Nat → Nat} {fL fR : Nat → Nat → Nat}
    (hv : ValidFlow r s N H fL fR) (W : Fin N → Fin (r + s) → Bool) :
    GoodPrefix r s N H (r + s) W ↔
      (∀ u, toList (W u) ∈ suffPaths r s) ∧
      (∀ x y, H (x, y) = ∑ u : Fin N, pathH r s (toList (W u)) (x, y)) := by
  have ⟨hall, hstart, hend, hfL0, hfR0, hconsL, hconsR, hdiagL, hdiagR⟩ := hv
  constructor
  · intro hW
    obtain ⟨hbd, hcntL, hcntR⟩ := goodPrefix_state_counts hr hs hv (r + s) (by omega) le_rfl W hW
    have hW1 : ∀ u, (prefState (r + s) (W u)).1 = r := by
      intro u
      have h1 := hbd u
      have h2 := prefState_sum (r + s) (W u)
      omega
    have hmem : ∀ u, toList (W u) ∈ suffPaths r s :=
      fun u => (toList_mem_suffPaths_iff (W u)).mpr (hW1 u)
    refine ⟨hmem, ?_⟩
    intro x y
    by_cases ha : allowed r s x y
    · rcases ha with ⟨rfl, rfl | rfl⟩ | ⟨hx1, hx2, hxy | ⟨hy1, hy2⟩⟩ | ⟨hx1, hx2, hy1 | hy2⟩
      · have hP1 := goodPrefix_pref (show 1 ≤ r + s by omega) hW
        have hsum : (∑ u : Fin N, pathH r s (toList (W u)) (0, 0)) =
            (Finset.univ.filter (fun u : Fin N => W u ⟨0, by omega⟩ = true)).card := by
          rw [Finset.card_filter]
          apply Finset.sum_congr rfl
          intro u _; exact pathH_toList_zero_zero hr hs (hW1 u)
        rw [hsum]
        exact hP1.symm
      · have hP1 := goodPrefix_pref (show 1 ≤ r + s by omega) hW
        have hsum : (∑ u : Fin N, pathH r s (toList (W u)) (0, r + s + 1 - 1)) =
            (Finset.univ.filter (fun u : Fin N => ¬ (W u ⟨0, by omega⟩ = true))).card := by
          rw [show r + s + 1 - 1 = r + s by omega, Finset.card_filter]
          apply Finset.sum_congr rfl
          intro u _
          rw [pathH_toList_zero_end hr hs (hW1 u)]
          cases W u ⟨0, by omega⟩ <;> simp
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
          (p := fun u : Fin N => W u ⟨0, by omega⟩ = true)
        rw [Finset.card_univ, Fintype.card_fin] at htot
        have hP1' : (Finset.univ.filter (fun u : Fin N => W u ⟨0, by omega⟩ = true)).card = H (0, 0) := hP1
        rw [hsum]
        omega
      · subst y
        by_cases hxr : x = r
        · subst x
          have hsum : (∑ u : Fin N, pathH r s (toList (W u)) (r, r)) =
              (Finset.univ.filter (fun u : Fin N => prefState (r + s) (W u) = (r, s, true))).card := by
            rw [Finset.card_filter]
            apply Finset.sum_congr rfl
            intro u _
            rw [pathH_toList_end_L hr hs (hW1 u)]
            have hsu := prefState_sum (r + s) (W u)
            have h1u := hW1 u
            apply ite_one_zero_eq
            constructor
            · intro h; exact Prod.ext h1u (Prod.ext (by dsimp only; omega) h)
            · intro h; rw [h]
          have hc := hcntL (r - 1) (by omega) s le_rfl (by omega)
          rw [show r - 1 + 1 = r by omega] at hc
          have hcons := hconsL (r - 1) (by omega) s le_rfl
          have hr1 : r - 1 + 1 = r := by omega
          rw [hr1, (hfL0 s le_rfl).2, zero_add] at hcons
          dsimp only [leftOut] at hcons
          rw [ite_t rfl, ite_t hr1, hr1] at hcons
          rw [hsum, hc, ← hcons]
        · have hsum : (∑ u : Fin N, pathH r s (toList (W u)) (x, x)) =
              ∑ j : Fin (s + 1),
                (Finset.univ.filter (fun u : Fin N =>
                  prefState (x + j.val) (pref (r + s) (x + j.val) (by omega) (W u)) = (x, j.val, true) ∧
                    W u ⟨x + j.val, by omega⟩ = true)).card := by
            have h1 : (∑ u : Fin N, pathH r s (toList (W u)) (x, x)) =
                ∑ u : Fin N, ∑ j : Fin (s + 1),
                  if prefState (x + j.val) (pref (r + s) (x + j.val) (by omega) (W u)) = (x, j.val, true) ∧
                      W u ⟨x + j.val, by omega⟩ = true then 1 else 0 := by
              apply Finset.sum_congr rfl
              intro u _; exact pathH_toList_diagL hr hs (hW1 u) hx1 (by omega)
            rw [h1, Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro j _; rw [Finset.card_filter]
          rw [hsum, ← hdiagL x hx1 (by omega)]
          symm
          apply Finset.sum_bij (fun (j : Fin (s + 1)) _ => j.val)
          · intro j _; exact Finset.mem_range.mpr j.isLt
          · intro j1 _ j2 _ hEq; exact Fin.ext hEq
          · intro j hj; exact ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩
          · intro j _
            have hcnt := (goodPrefix_state_counts hr hs hv (x + j.val) (by omega) (by omega)
              (fun u => pref (r + s) (x + j.val) (by omega) (W u))
              (goodPrefix_pref (by omega) hW)).2.1 (x - 1) (by omega) j.val (by omega) (by omega)
            have hex' := goodPrefix_leftOut_eq hW (t := x - 1) (j := j.val) (k := x + j.val)
              (by omega) (by omega) (by omega) (by omega)
            rw [show x - 1 + 1 = x by omega] at hcnt hex'
            let A := Finset.univ.filter (fun u : Fin N =>
              prefState (x + j.val) (pref (r + s) (x + j.val) (by omega) (W u)) = (x, j.val, true))
            have htot := Finset.card_filter_add_card_filter_not (s := A)
              (p := fun u : Fin N => W u ⟨x + j.val, by omega⟩ = true)
            have hf1 : A.filter (fun u => W u ⟨x + j.val, by omega⟩ = true) =
                Finset.univ.filter (fun u =>
                  prefState (x + j.val) (pref (r + s) (x + j.val) (by omega) (W u)) = (x, j.val, true) ∧
                    W u ⟨x + j.val, by omega⟩ = true) := by
              ext u; simp [A, Finset.mem_filter]
            have hf2 : A.filter (fun u => ¬ (W u ⟨x + j.val, by omega⟩ = true)) =
                Finset.univ.filter (fun u =>
                  prefState (x + j.val) (pref (r + s) (x + j.val) (by omega) (W u)) = (x, j.val, true) ∧
                    W u ⟨x + j.val, by omega⟩ = false) := by
              ext u; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
              cases W u ⟨x + j.val, by omega⟩ <;> simp
            rw [hf1, hf2, hcnt, hex'] at htot
            have hcons := hconsL (x - 1) (by omega) j.val (by omega)
            rw [show x - 1 + 1 = x by omega] at hcons
            omega
      · let t := x - 1
        let j := r + s - y
        have hsum : (∑ u : Fin N, pathH r s (toList (W u)) (x, y)) =
            (Finset.univ.filter (fun u : Fin N =>
              prefState (t + 1 + j) (pref (r + s) (t + 1 + j) (by omega) (W u)) = (t + 1, j, true) ∧
                W u ⟨t + 1 + j, by omega⟩ = false)).card := by
          rw [Finset.card_filter]
          apply Finset.sum_congr rfl
          intro u _
          have hxy : (x, y) = (t + 1, r + s - j) := Prod.ext (by omega) (by omega)
          rw [hxy]
          exact pathH_toList_leftOut hr hs (hW1 u) (by omega) (by omega)
        have hex' := goodPrefix_leftOut_eq hW (t := t) (j := j) (k := t + 1 + j)
          (by omega) (by omega) rfl (by omega)
        rw [hsum, hex']
        simp only [leftOut, show j ≠ s by omega, ↓reduceIte,
          show t + 1 = x by omega, show r + s + 1 - j - 1 = y by omega]
      · by_cases hyr : y = r
        · have hx : x = r + 1 := by omega
          rw [hx, hyr]
          have hsum : (∑ u : Fin N, pathH r s (toList (W u)) (r + 1, r)) =
              (Finset.univ.filter (fun u : Fin N => prefState (r + s) (W u) = (r, s, false))).card := by
            rw [Finset.card_filter]
            apply Finset.sum_congr rfl
            intro u _
            rw [pathH_toList_end_R hr hs (hW1 u)]
            have hsu := prefState_sum (r + s) (W u)
            have h1u := hW1 u
            apply ite_one_zero_eq
            constructor
            · intro h; exact Prod.ext h1u (Prod.ext (by dsimp only; omega) h)
            · intro h; rw [h]
          have hc := hcntR (s - 1) (by omega) r le_rfl (by omega)
          rw [show s - 1 + 1 = s by omega] at hc
          have hcons := hconsR (s - 1) (by omega) r le_rfl
          have hs1 : s - 1 + 1 = s := by omega
          have hrs1 : r + s + 1 - (s - 1) - 1 = r + 1 := by omega
          rw [hs1, (hfR0 r le_rfl).2, zero_add] at hcons
          dsimp only [rightOut] at hcons
          rw [ite_t rfl, ite_t hs1, hrs1] at hcons
          rw [hsum, hc, ← hcons]
        · let k0 := r + s + 1 - x
          have hsum : (∑ u : Fin N, pathH r s (toList (W u)) (x, y)) =
              ∑ i : Fin (r + 1),
                (Finset.univ.filter (fun u : Fin N =>
                  prefState (i.val + k0) (pref (r + s) (i.val + k0) (by omega) (W u)) = (i.val, k0, false) ∧
                    W u ⟨i.val + k0, by omega⟩ = false)).card := by
            have h1 : (∑ u : Fin N, pathH r s (toList (W u)) (x, y)) =
                ∑ u : Fin N, ∑ i : Fin (r + 1),
                  if prefState (i.val + k0) (pref (r + s) (i.val + k0) (by omega) (W u)) = (i.val, k0, false) ∧
                      W u ⟨i.val + k0, by omega⟩ = false then 1 else 0 := by
              apply Finset.sum_congr rfl
              intro u _
              have hxy : (x, y) = (r + s + 1 - k0, r + s - k0) := Prod.ext (by omega) (by omega)
              rw [hxy]
              exact pathH_toList_diagR hr hs (hW1 u) (by omega) (by omega)
            rw [h1, Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro i _; rw [Finset.card_filter]
          have hd := hdiagR k0 (by omega) (by omega)
          rw [show r + s + 1 - k0 = x by omega, show x - 1 = y by omega] at hd
          rw [hsum, ← hd]
          symm
          apply Finset.sum_bij (fun (i : Fin (r + 1)) _ => i.val)
          · intro i _; exact Finset.mem_range.mpr i.isLt
          · intro i1 _ i2 _ hEq; exact Fin.ext hEq
          · intro i hi; exact ⟨⟨i, Finset.mem_range.mp hi⟩, Finset.mem_univ _, rfl⟩
          · intro i _
            have hcnt := (goodPrefix_state_counts hr hs hv (i.val + k0) (by omega) (by omega)
              (fun u => pref (r + s) (i.val + k0) (by omega) (W u))
              (goodPrefix_pref (by omega) hW)).2.2 (k0 - 1) (by omega) i.val (by omega) (by omega)
            have hex' := goodPrefix_rightOut_eq hW (t := k0 - 1) (i := i.val) (k := i.val + k0)
              (by omega) (by omega) (by omega) (by omega)
            rw [show k0 - 1 + 1 = k0 by omega] at hcnt hex'
            let A := Finset.univ.filter (fun u : Fin N =>
              prefState (i.val + k0) (pref (r + s) (i.val + k0) (by omega) (W u)) = (i.val, k0, false))
            have htot := Finset.card_filter_add_card_filter_not (s := A)
              (p := fun u : Fin N => W u ⟨i.val + k0, by omega⟩ = true)
            have hf1 : A.filter (fun u => W u ⟨i.val + k0, by omega⟩ = true) =
                Finset.univ.filter (fun u =>
                  prefState (i.val + k0) (pref (r + s) (i.val + k0) (by omega) (W u)) = (i.val, k0, false) ∧
                    W u ⟨i.val + k0, by omega⟩ = true) := by
              ext u; simp [A, Finset.mem_filter]
            have hf2 : A.filter (fun u => ¬ (W u ⟨i.val + k0, by omega⟩ = true)) =
                Finset.univ.filter (fun u =>
                  prefState (i.val + k0) (pref (r + s) (i.val + k0) (by omega) (W u)) = (i.val, k0, false) ∧
                    W u ⟨i.val + k0, by omega⟩ = false) := by
              ext u; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
              cases W u ⟨i.val + k0, by omega⟩ <;> simp
            rw [hf1, hf2, hcnt, hex'] at htot
            have hcons := hconsR (k0 - 1) (by omega) i.val (by omega)
            rw [show k0 - 1 + 1 = k0 by omega] at hcons
            omega
      · let t := r + s - x
        let i := y
        have hsum : (∑ u : Fin N, pathH r s (toList (W u)) (x, y)) =
            (Finset.univ.filter (fun u : Fin N =>
              prefState (i + t + 1) (pref (r + s) (i + t + 1) (by omega) (W u)) = (i, t + 1, false) ∧
                W u ⟨i + t + 1, by omega⟩ = true)).card := by
          rw [Finset.card_filter]
          apply Finset.sum_congr rfl
          intro u _
          have hxy : (x, y) = (r + s - t, i) := Prod.ext (by omega) rfl
          rw [hxy]
          exact pathH_toList_rightOut hr hs (hW1 u) (by omega) (by omega)
        have hex' := goodPrefix_rightOut_eq hW (t := t) (i := i) (k := i + t + 1)
          (by omega) (by omega) rfl (by omega)
        rw [hsum, hex']
        simp only [rightOut, show i ≠ r by omega, ↓reduceIte,
          show r + s + 1 - t - 1 = x by omega]
        rfl
    · have hH0 : H (x, y) = 0 := by
        by_contra hne; exact ha (hall x y hne)
      rw [hH0]
      symm
      apply Finset.sum_eq_zero
      intro u _
      by_contra hne
      have hw0 : toList (W u) ∈ suffPaths (r - 0) (s - 0) := by simpa using hmem u
      exact ha (pathH_aux_allowed r s hr hs (toList (W u)) 0 0 true
        (Nat.zero_le _) (Nat.zero_le _) hw0 (fun _ _ => rfl) (by simp) x y hne)
  · rintro ⟨hWmem, hWH⟩
    have hW1 : ∀ u, (prefState (r + s) (W u)).1 = r :=
      fun u => (toList_mem_suffPaths_iff (W u)).mp (hWmem u)
    have hgen : ∀ k (hk : k ≤ r + s),
        GoodPrefix r s N H k (fun u => pref (r + s) k hk (W u)) := by
      intro k
      induction k with
      | zero => intro _; trivial
      | succ k ih =>
          cases k with
          | zero =>
              intro hk1
              change (Finset.univ.filter (fun u : Fin N =>
                pref (r + s) 1 hk1 (W u) ⟨0, by omega⟩ = true)).card = H (0, 0)
              rw [hWH 0 0, Finset.card_filter]
              apply Finset.sum_congr rfl
              intro u _
              exact (pathH_toList_zero_zero hr hs (hW1 u)).symm
          | succ d =>
              intro hle
              refine ⟨ih (by omega), ?_, ?_⟩
              · intro t ht j hj hsum
                by_cases hjs : j = s
                · subst j
                  simp only [leftOut, ↓reduceIte]
                  rw [ite_f (show t + 1 ≠ r by omega)]
                  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
                  intro u hu
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
                  have hbd := stepPair_bounds hr hs (hW1 u) ⟨d + 1, by omega⟩
                  dsimp only at hbd
                  have hinit : initFn (pref (r + s) (d + 2) hle (W u)) =
                      pref (r + s) (d + 1) (by omega) (W u) := rfl
                  rw [hinit] at hu
                  have hlt := hbd.2.2.2 hu.2
                  rw [hu.1] at hlt
                  dsimp only at hlt; omega
                · simp only [leftOut, hjs, ↓reduceIte]
                  rw [show r + s + 1 - j - 1 = r + s - j by omega, hWH (t + 1) (r + s - j),
                    Finset.card_filter]
                  apply Finset.sum_congr rfl
                  intro u _
                  have hEq : t + 1 + j = d + 1 := hsum
                  have h1 := pathH_toList_leftOut hr hs (hW1 u) ht (by omega : j < s)
                  rw [h1]
                  have hst : prefState (d + 1) (initFn (pref (r + s) (d + 2) hle (W u))) =
                      prefState (t + 1 + j) (pref (r + s) (t + 1 + j) (by omega) (W u)) :=
                    prefState_pref_congr (by omega) (by omega) hEq.symm (W u)
                  have hf : pref (r + s) (d + 2) hle (W u) ⟨d + 1, by omega⟩ =
                      W u ⟨t + 1 + j, by omega⟩ := by
                    dsimp only [pref]; congr 1; apply Fin.ext; dsimp only; omega
                  rw [hst, hf]
              · intro t ht i hi hsum
                by_cases hir : i = r
                · subst i
                  simp only [rightOut, ↓reduceIte]
                  rw [ite_f (show t + 1 ≠ s by omega)]
                  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
                  intro u hu
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
                  have hbd := stepPair_bounds hr hs (hW1 u) ⟨d + 1, by omega⟩
                  dsimp only at hbd
                  have hinit : initFn (pref (r + s) (d + 2) hle (W u)) =
                      pref (r + s) (d + 1) (by omega) (W u) := rfl
                  rw [hinit] at hu
                  have hlt := hbd.2.2.1 hu.2
                  rw [hu.1] at hlt
                  dsimp only at hlt; omega
                · simp only [rightOut, hir, ↓reduceIte]
                  rw [show r + s + 1 - t - 1 = r + s - t by omega, hWH (r + s - t) i,
                    Finset.card_filter]
                  apply Finset.sum_congr rfl
                  intro u _
                  have hEq : i + t + 1 = d + 1 := hsum
                  have h1 := pathH_toList_rightOut hr hs (hW1 u) ht (by omega : i < r)
                  rw [h1]
                  have hst : prefState (d + 1) (initFn (pref (r + s) (d + 2) hle (W u))) =
                      prefState (i + t + 1) (pref (r + s) (i + t + 1) (by omega) (W u)) :=
                    prefState_pref_congr (by omega) (by omega) hEq.symm (W u)
                  have hf : pref (r + s) (d + 2) hle (W u) ⟨d + 1, by omega⟩ =
                      W u ⟨i + t + 1, by omega⟩ := by
                    dsimp only [pref]; congr 1; apply Fin.ext; dsimp only; omega
                  rw [hst, hf]
    exact hgen (r + s) le_rfl

def layerFactor (r s : Nat) (H : Nat × Nat → Nat) (fL fR : Nat → Nat → Nat) (d : Nat) : Nat :=
  (∏ p ∈ (Finset.range r ×ˢ Finset.range (s + 1)).filter (fun p => p.1 + 1 + p.2 = d),
    (fL p.1 p.2 + leftIn r s H p.1 p.2).choose (leftOut r s H p.1 p.2)) *
  (∏ p ∈ (Finset.range s ×ˢ Finset.range (r + 1)).filter (fun p => p.2 + p.1 + 1 = d),
    (fR p.1 p.2 + rightIn r s H p.1 p.2).choose (rightOut r s H p.1 p.2))

lemma card_goodPrefixes_one (r s N : Nat) (H : Nat × Nat → Nat) :
    (goodPrefixes r s N H 1).card = N.choose (H (0, 0)) := by
  have hbij :
      (goodPrefixes r s N H 1).card =
      (Finset.univ.filter (fun g : Fin N → Bool =>
        ∀ _b : Unit, (Finset.univ.filter (fun u : Fin N => () = () ∧ g u = true)).card = H (0, 0))).card := by
    apply Finset.card_bij (fun P _ u => P u ⟨0, by omega⟩)
    · intro P hP
      rw [mem_goodPrefixes] at hP
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro _
      exact hP
    · intro P1 _ P2 _ hEq
      funext u k
      have hk : k = ⟨0, by omega⟩ := Fin.ext (by omega)
      rw [hk]
      exact congrFun hEq u
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      refine ⟨fun u _ => g u, ?_, rfl⟩
      rw [mem_goodPrefixes]
      exact hg ()
  rw [hbij, card_filter_fiber_counts (fun _ : Fin N => ()) (fun _ => true) (fun _ => H (0, 0))]
  simp

lemma card_goodPrefixes_step {r s N : Nat} (hr : 0 < r) (hs : 0 < s)
    {H : Nat × Nat → Nat} {fL fR : Nat → Nat → Nat}
    (hv : ValidFlow r s N H fL fR) {d : Nat} (hd : d + 2 ≤ r + s) :
    (goodPrefixes r s N H (d + 2)).card =
      (goodPrefixes r s N H (d + 1)).card * layerFactor r s H fL fR (d + 1) := by
  have hmaps : ∀ P ∈ goodPrefixes r s N H (d + 2),
      (fun u => initFn (P u)) ∈ goodPrefixes r s N H (d + 1) := by
    intro P hP
    rw [mem_goodPrefixes] at hP ⊢
    exact hP.1
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfiber : ∀ P0 ∈ goodPrefixes r s N H (d + 1),
      ((goodPrefixes r s N H (d + 2)).filter (fun P => (fun u => initFn (P u)) = P0)).card =
        layerFactor r s H fL fR (d + 1) := by
    intro P0 hP0
    rw [mem_goodPrefixes] at hP0
    obtain ⟨hbd0, hcntL0, hcntR0⟩ := goodPrefix_state_counts hr hs hv (d + 1) (by omega) (by omega) P0 hP0
    let β := Fin (r + 1) × Fin (s + 1) × Bool
    let cls : Fin N → β := fun u =>
      (⟨(prefState (d + 1) (P0 u)).1, by have := (hbd0 u).1; omega⟩,
       ⟨(prefState (d + 1) (P0 u)).2.1, by have := (hbd0 u).2; omega⟩,
       (prefState (d + 1) (P0 u)).2.2)
    let want : β → Bool := fun b => !b.2.2
    let target : β → Nat := fun b =>
      if b.2.2 = true then
        (if 0 < b.1.val ∧ b.1.val + b.2.1.val = d + 1 then leftOut r s H (b.1.val - 1) b.2.1.val else 0)
      else
        (if 0 < b.2.1.val ∧ b.1.val + b.2.1.val = d + 1 then rightOut r s H (b.2.1.val - 1) b.1.val else 0)
    have hcls_iff : ∀ u (b : β),
        cls u = b ↔ prefState (d + 1) (P0 u) = (b.1.val, b.2.1.val, b.2.2) := by
      intro u ⟨i, j, isL⟩
      dsimp only [cls]
      rw [Prod.ext_iff, Prod.ext_iff, Prod.ext_iff, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]
    have hfiber_empty : ∀ (b : β),
        (b.2.2 = true → ¬ (0 < b.1.val ∧ b.1.val + b.2.1.val = d + 1)) →
        (b.2.2 = false → ¬ (0 < b.2.1.val ∧ b.1.val + b.2.1.val = d + 1)) →
        Finset.univ.filter (fun u : Fin N => cls u = b) = ∅ := by
      intro ⟨i, j, isL⟩ hT hF
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcls_iff] at hu
      have hsumu := prefState_sum (d + 1) (P0 u)
      have hposu := prefState_pos (Nat.succ_pos d) (P0 u)
      rw [hu] at hsumu hposu
      cases isL
      · exact hF rfl ⟨hposu.2 rfl, hsumu⟩
      · exact hT rfl ⟨hposu.1 rfl, hsumu⟩
    have hbij :
        ((goodPrefixes r s N H (d + 2)).filter (fun P => (fun u => initFn (P u)) = P0)).card =
        (Finset.univ.filter (fun g : Fin N → Bool =>
          ∀ b : β, (Finset.univ.filter (fun u : Fin N => cls u = b ∧ g u = want b)).card = target b)).card := by
      apply Finset.card_bij (fun P _ u => P u ⟨d + 1, by omega⟩)
      · intro P hP
        simp only [Finset.mem_filter, mem_goodPrefixes, Finset.mem_univ, true_and] at hP ⊢
        rcases hP with ⟨⟨_, hL, hR⟩, hinit⟩
        intro ⟨i, j, isL⟩
        cases isL with
        | true =>
            dsimp only [target, want]
            simp only [↓reduceIte, Bool.not_true]
            by_cases hc : 0 < i.val ∧ i.val + j.val = d + 1
            · rw [ite_t hc]
              have hEq : Finset.univ.filter (fun u : Fin N => cls u = (i, j, true) ∧ P u ⟨d + 1, by omega⟩ = false) =
                  Finset.univ.filter (fun u : Fin N =>
                    prefState (d + 1) (initFn (P u)) = (i.val - 1 + 1, j.val, true) ∧
                      P u ⟨d + 1, by omega⟩ = false) := by
                ext u
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcls_iff,
                  show i.val - 1 + 1 = i.val by omega]
                rw [show initFn (P u) = P0 u from congrFun hinit u]
              rw [hEq]
              exact hL (i.val - 1) (by omega) j.val (by omega) (by omega)
            · rw [ite_f hc, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
              intro u hu
              have hmem : u ∈ Finset.univ.filter (fun u : Fin N => cls u = (i, j, true)) := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact hu.1
              rw [hfiber_empty (i, j, true) (fun _ => hc) (by simp)] at hmem
              exact Finset.notMem_empty _ hmem
        | false =>
            dsimp only [target, want]
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
            by_cases hc : 0 < j.val ∧ i.val + j.val = d + 1
            · rw [ite_t hc]
              have hEq : Finset.univ.filter (fun u : Fin N => cls u = (i, j, false) ∧ P u ⟨d + 1, by omega⟩ = true) =
                  Finset.univ.filter (fun u : Fin N =>
                    prefState (d + 1) (initFn (P u)) = (i.val, j.val - 1 + 1, false) ∧
                      P u ⟨d + 1, by omega⟩ = true) := by
                ext u
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcls_iff,
                  show j.val - 1 + 1 = j.val by omega]
                rw [show initFn (P u) = P0 u from congrFun hinit u]
              rw [hEq]
              exact hR (j.val - 1) (by omega) i.val (by omega) (by omega)
            · rw [ite_f hc, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
              intro u hu
              have hmem : u ∈ Finset.univ.filter (fun u : Fin N => cls u = (i, j, false)) := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact hu.1
              rw [hfiber_empty (i, j, false) (by simp) (fun _ => hc)] at hmem
              exact Finset.notMem_empty _ hmem
      · intro P1 hP1 P2 hP2 hEq
        simp only [Finset.mem_filter] at hP1 hP2
        funext u
        rw [← snocFn_initFn (P1 u), ← snocFn_initFn (P2 u)]
        rw [congrFun hP1.2 u, congrFun hP2.2 u, congrFun hEq u]
      · intro g hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
        let P : Fin N → Fin (d + 2) → Bool := fun u => snocFn (P0 u) (g u)
        have hPinit : (fun u => initFn (P u)) = P0 := by
          funext u; exact initFn_snocFn (P0 u) (g u)
        have hPlast : ∀ u, P u ⟨d + 1, by omega⟩ = g u :=
          fun u => snocFn_last (P0 u) (g u)
        refine ⟨P, ?_, ?_⟩
        · simp only [Finset.mem_filter, mem_goodPrefixes]
          refine ⟨⟨?_, ?_, ?_⟩, hPinit⟩
          · rw [hPinit]; exact hP0
          · intro t ht j hj hsum
            have hgb := hg (⟨t + 1, by omega⟩, ⟨j, by omega⟩, true)
            dsimp only [target, want] at hgb
            simp only [↓reduceIte, Bool.not_true, Nat.add_sub_cancel] at hgb
            rw [ite_t (show 0 < t + 1 ∧ t + 1 + j = d + 1 by omega)] at hgb
            rw [← hgb]
            congr 1; ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcls_iff, hPlast]
            rw [show initFn (P u) = P0 u from congrFun hPinit u]
          · intro t ht i hi hsum
            have hgb := hg (⟨i, by omega⟩, ⟨t + 1, by omega⟩, false)
            dsimp only [target, want] at hgb
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Nat.add_sub_cancel] at hgb
            rw [ite_t (show 0 < t + 1 ∧ i + (t + 1) = d + 1 by omega)] at hgb
            rw [← hgb]
            congr 1; ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcls_iff, hPlast]
            rw [show initFn (P u) = P0 u from congrFun hPinit u]
        · funext u; exact hPlast u
    rw [hbij, card_filter_fiber_counts cls want target]
    have hsplit :
        (∏ b : β, ((Finset.univ.filter (fun u : Fin N => cls u = b)).card).choose (target b)) =
        (∏ p : Fin (r + 1) × Fin (s + 1),
          ((Finset.univ.filter (fun u : Fin N => cls u = (p.1, p.2, true))).card).choose
            (target (p.1, p.2, true))) *
        (∏ p : Fin (r + 1) × Fin (s + 1),
          ((Finset.univ.filter (fun u : Fin N => cls u = (p.1, p.2, false))).card).choose
            (target (p.1, p.2, false))) := by
      simp only [β, Fintype.prod_prod_type, Fintype.prod_bool, Finset.prod_mul_distrib]
    rw [hsplit]
    dsimp only [layerFactor]
    congr 1
    · have hsub :
          (∏ p : Fin (r + 1) × Fin (s + 1),
            ((Finset.univ.filter (fun u : Fin N => cls u = (p.1, p.2, true))).card).choose
              (target (p.1, p.2, true))) =
          ∏ p ∈ (Finset.univ : Finset (Fin (r + 1) × Fin (s + 1))).filter
              (fun p => 0 < p.1.val ∧ p.1.val + p.2.val = d + 1),
            ((Finset.univ.filter (fun u : Fin N => cls u = (p.1, p.2, true))).card).choose
              (target (p.1, p.2, true)) := by
        symm
        apply Finset.prod_subset (Finset.filter_subset _ _)
        intro p _ hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        rw [hfiber_empty (p.1, p.2, true) (fun _ => hnot) (by simp)]
        dsimp only [target]
        rw [ite_t rfl, ite_f hnot]
        simp
      rw [hsub]
      apply Finset.prod_bij (fun p _ => (p.1.val - 1, p.2.val))
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
          Finset.mem_range] at hp ⊢
        omega
      · intro p1 hp1 p2 hp2 hEq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        have h := Prod.mk.inj hEq
        ext <;> omega
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
        refine ⟨(⟨q.1 + 1, by omega⟩, ⟨q.2, by omega⟩), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · ext <;> simp
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hcard : (Finset.univ.filter (fun u : Fin N => cls u = (p.1, p.2, true))).card =
            fL (p.1.val - 1) p.2.val + leftIn r s H (p.1.val - 1) p.2.val := by
          have h := hcntL0 (p.1.val - 1) (by omega) p.2.val (by omega) (by omega)
          rw [← h]; congr 1; ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcls_iff,
            show p.1.val - 1 + 1 = p.1.val by omega]
        rw [hcard]
        dsimp only [target]
        simp [hp]
    · have hsub :
          (∏ p : Fin (r + 1) × Fin (s + 1),
            ((Finset.univ.filter (fun u : Fin N => cls u = (p.1, p.2, false))).card).choose
              (target (p.1, p.2, false))) =
          ∏ p ∈ (Finset.univ : Finset (Fin (r + 1) × Fin (s + 1))).filter
              (fun p => 0 < p.2.val ∧ p.1.val + p.2.val = d + 1),
            ((Finset.univ.filter (fun u : Fin N => cls u = (p.1, p.2, false))).card).choose
              (target (p.1, p.2, false)) := by
        symm
        apply Finset.prod_subset (Finset.filter_subset _ _)
        intro p _ hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        rw [hfiber_empty (p.1, p.2, false) (by simp) (fun _ => hnot)]
        dsimp only [target]
        rw [ite_f Bool.false_ne_true, ite_f hnot]
        simp
      rw [hsub]
      apply Finset.prod_bij (fun p _ => (p.2.val - 1, p.1.val))
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
          Finset.mem_range] at hp ⊢
        omega
      · intro p1 hp1 p2 hp2 hEq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        have h := Prod.mk.inj hEq
        ext <;> omega
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
        refine ⟨(⟨q.2, by omega⟩, ⟨q.1 + 1, by omega⟩), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · ext <;> simp
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hcard : (Finset.univ.filter (fun u : Fin N => cls u = (p.1, p.2, false))).card =
            fR (p.2.val - 1) p.1.val + rightIn r s H (p.2.val - 1) p.1.val := by
          have h := hcntR0 (p.2.val - 1) (by omega) p.1.val (by omega) (by omega)
          rw [← h]; congr 1; ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcls_iff,
            show p.2.val - 1 + 1 = p.2.val by omega]
        rw [hcard]
        dsimp only [target]
        simp [hp]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]

lemma card_goodPrefixes_eq {r s N : Nat} (hr : 0 < r) (hs : 0 < s)
    {H : Nat × Nat → Nat} {fL fR : Nat → Nat → Nat}
    (hv : ValidFlow r s N H fL fR) :
    ∀ k, 1 ≤ k → k ≤ r + s →
      (goodPrefixes r s N H k).card =
        N.choose (H (0, 0)) * ∏ d ∈ Finset.Ico 1 k, layerFactor r s H fL fR d := by
  intro k
  induction k with
  | zero => intro h1; omega
  | succ k ih =>
      cases k with
      | zero =>
          intro _ _
          simp [card_goodPrefixes_one]
      | succ d =>
          intro _ hle
          rw [card_goodPrefixes_step hr hs hv hle, ih (by omega) (by omega),
            Finset.prod_Ico_succ_top (show 1 ≤ d + 1 by omega), mul_assoc]

lemma prod_layerFactor_eq {r s N : Nat} (hr : 0 < r) (hs : 0 < s)
    {H : Nat × Nat → Nat} {fL fR : Nat → Nat → Nat}
    (hv : ValidFlow r s N H fL fR) :
    (∏ d ∈ Finset.Ico 1 (r + s), layerFactor r s H fL fR d) =
      (∏ j ∈ Finset.range (s + 1), ∏ t ∈ Finset.range r,
        ((∑ a ∈ Finset.range (t + 1), leftIn r s H a j) -
          (∑ a ∈ Finset.range t, leftOut r s H a j)).choose (leftOut r s H t j)) *
      (∏ i ∈ Finset.range (r + 1), ∏ t ∈ Finset.range s,
        ((∑ a ∈ Finset.range (t + 1), rightIn r s H a i) -
          (∑ a ∈ Finset.range t, rightOut r s H a i)).choose (rightOut r s H t i)) := by
  obtain ⟨_, _, _, hfL0, hfR0, hconsL, hconsR, _, _⟩ := hv
  have hlast : layerFactor r s H fL fR (r + s) = 1 := by
    dsimp only [layerFactor]
    have hL : (∏ p ∈ (Finset.range r ×ˢ Finset.range (s + 1)).filter (fun p => p.1 + 1 + p.2 = r + s),
        (fL p.1 p.2 + leftIn r s H p.1 p.2).choose (leftOut r s H p.1 p.2)) = 1 := by
      apply Finset.prod_eq_one
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      have hp1 : p.1 = r - 1 := by omega
      have hp2 : p.2 = s := by omega
      have hc := hconsL p.1 hp.1.1 p.2 (by omega)
      rw [show p.1 + 1 = r by omega, (hfL0 p.2 (by omega)).2, zero_add] at hc
      rw [← hc, Nat.choose_self]
    have hR : (∏ p ∈ (Finset.range s ×ˢ Finset.range (r + 1)).filter (fun p => p.2 + p.1 + 1 = r + s),
        (fR p.1 p.2 + rightIn r s H p.1 p.2).choose (rightOut r s H p.1 p.2)) = 1 := by
      apply Finset.prod_eq_one
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      have hc := hconsR p.1 hp.1.1 p.2 (by omega)
      rw [show p.1 + 1 = s by omega, (hfR0 p.2 (by omega)).2, zero_add] at hc
      rw [← hc, Nat.choose_self]
    rw [hL, hR, mul_one]
  have htop : (∏ d ∈ Finset.Ico 1 (r + s), layerFactor r s H fL fR d) =
      ∏ d ∈ Finset.Ico 1 (r + s + 1), layerFactor r s H fL fR d := by
    rw [Finset.prod_Ico_succ_top (show 1 ≤ r + s by omega), hlast, mul_one]
  rw [htop]
  dsimp only [layerFactor]
  rw [Finset.prod_mul_distrib]
  congr 1
  · have hfib := Finset.prod_fiberwise_of_maps_to
      (s := Finset.range r ×ˢ Finset.range (s + 1))
      (t := Finset.Ico 1 (r + s + 1))
      (g := fun p : Nat × Nat => p.1 + 1 + p.2)
      (f := fun p : Nat × Nat => (fL p.1 p.2 + leftIn r s H p.1 p.2).choose (leftOut r s H p.1 p.2))
      (fun p hp => by
        simp only [Finset.mem_product, Finset.mem_range] at hp
        simp only [Finset.mem_Ico]; omega)
    rw [hfib, Finset.prod_product, Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro j hj
    apply Finset.prod_congr rfl
    intro t ht
    simp only [Finset.mem_range] at hj ht
    have hpref := sum_leftIn_prefix_le (fun j' hj' => (hfL0 j' hj').1) hconsL t j (by omega) (by omega)
    rw [Finset.sum_range_succ]
    congr 1
    dsimp only
    omega
  · have hfib := Finset.prod_fiberwise_of_maps_to
      (s := Finset.range s ×ˢ Finset.range (r + 1))
      (t := Finset.Ico 1 (r + s + 1))
      (g := fun p : Nat × Nat => p.2 + p.1 + 1)
      (f := fun p : Nat × Nat => (fR p.1 p.2 + rightIn r s H p.1 p.2).choose (rightOut r s H p.1 p.2))
      (fun p hp => by
        simp only [Finset.mem_product, Finset.mem_range] at hp
        simp only [Finset.mem_Ico]; omega)
    rw [hfib, Finset.prod_product, Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro i hi
    apply Finset.prod_congr rfl
    intro t ht
    simp only [Finset.mem_range] at hi ht
    have hpref := sum_rightIn_prefix_le (fun i' hi' => (hfR0 i' hi').1) hconsR t i (by omega) (by omega)
    rw [Finset.sum_range_succ]
    congr 1
    dsimp only
    omega

lemma card_goodPrefixes_full {r s N : Nat} (hr : 0 < r) (hs : 0 < s)
    {H : Nat × Nat → Nat} {fL fR : Nat → Nat → Nat}
    (hv : ValidFlow r s N H fL fR) :
    (goodPrefixes r s N H (r + s)).card =
      N.choose (H (0, 0)) *
      (∏ j ∈ Finset.range (s + 1), ∏ t ∈ Finset.range r,
        ((∑ a ∈ Finset.range (t + 1), leftIn r s H a j) -
          (∑ a ∈ Finset.range t, leftOut r s H a j)).choose (leftOut r s H t j)) *
      (∏ i ∈ Finset.range (r + 1), ∏ t ∈ Finset.range s,
        ((∑ a ∈ Finset.range (t + 1), rightIn r s H a i) -
          (∑ a ∈ Finset.range t, rightOut r s H a i)).choose (rightOut r s H t i)) := by
  rw [card_goodPrefixes_eq hr hs hv (r + s) (by omega) le_rfl, prod_layerFactor_eq hr hs hv, mul_assoc]


-- ============================================================
-- L-lib-2049: Sharp ambiguity for N=2 and rigidity for all N
-- ============================================================

lemma ite_eq_of_iff_any {α : Type*} {P Q : Prop} {dP : Decidable P} {dQ : Decidable Q}
    (a b : α) (h : P ↔ Q) :
    @ite α P dP a b = @ite α Q dQ a b := by
  by_cases hp : P
  · rw [ite_t hp, ite_t (h.mp hp)]
  · rw [ite_f hp, ite_f (fun hq => hp (h.mpr hq))]

lemma ite_eq_ite_any {α : Type*} {P : Prop} (d1 d2 : Decidable P) (a b : α) :
    @ite α P d1 a b = @ite α P d2 a b :=
  ite_eq_of_iff_any a b Iff.rfl

lemma add_ite_eq_add_ite_any {P1 P2 : Prop} (d1 d1' : Decidable P1) (d2 d2' : Decidable P2) :
    (@ite Nat P1 d1 1 0) + (@ite Nat P2 d2 1 0) =
    (@ite Nat P1 d1' 1 0) + (@ite Nat P2 d2' 1 0) := by
  rw [ite_eq_ite_any d1 d1', ite_eq_ite_any d2 d2']

lemma dite_t {α : Type*} {P : Prop} {d : Decidable P} {t : P → α} {e : ¬P → α} (h : P) :
    @dite α P d t e = t h := by
  cases d with
  | isTrue _ => rfl
  | isFalse h' => exact absurd h h'

lemma dite_f {α : Type*} {P : Prop} {d : Decidable P} {t : P → α} {e : ¬P → α} (h : ¬P) :
    @dite α P d t e = e h := by
  cases d with
  | isTrue h' => exact absurd h' h
  | isFalse _ => rfl

lemma filter_eq_filter_any {α : Type*} (s : Finset α) (p : α → Prop)
    (d1 d2 : DecidablePred p) :
    @Finset.filter α p d1 s = @Finset.filter α p d2 s := by
  ext x; rw [mem_filter_any, mem_filter_any]

lemma card_filter_eq_any {α : Type*} (s : Finset α) (p : α → Prop) (d1 d2 : DecidablePred p) :
    (@Finset.filter α p d1 s).card = (@Finset.filter α p d2 s).card :=
  congrArg Finset.card (filter_eq_filter_any s p d1 d2)

lemma card_image_eq_any {α β : Type*} (d1 d2 : DecidableEq β) (s : Finset α) (f : α → β) :
    (@Finset.image α β d1 f s).card = (@Finset.image α β d2 f s).card :=
  card_eq_of_mem_iff fun _ => by simp only [Finset.mem_image]

lemma pair_finset_eq_any {α : Type*} (d1 d2 : DecidableEq α) (a b : α) :
    @Insert.insert α (Finset α) (@Finset.instInsert α d1) a {b} =
    @Insert.insert α (Finset α) (@Finset.instInsert α d2) a {b} := by
  ext x
  rw [@Finset.mem_insert α d1, @Finset.mem_insert α d2]

lemma card_image_filter_eq_any {α β : Type*} (d1 d2 : DecidableEq β)
    (s : Finset α) (p : α → Prop) (dp1 dp2 : DecidablePred p) (f1 f2 : α → β)
    (hf : ∀ a, f1 a = f2 a) :
    (@Finset.image α β d1 f1 (@Finset.filter α p dp1 s)).card =
    (@Finset.image α β d2 f2 (@Finset.filter α p dp2 s)).card := by
  apply card_eq_of_mem_iff
  intro y
  simp only [Finset.mem_image, mem_filter_any, hf]

lemma card_image_singleton_any {α β : Type*} (d : DecidableEq β) (a : α) (f : α → β) :
    (@Finset.image α β d f {a}).card = 1 := by
  rw [@Finset.image_singleton α β d, Finset.card_singleton]

lemma mem_product_finset {α β : Type*} {s : Finset α} {t : Finset β} {p : α × β} :
    p ∈ s.product t ↔ p.1 ∈ s ∧ p.2 ∈ t :=
  Finset.mem_product

lemma replicate_append_mem_suffPaths (r s : Nat) :
    List.replicate r true ++ List.replicate s false ∈ suffPaths r s := by
  induction r with
  | zero =>
      simp only [List.replicate_zero, List.nil_append]
      exact mem_suffPaths_zero_left.mpr rfl
  | succ r ih =>
      simp only [List.replicate_succ, List.cons_append]
      exact mem_suffPaths_cons_true.mpr ⟨Nat.succ_pos r, by simpa using ih⟩

lemma pathMate_invol {r s : Nat} {w : List Bool} (hw : w ∈ suffPaths r s)
    (u : Fin (2 * (r + s + 1))) :
    pathMate r s w (pathMate r s w u) = u := by
  have hw0 : w ∈ suffPaths (r - 0) (s - 0) := by simpa using hw
  have hnd := nodup_flatPairs_pathPairs r s w 0 0 0 (Nat.zero_le _) (Nat.zero_le _) hw0 (Or.inl le_rfl)
  have hflat : u.val ∈ flatPairs (pathPairs r s 0 0 0 w) := by
    rw [mem_flatPairs_pathPairs r s w 0 0 0 u.val (Nat.zero_le _) (Nat.zero_le _) hw0]; omega
  have hp := lookupPair_props hnd hflat
  apply Fin.ext
  rw [pathMate_val hw, pathMate_val hw]
  exact hp.2.1

lemma pathMate_parity {r s : Nat} {w : List Bool} (hw : w ∈ suffPaths r s)
    (u : Fin (2 * (r + s + 1))) :
    (pathMate r s w u).val % 2 ≠ u.val % 2 := by
  have hw0 : w ∈ suffPaths (r - 0) (s - 0) := by simpa using hw
  have hnd := nodup_flatPairs_pathPairs r s w 0 0 0 (Nat.zero_le _) (Nat.zero_le _) hw0 (Or.inl le_rfl)
  have hflat : u.val ∈ flatPairs (pathPairs r s 0 0 0 w) := by
    rw [mem_flatPairs_pathPairs r s w 0 0 0 u.val (Nat.zero_le _) (Nat.zero_le _) hw0]; omega
  have hpar := pathPairs_parity r s w 0 0 0 (Nat.zero_le _) (Nat.zero_le _) hw0 rfl
  have hp := lookupPair_props hnd hflat
  rw [pathMate_val hw]
  rcases hp.2.2.2 with hA | hB
  · have := hpar _ hA; omega
  · have := hpar _ hB; omega

lemma pathMate_ind_eq_pathH {r s : Nat} {w : List Bool} (hw : w ∈ suffPaths r s)
    (u v : Fin (2 * (r + s + 1))) :
    (if pathMate r s w u = v then 1 else 0) =
      if u.val % 2 = 0 ∧ v.val % 2 = 1 then pathH r s w (u.val / 2, v.val / 2)
      else if u.val % 2 = 1 ∧ v.val % 2 = 0 then pathH r s w (v.val / 2, u.val / 2)
      else 0 := by
  by_cases h01 : u.val % 2 = 0 ∧ v.val % 2 = 1
  · rw [ite_t h01, pathH_eq_mate_ind hw]
    apply ite_eq_of_iff_any
    constructor
    · intro hEq
      exact ⟨u, by omega, by rw [hEq]; omega⟩
    · rintro ⟨z, hzu, hzv⟩
      have hzeq : z = u := Fin.ext (by omega)
      subst z
      exact Fin.ext (by omega)
  · rw [ite_f h01]
    by_cases h10 : u.val % 2 = 1 ∧ v.val % 2 = 0
    · rw [ite_t h10, pathH_eq_mate_ind hw]
      apply ite_eq_of_iff_any
      constructor
      · intro hEq
        have hEq' : pathMate r s w v = u := by rw [← hEq, pathMate_invol hw]
        exact ⟨v, by omega, by rw [hEq']; omega⟩
      · rintro ⟨z, hzv, hzu⟩
        have hzeq : z = v := Fin.ext (by omega)
        subst z
        have hEq' : pathMate r s w v = u := Fin.ext (by omega)
        rw [← hEq', pathMate_invol hw]
    · rw [ite_f h10]
      apply ite_f
      intro hEq
      have hpar := pathMate_parity hw u
      rw [hEq] at hpar
      omega

lemma pathH_eq_pathMate_ind_of_lt {r s : Nat} {w : List Bool} (hw : w ∈ suffPaths r s)
    (x y : Nat) :
    pathH r s w (x, y) =
      if hx : 2 * x < 2 * (r + s + 1) ∧ 2 * y + 1 < 2 * (r + s + 1) then
        if pathMate r s w ⟨2 * x, hx.1⟩ = ⟨2 * y + 1, hx.2⟩ then 1 else 0
      else 0 := by
  by_cases hx : 2 * x < 2 * (r + s + 1) ∧ 2 * y + 1 < 2 * (r + s + 1)
  · rw [dite_t hx]
    have h := pathMate_ind_eq_pathH hw ⟨2 * x, hx.1⟩ ⟨2 * y + 1, hx.2⟩
    have h01 : (⟨2 * x, hx.1⟩ : Fin (2 * (r + s + 1))).val % 2 = 0 ∧
        (⟨2 * y + 1, hx.2⟩ : Fin (2 * (r + s + 1))).val % 2 = 1 := by
      dsimp only; omega
    rw [ite_t h01] at h
    dsimp only at h
    rw [show 2 * x / 2 = x by omega, show (2 * y + 1) / 2 = y by omega] at h
    exact h.symm
  · rw [dite_f hx, pathH_eq_mate_ind hw]
    apply ite_f
    rintro ⟨z, hzx, hzy⟩
    have h1 := z.isLt
    have h2 := (pathMate r s w z).isLt
    omega

lemma pool_hits_iff_pathH {r s N : Nat}
    {W1 W2 : Fin N → List Bool}
    (hW1 : ∀ t, W1 t ∈ suffPaths r s) (hW2 : ∀ t, W2 t ∈ suffPaths r s) :
    (∀ u v : Fin (2 * (r + s + 1)),
      (Finset.univ.filter (fun t : Fin N => pathMate r s (W1 t) u = v)).card =
      (Finset.univ.filter (fun t : Fin N => pathMate r s (W2 t) u = v)).card) ↔
    (∀ x y : Nat,
      ∑ t : Fin N, pathH r s (W1 t) (x, y) = ∑ t : Fin N, pathH r s (W2 t) (x, y)) := by
  constructor
  · intro hhits x y
    by_cases hx : 2 * x < 2 * (r + s + 1) ∧ 2 * y + 1 < 2 * (r + s + 1)
    · have h1 : (∑ t : Fin N, pathH r s (W1 t) (x, y)) =
          (Finset.univ.filter (fun t : Fin N =>
            pathMate r s (W1 t) ⟨2 * x, hx.1⟩ = ⟨2 * y + 1, hx.2⟩)).card := by
        rw [Finset.card_filter]
        apply Finset.sum_congr rfl
        intro t _
        rw [pathH_eq_pathMate_ind_of_lt (hW1 t), dite_t hx]
      have h2 : (∑ t : Fin N, pathH r s (W2 t) (x, y)) =
          (Finset.univ.filter (fun t : Fin N =>
            pathMate r s (W2 t) ⟨2 * x, hx.1⟩ = ⟨2 * y + 1, hx.2⟩)).card := by
        rw [Finset.card_filter]
        apply Finset.sum_congr rfl
        intro t _
        rw [pathH_eq_pathMate_ind_of_lt (hW2 t), dite_t hx]
      rw [h1, h2]
      exact hhits ⟨2 * x, hx.1⟩ ⟨2 * y + 1, hx.2⟩
    · have h1 : (∑ t : Fin N, pathH r s (W1 t) (x, y)) = 0 := by
        apply Finset.sum_eq_zero; intro t _
        rw [pathH_eq_pathMate_ind_of_lt (hW1 t), dite_f hx]
      have h2 : (∑ t : Fin N, pathH r s (W2 t) (x, y)) = 0 := by
        apply Finset.sum_eq_zero; intro t _
        rw [pathH_eq_pathMate_ind_of_lt (hW2 t), dite_f hx]
      rw [h1, h2]
  · intro hH u v
    rw [Finset.card_filter, Finset.card_filter]
    have h1 : (∑ t : Fin N, if pathMate r s (W1 t) u = v then 1 else 0) =
        if u.val % 2 = 0 ∧ v.val % 2 = 1 then ∑ t : Fin N, pathH r s (W1 t) (u.val / 2, v.val / 2)
        else if u.val % 2 = 1 ∧ v.val % 2 = 0 then ∑ t : Fin N, pathH r s (W1 t) (v.val / 2, u.val / 2)
        else 0 := by
      by_cases h01 : u.val % 2 = 0 ∧ v.val % 2 = 1
      · rw [ite_t h01]; apply Finset.sum_congr rfl; intro t _
        rw [pathMate_ind_eq_pathH (hW1 t), ite_t h01]
      · rw [ite_f h01]
        by_cases h10 : u.val % 2 = 1 ∧ v.val % 2 = 0
        · rw [ite_t h10]; apply Finset.sum_congr rfl; intro t _
          rw [pathMate_ind_eq_pathH (hW1 t), ite_f h01, ite_t h10]
        · rw [ite_f h10]; apply Finset.sum_eq_zero; intro t _
          rw [pathMate_ind_eq_pathH (hW1 t), ite_f h01, ite_f h10]
    have h2 : (∑ t : Fin N, if pathMate r s (W2 t) u = v then 1 else 0) =
        if u.val % 2 = 0 ∧ v.val % 2 = 1 then ∑ t : Fin N, pathH r s (W2 t) (u.val / 2, v.val / 2)
        else if u.val % 2 = 1 ∧ v.val % 2 = 0 then ∑ t : Fin N, pathH r s (W2 t) (v.val / 2, u.val / 2)
        else 0 := by
      by_cases h01 : u.val % 2 = 0 ∧ v.val % 2 = 1
      · rw [ite_t h01]; apply Finset.sum_congr rfl; intro t _
        rw [pathMate_ind_eq_pathH (hW2 t), ite_t h01]
      · rw [ite_f h01]
        by_cases h10 : u.val % 2 = 1 ∧ v.val % 2 = 0
        · rw [ite_t h10]; apply Finset.sum_congr rfl; intro t _
          rw [pathMate_ind_eq_pathH (hW2 t), ite_f h01, ite_t h10]
        · rw [ite_f h10]; apply Finset.sum_eq_zero; intro t _
          rw [pathMate_ind_eq_pathH (hW2 t), ite_f h01, ite_f h10]
    rw [h1, h2, hH (u.val / 2) (v.val / 2), hH (v.val / 2) (u.val / 2)]

lemma prefState_mono_le {L k1 k2 : Nat} (h12 : k1 ≤ k2) (h2 : k2 ≤ L) (f : Fin L → Bool) :
    (prefState k1 (pref L k1 (by omega) f)).1 ≤ (prefState k2 (pref L k2 h2 f)).1 ∧
    (prefState k1 (pref L k1 (by omega) f)).2.1 ≤ (prefState k2 (pref L k2 h2 f)).2.1 :=
  prefState_mono k1 h12 (pref L k2 h2 f)

lemma prefState_true_count : ∀ d (f : Fin d → Bool),
    (prefState d f).1 = (Finset.univ.filter (fun i : Fin d => f i = true)).card
  | 0, _ => by simp [prefState]
  | d + 1, f => by
      have ih := prefState_true_count d (initFn f)
      have hsplit : (Finset.univ.filter (fun i : Fin (d + 1) => f i = true)).card =
          (Finset.univ.filter (fun i : Fin d => initFn f i = true)).card +
            (if f ⟨d, by omega⟩ = true then 1 else 0) := by
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
        rfl
      rw [hsplit, ← ih]
      dsimp only [prefState]
      cases f ⟨d, by omega⟩ <;> simp

lemma prefState_false_count : ∀ d (f : Fin d → Bool),
    (prefState d f).2.1 = (Finset.univ.filter (fun i : Fin d => f i = false)).card := by
  intro d f
  have hsum := prefState_sum d f
  have ht := prefState_true_count d f
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
    (p := fun i : Fin d => f i = true)
  rw [Finset.card_univ, Fintype.card_fin] at htot
  have hnot : (Finset.univ.filter (fun i : Fin d => ¬ (f i = true))) =
      Finset.univ.filter (fun i : Fin d => f i = false) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases f i <;> simp
  rw [hnot] at htot
  omega

-- ============================================================
-- Section B: Exact 2^splits formula for N = 2
-- ============================================================

def isSplit {L : Nat} (f0 f1 : Fin L → Bool) (d : Nat) : Prop :=
  ∃ hd : d < L,
    prefState d (pref L d (by omega) f0) = prefState d (pref L d (by omega) f1) ∧
    f0 ⟨d, hd⟩ ≠ f1 ⟨d, hd⟩

noncomputable def splits {L : Nat} (f0 f1 : Fin L → Bool) : Finset Nat :=
  filterC (Finset.range L) (isSplit f0 f1)

lemma mem_splits_iff {L : Nat} {f0 f1 : Fin L → Bool} {d : Nat} :
    d ∈ splits f0 f1 ↔ isSplit f0 f1 d := by
  simp only [splits, mem_filterC, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

lemma choose_fin2_card (P Q : Fin 2 → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ u, Q u → P u) :
    (Finset.univ.filter P).card.choose (Finset.univ.filter Q).card =
      if P 0 ∧ P 1 ∧ ¬ (Q 0 ↔ Q 1) then 2 else 1 := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_two, Fin.sum_univ_two]
  by_cases hp0 : P 0 <;> by_cases hp1 : P 1 <;> by_cases hq0 : Q 0 <;> by_cases hq1 : Q 1
  all_goals first
    | exact absurd (hPQ 0 hq0) hp0
    | exact absurd (hPQ 1 hq1) hp1
    | simp [hp0, hp1, hq0, hq1]

lemma card_goodPrefixes_two {r s : Nat} (hr : 0 < r) (hs : 0 < s)
    {f0 f1 : Fin (r + s) → Bool}
    (hf0 : (prefState (r + s) f0).1 = r) (hf1 : (prefState (r + s) f1).1 = r) :
    let H := fun p => pathH r s (toList f0) p + pathH r s (toList f1) p
    (goodPrefixes r s 2 H (r + s)).card = 2 ^ (splits f0 f1).card := by
  intro H
  let W0 : Fin 2 → Fin (r + s) → Bool := fun u => if u = 0 then f0 else f1
  have hW0_0 : W0 0 = f0 := rfl
  have hW0_1 : W0 1 = f1 := rfl
  have hW0mem : ∀ u : Fin 2, toList (W0 u) ∈ suffPaths r s := by
    intro u
    rw [toList_mem_suffPaths_iff]
    fin_cases u
    · exact hf0
    · exact hf1
  have hW0H : ∀ x y, H (x, y) = ∑ u : Fin 2, pathH r s (toList (W0 u)) (x, y) := by
    intro x y
    rw [Fin.sum_univ_two]
    rfl
  let fL : Nat → Nat → Nat := fun k j => ∑ u : Fin 2, pathFL r s (toList (W0 u)) k j
  let fR : Nat → Nat → Nat := fun k i => ∑ u : Fin 2, pathFR r s (toList (W0 u)) k i
  have hv : ValidFlow r s 2 H fL fR := sum_validFlow_of_pool hr hs H (fun u => toList (W0 u)) hW0mem hW0H
  have hGP0 : GoodPrefix r s 2 H (r + s) W0 :=
    (goodPrefix_iff_realizes hr hs hv W0).mpr ⟨hW0mem, hW0H⟩
  rw [card_goodPrefixes_eq hr hs hv (r + s) (by omega) le_rfl]
  let g : Nat → Nat := fun d => @ite Nat (isSplit f0 f1 d) (Classical.propDecidable _) 2 1
  have h0 : (2).choose (H (0, 0)) = g 0 := by
    dsimp only [g]
    have hH0 : H (0, 0) = (if f0 ⟨0, by omega⟩ = true then 1 else 0) +
        (if f1 ⟨0, by omega⟩ = true then 1 else 0) := by
      dsimp only [H]
      rw [pathH_toList_zero_zero hr hs hf0, pathH_toList_zero_zero hr hs hf1]
    have his0 : isSplit f0 f1 0 ↔ f0 ⟨0, by omega⟩ ≠ f1 ⟨0, by omega⟩ := by
      constructor
      · rintro ⟨_, _, hne⟩; exact hne
      · intro hne; exact ⟨by omega, rfl, hne⟩
    rw [hH0]
    cases hb0 : f0 ⟨0, by omega⟩ <;> cases hb1 : f1 ⟨0, by omega⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ite_f (by rw [his0, hb0, hb1]; simp)]; rfl
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ite_t (by rw [his0, hb0, hb1]; simp)]; rfl
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ite_t (by rw [his0, hb0, hb1]; simp)]; rfl
    · simp only [↓reduceIte]
      rw [ite_f (by rw [his0, hb0, hb1]; simp)]; rfl
  have hstep : ∀ d ∈ Finset.Ico 1 (r + s), layerFactor r s H fL fR d = g d := by
    intro d hd
    dsimp only [g]
    simp only [Finset.mem_Ico] at hd
    obtain ⟨hbd_d, hcntL_d, hcntR_d⟩ := goodPrefix_state_counts hr hs hv d (by omega) (by omega)
      (fun u => pref (r + s) d (by omega) (W0 u)) (goodPrefix_pref (by omega) hGP0)
    let st0 := prefState d (pref (r + s) d (by omega) f0)
    let st1 := prefState d (pref (r + s) d (by omega) f1)
    have hLterm : ∀ p ∈ (Finset.range r ×ˢ Finset.range (s + 1)).filter (fun p => p.1 + 1 + p.2 = d),
        (fL p.1 p.2 + leftIn r s H p.1 p.2).choose (leftOut r s H p.1 p.2) =
          if st0 = (p.1 + 1, p.2, true) ∧ st1 = (p.1 + 1, p.2, true) ∧
              f0 ⟨d, hd.2⟩ ≠ f1 ⟨d, hd.2⟩ then 2 else 1 := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      rw [← hcntL_d p.1 hp.1.1 p.2 (by omega) hp.2,
          ← goodPrefix_leftOut_eq hGP0 hp.1.1 (by omega) hp.2 hd.2]
      rw [choose_fin2_card _ _ (fun _ h => h.1)]
      apply ite_eq_of_iff_any
      rw [hW0_0, hW0_1]
      dsimp only [st0, st1]
      simp only [and_congr_right_iff]
      intro h0eq h1eq
      simp only [h0eq, h1eq, true_and]
      cases f0 ⟨d, hd.2⟩ <;> cases f1 ⟨d, hd.2⟩ <;> simp
    have hRterm : ∀ p ∈ (Finset.range s ×ˢ Finset.range (r + 1)).filter (fun p => p.2 + p.1 + 1 = d),
        (fR p.1 p.2 + rightIn r s H p.1 p.2).choose (rightOut r s H p.1 p.2) =
          if st0 = (p.2, p.1 + 1, false) ∧ st1 = (p.2, p.1 + 1, false) ∧
              f0 ⟨d, hd.2⟩ ≠ f1 ⟨d, hd.2⟩ then 2 else 1 := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      rw [← hcntR_d p.1 hp.1.1 p.2 (by omega) hp.2,
          ← goodPrefix_rightOut_eq hGP0 hp.1.1 (by omega) hp.2 hd.2]
      rw [choose_fin2_card _ _ (fun _ h => h.1)]
      apply ite_eq_of_iff_any
      rw [hW0_0, hW0_1]
      dsimp only [st0, st1]
      simp only [and_congr_right_iff]
      intro h0eq h1eq
      simp only [h0eq, h1eq, true_and]
      cases f0 ⟨d, hd.2⟩ <;> cases f1 ⟨d, hd.2⟩ <;> simp
    dsimp only [layerFactor]
    rw [Finset.prod_congr rfl hLterm, Finset.prod_congr rfl hRterm]
    by_cases hsp : isSplit f0 f1 d
    · rw [ite_t hsp]
      rcases hsp with ⟨_, hstEq, hbitNe⟩
      have hstEq' : st0 = st1 := hstEq
      have hsum0 : st0.1 + st0.2.1 = d := prefState_sum d (pref (r + s) d (by omega) f0)
      have hpos0 := prefState_pos hd.1 (pref (r + s) d (by omega) f0)
      have hbd0 := stepPair_bounds hr hs hf0 ⟨d, hd.2⟩
      have hbd1 := stepPair_bounds hr hs hf1 ⟨d, hd.2⟩
      dsimp only at hbd0 hbd1
      have hlt_r : st0.1 < r := by
        cases hb0 : f0 ⟨d, hd.2⟩
        · have hb1 : f1 ⟨d, hd.2⟩ = true := by cases hb1 : f1 ⟨d, hd.2⟩ <;> simp_all
          have h1 := hbd1.2.2.1 hb1
          rw [← hstEq] at h1
          exact h1
        · exact hbd0.2.2.1 hb0
      have hlt_s : st0.2.1 < s := by
        cases hb0 : f0 ⟨d, hd.2⟩
        · exact hbd0.2.2.2 hb0
        · have hb1 : f1 ⟨d, hd.2⟩ = false := by cases hb1 : f1 ⟨d, hd.2⟩ <;> simp_all
          have h1 := hbd1.2.2.2 hb1
          rw [← hstEq] at h1
          exact h1
      cases hisL : st0.2.2 with
      | true =>
          have hi0 : 0 < st0.1 := hpos0.1 hisL
          have hLprod : (∏ p ∈ (Finset.range r ×ˢ Finset.range (s + 1)).filter (fun p => p.1 + 1 + p.2 = d),
              if st0 = (p.1 + 1, p.2, true) ∧ st1 = (p.1 + 1, p.2, true) ∧ f0 ⟨d, hd.2⟩ ≠ f1 ⟨d, hd.2⟩
              then 2 else 1) = 2 := by
            rw [Finset.prod_eq_single (st0.1 - 1, st0.2.1)]
            · apply ite_t
              have hst_eq : st0 = (st0.1 - 1 + 1, st0.2.1, true) :=
                Prod.ext (by dsimp only; omega) (Prod.ext rfl hisL)
              exact ⟨hst_eq, hstEq'.symm.trans hst_eq, hbitNe⟩
            · intro p _ hpne
              apply ite_f
              rintro ⟨h1, _, _⟩
              apply hpne
              exact Prod.ext (by rw [h1]; dsimp only; omega) (by rw [h1])
            · intro hnot
              exfalso; apply hnot
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
              omega
          have hRprod : (∏ p ∈ (Finset.range s ×ˢ Finset.range (r + 1)).filter (fun p => p.2 + p.1 + 1 = d),
              if st0 = (p.2, p.1 + 1, false) ∧ st1 = (p.2, p.1 + 1, false) ∧ f0 ⟨d, hd.2⟩ ≠ f1 ⟨d, hd.2⟩
              then 2 else 1) = 1 := by
            apply Finset.prod_eq_one
            intro p _
            apply ite_f
            rintro ⟨h1, _, _⟩
            have := congrArg (fun x => x.2.2) h1
            rw [hisL] at this; exact Bool.noConfusion this
          rw [hLprod, hRprod, mul_one]
      | false =>
          have hj0 : 0 < st0.2.1 := hpos0.2 hisL
          have hLprod : (∏ p ∈ (Finset.range r ×ˢ Finset.range (s + 1)).filter (fun p => p.1 + 1 + p.2 = d),
              if st0 = (p.1 + 1, p.2, true) ∧ st1 = (p.1 + 1, p.2, true) ∧ f0 ⟨d, hd.2⟩ ≠ f1 ⟨d, hd.2⟩
              then 2 else 1) = 1 := by
            apply Finset.prod_eq_one
            intro p _
            apply ite_f
            rintro ⟨h1, _, _⟩
            have := congrArg (fun x => x.2.2) h1
            rw [hisL] at this; exact Bool.noConfusion this
          have hRprod : (∏ p ∈ (Finset.range s ×ˢ Finset.range (r + 1)).filter (fun p => p.2 + p.1 + 1 = d),
              if st0 = (p.2, p.1 + 1, false) ∧ st1 = (p.2, p.1 + 1, false) ∧ f0 ⟨d, hd.2⟩ ≠ f1 ⟨d, hd.2⟩
              then 2 else 1) = 2 := by
            rw [Finset.prod_eq_single (st0.2.1 - 1, st0.1)]
            · apply ite_t
              have hst_eq : st0 = (st0.1, st0.2.1 - 1 + 1, false) :=
                Prod.ext rfl (Prod.ext (by dsimp only; omega) hisL)
              exact ⟨hst_eq, hstEq'.symm.trans hst_eq, hbitNe⟩
            · intro p _ hpne
              apply ite_f
              rintro ⟨h1, _, _⟩
              apply hpne
              exact Prod.ext (by rw [h1]; dsimp only; omega) (by rw [h1])
            · intro hnot
              exfalso; apply hnot
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
              omega
          rw [hLprod, hRprod, one_mul]
    · rw [ite_f hsp]
      have hL1 : (∏ p ∈ (Finset.range r ×ˢ Finset.range (s + 1)).filter (fun p => p.1 + 1 + p.2 = d),
          if st0 = (p.1 + 1, p.2, true) ∧ st1 = (p.1 + 1, p.2, true) ∧ f0 ⟨d, hd.2⟩ ≠ f1 ⟨d, hd.2⟩
          then 2 else 1) = 1 := by
        apply Finset.prod_eq_one; intro p _; apply ite_f
        rintro ⟨h1, h2, hne⟩; exact hsp ⟨hd.2, h1.trans h2.symm, hne⟩
      have hR1 : (∏ p ∈ (Finset.range s ×ˢ Finset.range (r + 1)).filter (fun p => p.2 + p.1 + 1 = d),
          if st0 = (p.2, p.1 + 1, false) ∧ st1 = (p.2, p.1 + 1, false) ∧ f0 ⟨d, hd.2⟩ ≠ f1 ⟨d, hd.2⟩
          then 2 else 1) = 1 := by
        apply Finset.prod_eq_one; intro p _; apply ite_f
        rintro ⟨h1, h2, hne⟩; exact hsp ⟨hd.2, h1.trans h2.symm, hne⟩
      rw [hL1, hR1, mul_one]
  rw [h0, Finset.prod_congr rfl hstep]
  have hrange : Finset.range (r + s) = insert 0 (Finset.Ico 1 (r + s)) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have h0not : 0 ∉ Finset.Ico 1 (r + s) := by simp
  rw [← Finset.prod_insert h0not, ← hrange]
  have hprod_eq : (∏ d ∈ splits f0 f1, g d) = ∏ _d ∈ splits f0 f1, 2 := by
    apply Finset.prod_congr rfl
    intro d hd; rw [mem_splits_iff] at hd; exact ite_t hd
  rw [← Finset.prod_const, ← hprod_eq]
  symm
  apply Finset.prod_subset
  · intro d hd; simp only [splits, mem_filterC] at hd; exact hd.1
  · intro d _ hnot
    rw [mem_splits_iff] at hnot
    exact ite_f hnot


lemma card_image_pair_two_to_one {α : Type*} [DecidableEq α] [DecidableEq (Finset α)]
    (Q : Finset (α × α))
    (hne : ∀ q ∈ Q, q.1 ≠ q.2)
    (hsym : ∀ q ∈ Q, (q.2, q.1) ∈ Q) :
    Q.card = 2 * (Q.image (fun q => ({q.1, q.2} : Finset α))).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun q : α × α => ({q.1, q.2} : Finset α))
    (t := Q.image (fun q => ({q.1, q.2} : Finset α))) (fun q hq => Finset.mem_image_of_mem _ hq)]
  have hfib : ∀ s ∈ Q.image (fun q => ({q.1, q.2} : Finset α)),
      (Q.filter (fun q => ({q.1, q.2} : Finset α) = s)).card = 2 := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨p, hp, rfl⟩
    have heq : Q.filter (fun q => ({q.1, q.2} : Finset α) = ({p.1, p.2} : Finset α)) =
        {p, (p.2, p.1)} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hq, hset⟩
        have h1 : q.1 ∈ ({p.1, p.2} : Finset α) := hset ▸ Finset.mem_insert_self q.1 {q.2}
        have h2 : q.2 ∈ ({p.1, p.2} : Finset α) :=
          hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q.2)
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        have hqne := hne q hq
        rcases q with ⟨a, b⟩
        rcases p with ⟨c, d⟩
        dsimp only at h1 h2 hqne ⊢
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · exact absurd rfl hqne
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl hqne
      · rintro (rfl | rfl)
        · exact ⟨hp, rfl⟩
        · exact ⟨hsym p hp, by rw [Finset.pair_comm]⟩
    rw [heq, Finset.card_pair]
    intro hswap
    exact hne p hp (congrArg Prod.fst hswap)
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]


-- ============================================================
-- Section C: Segment-swap bijection, edge classification, and split witnesses
-- ============================================================

lemma arith_fiber_card_log2 {c k : Nat} (hc : 1 < c) (h2 : 2 * c = 2 ^ k) :
    2 ≤ k ∧ c = 2 ^ (k - 1) ∧ Nat.log2 c + 1 = k := by
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk1 : k = 0 ∨ k = 1 := by omega
    rcases hk1 with rfl | rfl
    · simp at h2
    · simp at h2; omega
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    have hkEq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hkEq, Nat.pow_succ, mul_comm]
  have hc_eq : c = 2 ^ (k - 1) := by omega
  have hlog : Nat.log2 c + 1 = k := by
    rw [hc_eq, Nat.log2_two_pow]
    omega
  exact ⟨hk2, hc_eq, hlog⟩

lemma arith_lt_2m_of_le {r s x : Nat} (hx : x ≤ r + s) :
    2 * x < 2 * (r + s + 1) ∧ 2 * x + 1 < 2 * (r + s + 1) := by
  omega

lemma card_pair_any {α : Type*} (d : DecidableEq α) {a b : α} (hne : a ≠ b) :
    (@Insert.insert α (Finset α) (@Finset.instInsert α d) a {b}).card = 2 := by
  let _ : DecidableEq α := d
  exact Finset.card_pair hne

lemma card_filter_pair_any {α : Type*} (dEq : DecidableEq α) {a b : α} (hne : a ≠ b)
    (P : α → Prop) (dP : DecidablePred P) (da : Decidable (P a)) (db : Decidable (P b)) :
    (@Finset.filter α P dP (@Insert.insert α (Finset α) (@Finset.instInsert α dEq) a {b})).card =
      (@ite Nat (P a) da 1 0) + (@ite Nat (P b) db 1 0) := by
  let _ : DecidableEq α := dEq
  let _ : DecidablePred P := dP
  rw [Finset.card_filter, Finset.sum_pair hne, ite_eq_ite_any (dP a) da, ite_eq_ite_any (dP b) db]

lemma mem_image_any {α β : Type*} (d : DecidableEq β) (f : α → β) (s : Finset α) (y : β) :
    y ∈ @Finset.image α β d f s ↔ ∃ x ∈ s, f x = y :=
  @Finset.mem_image α β d f s y

lemma fin_cast_cancel {a b : Nat} (h : a = b) (i : Fin b) :
    Fin.cast h (Fin.cast h.symm i) = i :=
  Fin.ext rfl

lemma fin_cast_cancel' {a b : Nat} (h : a = b) (i : Fin a) :
    Fin.cast h.symm (Fin.cast h i) = i :=
  Fin.ext rfl

lemma pair_mem_eq_or {α : Type*} (dEq : DecidableEq α) {a b c d : α}
    (h : @Insert.insert α (Finset α) (@Finset.instInsert α dEq) a {b} =
         @Insert.insert α (Finset α) (@Finset.instInsert α dEq) c {d}) :
    a = c ∨ a = d := by
  have hmem : a ∈ @Insert.insert α (Finset α) (@Finset.instInsert α dEq) c {d} := by
    rw [← h]
    exact @Finset.mem_insert_self α dEq a {b}
  rw [@Finset.mem_insert α dEq, Finset.mem_singleton] at hmem
  exact hmem

lemma pair_comm_any {α : Type*} (dEq : DecidableEq α) (a b : α) :
    @Insert.insert α (Finset α) (@Finset.instInsert α dEq) a {b} =
    @Insert.insert α (Finset α) (@Finset.instInsert α dEq) b {a} :=
  @Finset.pair_comm α dEq a b

lemma bool_pair_xor_count (x y b1 b2 : Bool)
    (d1 : Decidable (x = b1 ∧ y = b2))
    (d2 : Decidable (x = !b1 ∧ y = !b2))
    (d3 : Decidable (x = y ↔ (b1 == b2) = true)) :
    (@ite Nat (x = b1 ∧ y = b2) d1 1 0) + (@ite Nat (x = !b1 ∧ y = !b2) d2 1 0) =
    @ite Nat (x = y ↔ (b1 == b2) = true) d3 1 0 := by
  rw [ite_eq_ite_any d1 (Classical.propDecidable _),
      ite_eq_ite_any d2 (Classical.propDecidable _),
      ite_eq_ite_any d3 (Classical.propDecidable _)]
  cases x <;> cases y <;> cases b1 <;> cases b2 <;> simp

lemma bool_one_split_count (x b : Bool)
    (d1 : Decidable (x = b)) (d2 : Decidable (x = !b)) :
    (@ite Nat (x = b) d1 1 0) + (@ite Nat (x = !b) d2 1 0) = 1 := by
  rw [ite_eq_ite_any d1 (Classical.propDecidable _),
      ite_eq_ite_any d2 (Classical.propDecidable _)]
  cases x <;> cases b <;> simp

lemma bool_same_split_count (x b1 b2 : Bool)
    (d1 : Decidable (x = b1 ∧ x = b2)) (d2 : Decidable (x = !b1 ∧ x = !b2)) :
    (@ite Nat (x = b1 ∧ x = b2) d1 1 0) + (@ite Nat (x = !b1 ∧ x = !b2) d2 1 0) =
    if b1 = b2 then 1 else 0 := by
  rw [ite_eq_ite_any d1 (Classical.propDecidable _),
      ite_eq_ite_any d2 (Classical.propDecidable _)]
  cases x <;> cases b1 <;> cases b2 <;> simp

noncomputable def spEmb {L : Nat} (f0 f1 : Fin L → Bool) : Fin (splits f0 f1).card ↪o Nat :=
  (splits f0 f1).orderEmbOfFin rfl

lemma spEmb_mem {L : Nat} {f0 f1 : Fin L → Bool} (i : Fin (splits f0 f1).card) :
    spEmb f0 f1 i ∈ splits f0 f1 :=
  Finset.orderEmbOfFin_mem (splits f0 f1) rfl i

lemma spEmb_isSplit {L : Nat} {f0 f1 : Fin L → Bool} (i : Fin (splits f0 f1).card) :
    isSplit f0 f1 (spEmb f0 f1 i) :=
  mem_splits_iff.mp (spEmb_mem i)

lemma exists_spEmb_of_isSplit {L : Nat} {f0 f1 : Fin L → Bool} {d : Nat}
    (hd : isSplit f0 f1 d) :
    ∃ i : Fin (splits f0 f1).card, spEmb f0 f1 i = d := by
  have hmem : d ∈ (splits f0 f1 : Set Nat) := Finset.mem_coe.mpr (mem_splits_iff.mpr hd)
  rw [← Finset.range_orderEmbOfFin (splits f0 f1) rfl] at hmem
  exact hmem

lemma spEmb_le_iff {L : Nat} {f0 f1 : Fin L → Bool} {i j : Fin (splits f0 f1).card} :
    spEmb f0 f1 i ≤ spEmb f0 f1 j ↔ i ≤ j :=
  (spEmb f0 f1).le_iff_le

noncomputable def segSet {L : Nat} (f0 f1 : Fin L → Bool) (d : Nat) :
    Finset (Fin (splits f0 f1).card) :=
  filterC Finset.univ (fun i => spEmb f0 f1 i < d)

lemma mem_segSet {L : Nat} {f0 f1 : Fin L → Bool} {d : Nat} {i : Fin (splits f0 f1).card} :
    i ∈ segSet f0 f1 d ↔ spEmb f0 f1 i < d := by
  simp only [segSet, mem_filterC, Finset.mem_univ, true_and]

noncomputable def segFlag {L : Nat} (f0 f1 : Fin L → Bool)
    (c : Fin (splits f0 f1).card → Bool) (d : Nat) : Bool :=
  if h : (segSet f0 f1 d).Nonempty then
    c ((segSet f0 f1 d).max' h)
  else
    false

lemma segFlag_zero {L : Nat} (f0 f1 : Fin L → Bool) (c : Fin (splits f0 f1).card → Bool) :
    segFlag f0 f1 c 0 = false := by
  dsimp only [segFlag]
  apply dite_f
  rintro ⟨i, hi⟩
  rw [mem_segSet] at hi
  omega

lemma segFlag_succ_of_not_split {L : Nat} {f0 f1 : Fin L → Bool}
    (c : Fin (splits f0 f1).card → Bool) {d : Nat} (hnot : ¬ isSplit f0 f1 d) :
    segFlag f0 f1 c (d + 1) = segFlag f0 f1 c d := by
  have hset : segSet f0 f1 (d + 1) = segSet f0 f1 d := by
    ext i
    rw [mem_segSet, mem_segSet]
    constructor
    · intro hlt
      by_contra hge
      have hEq : spEmb f0 f1 i = d := by omega
      exact hnot (hEq ▸ spEmb_isSplit i)
    · intro hlt; omega
  dsimp only [segFlag]
  simp only [hset]

lemma segFlag_succ_sp {L : Nat} (f0 f1 : Fin L → Bool) (c : Fin (splits f0 f1).card → Bool)
    (i : Fin (splits f0 f1).card) :
    segFlag f0 f1 c (spEmb f0 f1 i + 1) = c i := by
  have hne : (segSet f0 f1 (spEmb f0 f1 i + 1)).Nonempty :=
    ⟨i, mem_segSet.mpr (Nat.lt_succ_self _)⟩
  have hmax : (segSet f0 f1 (spEmb f0 f1 i + 1)).max' hne = i := by
    apply le_antisymm
    · apply Finset.max'_le
      intro j hj
      rw [mem_segSet] at hj
      exact spEmb_le_iff.mp (Nat.lt_succ_iff.mp hj)
    · exact Finset.le_max' _ i (mem_segSet.mpr (Nat.lt_succ_self _))
  dsimp only [segFlag]
  rw [dite_t hne, hmax]

lemma segFlag_end {L : Nat} {f0 f1 : Fin L → Bool} (hk : 0 < (splits f0 f1).card)
    (c : Fin (splits f0 f1).card → Bool) :
    segFlag f0 f1 c L = c ⟨(splits f0 f1).card - 1, by omega⟩ := by
  have huniv : segSet f0 f1 L = Finset.univ := by
    ext j
    simp only [mem_segSet, Finset.mem_univ, iff_true]
    exact (spEmb_isSplit j).1
  have hne : (segSet f0 f1 L).Nonempty :=
    ⟨⟨(splits f0 f1).card - 1, by omega⟩, by rw [huniv]; exact Finset.mem_univ _⟩
  have hmax : (segSet f0 f1 L).max' hne = ⟨(splits f0 f1).card - 1, by omega⟩ := by
    apply le_antisymm
    · apply Finset.max'_le
      intro j _
      exact Fin.le_def.mpr (by dsimp only; have := j.isLt; omega)
    · exact Finset.le_max' _ _ (by rw [huniv]; exact Finset.mem_univ _)
  dsimp only [segFlag]
  rw [dite_t hne, hmax]

lemma segFlag_not {L : Nat} {f0 f1 : Fin L → Bool} {d : Nat}
    (h : (segSet f0 f1 d).Nonempty) (c : Fin (splits f0 f1).card → Bool) :
    segFlag f0 f1 (fun i => !(c i)) d = !(segFlag f0 f1 c d) := by
  dsimp only [segFlag]
  rw [dite_t h, dite_t h]

lemma f0_eq_f1_of_not_segSet {L : Nat} {f0 f1 : Fin L → Bool} {d : Nat}
    (hnot : ¬ (segSet f0 f1 d).Nonempty) :
    ∀ t : Fin L, t.val < d → f0 t = f1 t := by
  intro t htd
  by_contra hne
  have hex : ∃ u : Nat, ∃ hu : u < L, f0 ⟨u, hu⟩ ≠ f1 ⟨u, hu⟩ := ⟨t.val, t.isLt, hne⟩
  classical
  let u0 := Nat.find hex
  obtain ⟨hu0, hu0ne⟩ := Nat.find_spec hex
  have hu0_le : u0 ≤ t.val := Nat.find_min' hex ⟨t.isLt, hne⟩
  have hprefEq : pref L u0 (Nat.le_of_lt hu0) f0 = pref L u0 (Nat.le_of_lt hu0) f1 := by
    funext k
    have hmin := Nat.find_min hex k.isLt
    push Not at hmin
    exact hmin (by omega)
  have hsp : isSplit f0 f1 u0 := ⟨hu0, by rw [hprefEq], hu0ne⟩
  obtain ⟨i, hi⟩ := exists_spEmb_of_isSplit hsp
  exact hnot ⟨i, mem_segSet.mpr (by omega)⟩

noncomputable def swap0 {L : Nat} (f0 f1 : Fin L → Bool)
    (c : Fin (splits f0 f1).card → Bool) : Fin L → Bool :=
  fun t => if segFlag f0 f1 c (t.val + 1) then f1 t else f0 t

noncomputable def swap1 {L : Nat} (f0 f1 : Fin L → Bool)
    (c : Fin (splits f0 f1).card → Bool) : Fin L → Bool :=
  fun t => if segFlag f0 f1 c (t.val + 1) then f0 t else f1 t

lemma swap0_not {L : Nat} (f0 f1 : Fin L → Bool) (c : Fin (splits f0 f1).card → Bool) :
    swap0 f0 f1 (fun i => !(c i)) = swap1 f0 f1 c := by
  funext t
  dsimp only [swap0, swap1]
  by_cases h : (segSet f0 f1 (t.val + 1)).Nonempty
  · rw [segFlag_not h]
    cases segFlag f0 f1 c (t.val + 1) <;> rfl
  · have hEq : f0 t = f1 t := f0_eq_f1_of_not_segSet h t (Nat.lt_succ_self _)
    have hf1 : segFlag f0 f1 (fun i => !(c i)) (t.val + 1) = false := by
      dsimp only [segFlag]; exact dite_f h
    have hf2 : segFlag f0 f1 c (t.val + 1) = false := by
      dsimp only [segFlag]; exact dite_f h
    rw [hf1, hf2, hEq]

lemma swap1_not {L : Nat} (f0 f1 : Fin L → Bool) (c : Fin (splits f0 f1).card → Bool) :
    swap1 f0 f1 (fun i => !(c i)) = swap0 f0 f1 c := by
  have h := swap0_not f0 f1 (fun i => !(c i))
  have hnn : (fun i => !(!(c i))) = c := by funext i; exact Bool.not_not (c i)
  rw [hnn] at h
  exact h.symm

lemma swap0_at_sp {L : Nat} (f0 f1 : Fin L → Bool) (c : Fin (splits f0 f1).card → Bool)
    (i : Fin (splits f0 f1).card) :
    swap0 f0 f1 c ⟨spEmb f0 f1 i, (spEmb_isSplit i).1⟩ =
      if c i then f1 ⟨spEmb f0 f1 i, (spEmb_isSplit i).1⟩
      else f0 ⟨spEmb f0 f1 i, (spEmb_isSplit i).1⟩ := by
  dsimp only [swap0]
  rw [segFlag_succ_sp]

lemma swap1_at_sp {L : Nat} (f0 f1 : Fin L → Bool) (c : Fin (splits f0 f1).card → Bool)
    (i : Fin (splits f0 f1).card) :
    swap1 f0 f1 c ⟨spEmb f0 f1 i, (spEmb_isSplit i).1⟩ =
      if c i then f0 ⟨spEmb f0 f1 i, (spEmb_isSplit i).1⟩
      else f1 ⟨spEmb f0 f1 i, (spEmb_isSplit i).1⟩ := by
  dsimp only [swap1]
  rw [segFlag_succ_sp]

lemma swap0_inj {L : Nat} {f0 f1 : Fin L → Bool} {c1 c2 : Fin (splits f0 f1).card → Bool}
    (h : swap0 f0 f1 c1 = swap0 f0 f1 c2) : c1 = c2 := by
  funext i
  have hval := congrFun h ⟨spEmb f0 f1 i, (spEmb_isSplit i).1⟩
  rw [swap0_at_sp, swap0_at_sp] at hval
  have hne := (spEmb_isSplit i).2.2
  cases h1 : c1 i <;> cases h2 : c2 i <;> simp_all

lemma swap0_ne_swap1 {L : Nat} {f0 f1 : Fin L → Bool} (hk : 0 < (splits f0 f1).card)
    (c : Fin (splits f0 f1).card → Bool) :
    swap0 f0 f1 c ≠ swap1 f0 f1 c := by
  intro hEq
  let i0 : Fin (splits f0 f1).card := ⟨0, hk⟩
  have hval := congrFun hEq ⟨spEmb f0 f1 i0, (spEmb_isSplit i0).1⟩
  rw [swap0_at_sp, swap1_at_sp] at hval
  have hne := (spEmb_isSplit i0).2.2
  cases hc : c i0 <;> rw [hc] at hval
  · exact hne hval
  · exact hne hval.symm

lemma prefState_swap {L : Nat} (f0 f1 : Fin L → Bool) (c : Fin (splits f0 f1).card → Bool) :
    ∀ d (hd : d ≤ L),
      prefState d (pref L d hd (swap0 f0 f1 c)) =
        (if segFlag f0 f1 c d then prefState d (pref L d hd f1)
         else prefState d (pref L d hd f0)) ∧
      prefState d (pref L d hd (swap1 f0 f1 c)) =
        (if segFlag f0 f1 c d then prefState d (pref L d hd f0)
         else prefState d (pref L d hd f1)) := by
  intro d
  induction d with
  | zero =>
      intro hd
      rw [segFlag_zero]
      exact ⟨rfl, rfl⟩
  | succ d ih =>
      intro hd
      obtain ⟨ih0, ih1⟩ := ih (by omega)
      have hs0 : prefState (d + 1) (pref L (d + 1) hd (swap0 f0 f1 c)) =
          let st := prefState d (pref L d (by omega) (swap0 f0 f1 c))
          if swap0 f0 f1 c ⟨d, by omega⟩ then (st.1 + 1, st.2.1, true)
          else (st.1, st.2.1 + 1, false) := rfl
      have hs1 : prefState (d + 1) (pref L (d + 1) hd (swap1 f0 f1 c)) =
          let st := prefState d (pref L d (by omega) (swap1 f0 f1 c))
          if swap1 f0 f1 c ⟨d, by omega⟩ then (st.1 + 1, st.2.1, true)
          else (st.1, st.2.1 + 1, false) := rfl
      have hf0s : prefState (d + 1) (pref L (d + 1) hd f0) =
          let st := prefState d (pref L d (by omega) f0)
          if f0 ⟨d, by omega⟩ then (st.1 + 1, st.2.1, true)
          else (st.1, st.2.1 + 1, false) := rfl
      have hf1s : prefState (d + 1) (pref L (d + 1) hd f1) =
          let st := prefState d (pref L d (by omega) f1)
          if f1 ⟨d, by omega⟩ then (st.1 + 1, st.2.1, true)
          else (st.1, st.2.1 + 1, false) := rfl
      by_cases hsp : isSplit f0 f1 d
      · have hstEq : prefState d (pref L d (by omega) f0) =
            prefState d (pref L d (by omega) f1) := hsp.2.1
        have hst0 : prefState d (pref L d (by omega) (swap0 f0 f1 c)) =
            prefState d (pref L d (by omega) f0) := by
          rw [ih0, hstEq]; cases segFlag f0 f1 c d <;> rfl
        have hst1 : prefState d (pref L d (by omega) (swap1 f0 f1 c)) =
            prefState d (pref L d (by omega) f0) := by
          rw [ih1, hstEq]; cases segFlag f0 f1 c d <;> rfl
        rw [hs0, hs1, hst0, hst1]
        dsimp only [swap0, swap1]
        rcases Bool.eq_false_or_eq_true (segFlag f0 f1 c (d + 1)) with hfl | hfl
        · simp only [hfl, ↓reduceIte]
          rw [hf0s, hf1s, ← hstEq]; exact ⟨rfl, rfl⟩
        · simp only [hfl, Bool.false_eq_true, ↓reduceIte]
          rw [hf0s, hf1s, ← hstEq]; exact ⟨rfl, rfl⟩
      · have hflEq : segFlag f0 f1 c (d + 1) = segFlag f0 f1 c d :=
          segFlag_succ_of_not_split c hsp
        rw [hs0, hs1, ih0, ih1]
        dsimp only [swap0, swap1]
        rcases Bool.eq_false_or_eq_true (segFlag f0 f1 c d) with hfl | hfl
        · have hfl1 : segFlag f0 f1 c (d + 1) = true := hflEq.trans hfl
          simp only [hfl, hfl1, ↓reduceIte]
          rw [hf0s, hf1s]; exact ⟨rfl, rfl⟩
        · have hfl1 : segFlag f0 f1 c (d + 1) = false := hflEq.trans hfl
          simp only [hfl, hfl1, Bool.false_eq_true, ↓reduceIte]
          rw [hf0s, hf1s]; exact ⟨rfl, rfl⟩

lemma prefState_swap_at_sp {L : Nat} (f0 f1 : Fin L → Bool) (c : Fin (splits f0 f1).card → Bool)
    (i : Fin (splits f0 f1).card) :
    prefState (spEmb f0 f1 i) (pref L (spEmb f0 f1 i) (Nat.le_of_lt (spEmb_isSplit i).1) (swap0 f0 f1 c)) =
      prefState (spEmb f0 f1 i) (pref L (spEmb f0 f1 i) (Nat.le_of_lt (spEmb_isSplit i).1) f0) ∧
    prefState (spEmb f0 f1 i) (pref L (spEmb f0 f1 i) (Nat.le_of_lt (spEmb_isSplit i).1) (swap1 f0 f1 c)) =
      prefState (spEmb f0 f1 i) (pref L (spEmb f0 f1 i) (Nat.le_of_lt (spEmb_isSplit i).1) f0) := by
  have hsw := prefState_swap f0 f1 c (spEmb f0 f1 i) (Nat.le_of_lt (spEmb_isSplit i).1)
  have hst := (spEmb_isSplit i).2.1
  rw [hsw.1, hsw.2, hst]
  cases segFlag f0 f1 c (spEmb f0 f1 i) <;> exact ⟨rfl, rfl⟩

lemma prefState_swap_end_fst {r s : Nat} {f0 f1 : Fin (r + s) → Bool}
    (hf0 : (prefState (r + s) f0).1 = r) (hf1 : (prefState (r + s) f1).1 = r)
    (c : Fin (splits f0 f1).card → Bool) :
    (prefState (r + s) (swap0 f0 f1 c)).1 = r ∧
    (prefState (r + s) (swap1 f0 f1 c)).1 = r := by
  have hsw := prefState_swap f0 f1 c (r + s) le_rfl
  change prefState (r + s) (swap0 f0 f1 c) = _ ∧ prefState (r + s) (swap1 f0 f1 c) = _ at hsw
  rw [hsw.1, hsw.2]
  cases segFlag f0 f1 c (r + s)
  · exact ⟨hf0, hf1⟩
  · exact ⟨hf1, hf0⟩

lemma stepPair_swap {r s : Nat} (f0 f1 : Fin (r + s) → Bool)
    (c : Fin (splits f0 f1).card → Bool) (d : Fin (r + s)) :
    stepPair r s d.val (pref (r + s) (d.val + 1) (by omega) (swap0 f0 f1 c)) =
      (if segFlag f0 f1 c (d.val + 1)
       then stepPair r s d.val (pref (r + s) (d.val + 1) (by omega) f1)
       else stepPair r s d.val (pref (r + s) (d.val + 1) (by omega) f0)) ∧
    stepPair r s d.val (pref (r + s) (d.val + 1) (by omega) (swap1 f0 f1 c)) =
      (if segFlag f0 f1 c (d.val + 1)
       then stepPair r s d.val (pref (r + s) (d.val + 1) (by omega) f0)
       else stepPair r s d.val (pref (r + s) (d.val + 1) (by omega) f1)) := by
  rw [stepPair_pref_fin, stepPair_pref_fin, stepPair_pref_fin, stepPair_pref_fin]
  have hsw := prefState_swap f0 f1 c d.val (by omega)
  by_cases hsp : isSplit f0 f1 d.val
  · have hstEq : prefState d.val (pref (r + s) d.val (by omega) f0) =
        prefState d.val (pref (r + s) d.val (by omega) f1) := hsp.2.1
    have hst0 : prefState d.val (pref (r + s) d.val (by omega) (swap0 f0 f1 c)) =
        prefState d.val (pref (r + s) d.val (by omega) f0) := by
      rw [hsw.1, hstEq]; cases segFlag f0 f1 c d.val <;> rfl
    have hst1 : prefState d.val (pref (r + s) d.val (by omega) (swap1 f0 f1 c)) =
        prefState d.val (pref (r + s) d.val (by omega) f0) := by
      rw [hsw.2, hstEq]; cases segFlag f0 f1 c d.val <;> rfl
    dsimp only
    rw [hst0, hst1, ← hstEq]
    dsimp only [swap0, swap1]
    rcases Bool.eq_false_or_eq_true (segFlag f0 f1 c (d.val + 1)) with hfl | hfl
    · simp only [hfl, ↓reduceIte, and_self]
    · simp only [hfl, Bool.false_eq_true, ↓reduceIte, and_self]
  · have hflEq : segFlag f0 f1 c (d.val + 1) = segFlag f0 f1 c d.val :=
      segFlag_succ_of_not_split c hsp
    dsimp only
    rw [hsw.1, hsw.2]
    dsimp only [swap0, swap1]
    rcases Bool.eq_false_or_eq_true (segFlag f0 f1 c d.val) with hfl | hfl
    · have hfl1 : segFlag f0 f1 c (d.val + 1) = true := hflEq.trans hfl
      simp only [hfl, hfl1, ↓reduceIte, and_self]
    · have hfl1 : segFlag f0 f1 c (d.val + 1) = false := hflEq.trans hfl
      simp only [hfl, hfl1, Bool.false_eq_true, ↓reduceIte, and_self]

lemma endPair_swap {r s : Nat} (f0 f1 : Fin (r + s) → Bool)
    (c : Fin (splits f0 f1).card → Bool) :
    endPair r s (swap0 f0 f1 c) =
      (if segFlag f0 f1 c (r + s) then endPair r s f1 else endPair r s f0) ∧
    endPair r s (swap1 f0 f1 c) =
      (if segFlag f0 f1 c (r + s) then endPair r s f0 else endPair r s f1) := by
  have hsw := prefState_swap f0 f1 c (r + s) le_rfl
  change prefState (r + s) (swap0 f0 f1 c) = _ ∧ prefState (r + s) (swap1 f0 f1 c) = _ at hsw
  dsimp only [endPair]
  rw [hsw.1, hsw.2]
  cases segFlag f0 f1 c (r + s) <;> exact ⟨rfl, rfl⟩

lemma pathH_swap_sum {r s : Nat} (f0 f1 : Fin (r + s) → Bool)
    (c : Fin (splits f0 f1).card → Bool) (e : Nat × Nat) :
    pathH r s (toList (swap0 f0 f1 c)) e + pathH r s (toList (swap1 f0 f1 c)) e =
      pathH r s (toList f0) e + pathH r s (toList f1) e := by
  rw [pathH_toList_eq_sum, pathH_toList_eq_sum, pathH_toList_eq_sum, pathH_toList_eq_sum]
  have hsum :
      (∑ d : Fin (r + s),
        ((if e = stepPair r s d.val (pref (r + s) (d.val + 1) (by omega) (swap0 f0 f1 c)) then 1 else 0) +
         (if e = stepPair r s d.val (pref (r + s) (d.val + 1) (by omega) (swap1 f0 f1 c)) then 1 else 0))) =
      ∑ d : Fin (r + s),
        ((if e = stepPair r s d.val (pref (r + s) (d.val + 1) (by omega) f0) then 1 else 0) +
         (if e = stepPair r s d.val (pref (r + s) (d.val + 1) (by omega) f1) then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro d _
    have hsp := stepPair_swap f0 f1 c d
    rw [hsp.1, hsp.2]
    cases segFlag f0 f1 c (d.val + 1)
    · rfl
    · exact Nat.add_comm _ _
  have hend :
      (if e = endPair r s (swap0 f0 f1 c) then 1 else 0) +
      (if e = endPair r s (swap1 f0 f1 c) then 1 else 0) =
      (if e = endPair r s f0 then 1 else 0) +
      (if e = endPair r s f1 then 1 else 0) := by
    have he := endPair_swap f0 f1 c
    rw [he.1, he.2]
    cases segFlag f0 f1 c (r + s)
    · rfl
    · exact Nat.add_comm _ _
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  omega

noncomputable def swapW {L : Nat} (f0 f1 : Fin L → Bool)
    (c : Fin (splits f0 f1).card → Bool) : Fin 2 → Fin L → Bool :=
  fun u => if u = 0 then swap0 f0 f1 c else swap1 f0 f1 c

lemma swapW_surj_goodPrefixes {r s : Nat} (hr : 0 < r) (hs : 0 < s)
    {f0 f1 : Fin (r + s) → Bool}
    (hf0 : (prefState (r + s) f0).1 = r) (hf1 : (prefState (r + s) f1).1 = r) :
    let H := fun p => pathH r s (toList f0) p + pathH r s (toList f1) p
    ∀ W ∈ goodPrefixes r s 2 H (r + s),
      ∃ c : Fin (splits f0 f1).card → Bool, W = swapW f0 f1 c := by
  intro H
  let W0 : Fin 2 → List Bool := fun u => if u = 0 then toList f0 else toList f1
  have hW0mem : ∀ u, W0 u ∈ suffPaths r s := by
    intro u; fin_cases u
    · exact (toList_mem_suffPaths_iff f0).mpr hf0
    · exact (toList_mem_suffPaths_iff f1).mpr hf1
  have hW0H : ∀ x y, H (x, y) = ∑ u : Fin 2, pathH r s (W0 u) (x, y) := by
    intro x y; rw [Fin.sum_univ_two]; rfl
  have hv := sum_validFlow_of_pool hr hs H W0 hW0mem hW0H
  have hsub : (Finset.univ : Finset (Fin (splits f0 f1).card → Bool)).image (swapW f0 f1) ⊆
      goodPrefixes r s 2 H (r + s) := by
    intro W hW
    rcases Finset.mem_image.mp hW with ⟨c, _, rfl⟩
    rw [mem_goodPrefixes, goodPrefix_iff_realizes hr hs hv]
    have hend := prefState_swap_end_fst hf0 hf1 c
    refine ⟨?_, ?_⟩
    · intro u; fin_cases u
      · exact (toList_mem_suffPaths_iff _).mpr hend.1
      · exact (toList_mem_suffPaths_iff _).mpr hend.2
    · intro x y
      rw [Fin.sum_univ_two]
      exact (pathH_swap_sum f0 f1 c (x, y)).symm
  have hinj : Function.Injective (swapW f0 f1) := by
    intro c1 c2 hEq
    have h0 : swapW f0 f1 c1 0 = swapW f0 f1 c2 0 := congrFun hEq 0
    exact swap0_inj h0
  have hcard_eq : ((Finset.univ : Finset (Fin (splits f0 f1).card → Bool)).image (swapW f0 f1)).card =
      (goodPrefixes r s 2 H (r + s)).card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, card_goodPrefixes_two hr hs hf0 hf1]
  have hEq_set : (Finset.univ : Finset (Fin (splits f0 f1).card → Bool)).image (swapW f0 f1) =
      goodPrefixes r s 2 H (r + s) :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
  intro W hW
  rw [← hEq_set] at hW
  rcases Finset.mem_image.mp hW with ⟨c, _, rfl⟩
  exact ⟨c, rfl⟩

lemma pathH_eq_zero_or_one {r s : Nat} {w : List Bool} (hw : w ∈ suffPaths r s) (p : Nat × Nat) :
    pathH r s w p = 0 ∨ pathH r s w p = 1 := by
  rcases p with ⟨x, y⟩
  rw [pathH_eq_mate_ind hw x y]
  by_cases h : ∃ z : Fin (2 * (r + s + 1)), z.val = 2 * x ∧ (pathMate r s w z).val = 2 * y + 1
  · rw [ite_t h]; exact Or.inr rfl
  · rw [ite_f h]; exact Or.inl rfl

lemma pathH_toList_eq_zero_iff {r s : Nat} (f : Fin (r + s) → Bool) (e : Nat × Nat) :
    pathH r s (toList f) e = 0 ↔
      (∀ d : Fin (r + s), e ≠ stepPair r s d.val (pref (r + s) (d.val + 1) (by omega) f)) ∧
      e ≠ endPair r s f := by
  rw [pathH_toList_eq_sum, Nat.add_eq_zero_iff, Finset.sum_eq_zero_iff]
  constructor
  · rintro ⟨hsum, hend⟩
    refine ⟨fun d => ?_, ?_⟩
    · intro hEq
      have h1 := hsum d (Finset.mem_univ d)
      rw [ite_t hEq] at h1
      exact Nat.one_ne_zero h1
    · intro hEq
      rw [ite_t hEq] at hend
      exact Nat.one_ne_zero hend
  · rintro ⟨hstep, hend⟩
    refine ⟨fun d _ => ite_f (hstep d), ite_f hend⟩

lemma pathH_toList_eq_one_cases {r s : Nat} (f : Fin (r + s) → Bool) (e : Nat × Nat)
    (h1 : pathH r s (toList f) e = 1) :
    ((∀ d : Fin (r + s), e ≠ stepPair r s d.val (pref (r + s) (d.val + 1) (by omega) f)) ∧
     e = endPair r s f) ∨
    (∃ d0 : Fin (r + s),
      e = stepPair r s d0.val (pref (r + s) (d0.val + 1) (by omega) f) ∧
      (∀ d : Fin (r + s), d ≠ d0 → e ≠ stepPair r s d.val (pref (r + s) (d.val + 1) (by omega) f)) ∧
      e ≠ endPair r s f) := by
  rw [pathH_toList_eq_sum] at h1
  by_cases hend : e = endPair r s f
  · left
    rw [ite_t hend] at h1
    have hsum0 : (∑ d : Fin (r + s),
        if e = stepPair r s d.val (pref (r + s) (d.val + 1) (by omega) f) then 1 else 0) = 0 := by
      omega
    rw [Finset.sum_eq_zero_iff] at hsum0
    refine ⟨fun d hEq => ?_, hend⟩
    have := hsum0 d (Finset.mem_univ d)
    rw [ite_t hEq] at this
    exact Nat.one_ne_zero this
  · right
    rw [ite_f hend, add_zero] at h1
    have hex : ∃ d0 : Fin (r + s),
        e = stepPair r s d0.val (pref (r + s) (d0.val + 1) (by omega) f) := by
      by_contra hnone
      push Not at hnone
      have h0 : (∑ d : Fin (r + s),
          if e = stepPair r s d.val (pref (r + s) (d.val + 1) (by omega) f) then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro d _
        exact ite_f (hnone d)
      omega
    rcases hex with ⟨d0, hd0⟩
    refine ⟨d0, hd0, ?_, hend⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d0), ite_t hd0] at h1
    have hrest0 : (∑ d ∈ Finset.univ.erase d0,
        if e = stepPair r s d.val (pref (r + s) (d.val + 1) (by omega) f) then 1 else 0) = 0 := by
      omega
    rw [Finset.sum_eq_zero_iff] at hrest0
    intro d hne hEq
    have := hrest0 d (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ d⟩)
    rw [ite_t hEq] at this
    exact Nat.one_ne_zero this

lemma pathH_swap_of_H_eq_one {r s : Nat}
    {f0 f1 : Fin (r + s) → Bool}
    (hk : 0 < (splits f0 f1).card)
    {e : Nat × Nat}
    (h1 : pathH r s (toList f0) e + pathH r s (toList f1) e = 1) :
    ∃ (i : Fin (splits f0 f1).card) (b : Bool),
      ∀ c : Fin (splits f0 f1).card → Bool,
        (pathH r s (toList (swap0 f0 f1 c)) e = 1 ↔ c i = b) ∧
        (pathH r s (toList (swap1 f0 f1 c)) e = 1 ↔ c i = !b) := by
  have hpair_iff : ∀ (i : Fin (splits f0 f1).card) (b : Bool),
      (∀ c, pathH r s (toList (swap0 f0 f1 c)) e = 1 ↔ c i = b) →
      ∀ c, (pathH r s (toList (swap0 f0 f1 c)) e = 1 ↔ c i = b) ∧
           (pathH r s (toList (swap1 f0 f1 c)) e = 1 ↔ c i = !b) := by
    intro i b h0 c
    refine ⟨h0 c, ?_⟩
    have hsum := pathH_swap_sum f0 f1 c e
    rw [h1] at hsum
    have h0c := h0 c
    constructor
    · intro h1c
      have h0ne : pathH r s (toList (swap0 f0 f1 c)) e ≠ 1 := by omega
      have hcne : c i ≠ b := fun hEq => h0ne (h0c.mpr hEq)
      cases hc : c i <;> cases b <;> simp_all
    · intro hcnot
      have hcne : c i ≠ b := by cases hc : c i <;> cases b <;> simp_all
      have h0ne : pathH r s (toList (swap0 f0 f1 c)) e ≠ 1 := fun hEq => hcne (h0c.mp hEq)
      omega
  have hcases : (pathH r s (toList f0) e = 1 ∧ pathH r s (toList f1) e = 0) ∨
      (pathH r s (toList f0) e = 0 ∧ pathH r s (toList f1) e = 1) := by omega
  rcases hcases with ⟨hf0_1, hf1_0⟩ | ⟨hf0_0, hf1_1⟩
  · obtain ⟨hf1_step, hf1_end⟩ := (pathH_toList_eq_zero_iff f1 e).mp hf1_0
    rcases pathH_toList_eq_one_cases f0 e hf0_1 with ⟨hf0_step, hf0_end⟩ | ⟨d0, hd0, hf0_other, hf0_end⟩
    · refine ⟨⟨(splits f0 f1).card - 1, by omega⟩, false, hpair_iff _ _ fun c => ?_⟩
      rw [pathH_toList_eq_sum]
      have hsum0 : (∑ d : Fin (r + s),
          if e = stepPair r s d.val (pref (r + s) (d.val + 1) (by omega) (swap0 f0 f1 c))
          then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero; intro d _
        rw [(stepPair_swap f0 f1 c d).1]
        cases segFlag f0 f1 c (d.val + 1)
        · exact ite_f (hf0_step d)
        · exact ite_f (hf1_step d)
      rw [hsum0, zero_add, (endPair_swap f0 f1 c).1, segFlag_end hk]
      cases c ⟨(splits f0 f1).card - 1, by omega⟩
      · simp [hf0_end]
      · simp [hf1_end]
    · have hne_seg : (segSet f0 f1 (d0.val + 1)).Nonempty := by
        by_contra hnot
        have hprefEq : pref (r + s) (d0.val + 1) (by omega) f0 =
            pref (r + s) (d0.val + 1) (by omega) f1 := by
          funext t
          exact f0_eq_f1_of_not_segSet hnot ⟨t.val, by omega⟩ t.isLt
        have hstEq : stepPair r s d0.val (pref (r + s) (d0.val + 1) (by omega) f0) =
            stepPair r s d0.val (pref (r + s) (d0.val + 1) (by omega) f1) := by rw [hprefEq]
        exact hf1_step d0 (hd0.trans hstEq)
      let i0 := (segSet f0 f1 (d0.val + 1)).max' hne_seg
      refine ⟨i0, false, hpair_iff _ _ fun c => ?_⟩
      rw [pathH_toList_eq_sum]
      have hend0 : (if e = endPair r s (swap0 f0 f1 c) then 1 else 0) = 0 := by
        rw [(endPair_swap f0 f1 c).1]
        cases segFlag f0 f1 c (r + s)
        · exact ite_f hf0_end
        · exact ite_f hf1_end
      rw [hend0, add_zero, Finset.sum_eq_single d0]
      · rw [(stepPair_swap f0 f1 c d0).1]
        have hfl : segFlag f0 f1 c (d0.val + 1) = c i0 := by
          dsimp only [segFlag, i0]; exact dite_t hne_seg
        rw [hfl]
        cases c i0
        · simp [hd0]
        · simp [hf1_step d0]
      · intro d _ hne
        rw [(stepPair_swap f0 f1 c d).1]
        cases segFlag f0 f1 c (d.val + 1)
        · exact ite_f (hf0_other d hne)
        · exact ite_f (hf1_step d)
      · intro h; exact absurd (Finset.mem_univ _) h
  · obtain ⟨hf0_step, hf0_end⟩ := (pathH_toList_eq_zero_iff f0 e).mp hf0_0
    rcases pathH_toList_eq_one_cases f1 e hf1_1 with ⟨hf1_step, hf1_end⟩ | ⟨d0, hd0, hf1_other, hf1_end⟩
    · refine ⟨⟨(splits f0 f1).card - 1, by omega⟩, true, hpair_iff _ _ fun c => ?_⟩
      rw [pathH_toList_eq_sum]
      have hsum0 : (∑ d : Fin (r + s),
          if e = stepPair r s d.val (pref (r + s) (d.val + 1) (by omega) (swap0 f0 f1 c))
          then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero; intro d _
        rw [(stepPair_swap f0 f1 c d).1]
        cases segFlag f0 f1 c (d.val + 1)
        · exact ite_f (hf0_step d)
        · exact ite_f (hf1_step d)
      rw [hsum0, zero_add, (endPair_swap f0 f1 c).1, segFlag_end hk]
      cases c ⟨(splits f0 f1).card - 1, by omega⟩
      · simp [hf0_end]
      · simp [hf1_end]
    · have hne_seg : (segSet f0 f1 (d0.val + 1)).Nonempty := by
        by_contra hnot
        have hprefEq : pref (r + s) (d0.val + 1) (by omega) f0 =
            pref (r + s) (d0.val + 1) (by omega) f1 := by
          funext t
          exact f0_eq_f1_of_not_segSet hnot ⟨t.val, by omega⟩ t.isLt
        have hstEq : stepPair r s d0.val (pref (r + s) (d0.val + 1) (by omega) f0) =
            stepPair r s d0.val (pref (r + s) (d0.val + 1) (by omega) f1) := by rw [hprefEq]
        exact hf0_step d0 (hd0.trans hstEq.symm)
      let i0 := (segSet f0 f1 (d0.val + 1)).max' hne_seg
      refine ⟨i0, true, hpair_iff _ _ fun c => ?_⟩
      rw [pathH_toList_eq_sum]
      have hend0 : (if e = endPair r s (swap0 f0 f1 c) then 1 else 0) = 0 := by
        rw [(endPair_swap f0 f1 c).1]
        cases segFlag f0 f1 c (r + s)
        · exact ite_f hf0_end
        · exact ite_f hf1_end
      rw [hend0, add_zero, Finset.sum_eq_single d0]
      · rw [(stepPair_swap f0 f1 c d0).1]
        have hfl : segFlag f0 f1 c (d0.val + 1) = c i0 := by
          dsimp only [segFlag, i0]; exact dite_t hne_seg
        rw [hfl]
        cases c i0
        · simp [hf0_step d0]
        · simp [hd0]
      · intro d _ hne
        rw [(stepPair_swap f0 f1 c d).1]
        cases segFlag f0 f1 c (d.val + 1)
        · exact ite_f (hf0_step d)
        · exact ite_f (hf1_other d hne)
      · intro h; exact absurd (Finset.mem_univ _) h

lemma canonical_split_edge {r s : Nat} (hr : 0 < r) (hs : 0 < s)
    {f0 f1 : Fin (r + s) → Bool}
    (hf0 : (prefState (r + s) f0).1 = r) (hf1 : (prefState (r + s) f1).1 = r)
    (i : Fin (splits f0 f1).card) :
    ∃ (u v : Nat) (b : Bool), u ≤ r + s ∧ v ≤ r + s ∧
      ∀ c : Fin (splits f0 f1).card → Bool,
        (pathH r s (toList (swap0 f0 f1 c)) (u, v) = 1 ↔ c i = b) ∧
        (pathH r s (toList (swap1 f0 f1 c)) (u, v) = 1 ↔ c i = !b) := by
  let d := spEmb f0 f1 i
  have hsp : isSplit f0 f1 d := spEmb_isSplit i
  rcases hsp with ⟨hd, hstEq, hbitNe⟩
  by_cases hd0 : d = 0
  · refine ⟨0, 0, f1 ⟨0, by omega⟩, Nat.zero_le _, Nat.zero_le _, fun c => ?_⟩
    have hend := prefState_swap_end_fst hf0 hf1 c
    rw [pathH_toList_zero_zero hr hs hend.1, pathH_toList_zero_zero hr hs hend.2]
    have hidx : (⟨0, by omega⟩ : Fin (r + s)) = ⟨d, hd⟩ := Fin.ext hd0.symm
    have hs0 : swap0 f0 f1 c ⟨0, by omega⟩ = if c i then f1 ⟨0, by omega⟩ else f0 ⟨0, by omega⟩ := by
      rw [hidx]; exact swap0_at_sp f0 f1 c i
    have hs1 : swap1 f0 f1 c ⟨0, by omega⟩ = if c i then f0 ⟨0, by omega⟩ else f1 ⟨0, by omega⟩ := by
      rw [hidx]; exact swap1_at_sp f0 f1 c i
    have hne0 : f0 ⟨0, by omega⟩ ≠ f1 ⟨0, by omega⟩ := by rw [hidx]; exact hbitNe
    rw [hs0, hs1]
    cases hc : c i <;> cases hb0 : f0 ⟨0, by omega⟩ <;> cases hb1 : f1 ⟨0, by omega⟩ <;> simp_all
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
    let st := prefState d (pref (r + s) d (by omega) f0)
    have hsum : st.1 + st.2.1 = d := prefState_sum d (pref (r + s) d (by omega) f0)
    have hpos := prefState_pos hdpos (pref (r + s) d (by omega) f0)
    have hbd0 := stepPair_bounds hr hs hf0 ⟨d, hd⟩
    have hbd1 := stepPair_bounds hr hs hf1 ⟨d, hd⟩
    dsimp only at hbd0 hbd1
    have hlt_r : st.1 < r := by
      cases hb0 : f0 ⟨d, hd⟩
      · have hb1 : f1 ⟨d, hd⟩ = true := by cases hb1 : f1 ⟨d, hd⟩ <;> simp_all
        have h1 := hbd1.2.2.1 hb1
        rw [← hstEq] at h1; exact h1
      · exact hbd0.2.2.1 hb0
    have hlt_s : st.2.1 < s := by
      cases hb0 : f0 ⟨d, hd⟩
      · exact hbd0.2.2.2 hb0
      · have hb1 : f1 ⟨d, hd⟩ = false := by cases hb1 : f1 ⟨d, hd⟩ <;> simp_all
        have h1 := hbd1.2.2.2 hb1
        rw [← hstEq] at h1; exact h1
    cases hisL : st.2.2 with
    | true =>
        have ha_pos : 0 < st.1 := hpos.1 hisL
        let t := st.1 - 1
        let j := st.2.1
        have ht : t < r := by omega
        have hj : j < s := by omega
        have htd : t + 1 + j = d := by omega
        have hst_mk : st = (t + 1, j, true) := Prod.ext (by omega) (Prod.ext rfl hisL)
        refine ⟨t + 1, r + s - j, f0 ⟨d, hd⟩, by omega, by omega, fun c => ?_⟩
        have hend := prefState_swap_end_fst hf0 hf1 c
        rw [pathH_toList_leftOut hr hs hend.1 ht hj, pathH_toList_leftOut hr hs hend.2 ht hj]
        have hsw_st := prefState_swap_at_sp f0 f1 c i
        have hst0 : prefState (t + 1 + j) (pref (r + s) (t + 1 + j) (by omega) (swap0 f0 f1 c)) =
            (t + 1, j, true) := by
          rw [prefState_pref_congr (by omega) (by omega) htd (swap0 f0 f1 c), hsw_st.1, ← hst_mk]
        have hst1 : prefState (t + 1 + j) (pref (r + s) (t + 1 + j) (by omega) (swap1 f0 f1 c)) =
            (t + 1, j, true) := by
          rw [prefState_pref_congr (by omega) (by omega) htd (swap1 f0 f1 c), hsw_st.2, ← hst_mk]
        have hidx : (⟨t + 1 + j, by omega⟩ : Fin (r + s)) = ⟨d, hd⟩ := Fin.ext htd
        rw [hst0, hst1, hidx, swap0_at_sp, swap1_at_sp]
        cases hc : c i <;> cases hb0 : f0 ⟨d, hd⟩ <;> cases hb1 : f1 ⟨d, hd⟩ <;> simp_all
    | false =>
        have hb_pos : 0 < st.2.1 := hpos.2 hisL
        let t := st.2.1 - 1
        let a := st.1
        have ht : t < s := by omega
        have ha : a < r := by omega
        have htd : a + t + 1 = d := by omega
        have hst_mk : st = (a, t + 1, false) := Prod.ext rfl (Prod.ext (by dsimp only; omega) hisL)
        refine ⟨r + s - t, a, f1 ⟨d, hd⟩, by omega, by omega, fun c => ?_⟩
        have hend := prefState_swap_end_fst hf0 hf1 c
        rw [pathH_toList_rightOut hr hs hend.1 ht ha, pathH_toList_rightOut hr hs hend.2 ht ha]
        have hsw_st := prefState_swap_at_sp f0 f1 c i
        have hst0 : prefState (a + t + 1) (pref (r + s) (a + t + 1) (by omega) (swap0 f0 f1 c)) =
            (a, t + 1, false) := by
          rw [prefState_pref_congr (by omega) (by omega) htd (swap0 f0 f1 c), hsw_st.1, ← hst_mk]
        have hst1 : prefState (a + t + 1) (pref (r + s) (a + t + 1) (by omega) (swap1 f0 f1 c)) =
            (a, t + 1, false) := by
          rw [prefState_pref_congr (by omega) (by omega) htd (swap1 f0 f1 c), hsw_st.2, ← hst_mk]
        have hidx : (⟨a + t + 1, by omega⟩ : Fin (r + s)) = ⟨d, hd⟩ := Fin.ext htd
        rw [hst0, hst1, hidx, swap0_at_sp, swap1_at_sp]
        cases hc : c i <;> cases hb0 : f0 ⟨d, hd⟩ <;> cases hb1 : f1 ⟨d, hd⟩ <;> simp_all

lemma pathMate_eq_iff_pathH {r s : Nat} {w : List Bool} (hw : w ∈ suffPaths r s)
    (u v : Fin (2 * (r + s + 1))) :
    pathMate r s w u = v ↔
      (u.val % 2 = 0 ∧ v.val % 2 = 1 ∧ pathH r s w (u.val / 2, v.val / 2) = 1) ∨
      (u.val % 2 = 1 ∧ v.val % 2 = 0 ∧ pathH r s w (v.val / 2, u.val / 2) = 1) := by
  have hind := pathMate_ind_eq_pathH hw u v
  by_cases h01 : u.val % 2 = 0 ∧ v.val % 2 = 1
  · rw [ite_t h01] at hind
    constructor
    · intro hEq
      left
      refine ⟨h01.1, h01.2, ?_⟩
      rw [ite_t hEq] at hind
      exact hind.symm
    · rintro (⟨_, _, h1⟩ | ⟨hu1, _, _⟩)
      · rw [h1] at hind
        by_contra hne
        rw [ite_f hne] at hind
        exact Nat.zero_ne_one hind
      · omega
  · rw [ite_f h01] at hind
    by_cases h10 : u.val % 2 = 1 ∧ v.val % 2 = 0
    · rw [ite_t h10] at hind
      constructor
      · intro hEq
        right
        refine ⟨h10.1, h10.2, ?_⟩
        rw [ite_t hEq] at hind
        exact hind.symm
      · rintro (⟨hu0, _, _⟩ | ⟨_, _, h1⟩)
        · omega
        · rw [h1] at hind
          by_contra hne
          rw [ite_f hne] at hind
          exact Nat.zero_ne_one hind
    · rw [ite_f h10] at hind
      constructor
      · intro hEq
        rw [ite_t hEq] at hind
        exact absurd hind Nat.one_ne_zero
      · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩)
        · exact absurd ⟨h1, h2⟩ h01
        · exact absurd ⟨h1, h2⟩ h10

lemma edge_classify {r s : Nat}
    {f0 f1 : Fin (r + s) → Bool}
    (hf0 : (prefState (r + s) f0).1 = r) (hf1 : (prefState (r + s) f1).1 = r)
    (hk : 0 < (splits f0 f1).card)
    (e : Fin (2 * (r + s + 1)) × Fin (2 * (r + s + 1))) :
    (∀ c : Fin (splits f0 f1).card → Bool,
      pathMate r s (toList (swap0 f0 f1 c)) e.1 ≠ e.2 ∧
      pathMate r s (toList (swap1 f0 f1 c)) e.1 ≠ e.2) ∨
    (∀ c : Fin (splits f0 f1).card → Bool,
      pathMate r s (toList (swap0 f0 f1 c)) e.1 = e.2 ∧
      pathMate r s (toList (swap1 f0 f1 c)) e.1 = e.2) ∨
    (∃ (i : Fin (splits f0 f1).card) (b : Bool),
      ∀ c : Fin (splits f0 f1).card → Bool,
        (pathMate r s (toList (swap0 f0 f1 c)) e.1 = e.2 ↔ c i = b) ∧
        (pathMate r s (toList (swap1 f0 f1 c)) e.1 = e.2 ↔ c i = !b)) := by
  have hw0 : toList f0 ∈ suffPaths r s := (toList_mem_suffPaths_iff f0).mpr hf0
  have hw1 : toList f1 ∈ suffPaths r s := (toList_mem_suffPaths_iff f1).mpr hf1
  have hsw_mem : ∀ c, toList (swap0 f0 f1 c) ∈ suffPaths r s ∧
      toList (swap1 f0 f1 c) ∈ suffPaths r s := fun c =>
    let hend := prefState_swap_end_fst hf0 hf1 c
    ⟨(toList_mem_suffPaths_iff _).mpr hend.1, (toList_mem_suffPaths_iff _).mpr hend.2⟩
  have hby_pair : ∀ (xy : Nat × Nat),
      (∀ c, (pathMate r s (toList (swap0 f0 f1 c)) e.1 = e.2 ↔
              pathH r s (toList (swap0 f0 f1 c)) xy = 1) ∧
            (pathMate r s (toList (swap1 f0 f1 c)) e.1 = e.2 ↔
              pathH r s (toList (swap1 f0 f1 c)) xy = 1)) →
      (∀ c, pathMate r s (toList (swap0 f0 f1 c)) e.1 ≠ e.2 ∧
            pathMate r s (toList (swap1 f0 f1 c)) e.1 ≠ e.2) ∨
      (∀ c, pathMate r s (toList (swap0 f0 f1 c)) e.1 = e.2 ∧
            pathMate r s (toList (swap1 f0 f1 c)) e.1 = e.2) ∨
      (∃ (i : Fin (splits f0 f1).card) (b : Bool),
        ∀ c, (pathMate r s (toList (swap0 f0 f1 c)) e.1 = e.2 ↔ c i = b) ∧
             (pathMate r s (toList (swap1 f0 f1 c)) e.1 = e.2 ↔ c i = !b)) := by
    intro xy hiff
    rcases pathH_eq_zero_or_one hw0 xy with h0a | h0a <;>
    rcases pathH_eq_zero_or_one hw1 xy with h1a | h1a
    · left
      intro c
      have hsum := pathH_swap_sum f0 f1 c xy
      rw [h0a, h1a] at hsum
      exact ⟨fun hm => by have := (hiff c).1.mp hm; omega,
             fun hm => by have := (hiff c).2.mp hm; omega⟩
    · right; right
      obtain ⟨i, b, hib⟩ := pathH_swap_of_H_eq_one hk (show pathH r s (toList f0) xy + pathH r s (toList f1) xy = 1 by omega)
      exact ⟨i, b, fun c => ⟨(hiff c).1.trans (hib c).1, (hiff c).2.trans (hib c).2⟩⟩
    · right; right
      obtain ⟨i, b, hib⟩ := pathH_swap_of_H_eq_one hk (show pathH r s (toList f0) xy + pathH r s (toList f1) xy = 1 by omega)
      exact ⟨i, b, fun c => ⟨(hiff c).1.trans (hib c).1, (hiff c).2.trans (hib c).2⟩⟩
    · right; left
      intro c
      have hsum := pathH_swap_sum f0 f1 c xy
      rw [h0a, h1a] at hsum
      have hb0 := pathH_eq_zero_or_one (hsw_mem c).1 xy
      have hb1 := pathH_eq_zero_or_one (hsw_mem c).2 xy
      exact ⟨(hiff c).1.mpr (by omega), (hiff c).2.mpr (by omega)⟩
  by_cases h01 : e.1.val % 2 = 0 ∧ e.2.val % 2 = 1
  · apply hby_pair (e.1.val / 2, e.2.val / 2)
    intro c
    constructor
    · rw [pathMate_eq_iff_pathH (hsw_mem c).1]; simp [h01]
    · rw [pathMate_eq_iff_pathH (hsw_mem c).2]; simp [h01]
  · by_cases h10 : e.1.val % 2 = 1 ∧ e.2.val % 2 = 0
    · apply hby_pair (e.2.val / 2, e.1.val / 2)
      intro c
      constructor
      · rw [pathMate_eq_iff_pathH (hsw_mem c).1]; simp [h10]
      · rw [pathMate_eq_iff_pathH (hsw_mem c).2]; simp [h10]
    · left
      intro c
      constructor
      · intro hEq
        rw [pathMate_eq_iff_pathH (hsw_mem c).1] at hEq
        rcases hEq with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
        · exact h01 ⟨h1, h2⟩
        · exact h10 ⟨h1, h2⟩
      · intro hEq
        rw [pathMate_eq_iff_pathH (hsw_mem c).2] at hEq
        rcases hEq with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
        · exact h01 ⟨h1, h2⟩
        · exact h10 ⟨h1, h2⟩

lemma cast_fin_zero {a b : Nat} (ha : 0 < a) (hb : 0 < b) (h : a = b) :
    Fin.cast h ⟨0, ha⟩ = ⟨0, hb⟩ :=
  Fin.ext rfl



lemma fiber_code_thm : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ r s : Nat,
  let m := r+s+1
  let n := 2*m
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
  let Layout := Fin n → Fin n
  let pairs := layouts.product layouts
  let hits := fun (p : Layout × Layout) (x y : Fin n) =>
    (if p.1 x = y then 1 else 0 : Nat) + (if p.2 x = y then 1 else 0)
  let Edge := Fin n × Fin n
  let Query := Edge × Edge
  let read := fun (w : Finset Layout) (q : Query) =>
    (if w.card = 1 then 2 else 1) *
      (w.filter (fun M => M q.1.1 = q.1.2 ∧ M q.2.1 = q.2.2)).card
  ∀ p ∈ pairs,
    let fiber := (pairs.filter (fun q => ∀ x y, hits p x y = hits q x y)).image
      (fun q => ({q.1,q.2} : Finset Layout))
    1 < fiber.card →
    let Bit := Fin (Nat.log2 fiber.card + 1)
    let words := (Finset.univ : Finset (Bit → Bool)).filter (fun v => v 0 = false)
    ∃ code : Finset Layout → Bit → Bool,
      let realizes := fun (q : Query) (i j : Bit) (sign : Bool) =>
        ∀ w ∈ fiber, read w q = if (code w i = code w j ↔ sign = true) then 1 else 0
      fiber.image code = words ∧
      (∀ w ∈ fiber, ∀ v ∈ fiber, code w = code v → w = v) ∧
      (∀ q : Query, (∃ c : Nat, ∀ w ∈ fiber, read w q = c) ∨
        ∃ i j sign, i ≠ j ∧ realizes q i j sign) ∧
      (∀ i j : Bit, i ≠ j → ∃ q sign, realizes q i j sign) := by
  intro r s m n b sites singles starts layouts Layout pairs hits Edge Query read p hp fiber hfiber Bit words
  have hsingles : ∀ x : Fin n, x ∈ singles ↔ x.val = 0 ∨ x.val = 2 * r + 1 := by
    intro x
    simp only [singles, sites, b, Finset.mem_filter, Finset.mem_univ, true_and]
  have hstarts : ∀ u : Fin n, u ∈ starts ↔
      (0 < u.val ∧ u.val < 2 * r + 1 ∧ u.val % 2 = 1) ∨
      (2 * r + 1 < u.val ∧ u.val % 2 = 0) := by
    intro u
    simp only [starts, sites, b, Finset.mem_filter, Finset.mem_univ, true_and]
  have hlay_surj : ∀ mate, mate ∈ layouts →
      ∃ w ∈ PEqualNP.Outside.L_lib_2080.suffPaths r s,
        PEqualNP.Outside.L_lib_2080.pathMate r s w = mate := by
    intro mate hm
    rw [PEqualNP.Outside.L_lib_2080.mem_filter_any] at hm
    rcases hm.2 with ⟨hinv, hnc, her⟩
    have her' : ∀ D : Finset (Fin n), D.Nonempty → (∀ x, x ∈ D ↔ mate x ∈ D) →
        2 ≤ (D ∩ singles).card + (PEqualNP.Outside.L_lib_2080.filterC starts
          (fun x => ∃ y : Fin n, y.val = x.val + 1 ∧ ¬ (x ∈ D ↔ y ∈ D))).card := by
      intro D hDne hDcl
      have h2 := her D hDne hDcl
      refine le_trans h2 (Nat.add_le_add ?_ ?_)
      · exact le_of_eq (PEqualNP.Outside.L_lib_2080.card_eq_of_mem_iff fun x =>
          (PEqualNP.Outside.L_lib_2080.mem_inter_any _ D singles x).trans
            (PEqualNP.Outside.L_lib_2080.mem_inter_any _ D singles x).symm)
      · exact le_of_eq (PEqualNP.Outside.L_lib_2080.card_eq_of_mem_iff fun x => by
          rw [PEqualNP.Outside.L_lib_2080.mem_filter_any _ starts,
            PEqualNP.Outside.L_lib_2080.mem_filterC])
    exact PEqualNP.Outside.L_lib_2080.mate_surj singles starts hsingles hstarts mate hinv hnc her'
  have hlay_valid : ∀ w ∈ PEqualNP.Outside.L_lib_2080.suffPaths r s,
      PEqualNP.Outside.L_lib_2080.pathMate r s w ∈ layouts := by
    intro w hw
    rw [PEqualNP.Outside.L_lib_2080.mem_filter_any]
    refine ⟨PEqualNP.Outside.L_lib_2080.mem_univ_any _ _, ?_⟩
    have hv := PEqualNP.Outside.L_lib_2080.pathMate_valid hw singles starts hsingles hstarts
    refine ⟨hv.1, hv.2.1, ?_⟩
    intro D hDne hDcl
    have h2 := hv.2.2 D hDne hDcl
    refine le_trans h2 (Nat.add_le_add ?_ ?_)
    · exact le_of_eq (PEqualNP.Outside.L_lib_2080.card_eq_of_mem_iff fun x =>
        (PEqualNP.Outside.L_lib_2080.mem_inter_any _ D singles x).trans
          (PEqualNP.Outside.L_lib_2080.mem_inter_any _ D singles x).symm)
    · exact le_of_eq (PEqualNP.Outside.L_lib_2080.card_eq_of_mem_iff fun x => by
        rw [PEqualNP.Outside.L_lib_2080.mem_filterC,
          PEqualNP.Outside.L_lib_2080.mem_filter_any _ starts])
  have hhits_diag : ∀ p0 q : Layout × Layout, p0.1 = p0.2 → (∀ x y, hits p0 x y = hits q x y) →
      q = p0 := by
    intro p0 q hp0 hEq
    have h1 : q.1 = p0.1 := by
      funext x
      have hx := hEq x (p0.1 x)
      dsimp only [hits] at hx
      rw [← hp0, PEqualNP.Outside.L_lib_2080.ite_t rfl] at hx
      by_contra hne
      rw [PEqualNP.Outside.L_lib_2080.ite_f hne] at hx
      by_cases h2 : q.2 x = p0.1 x
      · rw [PEqualNP.Outside.L_lib_2080.ite_t h2] at hx; exact Nat.noConfusion (Nat.succ.inj hx)
      · rw [PEqualNP.Outside.L_lib_2080.ite_f h2] at hx; exact Nat.noConfusion hx
    have h2 : q.2 = p0.2 := by
      funext x
      have hx := hEq x (p0.2 x)
      dsimp only [hits] at hx
      rw [hp0, PEqualNP.Outside.L_lib_2080.ite_t rfl] at hx
      by_contra hne
      rw [PEqualNP.Outside.L_lib_2080.ite_f hne] at hx
      by_cases h1' : q.1 x = p0.2 x
      · rw [PEqualNP.Outside.L_lib_2080.ite_t h1'] at hx; exact Nat.noConfusion (Nat.succ.inj hx)
      · rw [PEqualNP.Outside.L_lib_2080.ite_f h1'] at hx; exact Nat.noConfusion hx
    exact Prod.ext h1 h2
  have hhits_iff_pathH2 : ∀ (w1 w2 v1 v2 : List Bool),
      w1 ∈ PEqualNP.Outside.L_lib_2080.suffPaths r s →
      w2 ∈ PEqualNP.Outside.L_lib_2080.suffPaths r s →
      v1 ∈ PEqualNP.Outside.L_lib_2080.suffPaths r s →
      v2 ∈ PEqualNP.Outside.L_lib_2080.suffPaths r s →
      ((∀ x y, hits (PEqualNP.Outside.L_lib_2080.pathMate r s w1,
                     PEqualNP.Outside.L_lib_2080.pathMate r s w2) x y =
               hits (PEqualNP.Outside.L_lib_2080.pathMate r s v1,
                     PEqualNP.Outside.L_lib_2080.pathMate r s v2) x y) ↔
       ∀ a b, PEqualNP.Outside.L_lib_2080.pathH r s w1 (a, b) +
              PEqualNP.Outside.L_lib_2080.pathH r s w2 (a, b) =
              PEqualNP.Outside.L_lib_2080.pathH r s v1 (a, b) +
              PEqualNP.Outside.L_lib_2080.pathH r s v2 (a, b)) := by
    intro w1 w2 v1 v2 hw1 hw2 hv1 hv2
    let W1 : Fin 2 → List Bool := fun t => if t = 0 then w1 else w2
    let W2 : Fin 2 → List Bool := fun t => if t = 0 then v1 else v2
    have hW1_0 : W1 0 = w1 := rfl
    have hW1_1 : W1 1 = w2 := rfl
    have hW2_0 : W2 0 = v1 := rfl
    have hW2_1 : W2 1 = v2 := rfl
    have hW1 : ∀ t, W1 t ∈ PEqualNP.Outside.L_lib_2080.suffPaths r s := by
      intro t; fin_cases t; exact hw1; exact hw2
    have hW2 : ∀ t, W2 t ∈ PEqualNP.Outside.L_lib_2080.suffPaths r s := by
      intro t; fin_cases t; exact hv1; exact hv2
    have hiff := PEqualNP.Outside.L_lib_2080.pool_hits_iff_pathH hW1 hW2
    have hlhs : (∀ x y, hits (PEqualNP.Outside.L_lib_2080.pathMate r s w1,
                              PEqualNP.Outside.L_lib_2080.pathMate r s w2) x y =
                        hits (PEqualNP.Outside.L_lib_2080.pathMate r s v1,
                              PEqualNP.Outside.L_lib_2080.pathMate r s v2) x y) ↔
        (∀ u v : Fin n,
          (Finset.univ.filter (fun t : Fin 2 => PEqualNP.Outside.L_lib_2080.pathMate r s (W1 t) u = v)).card =
          (Finset.univ.filter (fun t : Fin 2 => PEqualNP.Outside.L_lib_2080.pathMate r s (W2 t) u = v)).card) := by
      constructor <;> intro hA u v
      · have hu := hA u v
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_two, Fin.sum_univ_two,
            hW1_0, hW1_1, hW2_0, hW2_1]
        dsimp only [hits] at hu
        exact (PEqualNP.Outside.L_lib_2080.add_ite_eq_add_ite_any _ _ _ _).trans
          (hu.trans (PEqualNP.Outside.L_lib_2080.add_ite_eq_add_ite_any _ _ _ _))
      · have hu := hA u v
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_two, Fin.sum_univ_two,
            hW1_0, hW1_1, hW2_0, hW2_1] at hu
        dsimp only [hits]
        exact (PEqualNP.Outside.L_lib_2080.add_ite_eq_add_ite_any _ _ _ _).trans
          (hu.trans (PEqualNP.Outside.L_lib_2080.add_ite_eq_add_ite_any _ _ _ _))
    have hrhs : (∀ a b, ∑ t : Fin 2, PEqualNP.Outside.L_lib_2080.pathH r s (W1 t) (a, b) =
                        ∑ t : Fin 2, PEqualNP.Outside.L_lib_2080.pathH r s (W2 t) (a, b)) ↔
        (∀ a b, PEqualNP.Outside.L_lib_2080.pathH r s w1 (a, b) +
                PEqualNP.Outside.L_lib_2080.pathH r s w2 (a, b) =
                PEqualNP.Outside.L_lib_2080.pathH r s v1 (a, b) +
                PEqualNP.Outside.L_lib_2080.pathH r s v2 (a, b)) := by
      constructor <;> intro hA a b
      · have hab := hA a b; rw [Fin.sum_univ_two, Fin.sum_univ_two] at hab; exact hab
      · rw [Fin.sum_univ_two, Fin.sum_univ_two]; exact hA a b
    exact hlhs.trans (hiff.trans hrhs)
  -- Step 1: p.1 ≠ p.2, 0 < r, 0 < s, and extract f0, f1
  have hpne : p.1 ≠ p.2 := by
    intro hdiag
    have hQ : @Finset.filter (Layout × Layout) (fun q => ∀ x y, hits p x y = hits q x y)
        (fun _ => Classical.propDecidable _) pairs = {p} := by
      ext q
      rw [PEqualNP.Outside.L_lib_2080.mem_filter_any, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hEq⟩; exact hhits_diag p q hdiag hEq
      · rintro rfl; exact ⟨hp, fun _ _ => rfl⟩
    have hcard1 : fiber.card = 1 := by
      dsimp only [fiber]
      rw [PEqualNP.Outside.L_lib_2080.filter_eq_filter_any pairs _ _ (fun _ => Classical.propDecidable _),
          hQ, PEqualNP.Outside.L_lib_2080.card_image_singleton_any]
    rw [hcard1] at hfiber
    exact Nat.lt_irrefl 1 hfiber
  have hp_mem : p.1 ∈ layouts ∧ p.2 ∈ layouts := by
    dsimp only [pairs] at hp
    exact PEqualNP.Outside.L_lib_2080.mem_product_finset.mp hp
  obtain ⟨w0, hw0, hmw0⟩ := hlay_surj p.1 hp_mem.1
  obtain ⟨w1, hw1, hmw1⟩ := hlay_surj p.2 hp_mem.2
  have hdeg : ¬ (r = 0 ∨ s = 0) := by
    intro h0
    apply hpne
    rw [← hmw0, ← hmw1]
    congr 1
    rcases h0 with rfl | rfl
    · rw [PEqualNP.Outside.L_lib_2080.mem_suffPaths_zero_left.mp hw0,
          PEqualNP.Outside.L_lib_2080.mem_suffPaths_zero_left.mp hw1]
    · rw [PEqualNP.Outside.L_lib_2080.mem_suffPaths_zero_right.mp hw0,
          PEqualNP.Outside.L_lib_2080.mem_suffPaths_zero_right.mp hw1]
  have hr : 0 < r := Nat.pos_of_ne_zero (fun h0 => hdeg (Or.inl h0))
  have hs : 0 < s := Nat.pos_of_ne_zero (fun h0 => hdeg (Or.inr h0))
  obtain ⟨f0, hf0_list⟩ := PEqualNP.Outside.L_lib_2080.toList_surj w0
    (PEqualNP.Outside.L_lib_2080.suffPaths_length hw0)
  obtain ⟨f1, hf1_list⟩ := PEqualNP.Outside.L_lib_2080.toList_surj w1
    (PEqualNP.Outside.L_lib_2080.suffPaths_length hw1)
  have hf0 : (PEqualNP.Outside.L_lib_2080.prefState (r + s) f0).1 = r :=
    (PEqualNP.Outside.L_lib_2080.toList_mem_suffPaths_iff f0).mp (hf0_list.symm ▸ hw0)
  have hf1 : (PEqualNP.Outside.L_lib_2080.prefState (r + s) f1).1 = r :=
    (PEqualNP.Outside.L_lib_2080.toList_mem_suffPaths_iff f1).mp (hf1_list.symm ▸ hw1)
  have hp_eq_pair : p = (PEqualNP.Outside.L_lib_2080.pathMate r s (PEqualNP.Outside.L_lib_2080.toList f0),
                         PEqualNP.Outside.L_lib_2080.pathMate r s (PEqualNP.Outside.L_lib_2080.toList f1)) :=
    Prod.ext (by rw [hf0_list, hmw0]) (by rw [hf1_list, hmw1])
  -- Step 2: 2 * fiber.card = 2 ^ k, so k ≥ 2 and Nat.log2 fiber.card + 1 = k
  let H : Nat × Nat → Nat := fun xy =>
    PEqualNP.Outside.L_lib_2080.pathH r s (PEqualNP.Outside.L_lib_2080.toList f0) xy +
    PEqualNP.Outside.L_lib_2080.pathH r s (PEqualNP.Outside.L_lib_2080.toList f1) xy
  let Q := @Finset.filter (Layout × Layout) (fun q => ∀ x y, hits p x y = hits q x y)
    (fun _ => Classical.propDecidable _) pairs
  have hQ_ne : ∀ q ∈ Q, q.1 ≠ q.2 := by
    intro q hq hqeq
    rw [PEqualNP.Outside.L_lib_2080.mem_filter_any] at hq
    have hpeq := hhits_diag q p hqeq (fun x y => (hq.2 x y).symm)
    exact hpne (by rw [hpeq]; exact hqeq)
  have hQ_sym : ∀ q ∈ Q, (q.2, q.1) ∈ Q := by
    intro q hq
    rw [PEqualNP.Outside.L_lib_2080.mem_filter_any] at hq ⊢
    rcases hq with ⟨hqpair, hqhits⟩
    dsimp only [pairs] at hqpair ⊢
    rw [PEqualNP.Outside.L_lib_2080.mem_product_finset] at hqpair ⊢
    refine ⟨⟨hqpair.2, hqpair.1⟩, fun x y => ?_⟩
    rw [hqhits x y]
    dsimp only [hits]
    exact Nat.add_comm _ _
  have h2fiber : Q.card = 2 * fiber.card :=
    @PEqualNP.Outside.L_lib_2080.card_image_pair_two_to_one Layout
      (fun a b => Classical.propDecidable (a = b))
      (fun a b => Classical.propDecidable (a = b)) Q hQ_ne hQ_sym
  let W0 : Fin 2 → List Bool := fun u =>
    if u = 0 then PEqualNP.Outside.L_lib_2080.toList f0 else PEqualNP.Outside.L_lib_2080.toList f1
  have hW0mem : ∀ u, W0 u ∈ PEqualNP.Outside.L_lib_2080.suffPaths r s := by
    intro u; fin_cases u
    · exact (PEqualNP.Outside.L_lib_2080.toList_mem_suffPaths_iff f0).mpr hf0
    · exact (PEqualNP.Outside.L_lib_2080.toList_mem_suffPaths_iff f1).mpr hf1
  have hW0H : ∀ x y, H (x, y) = ∑ u : Fin 2, PEqualNP.Outside.L_lib_2080.pathH r s (W0 u) (x, y) := by
    intro x y; rw [Fin.sum_univ_two]; rfl
  have hv := PEqualNP.Outside.L_lib_2080.sum_validFlow_of_pool hr hs H W0 hW0mem hW0H
  have hbij : Q.card = (PEqualNP.Outside.L_lib_2080.goodPrefixes r s 2 H (r + s)).card := by
    symm
    apply Finset.card_bij
      (fun (W : Fin 2 → Fin (r + s) → Bool) _ =>
        (PEqualNP.Outside.L_lib_2080.pathMate r s (PEqualNP.Outside.L_lib_2080.toList (W 0)),
         PEqualNP.Outside.L_lib_2080.pathMate r s (PEqualNP.Outside.L_lib_2080.toList (W 1))))
    · intro W hW
      rw [PEqualNP.Outside.L_lib_2080.mem_goodPrefixes] at hW
      obtain ⟨hWmem, hWH⟩ := (PEqualNP.Outside.L_lib_2080.goodPrefix_iff_realizes hr hs hv W).mp hW
      rw [PEqualNP.Outside.L_lib_2080.mem_filter_any]
      refine ⟨?_, ?_⟩
      · dsimp only [pairs]
        rw [PEqualNP.Outside.L_lib_2080.mem_product_finset]
        exact ⟨hlay_valid _ (hWmem 0), hlay_valid _ (hWmem 1)⟩
      · rw [hp_eq_pair, hhits_iff_pathH2 _ _ _ _ (hf0_list.symm ▸ hw0) (hf1_list.symm ▸ hw1) (hWmem 0) (hWmem 1)]
        intro a b
        have hab := hWH a b
        rw [Fin.sum_univ_two] at hab
        exact hab
    · intro W1 hW1 W2 hW2 hEq
      rw [PEqualNP.Outside.L_lib_2080.mem_goodPrefixes] at hW1 hW2
      have h1 := ((PEqualNP.Outside.L_lib_2080.goodPrefix_iff_realizes hr hs hv W1).mp hW1).1
      have h2 := ((PEqualNP.Outside.L_lib_2080.goodPrefix_iff_realizes hr hs hv W2).mp hW2).1
      have hpEq := Prod.mk.inj hEq
      funext u
      fin_cases u
      · exact PEqualNP.Outside.L_lib_2080.toList_inj
          (PEqualNP.Outside.L_lib_2080.pathMate_inj (h1 0) (h2 0) hpEq.1)
      · exact PEqualNP.Outside.L_lib_2080.toList_inj
          (PEqualNP.Outside.L_lib_2080.pathMate_inj (h1 1) (h2 1) hpEq.2)
    · intro q hq
      rw [PEqualNP.Outside.L_lib_2080.mem_filter_any] at hq
      rcases hq with ⟨hqpair, hqhits⟩
      dsimp only [pairs] at hqpair
      rw [PEqualNP.Outside.L_lib_2080.mem_product_finset] at hqpair
      obtain ⟨v0, hv0, hmv0⟩ := hlay_surj q.1 hqpair.1
      obtain ⟨v1, hv1, hmv1⟩ := hlay_surj q.2 hqpair.2
      obtain ⟨g0, hg0⟩ := PEqualNP.Outside.L_lib_2080.toList_surj v0
        (PEqualNP.Outside.L_lib_2080.suffPaths_length hv0)
      obtain ⟨g1, hg1⟩ := PEqualNP.Outside.L_lib_2080.toList_surj v1
        (PEqualNP.Outside.L_lib_2080.suffPaths_length hv1)
      let W : Fin 2 → Fin (r + s) → Bool := fun u => if u = 0 then g0 else g1
      have hW_0 : W 0 = g0 := rfl
      have hW_1 : W 1 = g1 := rfl
      refine ⟨W, ?_, ?_⟩
      · rw [PEqualNP.Outside.L_lib_2080.mem_goodPrefixes,
            PEqualNP.Outside.L_lib_2080.goodPrefix_iff_realizes hr hs hv W]
        refine ⟨by intro u; fin_cases u; exact hg0.symm ▸ hv0; exact hg1.symm ▸ hv1, ?_⟩
        intro a b
        rw [Fin.sum_univ_two, hW_0, hW_1, hg0, hg1]
        have hqhits' : ∀ x y,
            hits (PEqualNP.Outside.L_lib_2080.pathMate r s (PEqualNP.Outside.L_lib_2080.toList f0),
                  PEqualNP.Outside.L_lib_2080.pathMate r s (PEqualNP.Outside.L_lib_2080.toList f1)) x y =
            hits (PEqualNP.Outside.L_lib_2080.pathMate r s v0,
                  PEqualNP.Outside.L_lib_2080.pathMate r s v1) x y := by
          rw [← hp_eq_pair, hmv0, hmv1]; exact hqhits
        exact (hhits_iff_pathH2 _ _ _ _ (hf0_list.symm ▸ hw0) (hf1_list.symm ▸ hw1) hv0 hv1).mp hqhits' a b
      · rw [hW_0, hW_1, hg0, hg1, hmv0, hmv1]
  have h2pow : 2 * fiber.card = 2 ^ (PEqualNP.Outside.L_lib_2080.splits f0 f1).card := by
    rw [← h2fiber, hbij, PEqualNP.Outside.L_lib_2080.card_goodPrefixes_two hr hs hf0 hf1]
  let k := (PEqualNP.Outside.L_lib_2080.splits f0 f1).card
  obtain ⟨hk2, _, hBitEq⟩ := PEqualNP.Outside.L_lib_2080.arith_fiber_card_log2 hfiber h2pow
  have hk_pos : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_two hk2
  -- Step 3: Parameterize fiber by c : Fin k → Bool via wordOf c = {M0 c, M1 c}
  let M0 : (Fin k → Bool) → Layout := fun c =>
    PEqualNP.Outside.L_lib_2080.pathMate r s
      (PEqualNP.Outside.L_lib_2080.toList (PEqualNP.Outside.L_lib_2080.swap0 f0 f1 c))
  let M1 : (Fin k → Bool) → Layout := fun c =>
    PEqualNP.Outside.L_lib_2080.pathMate r s
      (PEqualNP.Outside.L_lib_2080.toList (PEqualNP.Outside.L_lib_2080.swap1 f0 f1 c))
  have hM_mem : ∀ c : Fin k → Bool,
      PEqualNP.Outside.L_lib_2080.toList (PEqualNP.Outside.L_lib_2080.swap0 f0 f1 c) ∈
        PEqualNP.Outside.L_lib_2080.suffPaths r s ∧
      PEqualNP.Outside.L_lib_2080.toList (PEqualNP.Outside.L_lib_2080.swap1 f0 f1 c) ∈
        PEqualNP.Outside.L_lib_2080.suffPaths r s := fun c =>
    let hend := PEqualNP.Outside.L_lib_2080.prefState_swap_end_fst hf0 hf1 c
    ⟨(PEqualNP.Outside.L_lib_2080.toList_mem_suffPaths_iff _).mpr hend.1,
     (PEqualNP.Outside.L_lib_2080.toList_mem_suffPaths_iff _).mpr hend.2⟩
  have hM0_not : ∀ c : Fin k → Bool, M0 (fun i => !(c i)) = M1 c := by
    intro c; dsimp only [M0, M1]; rw [PEqualNP.Outside.L_lib_2080.swap0_not]
  have hM1_not : ∀ c : Fin k → Bool, M1 (fun i => !(c i)) = M0 c := by
    intro c; dsimp only [M0, M1]; rw [PEqualNP.Outside.L_lib_2080.swap1_not]
  have hM_ne : ∀ c : Fin k → Bool, M0 c ≠ M1 c := by
    intro c hEq
    exact PEqualNP.Outside.L_lib_2080.swap0_ne_swap1 hk_pos c
      (PEqualNP.Outside.L_lib_2080.toList_inj
        (PEqualNP.Outside.L_lib_2080.pathMate_inj (hM_mem c).1 (hM_mem c).2 hEq))
  have hM0_inj : ∀ c1 c2 : Fin k → Bool, M0 c1 = M0 c2 → c1 = c2 := by
    intro c1 c2 hEq
    exact PEqualNP.Outside.L_lib_2080.swap0_inj
      (PEqualNP.Outside.L_lib_2080.toList_inj
        (PEqualNP.Outside.L_lib_2080.pathMate_inj (hM_mem c1).1 (hM_mem c2).1 hEq))
  let wordOf : (Fin k → Bool) → Finset Layout := fun c =>
    @Insert.insert Layout (Finset Layout)
      (@Finset.instInsert Layout (fun a b => Classical.propDecidable (a = b))) (M0 c) {M1 c}
  have hword_not : ∀ c : Fin k → Bool, wordOf (fun i => !(c i)) = wordOf c := by
    intro c; dsimp only [wordOf]; rw [hM0_not, hM1_not]
    exact PEqualNP.Outside.L_lib_2080.pair_comm_any _ (M1 c) (M0 c)
  have hword_eq_iff : ∀ c1 c2 : Fin k → Bool,
      wordOf c1 = wordOf c2 ↔ c1 = c2 ∨ c1 = (fun i => !(c2 i)) := by
    intro c1 c2
    constructor
    · intro hEq
      rcases PEqualNP.Outside.L_lib_2080.pair_mem_eq_or _ hEq with h1 | h2
      · exact Or.inl (hM0_inj c1 c2 h1)
      · rw [← hM0_not c2] at h2
        exact Or.inr (hM0_inj c1 (fun i => !(c2 i)) h2)
    · rintro (rfl | rfl)
      · rfl
      · exact hword_not c2
  have hword_mem : ∀ c : Fin k → Bool, wordOf c ∈ fiber := by
    intro c
    dsimp only [fiber]
    rw [PEqualNP.Outside.L_lib_2080.mem_image_any]
    refine ⟨(M0 c, M1 c), ?_, PEqualNP.Outside.L_lib_2080.pair_finset_eq_any _ _ (M0 c) (M1 c)⟩
    rw [PEqualNP.Outside.L_lib_2080.mem_filter_any]
    refine ⟨?_, ?_⟩
    · dsimp only [pairs]
      rw [PEqualNP.Outside.L_lib_2080.mem_product_finset]
      exact ⟨hlay_valid _ (hM_mem c).1, hlay_valid _ (hM_mem c).2⟩
    · rw [hp_eq_pair, hhits_iff_pathH2 _ _ _ _ (hf0_list.symm ▸ hw0) (hf1_list.symm ▸ hw1) (hM_mem c).1 (hM_mem c).2]
      intro a b
      exact (PEqualNP.Outside.L_lib_2080.pathH_swap_sum f0 f1 c (a, b)).symm
  have hword_surj : ∀ w ∈ fiber, ∃ c : Fin k → Bool, c ⟨0, hk_pos⟩ = false ∧ wordOf c = w := by
    intro w hw
    dsimp only [fiber] at hw
    rcases (PEqualNP.Outside.L_lib_2080.mem_image_any _ _ _ _).mp hw with ⟨q, hq, rfl⟩
    rw [PEqualNP.Outside.L_lib_2080.mem_filter_any] at hq
    rcases hq with ⟨hqpair, hqhits⟩
    dsimp only [pairs] at hqpair
    rw [PEqualNP.Outside.L_lib_2080.mem_product_finset] at hqpair
    obtain ⟨v0, hv0, hmv0⟩ := hlay_surj q.1 hqpair.1
    obtain ⟨v1, hv1, hmv1⟩ := hlay_surj q.2 hqpair.2
    obtain ⟨g0, hg0⟩ := PEqualNP.Outside.L_lib_2080.toList_surj v0
      (PEqualNP.Outside.L_lib_2080.suffPaths_length hv0)
    obtain ⟨g1, hg1⟩ := PEqualNP.Outside.L_lib_2080.toList_surj v1
      (PEqualNP.Outside.L_lib_2080.suffPaths_length hv1)
    let W : Fin 2 → Fin (r + s) → Bool := fun u => if u = 0 then g0 else g1
    have hW_0 : W 0 = g0 := rfl
    have hW_1 : W 1 = g1 := rfl
    have hWmem : W ∈ PEqualNP.Outside.L_lib_2080.goodPrefixes r s 2 H (r + s) := by
      rw [PEqualNP.Outside.L_lib_2080.mem_goodPrefixes,
          PEqualNP.Outside.L_lib_2080.goodPrefix_iff_realizes hr hs hv W]
      refine ⟨by intro u; fin_cases u; exact hg0.symm ▸ hv0; exact hg1.symm ▸ hv1, ?_⟩
      intro a b
      rw [Fin.sum_univ_two, hW_0, hW_1, hg0, hg1]
      have hqhits' : ∀ x y,
          hits (PEqualNP.Outside.L_lib_2080.pathMate r s (PEqualNP.Outside.L_lib_2080.toList f0),
                PEqualNP.Outside.L_lib_2080.pathMate r s (PEqualNP.Outside.L_lib_2080.toList f1)) x y =
          hits (PEqualNP.Outside.L_lib_2080.pathMate r s v0,
                PEqualNP.Outside.L_lib_2080.pathMate r s v1) x y := by
        rw [← hp_eq_pair, hmv0, hmv1]; exact hqhits
      exact (hhits_iff_pathH2 _ _ _ _ (hf0_list.symm ▸ hw0) (hf1_list.symm ▸ hw1) hv0 hv1).mp hqhits' a b
    obtain ⟨c, hWc⟩ := PEqualNP.Outside.L_lib_2080.swapW_surj_goodPrefixes hr hs hf0 hf1 W hWmem
    have hg0_eq : g0 = PEqualNP.Outside.L_lib_2080.swap0 f0 f1 c := by
      have := congrFun hWc 0; rw [hW_0] at this; exact this
    have hg1_eq : g1 = PEqualNP.Outside.L_lib_2080.swap1 f0 f1 c := by
      have := congrFun hWc 1; rw [hW_1] at this; exact this
    have hwEq : wordOf c = @Insert.insert Layout (Finset Layout)
        (@Finset.instInsert Layout (fun a b => Classical.propDecidable (a = b))) q.1 {q.2} := by
      dsimp only [wordOf, M0, M1]
      rw [← hg0_eq, ← hg1_eq, hg0, hg1, hmv0, hmv1]
    cases hc0 : c ⟨0, hk_pos⟩
    · exact ⟨c, hc0, hwEq.trans (PEqualNP.Outside.L_lib_2080.pair_finset_eq_any _ _ q.1 q.2)⟩
    · refine ⟨fun i => !(c i), ?_, ?_⟩
      · dsimp only; rw [hc0]; rfl
      · rw [hword_not]
        exact hwEq.trans (PEqualNP.Outside.L_lib_2080.pair_finset_eq_any _ _ q.1 q.2)
  -- Step 4: Define code : Finset Layout → Bit → Bool and prove code (wordOf c) = c ∘ cast
  let code : Finset Layout → Bit → Bool := fun w =>
    if h : ∃ c : Fin k → Bool, c ⟨0, hk_pos⟩ = false ∧ wordOf c = w then
      fun i => (Classical.choose h) (Fin.cast hBitEq i)
    else
      fun _ => false
  have hcode_word : ∀ c : Fin k → Bool, c ⟨0, hk_pos⟩ = false →
      code (wordOf c) = fun i => c (Fin.cast hBitEq i) := by
    intro c hc0
    have hex : ∃ c' : Fin k → Bool, c' ⟨0, hk_pos⟩ = false ∧ wordOf c' = wordOf c := ⟨c, hc0, rfl⟩
    dsimp only [code]
    rw [PEqualNP.Outside.L_lib_2080.dite_t hex]
    obtain ⟨hc'0, hwc'⟩ := Classical.choose_spec hex
    have hcEq : Classical.choose hex = c := by
      rcases (hword_eq_iff _ c).mp hwc' with h1 | h2
      · exact h1
      · exfalso
        have h0 := congrFun h2 ⟨0, hk_pos⟩
        rw [hc'0, hc0] at h0
        exact Bool.noConfusion h0
    rw [hcEq]
  -- Helper: read (wordOf c) q as indicator sum
  have hread_word : ∀ (c : Fin k → Bool) (q : Query),
      read (wordOf c) q =
        (if M0 c q.1.1 = q.1.2 ∧ M0 c q.2.1 = q.2.2 then 1 else 0) +
        (if M1 c q.1.1 = q.1.2 ∧ M1 c q.2.1 = q.2.2 then 1 else 0) := by
    intro c q
    dsimp only [read, wordOf]
    have hcard2 : (@Insert.insert Layout (Finset Layout)
        (@Finset.instInsert Layout (fun a b => Classical.propDecidable (a = b)))
        (M0 c) {M1 c}).card = 2 :=
      PEqualNP.Outside.L_lib_2080.card_pair_any _ (hM_ne c)
    have hne1 : (@Insert.insert Layout (Finset Layout)
        (@Finset.instInsert Layout (fun a b => Classical.propDecidable (a = b)))
        (M0 c) {M1 c}).card ≠ 1 := by
      rw [hcard2]; decide
    rw [PEqualNP.Outside.L_lib_2080.ite_f hne1, one_mul]
    exact PEqualNP.Outside.L_lib_2080.card_filter_pair_any _ (hM_ne c) _ _ _ _
  -- Helper: two split-controlled edges realize (i, j, b1 == b2)
  have hrealize_of_splits : ∀ (q : Query) (i1 i2 : Fin k) (b1 b2 : Bool),
      (∀ c : Fin k → Bool, (M0 c q.1.1 = q.1.2 ↔ c i1 = b1) ∧ (M1 c q.1.1 = q.1.2 ↔ c i1 = !b1)) →
      (∀ c : Fin k → Bool, (M0 c q.2.1 = q.2.2 ↔ c i2 = b2) ∧ (M1 c q.2.1 = q.2.2 ↔ c i2 = !b2)) →
      ∀ w ∈ fiber, read w q =
        @ite Nat (code w (Fin.cast hBitEq.symm i1) = code w (Fin.cast hBitEq.symm i2) ↔ (b1 == b2) = true)
          (Classical.propDecidable _) 1 0 := by
    intro q i1 i2 b1 b2 he1 he2 w hw
    obtain ⟨c, hc0, rfl⟩ := hword_surj w hw
    rw [hread_word, hcode_word c hc0]
    have hc1 : Fin.cast hBitEq (Fin.cast hBitEq.symm i1) = i1 :=
      PEqualNP.Outside.L_lib_2080.fin_cast_cancel hBitEq i1
    have hc2 : Fin.cast hBitEq (Fin.cast hBitEq.symm i2) = i2 :=
      PEqualNP.Outside.L_lib_2080.fin_cast_cancel hBitEq i2
    have ht0 : (if M0 c q.1.1 = q.1.2 ∧ M0 c q.2.1 = q.2.2 then 1 else 0) =
        @ite Nat (c i1 = b1 ∧ c i2 = b2) (Classical.propDecidable _) 1 0 :=
      PEqualNP.Outside.L_lib_2080.ite_eq_of_iff_any 1 0 (and_congr (he1 c).1 (he2 c).1)
    have ht1 : (if M1 c q.1.1 = q.1.2 ∧ M1 c q.2.1 = q.2.2 then 1 else 0) =
        @ite Nat (c i1 = !b1 ∧ c i2 = !b2) (Classical.propDecidable _) 1 0 :=
      PEqualNP.Outside.L_lib_2080.ite_eq_of_iff_any 1 0 (and_congr (he1 c).2 (he2 c).2)
    have hrhs : @ite Nat (c i1 = c i2 ↔ (b1 == b2) = true) (Classical.propDecidable _) 1 0 =
        @ite Nat ((fun i => c (Fin.cast hBitEq i)) (Fin.cast hBitEq.symm i1) =
                  (fun i => c (Fin.cast hBitEq i)) (Fin.cast hBitEq.symm i2) ↔ (b1 == b2) = true)
          (Classical.propDecidable _) 1 0 :=
      PEqualNP.Outside.L_lib_2080.ite_eq_of_iff_any 1 0 (by dsimp only; rw [hc1, hc2])
    rw [ht0, ht1, ← hrhs]
    exact PEqualNP.Outside.L_lib_2080.bool_pair_xor_count (c i1) (c i2) b1 b2 _ _ _
  refine ⟨code, ?_, ?_, ?_, ?_⟩
  · -- Conjunct 1: fiber.image code = words
    ext v
    rw [PEqualNP.Outside.L_lib_2080.mem_image_any, PEqualNP.Outside.L_lib_2080.mem_filter_any]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨c, hc0, rfl⟩ := hword_surj w hw
      refine ⟨PEqualNP.Outside.L_lib_2080.mem_univ_any _ _, ?_⟩
      rw [hcode_word c hc0]
      dsimp only
      have h0eq : Fin.cast hBitEq (0 : Bit) = ⟨0, hk_pos⟩ :=
        PEqualNP.Outside.L_lib_2080.cast_fin_zero (Nat.succ_pos _) hk_pos hBitEq
      rw [h0eq]
      exact hc0
    · rintro ⟨_, hv0⟩
      let c : Fin k → Bool := fun j => v (Fin.cast hBitEq.symm j)
      have hc0 : c ⟨0, hk_pos⟩ = false := by
        dsimp only [c]
        have h0eq : Fin.cast hBitEq.symm ⟨0, hk_pos⟩ = (0 : Bit) :=
          PEqualNP.Outside.L_lib_2080.cast_fin_zero hk_pos (Nat.succ_pos _) hBitEq.symm
        rw [h0eq]
        exact hv0
      refine ⟨wordOf c, hword_mem c, ?_⟩
      rw [hcode_word c hc0]
      funext i
      dsimp only [c]
      rw [PEqualNP.Outside.L_lib_2080.fin_cast_cancel' hBitEq i]
  · -- Conjunct 2: injectivity of code on fiber
    intro w hw v hv hEq
    obtain ⟨cw, hcw0, rfl⟩ := hword_surj w hw
    obtain ⟨cv, hcv0, rfl⟩ := hword_surj v hv
    rw [hcode_word cw hcw0, hcode_word cv hcv0] at hEq
    have hcEq : cw = cv := by
      funext j
      have hj := congrFun hEq (Fin.cast hBitEq.symm j)
      have hcc : Fin.cast hBitEq (Fin.cast hBitEq.symm j) = j :=
        PEqualNP.Outside.L_lib_2080.fin_cast_cancel hBitEq j
      rw [hcc] at hj
      exact hj
    rw [hcEq]
  · -- Conjunct 3: every query is either constant or realizes some (i ≠ j, sign)
    intro q
    rcases PEqualNP.Outside.L_lib_2080.edge_classify hf0 hf1 hk_pos q.1 with h1a | h1p | ⟨i1, b1, h1s⟩
    · left; refine ⟨0, fun w hw => ?_⟩
      obtain ⟨c, _, rfl⟩ := hword_surj w hw
      rw [hread_word]
      rw [PEqualNP.Outside.L_lib_2080.ite_f (fun h => (h1a c).1 h.1),
          PEqualNP.Outside.L_lib_2080.ite_f (fun h => (h1a c).2 h.1)]
    · rcases PEqualNP.Outside.L_lib_2080.edge_classify hf0 hf1 hk_pos q.2 with h2a | h2p | ⟨i2, b2, h2s⟩
      · left; refine ⟨0, fun w hw => ?_⟩
        obtain ⟨c, _, rfl⟩ := hword_surj w hw
        rw [hread_word]
        rw [PEqualNP.Outside.L_lib_2080.ite_f (fun h => (h2a c).1 h.2),
            PEqualNP.Outside.L_lib_2080.ite_f (fun h => (h2a c).2 h.2)]
      · left; refine ⟨2, fun w hw => ?_⟩
        obtain ⟨c, _, rfl⟩ := hword_surj w hw
        rw [hread_word]
        rw [PEqualNP.Outside.L_lib_2080.ite_t ⟨(h1p c).1, (h2p c).1⟩,
            PEqualNP.Outside.L_lib_2080.ite_t ⟨(h1p c).2, (h2p c).2⟩]
      · left; refine ⟨1, fun w hw => ?_⟩
        obtain ⟨c, _, rfl⟩ := hword_surj w hw
        rw [hread_word]
        have ht0 : (if M0 c q.1.1 = q.1.2 ∧ M0 c q.2.1 = q.2.2 then 1 else 0) =
            @ite Nat (c i2 = b2) (Classical.propDecidable _) 1 0 :=
          PEqualNP.Outside.L_lib_2080.ite_eq_of_iff_any 1 0
            ⟨fun h => (h2s c).1.mp h.2, fun h => ⟨(h1p c).1, (h2s c).1.mpr h⟩⟩
        have ht1 : (if M1 c q.1.1 = q.1.2 ∧ M1 c q.2.1 = q.2.2 then 1 else 0) =
            @ite Nat (c i2 = !b2) (Classical.propDecidable _) 1 0 :=
          PEqualNP.Outside.L_lib_2080.ite_eq_of_iff_any 1 0
            ⟨fun h => (h2s c).2.mp h.2, fun h => ⟨(h1p c).2, (h2s c).2.mpr h⟩⟩
        rw [ht0, ht1]
        exact PEqualNP.Outside.L_lib_2080.bool_one_split_count (c i2) b2 _ _
    · rcases PEqualNP.Outside.L_lib_2080.edge_classify hf0 hf1 hk_pos q.2 with h2a | h2p | ⟨i2, b2, h2s⟩
      · left; refine ⟨0, fun w hw => ?_⟩
        obtain ⟨c, _, rfl⟩ := hword_surj w hw
        rw [hread_word]
        rw [PEqualNP.Outside.L_lib_2080.ite_f (fun h => (h2a c).1 h.2),
            PEqualNP.Outside.L_lib_2080.ite_f (fun h => (h2a c).2 h.2)]
      · left; refine ⟨1, fun w hw => ?_⟩
        obtain ⟨c, _, rfl⟩ := hword_surj w hw
        rw [hread_word]
        have ht0 : (if M0 c q.1.1 = q.1.2 ∧ M0 c q.2.1 = q.2.2 then 1 else 0) =
            @ite Nat (c i1 = b1) (Classical.propDecidable _) 1 0 :=
          PEqualNP.Outside.L_lib_2080.ite_eq_of_iff_any 1 0
            ⟨fun h => (h1s c).1.mp h.1, fun h => ⟨(h1s c).1.mpr h, (h2p c).1⟩⟩
        have ht1 : (if M1 c q.1.1 = q.1.2 ∧ M1 c q.2.1 = q.2.2 then 1 else 0) =
            @ite Nat (c i1 = !b1) (Classical.propDecidable _) 1 0 :=
          PEqualNP.Outside.L_lib_2080.ite_eq_of_iff_any 1 0
            ⟨fun h => (h1s c).2.mp h.1, fun h => ⟨(h1s c).2.mpr h, (h2p c).2⟩⟩
        rw [ht0, ht1]
        exact PEqualNP.Outside.L_lib_2080.bool_one_split_count (c i1) b1 _ _
      · by_cases hiEq : i1 = i2
        · subst hiEq
          left
          refine ⟨if b1 = b2 then 1 else 0, fun w hw => ?_⟩
          obtain ⟨c, _, rfl⟩ := hword_surj w hw
          rw [hread_word]
          have ht0 : (if M0 c q.1.1 = q.1.2 ∧ M0 c q.2.1 = q.2.2 then 1 else 0) =
              @ite Nat (c i1 = b1 ∧ c i1 = b2) (Classical.propDecidable _) 1 0 :=
            PEqualNP.Outside.L_lib_2080.ite_eq_of_iff_any 1 0 (and_congr (h1s c).1 (h2s c).1)
          have ht1 : (if M1 c q.1.1 = q.1.2 ∧ M1 c q.2.1 = q.2.2 then 1 else 0) =
              @ite Nat (c i1 = !b1 ∧ c i1 = !b2) (Classical.propDecidable _) 1 0 :=
            PEqualNP.Outside.L_lib_2080.ite_eq_of_iff_any 1 0 (and_congr (h1s c).2 (h2s c).2)
          rw [ht0, ht1]
          exact PEqualNP.Outside.L_lib_2080.bool_same_split_count (c i1) b1 b2 _ _
        · right
          refine ⟨Fin.cast hBitEq.symm i1, Fin.cast hBitEq.symm i2, (b1 == b2), ?_, ?_⟩
          · intro hEq
            exact hiEq (Fin.ext (show i1.val = i2.val from congrArg (fun x : Bit => x.val) hEq))
          · intro w hw
            exact (hrealize_of_splits q i1 i2 b1 b2 h1s h2s w hw).trans
              (PEqualNP.Outside.L_lib_2080.ite_eq_ite_any _ _ 1 0)
  · -- Conjunct 4: every distinct pair (i, j) is realized by some query and sign
    intro i j _hij
    let i1 : Fin k := Fin.cast hBitEq i
    let j1 : Fin k := Fin.cast hBitEq j
    obtain ⟨u1, v1, b1, hu1, hv1, he1H⟩ := PEqualNP.Outside.L_lib_2080.canonical_split_edge hr hs hf0 hf1 i1
    obtain ⟨u2, v2, b2, hu2, hv2, he2H⟩ := PEqualNP.Outside.L_lib_2080.canonical_split_edge hr hs hf0 hf1 j1
    have hu1_lt := PEqualNP.Outside.L_lib_2080.arith_lt_2m_of_le hu1
    have hv1_lt := PEqualNP.Outside.L_lib_2080.arith_lt_2m_of_le hv1
    have hu2_lt := PEqualNP.Outside.L_lib_2080.arith_lt_2m_of_le hu2
    have hv2_lt := PEqualNP.Outside.L_lib_2080.arith_lt_2m_of_le hv2
    let e1 : Edge := (⟨2 * u1, hu1_lt.1⟩, ⟨2 * v1 + 1, hv1_lt.2⟩)
    let e2 : Edge := (⟨2 * u2, hu2_lt.1⟩, ⟨2 * v2 + 1, hv2_lt.2⟩)
    have hmk : ∀ (u v : Nat) (hu : 2 * u < 2 * (r + s + 1)) (hv : 2 * v + 1 < 2 * (r + s + 1))
        (i0 : Fin k) (b0 : Bool),
        (∀ c : Fin k → Bool,
          (PEqualNP.Outside.L_lib_2080.pathH r s (PEqualNP.Outside.L_lib_2080.toList (PEqualNP.Outside.L_lib_2080.swap0 f0 f1 c)) (u, v) = 1 ↔ c i0 = b0) ∧
          (PEqualNP.Outside.L_lib_2080.pathH r s (PEqualNP.Outside.L_lib_2080.toList (PEqualNP.Outside.L_lib_2080.swap1 f0 f1 c)) (u, v) = 1 ↔ c i0 = !b0)) →
        ∀ c : Fin k → Bool,
          (M0 c ⟨2 * u, hu⟩ = ⟨2 * v + 1, hv⟩ ↔ c i0 = b0) ∧
          (M1 c ⟨2 * u, hu⟩ = ⟨2 * v + 1, hv⟩ ↔ c i0 = !b0) := by
      intro u v hu hv i0 b0 hH c
      have h0 := PEqualNP.Outside.L_lib_2080.pathH_eq_pathMate_ind_of_lt (hM_mem c).1 u v
      have h1 := PEqualNP.Outside.L_lib_2080.pathH_eq_pathMate_ind_of_lt (hM_mem c).2 u v
      rw [PEqualNP.Outside.L_lib_2080.dite_t ⟨hu, hv⟩] at h0 h1
      constructor
      · rw [← (hH c).1, h0]
        by_cases hm : M0 c ⟨2 * u, hu⟩ = ⟨2 * v + 1, hv⟩
        · rw [PEqualNP.Outside.L_lib_2080.ite_t hm]; exact ⟨fun _ => rfl, fun _ => hm⟩
        · rw [PEqualNP.Outside.L_lib_2080.ite_f hm]; exact ⟨fun h => absurd h hm, fun h => absurd h Nat.zero_ne_one⟩
      · rw [← (hH c).2, h1]
        by_cases hm : M1 c ⟨2 * u, hu⟩ = ⟨2 * v + 1, hv⟩
        · rw [PEqualNP.Outside.L_lib_2080.ite_t hm]; exact ⟨fun _ => rfl, fun _ => hm⟩
        · rw [PEqualNP.Outside.L_lib_2080.ite_f hm]; exact ⟨fun h => absurd h hm, fun h => absurd h Nat.zero_ne_one⟩
    have he1 : ∀ c : Fin k → Bool, (M0 c e1.1 = e1.2 ↔ c i1 = b1) ∧ (M1 c e1.1 = e1.2 ↔ c i1 = !b1) :=
      hmk u1 v1 hu1_lt.1 hv1_lt.2 i1 b1 he1H
    have he2 : ∀ c : Fin k → Bool, (M0 c e2.1 = e2.2 ↔ c j1 = b2) ∧ (M1 c e2.1 = e2.2 ↔ c j1 = !b2) :=
      hmk u2 v2 hu2_lt.1 hv2_lt.2 j1 b2 he2H
    refine ⟨(e1, e2), (b1 == b2), ?_⟩
    have hreal := hrealize_of_splits (e1, e2) i1 j1 b1 b2 he1 he2
    have hi_back : Fin.cast hBitEq.symm i1 = i := PEqualNP.Outside.L_lib_2080.fin_cast_cancel' hBitEq i
    have hj_back : Fin.cast hBitEq.symm j1 = j := PEqualNP.Outside.L_lib_2080.fin_cast_cancel' hBitEq j
    intro w hw
    exact (hreal w hw).trans
      (PEqualNP.Outside.L_lib_2080.ite_eq_of_iff_any 1 0 (by rw [hi_back, hj_back]))

lemma mem_univ_d {α : Type*} [Fintype α] (x : α) : x ∈ (Finset.univ : Finset α) :=
  Finset.mem_univ x

-- ============================================================
-- Section D.1: Connected components of an edge relation on Fin B
-- ============================================================

def reachSetoid {B : Nat} (adj : Fin B → Fin B → Prop) : Setoid (Fin B) :=
  ⟨Relation.EqvGen adj, Relation.EqvGen.is_equivalence adj⟩

noncomputable def numComps {B : Nat} (adj : Fin B → Fin B → Prop) : Nat := by
  classical
  exact Fintype.card (Quotient (reachSetoid adj))

lemma numComps_pos {B : Nat} (hB : 0 < B) (adj : Fin B → Fin B → Prop) :
    0 < numComps adj := by
  classical
  dsimp only [numComps]
  have : Nonempty (Quotient (reachSetoid adj)) := ⟨Quotient.mk (reachSetoid adj) ⟨0, hB⟩⟩
  exact Fintype.card_pos

noncomputable def compOf {B : Nat} (adj : Fin B → Fin B → Prop) : Fin B → Fin (numComps adj) := by
  classical
  exact fun u => Fintype.equivFin (Quotient (reachSetoid adj)) (Quotient.mk (reachSetoid adj) u)

lemma compOf_surj {B : Nat} (adj : Fin B → Fin B → Prop) (c : Fin (numComps adj)) :
    ∃ u : Fin B, compOf adj u = c := by
  classical
  dsimp only [compOf]
  let q : Quotient (reachSetoid adj) := (Fintype.equivFin (Quotient (reachSetoid adj))).symm c
  obtain ⟨u, hu⟩ := Quotient.exists_rep q
  refine ⟨u, ?_⟩
  change Fintype.equivFin (Quotient (reachSetoid adj)) (Quotient.mk (reachSetoid adj) u) = c
  rw [hu]
  exact Equiv.apply_symm_apply _ c

lemma compOf_eq_of_adj {B : Nat} {adj : Fin B → Fin B → Prop} {u v : Fin B} (h : adj u v) :
    compOf adj u = compOf adj v := by
  classical
  dsimp only [compOf]
  congr 1
  exact Quotient.sound (Relation.EqvGen.rel u v h)

lemma eqvGen_of_compOf_eq {B : Nat} {adj : Fin B → Fin B → Prop} {u v : Fin B}
    (h : compOf adj u = compOf adj v) :
    Relation.EqvGen adj u v := by
  classical
  dsimp only [compOf] at h
  have hq : Quotient.mk (reachSetoid adj) u = Quotient.mk (reachSetoid adj) v :=
    (Fintype.equivFin (Quotient (reachSetoid adj))).injective h
  exact Quotient.exact hq

lemma eq_of_compOf_eq {B : Nat} {adj : Fin B → Fin B → Prop} {x : Fin B → Bool}
    (hconst : ∀ u v, adj u v → x u = x v) {u v : Fin B}
    (h : compOf adj u = compOf adj v) :
    x u = x v := by
  have hr : Relation.EqvGen adj u v := eqvGen_of_compOf_eq h
  clear h
  induction hr with
  | rel a b hab => exact hconst a b hab
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

lemma card_bool_fun_zero {N : Nat} (hN : 0 < N) (c0 : Fin N) :
    (Finset.univ.filter (fun g : Fin N → Bool => g c0 = false)).card = 2 ^ (N - 1) := by
  let S0 := Finset.univ.filter (fun g : Fin N → Bool => g c0 = false)
  let S1 := Finset.univ.filter (fun g : Fin N → Bool => ¬ (g c0 = false))
  have htot : S0.card + S1.card = 2 ^ N := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N → Bool)))
      (p := fun g => g c0 = false)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
    exact h
  have heq : S0.card = S1.card := by
    apply Finset.card_bij (fun (g : Fin N → Bool) _ => fun c => !(g c))
    · intro g hg
      simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rw [hg]; decide
    · intro g1 _ g2 _ hEq
      funext c
      have hc := congrFun hEq c
      exact Bool.not_inj hc
    · intro g hg
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      refine ⟨fun c => !(g c), ?_, ?_⟩
      · simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]
        cases hgc : g c0
        · exact absurd hgc hg
        · rfl
      · funext c; exact Bool.not_not (g c)
  have hpow : 2 ^ N = 2 * 2 ^ (N - 1) := by
    have hEq : N = (N - 1) + 1 := by omega
    conv_lhs => rw [hEq, Nat.pow_succ, mul_comm]
  change S0.card = 2 ^ (N - 1)
  omega

lemma card_adj_const_zero {B : Nat} (hB : 0 < B) (adj : Fin B → Fin B → Prop) :
    (filterC Finset.univ (fun x : Fin B → Bool =>
      x ⟨0, hB⟩ = false ∧ ∀ u v, adj u v → x u = x v)).card =
      2 ^ (numComps adj - 1) := by
  classical
  let N := numComps adj
  have hN : 0 < N := numComps_pos hB adj
  let c0 : Fin N := compOf adj ⟨0, hB⟩
  rw [← card_bool_fun_zero hN c0]
  symm
  apply Finset.card_bij (fun (g : Fin N → Bool) _ => fun u => g (compOf adj u))
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    rw [mem_filterC]
    exact ⟨Finset.mem_univ _, hg, fun u v huv => by dsimp only; rw [compOf_eq_of_adj huv]⟩
  · intro g1 _ g2 _ hEq
    funext c
    obtain ⟨u, rfl⟩ := compOf_surj adj c
    exact congrFun hEq u
  · intro x hx
    rw [mem_filterC] at hx
    rcases hx.2 with ⟨hx0, hxadj⟩
    let rep : Fin N → Fin B := fun c => Classical.choose (compOf_surj adj c)
    have hrep : ∀ c, compOf adj (rep c) = c := fun c => Classical.choose_spec (compOf_surj adj c)
    refine ⟨fun c => x (rep c), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h0 : compOf adj (rep c0) = compOf adj ⟨0, hB⟩ := hrep c0
      rw [eq_of_compOf_eq hxadj h0, hx0]
    · funext u
      exact eq_of_compOf_eq hxadj (hrep (compOf adj u))

-- ============================================================
-- Section D.2: Cut lower bounds on multigraphs over Fin N
-- ============================================================

def edgeCrosses {N : Nat} (g : Fin N → Bool) : Option (Fin N × Fin N) → Bool
  | none => false
  | some (u, v) => g u != g v

def cutSize {N k : Nat} (edges : Fin k → Option (Fin N × Fin N)) (g : Fin N → Bool) : Nat :=
  (Finset.univ.filter (fun i : Fin k => edgeCrosses g (edges i) = true)).card

lemma cutSize_not {N k : Nat} (edges : Fin k → Option (Fin N × Fin N)) (g : Fin N → Bool) :
    cutSize edges (fun c => !(g c)) = cutSize edges g := by
  dsimp only [cutSize]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases edges i with
  | none => rfl
  | some uv =>
      dsimp only [edgeCrosses]
      cases g uv.1 <;> cases g uv.2 <;> rfl

lemma numComps_add_edge {N : Nat} (adj : Fin N → Fin N → Prop) (a b : Fin N) :
    numComps adj ≤ numComps (fun u v => adj u v ∨ (u = a ∧ v = b)) + 1 := by
  classical
  let adj' : Fin N → Fin N → Prop := fun u v => adj u v ∨ (u = a ∧ v = b)
  let S := reachSetoid adj
  let S' := reachSetoid adj'
  let π : Quotient S → Quotient S' :=
    Quotient.lift (fun u => Quotient.mk S' u) (fun u v h => by
      apply Quotient.sound
      induction h with
      | rel x y hxy => exact Relation.EqvGen.rel x y (Or.inl hxy)
      | refl x => exact Relation.EqvGen.refl x
      | symm x y _ ih => exact Relation.EqvGen.symm x y ih
      | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans x y z ih1 ih2)
  let qa : Quotient S := Quotient.mk S a
  let qb : Quotient S := Quotient.mk S b
  have hrel_char : ∀ x y : Fin N, Relation.EqvGen adj' x y →
      Quotient.mk S x = Quotient.mk S y ∨
      (Quotient.mk S x = qa ∧ Quotient.mk S y = qb) ∨
      (Quotient.mk S x = qb ∧ Quotient.mk S y = qa) := by
    intro x y h
    induction h with
    | rel u v huv =>
        rcases huv with h1 | ⟨rfl, rfl⟩
        · exact Or.inl (Quotient.sound (Relation.EqvGen.rel u v h1))
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | refl u => exact Or.inl rfl
    | symm u v _ ih =>
        rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl h1.symm
        · exact Or.inr (Or.inr ⟨h2, h1⟩)
        · exact Or.inr (Or.inl ⟨h2, h1⟩)
    | trans u v w _ _ ih1 ih2 =>
        rcases ih1 with h1 | ⟨h1a, h1b⟩ | ⟨h1b, h1a⟩
        · rcases ih2 with h2 | ⟨h2a, h2b⟩ | ⟨h2b, h2a⟩
          · exact Or.inl (h1.trans h2)
          · exact Or.inr (Or.inl ⟨h1.trans h2a, h2b⟩)
          · exact Or.inr (Or.inr ⟨h1.trans h2b, h2a⟩)
        · rcases ih2 with h2 | ⟨h2a, h2b⟩ | ⟨h2b, h2a⟩
          · exact Or.inr (Or.inl ⟨h1a, h2.symm.trans h1b⟩)
          · exact Or.inr (Or.inl ⟨h1a, h2b⟩)
          · exact Or.inl (h1a.trans h2a.symm)
        · rcases ih2 with h2 | ⟨h2a, h2b⟩ | ⟨h2b, h2a⟩
          · exact Or.inr (Or.inr ⟨h1b, h2.symm.trans h1a⟩)
          · exact Or.inl (h1b.trans h2b.symm)
          · exact Or.inr (Or.inr ⟨h1b, h2a⟩)
  have hinj : ∀ p1 ∈ (Finset.univ : Finset (Quotient S)).erase qb,
      ∀ p2 ∈ (Finset.univ : Finset (Quotient S)).erase qb,
      π p1 = π p2 → p1 = p2 := by
    intro p1 hp1 p2 hp2 hEq
    have hne1 : p1 ≠ qb := (Finset.mem_erase.mp hp1).1
    have hne2 : p2 ≠ qb := (Finset.mem_erase.mp hp2).1
    obtain ⟨x, rfl⟩ := Quotient.exists_rep p1
    obtain ⟨y, rfl⟩ := Quotient.exists_rep p2
    have hrel : Relation.EqvGen adj' x y := Quotient.exact hEq
    rcases hrel_char x y hrel with h1 | ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h1
    · exact absurd h2 hne2
    · exact absurd h1 hne1
  have hle : ((Finset.univ : Finset (Quotient S)).erase qb).card ≤
      (Finset.univ : Finset (Quotient S')).card := by
    have hsub : ((Finset.univ : Finset (Quotient S)).erase qb).image π ⊆ Finset.univ :=
      Finset.subset_univ _
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj] at hcard
    exact hcard
  rw [Finset.card_erase_of_mem (Finset.mem_univ qb), Finset.card_univ, Finset.card_univ] at hle
  change Fintype.card (Quotient S) ≤ Fintype.card (Quotient S') + 1
  omega

lemma numComps_edges_lower {N k : Nat} (edges : Fin k → Option (Fin N × Fin N)) :
    ∀ m (_hm : m ≤ k),
      let adjm : Fin N → Fin N → Prop :=
        fun u v => ∃ i : Fin k, i.val < m ∧ edges i = some (u, v)
      N ≤ numComps adjm + m := by
  intro m
  induction m with
  | zero =>
      intro _
      dsimp only
      have h0 : numComps (fun (u v : Fin N) => ∃ i : Fin k, i.val < 0 ∧ edges i = some (u, v)) = N := by
        classical
        dsimp only [numComps]
        let adj0 : Fin N → Fin N → Prop := fun u v => ∃ i : Fin k, i.val < 0 ∧ edges i = some (u, v)
        have heq0 : ∀ u v, Relation.EqvGen adj0 u v ↔ u = v := by
          intro u v
          constructor
          · intro h
            induction h with
            | rel a b hab => rcases hab with ⟨_, hlt, _⟩; omega
            | refl _ => rfl
            | symm _ _ _ ih => exact ih.symm
            | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
          · rintro rfl; exact Relation.EqvGen.refl u
        have hbij : Fintype.card (Quotient (reachSetoid adj0)) = Fintype.card (Fin N) := by
          symm
          apply Fintype.card_of_bijective (f := fun u : Fin N => Quotient.mk (reachSetoid adj0) u)
          constructor
          · intro u v hEq; exact (heq0 u v).mp (Quotient.exact hEq)
          · intro q; exact Quotient.exists_rep q
        rw [hbij, Fintype.card_fin]
      rw [h0, Nat.add_zero]
  | succ m ih =>
      intro _hm
      have hih := ih (by omega)
      dsimp only at hih ⊢
      let adjm : Fin N → Fin N → Prop :=
        fun u v => ∃ i : Fin k, i.val < m ∧ edges i = some (u, v)
      let adjm1 : Fin N → Fin N → Prop :=
        fun u v => ∃ i : Fin k, i.val < m + 1 ∧ edges i = some (u, v)
      cases he : edges ⟨m, by omega⟩ with
      | none =>
          have heq : adjm1 = adjm := by
            funext u v
            apply propext
            constructor
            · rintro ⟨i, hi, hei⟩
              refine ⟨i, ?_, hei⟩
              by_contra hge
              have him : i = ⟨m, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [him, he] at hei
              cases hei
            · rintro ⟨i, hi, hei⟩
              exact ⟨i, by omega, hei⟩
          change N ≤ numComps adjm1 + (m + 1)
          rw [heq]
          change N ≤ numComps adjm + m at hih
          omega
      | some ab =>
          have heq : adjm1 = (fun u v => adjm u v ∨ (u = ab.1 ∧ v = ab.2)) := by
            funext u v
            apply propext
            constructor
            · rintro ⟨i, hi, hei⟩
              by_cases him : i.val < m
              · exact Or.inl ⟨i, him, hei⟩
              · right
                have hiEq : i = ⟨m, by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [hiEq, he] at hei
                have hp := Option.some.inj hei
                exact ⟨congrArg Prod.fst hp.symm, congrArg Prod.snd hp.symm⟩
            · rintro (⟨i, hi, hei⟩ | ⟨rfl, rfl⟩)
              · exact ⟨i, by omega, hei⟩
              · exact ⟨⟨m, by omega⟩, by dsimp only; omega, he⟩
          have hstep := numComps_add_edge adjm ab.1 ab.2
          change N ≤ numComps adjm1 + (m + 1)
          rw [heq]
          change N ≤ numComps adjm + m at hih
          omega

lemma min_edges_D1 {N k : Nat} (hN : 2 ≤ N)
    (edges : Fin k → Option (Fin N × Fin N))
    (hcut : ∀ g : Fin N → Bool, (∃ u v : Fin N, g u ≠ g v) → 1 ≤ cutSize edges g) :
    N - 1 ≤ k := by
  let adj : Fin N → Fin N → Prop := fun u v => ∃ i : Fin k, i.val < k ∧ edges i = some (u, v)
  have hlow := numComps_edges_lower edges k le_rfl
  dsimp only at hlow
  have h1 : numComps adj = 1 := by
    have hpos : 0 < numComps adj := numComps_pos (by omega) adj
    by_contra hne1
    have hge2 : 2 ≤ numComps adj := by omega
    let c0 : Fin (numComps adj) := ⟨0, hpos⟩
    let c1 : Fin (numComps adj) := ⟨1, hge2⟩
    obtain ⟨u0, hu0⟩ := compOf_surj adj c0
    obtain ⟨u1, hu1⟩ := compOf_surj adj c1
    let g : Fin N → Bool := fun x => decide (compOf adj x = c0)
    have hgne : g u0 ≠ g u1 := by
      dsimp only [g]
      rw [hu0, hu1]
      have hc01 : c1 ≠ c0 := fun h => by have := congrArg Fin.val h; dsimp only [c0, c1] at this; omega
      simp [hc01]
    have hcut1 := hcut g ⟨u0, u1, hgne⟩
    have hcut0 : cutSize edges g = 0 := by
      dsimp only [cutSize]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      cases he : edges i with
      | none => rw [he] at hi; exact Bool.noConfusion hi
      | some uv =>
          rw [he] at hi
          dsimp only [edgeCrosses] at hi
          have hcomp : compOf adj uv.1 = compOf adj uv.2 :=
            compOf_eq_of_adj ⟨i, i.isLt, he⟩
          have hgEq : g uv.1 = g uv.2 := by dsimp only [g]; rw [hcomp]
          rw [hgEq] at hi
          simp at hi
    omega
  rw [h1] at hlow
  omega

lemma min_edges_D2 {N k D : Nat} (hN : 2 ≤ N)
    (edges : Fin k → Option (Fin N × Fin N))
    (hcut : ∀ g : Fin N → Bool, (∃ u v : Fin N, g u ≠ g v) → D ≤ cutSize edges g) :
    (D * N + 1) / 2 ≤ k := by
  have hdeg : ∀ v : Fin N, D ≤ cutSize edges (fun x => decide (x = v)) := by
    intro v
    apply hcut
    have hex : ∃ u : Fin N, u ≠ v := by
      by_cases hv0 : v.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
    rcases hex with ⟨u, huv⟩
    exact ⟨v, u, by simp [huv]⟩
  have hsum_low : N * D ≤ ∑ v : Fin N, cutSize edges (fun x => decide (x = v)) := by
    calc N * D = ∑ _v : Fin N, D := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ v : Fin N, cutSize edges (fun x => decide (x = v)) := Finset.sum_le_sum fun v _ => hdeg v
  have hsum_high : (∑ v : Fin N, cutSize edges (fun x => decide (x = v))) ≤ 2 * k := by
    have hrew : (∑ v : Fin N, cutSize edges (fun x => decide (x = v))) =
        ∑ i : Fin k, ∑ v : Fin N,
          if edgeCrosses (fun x => decide (x = v)) (edges i) = true then 1 else 0 := by
      trans (∑ v : Fin N, ∑ i : Fin k,
          if edgeCrosses (fun x => decide (x = v)) (edges i) = true then 1 else 0)
      · apply Finset.sum_congr rfl; intro v _; dsimp only [cutSize]; rw [Finset.card_filter]
      · exact Finset.sum_comm
    rw [hrew]
    calc (∑ i : Fin k, ∑ v : Fin N,
            if edgeCrosses (fun x => decide (x = v)) (edges i) = true then 1 else 0)
        ≤ ∑ _i : Fin k, 2 := by
          apply Finset.sum_le_sum
          intro i _
          cases edges i with
          | none => simp [edgeCrosses]
          | some ab =>
              rcases ab with ⟨a, b⟩
              dsimp only [edgeCrosses]
              have hle_ab : (∑ v : Fin N, if (decide (a = v) != decide (b = v)) = true then 1 else 0) ≤
                  ∑ v ∈ ({a, b} : Finset (Fin N)), 1 := by
                have hsupp : (∑ v : Fin N, if (decide (a = v) != decide (b = v)) = true then 1 else 0) =
                    ∑ v ∈ ({a, b} : Finset (Fin N)),
                      if (decide (a = v) != decide (b = v)) = true then 1 else 0 := by
                  symm
                  apply Finset.sum_subset (Finset.subset_univ _)
                  intro v _ hvnot
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hvnot
                  have h1 : a ≠ v := fun h => hvnot.1 h.symm
                  have h2 : b ≠ v := fun h => hvnot.2 h.symm
                  simp [h1, h2]
                rw [hsupp]
                apply Finset.sum_le_sum
                intro v _
                split_ifs <;> omega
              have hcard_ab : ({a, b} : Finset (Fin N)).card ≤ 2 := Finset.card_le_two
              rw [Finset.sum_const, smul_eq_mul, mul_one] at hle_ab
              exact le_trans hle_ab hcard_ab
      _ = 2 * k := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  have hmul : D * N ≤ 2 * k := by rw [mul_comm]; exact le_trans hsum_low hsum_high
  omega

-- ============================================================
-- Section D.3: Harary multigraph construction for N ≥ 2, D ≥ 1
-- ============================================================

def reqEdges (d D : Nat) : Nat :=
  if d = 0 then 0 else if D = 1 then d else (D * (d + 1) + 1) / 2

lemma exists_step_ne {N : Nat} (g : Fin N → Bool) :
    ∀ len a (hb : a + len < N),
      g ⟨a, by omega⟩ ≠ g ⟨a + len, hb⟩ →
      ∃ i : Nat, a ≤ i ∧ ∃ hi : i < a + len, g ⟨i, by omega⟩ ≠ g ⟨i + 1, by omega⟩ := by
  intro len
  induction len with
  | zero =>
      intro a hb hne
      exfalso; exact hne rfl
  | succ len ih =>
      intro a hb hne
      by_cases h1 : g ⟨a, by omega⟩ ≠ g ⟨a + len, by omega⟩
      · obtain ⟨i, hi1, hi2, hgi⟩ := ih a (by omega) h1
        exact ⟨i, hi1, by omega, hgi⟩
      · push Not at h1
        refine ⟨a + len, by omega, by omega, ?_⟩
        rw [← h1]; exact hne

lemma cycle_cut_ge_two {N : Nat} (hN : 2 ≤ N) (g : Fin N → Bool)
    (hnc : ∃ u v : Fin N, g u ≠ g v) :
    2 ≤ (Finset.univ.filter (fun r : Fin N =>
      g r != g ⟨(r.val + 1) % N, Nat.mod_lt _ (by omega)⟩)).card := by
  have hord : ∃ u v : Fin N, u.val < v.val ∧ g u ≠ g v := by
    rcases hnc with ⟨u, v, huv⟩
    by_cases hlt : u.val < v.val
    · exact ⟨u, v, hlt, huv⟩
    · have hne : u.val ≠ v.val := fun h => huv (by rw [Fin.ext h])
      exact ⟨v, u, by omega, huv.symm⟩
  rcases hord with ⟨u, v, huv, hguv⟩
  have hstep1 := exists_step_ne g (v.val - u.val) u.val (by omega) (by
    have hEq : (⟨u.val + (v.val - u.val), by omega⟩ : Fin N) = v := Fin.ext (by dsimp only; omega)
    rw [hEq]; exact hguv)
  rcases hstep1 with ⟨i1, hi1a, hi1b, hgi1⟩
  have hi1_mem : (⟨i1, by omega⟩ : Fin N) ∈ Finset.univ.filter (fun r : Fin N =>
      g r != g ⟨(r.val + 1) % N, Nat.mod_lt _ (by omega)⟩) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hmod : (i1 + 1) % N = i1 + 1 := Nat.mod_eq_of_lt (by omega)
    have hfin : (⟨(i1 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = ⟨i1 + 1, by omega⟩ := Fin.ext hmod
    rw [hfin]
    cases ha : g ⟨i1, by omega⟩ <;> cases hb : g ⟨i1 + 1, by omega⟩ <;> simp_all
  have hex2 : ∃ i2 : Fin N, i2.val ≠ i1 ∧
      i2 ∈ Finset.univ.filter (fun r : Fin N =>
        g r != g ⟨(r.val + 1) % N, Nat.mod_lt _ (by omega)⟩) := by
    by_cases h0u : g ⟨0, by omega⟩ ≠ g u
    · have hu_pos : 0 < u.val := by
        by_contra h0; apply h0u; congr 1; apply Fin.ext; dsimp only; omega
      obtain ⟨i2, _, hi2b, hgi2⟩ := exists_step_ne g u.val 0 (by omega) (by
        have hEq : (⟨0 + u.val, by omega⟩ : Fin N) = u := Fin.ext (by dsimp only; omega)
        rw [hEq]; exact h0u)
      refine ⟨⟨i2, by omega⟩, by dsimp only; omega, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hmod : (i2 + 1) % N = i2 + 1 := Nat.mod_eq_of_lt (by omega)
      have hfin : (⟨(i2 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = ⟨i2 + 1, by omega⟩ := Fin.ext hmod
      rw [hfin]
      cases ha : g ⟨i2, by omega⟩ <;> cases hb : g ⟨i2 + 1, by omega⟩ <;> simp_all
    · push Not at h0u
      by_cases hlast : g ⟨N - 1, by omega⟩ ≠ g ⟨0, by omega⟩
      · refine ⟨⟨N - 1, by omega⟩, by dsimp only; omega, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hmod : (N - 1 + 1) % N = 0 := by rw [show N - 1 + 1 = N by omega, Nat.mod_self]
        have hfin : (⟨(N - 1 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = ⟨0, by omega⟩ := Fin.ext hmod
        rw [hfin]
        cases ha : g ⟨N - 1, by omega⟩ <;> cases hb : g ⟨0, by omega⟩ <;> simp_all
      · push Not at hlast
        have hv_last : g v ≠ g ⟨N - 1, by omega⟩ := by rw [hlast, h0u]; exact hguv.symm
        have hv_lt : v.val < N - 1 := by
          by_contra hge
          apply hv_last
          congr 1; apply Fin.ext; dsimp only; omega
        obtain ⟨i2, hi2a, hi2b, hgi2⟩ := exists_step_ne g (N - 1 - v.val) v.val (by omega) (by
          have hEq : (⟨v.val + (N - 1 - v.val), by omega⟩ : Fin N) = ⟨N - 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hEq]; exact hv_last)
        refine ⟨⟨i2, by omega⟩, by dsimp only; omega, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hmod : (i2 + 1) % N = i2 + 1 := Nat.mod_eq_of_lt (by omega)
        have hfin : (⟨(i2 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = ⟨i2 + 1, by omega⟩ := Fin.ext hmod
        rw [hfin]
        cases ha : g ⟨i2, by omega⟩ <;> cases hb : g ⟨i2 + 1, by omega⟩ <;> simp_all
  rcases hex2 with ⟨i2, hi2ne, hi2_mem⟩
  have hsub : ({(⟨i1, by omega⟩ : Fin N), i2} : Finset (Fin N)) ⊆
      Finset.univ.filter (fun r : Fin N =>
        g r != g ⟨(r.val + 1) % N, Nat.mod_lt _ (by omega)⟩) := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact hi1_mem
    · exact hi2_mem
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair (fun h => hi2ne (congrArg Fin.val h).symm)] at hcard
  exact hcard

lemma cycle_cut_ge_four_of_no_chord {N : Nat} (hN : 2 ≤ N) (g : Fin N → Bool)
    (hnc : ∃ u v : Fin N, g u ≠ g v)
    (hnochord : ∀ j : Nat, (hj : j < (N + 1) / 2) →
      g ⟨j, by omega⟩ = g ⟨j + N / 2, by omega⟩) :
    4 ≤ (Finset.univ.filter (fun r : Fin N =>
      g r != g ⟨(r.val + 1) % N, Nat.mod_lt _ (by omega)⟩)).card := by
  let h := N / 2
  let m := (N + 1) / 2
  have hh_pos : 1 ≤ h := by omega
  have h0h : g ⟨0, by omega⟩ = g ⟨h, by omega⟩ := by
    simpa only [Nat.zero_add] using hnochord 0 (by omega)
  have hex_u : ∃ u : Nat, 0 < u ∧ ∃ hu : u < h, g ⟨u, by omega⟩ ≠ g ⟨0, by omega⟩ := by
    have hex_x : ∃ x : Fin N, g x ≠ g ⟨0, by omega⟩ := by
      rcases hnc with ⟨a, b, hab⟩
      by_cases ha : g a ≠ g ⟨0, by omega⟩
      · exact ⟨a, ha⟩
      · push Not at ha; exact ⟨b, by rw [← ha]; exact hab.symm⟩
    rcases hex_x with ⟨x, hx⟩
    by_cases hxh : x.val < h
    · have hxpos : 0 < x.val := by
        by_contra h0; apply hx; congr 1; apply Fin.ext; dsimp only; omega
      exact ⟨x.val, hxpos, hxh, hx⟩
    · by_cases hx2 : x.val < 2 * h
      · let u := x.val - h
        have hu_lt : u < h := by omega
        have hgu : g ⟨u, by omega⟩ = g x := by
          have := hnochord u (by omega)
          have hfin : (⟨u + h, by omega⟩ : Fin N) = x := Fin.ext (by dsimp only; omega)
          rw [hfin] at this
          exact this
        have hune0 : 0 < u := by
          by_contra h0
          apply hx
          rw [← hgu]
          congr 1; apply Fin.ext; dsimp only; omega
        exact ⟨u, hune0, hu_lt, by rw [hgu]; exact hx⟩
      · exfalso
        have hxEq : x.val = 2 * h := by omega
        have hodd : h < m := by omega
        have h2h : g ⟨h, by omega⟩ = g x := by
          have := hnochord h hodd
          have hfin : (⟨h + h, by omega⟩ : Fin N) = x := Fin.ext (by dsimp only; omega)
          rw [hfin] at this
          exact this
        exact hx (h2h.symm.trans h0h.symm)
  rcases hex_u with ⟨u, hu0, huh, hgu0⟩
  obtain ⟨i1, _, hi1b, hgi1⟩ := exists_step_ne g u 0 (by omega) (by
    have hEq : (⟨0 + u, by omega⟩ : Fin N) = ⟨u, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hEq]; exact hgu0.symm)
  obtain ⟨i2, hi2a, hi2b, hgi2⟩ := exists_step_ne g (h - u) u (by omega) (by
    have hEq : (⟨u + (h - u), by omega⟩ : Fin N) = ⟨h, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hEq, ← h0h]; exact hgu0)
  let F := Finset.univ.filter (fun r : Fin N =>
    g r != g ⟨(r.val + 1) % N, Nat.mod_lt _ (by omega)⟩)
  have hmem : ∀ a (ha : a < N), g ⟨a, ha⟩ ≠ g ⟨(a + 1) % N, Nat.mod_lt _ (by omega)⟩ →
      (⟨a, ha⟩ : Fin N) ∈ F := by
    intro a ha hne
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    cases h1 : g ⟨a, ha⟩ <;> cases h2 : g ⟨(a + 1) % N, Nat.mod_lt _ (by omega)⟩ <;> simp_all
  have hm1 : (⟨i1, by omega⟩ : Fin N) ∈ F := by
    apply hmem
    have hmod : (⟨(i1 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = ⟨i1 + 1, by omega⟩ :=
      Fin.ext (Nat.mod_eq_of_lt (by omega))
    rw [hmod]; exact hgi1
  have hm2 : (⟨i2, by omega⟩ : Fin N) ∈ F := by
    apply hmem
    have hmod : (⟨(i2 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = ⟨i2 + 1, by omega⟩ :=
      Fin.ext (Nat.mod_eq_of_lt (by omega))
    rw [hmod]; exact hgi2
  have hm3 : (⟨i1 + h, by omega⟩ : Fin N) ∈ F := by
    apply hmem
    have hmod : (⟨(i1 + h + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = ⟨(i1 + 1) + h, by omega⟩ :=
      Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    rw [hmod, ← hnochord i1 (by omega), ← hnochord (i1 + 1) (by omega)]
    exact hgi1
  have hm4 : (⟨i2 + h, by omega⟩ : Fin N) ∈ F := by
    apply hmem
    rw [← hnochord i2 (by omega)]
    by_cases hlt : i2 + 1 < h
    · have hmod : (⟨(i2 + h + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = ⟨(i2 + 1) + h, by omega⟩ :=
        Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
      rw [hmod, ← hnochord (i2 + 1) (by omega)]
      exact hgi2
    · have hi2Eq : i2 + 1 = h := by omega
      have hgnext : g ⟨(i2 + h + 1) % N, Nat.mod_lt _ (by omega)⟩ = g ⟨i2 + 1, by omega⟩ := by
        by_cases heven : N = 2 * h
        · have hmod : (⟨(i2 + h + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = ⟨0, by omega⟩ :=
            Fin.ext (by dsimp only; rw [show i2 + h + 1 = N by omega, Nat.mod_self])
          have hfin : (⟨i2 + 1, by omega⟩ : Fin N) = ⟨h, by omega⟩ := Fin.ext hi2Eq
          rw [hmod, hfin, h0h]
        · have hodd : N = 2 * h + 1 := by omega
          have hmod : (⟨(i2 + h + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = ⟨h + h, by omega⟩ :=
            Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
          have hfin : (⟨i2 + 1, by omega⟩ : Fin N) = ⟨h, by omega⟩ := Fin.ext hi2Eq
          rw [hmod, hfin, ← hnochord h (by omega)]
      rw [hgnext]; exact hgi2
  let S4 : Finset (Fin N) := {⟨i1, by omega⟩, ⟨i2, by omega⟩, ⟨i1 + h, by omega⟩, ⟨i2 + h, by omega⟩}
  have hsub : S4 ⊆ F := by
    intro x hx
    simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hm1
    · exact hm2
    · exact hm3
    · exact hm4
  have hcard4 : S4.card = 4 := by
    dsimp only [S4]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]; intro hEq; have := congrArg Fin.val hEq; dsimp only at this; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => by have := congrArg Fin.val h; dsimp only at this; omega,
             fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => by have := congrArg Fin.val h; dsimp only at this; omega,
             fun h => by have := congrArg Fin.val h; dsimp only at this; omega,
             fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
  have hle := Finset.card_le_card hsub
  change 4 ≤ F.card
  omega

lemma card_cycle_copies {N q : Nat} (hN : 2 ≤ N) (g : Fin N → Bool) :
    (Finset.univ.filter (fun idx : Fin (q * N) =>
      g ⟨idx.val % N, Nat.mod_lt _ (by omega)⟩ !=
      g ⟨(idx.val % N + 1) % N, Nat.mod_lt _ (by omega)⟩)).card =
    q * (Finset.univ.filter (fun r : Fin N =>
      g r != g ⟨(r.val + 1) % N, Nat.mod_lt _ (by omega)⟩)).card := by
  let P : Fin N → Bool := fun r => g r != g ⟨(r.val + 1) % N, Nat.mod_lt _ (by omega)⟩
  have hprod : ((Finset.univ : Finset (Fin q)) ×ˢ (Finset.univ.filter (fun r : Fin N => P r = true))).card =
      q * (Finset.univ.filter (fun r : Fin N => P r = true)).card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  rw [← hprod]
  apply Finset.card_bij (fun (idx : Fin (q * N)) _ =>
    (⟨idx.val / N, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (mul_comm q N))⟩,
     ⟨idx.val % N, Nat.mod_lt _ (by omega)⟩))
  · intro idx hidx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, P] at hidx ⊢
    exact hidx
  · intro a _ b _ hEq
    have hp := Prod.mk.inj hEq
    have hd : a.val / N = b.val / N := congrArg Fin.val hp.1
    have hm : a.val % N = b.val % N := congrArg Fin.val hp.2
    apply Fin.ext
    rw [← Nat.div_add_mod a.val N, ← Nat.div_add_mod b.val N, hd, hm]
  · intro qr hqr
    simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and, P] at hqr
    have hlt : qr.1.val * N + qr.2.val < q * N := by
      have h1 : qr.1.val + 1 ≤ q := qr.1.isLt
      have h2 : qr.2.val < N := qr.2.isLt
      nlinarith
    refine ⟨⟨qr.1.val * N + qr.2.val, hlt⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hmod : (qr.1.val * N + qr.2.val) % N = qr.2.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt qr.2.isLt]
      have hfin : (⟨(qr.1.val * N + qr.2.val) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = qr.2 :=
        Fin.ext hmod
      rw [hfin]
      have hfin2 : (⟨((qr.1.val * N + qr.2.val) % N + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) =
          ⟨(qr.2.val + 1) % N, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by rw [hmod])
      rw [hfin2]; exact hqr
    · apply Prod.ext
      · apply Fin.ext; dsimp only
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt qr.2.isLt, Nat.add_zero]
      · apply Fin.ext; dsimp only
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt qr.2.isLt]

lemma harary_exists {N D : Nat} (hN : 2 ≤ N) (hD : 1 ≤ D) :
    ∃ (edges : Fin (reqEdges (N - 1) D) → Fin N × Fin N),
      (∀ idx, (edges idx).1 ≠ (edges idx).2) ∧
      ∀ g : Fin N → Bool, (∃ u v : Fin N, g u ≠ g v) →
        D ≤ (Finset.univ.filter (fun idx => g (edges idx).1 != g (edges idx).2)).card := by
  have hd_pos : N - 1 ≠ 0 := by omega
  by_cases hD1 : D = 1
  · subst hD1
    have hreq : reqEdges (N - 1) 1 = N - 1 := by simp [reqEdges, hd_pos]
    let edges : Fin (reqEdges (N - 1) 1) → Fin N × Fin N := fun idx =>
      (⟨0, by omega⟩, ⟨idx.val + 1, by have := idx.isLt; omega⟩)
    refine ⟨edges, ?_, ?_⟩
    · intro idx hEq; have := congrArg Fin.val hEq; dsimp only [edges] at this; omega
    · intro g hnc
      have hex : ∃ x : Fin N, g x ≠ g ⟨0, by omega⟩ := by
        rcases hnc with ⟨u, v, huv⟩
        by_cases hu : g u ≠ g ⟨0, by omega⟩
        · exact ⟨u, hu⟩
        · push Not at hu; exact ⟨v, by rw [← hu]; exact huv.symm⟩
      rcases hex with ⟨x, hx⟩
      have hxpos : 0 < x.val := by
        by_contra h0; apply hx; congr 1; apply Fin.ext; dsimp only; omega
      let idx : Fin (reqEdges (N - 1) 1) := ⟨x.val - 1, by rw [hreq]; omega⟩
      apply Finset.card_pos.mpr
      refine ⟨idx, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, edges]
      have hfin : (⟨idx.val + 1, by have := idx.isLt; omega⟩ : Fin N) = x :=
        Fin.ext (by dsimp only [idx]; omega)
      rw [hfin]
      cases h0 : g ⟨0, by omega⟩ <;> cases h1 : g x <;> simp_all
  · have hD2 : 2 ≤ D := by omega
    have hreq : reqEdges (N - 1) D = (D * N + 1) / 2 := by
      dsimp only [reqEdges]
      rw [ite_f hd_pos, ite_f hD1, show N - 1 + 1 = N by omega]
    by_cases heven : D % 2 = 0
    · let q := D / 2
      have hD2q : D = 2 * q := by omega
      have hmul : D * N = 2 * (q * N) := by rw [hD2q]; ring
      have hM : reqEdges (N - 1) D = q * N := by rw [hreq, hmul]; omega
      let edges : Fin (reqEdges (N - 1) D) → Fin N × Fin N := fun idx =>
        (⟨idx.val % N, Nat.mod_lt _ (by omega)⟩,
         ⟨(idx.val % N + 1) % N, Nat.mod_lt _ (by omega)⟩)
      refine ⟨edges, ?_, ?_⟩
      · intro idx hEq
        have hv := congrArg Fin.val hEq
        dsimp only [edges] at hv
        have hlt : idx.val % N < N := Nat.mod_lt _ (by omega)
        by_cases hlast : idx.val % N + 1 < N
        · rw [Nat.mod_eq_of_lt hlast] at hv; omega
        · have hEqN : idx.val % N + 1 = N := by omega
          rw [hEqN, Nat.mod_self] at hv; omega
      · intro g hnc
        have hbij : (Finset.univ.filter (fun idx : Fin (reqEdges (N - 1) D) =>
            g (edges idx).1 != g (edges idx).2)).card =
            (Finset.univ.filter (fun idx : Fin (q * N) =>
              g ⟨idx.val % N, Nat.mod_lt _ (by omega)⟩ !=
              g ⟨(idx.val % N + 1) % N, Nat.mod_lt _ (by omega)⟩)).card := by
          apply Finset.card_bij (fun idx _ => Fin.cast hM idx)
          · intro idx hidx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, edges] at hidx ⊢
            exact hidx
          · intro a _ b _ hEq; exact Fin.ext (congrArg (fun x : Fin (q * N) => x.val) hEq)
          · intro y hy
            refine ⟨Fin.cast hM.symm y, ?_, Fin.ext rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, edges] at hy ⊢
            exact hy
        rw [hbij, card_cycle_copies hN g]
        have hc2 := cycle_cut_ge_two hN g hnc
        nlinarith
    · let q := D / 2
      let h := N / 2
      let m := (N + 1) / 2
      have hq1 : 1 ≤ q := by omega
      have hD_eq : D = 2 * q + 1 := by omega
      have hmul : D * N = 2 * (q * N) + N := by rw [hD_eq]; ring
      have hM : reqEdges (N - 1) D = q * N + m := by
        rw [hreq, hmul]; dsimp only [m]; omega
      let edges : Fin (reqEdges (N - 1) D) → Fin N × Fin N := fun idx =>
        if hlt : idx.val < q * N then
          (⟨idx.val % N, Nat.mod_lt _ (by omega)⟩,
           ⟨(idx.val % N + 1) % N, Nat.mod_lt _ (by omega)⟩)
        else
          (⟨idx.val - q * N, by have := idx.isLt; omega⟩,
           ⟨(idx.val - q * N) + h, by have := idx.isLt; omega⟩)
      refine ⟨edges, ?_, ?_⟩
      · intro idx hEq
        have hv := congrArg Fin.val hEq
        dsimp only [edges] at hv
        by_cases hlt : idx.val < q * N
        · rw [dite_t hlt] at hv
          dsimp only at hv
          have hmod : idx.val % N < N := Nat.mod_lt _ (by omega)
          by_cases hlast : idx.val % N + 1 < N
          · rw [Nat.mod_eq_of_lt hlast] at hv; omega
          · have hEqN : idx.val % N + 1 = N := by omega
            rw [hEqN, Nat.mod_self] at hv; omega
        · rw [dite_f hlt] at hv
          dsimp only at hv
          omega
      · intro g hnc
        let A := Finset.univ.filter (fun idx : Fin (reqEdges (N - 1) D) =>
          idx.val < q * N ∧ (g (edges idx).1 != g (edges idx).2) = true)
        let Bset := Finset.univ.filter (fun idx : Fin (reqEdges (N - 1) D) =>
          ¬ (idx.val < q * N) ∧ (g (edges idx).1 != g (edges idx).2) = true)
        have hdisj : Disjoint A Bset := by
          rw [Finset.disjoint_left]
          intro idx h1 h2
          simp only [A, Bset, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact h2.1 h1.1
        have hunion : A ∪ Bset = Finset.univ.filter (fun idx : Fin (reqEdges (N - 1) D) =>
            g (edges idx).1 != g (edges idx).2) := by
          ext idx
          simp only [A, Bset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hlt : idx.val < q * N <;> simp [hlt]
        rw [← hunion, Finset.card_union_of_disjoint hdisj]
        have hA : A.card = q * (Finset.univ.filter (fun r : Fin N =>
            g r != g ⟨(r.val + 1) % N, Nat.mod_lt _ (by omega)⟩)).card := by
          rw [← card_cycle_copies hN g]
          apply Finset.card_bij (fun idx hidx =>
            ⟨idx.val, (Finset.mem_filter.mp hidx).2.1⟩)
          · intro idx hidx
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
            rcases hidx with ⟨hlt, hne⟩
            dsimp only [edges] at hne
            rw [dite_t hlt] at hne
            exact hne
          · intro a _ b _ hEq; exact Fin.ext (congrArg (fun x : Fin (q * N) => x.val) hEq)
          · intro y hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
            refine ⟨⟨y.val, by rw [hM]; omega⟩, ?_, Fin.ext rfl⟩
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, edges]
            refine ⟨y.isLt, ?_⟩
            rw [dite_t y.isLt]
            exact hy
        rw [hA]
        by_cases hchord : ∃ j : Nat, ∃ hj : j < m, g ⟨j, by omega⟩ ≠ g ⟨j + h, by omega⟩
        · rcases hchord with ⟨j, hj, hgj⟩
          have hBpos : 1 ≤ Bset.card := by
            apply Finset.card_pos.mpr
            refine ⟨⟨q * N + j, by rw [hM]; omega⟩, ?_⟩
            simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and, edges]
            have hnot : ¬ (q * N + j < q * N) := by omega
            refine ⟨hnot, ?_⟩
            rw [dite_f hnot]
            have h1 : (⟨q * N + j - q * N, by omega⟩ : Fin N) = ⟨j, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            have h2 : (⟨q * N + j - q * N + h, by omega⟩ : Fin N) = ⟨j + h, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [h1, h2]
            cases ha : g ⟨j, by omega⟩ <;> cases hb : g ⟨j + h, by omega⟩ <;> simp_all
          have hc2 := cycle_cut_ge_two hN g hnc
          nlinarith
        · push Not at hchord
          have hc4 := cycle_cut_ge_four_of_no_chord hN g hnc hchord
          nlinarith

-- ============================================================
-- Section D.4: Abstract L-lib-2080 equivalence
-- ============================================================

lemma xor_eq_iff_ne (a b c d sign : Bool) :
    ((if (a = b ↔ sign = true) then (1 : Nat) else 0) ≠
     (if (c = d ↔ sign = true) then (1 : Nat) else 0)) ↔
    (a != c) ≠ (b != d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases sign <;> decide

lemma arith_sub_add_one_pos (a b : Nat) : 1 ≤ 2 * a + b + 1 := by omega

lemma arith_zero_le (k : Nat) : 0 ≤ k := Nat.zero_le k

lemma arith_ge_two_of_ne_zero {d : Nat} (hd : d ≠ 0) : 2 ≤ d + 1 := by omega

lemma reqEdges_congr {d1 d2 D : Nat} (hd : d1 = d2)
    (dA : Decidable (d1 = 0)) (dB : Decidable (D = 1)) :
    (@ite Nat (d1 = 0) dA 0 (@ite Nat (D = 1) dB d1 ((D * (d1 + 1) + 1) / 2))) =
      reqEdges d2 D := by
  subst hd
  dsimp only [reqEdges]
  rw [ite_eq_ite_any dA _ 0 _, ite_eq_ite_any dB _ d1 _]

lemma abstract_2080
    {F Q : Type*} (q0 : Q) (fiber : Finset F) (read : F → Q → Nat)
    {B : Nat} (hB : 0 < B)
    (code : F → Fin B → Bool)
    (hcode_zero : ∀ w ∈ fiber, code w ⟨0, hB⟩ = false)
    (hcode_surj : ∀ v : Fin B → Bool, v ⟨0, hB⟩ = false → ∃ w ∈ fiber, code w = v)
    (hcode_inj : ∀ w ∈ fiber, ∀ v ∈ fiber, code w = code v → w = v)
    (hquery_class : ∀ q : Q, (∃ c : Nat, ∀ w ∈ fiber, read w q = c) ∨
      ∃ (i j : Fin B) (sign : Bool), i ≠ j ∧
        ∀ w ∈ fiber, read w q =
          @ite Nat (code w i = code w j ↔ sign = true) (Classical.propDecidable _) 1 0)
    (hquery_real : ∀ i j : Fin B, i ≠ j → ∃ (q : Q) (sign : Bool),
      ∀ w ∈ fiber, read w q =
        @ite Nat (code w i = code w j ↔ sign = true) (Classical.propDecidable _) 1 0)
    (pool : F) (hpool : pool ∈ fiber)
    (a k e t : Nat) (first : Fin a → Q) :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    let obs := fun (E : Finset (Fin a)) (w : F) (i : Fin a) =>
      if i ∈ E then (none : Option Nat) else some (read w (first i))
    let dist := fun (bank : Fin k → Q) (w v : F) =>
      (Finset.univ.filter (fun i => read w (bank i) ≠ read v (bank i))).card
    let safe := fun (E : Finset (Fin a)) (w v : F) (bank : Fin k → Q) =>
      w ≠ v → obs E w = obs E v → 2 * e + (t - E.card) + 1 ≤ dist bank w v
    let budget := ∀ E : Finset (Fin a), E.card ≤ t →
      let d := Nat.log2 (fiber.filter (fun w => obs E pool = obs E w)).card
      let D := 2 * e + (t - E.card) + 1
      (if d = 0 then 0 else if D = 1 then d else (D * (d + 1) + 1) / 2) ≤ k
    let adaptive := ∃ next : (Fin a → Option Nat) → Fin k → Q,
      ∀ E : Finset (Fin a), E.card ≤ t → ∀ w ∈ fiber, ∀ v ∈ fiber,
        safe E w v (next (obs E w))
    let maskOnly := ∃ next : Finset (Fin a) → Fin k → Q,
      ∀ E : Finset (Fin a), E.card ≤ t → ∀ w ∈ fiber, ∀ v ∈ fiber,
        safe E w v (next E)
    (adaptive ↔ budget) ∧ (maskOnly ↔ budget) := by
  intro obs dist safe budget adaptive maskOnly
  -- Query edge classification helper
  let qEdge : Q → Option (Fin B × Fin B) := fun q =>
    if h : ∃ (i j : Fin B) (sign : Bool), i ≠ j ∧
        ∀ w ∈ fiber, read w q =
          @ite Nat (code w i = code w j ↔ sign = true) (Classical.propDecidable _) 1 0 then
      some (Classical.choose h, Classical.choose (Classical.choose_spec h))
    else
      none
  have hqEdge_ne : ∀ (q : Q) (w v : F), w ∈ fiber → v ∈ fiber →
      (read w q ≠ read v q ↔
        match qEdge q with
        | none => False
        | some (u1, u2) => (code w u1 != code v u1) ≠ (code w u2 != code v u2)) := by
    intro q w v hw hv
    dsimp only [qEdge]
    by_cases h : ∃ (i j : Fin B) (sign : Bool), i ≠ j ∧
        ∀ w' ∈ fiber, read w' q =
          @ite Nat (code w' i = code w' j ↔ sign = true) (Classical.propDecidable _) 1 0
    · rw [dite_t h]
      let i := Classical.choose h
      let j := Classical.choose (Classical.choose_spec h)
      obtain ⟨sign, _, hreal⟩ := Classical.choose_spec (Classical.choose_spec h)
      rw [hreal w hw, hreal v hv]
      have h1 := ite_eq_ite_any (Classical.propDecidable (code w i = code w j ↔ sign = true))
        instDecidableIff 1 0
      have h2 := ite_eq_ite_any (Classical.propDecidable (code v i = code v j ↔ sign = true))
        instDecidableIff 1 0
      rw [h1, h2]
      exact xor_eq_iff_ne (code w i) (code w j) (code v i) (code v j) sign
    · rw [dite_f h]
      rcases hquery_class q with ⟨c, hc⟩ | hreal
      · rw [hc w hw, hc v hv]; simp
      · exact absurd hreal h
  -- For any mask E, define graph adjE on Fin B
  let adjE : Finset (Fin a) → Fin B → Fin B → Prop := fun E u1 u2 =>
    ∃ i : Fin a, i ∉ E ∧ qEdge (first i) = some (u1, u2)
  have hobs_iff : ∀ (E : Finset (Fin a)) (w v : F), w ∈ fiber → v ∈ fiber →
      (obs E w = obs E v ↔
        ∀ u1 u2, adjE E u1 u2 → (code w u1 != code v u1) = (code w u2 != code v u2)) := by
    intro E w v hw hv
    constructor
    · intro hEq u1 u2 hadj
      rcases hadj with ⟨i, hiE, hqi⟩
      have hi := congrFun hEq i
      dsimp only [obs] at hi
      rw [ite_f hiE, ite_f hiE] at hi
      have hr : read w (first i) = read v (first i) := Option.some.inj hi
      by_contra hne
      have hrne : read w (first i) ≠ read v (first i) :=
        (hqEdge_ne (first i) w v hw hv).mpr (by rw [hqi]; exact hne)
      exact hrne hr
    · intro hall
      funext i
      dsimp only [obs]
      by_cases hiE : i ∈ E
      · rw [ite_t hiE, ite_t hiE]
      · rw [ite_f hiE, ite_f hiE]
        congr 1
        by_contra hne
        have hq := (hqEdge_ne (first i) w v hw hv).mp hne
        cases hqi : qEdge (first i) with
        | none => rw [hqi] at hq; exact hq
        | some uv =>
            rw [hqi] at hq
            exact hq (hall uv.1 uv.2 ⟨i, hiE, hqi⟩)
  -- Cardinality of {w ∈ fiber | obs E pool = obs E w} = 2 ^ (numComps (adjE E) - 1)
  have hcard_obs : ∀ (E : Finset (Fin a)) (dP : DecidablePred (fun w => obs E pool = obs E w)),
      (@Finset.filter F (fun w => obs E pool = obs E w) dP fiber).card = 2 ^ (numComps (adjE E) - 1) := by
    intro E dP
    rw [← card_adj_const_zero hB (adjE E)]
    apply Finset.card_bij (fun (w : F) _ => fun u : Fin B => code pool u != code w u)
    · intro w hw
      rw [mem_filter_any] at hw
      rw [mem_filterC]
      refine ⟨mem_univ_d _, by dsimp only; rw [hcode_zero pool hpool, hcode_zero w hw.1]; rfl, ?_⟩
      exact (hobs_iff E pool w hpool hw.1).mp hw.2
    · intro w1 hw1 w2 hw2 hEq
      rw [mem_filter_any] at hw1 hw2
      apply hcode_inj w1 hw1.1 w2 hw2.1
      funext u
      have hu := congrFun hEq u
      cases h0 : code pool u <;> cases h1 : code w1 u <;> cases h2 : code w2 u <;> simp_all
    · intro x hx
      rw [mem_filterC] at hx
      let v : Fin B → Bool := fun u => code pool u != x u
      have hv0 : v ⟨0, hB⟩ = false := by
        dsimp only [v]; rw [hcode_zero pool hpool, hx.2.1]; rfl
      obtain ⟨w, hw, hcw⟩ := hcode_surj v hv0
      have hxor : ∀ u, (code pool u != code w u) = x u := by
        intro u; rw [hcw]; dsimp only [v]
        cases code pool u <;> cases x u <;> rfl
      refine ⟨w, ?_, funext hxor⟩
      rw [mem_filter_any]
      refine ⟨hw, (hobs_iff E pool w hpool hw).mpr ?_⟩
      intro u1 u2 hadj
      rw [hxor u1, hxor u2]
      exact hx.2.2 u1 u2 hadj
  have hd_eq : ∀ (E : Finset (Fin a)) (dP : DecidablePred (fun w => obs E pool = obs E w)),
      Nat.log2 (@Finset.filter F (fun w => obs E pool = obs E w) dP fiber).card =
        numComps (adjE E) - 1 := by
    intro E dP
    rw [hcard_obs E dP, Nat.log2_two_pow]
  -- Implication 1: maskOnly → adaptive
  have hMtoA : maskOnly → adaptive := by
    rintro ⟨nextM, hM⟩
    refine ⟨fun y => nextM (Finset.univ.filter (fun i => y i = none)), ?_⟩
    intro E hE w hw v hv
    have hmask : Finset.univ.filter (fun i : Fin a => obs E w i = none) = E := by
      ext i
      rw [mem_filter_any]
      simp only [mem_univ_d, true_and, obs]
      by_cases hi : i ∈ E
      · rw [ite_t hi]; simp [hi]
      · rw [ite_f hi]; simp [hi]
    dsimp only
    rw [hmask]
    exact hM E hE w hw v hv
  -- Implication 2: adaptive → budget
  have hAtoB : adaptive → budget := by
    rintro ⟨nextA, hA⟩ E hE
    dsimp only
    rw [reqEdges_congr (hd_eq E _)]
    let N := numComps (adjE E)
    have hNpos : 0 < N := numComps_pos hB (adjE E)
    let D := 2 * e + (t - E.card) + 1
    dsimp only [reqEdges]
    by_cases hd0 : N - 1 = 0
    · rw [ite_t hd0]; exact arith_zero_le k
    · rw [ite_f hd0]
      have hN2 : 2 ≤ N := arith_ge_two_of_ne_zero hd0 |> fun h => by
        rwa [Nat.sub_add_cancel hNpos] at h
      let bank : Fin k → Q := nextA (obs E pool)
      let cEdges : Fin k → Option (Fin N × Fin N) := fun i =>
        match qEdge (bank i) with
        | none => none
        | some (u1, u2) => some (compOf (adjE E) u1, compOf (adjE E) u2)
      have hcut_g : ∀ g : Fin N → Bool, (∃ u v : Fin N, g u ≠ g v) →
          D ≤ cutSize cEdges g := by
        intro g hnc
        let c0 : Fin N := compOf (adjE E) ⟨0, hB⟩
        let g' : Fin N → Bool := if g c0 then fun c => !(g c) else g
        have hg'0 : g' c0 = false := by
          dsimp only [g']
          cases hc : g c0
          · simp [hc]
          · simp [hc]
        have hg'cut : cutSize cEdges g' = cutSize cEdges g := by
          dsimp only [g']
          cases g c0
          · rfl
          · exact cutSize_not cEdges g
        have hg'nc : ∃ u : Fin N, g' u = true := by
          rcases hnc with ⟨u, v, huv⟩
          have hne : g' u ≠ g' v := by
            dsimp only [g']
            cases g c0
            · exact huv
            · exact fun h => huv (Bool.not_inj h)
          cases hu : g' u
          · cases hv : g' v
            · exact absurd (hu.trans hv.symm) hne
            · exact ⟨v, hv⟩
          · exact ⟨u, hu⟩
        let xv : Fin B → Bool := fun u => code pool u != g' (compOf (adjE E) u)
        have hxv0 : xv ⟨0, hB⟩ = false := by
          dsimp only [xv]; rw [hcode_zero pool hpool, hg'0]; rfl
        obtain ⟨v, hv, hcv⟩ := hcode_surj xv hxv0
        have hxor : ∀ u : Fin B, (code pool u != code v u) = g' (compOf (adjE E) u) := by
          intro u; rw [hcv]; dsimp only [xv]
          cases code pool u <;> cases g' (compOf (adjE E) u) <;> rfl
        have hvne : pool ≠ v := by
          intro hEq
          rcases hg'nc with ⟨c, hgc⟩
          obtain ⟨u, rfl⟩ := compOf_surj (adjE E) c
          have hxu := hxor u
          rw [hEq, hgc] at hxu
          cases code v u <;> simp at hxu
        have hobsEq : obs E pool = obs E v := by
          rw [hobs_iff E pool v hpool hv]
          intro u1 u2 hadj
          rw [hxor u1, hxor u2, compOf_eq_of_adj hadj]
        have hsafe := hA E hE pool hpool v hv hvne hobsEq
        rw [← hg'cut]
        have hdist_eq : dist bank pool v = cutSize cEdges g' := by
          dsimp only [dist, cutSize]
          congr 1
          ext i
          rw [mem_filter_any, mem_filter_any]
          simp only [mem_univ_d, true_and]
          rw [hqEdge_ne (bank i) pool v hpool hv]
          dsimp only [cEdges]
          cases qEdge (bank i) with
          | none => simp [edgeCrosses]
          | some uv =>
              dsimp only [edgeCrosses]
              rw [hxor uv.1, hxor uv.2]
              cases g' (compOf (adjE E) uv.1) <;> cases g' (compOf (adjE E) uv.2) <;> simp
        rw [← hdist_eq]
        exact hsafe
      by_cases hD1 : D = 1
      · rw [ite_t hD1]
        have hcut1 : ∀ g : Fin N → Bool, (∃ u v : Fin N, g u ≠ g v) → 1 ≤ cutSize cEdges g := by
          intro g hnc; rw [← hD1]; exact hcut_g g hnc
        exact min_edges_D1 hN2 cEdges hcut1
      · rw [ite_f hD1]
        have hEqN : N - 1 + 1 = N := Nat.sub_add_cancel hNpos
        rw [hEqN]
        exact min_edges_D2 hN2 cEdges hcut_g
  -- Implication 3: budget → maskOnly
  have hBtoM : budget → maskOnly := by
    intro hBgt
    let nextM : Finset (Fin a) → Fin k → Q := fun E =>
      if hE : E.card ≤ t then
        let N := numComps (adjE E)
        let D := 2 * e + (t - E.card) + 1
        if hd0 : N - 1 = 0 then
          fun _ => q0
        else
          let hNpos : 0 < N := numComps_pos hB (adjE E)
          let hN2 : 2 ≤ N := by
            have := arith_ge_two_of_ne_zero hd0
            rwa [Nat.sub_add_cancel hNpos] at this
          let hD1 : 1 ≤ D := arith_sub_add_one_pos e (t - E.card)
          let edges := Classical.choose (harary_exists hN2 hD1)
          let rep : Fin N → Fin B := fun c => Classical.choose (compOf_surj (adjE E) c)
          let qOf : Fin (reqEdges (N - 1) D) → Q := fun idx =>
            let c1 := (edges idx).1
            let c2 := (edges idx).2
            let hne : rep c1 ≠ rep c2 := fun hEq =>
              (Classical.choose_spec (harary_exists hN2 hD1)).1 idx
                (by
                  change c1 = c2
                  dsimp only [rep] at hEq
                  rw [← Classical.choose_spec (compOf_surj (adjE E) c1),
                      ← Classical.choose_spec (compOf_surj (adjE E) c2), hEq])
            Classical.choose (hquery_real (rep c1) (rep c2) hne)
          fun i => if hi : i.val < reqEdges (N - 1) D then qOf ⟨i.val, hi⟩ else q0
      else
        fun _ => q0
    refine ⟨nextM, ?_⟩
    intro E hE w hw v hv hne hobsEq
    let N := numComps (adjE E)
    have hNpos : 0 < N := numComps_pos hB (adjE E)
    let D := 2 * e + (t - E.card) + 1
    have hD1 : 1 ≤ D := arith_sub_add_one_pos e (t - E.card)
    have hconst : ∀ u1 u2, adjE E u1 u2 → (code w u1 != code v u1) = (code w u2 != code v u2) :=
      (hobs_iff E w v hw hv).mp hobsEq
    let rep : Fin N → Fin B := fun c => Classical.choose (compOf_surj (adjE E) c)
    have hrep : ∀ c, compOf (adjE E) (rep c) = c := fun c => Classical.choose_spec (compOf_surj (adjE E) c)
    let g : Fin N → Bool := fun c => code w (rep c) != code v (rep c)
    have hg_eq : ∀ u : Fin B, (code w u != code v u) = g (compOf (adjE E) u) := by
      intro u
      exact eq_of_compOf_eq hconst (hrep (compOf (adjE E) u)).symm
    have hg0 : g (compOf (adjE E) ⟨0, hB⟩) = false := by
      rw [← hg_eq ⟨0, hB⟩, hcode_zero w hw, hcode_zero v hv]; rfl
    have hg_nc : ∃ c1 c2 : Fin N, g c1 ≠ g c2 := by
      have hex_u : ∃ u : Fin B, code w u ≠ code v u := by
        by_contra hall
        push Not at hall
        exact hne (hcode_inj w hw v hv (funext hall))
      rcases hex_u with ⟨u, hu⟩
      refine ⟨compOf (adjE E) u, compOf (adjE E) ⟨0, hB⟩, ?_⟩
      rw [hg0, ← hg_eq u]
      cases h1 : code w u <;> cases h2 : code v u <;> simp_all
    have hd_ne : N - 1 ≠ 0 := by
      intro hd0
      rcases hg_nc with ⟨c1, c2, h12⟩
      have hN1 : N = 1 := Nat.le_antisymm (by rw [← Nat.sub_add_cancel hNpos, hd0]) hNpos
      have hcEq : c1 = c2 := Fin.ext (by
        have h1 : c1.val < 1 := hN1 ▸ c1.isLt
        have h2 : c2.val < 1 := hN1 ▸ c2.isLt
        exact (Nat.lt_one_iff.mp h1).trans (Nat.lt_one_iff.mp h2).symm)
      exact h12 (by rw [hcEq])
    have hN2 : 2 ≤ N := by
      have := arith_ge_two_of_ne_zero hd_ne
      rwa [Nat.sub_add_cancel hNpos] at this
    have hreq_le : reqEdges (N - 1) D ≤ k := by
      have hb := hBgt E hE
      dsimp only at hb
      rw [reqEdges_congr (hd_eq E _)] at hb
      exact hb
    let edges := Classical.choose (harary_exists hN2 hD1)
    have hedges := Classical.choose_spec (harary_exists hN2 hD1)
    have hcut_req := hedges.2 g hg_nc
    have hle_dist :
        (Finset.univ.filter (fun idx : Fin (reqEdges (N - 1) D) =>
          g (edges idx).1 != g (edges idx).2)).card ≤
        dist (nextM E) w v := by
      dsimp only [dist]
      rw [card_filter_eq_any Finset.univ (fun i : Fin k => read w (nextM E i) ≠ read v (nextM E i))
        _ (fun _ => Classical.propDecidable _)]
      let fEmb : Fin (reqEdges (N - 1) D) → Fin k := fun idx =>
        ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt hreq_le⟩
      apply Finset.card_le_card_of_injOn fEmb
      · intro idx hidx
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hidx
        rw [Finset.mem_coe, mem_filter_any]
        refine ⟨mem_univ_d _, ?_⟩
        have hiLt : (fEmb idx).val < reqEdges (N - 1) D := idx.isLt
        dsimp only [nextM]
        rw [dite_t hE, dite_f hd_ne, dite_t hiLt]
        let c1 := (edges idx).1
        let c2 := (edges idx).2
        have hrep_ne : rep c1 ≠ rep c2 := fun hEq =>
          hedges.1 idx (by change c1 = c2; rw [← hrep c1, ← hrep c2, hEq])
        obtain ⟨sign, hreal⟩ := Classical.choose_spec (hquery_real (rep c1) (rep c2) hrep_ne)
        change read w (Classical.choose (hquery_real (rep c1) (rep c2) hrep_ne)) ≠
               read v (Classical.choose (hquery_real (rep c1) (rep c2) hrep_ne))
        rw [hreal w hw, hreal v hv]
        have h1 := ite_eq_ite_any (Classical.propDecidable (code w (rep c1) = code w (rep c2) ↔ sign = true))
          instDecidableIff 1 0
        have h2 := ite_eq_ite_any (Classical.propDecidable (code v (rep c1) = code v (rep c2) ↔ sign = true))
          instDecidableIff 1 0
        rw [h1, h2, xor_eq_iff_ne]
        change g c1 ≠ g c2
        intro hEq
        change (g c1 != g c2) = true at hidx
        rw [hEq, bne_self_eq_false] at hidx
        exact Bool.noConfusion hidx
      · intro a _ b _ hEq
        exact Fin.ext (congrArg (fun x : Fin k => x.val) hEq)
    exact le_trans hcut_req hle_dist
  exact ⟨⟨hAtoB, fun hb => hMtoA (hBtoM hb)⟩, ⟨fun hm => hAtoB (hMtoA hm), hBtoM⟩⟩


lemma arith_two_mul_succ_pos (x : Nat) : 0 < 2 * (x + 1) := by omega

lemma arith_eq_one_of_pos_of_not_gt {c : Nat} (hpos : 0 < c) (hnot : ¬ (1 < c)) : c = 1 := by omega

end PEqualNP.Outside.L_lib_2080

theorem PEqualNP.Outside.L_lib_2080 : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ r s : Nat,
  let m := r+s+1
  let n := 2*m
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
  let Layout := Fin n → Fin n
  let pairs := layouts.product layouts
  let hits := fun (p : Layout × Layout) (x y : Fin n) =>
    (if p.1 x = y then 1 else 0 : Nat) + (if p.2 x = y then 1 else 0)
  let Edge := Fin n × Fin n
  let Query := Edge × Edge
  let read := fun (w : Finset Layout) (q : Query) =>
    (if w.card = 1 then 2 else 1) *
      (w.filter (fun M => M q.1.1 = q.1.2 ∧ M q.2.1 = q.2.2)).card
  ∀ p ∈ pairs,
    let pool := ({p.1,p.2} : Finset Layout)
    let fiber := (pairs.filter (fun q => ∀ x y, hits p x y = hits q x y)).image
      (fun q => ({q.1,q.2} : Finset Layout))
    ∀ (a k e t : Nat) (first : Fin a → Query),
      let obs := fun (E : Finset (Fin a)) (w : Finset Layout) (i : Fin a) =>
        if i ∈ E then (none : Option Nat) else some (read w (first i))
      let dist := fun (bank : Fin k → Query) (w v : Finset Layout) =>
        (Finset.univ.filter (fun i => read w (bank i) ≠ read v (bank i))).card
      let safe := fun (E : Finset (Fin a)) (w v : Finset Layout) (bank : Fin k → Query) =>
        w ≠ v → obs E w = obs E v → 2*e + (t-E.card) + 1 ≤ dist bank w v
      let budget := ∀ E : Finset (Fin a), E.card ≤ t →
        let d := Nat.log2 (fiber.filter (fun w => obs E pool = obs E w)).card
        let D := 2*e + (t-E.card) + 1
        (if d = 0 then 0 else if D = 1 then d else (D*(d+1)+1)/2) ≤ k
      let adaptive := ∃ next : (Fin a → Option Nat) → Fin k → Query,
        ∀ E : Finset (Fin a), E.card ≤ t → ∀ w ∈ fiber, ∀ v ∈ fiber,
          safe E w v (next (obs E w))
      let maskOnly := ∃ next : Finset (Fin a) → Fin k → Query,
        ∀ E : Finset (Fin a), E.card ≤ t → ∀ w ∈ fiber, ∀ v ∈ fiber,
          safe E w v (next E)
      (adaptive ↔ budget) ∧ (maskOnly ↔ budget) := by
  intro r s m n b sites singles starts layouts Layout pairs hits Edge Query read p hp pool fiber a k e t first obs dist safe budget adaptive maskOnly
  have hn0 : 0 < n := PEqualNP.Outside.L_lib_2080.arith_two_mul_succ_pos (r + s)
  let x0 : Fin n := ⟨0, hn0⟩
  let q0 : Query := ((x0, x0), (x0, x0))
  have hpool : pool ∈ fiber := by
    dsimp only [fiber, pool]
    rw [PEqualNP.Outside.L_lib_2080.mem_image_any]
    exact ⟨p, (PEqualNP.Outside.L_lib_2080.mem_filter_any _ _ _).mpr ⟨hp, fun _ _ => rfl⟩, rfl⟩
  by_cases hfib : 1 < fiber.card
  · have h2075 := PEqualNP.Outside.L_lib_2080.fiber_code_thm r s p hp hfib
    rcases h2075 with ⟨code, himg, hinj, hclass, hreal⟩
    have hB : 0 < Nat.log2 fiber.card + 1 := Nat.succ_pos _
    have hcode_zero : ∀ w ∈ fiber, code w ⟨0, hB⟩ = false := by
      intro w hw
      have hmem := (Finset.ext_iff.mp himg (code w)).mp
        ((PEqualNP.Outside.L_lib_2080.mem_image_any _ _ _ _).mpr ⟨w, hw, rfl⟩)
      exact ((PEqualNP.Outside.L_lib_2080.mem_filter_any _ _ _).mp hmem).2
    have hcode_surj : ∀ v : Fin (Nat.log2 fiber.card + 1) → Bool,
        v ⟨0, hB⟩ = false → ∃ w ∈ fiber, code w = v := by
      intro v hv0
      have hmem := (Finset.ext_iff.mp himg v).mpr
        ((PEqualNP.Outside.L_lib_2080.mem_filter_any _ _ _).mpr
          ⟨PEqualNP.Outside.L_lib_2080.mem_univ_any _ _, hv0⟩)
      exact (PEqualNP.Outside.L_lib_2080.mem_image_any _ _ _ _).mp hmem
    exact PEqualNP.Outside.L_lib_2080.abstract_2080 q0 fiber read hB code
      hcode_zero hcode_surj hinj hclass hreal pool hpool a k e t first
  · have hcard1 : fiber.card = 1 :=
      PEqualNP.Outside.L_lib_2080.arith_eq_one_of_pos_of_not_gt (Finset.card_pos.mpr ⟨pool, hpool⟩) hfib
    have huniq : ∀ w ∈ fiber, w = pool := by
      rcases Finset.card_eq_one.mp hcard1 with ⟨u, hu⟩
      have hpu : pool = u := Finset.mem_singleton.mp (hu ▸ hpool)
      intro w hw
      rw [hpu]
      exact Finset.mem_singleton.mp (hu ▸ hw)
    have hbud : budget := by
      intro E _hE
      dsimp only
      have hfilt : @Finset.filter (Finset Layout) (fun w => obs E pool = obs E w)
          (fun _ => Classical.propDecidable _) fiber = {pool} := by
        ext w
        rw [PEqualNP.Outside.L_lib_2080.mem_filter_any, Finset.mem_singleton]
        constructor
        · intro hw; exact huniq w hw.1
        · rintro rfl; exact ⟨hpool, rfl⟩
      have hlog0 : Nat.log2 (@Finset.filter (Finset Layout) (fun w => obs E pool = obs E w)
          (fun _ => Classical.propDecidable _) fiber).card = 0 := by
        rw [hfilt, Finset.card_singleton]; rfl
      rw [PEqualNP.Outside.L_lib_2080.reqEdges_congr hlog0]
      exact Nat.zero_le k
    have hadap : adaptive := by
      refine ⟨fun _ _ => q0, fun E _hE w hw v hv hne _ => ?_⟩
      exact absurd ((huniq w hw).trans (huniq v hv).symm) hne
    have hmask : maskOnly := by
      refine ⟨fun _ _ => q0, fun E _hE w hw v hv hne _ => ?_⟩
      exact absurd ((huniq w hw).trans (huniq v hv).symm) hne
    exact ⟨⟨fun _ => hbud, fun _ => hadap⟩, ⟨fun _ => hbud, fun _ => hmask⟩⟩
