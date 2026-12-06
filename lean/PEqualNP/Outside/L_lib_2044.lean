import Mathlib


namespace PEqualNP.Outside.L_lib_2044
namespace Base2043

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

lemma pathH_zero_right (r : Nat) (x y : Nat) :
    pathH r 0 (List.replicate r true) (x, y) = if x < r + 1 ∧ y = x then 1 else 0 := by
  have hw : List.replicate r true ∈ suffPaths r 0 := mem_suffPaths_zero_right.mpr rfl
  have haux : ∀ k i : Nat, i + k = r →
      pathH_aux r 0 i 0 true (List.replicate k true) (x, y) =
        if i ≤ x ∧ x ≤ r ∧ y = x then 1 else 0 := by
    intro k
    induction k with
    | zero =>
        intro i hi
        simp only [List.replicate_zero, pathH_aux, curX, Prod.mk.injEq]
        split_ifs <;> omega
    | succ k ih =>
        intro i hi
        simp only [List.replicate_succ, pathH_aux, curX, Prod.mk.injEq]
        rw [ih (i + 1) (by omega)]
        split_ifs <;> omega
  have h := haux r 0 (by omega)
  change pathH_aux r 0 0 0 true (List.replicate r true) (x, y) = _
  rw [h]
  split_ifs <;> omega

lemma pathH_zero_left (s : Nat) (x y : Nat) :
    pathH 0 s (List.replicate s false) (x, y) =
      if x < s + 1 ∧ y = (x + s) % (s + 1) then 1 else 0 := by
  have haux : ∀ k j : Nat, j + k = s → 0 < j →
      pathH_aux 0 s 0 j false (List.replicate k false) (x, y) =
        if 1 ≤ x ∧ x ≤ s + 1 - j ∧ y + 1 = x then 1 else 0 := by
    intro k
    induction k with
    | zero =>
        intro j hj hjpos
        simp only [List.replicate_zero, pathH_aux, curX, Prod.mk.injEq]
        split_ifs <;> omega
    | succ k ih =>
        intro j hj hjpos
        simp only [List.replicate_succ, pathH_aux, curX, Prod.mk.injEq]
        rw [ih (j + 1) (by omega) (by omega)]
        split_ifs <;> omega
  cases s with
  | zero =>
      simp only [List.replicate_zero, pathH, pathH_aux, curX, Prod.mk.injEq,
        Nat.zero_add, Nat.add_zero, Nat.mod_one]
      split_ifs <;> omega
  | succ s' =>
      change pathH_aux 0 (s' + 1) 0 0 true (false :: List.replicate s' false) (x, y) = _
      simp only [pathH_aux, curX, Prod.mk.injEq, Nat.zero_add, Nat.sub_zero]
      rw [haux s' 1 (by omega) (by omega)]
      simp only [Nat.add_sub_cancel]
      by_cases h1 : x = 0 ∧ y = s' + 1
      · have h2 : ¬ (1 ≤ x ∧ x ≤ s' + 1 ∧ y + 1 = x) := by omega
        have h3 : x < s' + 1 + 1 ∧ y = (x + (s' + 1)) % (s' + 1 + 1) := by
          rcases h1 with ⟨rfl, rfl⟩
          exact ⟨by omega, by simp [Nat.mod_eq_of_lt (show s' + 1 < s' + 1 + 1 by omega)]⟩
        rw [ite_t h1, ite_f h2, ite_t h3]
      · by_cases h2 : 1 ≤ x ∧ x ≤ s' + 1 ∧ y + 1 = x
        · have h3 : x < s' + 1 + 1 ∧ y = (x + (s' + 1)) % (s' + 1 + 1) := by
            refine ⟨by omega, ?_⟩
            have : x + (s' + 1) = (x - 1) + (s' + 1 + 1) := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            omega
          rw [ite_f h1, ite_t h2, ite_t h3]
        · have h3 : ¬ (x < s' + 1 + 1 ∧ y = (x + (s' + 1)) % (s' + 1 + 1)) := by
            rintro ⟨hxlt, hy⟩
            by_cases hx0 : x = 0
            · apply h1
              subst hx0
              simp only [Nat.zero_add, Nat.mod_eq_of_lt (show s' + 1 < s' + 1 + 1 by omega)] at hy
              exact ⟨rfl, hy⟩
            · apply h2
              have : x + (s' + 1) = (x - 1) + (s' + 1 + 1) := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hy
              omega
          rw [ite_f h1, ite_f h2, ite_f h3]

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

lemma pathH_row_col_sums (r s : Nat) {w : List Bool} (hw : w ∈ suffPaths r s) :
    (∀ x < r + s + 1, (∑ y ∈ Finset.range (r + s + 1), pathH r s w (x, y)) = 1) ∧
    (∀ y < r + s + 1, (∑ x ∈ Finset.range (r + s + 1), pathH r s w (x, y)) = 1) := by
  have hw0 : w ∈ suffPaths (r - 0) (s - 0) := by simpa using hw
  have hnd := nodup_flatPairs_pathPairs r s w 0 0 0 (Nat.zero_le _) (Nat.zero_le _) hw0 (Or.inl le_rfl)
  have hflat : ∀ t, t ∈ flatPairs (pathPairs r s 0 0 0 w) ↔ t < 2 * (r + s + 1) := by
    intro t
    rw [mem_flatPairs_pathPairs r s w 0 0 0 t (Nat.zero_le _) (Nat.zero_le _) hw0]
    omega
  have hpar := pathPairs_parity r s w 0 0 0 (Nat.zero_le _) (Nat.zero_le _) hw0 rfl
  have hcur0 : 2 * curX r s 0 0 true = 0 := by simp [curX]
  have hmem : ∀ x y, pathH r s w (x, y) =
      if (2 * x, 2 * y + 1) ∈ pathPairs r s 0 0 0 w then 1 else 0 := by
    intro x y
    have h := pathH_aux_eq_mem r s w 0 0 true x y (Nat.zero_le _) (Nat.zero_le _) hw0 (by simp)
    rw [hcur0] at h
    exact h
  constructor
  · intro x hx
    have h2x := (hflat (2 * x)).mpr (by omega)
    have hp := lookupPair_props hnd h2x
    rcases hp.2.2.2 with hA | hB
    · have hodd : (lookupPair (pathPairs r s 0 0 0 w) (2 * x)) % 2 = 1 := (hpar _ hA).2
      have hlt : lookupPair (pathPairs r s 0 0 0 w) (2 * x) < 2 * (r + s + 1) := (hflat _).mp hp.1
      let y0 := lookupPair (pathPairs r s 0 0 0 w) (2 * x) / 2
      have hy0lt : y0 < r + s + 1 := by omega
      have hy0eq : 2 * y0 + 1 = lookupPair (pathPairs r s 0 0 0 w) (2 * x) := by omega
      rw [Finset.sum_eq_single y0]
      · rw [hmem, hy0eq, ite_t hA]
      · intro y _ hyne
        rw [hmem]
        apply ite_f
        intro hmem'
        have hEq := lookupPair_left hnd hmem'
        omega
      · intro hnot; exact absurd (Finset.mem_range.mpr hy0lt) hnot
    · exfalso; have := (hpar _ hB).2; omega
  · intro y hy
    have h2y := (hflat (2 * y + 1)).mpr (by omega)
    have hp := lookupPair_props hnd h2y
    rcases hp.2.2.2 with hA | hB
    · exfalso; have := (hpar _ hA).1; omega
    · have heven : (lookupPair (pathPairs r s 0 0 0 w) (2 * y + 1)) % 2 = 0 := (hpar _ hB).1
      have hlt : lookupPair (pathPairs r s 0 0 0 w) (2 * y + 1) < 2 * (r + s + 1) := (hflat _).mp hp.1
      let x0 := lookupPair (pathPairs r s 0 0 0 w) (2 * y + 1) / 2
      have hx0lt : x0 < r + s + 1 := by omega
      have hx0eq : 2 * x0 = lookupPair (pathPairs r s 0 0 0 w) (2 * y + 1) := by omega
      rw [Finset.sum_eq_single x0]
      · rw [hmem, hx0eq, ite_t hB]
      · intro x _ hxne
        rw [hmem]
        apply ite_f
        intro hmem'
        have hEq := lookupPair_right hnd hmem'
        omega
      · intro hnot; exact absurd (Finset.mem_range.mpr hx0lt) hnot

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

lemma sum_range_split_allowed {m : Nat} (f : Nat → Nat) (p : Nat → Prop) [DecidablePred p]
    (hz : ∀ y < m, ¬ p y → f y = 0) :
    (∑ y ∈ Finset.range m, f y) = ∑ y ∈ (Finset.range m).filter p, f y := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range m) p f]
  have h0 : ∑ y ∈ (Finset.range m).filter (fun y => ¬ p y), f y = 0 := by
    apply Finset.sum_eq_zero
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_range] at hy
    exact hz y hy.1 hy.2
  rw [h0, add_zero]

lemma rhs_to_validFlow {r s N : Nat} (hr : 0 < r) (hs : 0 < s) (H : Nat × Nat → Nat)
    (hall : ∀ x y, H (x, y) ≠ 0 → allowed r s x y)
    (hrow : ∀ x < r + s + 1, (∑ y ∈ Finset.range (r + s + 1), H (x, y)) = N)
    (hcol : ∀ y < r + s + 1, (∑ x ∈ Finset.range (r + s + 1), H (x, y)) = N)
    (hprefL : ∀ k j, k ≤ r → j ≤ s →
      (∑ t ∈ Finset.range k, leftOut r s H t j) ≤ ∑ t ∈ Finset.range k, leftIn r s H t j)
    (hprefR : ∀ k i, k ≤ s → i ≤ r →
      (∑ t ∈ Finset.range k, rightOut r s H t i) ≤ ∑ t ∈ Finset.range k, rightIn r s H t i) :
    let fL := fun k j => (∑ t ∈ Finset.range k, leftIn r s H t j) -
      (∑ t ∈ Finset.range k, leftOut r s H t j)
    let fR := fun k i => (∑ t ∈ Finset.range k, rightIn r s H t i) -
      (∑ t ∈ Finset.range k, rightOut r s H t i)
    ValidFlow r s N H fL fR := by
  let m := r + s + 1
  let fL := fun k j => (∑ t ∈ Finset.range k, leftIn r s H t j) -
    (∑ t ∈ Finset.range k, leftOut r s H t j)
  let fR := fun k i => (∑ t ∈ Finset.range k, rightIn r s H t i) -
    (∑ t ∈ Finset.range k, rightOut r s H t i)
  have hrow0 : H (0, 0) + H (0, m - 1) = N := by
    have h := hrow 0 (by omega)
    rw [sum_range_split_allowed (fun y => H (0, y)) (fun y => y = 0 ∨ y = m - 1)] at h
    · have hflt : (Finset.range m).filter (fun y => y = 0 ∨ y = m - 1) = {0, m - 1} := by
        ext y; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
          Finset.mem_singleton]; omega
      rw [hflt, Finset.sum_pair (by omega)] at h
      exact h
    · intro y hy hnot
      by_contra hne
      have := hall 0 y hne
      simp only [allowed] at this
      omega
  have hcolr : H (r, r) + H (r + 1, r) = N := by
    have h := hcol r (by omega)
    rw [sum_range_split_allowed (fun x => H (x, r)) (fun x => x = r ∨ x = r + 1)] at h
    · have hflt : (Finset.range m).filter (fun x => x = r ∨ x = r + 1) = {r, r + 1} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
          Finset.mem_singleton]; omega
      rw [hflt, Finset.sum_pair (by omega)] at h
      exact h
    · intro x hx hnot
      by_contra hne
      have := hall x r hne
      simp only [allowed] at this
      omega
  have hrow_mid : ∀ x, 0 < x → x ≤ r →
      H (x, x) + ∑ j ∈ Finset.range s, H (x, m - j - 1) = N := by
    intro x hx1 hx2
    have h := hrow x (by omega)
    rw [sum_range_split_allowed (fun y => H (x, y)) (fun y => y = x ∨ (r < y ∧ y < m))] at h
    · have hbij : (∑ y ∈ (Finset.range m).filter (fun y => y = x ∨ (r < y ∧ y < m)), H (x, y)) =
          H (x, x) + ∑ j ∈ Finset.range s, H (x, m - j - 1) := by
        have hflt : (Finset.range m).filter (fun y => y = x ∨ (r < y ∧ y < m)) =
            insert x ((Finset.range s).image (fun j => m - j - 1)) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_image]
          constructor
          · rintro ⟨hy, rfl | ⟨h1, h2⟩⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨m - 1 - y, by omega, by omega⟩
          · rintro (rfl | ⟨j, hj, rfl⟩)
            · exact ⟨by omega, Or.inl rfl⟩
            · exact ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩
        rw [hflt, Finset.sum_insert, Finset.sum_image]
        · intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_range] at ha hb
          dsimp only at hab; omega
        · simp only [Finset.mem_image, Finset.mem_range]
          rintro ⟨j, hj, hEq⟩; omega
      rw [hbij] at h; exact h
    · intro y hy hnot
      by_contra hne
      have := hall x y hne
      simp only [allowed] at this; omega
  have hrow_high : ∀ x, r < x → x < m →
      H (x, x - 1) + ∑ t ∈ Finset.range r, H (x, t) = N := by
    intro x hx1 hx2
    have h := hrow x (by omega)
    rw [sum_range_split_allowed (fun y => H (x, y)) (fun y => y = x - 1 ∨ y < r)] at h
    · have hflt : (Finset.range m).filter (fun y => y = x - 1 ∨ y < r) =
          insert (x - 1) (Finset.range r) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
        omega
      rw [hflt, Finset.sum_insert (by simp only [Finset.mem_range]; omega)] at h
      exact h
    · intro y hy hnot
      by_contra hne
      have := hall x y hne
      simp only [allowed] at this; omega
  have hcol_low : ∀ y, y < r →
      H (y, y) + ∑ j ∈ Finset.range s, H (m - j - 1, y) = N := by
    intro y hy
    have h := hcol y (by omega)
    rw [sum_range_split_allowed (fun x => H (x, y)) (fun x => x = y ∨ (r < x ∧ x < m))] at h
    · have hflt : (Finset.range m).filter (fun x => x = y ∨ (r < x ∧ x < m)) =
          insert y ((Finset.range s).image (fun j => m - j - 1)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_image]
        constructor
        · rintro ⟨hx, rfl | ⟨h1, h2⟩⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨m - 1 - x, by omega, by omega⟩
        · rintro (rfl | ⟨j, hj, rfl⟩)
          · exact ⟨by omega, Or.inl rfl⟩
          · exact ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩
      rw [hflt, Finset.sum_insert, Finset.sum_image] at h
      · exact h
      · intro a ha b hb hab; simp only [Finset.mem_coe, Finset.mem_range] at ha hb
        dsimp only at hab; omega
      · simp only [Finset.mem_image, Finset.mem_range]; rintro ⟨j, hj, hEq⟩; omega
    · intro x hx hnot
      by_contra hne
      have := hall x y hne
      simp only [allowed] at this; omega
  have hcol_high : ∀ y, r < y → y < m →
      (if y = m - 1 then H (0, m - 1) else H (y + 1, y)) +
        ∑ t ∈ Finset.range r, H (t + 1, y) = N := by
    intro y hy1 hy2
    have h := hcol y (by omega)
    let extX := if y = m - 1 then 0 else y + 1
    rw [sum_range_split_allowed (fun x => H (x, y)) (fun x => x = extX ∨ (0 < x ∧ x ≤ r))] at h
    · have hflt : (Finset.range m).filter (fun x => x = extX ∨ (0 < x ∧ x ≤ r)) =
          insert extX ((Finset.range r).image (fun t => t + 1)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_image]
        constructor
        · rintro ⟨hx, rfl | ⟨h1, h2⟩⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨x - 1, by omega, by omega⟩
        · rintro (rfl | ⟨t, ht, rfl⟩)
          · refine ⟨?_, Or.inl rfl⟩; dsimp [extX]; split_ifs <;> omega
          · exact ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩
      rw [hflt, Finset.sum_insert, Finset.sum_image] at h
      · convert h using 2
        dsimp [extX]; split_ifs with hEq <;> simp [hEq]
      · intro a _ b _ hab; dsimp only at hab; omega
      · simp only [Finset.mem_image, Finset.mem_range]
        rintro ⟨t, ht, hEq⟩; dsimp [extX] at hEq; split_ifs at hEq; omega
    · intro x hx hnot
      by_contra hne
      have := hall x y hne
      simp only [allowed] at this
      dsimp [extX] at hnot
      split_ifs at hnot <;> omega
  have hfL_end : ∀ j ≤ s, fL r j = 0 := by
    intro j hj
    dsimp only [fL]
    have hEq : (∑ t ∈ Finset.range r, leftIn r s H t j) =
        ∑ t ∈ Finset.range r, leftOut r s H t j := by
      by_cases hj0 : j = 0
      · subst hj0
        have hin : (∑ t ∈ Finset.range r, leftIn r s H t 0) = H (0, 0) := by
          rw [Finset.sum_eq_single 0]
          · simp [leftIn]
          · intro t _ ht; simp [leftIn, ht]
          · intro hnot; exact absurd (Finset.mem_range.mpr hr) hnot
        have hout : (∑ t ∈ Finset.range r, leftOut r s H t 0) =
            ∑ t ∈ Finset.range r, H (t + 1, m - 1) := by
          apply Finset.sum_congr rfl
          intro t _; simp [leftOut, show 0 ≠ s by omega, m]
        have hch := hcol_high (m - 1) (by omega) (by omega)
        simp only [↓reduceIte] at hch
        omega
      · by_cases hjs : j = s
        · subst j
          have hin : (∑ t ∈ Finset.range r, leftIn r s H t s) =
              ∑ t ∈ Finset.range r, H (r + 1, t) := by
            apply Finset.sum_congr rfl
            intro t _; simp [leftIn, show s ≠ 0 by omega, show r + s + 1 - s = r + 1 by omega]
          have hout : (∑ t ∈ Finset.range r, leftOut r s H t s) = H (r, r) := by
            rw [Finset.sum_eq_single (r - 1)]
            · simp [leftOut, show r - 1 + 1 = r by omega]
            · intro t ht hne; simp only [Finset.mem_range] at ht
              simp [leftOut, show t + 1 ≠ r by omega]
            · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
          have hrh := hrow_high (r + 1) (by omega) (by omega)
          simp only [Nat.add_sub_cancel] at hrh
          omega
        · have hin : (∑ t ∈ Finset.range r, leftIn r s H t j) =
              ∑ t ∈ Finset.range r, H (m - j, t) := by
            apply Finset.sum_congr rfl
            intro t _; simp [leftIn, hj0, m]
          have hout : (∑ t ∈ Finset.range r, leftOut r s H t j) =
              ∑ t ∈ Finset.range r, H (t + 1, m - j - 1) := by
            apply Finset.sum_congr rfl
            intro t _; simp [leftOut, hjs, m]
          have hrh := hrow_high (m - j) (by omega) (by omega)
          have hch := hcol_high (m - j - 1) (by omega) (by omega)
          have hne : m - j - 1 ≠ m - 1 := by omega
          rw [ite_f hne, show m - j - 1 + 1 = m - j by omega] at hch
          omega
    omega
  have hfR_end : ∀ i ≤ r, fR s i = 0 := by
    intro i hi
    dsimp only [fR]
    have hEq : (∑ t ∈ Finset.range s, rightIn r s H t i) =
        ∑ t ∈ Finset.range s, rightOut r s H t i := by
      by_cases hi0 : i = 0
      · subst hi0
        have hin : (∑ t ∈ Finset.range s, rightIn r s H t 0) = H (0, m - 1) := by
          rw [Finset.sum_eq_single 0]
          · simp [rightIn, m]
          · intro t _ ht; simp [rightIn, ht]
          · intro hnot; exact absurd (Finset.mem_range.mpr hs) hnot
        have hout : (∑ t ∈ Finset.range s, rightOut r s H t 0) =
            ∑ t ∈ Finset.range s, H (m - t - 1, 0) := by
          apply Finset.sum_congr rfl
          intro t _; simp [rightOut, show 0 ≠ r by omega, m]
        have hcl := hcol_low 0 hr
        omega
      · by_cases hir : i = r
        · subst i
          have hin : (∑ t ∈ Finset.range s, rightIn r s H t r) =
              ∑ t ∈ Finset.range s, H (r, m - t - 1) := by
            apply Finset.sum_congr rfl
            intro t _; simp [rightIn, show r ≠ 0 by omega, m]
          have hout : (∑ t ∈ Finset.range s, rightOut r s H t r) = H (r + 1, r) := by
            rw [Finset.sum_eq_single (s - 1)]
            · simp [rightOut, show s - 1 + 1 = s by omega, show r + s + 1 - (s - 1) - 1 = r + 1 by omega]
            · intro t ht hne; simp only [Finset.mem_range] at ht
              simp [rightOut, show t + 1 ≠ s by omega]
            · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
          have hrm := hrow_mid r hr le_rfl
          omega
        · have hin : (∑ t ∈ Finset.range s, rightIn r s H t i) =
              ∑ t ∈ Finset.range s, H (i, m - t - 1) := by
            apply Finset.sum_congr rfl
            intro t _; simp [rightIn, hi0, m]
          have hout : (∑ t ∈ Finset.range s, rightOut r s H t i) =
              ∑ t ∈ Finset.range s, H (m - t - 1, i) := by
            apply Finset.sum_congr rfl
            intro t _; simp [rightOut, hir, m]
          have hrm := hrow_mid i (by omega) hi
          have hcl := hcol_low i (by omega)
          omega
    omega
  have hconsL : ∀ t < r, ∀ j ≤ s,
      fL (t + 1) j + leftOut r s H t j = fL t j + leftIn r s H t j := by
    intro t ht j hj
    dsimp only [fL]
    have h1 := hprefL t j (by omega) hj
    have h2 := hprefL (t + 1) j (by omega) hj
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at h2 ⊢
    omega
  have hconsR : ∀ t < s, ∀ i ≤ r,
      fR (t + 1) i + rightOut r s H t i = fR t i + rightIn r s H t i := by
    intro t ht i hi
    dsimp only [fR]
    have h1 := hprefR t i (by omega) hi
    have h2 := hprefR (t + 1) i (by omega) hi
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at h2 ⊢
    omega
  have hdiagL : ∀ k, k < r →
      (∑ j ∈ Finset.range (s + 1), fL k j) = if k = 0 then 0 else H (k, k) := by
    intro k
    induction k with
    | zero => intro _; simp [fL]
    | succ k ih =>
        intro hk
        have hih := ih (by omega)
        have hsum_cons : (∑ j ∈ Finset.range (s + 1), fL (k + 1) j) +
            (∑ j ∈ Finset.range (s + 1), leftOut r s H k j) =
            (∑ j ∈ Finset.range (s + 1), fL k j) +
            (∑ j ∈ Finset.range (s + 1), leftIn r s H k j) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j hj
          exact hconsL k (by omega) j (by simp only [Finset.mem_range] at hj; omega)
        have hout_sum : (∑ j ∈ Finset.range (s + 1), leftOut r s H k j) =
            ∑ j ∈ Finset.range s, H (k + 1, m - j - 1) := by
          rw [Finset.sum_range_succ]
          have hlast : leftOut r s H k s = 0 := by simp [leftOut, show k + 1 ≠ r by omega]
          rw [hlast, add_zero]
          apply Finset.sum_congr rfl
          intro j hj; simp only [Finset.mem_range] at hj
          simp [leftOut, show j ≠ s by omega, m]
        have hin_sum : (∑ j ∈ Finset.range (s + 1), leftIn r s H k j) =
            (if k = 0 then H (0, 0) else 0) + ∑ j ∈ Finset.range s, H (m - j - 1, k) := by
          rw [Finset.sum_range_succ', add_comm]
          have h0 : leftIn r s H k 0 = if k = 0 then H (0, 0) else 0 := by simp [leftIn]
          rw [h0]
          congr 1
        have hrm := hrow_mid (k + 1) (by omega) (by omega)
        have hcl := hcol_low k (by omega)
        rw [hih, hout_sum, hin_sum] at hsum_cons
        by_cases hk0 : k = 0
        · subst hk0
          simp only [↓reduceIte, zero_add, Nat.one_ne_zero] at hsum_cons hcl hrm ⊢
          omega
        · simp only [hk0, ↓reduceIte, zero_add, Nat.add_eq_zero_iff, one_ne_zero,
            and_false] at hsum_cons ⊢
          omega
  have hdiagR : ∀ k, k < s →
      (∑ i ∈ Finset.range (r + 1), fR k i) = if k = 0 then 0 else H (m - k, m - k - 1) := by
    intro k
    induction k with
    | zero => intro _; simp [fR]
    | succ k ih =>
        intro hk
        have hih := ih (by omega)
        have hsum_cons : (∑ i ∈ Finset.range (r + 1), fR (k + 1) i) +
            (∑ i ∈ Finset.range (r + 1), rightOut r s H k i) =
            (∑ i ∈ Finset.range (r + 1), fR k i) +
            (∑ i ∈ Finset.range (r + 1), rightIn r s H k i) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i hi
          exact hconsR k (by omega) i (by simp only [Finset.mem_range] at hi; omega)
        have hout_sum : (∑ i ∈ Finset.range (r + 1), rightOut r s H k i) =
            ∑ i ∈ Finset.range r, H (m - k - 1, i) := by
          rw [Finset.sum_range_succ]
          have hlast : rightOut r s H k r = 0 := by simp [rightOut, show k + 1 ≠ s by omega]
          rw [hlast, add_zero]
          apply Finset.sum_congr rfl
          intro i hi; simp only [Finset.mem_range] at hi
          simp [rightOut, show i ≠ r by omega, m]
        have hin_sum : (∑ i ∈ Finset.range (r + 1), rightIn r s H k i) =
            (if k = 0 then H (0, m - 1) else 0) + ∑ t ∈ Finset.range r, H (t + 1, m - k - 1) := by
          rw [Finset.sum_range_succ', add_comm]
          have h0 : rightIn r s H k 0 = if k = 0 then H (0, m - 1) else 0 := by simp [rightIn, m]
          rw [h0]
          congr 1
        have hrh := hrow_high (m - (k + 1)) (by omega) (by omega)
        have hch := hcol_high (m - k - 1) (by omega) (by omega)
        rw [hih, hout_sum, hin_sum] at hsum_cons
        by_cases hk0 : k = 0
        · subst hk0
          simp only [Nat.sub_zero, ↓reduceIte, zero_add, Nat.one_ne_zero] at hsum_cons hch hrh ⊢
          omega
        · have hne : m - k - 1 ≠ m - 1 := by omega
          rw [ite_f hne, show m - k - 1 + 1 = m - k by omega] at hch
          simp only [hk0, ↓reduceIte, zero_add, Nat.add_eq_zero_iff, one_ne_zero,
            and_false] at hsum_cons ⊢
          have h1 : m - (k + 1) = m - k - 1 := by omega
          rw [h1] at hrh ⊢
          omega
  refine ⟨hall, hrow0, hcolr, fun j hj => ⟨by simp, hfL_end j hj⟩,
    fun i hi => ⟨by simp, hfR_end i hi⟩, hconsL, hconsR, ?_, ?_⟩
  · intro k hk1 hk2; have := hdiagL k hk2; simp [show k ≠ 0 by omega] at this; exact this
  · intro k hk1 hk2; have := hdiagR k hk2; simp [show k ≠ 0 by omega] at this; exact this

lemma validFlow_zero_eq_zero {r s : Nat} (hr : 0 < r) (hs : 0 < s)
    {H : Nat × Nat → Nat} {fL fR : Nat → Nat → Nat}
    (hv : ValidFlow r s 0 H fL fR) : ∀ x y, H (x, y) = 0 := by
  obtain ⟨hall, hstart, hend, hfL0, hfR0, hconsL, hconsR, hdiagL, hdiagR⟩ := hv
  have h00 : H (0, 0) = 0 := by omega
  have h0m : H (0, r + s + 1 - 1) = 0 := by omega
  have hstep : ∀ d,
      (∀ i j, 0 < i → i ≤ r → j ≤ s → i + j = d →
        fL i j = 0 ∧ leftOut r s H (i - 1) j = 0) ∧
      (∀ i j, i ≤ r → 0 < j → j ≤ s → i + j = d →
        fR j i = 0 ∧ rightOut r s H (j - 1) i = 0) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
        constructor
        · intro i j hi1 hi2 hj hd
          have hc := hconsL (i - 1) (by omega) j hj
          rw [show i - 1 + 1 = i by omega] at hc
          have hprevL : fL (i - 1) j = 0 := by
            by_cases hi' : i - 1 = 0
            · rw [hi']; exact (hfL0 j hj).1
            · exact ((ih (d - 1) (by omega)).1 (i - 1) j (by omega) (by omega) hj (by omega)).1
          have hin : leftIn r s H (i - 1) j = 0 := by
            by_cases hj0 : j = 0
            · subst hj0; simp only [leftIn, ↓reduceIte]; split_ifs <;> omega
            · have hro := ((ih (d - 1) (by omega)).2 (i - 1) j (by omega) (by omega) hj (by omega)).2
              have hEq : leftIn r s H (i - 1) j = rightOut r s H (j - 1) (i - 1) := by
                simp only [leftIn, rightOut, hj0, show i - 1 ≠ r by omega, ↓reduceIte]
                have : r + s + 1 - (j - 1) - 1 = r + s + 1 - j := by omega
                rw [this]
              rw [hEq, hro]
          omega
        · intro i j hi hj1 hj2 hd
          have hc := hconsR (j - 1) (by omega) i hi
          rw [show j - 1 + 1 = j by omega] at hc
          have hprevR : fR (j - 1) i = 0 := by
            by_cases hj' : j - 1 = 0
            · rw [hj']; exact (hfR0 i hi).1
            · exact ((ih (d - 1) (by omega)).2 i (j - 1) hi (by omega) (by omega) (by omega)).1
          have hin : rightIn r s H (j - 1) i = 0 := by
            by_cases hi0 : i = 0
            · subst hi0; simp only [rightIn, ↓reduceIte]; split_ifs <;> omega
            · have hlo := ((ih (d - 1) (by omega)).1 i (j - 1) (by omega) hi (by omega) (by omega)).2
              have hEq : rightIn r s H (j - 1) i = leftOut r s H (i - 1) (j - 1) := by
                simp only [rightIn, leftOut, hi0, show j - 1 ≠ s by omega, ↓reduceIte]
                have : i - 1 + 1 = i := by omega
                rw [this]
              rw [hEq, hlo]
          omega
  intro x y
  by_contra hne
  have ha := hall x y hne
  rcases ha with ⟨rfl, rfl | rfl⟩ | ⟨hx1, hx2, hxy | ⟨hy1, hy2⟩⟩ | ⟨hx1, hx2, hy1 | hy2⟩
  · exact hne h00
  · exact hne h0m
  · subst y
    by_cases hxr : x = r
    · subst x; omega
    · have hd := hdiagL x hx1 (by omega)
      have h0 : (∑ j ∈ Finset.range (s + 1), fL x j) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj; simp only [Finset.mem_range] at hj
        exact ((hstep (x + j)).1 x j hx1 hx2 (by omega) rfl).1
      omega
  · have hlo := ((hstep (x + (r + s + 1 - 1 - y))).1 x (r + s + 1 - 1 - y) hx1 hx2 (by omega) rfl).2
    simp only [leftOut, show r + s + 1 - 1 - y ≠ s by omega, ↓reduceIte,
      show x - 1 + 1 = x by omega, show r + s + 1 - (r + s + 1 - 1 - y) - 1 = y by omega] at hlo
    exact hne hlo
  · by_cases hxr : y = r
    · rw [hxr] at hne hy1
      have hx : x = r + 1 := by omega
      rw [hx] at hne
      omega
    · have hd := hdiagR (r + s + 1 - x) (by omega) (by omega)
      have h0 : (∑ i ∈ Finset.range (r + 1), fR (r + s + 1 - x) i) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi; simp only [Finset.mem_range] at hi
        exact ((hstep (i + (r + s + 1 - x))).2 i (r + s + 1 - x) (by omega) (by omega) (by omega) rfl).1
      rw [h0, show r + s + 1 - (r + s + 1 - x) = x by omega, show x - 1 = y by omega] at hd
      exact hne hd.symm
  · have hro := ((hstep (y + (r + s + 1 - x))).2 y (r + s + 1 - x) (by omega) (by omega) (by omega) rfl).2
    simp only [rightOut, show y ≠ r by omega, ↓reduceIte,
      show r + s + 1 - (r + s + 1 - x - 1) - 1 = x by omega] at hro
    exact hne hro

lemma peel_suffix {r s N : Nat} (hr : 0 < r) (hs : 0 < s)
    {H : Nat × Nat → Nat} {fL fR : Nat → Nat → Nat}
    (hv : ValidFlow r s N H fL fR) :
    ∀ d i j (isL : Bool),
      i ≤ r → j ≤ s → (r - i) + (s - j) = d →
      (isL = true → 0 < i ∧ 0 < fL i j + leftOut r s H (i - 1) j) →
      (isL = false → 0 < j ∧ 0 < fR j i + rightOut r s H (j - 1) i) →
      ∃ w ∈ suffPaths (r - i) (s - j),
        (∀ x y, pathH_aux r s i j isL w (x, y) ≤ H (x, y)) ∧
        (∀ k j0, pathFL_aux r s i j isL w k j0 ≤ fL k j0) ∧
        (∀ k i0, pathFR_aux r s i j isL w k i0 ≤ fR k i0) := by
  obtain ⟨_, _, _, hfL0, hfR0, hconsL, hconsR, hdiagL, hdiagR⟩ := hv
  intro d
  induction d with
  | zero =>
      intro i j isL hi hj hd hL hR
      have hir : i = r := by omega
      have hjs : j = s := by omega
      refine ⟨[], by rw [mem_suffPaths_nil]; omega, ?_, ?_, ?_⟩
      · intro x y
        cases isL with
        | true =>
            have hpos := (hL rfl).2
            rw [hir, hjs, (hfL0 s le_rfl).2, zero_add] at hpos
            simp only [leftOut, ↓reduceIte, show r - 1 + 1 = r by omega] at hpos
            simp only [pathH_aux, curX, hir, Prod.mk.injEq]
            split_ifs with hEq
            · rcases hEq with ⟨rfl, rfl⟩; omega
            · omega
        | false =>
            have hpos := (hR rfl).2
            rw [hir, hjs, (hfR0 r le_rfl).2, zero_add] at hpos
            simp only [rightOut, ↓reduceIte, show s - 1 + 1 = s by omega,
              show r + s + 1 - (s - 1) - 1 = r + 1 by omega] at hpos
            simp only [pathH_aux, curX, hjs,
              show r + s + 1 - s = r + 1 by omega, Prod.mk.injEq]
            split_ifs with hEq
            · rcases hEq with ⟨rfl, rfl⟩; omega
            · omega
      · intro k j0; simp [pathFL_aux]
      · intro k i0; simp [pathFR_aux]
  | succ d ih =>
      intro i j isL hi hj hd hL hR
      cases isL with
      | true =>
          obtain ⟨hi1, hpos⟩ := hL rfl
          by_cases hgoL : i < r ∧ 0 < fL i j
          · have hnext_out : 0 < fL (i + 1) j + leftOut r s H i j := by
              have := hconsL i hgoL.1 j hj; omega
            obtain ⟨tl, htl, hHle, hFLle, hFRle⟩ :=
              ih (i + 1) j true (by omega) hj (by omega)
                (fun _ => ⟨by omega, hnext_out⟩) (by simp)
            refine ⟨true :: tl, ?_, ?_, ?_, ?_⟩
            · rw [mem_suffPaths_cons_true]
              exact ⟨by omega, by rw [show r - i - 1 = r - (i + 1) by omega]; exact htl⟩
            · intro x y
              simp only [pathH_aux, curX, Prod.mk.injEq]
              by_cases hEq : x = i ∧ y = i
              · rcases hEq with ⟨hx, hy⟩
                rw [hx, hy]
                have hzero : pathH_aux r s (i + 1) j true tl (i, i) = 0 := by
                  rw [pathH_aux_eq_mem r s tl (i + 1) j true i i (by omega) hj htl (by simp)]
                  apply ite_f
                  intro hmem
                  have := mem_flatPairs_iff.mpr ⟨(2 * i, 2 * i + 1), hmem, Or.inl rfl⟩
                  rw [show 2 * curX r s (i + 1) j true = 2 * (i + 1) by simp [curX],
                    mem_flatPairs_pathPairs r s tl (i + 1) j (2 * (i + 1)) (2 * i) (by omega) hj htl] at this
                  omega
                have hHii : fL i j ≤ H (i, i) := by
                  rw [← hdiagL i hi1 hgoL.1]
                  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
                simp only [and_self, ↓reduceIte, hzero, add_zero]
                omega
              · simp only [hEq, ↓reduceIte, zero_add]; exact hHle x y
            · intro k j0
              simp only [pathFL_aux, true_and]
              by_cases hEq : 0 < i ∧ i = k ∧ j = j0
              · rcases hEq with ⟨_, rfl, rfl⟩
                have hzero : pathFL_aux r s (i + 1) j true tl i j = 0 := by
                  have hge : ∀ (w' : List Bool) (a b : Nat) (bL : Bool), i < a →
                      pathFL_aux r s a b bL w' i j = 0 := by
                    intro w'; induction w' with
                    | nil => intro _ _ _ _; rfl
                    | cons d' t' ih' =>
                        intro a b bL ha
                        cases d' with
                        | true =>
                            simp only [pathFL_aux]
                            rw [ite_f (by omega), zero_add]
                            exact ih' (a + 1) b true (by omega)
                        | false =>
                            simp only [pathFL_aux]
                            exact ih' a (b + 1) false ha
                  exact hge tl (i + 1) j true (by omega)
                simp only [hi1, and_self, ↓reduceIte, hzero, add_zero]
                omega
              · simp only [hEq, ↓reduceIte, zero_add]; exact hFLle k j0
            · intro k i0; exact hFRle k i0
          · have hfLzero : fL i j = 0 := by
              by_cases hir : i < r
              · omega
              · have : i = r := by omega
                rw [this]; exact (hfL0 j hj).2
            have hlo_pos : 0 < leftOut r s H (i - 1) j := by omega
            have hj_lt : j < s := by
              by_contra hge
              have hjs : j = s := by omega
              rw [hjs] at hlo_pos
              simp only [leftOut, ↓reduceIte] at hlo_pos
              split_ifs at hlo_pos <;> omega
            have hHpos : 0 < H (i, r + s - j) := by
              simp only [leftOut, show j ≠ s by omega, ↓reduceIte,
                show i - 1 + 1 = i by omega, show r + s + 1 - j - 1 = r + s - j by omega] at hlo_pos
              exact hlo_pos
            have hnext_out : 0 < fR (j + 1) i + rightOut r s H j i := by
              have hc := hconsR j hj_lt i hi
              have hri : rightIn r s H j i = H (i, r + s - j) := by
                simp [rightIn, show i ≠ 0 by omega, show r + s + 1 - j - 1 = r + s - j by omega]
              omega
            obtain ⟨tl, htl, hHle, hFLle, hFRle⟩ :=
              ih i (j + 1) false hi (by omega) (by omega)
                (by simp) (fun _ => ⟨by omega, hnext_out⟩)
            refine ⟨false :: tl, ?_, ?_, ?_, ?_⟩
            · rw [mem_suffPaths_cons_false]
              exact ⟨by omega, by rw [show s - j - 1 = s - (j + 1) by omega]; exact htl⟩
            · intro x y
              simp only [pathH_aux, curX, Prod.mk.injEq]
              by_cases hEq : x = i ∧ y = r + s - j
              · rcases hEq with ⟨hx, hy⟩
                rw [hx, hy]
                have hzero : pathH_aux r s i (j + 1) false tl (i, r + s - j) = 0 := by
                  rw [pathH_aux_eq_mem r s tl i (j + 1) false i (r + s - j) hi (by omega) htl (fun _ => by omega)]
                  apply ite_f
                  intro hmem
                  have := mem_flatPairs_iff.mpr ⟨(2 * i, 2 * (r + s - j) + 1), hmem, Or.inr rfl⟩
                  rw [show 2 * curX r s i (j + 1) false = 2 * (r + s + 1) - 2 * (j + 1) by simp [curX]; omega,
                    mem_flatPairs_pathPairs r s tl i (j + 1) (2 * (r + s + 1) - 2 * (j + 1))
                      (2 * (r + s - j) + 1) hi (by omega) htl] at this
                  omega
                simp only [and_self, ↓reduceIte, hzero, add_zero]
                omega
              · simp only [hEq, ↓reduceIte, zero_add]; exact hHle x y
            · intro k j0; exact hFLle k j0
            · intro k i0; simp only [pathFR_aux, Bool.true_eq_false, false_and, ↓reduceIte, zero_add]
              exact hFRle k i0
      | false =>
          obtain ⟨hj1, hpos⟩ := hR rfl
          by_cases hgoR : j < s ∧ 0 < fR j i
          · have hnext_out : 0 < fR (j + 1) i + rightOut r s H j i := by
              have := hconsR j hgoR.1 i hi; omega
            obtain ⟨tl, htl, hHle, hFLle, hFRle⟩ :=
              ih i (j + 1) false hi (by omega) (by omega)
                (by simp) (fun _ => ⟨by omega, hnext_out⟩)
            refine ⟨false :: tl, ?_, ?_, ?_, ?_⟩
            · rw [mem_suffPaths_cons_false]
              exact ⟨by omega, by rw [show s - j - 1 = s - (j + 1) by omega]; exact htl⟩
            · intro x y
              simp only [pathH_aux, curX, Prod.mk.injEq]
              by_cases hEq : x = r + s + 1 - j ∧ y = r + s - j
              · rcases hEq with ⟨rfl, rfl⟩
                have hzero : pathH_aux r s i (j + 1) false tl (r + s + 1 - j, r + s - j) = 0 := by
                  rw [pathH_aux_eq_mem r s tl i (j + 1) false (r + s + 1 - j) (r + s - j) hi (by omega) htl (fun _ => by omega)]
                  apply ite_f
                  intro hmem
                  have := mem_flatPairs_iff.mpr ⟨(2 * (r + s + 1 - j), 2 * (r + s - j) + 1), hmem, Or.inl rfl⟩
                  rw [show 2 * curX r s i (j + 1) false = 2 * (r + s + 1) - 2 * (j + 1) by simp [curX]; omega,
                    mem_flatPairs_pathPairs r s tl i (j + 1) (2 * (r + s + 1) - 2 * (j + 1))
                      (2 * (r + s + 1 - j)) hi (by omega) htl] at this
                  omega
                have hHjj : fR j i ≤ H (r + s + 1 - j, r + s - j) := by
                  have hd' := hdiagR j hj1 hgoR.1
                  rw [show r + s + 1 - j - 1 = r + s - j by omega] at hd'
                  rw [← hd']
                  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
                simp only [and_self, ↓reduceIte, hzero, add_zero]
                omega
              · simp only [hEq, ↓reduceIte, zero_add]; exact hHle x y
            · intro k j0; exact hFLle k j0
            · intro k i0
              simp only [pathFR_aux, true_and]
              by_cases hEq : 0 < j ∧ j = k ∧ i = i0
              · rcases hEq with ⟨_, rfl, rfl⟩
                have hzero : pathFR_aux r s i (j + 1) false tl j i = 0 := by
                  have hge : ∀ (w' : List Bool) (a b : Nat) (bL : Bool), j < b →
                      pathFR_aux r s a b bL w' j i = 0 := by
                    intro w'; induction w' with
                    | nil => intro _ _ _ _; rfl
                    | cons d' t' ih' =>
                        intro a b bL hb
                        cases d' with
                        | true =>
                            simp only [pathFR_aux]
                            exact ih' (a + 1) b true hb
                        | false =>
                            simp only [pathFR_aux]
                            rw [ite_f (by omega), zero_add]
                            exact ih' a (b + 1) false (by omega)
                  exact hge tl i (j + 1) false (by omega)
                simp only [hj1, and_self, ↓reduceIte, hzero, add_zero]
                omega
              · simp only [hEq, ↓reduceIte, zero_add]; exact hFRle k i0
          · have hfRzero : fR j i = 0 := by
              by_cases hjs : j < s
              · omega
              · have : j = s := by omega
                rw [this]; exact (hfR0 i hi).2
            have hro_pos : 0 < rightOut r s H (j - 1) i := by omega
            have hi_lt : i < r := by
              by_contra hge
              have hir : i = r := by omega
              rw [hir] at hro_pos
              simp only [rightOut, ↓reduceIte] at hro_pos
              split_ifs at hro_pos <;> omega
            have hHpos : 0 < H (r + s + 1 - j, i) := by
              simp only [rightOut, show i ≠ r by omega, ↓reduceIte,
                show r + s + 1 - (j - 1) - 1 = r + s + 1 - j by omega] at hro_pos
              exact hro_pos
            have hnext_out : 0 < fL (i + 1) j + leftOut r s H i j := by
              have hc := hconsL i hi_lt j hj
              have hli : leftIn r s H i j = H (r + s + 1 - j, i) := by
                simp [leftIn, show j ≠ 0 by omega]
              omega
            obtain ⟨tl, htl, hHle, hFLle, hFRle⟩ :=
              ih (i + 1) j true (by omega) hj (by omega)
                (fun _ => ⟨by omega, hnext_out⟩) (by simp)
            refine ⟨true :: tl, ?_, ?_, ?_, ?_⟩
            · rw [mem_suffPaths_cons_true]
              exact ⟨by omega, by rw [show r - i - 1 = r - (i + 1) by omega]; exact htl⟩
            · intro x y
              simp only [pathH_aux, curX, Prod.mk.injEq]
              by_cases hEq : x = r + s + 1 - j ∧ y = i
              · rcases hEq with ⟨hx, hy⟩
                rw [hx, hy]
                have hzero : pathH_aux r s (i + 1) j true tl (r + s + 1 - j, i) = 0 := by
                  rw [pathH_aux_eq_mem r s tl (i + 1) j true (r + s + 1 - j) i (by omega) hj htl (by simp)]
                  apply ite_f
                  intro hmem
                  have := mem_flatPairs_iff.mpr ⟨(2 * (r + s + 1 - j), 2 * i + 1), hmem, Or.inr rfl⟩
                  rw [show 2 * curX r s (i + 1) j true = 2 * (i + 1) by simp [curX],
                    mem_flatPairs_pathPairs r s tl (i + 1) j (2 * (i + 1)) (2 * i + 1) (by omega) hj htl] at this
                  omega
                simp only [and_self, ↓reduceIte, hzero, add_zero]
                omega
              · simp only [hEq, ↓reduceIte, zero_add]; exact hHle x y
            · intro k j0
              simp only [pathFL_aux, Bool.false_eq_true, false_and, ↓reduceIte, zero_add]
              exact hFLle k j0
            · intro k i0; exact hFRle k i0

lemma validFlow_peel_one {r s N : Nat} (hr : 0 < r) (hs : 0 < s)
    {H : Nat × Nat → Nat} {fL fR : Nat → Nat → Nat}
    (hv : ValidFlow r s (N + 1) H fL fR) :
    ∃ w ∈ suffPaths r s,
      (∀ x y, pathH r s w (x, y) ≤ H (x, y)) ∧
      (∀ k j0, pathFL r s w k j0 ≤ fL k j0) ∧
      (∀ k i0, pathFR r s w k i0 ≤ fR k i0) := by
  have hstart := hv.2.1
  rw [show r + s + 1 - 1 = r + s by omega] at hstart
  have hconsL := hv.2.2.2.2.2.1
  have hconsR := hv.2.2.2.2.2.2.1
  by_cases h00 : 0 < H (0, 0)
  · have hout : 0 < fL 1 0 + leftOut r s H 0 0 := by
      have := hconsL 0 hr 0 (Nat.zero_le _)
      simp only [leftIn, Nat.zero_add, ↓reduceIte] at this
      omega
    obtain ⟨tl, htl, hHle, hFLle, hFRle⟩ :=
      peel_suffix hr hs hv ((r - 1) + (s - 0)) 1 0 true (by omega) (Nat.zero_le _) rfl
        (fun _ => ⟨by omega, hout⟩) (by simp)
    refine ⟨true :: tl, ?_, ?_, ?_, ?_⟩
    · rw [mem_suffPaths_cons_true]; exact ⟨hr, by simpa using htl⟩
    · intro x y
      change (if (x, y) = (0, 0) then 1 else 0) + pathH_aux r s 1 0 true tl (x, y) ≤ H (x, y)
      by_cases hEq : (x, y) = (0, 0)
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        have hzero : pathH_aux r s 1 0 true tl (0, 0) = 0 :=
          (path_aux_flow_props r s hr hs tl 1 0 true (by omega) (Nat.zero_le _)
            (by simpa using htl) (fun _ => by omega) (by simp)).1
        simp only [↓reduceIte, hzero, add_zero]
        omega
      · simp only [hEq, ↓reduceIte, zero_add]; exact hHle x y
    · intro k j0; simp only [pathFL, pathFL_aux, lt_self_iff_false, false_and, and_false,
        ↓reduceIte, zero_add]; exact hFLle k j0
    · intro k i0; exact hFRle k i0
  · have h0m : 0 < H (0, r + s) := by omega
    have hout : 0 < fR 1 0 + rightOut r s H 0 0 := by
      have := hconsR 0 hs 0 (Nat.zero_le _)
      simp only [rightIn, Nat.zero_add, ↓reduceIte, show r + s + 1 - 1 = r + s by omega] at this
      omega
    obtain ⟨tl, htl, hHle, hFLle, hFRle⟩ :=
      peel_suffix hr hs hv ((r - 0) + (s - 1)) 0 1 false (Nat.zero_le _) (by omega) rfl
        (by simp) (fun _ => ⟨by omega, hout⟩)
    refine ⟨false :: tl, ?_, ?_, ?_, ?_⟩
    · rw [mem_suffPaths_cons_false]; exact ⟨hs, by simpa using htl⟩
    · intro x y
      change (if (x, y) = (0, r + s) then 1 else 0) + pathH_aux r s 0 1 false tl (x, y) ≤ H (x, y)
      by_cases hEq : (x, y) = (0, r + s)
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        have hzero : pathH_aux r s 0 1 false tl (0, r + s) = 0 :=
          (path_aux_flow_props r s hr hs tl 0 1 false (Nat.zero_le _) (by omega)
            (by simpa using htl) (by simp) (fun _ => by omega)).2.1
        simp only [↓reduceIte, hzero, add_zero]
        omega
      · simp only [hEq, ↓reduceIte, zero_add]; exact hHle x y
    · intro k j0; exact hFLle k j0
    · intro k i0; simp only [pathFR, pathFR_aux, Bool.true_eq_false, false_and,
        ↓reduceIte, zero_add]; exact hFRle k i0

lemma sum_sub_eq {α : Type*} (s : Finset α) (f g : α → Nat) (hle : ∀ a ∈ s, g a ≤ f a) :
    (∑ a ∈ s, (f a - g a)) = (∑ a ∈ s, f a) - (∑ a ∈ s, g a) := by
  have h1 : (∑ a ∈ s, (f a - g a)) + (∑ a ∈ s, g a) = ∑ a ∈ s, f a := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    exact Nat.sub_add_cancel (hle a ha)
  omega

lemma validFlow_sub {r s N : Nat}
    {H1 H2 : Nat × Nat → Nat} {fL1 fL2 fR1 fR2 : Nat → Nat → Nat}
    (hv1 : ValidFlow r s (N + 1) H1 fL1 fR1)
    (hv2 : ValidFlow r s 1 H2 fL2 fR2)
    (hHle : ∀ x y, H2 (x, y) ≤ H1 (x, y))
    (hFLle : ∀ k j, fL2 k j ≤ fL1 k j)
    (hFRle : ∀ k i, fR2 k i ≤ fR1 k i) :
    ValidFlow r s N (fun p => H1 p - H2 p) (fun k j => fL1 k j - fL2 k j)
      (fun k i => fR1 k i - fR2 k i) := by
  obtain ⟨hall1, hs1, he1, hfL01, hfR01, hcL1, hcR1, hdL1, hdR1⟩ := hv1
  obtain ⟨_, hs2, he2, hfL02, hfR02, hcL2, hcR2, hdL2, hdR2⟩ := hv2
  have hLI_sub : ∀ t j, leftIn r s (fun p => H1 p - H2 p) t j =
      leftIn r s H1 t j - leftIn r s H2 t j ∧ leftIn r s H2 t j ≤ leftIn r s H1 t j := by
    intro t j; simp only [leftIn]; split_ifs <;> simp [hHle]
  have hLO_sub : ∀ t j, leftOut r s (fun p => H1 p - H2 p) t j =
      leftOut r s H1 t j - leftOut r s H2 t j ∧ leftOut r s H2 t j ≤ leftOut r s H1 t j := by
    intro t j; simp only [leftOut]; split_ifs <;> simp [hHle]
  have hRI_sub : ∀ t i, rightIn r s (fun p => H1 p - H2 p) t i =
      rightIn r s H1 t i - rightIn r s H2 t i ∧ rightIn r s H2 t i ≤ rightIn r s H1 t i := by
    intro t i; simp only [rightIn]; split_ifs <;> simp [hHle]
  have hRO_sub : ∀ t i, rightOut r s (fun p => H1 p - H2 p) t i =
      rightOut r s H1 t i - rightOut r s H2 t i ∧ rightOut r s H2 t i ≤ rightOut r s H1 t i := by
    intro t i; simp only [rightOut]; split_ifs <;> simp [hHle]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hne
    dsimp only at hne
    apply hall1 x y
    omega
  · dsimp only; have := hHle 0 0; have := hHle 0 (r + s + 1 - 1); omega
  · dsimp only; have := hHle r r; have := hHle (r + 1) r; omega
  · intro j hj
    dsimp only; have := hfL01 j hj; have := hfL02 j hj; omega
  · intro i hi
    dsimp only; have := hfR01 i hi; have := hfR02 i hi; omega
  · intro t ht j hj
    dsimp only
    have h1 := hcL1 t ht j hj
    have h2 := hcL2 t ht j hj
    have hli := hLI_sub t j
    have hlo := hLO_sub t j
    have := hFLle t j
    have := hFLle (t + 1) j
    omega
  · intro t ht i hi
    dsimp only
    have h1 := hcR1 t ht i hi
    have h2 := hcR2 t ht i hi
    have hri := hRI_sub t i
    have hro := hRO_sub t i
    have := hFRle t i
    have := hFRle (t + 1) i
    omega
  · intro k hk1 hk2
    rw [sum_sub_eq _ _ _ (fun j _ => hFLle k j), hdL1 k hk1 hk2, hdL2 k hk1 hk2]
  · intro k hk1 hk2
    rw [sum_sub_eq _ _ _ (fun i _ => hFRle k i), hdR1 k hk1 hk2, hdR2 k hk1 hk2]

lemma validFlow_decompose {r s : Nat} (hr : 0 < r) (hs : 0 < s) :
    ∀ N H fL fR, ValidFlow r s N H fL fR →
      ∃ W : Fin N → List Bool, (∀ t, W t ∈ suffPaths r s) ∧
        ∀ x y, H (x, y) = ∑ t : Fin N, pathH r s (W t) (x, y) := by
  intro N
  induction N with
  | zero =>
      intro H fL fR hv
      refine ⟨fun t => Fin.elim0 t, fun t => Fin.elim0 t, ?_⟩
      intro x y
      simp [validFlow_zero_eq_zero hr hs hv x y]
  | succ N ih =>
      intro H fL fR hv
      obtain ⟨w, hw, hHle, hFLle, hFRle⟩ := validFlow_peel_one hr hs hv
      have hvw := path_validFlow r s hr hs hw
      have hv' := validFlow_sub hv hvw hHle hFLle hFRle
      obtain ⟨W', hW'mem, hW'eq⟩ := ih _ _ _ hv'
      refine ⟨Fin.cons w W', ?_, ?_⟩
      · intro t
        refine Fin.cases ?_ ?_ t
        · simpa using hw
        · intro i; simpa using hW'mem i
      · intro x y
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have h1 := hW'eq x y
        have h2 := hHle x y
        omega

theorem main_2043 : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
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
  let pool := fun (N : Nat) (H : Nat × Nat → Nat) =>
    ∃ F : Fin N → (Fin n → Fin n), (∀ t, F t ∈ layouts) ∧
      ∀ x y : Nat, H (x,y) = (Finset.univ.filter (fun t : Fin N =>
        ∃ z : Fin n, z.val = 2*x ∧ (F t z).val = 2*y+1)).card
  ∀ (N : Nat) (H : Nat × Nat → Nat),
    pool N H ↔
    if r = 0 ∨ s = 0 then
      ∀ x y, H (x,y) = if x < m ∧ y = (if s = 0 then x else (x+m-1) % m) then N else 0
    else
      let allowed := fun x y : Nat =>
        (x = 0 ∧ (y = 0 ∨ y = m-1)) ∨
        (0 < x ∧ x ≤ r ∧ (y = x ∨ (r < y ∧ y < m))) ∨
        (r < x ∧ x < m ∧ (y+1 = x ∨ y < r))
      let leftIn := fun t j : Nat =>
        if j = 0 then (if t = 0 then H (0,0) else 0) else H (m-j,t)
      let leftOut := fun t j : Nat =>
        if j = s then (if t+1 = r then H (t+1,r) else 0) else H (t+1,m-j-1)
      let rightIn := fun t i : Nat =>
        if i = 0 then (if t = 0 then H (0,m-1) else 0) else H (i,m-t-1)
      let rightOut := fun t i : Nat =>
        if i = r then (if t+1 = s then H (m-t-1,r) else 0) else H (m-t-1,i)
      let prefixes := fun (size levels : Nat) (enter leave : Nat → Nat → Nat) =>
        ∀ k h, k ≤ size → h ≤ levels →
          (∑ t ∈ Finset.range k, leave t h) ≤ ∑ t ∈ Finset.range k, enter t h
      (∀ x y, H (x,y) ≠ 0 → allowed x y) ∧
      (∀ x < m, (∑ y ∈ Finset.range m, H (x,y)) = N) ∧
      (∀ y < m, (∑ x ∈ Finset.range m, H (x,y)) = N) ∧
      prefixes r s leftIn leftOut ∧ prefixes s r rightIn rightOut := by
  intro r s m n b sites singles starts layouts pool N H
  have hsingles : ∀ x : Fin n, x ∈ singles ↔ x.val = 0 ∨ x.val = 2 * r + 1 := by
    intro x
    simp only [singles, sites, b, Finset.mem_filter, Finset.mem_univ, true_and]
  have hstarts : ∀ u : Fin n, u ∈ starts ↔
      (0 < u.val ∧ u.val < 2 * r + 1 ∧ u.val % 2 = 1) ∨
      (2 * r + 1 < u.val ∧ u.val % 2 = 0) := by
    intro u
    simp only [starts, sites, b, Finset.mem_filter, Finset.mem_univ, true_and]
  have hpool_iff : pool N H ↔
      ∃ W : Fin N → List Bool, (∀ t, W t ∈ PEqualNP.Outside.L_lib_2044.Base2043.suffPaths r s) ∧
        ∀ x y, H (x, y) = ∑ t : Fin N, PEqualNP.Outside.L_lib_2044.Base2043.pathH r s (W t) (x, y) := by
    constructor
    · rintro ⟨F, hFlay, hFH⟩
      have hex : ∀ t : Fin N, ∃ w ∈ PEqualNP.Outside.L_lib_2044.Base2043.suffPaths r s,
          PEqualNP.Outside.L_lib_2044.Base2043.pathMate r s w = F t := by
        intro t
        have hm := hFlay t
        rw [PEqualNP.Outside.L_lib_2044.Base2043.mem_filter_any] at hm
        rcases hm.2 with ⟨hinv, hnc, her⟩
        have her' : ∀ D : Finset (Fin n), D.Nonempty → (∀ x, x ∈ D ↔ F t x ∈ D) →
            2 ≤ (D ∩ singles).card + (PEqualNP.Outside.L_lib_2044.Base2043.filterC starts
              (fun x => ∃ y : Fin n, y.val = x.val + 1 ∧ ¬ (x ∈ D ↔ y ∈ D))).card := by
          intro D hDne hDcl
          have h2 := her D hDne hDcl
          refine le_trans h2 (Nat.add_le_add ?_ ?_)
          · exact le_of_eq (PEqualNP.Outside.L_lib_2044.Base2043.card_eq_of_mem_iff fun x =>
              (PEqualNP.Outside.L_lib_2044.Base2043.mem_inter_any _ D singles x).trans
                (PEqualNP.Outside.L_lib_2044.Base2043.mem_inter_any _ D singles x).symm)
          · exact le_of_eq (PEqualNP.Outside.L_lib_2044.Base2043.card_eq_of_mem_iff fun x => by
              rw [PEqualNP.Outside.L_lib_2044.Base2043.mem_filter_any _ starts,
                PEqualNP.Outside.L_lib_2044.Base2043.mem_filterC])
        exact PEqualNP.Outside.L_lib_2044.Base2043.mate_surj singles starts hsingles hstarts (F t) hinv hnc her'
      refine ⟨fun t => Classical.choose (hex t), fun t => (Classical.choose_spec (hex t)).1, ?_⟩
      intro x y
      rw [hFH x y]
      have hcard :
          (@Finset.filter (Fin N) (fun t => ∃ z : Fin n, z.val = 2 * x ∧ (F t z).val = 2 * y + 1)
            (fun t => Classical.propDecidable _) Finset.univ).card =
          ∑ t : Fin N, @ite Nat (∃ z : Fin n, z.val = 2 * x ∧ (F t z).val = 2 * y + 1)
            (Classical.propDecidable _) 1 0 := by
        rw [Finset.card_filter]
      rw [hcard]
      apply Finset.sum_congr rfl
      intro t _
      have hspec := Classical.choose_spec (hex t)
      rw [PEqualNP.Outside.L_lib_2044.Base2043.pathH_eq_mate_ind hspec.1 x y, hspec.2]
    · rintro ⟨W, hWmem, hWH⟩
      refine ⟨fun t => PEqualNP.Outside.L_lib_2044.Base2043.pathMate r s (W t), ?_, ?_⟩
      · intro t
        rw [PEqualNP.Outside.L_lib_2044.Base2043.mem_filter_any]
        refine ⟨PEqualNP.Outside.L_lib_2044.Base2043.mem_univ_any _ _, ?_⟩
        have hv := PEqualNP.Outside.L_lib_2044.Base2043.pathMate_valid (hWmem t) singles starts hsingles hstarts
        refine ⟨hv.1, hv.2.1, ?_⟩
        intro D hDne hDcl
        have h2 := hv.2.2 D hDne hDcl
        refine le_trans h2 (Nat.add_le_add ?_ ?_)
        · exact le_of_eq (PEqualNP.Outside.L_lib_2044.Base2043.card_eq_of_mem_iff fun x =>
            (PEqualNP.Outside.L_lib_2044.Base2043.mem_inter_any _ D singles x).trans
              (PEqualNP.Outside.L_lib_2044.Base2043.mem_inter_any _ D singles x).symm)
        · exact le_of_eq (PEqualNP.Outside.L_lib_2044.Base2043.card_eq_of_mem_iff fun x => by
            rw [PEqualNP.Outside.L_lib_2044.Base2043.mem_filterC,
              PEqualNP.Outside.L_lib_2044.Base2043.mem_filter_any _ starts])
      · intro x y
        rw [hWH x y]
        have hcard :
            (@Finset.filter (Fin N) (fun t => ∃ z : Fin n,
              z.val = 2 * x ∧ (PEqualNP.Outside.L_lib_2044.Base2043.pathMate r s (W t) z).val = 2 * y + 1)
              (fun t => Classical.propDecidable _) Finset.univ).card =
            ∑ t : Fin N, @ite Nat (∃ z : Fin n,
              z.val = 2 * x ∧ (PEqualNP.Outside.L_lib_2044.Base2043.pathMate r s (W t) z).val = 2 * y + 1)
              (Classical.propDecidable _) 1 0 := by
          rw [Finset.card_filter]
        rw [hcard]
        apply Finset.sum_congr rfl
        intro t _
        exact PEqualNP.Outside.L_lib_2044.Base2043.pathH_eq_mate_ind (hWmem t) x y
  rw [hpool_iff]
  by_cases hdeg : r = 0 ∨ s = 0
  · rw [PEqualNP.Outside.L_lib_2044.Base2043.ite_t hdeg]
    rcases hdeg with rfl | rfl
    · constructor
      · rintro ⟨W, hWmem, hWH⟩ x y
        rw [hWH x y]
        have hsum : (∑ t : Fin N, PEqualNP.Outside.L_lib_2044.Base2043.pathH 0 s (W t) (x, y)) =
            ∑ _t : Fin N, if x < s + 1 ∧ y = (x + s) % (s + 1) then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro t _
          rw [PEqualNP.Outside.L_lib_2044.Base2043.mem_suffPaths_zero_left.mp (hWmem t),
            PEqualNP.Outside.L_lib_2044.Base2043.pathH_zero_left]
        rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        by_cases hs0 : s = 0
        · subst hs0
          by_cases hc : x < 1 ∧ y = 0
          · rcases hc with ⟨hx, rfl⟩
            rw [Nat.lt_one_iff.mp hx]; simp [m]
          · simp only [m, Nat.zero_add, Nat.add_zero, Nat.mod_one, ↓reduceIte]
            by_cases hcond : x < 1 ∧ y = x
            · exfalso; exact hc ⟨hcond.1, hcond.2.trans (Nat.lt_one_iff.mp hcond.1)⟩
            · rw [PEqualNP.Outside.L_lib_2044.Base2043.ite_f hc, PEqualNP.Outside.L_lib_2044.Base2043.ite_f hcond, mul_zero]
        · by_cases hc : x < s + 1 ∧ y = (x + s) % (s + 1)
          · simp [m, hs0, hc]
          · simp only [m, Nat.zero_add, hs0, ↓reduceIte]
            rw [← Nat.add_assoc, Nat.add_sub_cancel, PEqualNP.Outside.L_lib_2044.Base2043.ite_f hc,
              PEqualNP.Outside.L_lib_2044.Base2043.ite_f hc, mul_zero]
      · intro hH
        refine ⟨fun _ => List.replicate s false,
          fun _ => PEqualNP.Outside.L_lib_2044.Base2043.mem_suffPaths_zero_left.mpr rfl, ?_⟩
        intro x y
        rw [hH x y]
        simp only [PEqualNP.Outside.L_lib_2044.Base2043.pathH_zero_left, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]
        by_cases hs0 : s = 0
        · subst hs0
          by_cases hc : x < 1 ∧ y = x
          · rcases hc with ⟨hx, rfl⟩
            rw [Nat.lt_one_iff.mp hx]; simp [m]
          · simp only [m, Nat.zero_add, Nat.add_zero, Nat.mod_one, ↓reduceIte]
            have hc0 : ¬ (x < 1 ∧ y = 0) := fun h => hc ⟨h.1, h.2.trans (Nat.lt_one_iff.mp h.1).symm⟩
            rw [PEqualNP.Outside.L_lib_2044.Base2043.ite_f hc, PEqualNP.Outside.L_lib_2044.Base2043.ite_f hc0, mul_zero]
        · by_cases hc : x < s + 1 ∧ y = (x + s) % (s + 1)
          · simp [m, hs0, hc]
          · simp only [m, Nat.zero_add, hs0, ↓reduceIte]
            rw [← Nat.add_assoc, Nat.add_sub_cancel, PEqualNP.Outside.L_lib_2044.Base2043.ite_f hc,
              PEqualNP.Outside.L_lib_2044.Base2043.ite_f hc, mul_zero]
    · constructor
      · rintro ⟨W, hWmem, hWH⟩ x y
        rw [hWH x y]
        have hsum : (∑ t : Fin N, PEqualNP.Outside.L_lib_2044.Base2043.pathH r 0 (W t) (x, y)) =
            ∑ _t : Fin N, if x < r + 1 ∧ y = x then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro t _
          rw [PEqualNP.Outside.L_lib_2044.Base2043.mem_suffPaths_zero_right.mp (hWmem t),
            PEqualNP.Outside.L_lib_2044.Base2043.pathH_zero_right]
        rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        by_cases hc : x < r + 1 ∧ y = x
        · simp [m, hc]
        · simp only [m, Nat.add_zero, ↓reduceIte]
          rw [PEqualNP.Outside.L_lib_2044.Base2043.ite_f hc, PEqualNP.Outside.L_lib_2044.Base2043.ite_f hc, mul_zero]
      · intro hH
        refine ⟨fun _ => List.replicate r true,
          fun _ => PEqualNP.Outside.L_lib_2044.Base2043.mem_suffPaths_zero_right.mpr rfl, ?_⟩
        intro x y
        rw [hH x y]
        simp only [PEqualNP.Outside.L_lib_2044.Base2043.pathH_zero_right, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]
        by_cases hc : x < r + 1 ∧ y = x
        · simp [m, hc]
        · simp only [m, Nat.add_zero, ↓reduceIte]
          rw [PEqualNP.Outside.L_lib_2044.Base2043.ite_f hc, PEqualNP.Outside.L_lib_2044.Base2043.ite_f hc, mul_zero]
  · rw [PEqualNP.Outside.L_lib_2044.Base2043.ite_f hdeg]
    have hr : 0 < r := Nat.pos_of_ne_zero (fun h => hdeg (Or.inl h))
    have hs : 0 < s := Nat.pos_of_ne_zero (fun h => hdeg (Or.inr h))
    constructor
    · rintro ⟨W, hWmem, hWH⟩
      have hvf : ∀ t : Fin N, PEqualNP.Outside.L_lib_2044.Base2043.ValidFlow r s 1
          (PEqualNP.Outside.L_lib_2044.Base2043.pathH r s (W t))
          (PEqualNP.Outside.L_lib_2044.Base2043.pathFL r s (W t))
          (PEqualNP.Outside.L_lib_2044.Base2043.pathFR r s (W t)) :=
        fun t => PEqualNP.Outside.L_lib_2044.Base2043.path_validFlow r s hr hs (hWmem t)
      let fL := fun k j => ∑ t : Fin N, PEqualNP.Outside.L_lib_2044.Base2043.pathFL r s (W t) k j
      let fR := fun k i => ∑ t : Fin N, PEqualNP.Outside.L_lib_2044.Base2043.pathFR r s (W t) k i
      have hLI : ∀ a j, PEqualNP.Outside.L_lib_2044.Base2043.leftIn r s H a j =
          ∑ t : Fin N, PEqualNP.Outside.L_lib_2044.Base2043.leftIn r s
            (PEqualNP.Outside.L_lib_2044.Base2043.pathH r s (W t)) a j := by
        intro a j
        simp only [PEqualNP.Outside.L_lib_2044.Base2043.leftIn]
        split_ifs
        · exact hWH 0 0
        · simp
        · exact hWH (r + s + 1 - j) a
      have hLO : ∀ a j, PEqualNP.Outside.L_lib_2044.Base2043.leftOut r s H a j =
          ∑ t : Fin N, PEqualNP.Outside.L_lib_2044.Base2043.leftOut r s
            (PEqualNP.Outside.L_lib_2044.Base2043.pathH r s (W t)) a j := by
        intro a j
        simp only [PEqualNP.Outside.L_lib_2044.Base2043.leftOut]
        split_ifs
        · exact hWH (a + 1) r
        · simp
        · exact hWH (a + 1) (r + s + 1 - j - 1)
      have hRI : ∀ a i, PEqualNP.Outside.L_lib_2044.Base2043.rightIn r s H a i =
          ∑ t : Fin N, PEqualNP.Outside.L_lib_2044.Base2043.rightIn r s
            (PEqualNP.Outside.L_lib_2044.Base2043.pathH r s (W t)) a i := by
        intro a i
        simp only [PEqualNP.Outside.L_lib_2044.Base2043.rightIn]
        split_ifs
        · exact hWH 0 (r + s + 1 - 1)
        · simp
        · exact hWH i (r + s + 1 - a - 1)
      have hRO : ∀ a i, PEqualNP.Outside.L_lib_2044.Base2043.rightOut r s H a i =
          ∑ t : Fin N, PEqualNP.Outside.L_lib_2044.Base2043.rightOut r s
            (PEqualNP.Outside.L_lib_2044.Base2043.pathH r s (W t)) a i := by
        intro a i
        simp only [PEqualNP.Outside.L_lib_2044.Base2043.rightOut]
        split_ifs
        · exact hWH (r + s + 1 - a - 1) r
        · simp
        · exact hWH (r + s + 1 - a - 1) i
      have hconsL : ∀ a < r, ∀ j ≤ s,
          fL (a + 1) j + PEqualNP.Outside.L_lib_2044.Base2043.leftOut r s H a j =
          fL a j + PEqualNP.Outside.L_lib_2044.Base2043.leftIn r s H a j := by
        intro a ha j hj
        dsimp only [fL]
        rw [hLO, hLI, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro t _; exact (hvf t).2.2.2.2.2.1 a ha j hj
      have hconsR : ∀ a < s, ∀ i ≤ r,
          fR (a + 1) i + PEqualNP.Outside.L_lib_2044.Base2043.rightOut r s H a i =
          fR a i + PEqualNP.Outside.L_lib_2044.Base2043.rightIn r s H a i := by
        intro a ha i hi
        dsimp only [fR]
        rw [hRO, hRI, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro t _; exact (hvf t).2.2.2.2.2.2.1 a ha i hi
      have hfL0 : ∀ j ≤ s, fL 0 j = 0 := fun j hj => by
        dsimp only [fL]
        apply Finset.sum_eq_zero; intro t _; exact ((hvf t).2.2.2.1 j hj).1
      have hfR0 : ∀ i ≤ r, fR 0 i = 0 := fun i hi => by
        dsimp only [fR]
        apply Finset.sum_eq_zero; intro t _; exact ((hvf t).2.2.2.2.1 i hi).1
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro x y hne
        rw [hWH x y] at hne
        have ⟨t, _, htne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        exact (hvf t).1 x y htne
      · intro x hx
        simp only [hWH]
        rw [Finset.sum_comm]
        have h1 : ∀ t : Fin N,
            (∑ y ∈ Finset.range m, PEqualNP.Outside.L_lib_2044.Base2043.pathH r s (W t) (x, y)) = 1 :=
          fun t => (PEqualNP.Outside.L_lib_2044.Base2043.pathH_row_col_sums r s (hWmem t)).1 x hx
        simp [h1]
      · intro y hy
        simp only [hWH]
        rw [Finset.sum_comm]
        have h1 : ∀ t : Fin N,
            (∑ x ∈ Finset.range m, PEqualNP.Outside.L_lib_2044.Base2043.pathH r s (W t) (x, y)) = 1 :=
          fun t => (PEqualNP.Outside.L_lib_2044.Base2043.pathH_row_col_sums r s (hWmem t)).2 y hy
        simp [h1]
      · intro k h hk hh
        have hsum := PEqualNP.Outside.L_lib_2044.Base2043.sum_leftIn_prefix_le hfL0 hconsL k h hk hh
        have hEqL : (∑ t ∈ Finset.range k,
            @ite Nat (h = s) (Classical.propDecidable _)
              (@ite Nat (t + 1 = r) (Classical.propDecidable _) (H (t + 1, r)) 0)
              (H (t + 1, m - h - 1))) =
            ∑ t ∈ Finset.range k, PEqualNP.Outside.L_lib_2044.Base2043.leftOut r s H t h := by
          apply Finset.sum_congr rfl
          intro t _; dsimp only [PEqualNP.Outside.L_lib_2044.Base2043.leftOut, m]
          by_cases h1 : h = s <;> by_cases h2 : t + 1 = r <;> simp [h1, h2]
        have hEqR : (∑ t ∈ Finset.range k,
            @ite Nat (h = 0) (Classical.propDecidable _)
              (@ite Nat (t = 0) (Classical.propDecidable _) (H (0, 0)) 0)
              (H (m - h, t))) =
            ∑ t ∈ Finset.range k, PEqualNP.Outside.L_lib_2044.Base2043.leftIn r s H t h := by
          apply Finset.sum_congr rfl
          intro t _; dsimp only [PEqualNP.Outside.L_lib_2044.Base2043.leftIn, m]
          by_cases h1 : h = 0 <;> by_cases h2 : t = 0 <;> simp [h1, h2]
        dsimp only
        rw [hEqL, hEqR]
        exact hsum ▸ Nat.le_add_left _ _
      · intro k h hk hh
        have hsum := PEqualNP.Outside.L_lib_2044.Base2043.sum_rightIn_prefix_le hfR0 hconsR k h hk hh
        have hEqL : (∑ t ∈ Finset.range k,
            @ite Nat (h = r) (Classical.propDecidable _)
              (@ite Nat (t + 1 = s) (Classical.propDecidable _) (H (m - t - 1, r)) 0)
              (H (m - t - 1, h))) =
            ∑ t ∈ Finset.range k, PEqualNP.Outside.L_lib_2044.Base2043.rightOut r s H t h := by
          apply Finset.sum_congr rfl
          intro t _; dsimp only [PEqualNP.Outside.L_lib_2044.Base2043.rightOut, m]
          by_cases h1 : h = r <;> by_cases h2 : t + 1 = s <;> simp [h1, h2]
        have hEqR : (∑ t ∈ Finset.range k,
            @ite Nat (h = 0) (Classical.propDecidable _)
              (@ite Nat (t = 0) (Classical.propDecidable _) (H (0, m - 1)) 0)
              (H (h, m - t - 1))) =
            ∑ t ∈ Finset.range k, PEqualNP.Outside.L_lib_2044.Base2043.rightIn r s H t h := by
          apply Finset.sum_congr rfl
          intro t _; dsimp only [PEqualNP.Outside.L_lib_2044.Base2043.rightIn, m]
          by_cases h1 : h = 0 <;> by_cases h2 : t = 0 <;> simp [h1, h2]
        dsimp only
        rw [hEqL, hEqR]
        exact hsum ▸ Nat.le_add_left _ _
    · rintro ⟨hall, hrow, hcol, hprefL, hprefR⟩
      have hprefL' : ∀ k j, k ≤ r → j ≤ s →
          (∑ t ∈ Finset.range k, PEqualNP.Outside.L_lib_2044.Base2043.leftOut r s H t j) ≤
            ∑ t ∈ Finset.range k, PEqualNP.Outside.L_lib_2044.Base2043.leftIn r s H t j := by
        intro k j hk hj
        have h := hprefL k j hk hj
        have hEqL : (∑ t ∈ Finset.range k,
            @ite Nat (j = s) (Classical.propDecidable _)
              (@ite Nat (t + 1 = r) (Classical.propDecidable _) (H (t + 1, r)) 0)
              (H (t + 1, m - j - 1))) =
            ∑ t ∈ Finset.range k, PEqualNP.Outside.L_lib_2044.Base2043.leftOut r s H t j := by
          apply Finset.sum_congr rfl
          intro t _; dsimp only [PEqualNP.Outside.L_lib_2044.Base2043.leftOut, m]
          by_cases h1 : j = s <;> by_cases h2 : t + 1 = r <;> simp [h1, h2]
        have hEqR : (∑ t ∈ Finset.range k,
            @ite Nat (j = 0) (Classical.propDecidable _)
              (@ite Nat (t = 0) (Classical.propDecidable _) (H (0, 0)) 0)
              (H (m - j, t))) =
            ∑ t ∈ Finset.range k, PEqualNP.Outside.L_lib_2044.Base2043.leftIn r s H t j := by
          apply Finset.sum_congr rfl
          intro t _; dsimp only [PEqualNP.Outside.L_lib_2044.Base2043.leftIn, m]
          by_cases h1 : j = 0 <;> by_cases h2 : t = 0 <;> simp [h1, h2]
        dsimp only at h
        rwa [hEqL, hEqR] at h
      have hprefR' : ∀ k i, k ≤ s → i ≤ r →
          (∑ t ∈ Finset.range k, PEqualNP.Outside.L_lib_2044.Base2043.rightOut r s H t i) ≤
            ∑ t ∈ Finset.range k, PEqualNP.Outside.L_lib_2044.Base2043.rightIn r s H t i := by
        intro k i hk hi
        have h := hprefR k i hk hi
        have hEqL : (∑ t ∈ Finset.range k,
            @ite Nat (i = r) (Classical.propDecidable _)
              (@ite Nat (t + 1 = s) (Classical.propDecidable _) (H (m - t - 1, r)) 0)
              (H (m - t - 1, i))) =
            ∑ t ∈ Finset.range k, PEqualNP.Outside.L_lib_2044.Base2043.rightOut r s H t i := by
          apply Finset.sum_congr rfl
          intro t _; dsimp only [PEqualNP.Outside.L_lib_2044.Base2043.rightOut, m]
          by_cases h1 : i = r <;> by_cases h2 : t + 1 = s <;> simp [h1, h2]
        have hEqR : (∑ t ∈ Finset.range k,
            @ite Nat (i = 0) (Classical.propDecidable _)
              (@ite Nat (t = 0) (Classical.propDecidable _) (H (0, m - 1)) 0)
              (H (i, m - t - 1))) =
            ∑ t ∈ Finset.range k, PEqualNP.Outside.L_lib_2044.Base2043.rightIn r s H t i := by
          apply Finset.sum_congr rfl
          intro t _; dsimp only [PEqualNP.Outside.L_lib_2044.Base2043.rightIn, m]
          by_cases h1 : i = 0 <;> by_cases h2 : t = 0 <;> simp [h1, h2]
        dsimp only at h
        rwa [hEqL, hEqR] at h
      have hv := PEqualNP.Outside.L_lib_2044.Base2043.rhs_to_validFlow hr hs H hall hrow hcol hprefL' hprefR'
      exact PEqualNP.Outside.L_lib_2044.Base2043.validFlow_decompose hr hs N H _ _ hv

end Base2043

abbrev main_2043 := PEqualNP.Outside.L_lib_2044.Base2043.main_2043

lemma ite_classical_eq {p : Prop} [d : Decidable p] {α : Type*} {a b : α} :
    @ite α p (Classical.propDecidable p) a b = @ite α p d a b := by
  have hdec : Classical.propDecidable p = d := Subsingleton.elim _ _
  cases hdec
  rfl

lemma dite_t {p : Prop} [Decidable p] {α : Type*} {a : p → α} {b : ¬ p → α} (h : p) :
    dite p a b = a h := by
  by_cases hp : p
  · simp [hp]
  · exact False.elim (hp h)

lemma dite_f {p : Prop} [Decidable p] {α : Type*} {a : p → α} {b : ¬ p → α} (h : ¬ p) :
    dite p a b = b h := by
  by_cases hp : p
  · exact False.elim (h hp)
  · simp [hp]

lemma ite_t {p : Prop} [Decidable p] {α : Type*} {a b : α} (h : p) :
    ite p a b = a := by
  by_cases hp : p
  · simp [hp]
  · exact False.elim (hp h)

lemma ite_f {p : Prop} [Decidable p] {α : Type*} {a b : α} (h : ¬ p) :
    ite p a b = b := by
  by_cases hp : p
  · exact False.elim (h hp)
  · simp [hp]

lemma sum_range_if_eq_zero (k : ℕ) (a : ℕ) :
    (∑ t ∈ Finset.range k, if t = 0 then a else 0) = if 0 < k then a else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · rw [ite_t hk, ite_f (Nat.ne_of_gt hk)]
        simp

def allowed (r s x y : ℕ) : Prop :=
  let m := r + s + 1
  (x = 0 ∧ (y = 0 ∨ y = m - 1)) ∨
  (0 < x ∧ x ≤ r ∧ (y = x ∨ (r < y ∧ y < m))) ∨
  (r < x ∧ x < m ∧ (y + 1 = x ∨ y < r))

def leftIn (r s : ℕ) (H : ℕ × ℕ → ℕ) (t j : ℕ) : ℕ :=
  let m := r + s + 1
  if j = 0 then (if t = 0 then H (0, 0) else 0) else H (m - j, t)

def leftOut (r s : ℕ) (H : ℕ × ℕ → ℕ) (t j : ℕ) : ℕ :=
  let m := r + s + 1
  if j = s then (if t + 1 = r then H (t + 1, r) else 0) else H (t + 1, m - j - 1)

def rightIn (r s : ℕ) (H : ℕ × ℕ → ℕ) (t i : ℕ) : ℕ :=
  let m := r + s + 1
  if i = 0 then (if t = 0 then H (0, m - 1) else 0) else H (i, m - t - 1)

def rightOut (r s : ℕ) (H : ℕ × ℕ → ℕ) (t i : ℕ) : ℕ :=
  let m := r + s + 1
  if i = r then (if t + 1 = s then H (m - t - 1, r) else 0) else H (m - t - 1, i)

def isPoly (r s N : ℕ) (H : ℕ × ℕ → ℕ) : Prop :=
  let m := r + s + 1
  (∀ x y, H (x, y) ≠ 0 → allowed r s x y) ∧
  (∀ x < m, (∑ y ∈ Finset.range m, H (x, y)) = N) ∧
  (∀ y < m, (∑ x ∈ Finset.range m, H (x, y)) = N) ∧
  (∀ k h, k ≤ r → h ≤ s → (∑ t ∈ Finset.range k, leftOut r s H t h) ≤ ∑ t ∈ Finset.range k, leftIn r s H t h) ∧
  (∀ k i, k ≤ s → i ≤ r → (∑ t ∈ Finset.range k, rightOut r s H t i) ≤ ∑ t ∈ Finset.range k, rightIn r s H t i)

-- Part A: Query set Q of size 2*r*s + 1 - (r + s) for r ≥ 1, s ≥ 1
def querySet (r s : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 r ×ˢ Finset.Icc (r + 1) (r + s)) \
    (({1} : Finset ℕ) ×ˢ Finset.Icc (r + 1) (r + s - 1))) ∪
  (Finset.Icc (r + 2) (r + s) ×ˢ Finset.range r)

lemma card_querySet {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    (querySet r s).card = 2 * r * s + 1 - (r + s) := by
  dsimp only [querySet]
  have hdisj : Disjoint
      ((Finset.Icc 1 r ×ˢ Finset.Icc (r + 1) (r + s)) \
        (({1} : Finset ℕ) ×ˢ Finset.Icc (r + 1) (r + s - 1)))
      (Finset.Icc (r + 2) (r + s) ×ˢ Finset.range r) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_sdiff.mp hp1).1).1).2
    have h2 := (Finset.mem_Icc.mp (Finset.mem_product.mp hp2).1).1
    omega
  rw [Finset.card_union_of_disjoint hdisj]
  have hsub : (({1} : Finset ℕ) ×ˢ Finset.Icc (r + 1) (r + s - 1)) ⊆
      (Finset.Icc 1 r ×ˢ Finset.Icc (r + 1) (r + s)) := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    have hp1 : p.1 = 1 := Finset.mem_singleton.mp h1
    rcases Finset.mem_Icc.mp h2 with ⟨ha, hb⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (by omega), Finset.mem_Icc.mpr (by omega)⟩
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
  simp only [Finset.card_product, Nat.card_Icc, Finset.card_singleton, Finset.card_range]
  have hc1 : r + 1 - 1 = r := by omega
  have hc2 : r + s + 1 - (r + 1) = s := by omega
  have hc3 : r + s - 1 + 1 - (r + 1) = s - 1 := by omega
  have hc4 : r + s + 1 - (r + 2) = s - 1 := by omega
  rw [hc1, hc2, hc3, hc4]
  have h1 : s - 1 ≤ r * s := le_trans (Nat.sub_le s 1) (Nat.le_mul_of_pos_left s hr)
  have h2 : (s - 1) * r + r = r * s := by
    calc (s - 1) * r + r = (s - 1 + 1) * r := by ring
      _ = s * r := by rw [show s - 1 + 1 = s by omega]
      _ = r * s := by ring
  have h3 : 2 * r * s = r * s + r * s := by ring
  have h4 : r + s ≤ r * s + r * s + 1 := by nlinarith
  omega

lemma sum_eq_of_eq_except {m : ℕ} (f g : ℕ → ℕ) (k : ℕ) (hk : k < m)
    (hsum : ∑ i ∈ Finset.range m, f i = ∑ i ∈ Finset.range m, g i)
    (heq : ∀ i < m, i ≠ k → f i = g i) : f k = g k := by
  have hkMem : k ∈ Finset.range m := Finset.mem_range.mpr hk
  rw [← Finset.add_sum_erase _ _ hkMem, ← Finset.add_sum_erase _ _ hkMem] at hsum
  have hrest : ∑ i ∈ (Finset.range m).erase k, f i = ∑ i ∈ (Finset.range m).erase k, g i :=
    Finset.sum_congr rfl (fun i hi => heq i (Finset.mem_range.mp (Finset.mem_erase.mp hi).2) (Finset.mem_erase.mp hi).1)
  omega

lemma eq_of_eq_on_querySet {r s N : ℕ} (hr : 0 < r) (hs : 0 < s)
    (H J : ℕ × ℕ → ℕ) (hH : isPoly r s N H) (hJ : isPoly r s N J)
    (hQ : ∀ e ∈ querySet r s, H e = J e) : H = J := by
  let m := r + s + 1
  rcases hH with ⟨hHall, hHrow, hHcol, _, _⟩
  rcases hJ with ⟨hJall, hJrow, hJcol, _, _⟩
  have hzero : ∀ x y, ¬ allowed r s x y → H (x, y) = J (x, y) := by
    intro x y hna
    have h1 : H (x, y) = 0 := by by_contra h; exact hna (hHall x y h)
    have h2 : J (x, y) = 0 := by by_contra h; exact hna (hJall x y h)
    rw [h1, h2]
  have hB2high : ∀ x y, r + 2 ≤ x → x < m → y < r → H (x, y) = J (x, y) := by
    intro x y hx1 hx2 hy
    apply hQ (x, y)
    refine Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hx1, by omega⟩, Finset.mem_range.mpr hy⟩)
  have hSubHigh : ∀ y, r < y → y < r + s → H (y + 1, y) = J (y + 1, y) := by
    intro y hy1 hy2
    have hrow : ∑ w ∈ Finset.range m, H (y + 1, w) = ∑ w ∈ Finset.range m, J (y + 1, w) := by
      rw [hHrow (y + 1) (by omega), hJrow (y + 1) (by omega)]
    refine sum_eq_of_eq_except (fun w => H (y + 1, w)) (fun w => J (y + 1, w)) y (by omega) hrow (fun w hwm hwy => ?_)
    by_cases hwr : w < r
    · exact hB2high (y + 1) w (by omega) (by omega) hwr
    · exact hzero (y + 1) w (by dsimp only [allowed]; omega)
  have hB1 : ∀ x y, 1 ≤ x → x ≤ r → r < y → y < m → H (x, y) = J (x, y) := by
    intro x y hx1 hx2 hy1 hy2
    by_cases hcond : x = 1 ∧ y < r + s
    · rcases hcond with ⟨rfl, hyLt⟩
      have hcol : ∑ u ∈ Finset.range m, H (u, y) = ∑ u ∈ Finset.range m, J (u, y) := by
        rw [hHcol y (by omega), hJcol y (by omega)]
      refine sum_eq_of_eq_except (fun u => H (u, y)) (fun u => J (u, y)) 1 (by omega) hcol (fun u hum hu1 => ?_)
      by_cases huB1 : 2 ≤ u ∧ u ≤ r
      · apply hQ (u, y)
        refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)
        · exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, huB1.2⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        · intro hmem; have := Finset.mem_singleton.mp (Finset.mem_product.mp hmem).1; omega
      · by_cases huy : u = y + 1
        · rw [huy]; exact hSubHigh y hy1 hyLt
        · exact hzero u y (by dsimp only [allowed]; omega)
    · apply hQ (x, y)
      refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)
      · exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hx1, hx2⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      · intro hmem
        rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
        have hxEq : x = 1 := Finset.mem_singleton.mp h1
        have hyLe : y ≤ r + s - 1 := (Finset.mem_Icc.mp h2).2
        exact hcond ⟨hxEq, by omega⟩
  have hDiag : ∀ x, 1 ≤ x → x ≤ r → H (x, x) = J (x, x) := by
    intro x hx1 hx2
    have hrow : ∑ w ∈ Finset.range m, H (x, w) = ∑ w ∈ Finset.range m, J (x, w) := by
      rw [hHrow x (by omega), hJrow x (by omega)]
    refine sum_eq_of_eq_except (fun w => H (x, w)) (fun w => J (x, w)) x (by omega) hrow (fun w hwm hwx => ?_)
    by_cases hw : r < w
    · exact hB1 x w hx1 hx2 hw hwm
    · exact hzero x w (by dsimp only [allowed]; omega)
  have h0m : H (0, r + s) = J (0, r + s) := by
    have hcol : ∑ u ∈ Finset.range m, H (u, r + s) = ∑ u ∈ Finset.range m, J (u, r + s) := by
      rw [hHcol (r + s) (by omega), hJcol (r + s) (by omega)]
    refine sum_eq_of_eq_except (fun u => H (u, r + s)) (fun u => J (u, r + s)) 0 (by omega) hcol (fun u hum hu0 => ?_)
    by_cases hur : u ≤ r
    · exact hB1 u (r + s) (by omega) hur (by omega) (by omega)
    · exact hzero u (r + s) (by dsimp only [allowed]; omega)
  have h00 : H (0, 0) = J (0, 0) := by
    have hrow : ∑ w ∈ Finset.range m, H (0, w) = ∑ w ∈ Finset.range m, J (0, w) := by
      rw [hHrow 0 (by omega), hJrow 0 (by omega)]
    refine sum_eq_of_eq_except (fun w => H (0, w)) (fun w => J (0, w)) 0 (by omega) hrow (fun w hwm hw0 => ?_)
    by_cases hwm1 : w = r + s
    · rw [hwm1]; exact h0m
    · exact hzero 0 w (by dsimp only [allowed]; omega)
  have hB2row1 : ∀ y, y < r → H (r + 1, y) = J (r + 1, y) := by
    intro y hy
    have hcol : ∑ u ∈ Finset.range m, H (u, y) = ∑ u ∈ Finset.range m, J (u, y) := by
      rw [hHcol y (by omega), hJcol y (by omega)]
    refine sum_eq_of_eq_except (fun u => H (u, y)) (fun u => J (u, y)) (r + 1) (by omega) hcol (fun u hum hur1 => ?_)
    by_cases hu0 : u = 0 ∧ y = 0
    · rw [hu0.1, hu0.2]; exact h00
    · by_cases hud : u = y ∧ 1 ≤ y
      · rw [hud.1]; exact hDiag y hud.2 (by omega)
      · by_cases huh : r + 2 ≤ u
        · exact hB2high u y huh hum hy
        · exact hzero u y (by dsimp only [allowed]; omega)
  have hSubFirst : H (r + 1, r) = J (r + 1, r) := by
    have hrow : ∑ w ∈ Finset.range m, H (r + 1, w) = ∑ w ∈ Finset.range m, J (r + 1, w) := by
      rw [hHrow (r + 1) (by omega), hJrow (r + 1) (by omega)]
    refine sum_eq_of_eq_except (fun w => H (r + 1, w)) (fun w => J (r + 1, w)) r (by omega) hrow (fun w hwm hwr => ?_)
    by_cases hwlt : w < r
    · exact hB2row1 w hwlt
    · exact hzero (r + 1) w (by dsimp only [allowed]; omega)
  funext ⟨x, y⟩
  by_cases ha : allowed r s x y
  · rcases ha with ⟨rfl, rfl | rfl⟩ | ⟨hx1, hx2, hxy | ⟨hy1, hy2⟩⟩ | ⟨hx1, hx2, hsub | hyr⟩
    · exact h00
    · exact h0m
    · rw [hxy]; exact hDiag x hx1 hx2
    · exact hB1 x y hx1 hx2 hy1 hy2
    · by_cases hxEq : x = r + 1
      · have hyEq : y = r := by omega
        rw [hxEq, hyEq]; exact hSubFirst
      · have hxEq2 : x = y + 1 := by omega
        rw [hxEq2]; exact hSubHigh y (by omega) (by omega)
    · by_cases hxEq : x = r + 1
      · rw [hxEq]; exact hB2row1 y hyr
      · exact hB2high x y (by omega) hx2 hyr
  · exact hzero x y ha

-- Part B: Simple even cycle in bipartite graph with |E| ≥ 2*m
lemma peel_bipartite {m : ℕ} :
    ∀ k (VL VR : Finset (Fin m)) (E : Finset (Fin m × Fin m)),
      VL.card + VR.card = k →
      (∀ e ∈ E, e.1 ∈ VL ∧ e.2 ∈ VR) →
      VL.card + VR.card ≤ E.card →
      E.Nonempty →
      ∃ (VL' VR' : Finset (Fin m)) (E' : Finset (Fin m × Fin m)),
        E' ⊆ E ∧ E'.Nonempty ∧
        (∀ e ∈ E', e.1 ∈ VL' ∧ e.2 ∈ VR') ∧
        (∀ x ∈ VL', 2 ≤ (E'.filter (fun e => e.1 = x)).card) ∧
        (∀ y ∈ VR', 2 ≤ (E'.filter (fun e => e.2 = y)).card) := by
  intro k
  induction k with
  | zero =>
    intro VL VR E hk hsub _ hne
    rcases hne with ⟨e, he⟩
    have hx : e.1 ∈ VL := (hsub e he).1
    have hpos : 0 < VL.card := Finset.card_pos.mpr ⟨e.1, hx⟩
    omega
  | succ k ih =>
    intro VL VR E hk hsub hcard hne
    by_cases hL : ∃ x ∈ VL, (E.filter (fun e => e.1 = x)).card ≤ 1
    · rcases hL with ⟨x, hxVL, hxdeg⟩
      let VL1 := VL.erase x
      let E1 := E.filter (fun e => e.1 ≠ x)
      have hcard1 : VL1.card + VR.card = k := by
        have hVL1 : 1 ≤ VL.card := Finset.one_le_card.mpr ⟨x, hxVL⟩
        rw [Finset.card_erase_of_mem hxVL]; omega
      have hE1card : E1.card + (E.filter (fun e => e.1 = x)).card = E.card := by
        have hdisj : Disjoint E1 (E.filter (fun e => e.1 = x)) := by
          rw [Finset.disjoint_left]
          intro e h1 h2; exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have hun : E1 ∪ E.filter (fun e => e.1 = x) = E := by
          ext e; simp only [Finset.mem_union, Finset.mem_filter, E1]
          by_cases h : e.1 = x <;> simp [h]
        rw [← Finset.card_union_of_disjoint hdisj, hun]
      have hVRpos : 1 ≤ VR.card := by
        rcases hne with ⟨e, he⟩; exact Finset.one_le_card.mpr ⟨e.2, (hsub e he).2⟩
      have hE1ne : E1.Nonempty := Finset.card_pos.mp (by omega)
      have hsub1 : ∀ e ∈ E1, e.1 ∈ VL1 ∧ e.2 ∈ VR := by
        intro e he
        have heE := (Finset.mem_filter.mp he).1
        have hne1 := (Finset.mem_filter.mp he).2
        exact ⟨Finset.mem_erase.mpr ⟨hne1, (hsub e heE).1⟩, (hsub e heE).2⟩
      obtain ⟨VL', VR', E', hE'sub, hE'ne, h1, h2, h3⟩ :=
        ih VL1 VR E1 hcard1 hsub1 (by omega) hE1ne
      exact ⟨VL', VR', E', hE'sub.trans (Finset.filter_subset _ _), hE'ne, h1, h2, h3⟩
    · by_cases hR : ∃ y ∈ VR, (E.filter (fun e => e.2 = y)).card ≤ 1
      · rcases hR with ⟨y, hyVR, hydeg⟩
        let VR1 := VR.erase y
        let E1 := E.filter (fun e => e.2 ≠ y)
        have hcard1 : VL.card + VR1.card = k := by
          have hVR1 : 1 ≤ VR.card := Finset.one_le_card.mpr ⟨y, hyVR⟩
          rw [Finset.card_erase_of_mem hyVR]; omega
        have hE1card : E1.card + (E.filter (fun e => e.2 = y)).card = E.card := by
          have hdisj : Disjoint E1 (E.filter (fun e => e.2 = y)) := by
            rw [Finset.disjoint_left]
            intro e h1 h2; exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
          have hun : E1 ∪ E.filter (fun e => e.2 = y) = E := by
            ext e; simp only [Finset.mem_union, Finset.mem_filter, E1]
            by_cases h : e.2 = y <;> simp [h]
          rw [← Finset.card_union_of_disjoint hdisj, hun]
        have hVLpos : 1 ≤ VL.card := by
          rcases hne with ⟨e, he⟩; exact Finset.one_le_card.mpr ⟨e.1, (hsub e he).1⟩
        have hE1ne : E1.Nonempty := Finset.card_pos.mp (by omega)
        have hsub1 : ∀ e ∈ E1, e.1 ∈ VL ∧ e.2 ∈ VR1 := by
          intro e he
          have heE := (Finset.mem_filter.mp he).1
          have hne2 := (Finset.mem_filter.mp he).2
          exact ⟨(hsub e heE).1, Finset.mem_erase.mpr ⟨hne2, (hsub e heE).2⟩⟩
        obtain ⟨VL', VR', E', hE'sub, hE'ne, h1, h2, h3⟩ :=
          ih VL VR1 E1 hcard1 hsub1 (by omega) hE1ne
        exact ⟨VL', VR', E', hE'sub.trans (Finset.filter_subset _ _), hE'ne, h1, h2, h3⟩
      · push Not at hL hR
        exact ⟨VL, VR, E, Finset.Subset.refl _, hne, hsub,
          fun x hx => by have := hL x hx; omega,
          fun y hy => by have := hR y hy; omega⟩

noncomputable def altWalk {m : ℕ} (E : Finset (Fin m × Fin m))
    (e0 : Fin m × Fin m)
    (stepR : Fin m × Fin m → Fin m)
    (stepL : Fin m × Fin m → Fin m) : ℕ → Fin m × Fin m
  | 0 => e0
  | t + 1 =>
    let prev := altWalk E e0 stepR stepL t
    let x1 := stepR prev
    let y1 := stepL (x1, prev.2)
    (x1, y1)

lemma exists_bipartite_cycle {m : ℕ} (hm : 0 < m) (E : Finset (Fin m × Fin m)) (hE : 2 * m ≤ E.card) :
    ∃ Δ : Fin m × Fin m → ℤ,
      (∃ e ∈ E, Δ e ≠ 0) ∧
      (∀ e, e ∉ E → Δ e = 0) ∧
      (∀ e, Δ e = 0 ∨ Δ e = 1 ∨ Δ e = -1) ∧
      (∀ x : Fin m, ∑ y : Fin m, Δ (x, y) = 0) ∧
      (∀ y : Fin m, ∑ x : Fin m, Δ (x, y) = 0) ∧
      (∀ x : Fin m, ∀ S : Finset (Fin m), -1 ≤ ∑ y ∈ S, Δ (x, y) ∧ ∑ y ∈ S, Δ (x, y) ≤ 1) ∧
      (∀ y : Fin m, ∀ S : Finset (Fin m), -1 ≤ ∑ x ∈ S, Δ (x, y) ∧ ∑ x ∈ S, Δ (x, y) ≤ 1) := by
  classical
  have hEne : E.Nonempty := Finset.card_pos.mp (by omega)
  have hcardUV : (Finset.univ : Finset (Fin m)).card + (Finset.univ : Finset (Fin m)).card = 2 * m := by
    simp [two_mul]
  obtain ⟨VL, VR, E', hE'sub, hE'ne, hE'mem, hdegL, hdegR⟩ :=
    peel_bipartite (2 * m) Finset.univ Finset.univ E hcardUV
      (fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩) (by omega) hEne
  obtain ⟨e0, he0⟩ := hE'ne
  have hnextL : ∀ p : Fin m × Fin m, p ∈ E' → ∃ x1 : Fin m, x1 ≠ p.1 ∧ (x1, p.2) ∈ E' := by
    intro p hp
    have h2 := hdegR p.2 (hE'mem p hp).2
    have hpmem : p ∈ E'.filter (fun e => e.2 = p.2) := Finset.mem_filter.mpr ⟨hp, rfl⟩
    have hcard : 1 ≤ ((E'.filter (fun e => e.2 = p.2)).erase p).card := by
      rw [Finset.card_erase_of_mem hpmem]; omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hcard
    have hne : e ≠ p := (Finset.mem_erase.mp he).1
    have heF := Finset.mem_filter.mp (Finset.mem_erase.mp he).2
    have hxne : e.1 ≠ p.1 := fun h => hne (Prod.ext h heF.2)
    exact ⟨e.1, hxne, heF.2 ▸ heF.1⟩
  have hnextR : ∀ p : Fin m × Fin m, p ∈ E' → ∃ y1 : Fin m, y1 ≠ p.2 ∧ (p.1, y1) ∈ E' := by
    intro p hp
    have h2 := hdegL p.1 (hE'mem p hp).1
    have hpmem : p ∈ E'.filter (fun e => e.1 = p.1) := Finset.mem_filter.mpr ⟨hp, rfl⟩
    have hcard : 1 ≤ ((E'.filter (fun e => e.1 = p.1)).erase p).card := by
      rw [Finset.card_erase_of_mem hpmem]; omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hcard
    have hne : e ≠ p := (Finset.mem_erase.mp he).1
    have heF := Finset.mem_filter.mp (Finset.mem_erase.mp he).2
    have hyne : e.2 ≠ p.2 := fun h => hne (Prod.ext heF.2 h)
    exact ⟨e.2, hyne, heF.2 ▸ heF.1⟩
  let stepR : Fin m × Fin m → Fin m := fun p =>
    if h : p ∈ E' then Classical.choose (hnextL p h) else p.1
  let stepL : Fin m × Fin m → Fin m := fun p =>
    if h : p ∈ E' then Classical.choose (hnextR p h) else p.2
  let W : ℕ → Fin m × Fin m := altWalk E' e0 stepR stepL
  have hWmem : ∀ t, W t ∈ E' := by
    intro t
    induction t with
    | zero => exact he0
    | succ t iht =>
      dsimp only [W, altWalk]
      have h1 : stepR (W t) ≠ (W t).1 ∧ (stepR (W t), (W t).2) ∈ E' := by
        dsimp only [stepR]; rw [dite_t iht]; exact Classical.choose_spec (hnextL (W t) iht)
      have h2 : stepL (stepR (W t), (W t).2) ≠ (W t).2 ∧
          (stepR (W t), stepL (stepR (W t), (W t).2)) ∈ E' := by
        dsimp only [stepL]; rw [dite_t h1.2]; exact Classical.choose_spec (hnextR _ h1.2)
      exact h2.2
  have hWstep : ∀ t, (W (t + 1)).1 ≠ (W t).1 ∧ ((W (t + 1)).1, (W t).2) ∈ E' ∧
      (W (t + 1)).2 ≠ (W t).2 := by
    intro t
    have iht := hWmem t
    dsimp only [W, altWalk]
    have h1 : stepR (W t) ≠ (W t).1 ∧ (stepR (W t), (W t).2) ∈ E' := by
      dsimp only [stepR]; rw [dite_t iht]; exact Classical.choose_spec (hnextL (W t) iht)
    have h2 : stepL (stepR (W t), (W t).2) ≠ (W t).2 ∧
        (stepR (W t), stepL (stepR (W t), (W t).2)) ∈ E' := by
      dsimp only [stepL]; rw [dite_t h1.2]; exact Classical.choose_spec (hnextR _ h1.2)
    exact ⟨h1.1, h1.2, h2.1⟩
  let v : ℕ → Fin m ⊕ Fin m := fun s =>
    if s % 2 = 0 then Sum.inl (W (s / 2)).1 else Sum.inr (W (s / 2)).2
  have hvEven : ∀ t, v (2 * t) = Sum.inl (W t).1 := by
    intro t; dsimp only [v]
    rw [ite_t (by omega), show 2 * t / 2 = t by omega]
  have hvOdd : ∀ t, v (2 * t + 1) = Sum.inr (W t).2 := by
    intro t; dsimp only [v]
    rw [ite_f (by omega), show (2 * t + 1) / 2 = t by omega]
  have hvNe2 : ∀ s, v (s + 2) ≠ v s := by
    intro s
    by_cases hs : s % 2 = 0
    · obtain ⟨t, rfl⟩ : ∃ t, s = 2 * t := ⟨s / 2, by omega⟩
      rw [show 2 * t + 2 = 2 * (t + 1) by omega, hvEven, hvEven]
      intro h; exact (hWstep t).1 (Sum.inl.inj h)
    · obtain ⟨t, rfl⟩ : ∃ t, s = 2 * t + 1 := ⟨s / 2, by omega⟩
      rw [show 2 * t + 1 + 2 = 2 * (t + 1) + 1 by omega, hvOdd, hvOdd]
      intro h; exact (hWstep t).2.2 (Sum.inr.inj h)
  have hRep : ∃ j : ℕ, ∃ i < j, v i = v j := by
    by_contra hNo
    push Not at hNo
    have hinj : Set.InjOn v (Finset.range (2 * m + 1) : Set ℕ) := by
      intro a _ b _ hab
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hNo b a hlt hab
      · exact hNo a b hgt hab.symm
    have hle := Finset.card_le_card_of_injOn v (fun _ _ => Finset.mem_univ _) hinj
    have h1 : (Finset.range (2 * m + 1)).card = 2 * m + 1 := Finset.card_range _
    have h2 : (Finset.univ : Finset (Fin m ⊕ Fin m)).card = 2 * m := by
      rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin]; omega
    omega
  let j := Nat.find hRep
  have hjSpec : ∃ i < j, v i = v j := Nat.find_spec hRep
  have hjMin : ∀ j' < j, ∀ i' < j', v i' ≠ v j' := by
    intro j' hj' i' hi' hEq
    exact Nat.find_min hRep hj' ⟨i', hi', hEq⟩
  obtain ⟨i, hij, hvij⟩ := hjSpec
  have hPairDist : ∀ a b, i ≤ a → a < j → i ≤ b → b < j → v a = v b → a = b := by
    intro a b _ ha _ hb hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hjMin b hb a hlt hab
    · exact hjMin a ha b hgt hab.symm
  have hParity : i % 2 = j % 2 := by
    by_cases hi : i % 2 = 0 <;> by_cases hj2 : j % 2 = 0
    · omega
    · have h1 : v i = Sum.inl (W (i / 2)).1 := by dsimp only [v]; rw [ite_t hi]
      have h2 : v j = Sum.inr (W (j / 2)).2 := by dsimp only [v]; rw [ite_f hj2]
      rw [h1, h2] at hvij; cases hvij
    · have h1 : v i = Sum.inr (W (i / 2)).2 := by dsimp only [v]; rw [ite_f hi]
      have h2 : v j = Sum.inl (W (j / 2)).1 := by dsimp only [v]; rw [ite_t hj2]
      rw [h1, h2] at hvij; cases hvij
    · omega
  have hLen4 : i + 4 ≤ j := by
    have hne2 : j ≠ i + 2 := by
      intro h; rw [h] at hvij; exact hvNe2 i hvij.symm
    omega
  let posS : Finset (Fin m × Fin m) :=
    ((Finset.Ico i j).filter (fun s => s % 2 = 0)).image (fun s => W (s / 2))
  let negS : Finset (Fin m × Fin m) :=
    ((Finset.Ico i j).filter (fun s => s % 2 = 1)).image (fun s => ((W (s / 2 + 1)).1, (W (s / 2)).2))
  have hPosSub : posS ⊆ E' := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨s, _, rfl⟩
    exact hWmem (s / 2)
  have hNegSub : negS ⊆ E' := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨s, _, rfl⟩
    exact (hWstep (s / 2)).2.1
  have hPosNe : posS.Nonempty := by
    by_cases hi : i % 2 = 0
    · exact ⟨W (i / 2), Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_refl _, by omega⟩, hi⟩)⟩
    · exact ⟨W ((i + 1) / 2), Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)⟩
  have hDisjPN : Disjoint posS negS := by
    rw [Finset.disjoint_left]
    intro e hp hn
    rcases Finset.mem_image.mp hp with ⟨s1, hs1, rfl⟩
    rcases Finset.mem_image.mp hn with ⟨s2, hs2, hEq⟩
    have hs1I := Finset.mem_Ico.mp (Finset.mem_filter.mp hs1).1
    have hs1E := (Finset.mem_filter.mp hs1).2
    have hs2I := Finset.mem_Ico.mp (Finset.mem_filter.mp hs2).1
    have hs2O := (Finset.mem_filter.mp hs2).2
    have h1 : (W (s2 / 2 + 1)).1 = (W (s1 / 2)).1 := by
      have := congrArg Prod.fst hEq; exact this
    have h2 : (W (s2 / 2)).2 = (W (s1 / 2)).2 := by
      have := congrArg Prod.snd hEq; exact this
    have hvR : v (s1 + 1) = v s2 := by
      have ha : s1 + 1 = 2 * (s1 / 2) + 1 := by omega
      have hb : s2 = 2 * (s2 / 2) + 1 := by omega
      rw [ha, hb, hvOdd, hvOdd, h2]
    by_cases hlt1 : s1 + 1 < j
    · have hEqS : s1 + 1 = s2 := hPairDist (s1 + 1) s2 (by omega) hlt1 hs2I.1 hs2I.2 hvR
      have ht : s2 / 2 = s1 / 2 := by omega
      rw [ht] at h1
      exact (hWstep (s1 / 2)).1 h1
    · have hs1End : s1 + 1 = j := by omega
      rw [hs1End, ← hvij] at hvR
      have hs2Eq : s2 = i := (hPairDist i s2 (le_refl _) (by omega) hs2I.1 hs2I.2 hvR).symm
      have hvL : v s1 = v (s2 + 1) := by
        have ha : s1 = 2 * (s1 / 2) := by omega
        have hb : s2 + 1 = 2 * (s2 / 2 + 1) := by omega
        rw [ha, hb, hvEven, hvEven, h1]
      have hEqS2 : s1 = s2 + 1 := hPairDist s1 (s2 + 1) hs1I.1 hs1I.2 (by omega) (by omega) hvL
      omega
  let Δ : Fin m × Fin m → ℤ := fun e =>
    (if e ∈ posS then (1 : ℤ) else 0) - (if e ∈ negS then 1 else 0)
  have hRowCount : ∀ x : Fin m,
      ((Finset.univ : Finset (Fin m)).filter (fun y => (x, y) ∈ posS)).card =
      ((Finset.univ : Finset (Fin m)).filter (fun y => (x, y) ∈ negS)).card ∧
      ((Finset.univ : Finset (Fin m)).filter (fun y => (x, y) ∈ posS)).card ≤ 1 := by
    intro x
    have hP1 : ∀ y1 y2, (x, y1) ∈ posS → (x, y2) ∈ posS → y1 = y2 := by
      intro y1 y2 h1 h2
      rcases Finset.mem_image.mp h1 with ⟨s1, hs1, hEq1⟩
      rcases Finset.mem_image.mp h2 with ⟨s2, hs2, hEq2⟩
      have hs1I := Finset.mem_Ico.mp (Finset.mem_filter.mp hs1).1
      have hs1E := (Finset.mem_filter.mp hs1).2
      have hs2I := Finset.mem_Ico.mp (Finset.mem_filter.mp hs2).1
      have hs2E := (Finset.mem_filter.mp hs2).2
      have hv12 : v s1 = v s2 := by
        rw [show s1 = 2 * (s1 / 2) by omega, show s2 = 2 * (s2 / 2) by omega, hvEven, hvEven]
        rw [congrArg Prod.fst hEq1, congrArg Prod.fst hEq2]
      have hsEq := hPairDist s1 s2 hs1I.1 hs1I.2 hs2I.1 hs2I.2 hv12
      rw [hsEq] at hEq1
      exact (congrArg Prod.snd hEq1).symm.trans (congrArg Prod.snd hEq2)
    have hN1 : ∀ y1 y2, (x, y1) ∈ negS → (x, y2) ∈ negS → y1 = y2 := by
      intro y1 y2 h1 h2
      rcases Finset.mem_image.mp h1 with ⟨s1, hs1, hEq1⟩
      rcases Finset.mem_image.mp h2 with ⟨s2, hs2, hEq2⟩
      have hs1I := Finset.mem_Ico.mp (Finset.mem_filter.mp hs1).1
      have hs1O := (Finset.mem_filter.mp hs1).2
      have hs2I := Finset.mem_Ico.mp (Finset.mem_filter.mp hs2).1
      have hs2O := (Finset.mem_filter.mp hs2).2
      have hv12 : v (s1 + 1) = v (s2 + 1) := by
        rw [show s1 + 1 = 2 * (s1 / 2 + 1) by omega, show s2 + 1 = 2 * (s2 / 2 + 1) by omega, hvEven, hvEven]
        rw [congrArg Prod.fst hEq1, congrArg Prod.fst hEq2]
      have hsEq : s1 = s2 := by
        by_cases hlt1 : s1 + 1 < j <;> by_cases hlt2 : s2 + 1 < j
        · have := hPairDist (s1 + 1) (s2 + 1) (by omega) hlt1 (by omega) hlt2 hv12; omega
        · have h2j : s2 + 1 = j := by omega
          rw [h2j, ← hvij] at hv12
          have := hPairDist (s1 + 1) i (by omega) hlt1 (le_refl _) (by omega) hv12; omega
        · have h1j : s1 + 1 = j := by omega
          rw [h1j, ← hvij] at hv12
          have := hPairDist i (s2 + 1) (le_refl _) (by omega) (by omega) hlt2 hv12; omega
        · omega
      rw [hsEq] at hEq1
      exact (congrArg Prod.snd hEq1).symm.trans (congrArg Prod.snd hEq2)
    have hPiffN : (∃ y, (x, y) ∈ posS) ↔ (∃ y, (x, y) ∈ negS) := by
      constructor
      · rintro ⟨y, hy⟩
        rcases Finset.mem_image.mp hy with ⟨s, hs, hEq⟩
        have hsI := Finset.mem_Ico.mp (Finset.mem_filter.mp hs).1
        have hsE := (Finset.mem_filter.mp hs).2
        by_cases hsi : s = i
        · refine ⟨(W ((j - 1) / 2)).2, Finset.mem_image.mpr ⟨j - 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩, ?_⟩⟩
          apply Prod.ext
          · dsimp only
            have h1 : v j = Sum.inl (W ((j - 1) / 2 + 1)).1 := by
              have hjEq : j = 2 * ((j - 1) / 2 + 1) := by omega
              conv_lhs => rw [hjEq]
              exact hvEven ((j - 1) / 2 + 1)
            have h2 : v i = Sum.inl x := by
              have hiEq : i = 2 * (s / 2) := by omega
              conv_lhs => rw [hiEq]
              rw [hvEven (s / 2)]; exact congrArg Sum.inl (congrArg Prod.fst hEq)
            rw [h1, h2] at hvij
            exact (Sum.inl.inj hvij).symm
          · rfl
        · refine ⟨(W ((s - 1) / 2)).2, Finset.mem_image.mpr ⟨s - 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩, ?_⟩⟩
          apply Prod.ext
          · dsimp only; rw [show (s - 1) / 2 + 1 = s / 2 by omega]; exact congrArg Prod.fst hEq
          · rfl
      · rintro ⟨y, hy⟩
        rcases Finset.mem_image.mp hy with ⟨s, hs, hEq⟩
        have hsI := Finset.mem_Ico.mp (Finset.mem_filter.mp hs).1
        have hsO := (Finset.mem_filter.mp hs).2
        by_cases hsj : s + 1 = j
        · refine ⟨(W (i / 2)).2, Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_refl _, by omega⟩, by omega⟩, ?_⟩⟩
          apply Prod.ext
          · dsimp only
            have h1 : v j = Sum.inl x := by
              have hjEq : j = 2 * (s / 2 + 1) := by omega
              conv_lhs => rw [hjEq]
              rw [hvEven (s / 2 + 1)]; exact congrArg Sum.inl (congrArg Prod.fst hEq)
            have h2 : v i = Sum.inl (W (i / 2)).1 := by
              have hiEq : i = 2 * (i / 2) := by omega
              conv_lhs => rw [hiEq]
              exact hvEven (i / 2)
            rw [h1, h2] at hvij
            exact Sum.inl.inj hvij
          · rfl
        · refine ⟨(W ((s + 1) / 2)).2, Finset.mem_image.mpr ⟨s + 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩, ?_⟩⟩
          apply Prod.ext
          · dsimp only; rw [show (s + 1) / 2 = s / 2 + 1 by omega]; exact congrArg Prod.fst hEq
          · rfl
    have hPcardLe : ((Finset.univ : Finset (Fin m)).filter (fun y => (x, y) ∈ posS)).card ≤ 1 :=
      Finset.card_le_one.mpr (fun y1 hy1 y2 hy2 => hP1 y1 y2 (Finset.mem_filter.mp hy1).2 (Finset.mem_filter.mp hy2).2)
    have hNcardLe : ((Finset.univ : Finset (Fin m)).filter (fun y => (x, y) ∈ negS)).card ≤ 1 :=
      Finset.card_le_one.mpr (fun y1 hy1 y2 hy2 => hN1 y1 y2 (Finset.mem_filter.mp hy1).2 (Finset.mem_filter.mp hy2).2)
    refine ⟨?_, hPcardLe⟩
    by_cases hp : ∃ y, (x, y) ∈ posS
    · have h1 : 1 ≤ ((Finset.univ : Finset (Fin m)).filter (fun y => (x, y) ∈ posS)).card := by
        rcases hp with ⟨y, hy⟩; exact Finset.one_le_card.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
      have h2 : 1 ≤ ((Finset.univ : Finset (Fin m)).filter (fun y => (x, y) ∈ negS)).card := by
        rcases hPiffN.mp hp with ⟨y, hy⟩; exact Finset.one_le_card.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
      omega
    · have h1 : ((Finset.univ : Finset (Fin m)).filter (fun y => (x, y) ∈ posS)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro y _ hy; exact hp ⟨y, hy⟩
      have h2 : ((Finset.univ : Finset (Fin m)).filter (fun y => (x, y) ∈ negS)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro y _ hy; exact hp (hPiffN.mpr ⟨y, hy⟩)
      omega
  have hColCount : ∀ y : Fin m,
      ((Finset.univ : Finset (Fin m)).filter (fun x => (x, y) ∈ posS)).card =
      ((Finset.univ : Finset (Fin m)).filter (fun x => (x, y) ∈ negS)).card ∧
      ((Finset.univ : Finset (Fin m)).filter (fun x => (x, y) ∈ posS)).card ≤ 1 := by
    intro y
    have hP1 : ∀ x1 x2, (x1, y) ∈ posS → (x2, y) ∈ posS → x1 = x2 := by
      intro x1 x2 h1 h2
      rcases Finset.mem_image.mp h1 with ⟨s1, hs1, hEq1⟩
      rcases Finset.mem_image.mp h2 with ⟨s2, hs2, hEq2⟩
      have hs1I := Finset.mem_Ico.mp (Finset.mem_filter.mp hs1).1
      have hs1E := (Finset.mem_filter.mp hs1).2
      have hs2I := Finset.mem_Ico.mp (Finset.mem_filter.mp hs2).1
      have hs2E := (Finset.mem_filter.mp hs2).2
      have hv12 : v (s1 + 1) = v (s2 + 1) := by
        rw [show s1 + 1 = 2 * (s1 / 2) + 1 by omega, show s2 + 1 = 2 * (s2 / 2) + 1 by omega, hvOdd, hvOdd]
        rw [congrArg Prod.snd hEq1, congrArg Prod.snd hEq2]
      have hsEq : s1 = s2 := by
        by_cases hlt1 : s1 + 1 < j <;> by_cases hlt2 : s2 + 1 < j
        · have := hPairDist (s1 + 1) (s2 + 1) (by omega) hlt1 (by omega) hlt2 hv12; omega
        · have h2j : s2 + 1 = j := by omega
          rw [h2j, ← hvij] at hv12
          have := hPairDist (s1 + 1) i (by omega) hlt1 (le_refl _) (by omega) hv12; omega
        · have h1j : s1 + 1 = j := by omega
          rw [h1j, ← hvij] at hv12
          have := hPairDist i (s2 + 1) (le_refl _) (by omega) (by omega) hlt2 hv12; omega
        · omega
      rw [hsEq] at hEq1
      exact (congrArg Prod.fst hEq1).symm.trans (congrArg Prod.fst hEq2)
    have hN1 : ∀ x1 x2, (x1, y) ∈ negS → (x2, y) ∈ negS → x1 = x2 := by
      intro x1 x2 h1 h2
      rcases Finset.mem_image.mp h1 with ⟨s1, hs1, hEq1⟩
      rcases Finset.mem_image.mp h2 with ⟨s2, hs2, hEq2⟩
      have hs1I := Finset.mem_Ico.mp (Finset.mem_filter.mp hs1).1
      have hs1O := (Finset.mem_filter.mp hs1).2
      have hs2I := Finset.mem_Ico.mp (Finset.mem_filter.mp hs2).1
      have hs2O := (Finset.mem_filter.mp hs2).2
      have hv12 : v s1 = v s2 := by
        rw [show s1 = 2 * (s1 / 2) + 1 by omega, show s2 = 2 * (s2 / 2) + 1 by omega, hvOdd, hvOdd]
        rw [congrArg Prod.snd hEq1, congrArg Prod.snd hEq2]
      have hsEq := hPairDist s1 s2 hs1I.1 hs1I.2 hs2I.1 hs2I.2 hv12
      rw [hsEq] at hEq1
      exact (congrArg Prod.fst hEq1).symm.trans (congrArg Prod.fst hEq2)
    have hPiffN : (∃ x, (x, y) ∈ posS) ↔ (∃ x, (x, y) ∈ negS) := by
      constructor
      · rintro ⟨x, hx⟩
        rcases Finset.mem_image.mp hx with ⟨s, hs, hEq⟩
        have hsI := Finset.mem_Ico.mp (Finset.mem_filter.mp hs).1
        have hsE := (Finset.mem_filter.mp hs).2
        by_cases hsj : s + 1 = j
        · refine ⟨(W (i / 2 + 1)).1, Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_refl _, by omega⟩, by omega⟩, ?_⟩⟩
          apply Prod.ext
          · rfl
          · dsimp only
            have h1 : v j = Sum.inr y := by
              have hjEq : j = 2 * (s / 2) + 1 := by omega
              conv_lhs => rw [hjEq]
              rw [hvOdd (s / 2)]; exact congrArg Sum.inr (congrArg Prod.snd hEq)
            have h2 : v i = Sum.inr (W (i / 2)).2 := by
              have hiEq : i = 2 * (i / 2) + 1 := by omega
              conv_lhs => rw [hiEq]
              exact hvOdd (i / 2)
            rw [h1, h2] at hvij
            exact Sum.inr.inj hvij
        · refine ⟨(W ((s + 1) / 2 + 1)).1, Finset.mem_image.mpr ⟨s + 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩, ?_⟩⟩
          apply Prod.ext
          · rfl
          · dsimp only; rw [show (s + 1) / 2 = s / 2 by omega]; exact congrArg Prod.snd hEq
      · rintro ⟨x, hx⟩
        rcases Finset.mem_image.mp hx with ⟨s, hs, hEq⟩
        have hsI := Finset.mem_Ico.mp (Finset.mem_filter.mp hs).1
        have hsO := (Finset.mem_filter.mp hs).2
        by_cases hsi : s = i
        · refine ⟨(W ((j - 1) / 2)).1, Finset.mem_image.mpr ⟨j - 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩, ?_⟩⟩
          apply Prod.ext
          · rfl
          · dsimp only
            have h1 : v j = Sum.inr (W ((j - 1) / 2)).2 := by
              have hjEq : j = 2 * ((j - 1) / 2) + 1 := by omega
              conv_lhs => rw [hjEq]
              exact hvOdd ((j - 1) / 2)
            have h2 : v i = Sum.inr y := by
              have hiEq : i = 2 * (s / 2) + 1 := by omega
              conv_lhs => rw [hiEq]
              rw [hvOdd (s / 2)]; exact congrArg Sum.inr (congrArg Prod.snd hEq)
            rw [h1, h2] at hvij
            exact (Sum.inr.inj hvij).symm
        · refine ⟨(W ((s - 1) / 2)).1, Finset.mem_image.mpr ⟨s - 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩, ?_⟩⟩
          apply Prod.ext
          · rfl
          · dsimp only; rw [show (s - 1) / 2 = s / 2 by omega]; exact congrArg Prod.snd hEq
    have hPcardLe : ((Finset.univ : Finset (Fin m)).filter (fun x => (x, y) ∈ posS)).card ≤ 1 :=
      Finset.card_le_one.mpr (fun x1 hx1 x2 hx2 => hP1 x1 x2 (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2)
    have hNcardLe : ((Finset.univ : Finset (Fin m)).filter (fun x => (x, y) ∈ negS)).card ≤ 1 :=
      Finset.card_le_one.mpr (fun x1 hx1 x2 hx2 => hN1 x1 x2 (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2)
    refine ⟨?_, hPcardLe⟩
    by_cases hp : ∃ x, (x, y) ∈ posS
    · have h1 : 1 ≤ ((Finset.univ : Finset (Fin m)).filter (fun x => (x, y) ∈ posS)).card := by
        rcases hp with ⟨x, hx⟩; exact Finset.one_le_card.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
      have h2 : 1 ≤ ((Finset.univ : Finset (Fin m)).filter (fun x => (x, y) ∈ negS)).card := by
        rcases hPiffN.mp hp with ⟨x, hx⟩; exact Finset.one_le_card.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
      omega
    · have h1 : ((Finset.univ : Finset (Fin m)).filter (fun x => (x, y) ∈ posS)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _ hx; exact hp ⟨x, hx⟩
      have h2 : ((Finset.univ : Finset (Fin m)).filter (fun x => (x, y) ∈ negS)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _ hx; exact hp (hPiffN.mpr ⟨x, hx⟩)
      omega
  refine ⟨Δ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hPosNe with ⟨e, he⟩
    refine ⟨e, hE'sub (hPosSub he), ?_⟩
    have hnot : e ∉ negS := Finset.disjoint_left.mp hDisjPN he
    dsimp only [Δ]; rw [ite_t he, ite_f hnot]; decide
  · intro e he
    have h1 : e ∉ posS := fun h => he (hE'sub (hPosSub h))
    have h2 : e ∉ negS := fun h => he (hE'sub (hNegSub h))
    dsimp only [Δ]; rw [ite_f h1, ite_f h2]; ring
  · intro e
    dsimp only [Δ]
    by_cases h1 : e ∈ posS <;> by_cases h2 : e ∈ negS
    · exact False.elim (Finset.disjoint_left.mp hDisjPN h1 h2)
    · rw [ite_t h1, ite_f h2]; right; left; ring
    · rw [ite_f h1, ite_t h2]; right; right; ring
    · rw [ite_f h1, ite_f h2]; left; ring
  · intro x
    simp only [Δ, Finset.sum_sub_distrib, Finset.sum_boole]
    have h := (hRowCount x).1
    exact_mod_cast (sub_eq_zero.mpr (congrArg (Nat.cast (R := ℤ)) h))
  · intro y
    simp only [Δ, Finset.sum_sub_distrib, Finset.sum_boole]
    have h := (hColCount y).1
    exact_mod_cast (sub_eq_zero.mpr (congrArg (Nat.cast (R := ℤ)) h))
  · intro x S
    simp only [Δ, Finset.sum_sub_distrib, Finset.sum_boole]
    have hP : (S.filter (fun y => (x, y) ∈ posS)).card ≤ 1 :=
      le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))) (hRowCount x).2
    have hN : (S.filter (fun y => (x, y) ∈ negS)).card ≤ 1 := by
      have hEq := (hRowCount x).1
      have hLe := (hRowCount x).2
      exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))) (by omega)
    omega
  · intro y S
    simp only [Δ, Finset.sum_sub_distrib, Finset.sum_boole]
    have hP : (S.filter (fun x => (x, y) ∈ posS)).card ≤ 1 :=
      le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))) (hColCount y).2
    have hN : (S.filter (fun x => (x, y) ∈ negS)).card ≤ 1 := by
      have hEq := (hColCount y).1
      have hLe := (hColCount y).2
      exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))) (by omega)
    omega

-- Part C: Full local equalities, interior H0, cycle perturbation, and adaptive bounds

lemma sum_range_eq_pair {m : ℕ} (f : ℕ → ℕ) {a b : ℕ} (ha : a < m) (hb : b < m) (hab : a ≠ b)
    (hzero : ∀ i < m, i ≠ a → i ≠ b → f i = 0) :
    ∑ i ∈ Finset.range m, f i = f a + f b := by
  have hsub : ({a, b} : Finset ℕ) ⊆ Finset.range m := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact Finset.mem_range.mpr ha
    · rw [Finset.mem_singleton.mp hi']; exact Finset.mem_range.mpr hb
  rw [← Finset.sum_subset hsub (fun i hi hnot => hzero i (Finset.mem_range.mp hi)
    (fun h => hnot (Finset.mem_insert.mpr (Or.inl h)))
    (fun h => hnot (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))))]
  rw [Finset.sum_pair hab]

lemma sum_range_eq_singleton_add_range {m r : ℕ} (f : ℕ → ℕ) {a : ℕ} (hr : r ≤ m) (ha : r ≤ a) (ham : a < m)
    (hzero : ∀ i < m, ¬ i < r → i ≠ a → f i = 0) :
    ∑ i ∈ Finset.range m, f i = (∑ i ∈ Finset.range r, f i) + f a := by
  have hdisj : Disjoint (Finset.range r) {a} := by
    rw [Finset.disjoint_singleton_right, Finset.mem_range]; omega
  have hsub : Finset.range r ∪ {a} ⊆ Finset.range m := by
    intro i hi
    rcases Finset.mem_union.mp hi with h1 | h2
    · exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp h1) hr)
    · rw [Finset.mem_singleton.mp h2]; exact Finset.mem_range.mpr ham
  rw [← Finset.sum_subset hsub (fun i hi hnot => hzero i (Finset.mem_range.mp hi)
    (fun h => hnot (Finset.mem_union_left _ (Finset.mem_range.mpr h)))
    (fun h => hnot (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))))]
  rw [Finset.sum_union hdisj, Finset.sum_singleton]

lemma sum_range_eq_singleton_add_Icc {m a b c : ℕ} (f : ℕ → ℕ) (_ : a ≤ b) (hbm : b < m)
    (hcm : c < m) (hcnot : c < a ∨ b < c)
    (hzero : ∀ i < m, ¬ (a ≤ i ∧ i ≤ b) → i ≠ c → f i = 0) :
    ∑ i ∈ Finset.range m, f i = (∑ i ∈ Finset.Icc a b, f i) + f c := by
  have hdisj : Disjoint (Finset.Icc a b) {c} := by
    rw [Finset.disjoint_singleton_right, Finset.mem_Icc]; omega
  have hsub : Finset.Icc a b ∪ {c} ⊆ Finset.range m := by
    intro i hi
    rcases Finset.mem_union.mp hi with h1' | h2'
    · have := Finset.mem_Icc.mp h1'; exact Finset.mem_range.mpr (by omega)
    · rw [Finset.mem_singleton.mp h2']; exact Finset.mem_range.mpr hcm
  rw [← Finset.sum_subset hsub (fun i hi hnot => hzero i (Finset.mem_range.mp hi)
    (fun h => hnot (Finset.mem_union_left _ (Finset.mem_Icc.mpr h)))
    (fun h => hnot (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))))]
  rw [Finset.sum_union hdisj, Finset.sum_singleton]

lemma sum_range_shift_Icc (r : ℕ) (g : ℕ → ℕ) :
    ∑ t ∈ Finset.range r, g (t + 1) = ∑ x ∈ Finset.Icc 1 r, g x := by
  refine Finset.sum_nbij (fun t => t + 1) ?_ ?_ ?_ ?_
  · intro t ht; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp ht; omega⟩
  · intro a _ b _ h; dsimp only at h; omega
  · intro x hx
    have hx' := Finset.mem_Icc.mp hx
    exact ⟨x - 1, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
  · intro _ _; rfl

lemma sum_range_rev_Icc (r s : ℕ) (g : ℕ → ℕ) :
    ∑ t ∈ Finset.range s, g (r + s - t) = ∑ x ∈ Finset.Icc (r + 1) (r + s), g x := by
  refine Finset.sum_nbij (fun t => r + s - t) ?_ ?_ ?_ ?_
  · intro t ht; have := Finset.mem_range.mp ht; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro a ha b hb h
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    dsimp only at h; omega
  · intro x hx
    have hx' := Finset.mem_Icc.mp hx
    exact ⟨r + s - x, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
  · intro _ _; rfl

lemma full_prefix_eq_of_row_col {r s N : ℕ} (hr : 0 < r) (hs : 0 < s) (H : ℕ × ℕ → ℕ)
    (hall : ∀ x y, H (x, y) ≠ 0 → allowed r s x y)
    (hrow : ∀ x < r + s + 1, (∑ y ∈ Finset.range (r + s + 1), H (x, y)) = N)
    (hcol : ∀ y < r + s + 1, (∑ x ∈ Finset.range (r + s + 1), H (x, y)) = N) :
    (∀ j ≤ s, (∑ t ∈ Finset.range r, leftOut r s H t j) = ∑ t ∈ Finset.range r, leftIn r s H t j) ∧
    (∀ i ≤ r, (∑ t ∈ Finset.range s, rightOut r s H t i) = ∑ t ∈ Finset.range s, rightIn r s H t i) := by
  let m := r + s + 1
  have hz : ∀ x y, ¬ allowed r s x y → H (x, y) = 0 := fun x y hna => by
    by_contra h; exact hna (hall x y h)
  constructor
  · intro j hj
    by_cases hj0 : j = 0
    · subst hj0
      have hL : (∑ t ∈ Finset.range r, leftOut r s H t 0) = ∑ x ∈ Finset.Icc 1 r, H (x, r + s) := by
        rw [← sum_range_shift_Icc]
        apply Finset.sum_congr rfl
        intro t _; dsimp only [leftOut]; rw [ite_f (by omega)]; congr 2
      have hR : (∑ t ∈ Finset.range r, leftIn r s H t 0) = H (0, 0) := by
        have h0 : 0 ∈ Finset.range r := Finset.mem_range.mpr hr
        rw [← Finset.add_sum_erase _ _ h0]
        have hrest : ∑ t ∈ (Finset.range r).erase 0, leftIn r s H t 0 = 0 := by
          apply Finset.sum_eq_zero; intro t ht
          dsimp only [leftIn]; rw [ite_t rfl, ite_f (Finset.mem_erase.mp ht).1]
        rw [hrest, add_zero]; dsimp only [leftIn]; simp
      have hrow0 : H (0, 0) + H (0, r + s) = N := by
        rw [← hrow 0 (by omega)]
        symm
        exact sum_range_eq_pair (fun y => H (0, y)) (by omega) (by omega) (by omega)
          (fun y hym hy0 hym1 => hz 0 y (by dsimp only [allowed]; omega))
      have hcolM : (∑ x ∈ Finset.Icc 1 r, H (x, r + s)) + H (0, r + s) = N := by
        rw [← hcol (r + s) (by omega)]
        symm
        exact sum_range_eq_singleton_add_Icc (fun x => H (x, r + s)) (by omega) (by omega) (by omega)
          (Or.inl (by omega)) (fun x hxm hnot hx0 => hz x (r + s) (by dsimp only [allowed]; omega))
      rw [hL, hR]; omega
    · by_cases hjs : j = s
      · subst j
        have hL : (∑ t ∈ Finset.range r, leftOut r s H t s) = H (r, r) := by
          have hr1 : r - 1 ∈ Finset.range r := Finset.mem_range.mpr (by omega)
          rw [← Finset.add_sum_erase _ _ hr1]
          have hrest : ∑ t ∈ (Finset.range r).erase (r - 1), leftOut r s H t s = 0 := by
            apply Finset.sum_eq_zero; intro t ht
            have htne := (Finset.mem_erase.mp ht).1
            have htr := Finset.mem_range.mp (Finset.mem_erase.mp ht).2
            dsimp only [leftOut]; rw [ite_t rfl, ite_f (by omega)]
          rw [hrest, add_zero]; dsimp only [leftOut]; rw [ite_t rfl, ite_t (by omega)]
          congr 2; omega
        have hR : (∑ t ∈ Finset.range r, leftIn r s H t s) = ∑ t ∈ Finset.range r, H (r + 1, t) := by
          apply Finset.sum_congr rfl; intro t _
          dsimp only [leftIn]; rw [ite_f hj0]; congr 2; omega
        have hrowR1 : (∑ t ∈ Finset.range r, H (r + 1, t)) + H (r + 1, r) = N := by
          rw [← hrow (r + 1) (by omega)]
          symm
          exact sum_range_eq_singleton_add_range (fun y => H (r + 1, y)) (by omega) (le_refl _) (by omega)
            (fun y hym hnot hyr => hz (r + 1) y (by dsimp only [allowed]; omega))
        have hcolR : H (r, r) + H (r + 1, r) = N := by
          rw [← hcol r (by omega)]
          symm
          exact sum_range_eq_pair (fun x => H (x, r)) (by omega) (by omega) (by omega)
            (fun x hxm hxr hxr1 => hz x r (by dsimp only [allowed]; omega))
        rw [hL, hR]; omega
      · have hL : (∑ t ∈ Finset.range r, leftOut r s H t j) =
            ∑ x ∈ Finset.Icc 1 r, H (x, r + s - j) := by
          rw [← sum_range_shift_Icc]
          apply Finset.sum_congr rfl; intro t _
          dsimp only [leftOut]; rw [ite_f hjs]; congr 2; omega
        have hR : (∑ t ∈ Finset.range r, leftIn r s H t j) =
            ∑ t ∈ Finset.range r, H (r + s + 1 - j, t) := by
          apply Finset.sum_congr rfl; intro t _
          dsimp only [leftIn]; rw [ite_f hj0]
        have hrowJ : (∑ t ∈ Finset.range r, H (r + s + 1 - j, t)) + H (r + s + 1 - j, r + s - j) = N := by
          rw [← hrow (r + s + 1 - j) (by omega)]
          symm
          exact sum_range_eq_singleton_add_range (fun y => H (r + s + 1 - j, y)) (by omega) (by omega) (by omega)
            (fun y hym hnot hy => hz (r + s + 1 - j) y (by dsimp only [allowed]; omega))
        have hcolJ : (∑ x ∈ Finset.Icc 1 r, H (x, r + s - j)) + H (r + s + 1 - j, r + s - j) = N := by
          rw [← hcol (r + s - j) (by omega)]
          symm
          exact sum_range_eq_singleton_add_Icc (fun x => H (x, r + s - j)) (by omega) (by omega) (by omega)
            (Or.inr (by omega)) (fun x hxm hnot hx => hz x (r + s - j) (by dsimp only [allowed]; omega))
        rw [hL, hR]; omega
  · intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      have hL : (∑ t ∈ Finset.range s, rightOut r s H t 0) =
          ∑ x ∈ Finset.Icc (r + 1) (r + s), H (x, 0) := by
        rw [← sum_range_rev_Icc]
        apply Finset.sum_congr rfl; intro t _
        dsimp only [rightOut]; rw [ite_f (by omega)]; congr 2; omega
      have hR : (∑ t ∈ Finset.range s, rightIn r s H t 0) = H (0, r + s) := by
        have h0 : 0 ∈ Finset.range s := Finset.mem_range.mpr hs
        rw [← Finset.add_sum_erase _ _ h0]
        have hrest : ∑ t ∈ (Finset.range s).erase 0, rightIn r s H t 0 = 0 := by
          apply Finset.sum_eq_zero; intro t ht
          dsimp only [rightIn]; rw [ite_t rfl, ite_f (Finset.mem_erase.mp ht).1]
        rw [hrest, add_zero]; dsimp only [rightIn]; simp
      have hrow0 : H (0, 0) + H (0, r + s) = N := by
        rw [← hrow 0 (by omega)]
        symm
        exact sum_range_eq_pair (fun y => H (0, y)) (by omega) (by omega) (by omega)
          (fun y hym hy0 hym1 => hz 0 y (by dsimp only [allowed]; omega))
      have hcol0 : (∑ x ∈ Finset.Icc (r + 1) (r + s), H (x, 0)) + H (0, 0) = N := by
        rw [← hcol 0 (by omega)]
        symm
        exact sum_range_eq_singleton_add_Icc (fun x => H (x, 0)) (by omega) (by omega) (by omega)
          (Or.inl (by omega)) (fun x hxm hnot hx0 => hz x 0 (by dsimp only [allowed]; omega))
      rw [hL, hR]; omega
    · by_cases hir : i = r
      · subst i
        have hL : (∑ t ∈ Finset.range s, rightOut r s H t r) = H (r + 1, r) := by
          have hs1 : s - 1 ∈ Finset.range s := Finset.mem_range.mpr (by omega)
          rw [← Finset.add_sum_erase _ _ hs1]
          have hrest : ∑ t ∈ (Finset.range s).erase (s - 1), rightOut r s H t r = 0 := by
            apply Finset.sum_eq_zero; intro t ht
            have htne := (Finset.mem_erase.mp ht).1
            have hts := Finset.mem_range.mp (Finset.mem_erase.mp ht).2
            dsimp only [rightOut]; rw [ite_t rfl, ite_f (by omega)]
          rw [hrest, add_zero]; dsimp only [rightOut]; rw [ite_t rfl, ite_t (by omega)]
          congr 2; omega
        have hR : (∑ t ∈ Finset.range s, rightIn r s H t r) =
            ∑ y ∈ Finset.Icc (r + 1) (r + s), H (r, y) := by
          rw [← sum_range_rev_Icc]
          apply Finset.sum_congr rfl; intro t _
          dsimp only [rightIn]; rw [ite_f hi0]; congr 2; omega
        have hrowR : (∑ y ∈ Finset.Icc (r + 1) (r + s), H (r, y)) + H (r, r) = N := by
          rw [← hrow r (by omega)]
          symm
          exact sum_range_eq_singleton_add_Icc (fun y => H (r, y)) (by omega) (by omega) (by omega)
            (Or.inl (by omega)) (fun y hym hnot hyr => hz r y (by dsimp only [allowed]; omega))
        have hcolR : H (r, r) + H (r + 1, r) = N := by
          rw [← hcol r (by omega)]
          symm
          exact sum_range_eq_pair (fun x => H (x, r)) (by omega) (by omega) (by omega)
            (fun x hxm hxr hxr1 => hz x r (by dsimp only [allowed]; omega))
        rw [hL, hR]; omega
      · have hL : (∑ t ∈ Finset.range s, rightOut r s H t i) =
            ∑ x ∈ Finset.Icc (r + 1) (r + s), H (x, i) := by
          rw [← sum_range_rev_Icc]
          apply Finset.sum_congr rfl; intro t _
          dsimp only [rightOut]; rw [ite_f hir]; congr 2; omega
        have hR : (∑ t ∈ Finset.range s, rightIn r s H t i) =
            ∑ y ∈ Finset.Icc (r + 1) (r + s), H (i, y) := by
          rw [← sum_range_rev_Icc]
          apply Finset.sum_congr rfl; intro t _
          dsimp only [rightIn]; rw [ite_f hi0]; congr 2; omega
        have hrowI : (∑ y ∈ Finset.Icc (r + 1) (r + s), H (i, y)) + H (i, i) = N := by
          rw [← hrow i (by omega)]
          symm
          exact sum_range_eq_singleton_add_Icc (fun y => H (i, y)) (by omega) (by omega) (by omega)
            (Or.inl (by omega)) (fun y hym hnot hy => hz i y (by dsimp only [allowed]; omega))
        have hcolI : (∑ x ∈ Finset.Icc (r + 1) (r + s), H (x, i)) + H (i, i) = N := by
          rw [← hcol i (by omega)]
          symm
          exact sum_range_eq_singleton_add_Icc (fun x => H (x, i)) (by omega) (by omega) (by omega)
            (Or.inl (by omega)) (fun x hxm hnot hx => hz x i (by dsimp only [allowed]; omega))
        rw [hL, hR]; omega

def isInterior (r s N : ℕ) (H : ℕ × ℕ → ℕ) : Prop :=
  isPoly r s N H ∧
  (∀ x y, allowed r s x y → 1 ≤ H (x, y)) ∧
  (∀ k j, 0 < k → k < r → j ≤ s →
    (∑ t ∈ Finset.range k, leftOut r s H t j) + 2 ≤ ∑ t ∈ Finset.range k, leftIn r s H t j) ∧
  (∀ k i, 0 < k → k < s → i ≤ r →
    (∑ t ∈ Finset.range k, rightOut r s H t i) + 2 ≤ ∑ t ∈ Finset.range k, rightIn r s H t i)

lemma mk_isInterior {r s N : ℕ} (hr : 0 < r) (hs : 0 < s) (H : ℕ × ℕ → ℕ)
    (hall : ∀ x y, H (x, y) ≠ 0 → allowed r s x y)
    (hrow : ∀ x < r + s + 1, (∑ y ∈ Finset.range (r + s + 1), H (x, y)) = N)
    (hcol : ∀ y < r + s + 1, (∑ x ∈ Finset.range (r + s + 1), H (x, y)) = N)
    (hpos : ∀ x y, allowed r s x y → 1 ≤ H (x, y))
    (hL : ∀ k j, 0 < k → k < r → j ≤ s →
      (∑ t ∈ Finset.range k, leftOut r s H t j) + 2 ≤ ∑ t ∈ Finset.range k, leftIn r s H t j)
    (hR : ∀ k i, 0 < k → k < s → i ≤ r →
      (∑ t ∈ Finset.range k, rightOut r s H t i) + 2 ≤ ∑ t ∈ Finset.range k, rightIn r s H t i) :
    isInterior r s N H := by
  have hfull := full_prefix_eq_of_row_col hr hs H hall hrow hcol
  refine ⟨⟨hall, hrow, hcol, ?_, ?_⟩, hpos, hL, hR⟩
  · intro k j hk hj
    by_cases hk0 : k = 0
    · subst hk0; simp
    · by_cases hkr : k = r
      · subst k; exact (hfull.1 j hj).le
      · exact le_trans (Nat.le_add_right _ 2) (hL k j (by omega) (by omega) hj)
  · intro k i hk hi
    by_cases hk0 : k = 0
    · subst hk0; simp
    · by_cases hks : k = s
      · subst k; exact (hfull.2 i hi).le
      · exact le_trans (Nat.le_add_right _ 2) (hR k i (by omega) (by omega) hi)

lemma choose_ge_two_mul_add_one :
    ∀ n r s : ℕ, 2 ≤ r → 2 ≤ s → 6 ≤ n → r + s = n → 2 * n + 1 ≤ n.choose r := by
  intro n
  induction n with
  | zero => intro _ _ _ _ h6 _; omega
  | succ n ih =>
    intro r s hr hs h6 hsum
    by_cases hr2 : r = 2
    · subst hr2
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      have hmul : 2 * (2 * (n + 1) + 1) ≤ (n + 1) * n := by nlinarith
      omega
    · by_cases hs2 : s = 2
      · subst hs2
        have hsym : (n + 1).choose r = (n + 1).choose 2 := by
          rw [← Nat.choose_symm (by omega : r ≤ n + 1)]
          congr 1; omega
        rw [hsym, Nat.choose_two_right, Nat.add_sub_cancel]
        have hmul : 2 * (2 * (n + 1) + 1) ≤ (n + 1) * n := by nlinarith
        omega
      · by_cases hn6 : n + 1 = 6
        · have hr3 : r = 3 := by omega
          rw [hn6, hr3]; decide
        · have h1 := ih (r - 1) s (by omega) hs (by omega) (by omega)
          have h2 := ih r (s - 1) hr (by omega) (by omega) (by omega)
          have hpas : (n + 1).choose r = n.choose (r - 1) + n.choose r := by
            have hrEq : r = (r - 1) + 1 := by omega
            calc (n + 1).choose r = (n + 1).choose ((r - 1) + 1) := by rw [← hrEq]
              _ = n.choose (r - 1) + n.choose ((r - 1) + 1) := Nat.choose_succ_succ n (r - 1)
              _ = n.choose (r - 1) + n.choose r := by rw [← hrEq]
          omega

lemma exists_interior_r1 {s N : ℕ} (hs : 0 < s) (hN : 2 * s + 2 ≤ N) :
    ∃ H0, isInterior 1 s N H0 := by
  let H0 : ℕ × ℕ → ℕ := fun p =>
    if p.1 = 0 then (if p.2 = 0 then 2 else if p.2 = s + 1 then N - 2 else 0)
    else if p.1 = 1 then (if p.2 = 1 then N - 2 * s else if 2 ≤ p.2 ∧ p.2 ≤ s + 1 then 2 else 0)
    else if p.1 = 2 then (if p.2 = 0 then N - 2 * s else if p.2 = 1 then 2 * s else 0)
    else if 3 ≤ p.1 ∧ p.1 ≤ s + 1 then (if p.2 = 0 then 2 else if p.2 + 1 = p.1 then N - 2 else 0)
    else 0
  have hN2 : 2 ≤ N := by omega
  have hN2s : 2 * s ≤ N := by omega
  have h0 : ∀ y, H0 (0, y) = if y = 0 then 2 else if y = s + 1 then N - 2 else 0 := fun y => by
    dsimp only [H0]; rw [ite_t rfl]
  have h1r : ∀ y, H0 (1, y) = if y = 1 then N - 2 * s else if 2 ≤ y ∧ y ≤ s + 1 then 2 else 0 := fun y => by
    dsimp only [H0]; rw [ite_f (by omega), ite_t rfl]
  have h2r : ∀ y, H0 (2, y) = if y = 0 then N - 2 * s else if y = 1 then 2 * s else 0 := fun y => by
    dsimp only [H0]; rw [ite_f (by omega), ite_f (by omega), ite_t rfl]
  have h3r : ∀ x y, 3 ≤ x → x ≤ s + 1 → H0 (x, y) = if y = 0 then 2 else if y + 1 = x then N - 2 else 0 := by
    intro x y hx1 hx2; dsimp only [H0]; rw [ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_t ⟨hx1, hx2⟩]
  refine ⟨H0, mk_isInterior (by omega) hs H0 ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro x y hne
    by_cases hx0 : x = 0
    · subst hx0; rw [h0 y] at hne; split_ifs at hne <;> ((dsimp only [allowed]; omega))
    · by_cases hx1 : x = 1
      · subst hx1; rw [h1r y] at hne; split_ifs at hne <;> ((dsimp only [allowed]; omega))
      · by_cases hx2 : x = 2
        · subst hx2; rw [h2r y] at hne; split_ifs at hne <;> ((dsimp only [allowed]; omega))
        · by_cases hx3 : 3 ≤ x ∧ x ≤ s + 1
          · rw [h3r x y hx3.1 hx3.2] at hne; split_ifs at hne <;> ((dsimp only [allowed]; omega))
          · dsimp only [H0] at hne; rw [ite_f hx0, ite_f hx1, ite_f hx2, ite_f hx3] at hne; exact False.elim (hne rfl)
  · intro x hx
    by_cases hx0 : x = 0
    · subst hx0
      rw [sum_range_eq_pair (fun y => H0 (0, y)) (by omega : 0 < 1 + s + 1) (by omega : s + 1 < 1 + s + 1)
        (by omega) (fun y _ ha hb => by rw [h0 y]; split_ifs <;> omega)]
      rw [h0 0, h0 (s + 1)]
      rw [ite_t rfl, ite_f (by omega : ¬ (s + 1 = 0)), ite_t rfl]
      omega
    · by_cases hx1 : x = 1
      · subst hx1
        rw [sum_range_eq_singleton_add_Icc (fun y => H0 (1, y)) (a := 2) (b := s + 1) (c := 1)
          (by omega) (by omega) (by omega) (Or.inl (by omega))
          (fun y _ hnot hne => by rw [h1r y]; split_ifs <;> omega)]
        have hsum : ∑ y ∈ Finset.Icc 2 (s + 1), H0 (1, y) = 2 * s := by
          have hconst : ∀ y ∈ Finset.Icc 2 (s + 1), H0 (1, y) = 2 := by
            intro y hy; have hy' := Finset.mem_Icc.mp hy; rw [h1r y]; split_ifs <;> omega
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
          have : s + 1 + 1 - 2 = s := by omega
          rw [this]; ring
        rw [hsum, h1r 1]; split_ifs <;> omega
      · by_cases hx2 : x = 2
        · subst hx2
          rw [sum_range_eq_pair (fun y => H0 (2, y)) (by omega : 0 < 1 + s + 1) (by omega : 1 < 1 + s + 1)
            (by omega) (fun y _ ha hb => by rw [h2r y]; split_ifs <;> omega)]
          rw [h2r 0, h2r 1]
          rw [ite_t rfl, ite_f (by omega : ¬ ((1 : ℕ) = 0)), ite_t rfl]
          rw [Nat.sub_add_cancel hN2s]
        · rw [sum_range_eq_pair (fun y => H0 (x, y)) (by omega : 0 < 1 + s + 1) (by omega : x - 1 < 1 + s + 1)
            (by omega) (fun y _ ha hb => by rw [h3r x y (by omega) (by omega)]; split_ifs <;> omega)]
          rw [h3r x 0 (by omega) (by omega), h3r x (x - 1) (by omega) (by omega)]; split_ifs <;> omega
  · intro y hy
    by_cases hy0 : y = 0
    · subst hy0
      by_cases hs1 : s = 1
      · subst hs1
        rw [sum_range_eq_pair (fun x => H0 (x, 0)) (by omega : 0 < 3) (by omega : 2 < 3)
          (by omega) (fun x hxm ha hb => by
            have hx1 : x = 1 := by omega
            subst hx1; rw [h1r 0]; norm_num)]
        rw [h0 0, h2r 0]
        norm_num
        omega
      · have hsub : ({0, 2} ∪ Finset.Icc 3 (s + 1)) ⊆ Finset.range (1 + s + 1) := by
          intro x hx
          rcases Finset.mem_union.mp hx with h1 | h2
          · rcases Finset.mem_insert.mp h1 with rfl | h1'
            · exact Finset.mem_range.mpr (by omega)
            · rw [Finset.mem_singleton.mp h1']; exact Finset.mem_range.mpr (by omega)
          · have := Finset.mem_Icc.mp h2; exact Finset.mem_range.mpr (by omega)
        rw [← Finset.sum_subset hsub (fun x hx hnot => by
          have hx' := Finset.mem_range.mp hx
          have hx0 : x ≠ 0 := fun h => hnot (Finset.mem_union_left _ (Finset.mem_insert.mpr (Or.inl h)))
          have hx2 : x ≠ 2 := fun h => hnot (Finset.mem_union_left _ (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h))))
          have hx3 : ¬ (3 ≤ x ∧ x ≤ s + 1) := fun h => hnot (Finset.mem_union_right _ (Finset.mem_Icc.mpr h))
          have hx1 : x = 1 := by omega
          subst hx1; rw [h1r 0]; norm_num)]
        have hdisj : Disjoint ({0, 2} : Finset ℕ) (Finset.Icc 3 (s + 1)) := by
          rw [Finset.disjoint_left]; intro x ha hb
          have := Finset.mem_Icc.mp hb
          rcases Finset.mem_insert.mp ha with rfl | h1'
          · omega
          · have := Finset.mem_singleton.mp h1'; omega
        rw [Finset.sum_union hdisj, Finset.sum_pair (by omega)]
        have h3 : ∑ x ∈ Finset.Icc 3 (s + 1), H0 (x, 0) = 2 * (s - 1) := by
          have hconst : ∀ x ∈ Finset.Icc 3 (s + 1), H0 (x, 0) = 2 := by
            intro x hx; have hx' := Finset.mem_Icc.mp hx; rw [h3r x 0 hx'.1 hx'.2]; split_ifs <;> omega
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
          have : s + 1 + 1 - 3 = s - 1 := by omega
          rw [this]; ring
        rw [h0 0, h2r 0, h3]; split_ifs <;> omega
    · by_cases hy1 : y = 1
      · subst hy1
        rw [sum_range_eq_pair (fun x => H0 (x, 1)) (by omega : 1 < 1 + s + 1) (by omega : 2 < 1 + s + 1)
          (by omega) (fun x hxm ha hb => by
            by_cases hx0 : x = 0
            · subst hx0; rw [h0 1]; split_ifs <;> omega
            · rw [h3r x 1 (by omega) (by omega)]; split_ifs <;> omega)]
        rw [h1r 1, h2r 1]
        rw [ite_t rfl, ite_f (by omega : ¬ ((1 : ℕ) = 0)), ite_t rfl]
        rw [Nat.sub_add_cancel hN2s]
      · by_cases hyM : y = s + 1
        · subst hyM
          rw [sum_range_eq_pair (fun x => H0 (x, s + 1)) (by omega : 0 < 1 + s + 1) (by omega : 1 < 1 + s + 1)
            (by omega) (fun x hxm ha hb => by
              by_cases hx2 : x = 2
              · subst hx2; rw [h2r (s + 1)]
                have hsne0 : s + 1 ≠ 0 := by omega
                have hsne1 : s + 1 ≠ 1 := by omega
                rw [ite_f hsne0, ite_f hsne1]
              · rw [h3r x (s + 1) (by omega) (by omega)]; split_ifs <;> omega)]
          rw [h0 (s + 1), h1r (s + 1)]
          have hsne0 : s + 1 ≠ 0 := by omega
          have hsne1 : s + 1 ≠ 1 := by omega
          rw [ite_f hsne0, ite_t rfl, ite_f hsne1, ite_t (by omega)]
          omega
        · rw [sum_range_eq_pair (fun x => H0 (x, y)) (by omega : 1 < 1 + s + 1) (by omega : y + 1 < 1 + s + 1)
            (by omega) (fun x hxm ha hb => by
              by_cases hx0 : x = 0
              · subst hx0; rw [h0 y]; split_ifs; omega
              · by_cases hx2 : x = 2
                · subst hx2; rw [h2r y]; split_ifs; omega
                · rw [h3r x y (by omega) (by omega)]; split_ifs <;> omega)]
          rw [h1r y, h3r (y + 1) y (by omega) (by omega)]; split_ifs <;> omega
  · intro x y ha
    dsimp only [allowed] at ha
    by_cases hx0 : x = 0
    · subst hx0; rw [h0 y]; split_ifs <;> omega
    · by_cases hx1 : x = 1
      · subst hx1; rw [h1r y]; split_ifs <;> omega
      · by_cases hx2 : x = 2
        · subst hx2; rw [h2r y]; split_ifs <;> omega
        · rw [h3r x y (by omega) (by omega)]; split_ifs <;> omega
  · intro k _ hk1 hkr _; omega
  · intro k i hk1 hks hi
    by_cases hi0 : i = 0
    · subst hi0
      have hOut : (∑ t ∈ Finset.range k, rightOut 1 s H0 t 0) = 2 * k := by
        have hterm : ∀ t ∈ Finset.range k, rightOut 1 s H0 t 0 = 2 := by
          intro t ht; have ht' := Finset.mem_range.mp ht
          dsimp only [rightOut]; rw [ite_f (by omega), h3r (1 + s + 1 - t - 1) 0 (by omega) (by omega)]
          split_ifs <;> omega
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
      have hIn : (∑ t ∈ Finset.range k, rightIn 1 s H0 t 0) = N - 2 := by
        have h0m : 0 ∈ Finset.range k := Finset.mem_range.mpr hk1
        rw [← Finset.add_sum_erase _ _ h0m]
        have hrest : ∑ t ∈ (Finset.range k).erase 0, rightIn 1 s H0 t 0 = 0 := by
          apply Finset.sum_eq_zero; intro t ht
          dsimp only [rightIn]; rw [ite_t rfl, ite_f (Finset.mem_erase.mp ht).1]
        rw [hrest, add_zero]; dsimp only [rightIn]; rw [ite_t rfl, ite_t rfl, h0 (1 + s + 1 - 1)]
        split_ifs <;> omega
      rw [hOut, hIn]; omega
    · have hi1 : i = 1 := by omega
      subst hi1
      have hOut : (∑ t ∈ Finset.range k, rightOut 1 s H0 t 1) = 0 := by
        apply Finset.sum_eq_zero; intro t ht; have ht' := Finset.mem_range.mp ht
        dsimp only [rightOut]; rw [ite_t rfl, ite_f (by omega)]
      have hIn : (∑ t ∈ Finset.range k, rightIn 1 s H0 t 1) = 2 * k := by
        have hterm : ∀ t ∈ Finset.range k, rightIn 1 s H0 t 1 = 2 := by
          intro t ht; have ht' := Finset.mem_range.mp ht
          dsimp only [rightIn]; rw [ite_f (by omega), h1r (1 + s + 1 - t - 1)]
          split_ifs <;> omega
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
      rw [hOut, hIn]; omega

lemma exists_interior_s1 {r N : ℕ} (hr : 0 < r) (hN : 2 * r + 2 ≤ N) :
    ∃ H0, isInterior r 1 N H0 := by
  let H0 : ℕ × ℕ → ℕ := fun p =>
    if p.1 = 0 then (if p.2 = 0 then 2 * r else if p.2 = r + 1 then N - 2 * r else 0)
    else if p.1 ≤ r then (if p.2 = p.1 then N - 2 else if p.2 = r + 1 then 2 else 0)
    else if p.1 = r + 1 then (if p.2 = 0 then N - 2 * r else if 1 ≤ p.2 ∧ p.2 ≤ r then 2 else 0)
    else 0
  have hN2 : 2 ≤ N := by omega
  have hN2r : 2 * r ≤ N := by omega
  have h0 : ∀ y, H0 (0, y) = if y = 0 then 2 * r else if y = r + 1 then N - 2 * r else 0 := fun y => by
    dsimp only [H0]; rw [ite_t rfl]
  have hmid : ∀ x y, 1 ≤ x → x ≤ r → H0 (x, y) = if y = x then N - 2 else if y = r + 1 then 2 else 0 := by
    intro x y hx1 hx2; dsimp only [H0]; rw [ite_f (by omega), ite_t hx2]
  have hlast : ∀ y, H0 (r + 1, y) = if y = 0 then N - 2 * r else if 1 ≤ y ∧ y ≤ r then 2 else 0 := fun y => by
    dsimp only [H0]; rw [ite_f (by omega), ite_f (by omega), ite_t rfl]
  refine ⟨H0, mk_isInterior hr (by omega) H0 ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro x y hne
    by_cases hx0 : x = 0
    · subst hx0; rw [h0 y] at hne; split_ifs at hne <;> ((dsimp only [allowed]; omega))
    · by_cases hxr : x ≤ r
      · rw [hmid x y (by omega) hxr] at hne; split_ifs at hne <;> ((dsimp only [allowed]; omega))
      · by_cases hxl : x = r + 1
        · subst hxl; rw [hlast y] at hne; split_ifs at hne <;> ((dsimp only [allowed]; omega))
        · dsimp only [H0] at hne; rw [ite_f hx0, ite_f hxr, ite_f hxl] at hne; exact False.elim (hne rfl)
  · intro x hx
    by_cases hx0 : x = 0
    · subst hx0
      rw [sum_range_eq_pair (fun y => H0 (0, y)) (by omega : 0 < r + 1 + 1) (by omega : r + 1 < r + 1 + 1)
        (by omega) (fun y _ ha hb => by rw [h0 y]; split_ifs <;> omega)]
      rw [h0 0, h0 (r + 1)]
      rw [ite_t rfl, ite_f (by omega : ¬ (r + 1 = 0)), ite_t rfl]
      omega
    · by_cases hxr : x ≤ r
      · rw [sum_range_eq_pair (fun y => H0 (x, y)) (by omega : x < r + 1 + 1) (by omega : r + 1 < r + 1 + 1)
          (by omega) (fun y _ ha hb => by rw [hmid x y (by omega) hxr]; split_ifs <;> omega)]
        rw [hmid x x (by omega) hxr, hmid x (r + 1) (by omega) hxr]; split_ifs <;> omega
      · have hxEq : x = r + 1 := by omega
        subst hxEq
        rw [sum_range_eq_singleton_add_Icc (fun y => H0 (r + 1, y)) (a := 1) (b := r) (c := 0)
          (by omega) (by omega) (by omega) (Or.inl (by omega))
          (fun y _ hnot hne => by rw [hlast y]; split_ifs <;> omega)]
        have hsum : ∑ y ∈ Finset.Icc 1 r, H0 (r + 1, y) = 2 * r := by
          have hconst : ∀ y ∈ Finset.Icc 1 r, H0 (r + 1, y) = 2 := by
            intro y hy; have hy' := Finset.mem_Icc.mp hy; rw [hlast y]; split_ifs <;> omega
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
          have : r + 1 - 1 = r := by omega
          rw [this]; ring
        rw [hsum, hlast 0]; split_ifs <;> omega
  · intro y hy
    by_cases hy0 : y = 0
    · subst hy0
      rw [sum_range_eq_pair (fun x => H0 (x, 0)) (by omega : 0 < r + 1 + 1) (by omega : r + 1 < r + 1 + 1)
        (by omega) (fun x hxm ha hb => by rw [hmid x 0 (by omega) (by omega)]; split_ifs <;> omega)]
      rw [h0 0, hlast 0]; split_ifs <;> omega
    · by_cases hyr : y ≤ r
      · rw [sum_range_eq_pair (fun x => H0 (x, y)) (by omega : y < r + 1 + 1) (by omega : r + 1 < r + 1 + 1)
          (by omega) (fun x hxm ha hb => by
            by_cases hx0 : x = 0
            · subst hx0; rw [h0 y]; split_ifs <;> omega
            · rw [hmid x y (by omega) (by omega)]; split_ifs <;> omega)]
        rw [hmid y y (by omega) hyr, hlast y]; split_ifs <;> omega
      · have hyEq : y = r + 1 := by omega
        subst hyEq
        rw [sum_range_eq_singleton_add_Icc (fun x => H0 (x, r + 1)) (a := 1) (b := r) (c := 0)
          (by omega) (by omega) (by omega) (Or.inl (by omega))
          (fun x hxm hnot hne => by
            have hxEq : x = r + 1 := by omega
            subst hxEq; rw [hlast (r + 1)]
            have hrne0 : r + 1 ≠ 0 := by omega
            have hrnot : ¬ (1 ≤ r + 1 ∧ r + 1 ≤ r) := by omega
            rw [ite_f hrne0, ite_f hrnot])]
        have hsum : ∑ x ∈ Finset.Icc 1 r, H0 (x, r + 1) = 2 * r := by
          have hconst : ∀ x ∈ Finset.Icc 1 r, H0 (x, r + 1) = 2 := by
            intro x hx; have hx' := Finset.mem_Icc.mp hx; rw [hmid x (r + 1) hx'.1 hx'.2]; split_ifs <;> omega
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
          have : r + 1 - 1 = r := by omega
          rw [this]; ring
        rw [hsum, h0 (r + 1)]
        have hrne0 : r + 1 ≠ 0 := by omega
        rw [ite_f hrne0, ite_t rfl]
        omega
  · intro x y ha
    dsimp only [allowed] at ha
    by_cases hx0 : x = 0
    · subst hx0; rw [h0 y]; split_ifs <;> omega
    · by_cases hxr : x ≤ r
      · rw [hmid x y (by omega) hxr]; split_ifs <;> omega
      · have hxEq : x = r + 1 := by omega
        subst hxEq; rw [hlast y]; split_ifs <;> omega
  · intro k j hk1 hkr hj
    by_cases hj0 : j = 0
    · subst hj0
      have hOut : (∑ t ∈ Finset.range k, leftOut r 1 H0 t 0) = 2 * k := by
        have hterm : ∀ t ∈ Finset.range k, leftOut r 1 H0 t 0 = 2 := by
          intro t ht; have ht' := Finset.mem_range.mp ht
          dsimp only [leftOut]; rw [ite_f (by omega), hmid (t + 1) (r + 1 + 1 - 0 - 1) (by omega) (by omega)]
          split_ifs <;> omega
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
      have hIn : (∑ t ∈ Finset.range k, leftIn r 1 H0 t 0) = 2 * r := by
        have h0m : 0 ∈ Finset.range k := Finset.mem_range.mpr hk1
        rw [← Finset.add_sum_erase _ _ h0m]
        have hrest : ∑ t ∈ (Finset.range k).erase 0, leftIn r 1 H0 t 0 = 0 := by
          apply Finset.sum_eq_zero; intro t ht
          dsimp only [leftIn]; rw [ite_t rfl, ite_f (Finset.mem_erase.mp ht).1]
        rw [hrest, add_zero]; dsimp only [leftIn]; rw [ite_t rfl, ite_t rfl, h0 0]
        split_ifs <;> omega
      rw [hOut, hIn]; omega
    · have hj1 : j = 1 := by omega
      subst hj1
      have hOut : (∑ t ∈ Finset.range k, leftOut r 1 H0 t 1) = 0 := by
        apply Finset.sum_eq_zero; intro t ht; have ht' := Finset.mem_range.mp ht
        dsimp only [leftOut]; rw [ite_t rfl, ite_f (by omega)]
      have hIn : 2 ≤ ∑ t ∈ Finset.range k, leftIn r 1 H0 t 1 := by
        have h0m : 0 ∈ Finset.range k := Finset.mem_range.mpr hk1
        have hge : leftIn r 1 H0 0 1 ≤ ∑ t ∈ Finset.range k, leftIn r 1 H0 t 1 :=
          Finset.single_le_sum (f := fun t => leftIn r 1 H0 t 1) (fun _ _ => Nat.zero_le _) h0m
        have hv : leftIn r 1 H0 0 1 = N - 2 * r := by
          dsimp only [leftIn]; rw [ite_f (by omega), show r + 1 + 1 - 1 = r + 1 by omega, hlast 0]
          split_ifs <;> omega
        omega
      omega
  · intro k _ hk1 hks _; omega

lemma exists_interior_22 {N : ℕ} (hN : 12 ≤ N) :
    ∃ H0, isInterior 2 2 N H0 := by
  let δ := N - 12
  let H0 : ℕ × ℕ → ℕ := fun p =>
    if p = (0, 0) then 6 else
    if p = (0, 4) then 6 + δ else
    if p = (1, 1) then 8 + δ else
    if p = (1, 3) then 1 else
    if p = (1, 4) then 3 else
    if p = (2, 2) then 6 + δ else
    if p = (2, 3) then 3 else
    if p = (2, 4) then 3 else
    if p = (3, 0) then 3 + δ else
    if p = (3, 1) then 3 else
    if p = (3, 2) then 6 else
    if p = (4, 0) then 3 else
    if p = (4, 1) then 1 else
    if p = (4, 3) then 8 + δ else
    0
  have hδ : 12 + δ = N := by dsimp [δ]; omega
  refine ⟨H0, mk_isInterior (by omega) (by omega) H0 ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro x y hne
    rcases x with _ | _ | _ | _ | _ | x <;> rcases y with _ | _ | _ | _ | _ | y <;>
      first | (dsimp only [allowed]; omega) | (dsimp only [H0] at hne; exact False.elim (hne rfl))
  · intro x hx
    have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | norm_num [Finset.sum_range_succ, H0, δ]; done
      | (norm_num [Finset.sum_range_succ, H0, δ]; omega)
  · intro y hy
    have : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | norm_num [Finset.sum_range_succ, H0, δ]; done
      | (norm_num [Finset.sum_range_succ, H0, δ]; omega)
  · intro x y ha
    have hlt : x < 5 ∧ y < 5 := by dsimp only [allowed] at ha; omega
    have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
    have hy : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by omega
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals
      rcases hy with rfl | rfl | rfl | rfl | rfl
      all_goals
        unfold allowed at ha
        first
        | simp [H0] at ha ⊢; done
        | (simp [H0] at ha ⊢; omega)
  · intro k j hk1 hk2 hj
    have hk : k = 1 := by omega
    subst hk
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj' with rfl | rfl | rfl
    all_goals
      first
      | norm_num [Finset.sum_range_succ, leftOut, leftIn, H0, δ]; done
      | (norm_num [Finset.sum_range_succ, leftOut, leftIn, H0, δ]; omega)
  · intro k i hk1 hk2 hi
    have hk : k = 1 := by omega
    subst hk
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi' with rfl | rfl | rfl
    all_goals
      first
      | norm_num [Finset.sum_range_succ, rightOut, rightIn, H0, δ]; done
      | (norm_num [Finset.sum_range_succ, rightOut, rightIn, H0, δ]; omega)

lemma exists_interior_23 {N : ℕ} (hN : 20 ≤ N) :
    ∃ H0, isInterior 2 3 N H0 := by
  let δ := N - 20
  let H0 : ℕ × ℕ → ℕ := fun p =>
    if p = (0, 0) then 8 else
    if p = (0, 5) then 12 + δ else
    if p = (1, 1) then 13 + δ else
    if p = (1, 3) then 1 else
    if p = (1, 4) then 1 else
    if p = (1, 5) then 5 else
    if p = (2, 2) then 11 + δ else
    if p = (2, 3) then 3 else
    if p = (2, 4) then 3 else
    if p = (2, 5) then 3 else
    if p = (3, 0) then 6 + δ else
    if p = (3, 1) then 5 else
    if p = (3, 2) then 9 else
    if p = (4, 0) then 3 else
    if p = (4, 1) then 1 else
    if p = (4, 3) then 16 + δ else
    if p = (5, 0) then 3 else
    if p = (5, 1) then 1 else
    if p = (5, 4) then 16 + δ else
    0
  have hδ : 20 + δ = N := by dsimp [δ]; omega
  refine ⟨H0, mk_isInterior (by omega) (by omega) H0 ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro x y hne
    rcases x with _ | _ | _ | _ | _ | _ | x <;> rcases y with _ | _ | _ | _ | _ | _ | y <;>
      first | (dsimp only [allowed]; omega) | (dsimp only [H0] at hne; exact False.elim (hne rfl))
  · intro x hx
    have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | norm_num [Finset.sum_range_succ, H0, δ]; done
      | (norm_num [Finset.sum_range_succ, H0, δ]; omega)
  · intro y hy
    have : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | norm_num [Finset.sum_range_succ, H0, δ]; done
      | (norm_num [Finset.sum_range_succ, H0, δ]; omega)
  · intro x y ha
    have hlt : x < 6 ∧ y < 6 := by dsimp only [allowed] at ha; omega
    have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by omega
    have hy : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 := by omega
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        unfold allowed at ha
        first
        | simp [H0] at ha ⊢; done
        | (simp [H0] at ha ⊢; omega)
  · intro k j hk1 hk2 hj
    have hk : k = 1 := by omega
    subst hk
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj' with rfl | rfl | rfl | rfl
    all_goals
      first
      | norm_num [Finset.sum_range_succ, leftOut, leftIn, H0, δ]; done
      | (norm_num [Finset.sum_range_succ, leftOut, leftIn, H0, δ]; omega)
  · intro k i hk1 hk2 hi
    have hk' : k = 1 ∨ k = 2 := by omega
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hk' with rfl | rfl
    all_goals
      rcases hi' with rfl | rfl | rfl
      all_goals
        first
        | norm_num [Finset.sum_range_succ, rightOut, rightIn, H0, δ]; done
        | (norm_num [Finset.sum_range_succ, rightOut, rightIn, H0, δ]; omega)

lemma exists_interior_32 {N : ℕ} (hN : 20 ≤ N) :
    ∃ H0, isInterior 3 2 N H0 := by
  let δ := N - 20
  let H0 : ℕ × ℕ → ℕ := fun p =>
    if p = (0, 0) then 12 else
    if p = (0, 5) then 8 + δ else
    if p = (1, 1) then 16 + δ else
    if p = (1, 4) then 1 else
    if p = (1, 5) then 3 else
    if p = (2, 2) then 16 + δ else
    if p = (2, 4) then 1 else
    if p = (2, 5) then 3 else
    if p = (3, 3) then 9 + δ else
    if p = (3, 4) then 5 else
    if p = (3, 5) then 6 else
    if p = (4, 0) then 3 + δ else
    if p = (4, 1) then 3 else
    if p = (4, 2) then 3 else
    if p = (4, 3) then 11 else
    if p = (5, 0) then 5 else
    if p = (5, 1) then 1 else
    if p = (5, 2) then 1 else
    if p = (5, 4) then 13 + δ else
    0
  have hδ : 20 + δ = N := by dsimp [δ]; omega
  refine ⟨H0, mk_isInterior (by omega) (by omega) H0 ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro x y hne
    rcases x with _ | _ | _ | _ | _ | _ | x <;> rcases y with _ | _ | _ | _ | _ | _ | y <;>
      first | (dsimp only [allowed]; omega) | (dsimp only [H0] at hne; exact False.elim (hne rfl))
  · intro x hx
    have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | norm_num [Finset.sum_range_succ, H0, δ]; done
      | (norm_num [Finset.sum_range_succ, H0, δ]; omega)
  · intro y hy
    have : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | norm_num [Finset.sum_range_succ, H0, δ]; done
      | (norm_num [Finset.sum_range_succ, H0, δ]; omega)
  · intro x y ha
    have hlt : x < 6 ∧ y < 6 := by dsimp only [allowed] at ha; omega
    have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by omega
    have hy : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 := by omega
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        unfold allowed at ha
        first
        | simp [H0] at ha ⊢; done
        | (simp [H0] at ha ⊢; omega)
  · intro k j hk1 hk2 hj
    have hk' : k = 1 ∨ k = 2 := by omega
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hk' with rfl | rfl
    all_goals
      rcases hj' with rfl | rfl | rfl
      all_goals
        first
        | norm_num [Finset.sum_range_succ, leftOut, leftIn, H0, δ]; done
        | (norm_num [Finset.sum_range_succ, leftOut, leftIn, H0, δ]; omega)
  · intro k i hk1 hk2 hi
    have hk : k = 1 := by omega
    subst hk
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi' with rfl | rfl | rfl | rfl
    all_goals
      first
      | norm_num [Finset.sum_range_succ, rightOut, rightIn, H0, δ]; done
      | (norm_num [Finset.sum_range_succ, rightOut, rightIn, H0, δ]; omega)

lemma exists_interior_general {r s N : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (hN : 4 * (r + s) + 2 ≤ N) :
    ∃ H0, isInterior r s N H0 := by
  let Eex := N - 3 * (r + s) - 4
  let H0 : ℕ × ℕ → ℕ := fun p =>
    let x := p.1; let y := p.2
    if x = 0 then
      if y = 0 then 3 * r + 2
      else if y = r + s then N - (3 * r + 2)
      else 0
    else if x ≤ r then
      if y = x then (if x = r then N - (3 * s + 2) else N - (s + 2))
      else if r < y ∧ y ≤ r + s then 1 + (if x = r then 2 else 0) + (if y = r + s then 2 else 0)
      else 0
    else if x ≤ r + s then
      if y + 1 = x then (if x = r + 1 then 3 * s + 2 else N - (r + 2))
      else if y < r then
        1 + (if x = r + 1 then 2 else 0) + (if y = 0 then 2 else 0) +
          (if x = r + 1 ∧ y = 0 then Eex else 0)
      else 0
    else 0
  have hH0_row0 : ∀ y, H0 (0, y) = if y = 0 then 3 * r + 2 else if y = r + s then N - (3 * r + 2) else 0 := by
    intro y; dsimp only [H0]; rw [ite_t rfl]
  have hH0_B1 : ∀ x y, 1 ≤ x → x ≤ r →
      H0 (x, y) = if y = x then (if x = r then N - (3 * s + 2) else N - (s + 2))
        else if r < y ∧ y ≤ r + s then 1 + (if x = r then 2 else 0) + (if y = r + s then 2 else 0)
        else 0 := by
    intro x y hx1 hx2; dsimp only [H0]; rw [ite_f (by omega), ite_t hx2]
  have hH0_B2 : ∀ x y, r + 1 ≤ x → x ≤ r + s →
      H0 (x, y) = if y + 1 = x then (if x = r + 1 then 3 * s + 2 else N - (r + 2))
        else if y < r then
          1 + (if x = r + 1 then 2 else 0) + (if y = 0 then 2 else 0) +
            (if x = r + 1 ∧ y = 0 then Eex else 0)
        else 0 := by
    intro x y hx1 hx2; dsimp only [H0]; rw [ite_f (by omega), ite_f (by omega), ite_t hx2]
  have sum_B1_row : ∀ x, 1 ≤ x → x ≤ r →
      ∑ y ∈ Finset.Icc (r + 1) (r + s), H0 (x, y) = if x = r then 3 * s + 2 else s + 2 := by
    intro x hx1 hx2
    have hM : r + s ∈ Finset.Icc (r + 1) (r + s) := Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩
    rw [← Finset.add_sum_erase _ _ hM]
    have htop : H0 (x, r + s) = if x = r then 5 else 3 := by
      rw [hH0_B1 x (r + s) hx1 hx2]; split_ifs <;> omega
    have hrest : ∑ y ∈ (Finset.Icc (r + 1) (r + s)).erase (r + s), H0 (x, y) =
        (s - 1) * (if x = r then 3 else 1) := by
      have hconst : ∀ y ∈ (Finset.Icc (r + 1) (r + s)).erase (r + s),
          H0 (x, y) = if x = r then 3 else 1 := by
        intro y hy
        have hne := (Finset.mem_erase.mp hy).1
        have hy' := Finset.mem_Icc.mp (Finset.mem_erase.mp hy).2
        rw [hH0_B1 x y hx1 hx2]; split_ifs <;> omega
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem hM,
        Nat.card_Icc, smul_eq_mul]
      have : r + s + 1 - (r + 1) - 1 = s - 1 := by omega
      rw [this]
    rw [htop, hrest]
    split_ifs <;> omega
  have sum_B1_col : ∀ y, r + 1 ≤ y → y ≤ r + s →
      ∑ x ∈ Finset.Icc 1 r, H0 (x, y) = if y = r + s then 3 * r + 2 else r + 2 := by
    intro y hy1 hy2
    have hR : r ∈ Finset.Icc 1 r := Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩
    rw [← Finset.add_sum_erase _ _ hR]
    have htop : H0 (r, y) = if y = r + s then 5 else 3 := by
      rw [hH0_B1 r y (by omega) (le_refl _)]; split_ifs <;> omega
    have hrest : ∑ x ∈ (Finset.Icc 1 r).erase r, H0 (x, y) =
        (r - 1) * (if y = r + s then 3 else 1) := by
      have hconst : ∀ x ∈ (Finset.Icc 1 r).erase r,
          H0 (x, y) = if y = r + s then 3 else 1 := by
        intro x hx
        have hne := (Finset.mem_erase.mp hx).1
        have hx' := Finset.mem_Icc.mp (Finset.mem_erase.mp hx).2
        rw [hH0_B1 x y hx'.1 hx'.2]; split_ifs <;> omega
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem hR,
        Nat.card_Icc, smul_eq_mul]
      have : r + 1 - 1 - 1 = r - 1 := by omega
      rw [this]
    rw [htop, hrest]
    split_ifs <;> omega
  have sum_B2_row : ∀ x, r + 1 ≤ x → x ≤ r + s →
      ∑ y ∈ Finset.range r, H0 (x, y) = if x = r + 1 then N - (3 * s + 2) else r + 2 := by
    intro x hx1 hx2
    have h0 : 0 ∈ Finset.range r := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ h0]
    have htop : H0 (x, 0) = if x = r + 1 then 5 + Eex else 3 := by
      rw [hH0_B2 x 0 hx1 hx2]; split_ifs <;> omega
    have hrest : ∑ y ∈ (Finset.range r).erase 0, H0 (x, y) =
        (r - 1) * (if x = r + 1 then 3 else 1) := by
      have hconst : ∀ y ∈ (Finset.range r).erase 0,
          H0 (x, y) = if x = r + 1 then 3 else 1 := by
        intro y hy
        have hne := (Finset.mem_erase.mp hy).1
        have hy' := Finset.mem_range.mp (Finset.mem_erase.mp hy).2
        rw [hH0_B2 x y hx1 hx2]; split_ifs <;> omega
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem h0,
        Finset.card_range, smul_eq_mul]
    rw [htop, hrest]
    dsimp only [Eex]; split_ifs <;> omega
  have sum_B2_col : ∀ y, y < r →
      ∑ x ∈ Finset.Icc (r + 1) (r + s), H0 (x, y) = if y = 0 then N - (3 * r + 2) else s + 2 := by
    intro y hy
    have hR1 : r + 1 ∈ Finset.Icc (r + 1) (r + s) := Finset.mem_Icc.mpr ⟨le_refl _, by omega⟩
    rw [← Finset.add_sum_erase _ _ hR1]
    have htop : H0 (r + 1, y) = if y = 0 then 5 + Eex else 3 := by
      rw [hH0_B2 (r + 1) y (le_refl _) (by omega)]; split_ifs <;> omega
    have hrest : ∑ x ∈ (Finset.Icc (r + 1) (r + s)).erase (r + 1), H0 (x, y) =
        (s - 1) * (if y = 0 then 3 else 1) := by
      have hconst : ∀ x ∈ (Finset.Icc (r + 1) (r + s)).erase (r + 1),
          H0 (x, y) = if y = 0 then 3 else 1 := by
        intro x hx
        have hne := (Finset.mem_erase.mp hx).1
        have hx' := Finset.mem_Icc.mp (Finset.mem_erase.mp hx).2
        rw [hH0_B2 x y hx'.1 hx'.2]; split_ifs <;> omega
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem hR1,
        Nat.card_Icc, smul_eq_mul]
      have : r + s + 1 - (r + 1) - 1 = s - 1 := by omega
      rw [this]
    rw [htop, hrest]
    dsimp only [Eex]; split_ifs <;> omega
  refine ⟨H0, mk_isInterior (by omega) (by omega) H0 ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro x y hne
    by_cases hx0 : x = 0
    · subst hx0; rw [hH0_row0 y] at hne
      split_ifs at hne <;> ((dsimp only [allowed]; omega))
    · by_cases hxr : x ≤ r
      · rw [hH0_B1 x y (by omega) hxr] at hne
        split_ifs at hne <;> ((dsimp only [allowed]; omega))
      · by_cases hxm : x ≤ r + s
        · rw [hH0_B2 x y (by omega) hxm] at hne
          split_ifs at hne <;> ((dsimp only [allowed]; omega))
        · dsimp only [H0] at hne; rw [ite_f hx0, ite_f hxr, ite_f hxm] at hne; exact False.elim (hne rfl)
  · intro x hx
    by_cases hx0 : x = 0
    · subst hx0
      rw [sum_range_eq_pair (fun y => H0 (0, y)) (by omega : 0 < r + s + 1) (by omega : r + s < r + s + 1)
        (by omega) (fun y _ h1 h2 => by rw [hH0_row0 y]; split_ifs <;> omega)]
      have h1 : H0 (0, 0) = 3 * r + 2 := by rw [hH0_row0 0]; split_ifs <;> omega
      have h2 : H0 (0, r + s) = N - (3 * r + 2) := by rw [hH0_row0 (r + s)]; split_ifs <;> omega
      rw [h1, h2]; omega
    · by_cases hxr : x ≤ r
      · rw [sum_range_eq_singleton_add_Icc (fun y => H0 (x, y)) (a := r + 1) (b := r + s) (c := x)
          (by omega) (by omega) (by omega) (Or.inl (by omega))
          (fun y _ hnot hne => by rw [hH0_B1 x y (by omega) hxr]; split_ifs <;> omega)]
        rw [sum_B1_row x (by omega) hxr]
        by_cases hxEq : x = r
        · have hd : H0 (x, x) = N - (3 * s + 2) := by rw [hH0_B1 x x (by omega) hxr]; split_ifs <;> omega
          rw [ite_t hxEq, hd]; omega
        · have hd : H0 (x, x) = N - (s + 2) := by rw [hH0_B1 x x (by omega) hxr]; split_ifs <;> omega
          rw [ite_f hxEq, hd]; omega
      · rw [sum_range_eq_singleton_add_range (fun y => H0 (x, y)) (r := r) (a := x - 1)
          (by omega) (by omega) (by omega)
          (fun y _ hnot hne => by rw [hH0_B2 x y (by omega) (by omega)]; split_ifs <;> omega)]
        rw [sum_B2_row x (by omega) (by omega)]
        by_cases hxEq : x = r + 1
        · have hs1 : H0 (x, x - 1) = 3 * s + 2 := by rw [hH0_B2 x (x - 1) (by omega) (by omega)]; split_ifs <;> omega
          rw [ite_t hxEq, hs1]; omega
        · have hs1 : H0 (x, x - 1) = N - (r + 2) := by rw [hH0_B2 x (x - 1) (by omega) (by omega)]; split_ifs <;> omega
          rw [ite_f hxEq, hs1]; omega
  · intro y hy
    by_cases hyr : y < r
    · rw [sum_range_eq_singleton_add_Icc (fun x => H0 (x, y)) (a := r + 1) (b := r + s) (c := y)
        (by omega) (by omega) (by omega) (Or.inl (by omega))
        (fun x hxm hnot hne => by
          by_cases hx0 : x = 0
          · subst hx0; rw [hH0_row0 y]; split_ifs <;> omega
          · rw [hH0_B1 x y (by omega) (by omega)]; split_ifs <;> omega)]
      rw [sum_B2_col y hyr]
      by_cases hy0 : y = 0
      · have hd : H0 (y, y) = 3 * r + 2 := by rw [hy0, hH0_row0 0]; split_ifs <;> omega
        rw [ite_t hy0, hd]; omega
      · have hd : H0 (y, y) = N - (s + 2) := by rw [hH0_B1 y y (by omega) (by omega)]; split_ifs <;> omega
        rw [ite_f hy0, hd]; omega
    · by_cases hyEq : y = r
      · subst y
        rw [sum_range_eq_pair (fun x => H0 (x, r)) (by omega : r < r + s + 1) (by omega : r + 1 < r + s + 1)
          (by omega) (fun x hxm h1 h2 => by
            by_cases hx0 : x = 0
            · subst hx0; rw [hH0_row0 r]; split_ifs <;> omega
            · by_cases hxr : x ≤ r
              · rw [hH0_B1 x r (by omega) hxr]; split_ifs <;> omega
              · rw [hH0_B2 x r (by omega) (by omega)]; split_ifs <;> omega)]
        have h1 : H0 (r, r) = N - (3 * s + 2) := by rw [hH0_B1 r r (by omega) (le_refl _)]; split_ifs <;> omega
        have h2 : H0 (r + 1, r) = 3 * s + 2 := by rw [hH0_B2 (r + 1) r (le_refl _) (by omega)]; split_ifs <;> omega
        rw [h1, h2]; omega
      · by_cases hyM : y = r + s
        · subst y
          rw [sum_range_eq_singleton_add_Icc (fun x => H0 (x, r + s)) (a := 1) (b := r) (c := 0)
            (by omega) (by omega) (by omega) (Or.inl (by omega))
            (fun x hxm hnot hne => by rw [hH0_B2 x (r + s) (by omega) (by omega)]; split_ifs <;> omega)]
          rw [sum_B1_col (r + s) (by omega) (le_refl _), ite_t rfl]
          have h0 : H0 (0, r + s) = N - (3 * r + 2) := by rw [hH0_row0 (r + s)]; split_ifs <;> omega
          rw [h0]; omega
        · rw [sum_range_eq_singleton_add_Icc (fun x => H0 (x, y)) (a := 1) (b := r) (c := y + 1)
            (by omega) (by omega) (by omega) (Or.inr (by omega))
            (fun x hxm hnot hne => by
              by_cases hx0 : x = 0
              · subst hx0; rw [hH0_row0 y]; split_ifs <;> omega
              · rw [hH0_B2 x y (by omega) (by omega)]; split_ifs <;> omega)]
          rw [sum_B1_col y (by omega) (by omega), ite_f hyM]
          have hsub : H0 (y + 1, y) = N - (r + 2) := by rw [hH0_B2 (y + 1) y (by omega) (by omega)]; split_ifs <;> omega
          rw [hsub]; omega
  · intro x y ha
    dsimp only [allowed] at ha
    by_cases hx0 : x = 0
    · subst hx0; rw [hH0_row0 y]; split_ifs <;> omega
    · by_cases hxr : x ≤ r
      · rw [hH0_B1 x y (by omega) hxr]; split_ifs <;> omega
      · rw [hH0_B2 x y (by omega) (by omega)]; dsimp only [Eex]; split_ifs <;> omega
  · intro k j hk1 hkr hj
    by_cases hj0 : j = 0
    · subst j
      have hOut : (∑ t ∈ Finset.range k, leftOut r s H0 t 0) = 3 * k := by
        have hterm : ∀ t ∈ Finset.range k, leftOut r s H0 t 0 = 3 := by
          intro t ht; have ht' := Finset.mem_range.mp ht
          dsimp only [leftOut]; rw [ite_f (by omega), hH0_B1 (t + 1) (r + s + 1 - 0 - 1) (by omega) (by omega)]
          split_ifs <;> omega
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
      have hIn : (∑ t ∈ Finset.range k, leftIn r s H0 t 0) = 3 * r + 2 := by
        have h0 : 0 ∈ Finset.range k := Finset.mem_range.mpr hk1
        rw [← Finset.add_sum_erase _ _ h0]
        have hrest : ∑ t ∈ (Finset.range k).erase 0, leftIn r s H0 t 0 = 0 := by
          apply Finset.sum_eq_zero; intro t ht
          dsimp only [leftIn]; rw [ite_t rfl, ite_f (Finset.mem_erase.mp ht).1]
        rw [hrest, add_zero]; dsimp only [leftIn]; rw [ite_t rfl, ite_t rfl, hH0_row0 0]; split_ifs <;> omega
      rw [hOut, hIn]; omega
    · by_cases hjs : j = s
      · subst j
        have hOut : (∑ t ∈ Finset.range k, leftOut r s H0 t s) = 0 := by
          apply Finset.sum_eq_zero; intro t ht; have ht' := Finset.mem_range.mp ht
          dsimp only [leftOut]; rw [ite_t rfl, ite_f (by omega)]
        have hIn : 2 ≤ ∑ t ∈ Finset.range k, leftIn r s H0 t s := by
          have h0 : 0 ∈ Finset.range k := Finset.mem_range.mpr hk1
          have hge : leftIn r s H0 0 s ≤ ∑ t ∈ Finset.range k, leftIn r s H0 t s :=
            Finset.single_le_sum (f := fun t => leftIn r s H0 t s) (fun _ _ => Nat.zero_le _) h0
          have hv : leftIn r s H0 0 s = 5 + Eex := by
            dsimp only [leftIn]; rw [ite_f (by omega), hH0_B2 (r + s + 1 - s) 0 (by omega) (by omega)]
            split_ifs <;> omega
          omega
        omega
      · have hOut : (∑ t ∈ Finset.range k, leftOut r s H0 t j) = k := by
          have hterm : ∀ t ∈ Finset.range k, leftOut r s H0 t j = 1 := by
            intro t ht; have ht' := Finset.mem_range.mp ht
            dsimp only [leftOut]; rw [ite_f hjs, hH0_B1 (t + 1) (r + s + 1 - j - 1) (by omega) (by omega)]
            split_ifs <;> omega
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
        have hIn : (∑ t ∈ Finset.range k, leftIn r s H0 t j) = k + 2 := by
          have h0 : 0 ∈ Finset.range k := Finset.mem_range.mpr hk1
          rw [← Finset.add_sum_erase _ _ h0]
          have htop : leftIn r s H0 0 j = 3 := by
            dsimp only [leftIn]; rw [ite_f hj0, hH0_B2 (r + s + 1 - j) 0 (by omega) (by omega)]
            split_ifs <;> omega
          have hrest : ∑ t ∈ (Finset.range k).erase 0, leftIn r s H0 t j = k - 1 := by
            have hterm : ∀ t ∈ (Finset.range k).erase 0, leftIn r s H0 t j = 1 := by
              intro t ht
              have hne := (Finset.mem_erase.mp ht).1
              have ht' := Finset.mem_range.mp (Finset.mem_erase.mp ht).2
              dsimp only [leftIn]; rw [ite_f hj0, hH0_B2 (r + s + 1 - j) t (by omega) (by omega)]
              split_ifs <;> omega
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem h0,
              Finset.card_range, smul_eq_mul]; omega
          rw [htop, hrest]; omega
        rw [hOut, hIn]
  · intro k i hk1 hks hi
    by_cases hi0 : i = 0
    · subst i
      have hOut : (∑ t ∈ Finset.range k, rightOut r s H0 t 0) = 3 * k := by
        have hterm : ∀ t ∈ Finset.range k, rightOut r s H0 t 0 = 3 := by
          intro t ht; have ht' := Finset.mem_range.mp ht
          dsimp only [rightOut]; rw [ite_f (by omega), hH0_B2 (r + s + 1 - t - 1) 0 (by omega) (by omega)]
          split_ifs <;> omega
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
      have hIn : (∑ t ∈ Finset.range k, rightIn r s H0 t 0) = N - (3 * r + 2) := by
        have h0 : 0 ∈ Finset.range k := Finset.mem_range.mpr hk1
        rw [← Finset.add_sum_erase _ _ h0]
        have hrest : ∑ t ∈ (Finset.range k).erase 0, rightIn r s H0 t 0 = 0 := by
          apply Finset.sum_eq_zero; intro t ht
          dsimp only [rightIn]; rw [ite_t rfl, ite_f (Finset.mem_erase.mp ht).1]
        rw [hrest, add_zero]; dsimp only [rightIn]; rw [ite_t rfl, ite_t rfl, hH0_row0 (r + s + 1 - 1)]
        split_ifs <;> omega
      rw [hOut, hIn]; omega
    · by_cases hir : i = r
      · subst i
        have hOut : (∑ t ∈ Finset.range k, rightOut r s H0 t r) = 0 := by
          apply Finset.sum_eq_zero; intro t ht; have ht' := Finset.mem_range.mp ht
          dsimp only [rightOut]; rw [ite_t rfl, ite_f (by omega)]
        have hIn : 2 ≤ ∑ t ∈ Finset.range k, rightIn r s H0 t r := by
          have h0 : 0 ∈ Finset.range k := Finset.mem_range.mpr hk1
          have hge : rightIn r s H0 0 r ≤ ∑ t ∈ Finset.range k, rightIn r s H0 t r :=
            Finset.single_le_sum (f := fun t => rightIn r s H0 t r) (fun _ _ => Nat.zero_le _) h0
          have hv : rightIn r s H0 0 r = 5 := by
            dsimp only [rightIn]; rw [ite_f (by omega), hH0_B1 r (r + s + 1 - 0 - 1) (by omega) (le_refl _)]
            split_ifs <;> omega
          omega
        omega
      · have hOut : (∑ t ∈ Finset.range k, rightOut r s H0 t i) = k := by
          have hterm : ∀ t ∈ Finset.range k, rightOut r s H0 t i = 1 := by
            intro t ht; have ht' := Finset.mem_range.mp ht
            dsimp only [rightOut]; rw [ite_f hir, hH0_B2 (r + s + 1 - t - 1) i (by omega) (by omega)]
            split_ifs <;> omega
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
        have hIn : (∑ t ∈ Finset.range k, rightIn r s H0 t i) = k + 2 := by
          have h0 : 0 ∈ Finset.range k := Finset.mem_range.mpr hk1
          rw [← Finset.add_sum_erase _ _ h0]
          have htop : rightIn r s H0 0 i = 3 := by
            dsimp only [rightIn]; rw [ite_f hi0, hH0_B1 i (r + s + 1 - 0 - 1) (by omega) (by omega)]
            split_ifs <;> omega
          have hrest : ∑ t ∈ (Finset.range k).erase 0, rightIn r s H0 t i = k - 1 := by
            have hterm : ∀ t ∈ (Finset.range k).erase 0, rightIn r s H0 t i = 1 := by
              intro t ht
              have hne := (Finset.mem_erase.mp ht).1
              have ht' := Finset.mem_range.mp (Finset.mem_erase.mp ht).2
              dsimp only [rightIn]; rw [ite_f hi0, hH0_B1 i (r + s + 1 - t - 1) (by omega) (by omega)]
              split_ifs <;> omega
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem h0,
              Finset.card_range, smul_eq_mul]; omega
          rw [htop, hrest]; omega
        rw [hOut, hIn]

lemma exists_interior_H0 {r s N : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hN : min (2 * (r + s).choose r) (4 * (r + s) + 2) ≤ N) :
    ∃ H0, isInterior r s N H0 := by
  by_cases hr1 : r = 1
  · subst hr1
    have hch : (1 + s).choose 1 = 1 + s := Nat.choose_one_right (1 + s)
    rw [hch] at hN
    exact exists_interior_r1 hs (by omega)
  · by_cases hs1 : s = 1
    · subst hs1
      have hch : (r + 1).choose r = r + 1 := by
        rw [← Nat.choose_symm (by omega : r ≤ r + 1), show r + 1 - r = 1 by omega, Nat.choose_one_right]
      rw [hch] at hN
      exact exists_interior_s1 hr (by omega)
    · by_cases h22 : r = 2 ∧ s = 2
      · rcases h22 with ⟨rfl, rfl⟩
        have hch : (2 + 2).choose 2 = 6 := by decide
        rw [hch] at hN
        exact exists_interior_22 (by omega)
      · by_cases h23 : r = 2 ∧ s = 3
        · rcases h23 with ⟨rfl, rfl⟩
          have hch : (2 + 3).choose 2 = 10 := by decide
          rw [hch] at hN
          exact exists_interior_23 (by omega)
        · by_cases h32 : r = 3 ∧ s = 2
          · rcases h32 with ⟨rfl, rfl⟩
            have hch : (3 + 2).choose 3 = 10 := by decide
            rw [hch] at hN
            exact exists_interior_32 (by omega)
          · have hch := choose_ge_two_mul_add_one (r + s) r s (by omega) (by omega) (by omega) rfl
            exact exists_interior_general (by omega) (by omega) (by omega)

noncomputable def allowedPairs (r s : ℕ) : Finset (Fin (r + s + 1) × Fin (r + s + 1)) := by
  classical
  exact Finset.univ.filter (fun p => allowed r s p.1.val p.2.val)

lemma card_allowedPairs {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    (allowedPairs r s).card = 2 * r * s + r + s + 2 := by
  classical
  let m := r + s + 1
  have hpart : (allowedPairs r s).card =
      ∑ x : Fin m, ((Finset.univ : Finset (Fin m)).filter (fun y => allowed r s x.val y.val)).card := by
    have hbij : (allowedPairs r s) =
        Finset.univ.biUnion (fun x : Fin m =>
          ((Finset.univ : Finset (Fin m)).filter (fun y => allowed r s x.val y.val)).map
            ⟨fun y => (x, y), fun _ _ h => congrArg Prod.snd h⟩) := by
      ext ⟨x, y⟩
      simp only [allowedPairs, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_map]
      constructor
      · intro h
        exact ⟨x, y, h, rfl⟩
      · rintro ⟨a, y', h, hxy⟩
        change (a, y') = (x, y) at hxy
        rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
        exact h
    rw [hbij, Finset.card_biUnion]
    · apply Finset.sum_congr rfl; intro x _; exact Finset.card_map _
    · intro x1 _ x2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_map.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hp2 with ⟨_, _, hEq⟩
      exact hne (congrArg Prod.fst hEq).symm
  rw [hpart]
  have hrowCard : ∀ x : Fin m,
      ((Finset.univ : Finset (Fin m)).filter (fun y => allowed r s x.val y.val)).card =
      if x.val = 0 then 2 else if x.val ≤ r then s + 1 else r + 1 := by
    intro x
    have hval : ((Finset.univ : Finset (Fin m)).filter (fun y => allowed r s x.val y.val)).card =
        ((Finset.range m).filter (fun y => allowed r s x.val y)).card := by
      refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
      · intro y hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr y.isLt, (Finset.mem_filter.mp hy).2⟩
      · intro a _ b _ h; exact Fin.ext h
      · intro y hy
        have hy' := Finset.mem_filter.mp hy
        exact ⟨⟨y, Finset.mem_range.mp hy'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy'.2⟩, rfl⟩
    rw [hval]
    by_cases hx0 : x.val = 0
    · rw [ite_t hx0]
      have hset : (Finset.range m).filter (fun y => allowed r s x.val y) = {0, r + s} := by
        ext y; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
          Finset.mem_singleton]
        unfold allowed; dsimp only [m]; omega
      rw [hset, Finset.card_pair (by omega)]
    · rw [ite_f hx0]
      by_cases hxr : x.val ≤ r
      · rw [ite_t hxr]
        have hset : (Finset.range m).filter (fun y => allowed r s x.val y) =
            {x.val} ∪ Finset.Icc (r + 1) (r + s) := by
          ext y; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union,
            Finset.mem_singleton, Finset.mem_Icc]
          unfold allowed; dsimp only [m]; omega
        have hdisj : Disjoint ({x.val} : Finset ℕ) (Finset.Icc (r + 1) (r + s)) := by
          rw [Finset.disjoint_singleton_left, Finset.mem_Icc]; omega
        rw [hset, Finset.card_union_of_disjoint hdisj, Finset.card_singleton, Nat.card_Icc]; omega
      · rw [ite_f hxr]
        have hset : (Finset.range m).filter (fun y => allowed r s x.val y) =
            {x.val - 1} ∪ Finset.range r := by
          ext y; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union,
            Finset.mem_singleton]
          unfold allowed; dsimp only [m]
          have hxm := x.isLt; omega
        have hdisj : Disjoint ({x.val - 1} : Finset ℕ) (Finset.range r) := by
          rw [Finset.disjoint_singleton_left, Finset.mem_range]; omega
        rw [hset, Finset.card_union_of_disjoint hdisj, Finset.card_singleton, Finset.card_range]; omega
  rw [Finset.sum_congr rfl (fun x _ => hrowCard x)]
  have hfinSum : (∑ x : Fin m, if x.val = 0 then 2 else if x.val ≤ r then s + 1 else r + 1) =
      ∑ x ∈ Finset.range m, if x = 0 then 2 else if x ≤ r then s + 1 else r + 1 := by
    exact Fin.sum_univ_eq_sum_range (fun x => if x = 0 then 2 else if x ≤ r then s + 1 else r + 1) m
  rw [hfinSum]
  have hsplit : Finset.range m = {0} ∪ Finset.Icc 1 r ∪ Finset.Icc (r + 1) (r + s) := by
    ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc, m]; omega
  have hd1 : Disjoint ({0} : Finset ℕ) (Finset.Icc 1 r) := by
    rw [Finset.disjoint_singleton_left, Finset.mem_Icc]; omega
  have hd2 : Disjoint (({0} : Finset ℕ) ∪ Finset.Icc 1 r) (Finset.Icc (r + 1) (r + s)) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have h2' := Finset.mem_Icc.mp h2
    rcases Finset.mem_union.mp h1 with h1a | h1b
    · have := Finset.mem_singleton.mp h1a; omega
    · have := Finset.mem_Icc.mp h1b; omega
  rw [hsplit, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton, ite_t rfl]
  have hs1 : ∑ x ∈ Finset.Icc 1 r, (if x = 0 then 2 else if x ≤ r then s + 1 else r + 1) = r * (s + 1) := by
    have hconst : ∀ x ∈ Finset.Icc 1 r, (if x = 0 then 2 else if x ≤ r then s + 1 else r + 1) = s + 1 := by
      intro x hx; have hx' := Finset.mem_Icc.mp hx; split_ifs <;> omega
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
    have : r + 1 - 1 = r := by omega
    rw [this]
  have hs2 : ∑ x ∈ Finset.Icc (r + 1) (r + s), (if x = 0 then 2 else if x ≤ r then s + 1 else r + 1) = s * (r + 1) := by
    have hconst : ∀ x ∈ Finset.Icc (r + 1) (r + s), (if x = 0 then 2 else if x ≤ r then s + 1 else r + 1) = r + 1 := by
      intro x hx; have hx' := Finset.mem_Icc.mp hx; split_ifs <;> omega
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
    have : r + s + 1 - (r + 1) = s := by omega
    rw [this]
  rw [hs1, hs2]; ring

lemma cycle_perturb_isPoly {r s N : ℕ} (hr : 0 < r) (hs : 0 < s)
    (H0 : ℕ × ℕ → ℕ) (hH0 : isInterior r s N H0)
    (E : Finset (Fin (r + s + 1) × Fin (r + s + 1)))
    (hEsub : E ⊆ allowedPairs r s)
    (hEcard : 2 * (r + s + 1) ≤ E.card) :
    ∃ J : ℕ × ℕ → ℕ, isPoly r s N J ∧ J ≠ H0 ∧
      ∀ x y : ℕ, (∀ (hx : x < r + s + 1) (hy : y < r + s + 1), (⟨x, hx⟩, ⟨y, hy⟩) ∉ E) →
        J (x, y) = H0 (x, y) := by
  classical
  let m := r + s + 1
  obtain ⟨Δ, ⟨e0, he0E, hΔne0⟩, hΔout, hΔvals, hΔrow, hΔcol, hΔrowS, hΔcolS⟩ :=
    exists_bipartite_cycle (by omega : 0 < m) E hEcard
  rcases hH0 with ⟨⟨hHall, hHrow, hHcol, _, _⟩, hHpos, hHL, hHR⟩
  have hnonneg : ∀ x y : Fin m, 0 ≤ (H0 (x.val, y.val) : ℤ) + Δ (x, y) := by
    intro x y
    by_cases he : (x, y) ∈ E
    · have ha : allowed r s x.val y.val := by
        have hm := hEsub he; dsimp only [allowedPairs] at hm; exact (Finset.mem_filter.mp hm).2
      have h1 : 1 ≤ H0 (x.val, y.val) := hHpos x.val y.val ha
      rcases hΔvals (x, y) with h | h | h <;> omega
    · rw [hΔout (x, y) he]; omega
  let J : ℕ × ℕ → ℕ := fun p =>
    if hx : p.1 < m then if hy : p.2 < m then
      Int.toNat ((H0 (p.1, p.2) : ℤ) + Δ (⟨p.1, hx⟩, ⟨p.2, hy⟩))
    else 0 else 0
  have hJval : ∀ (x y : ℕ) (hx : x < m) (hy : y < m),
      (J (x, y) : ℤ) = (H0 (x, y) : ℤ) + Δ (⟨x, hx⟩, ⟨y, hy⟩) := by
    intro x y hx hy
    dsimp only [J]; rw [dite_t hx, dite_t hy]
    exact Int.toNat_of_nonneg (hnonneg ⟨x, hx⟩ ⟨y, hy⟩)
  have hJhall : ∀ x y, J (x, y) ≠ 0 → allowed r s x y := by
    intro x y hne
    by_cases hx : x < m
    · by_cases hy : y < m
      · by_cases he : (⟨x, hx⟩, ⟨y, hy⟩) ∈ E
        · have hm := hEsub he; dsimp only [allowedPairs] at hm; exact (Finset.mem_filter.mp hm).2
        · have hEq : (J (x, y) : ℤ) = (H0 (x, y) : ℤ) := by
            rw [hJval x y hx hy, hΔout _ he, add_zero]
          exact hHall x y (by omega)
      · dsimp only [J] at hne; rw [dite_t hx, dite_f hy] at hne; exact False.elim (hne rfl)
    · dsimp only [J] at hne; rw [dite_f hx] at hne; exact False.elim (hne rfl)
  have hJrow : ∀ x < m, (∑ y ∈ Finset.range m, J (x, y)) = N := by
    intro x hx
    have hZ : (∑ y ∈ Finset.range m, (J (x, y) : ℤ)) = (N : ℤ) := by
      have h1 : ∑ y ∈ Finset.range m, (J (x, y) : ℤ) = ∑ y : Fin m, (J (x, y.val) : ℤ) :=
        (Fin.sum_univ_eq_sum_range (fun y => (J (x, y) : ℤ)) m).symm
      rw [h1]
      have h2 : ∑ y : Fin m, (J (x, y.val) : ℤ) =
          ∑ y : Fin m, ((H0 (x, y.val) : ℤ) + Δ (⟨x, hx⟩, y)) :=
        Finset.sum_congr rfl (fun y _ => hJval x y.val hx y.isLt)
      rw [h2, Finset.sum_add_distrib, hΔrow ⟨x, hx⟩, add_zero,
        Fin.sum_univ_eq_sum_range (fun y => (H0 (x, y) : ℤ)) m]
      exact_mod_cast hHrow x hx
    exact_mod_cast hZ
  have hJcol : ∀ y < m, (∑ x ∈ Finset.range m, J (x, y)) = N := by
    intro y hy
    have hZ : (∑ x ∈ Finset.range m, (J (x, y) : ℤ)) = (N : ℤ) := by
      have h1 : ∑ x ∈ Finset.range m, (J (x, y) : ℤ) = ∑ x : Fin m, (J (x.val, y) : ℤ) :=
        (Fin.sum_univ_eq_sum_range (fun x => (J (x, y) : ℤ)) m).symm
      rw [h1]
      have h2 : ∑ x : Fin m, (J (x.val, y) : ℤ) =
          ∑ x : Fin m, ((H0 (x.val, y) : ℤ) + Δ (x, ⟨y, hy⟩)) :=
        Finset.sum_congr rfl (fun x _ => hJval x.val y x.isLt hy)
      rw [h2, Finset.sum_add_distrib, hΔcol ⟨y, hy⟩, add_zero,
        Fin.sum_univ_eq_sum_range (fun x => (H0 (x, y) : ℤ)) m]
      exact_mod_cast hHcol y hy
    exact_mod_cast hZ
  have hJfull := full_prefix_eq_of_row_col hr hs J hJhall hJrow hJcol
  have hJpoly : isPoly r s N J := by
    refine ⟨hJhall, hJrow, hJcol, ?_, ?_⟩
    · intro k j hk hj
      by_cases hk0 : k = 0
      · subst hk0; simp
      · by_cases hkr : k = r
        · subst k; exact (hJfull.1 j hj).le
        · have hslack := hHL k j (by omega) (by omega) hj
          have hOutBound : (∑ t ∈ Finset.range k, (leftOut r s J t j : ℤ)) ≤
              (∑ t ∈ Finset.range k, (leftOut r s H0 t j : ℤ)) + 1 := by
            by_cases hjs : j = s
            · subst j
              have h1 : ∀ F : ℕ × ℕ → ℕ, ∑ t ∈ Finset.range k, (leftOut r s F t s : ℤ) = 0 := by
                intro F; apply Finset.sum_eq_zero; intro t ht; have ht' := Finset.mem_range.mp ht
                dsimp only [leftOut]; rw [ite_t rfl, ite_f (by omega)]; rfl
              rw [h1 J, h1 H0]; omega
            · let yF : Fin m := ⟨m - j - 1, by omega⟩
              let S : Finset (Fin m) := (Finset.univ : Finset (Fin m)).filter (fun x => 1 ≤ x.val ∧ x.val ≤ k)
              have hdiff : (∑ t ∈ Finset.range k, (leftOut r s J t j : ℤ)) -
                  (∑ t ∈ Finset.range k, (leftOut r s H0 t j : ℤ)) = ∑ x ∈ S, Δ (x, yF) := by
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_bij (fun t ht => (⟨t + 1, by have := Finset.mem_range.mp ht; omega⟩ : Fin m))
                  ?_ ?_ ?_ ?_
                · intro t ht; have := Finset.mem_range.mp ht
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩
                · intro a _ b _ h; exact Nat.succ.inj (congrArg Fin.val h)
                · intro x hx
                  have hx' := (Finset.mem_filter.mp hx).2
                  exact ⟨x.val - 1, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp only; omega)⟩
                · intro t ht
                  have ht' := Finset.mem_range.mp ht
                  dsimp only [leftOut]; rw [ite_f hjs, ite_f hjs]
                  rw [hJval (t + 1) (m - j - 1) (by omega) (by omega)]
                  ring
              have hbd := (hΔcolS yF S).2
              omega
          have hInBound : (∑ t ∈ Finset.range k, (leftIn r s H0 t j : ℤ)) - 1 ≤
              ∑ t ∈ Finset.range k, (leftIn r s J t j : ℤ) := by
            by_cases hj0 : j = 0
            · subst hj0
              have h1 : ∀ F : ℕ × ℕ → ℕ, ∑ t ∈ Finset.range k, (leftIn r s F t 0 : ℤ) = (F (0, 0) : ℤ) := by
                intro F
                have h0 : 0 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
                rw [← Finset.add_sum_erase _ _ h0]
                have hrest : ∑ t ∈ (Finset.range k).erase 0, (leftIn r s F t 0 : ℤ) = 0 := by
                  apply Finset.sum_eq_zero; intro t ht
                  dsimp only [leftIn]; rw [ite_t rfl, ite_f (Finset.mem_erase.mp ht).1]; rfl
                rw [hrest, add_zero]; dsimp only [leftIn]; simp
              rw [h1 J, h1 H0, hJval 0 0 (by omega) (by omega)]
              rcases hΔvals (⟨0, by omega⟩, ⟨0, by omega⟩) with h | h | h <;> omega
            · let xF : Fin m := ⟨m - j, by omega⟩
              let S : Finset (Fin m) := (Finset.univ : Finset (Fin m)).filter (fun y => y.val < k)
              have hdiff : (∑ t ∈ Finset.range k, (leftIn r s J t j : ℤ)) -
                  (∑ t ∈ Finset.range k, (leftIn r s H0 t j : ℤ)) = ∑ y ∈ S, Δ (xF, y) := by
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_bij (fun t ht => (⟨t, by have := Finset.mem_range.mp ht; omega⟩ : Fin m))
                  ?_ ?_ ?_ ?_
                · intro t ht; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ht⟩
                · intro a _ b _ h; exact congrArg Fin.val h
                · intro y hy
                  have hy' := (Finset.mem_filter.mp hy).2
                  exact ⟨y.val, Finset.mem_range.mpr hy', Fin.ext rfl⟩
                · intro t ht
                  have ht' := Finset.mem_range.mp ht
                  dsimp only [leftIn]; rw [ite_f hj0, ite_f hj0]
                  rw [hJval (m - j) t (by omega) (by omega)]
                  ring
              have hbd := (hΔrowS xF S).1
              omega
          have hslackZ : (∑ t ∈ Finset.range k, (leftOut r s H0 t j : ℤ)) + 2 ≤
              ∑ t ∈ Finset.range k, (leftIn r s H0 t j : ℤ) := by exact_mod_cast hslack
          have hgoalZ : (∑ t ∈ Finset.range k, (leftOut r s J t j : ℤ)) ≤
              ∑ t ∈ Finset.range k, (leftIn r s J t j : ℤ) := by omega
          exact_mod_cast hgoalZ
    · intro k i hk hi
      by_cases hk0 : k = 0
      · subst hk0; simp
      · by_cases hks : k = s
        · subst k; exact (hJfull.2 i hi).le
        · have hslack := hHR k i (by omega) (by omega) hi
          have hOutBound : (∑ t ∈ Finset.range k, (rightOut r s J t i : ℤ)) ≤
              (∑ t ∈ Finset.range k, (rightOut r s H0 t i : ℤ)) + 1 := by
            by_cases hir : i = r
            · subst i
              have h1 : ∀ F : ℕ × ℕ → ℕ, ∑ t ∈ Finset.range k, (rightOut r s F t r : ℤ) = 0 := by
                intro F; apply Finset.sum_eq_zero; intro t ht; have ht' := Finset.mem_range.mp ht
                dsimp only [rightOut]; rw [ite_t rfl, ite_f (by omega)]; rfl
              rw [h1 J, h1 H0]; omega
            · let yF : Fin m := ⟨i, by omega⟩
              let S : Finset (Fin m) := (Finset.univ : Finset (Fin m)).filter (fun x => m - k ≤ x.val)
              have hdiff : (∑ t ∈ Finset.range k, (rightOut r s J t i : ℤ)) -
                  (∑ t ∈ Finset.range k, (rightOut r s H0 t i : ℤ)) = ∑ x ∈ S, Δ (x, yF) := by
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_bij (fun t ht => (⟨m - t - 1, by have := Finset.mem_range.mp ht; omega⟩ : Fin m))
                  ?_ ?_ ?_ ?_
                · intro t ht; have := Finset.mem_range.mp ht
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
                · intro a ha b hb h
                  have ha' := Finset.mem_range.mp ha
                  have hb' := Finset.mem_range.mp hb
                  have hval := congrArg Fin.val h; dsimp only at hval; omega
                · intro x hx
                  have hx' := (Finset.mem_filter.mp hx).2
                  have hxm := x.isLt
                  exact ⟨m - 1 - x.val, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp only; omega)⟩
                · intro t ht
                  have ht' := Finset.mem_range.mp ht
                  dsimp only [rightOut]; rw [ite_f hir, ite_f hir]
                  rw [hJval (m - t - 1) i (by omega) (by omega)]
                  ring
              have hbd := (hΔcolS yF S).2
              omega
          have hInBound : (∑ t ∈ Finset.range k, (rightIn r s H0 t i : ℤ)) - 1 ≤
              ∑ t ∈ Finset.range k, (rightIn r s J t i : ℤ) := by
            by_cases hi0 : i = 0
            · subst hi0
              have h1 : ∀ F : ℕ × ℕ → ℕ, ∑ t ∈ Finset.range k, (rightIn r s F t 0 : ℤ) = (F (0, m - 1) : ℤ) := by
                intro F
                have h0 : 0 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
                rw [← Finset.add_sum_erase _ _ h0]
                have hrest : ∑ t ∈ (Finset.range k).erase 0, (rightIn r s F t 0 : ℤ) = 0 := by
                  apply Finset.sum_eq_zero; intro t ht
                  dsimp only [rightIn]; rw [ite_t rfl, ite_f (Finset.mem_erase.mp ht).1]; rfl
                rw [hrest, add_zero]; dsimp only [rightIn, m]; simp
              rw [h1 J, h1 H0, hJval 0 (m - 1) (by omega) (by omega)]
              rcases hΔvals (⟨0, by omega⟩, ⟨m - 1, by omega⟩) with h | h | h <;> omega
            · let xF : Fin m := ⟨i, by omega⟩
              let S : Finset (Fin m) := (Finset.univ : Finset (Fin m)).filter (fun y => m - k ≤ y.val)
              have hdiff : (∑ t ∈ Finset.range k, (rightIn r s J t i : ℤ)) -
                  (∑ t ∈ Finset.range k, (rightIn r s H0 t i : ℤ)) = ∑ y ∈ S, Δ (xF, y) := by
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_bij (fun t ht => (⟨m - t - 1, by have := Finset.mem_range.mp ht; omega⟩ : Fin m))
                  ?_ ?_ ?_ ?_
                · intro t ht; have := Finset.mem_range.mp ht
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
                · intro a ha b hb h
                  have ha' := Finset.mem_range.mp ha
                  have hb' := Finset.mem_range.mp hb
                  have hval := congrArg Fin.val h; dsimp only at hval; omega
                · intro y hy
                  have hy' := (Finset.mem_filter.mp hy).2
                  have hym := y.isLt
                  exact ⟨m - 1 - y.val, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp only; omega)⟩
                · intro t ht
                  have ht' := Finset.mem_range.mp ht
                  dsimp only [rightIn]; rw [ite_f hi0, ite_f hi0]
                  rw [hJval i (m - t - 1) (by omega) (by omega)]
                  ring
              have hbd := (hΔrowS xF S).1
              omega
          have hslackZ : (∑ t ∈ Finset.range k, (rightOut r s H0 t i : ℤ)) + 2 ≤
              ∑ t ∈ Finset.range k, (rightIn r s H0 t i : ℤ) := by exact_mod_cast hslack
          have hgoalZ : (∑ t ∈ Finset.range k, (rightOut r s J t i : ℤ)) ≤
              ∑ t ∈ Finset.range k, (rightIn r s J t i : ℤ) := by omega
          exact_mod_cast hgoalZ
  refine ⟨J, hJpoly, ?_, ?_⟩
  · intro hEq
    have h1 := hJval e0.1.val e0.2.val e0.1.isLt e0.2.isLt
    have heta : (⟨e0.1.val, e0.1.isLt⟩, ⟨e0.2.val, e0.2.isLt⟩) = e0 := Prod.ext (Fin.ext rfl) (Fin.ext rfl)
    rw [heta, hEq] at h1
    exact hΔne0 (by omega)
  · intro x y hnot
    by_cases hx : x < m
    · by_cases hy : y < m
      · have hEqZ : (J (x, y) : ℤ) = (H0 (x, y) : ℤ) := by
          rw [hJval x y hx hy, hΔout _ (hnot hx hy), add_zero]
        exact_mod_cast hEqZ
      · have hJ0 : J (x, y) = 0 := by dsimp only [J]; rw [dite_t hx, dite_f hy]
        have hH0z : H0 (x, y) = 0 := by
          by_contra hne; have ha := hHall x y hne; dsimp only [allowed] at ha; omega
        rw [hJ0, hH0z]
    · have hJ0 : J (x, y) = 0 := by dsimp only [J]; rw [dite_f hx]
      have hH0z : H0 (x, y) = 0 := by
        by_contra hne; have ha := hHall x y hne; dsimp only [allowed] at ha; omega
      rw [hJ0, hH0z]

def runAsk (ask : List ℕ → ℕ × ℕ) (k : ℕ) (H : ℕ × ℕ → ℕ) : List ℕ :=
  (List.range k).foldl (fun history _ => H (ask history) :: history) ([] : List ℕ)

lemma runAsk_zero (ask : List ℕ → ℕ × ℕ) (H : ℕ × ℕ → ℕ) : runAsk ask 0 H = [] := rfl

lemma runAsk_succ (ask : List ℕ → ℕ × ℕ) (k : ℕ) (H : ℕ × ℕ → ℕ) :
    runAsk ask (k + 1) H = H (ask (runAsk ask k H)) :: runAsk ask k H := by
  dsimp only [runAsk]
  rw [List.range_succ, List.foldl_append]
  rfl

lemma runAsk_length (ask : List ℕ → ℕ × ℕ) (k : ℕ) (H : ℕ × ℕ → ℕ) :
    (runAsk ask k H).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [runAsk_succ, List.length_cons, ih]

lemma runAsk_eq_of_eq_on_asked (ask : List ℕ → ℕ × ℕ) (k : ℕ) (H J : ℕ × ℕ → ℕ)
    (heq : ∀ t < k, J (ask (runAsk ask t H)) = H (ask (runAsk ask t H))) :
    runAsk ask k J = runAsk ask k H := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hprev : runAsk ask k J = runAsk ask k H :=
      ih (fun t ht => heq t (Nat.lt_succ_of_lt ht))
    rw [runAsk_succ, runAsk_succ, hprev, heq k (Nat.lt_succ_self k)]

lemma exists_ask_of_querySet (Q : Finset (ℕ × ℕ)) (k : ℕ) (hk : Q.card ≤ k) :
    ∃ ask : List ℕ → ℕ × ℕ,
      ∀ H J : ℕ × ℕ → ℕ, runAsk ask k H = runAsk ask k J → ∀ e ∈ Q, H e = J e := by
  let L := Q.toList
  let ask : List ℕ → ℕ × ℕ := fun hist => L.getD hist.length (0, 0)
  have hrev : ∀ t (H : ℕ × ℕ → ℕ),
      (runAsk ask t H).reverse = (List.range t).map (fun i => H (L.getD i (0, 0))) := by
    intro t H
    induction t with
    | zero => simp [runAsk_zero]
    | succ t ih =>
      rw [runAsk_succ, List.reverse_cons, ih, List.range_succ, List.map_append, List.map_singleton]
      dsimp only [ask]; rw [runAsk_length]
  refine ⟨ask, fun H J hrun e he => ?_⟩
  have heL : e ∈ L := Finset.mem_toList.mpr he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem heL
  have hiK : i < k := lt_of_lt_of_le (by simpa [L] using hi) hk
  have hmapEq : (List.range k).map (fun j => H (L.getD j (0, 0))) =
      (List.range k).map (fun j => J (L.getD j (0, 0))) := by
    rw [← hrev k H, ← hrev k J, hrun]
  have hget := congrArg (fun xs => xs.getD i 0) hmapEq
  have hgetL : ∀ F : ℕ × ℕ → ℕ,
      ((List.range k).map (fun j => F (L.getD j (0, 0)))).getD i 0 = F L[i] := by
    intro F
    rw [List.getD_eq_getElem _ _ (by simp [hiK]), List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ hi]
  rwa [hgetL H, hgetL J] at hget

lemma no_ask_of_lt_d {r s N k : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hN : min (2 * (r + s).choose r) (4 * (r + s) + 2) ≤ N)
    (hk : k < 2 * r * s + 1 - (r + s)) :
    ¬ ∃ ask : List ℕ → ℕ × ℕ,
      ∀ H J, isPoly r s N H → isPoly r s N J → runAsk ask k H = runAsk ask k J → H = J := by
  classical
  rintro ⟨ask, hask⟩
  obtain ⟨H0, hH0⟩ := exists_interior_H0 hr hs hN
  let m := r + s + 1
  let askedN : Finset (ℕ × ℕ) := (Finset.range k).image (fun t => ask (runAsk ask t H0))
  let queried : Finset (Fin m × Fin m) :=
    (allowedPairs r s).filter (fun p => (p.1.val, p.2.val) ∈ askedN)
  have hqCard : queried.card ≤ k := by
    have hle1 : queried.card ≤ askedN.card := by
      refine Finset.card_le_card_of_injOn (fun p => (p.1.val, p.2.val)) ?_ ?_
      · intro p hp; exact (Finset.mem_filter.mp hp).2
      · intro a _ b _ hEq
        exact Prod.ext (Fin.ext (congrArg Prod.fst hEq)) (Fin.ext (congrArg Prod.snd hEq))
    exact le_trans hle1 (le_trans Finset.card_image_le (by simp))
  let E := allowedPairs r s \ queried
  have hEcard : 2 * m ≤ E.card := by
    have hsub : queried ⊆ allowedPairs r s := Finset.filter_subset _ _
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, card_allowedPairs hr hs]
    have h1 : r + s ≤ 2 * r * s := by nlinarith
    omega
  obtain ⟨J, hJpoly, hJne, hJeq⟩ :=
    cycle_perturb_isPoly hr hs H0 hH0 E Finset.sdiff_subset hEcard
  have hrunEq : runAsk ask k J = runAsk ask k H0 := by
    refine runAsk_eq_of_eq_on_asked ask k H0 J (fun t ht => ?_)
    have hmem : ask (runAsk ask t H0) ∈ askedN :=
      Finset.mem_image_of_mem _ (Finset.mem_range.mpr ht)
    exact hJeq _ _ (fun hx hy hmemE => by
      rcases Finset.mem_sdiff.mp hmemE with ⟨hallow, hnotq⟩
      exact hnotq (Finset.mem_filter.mpr ⟨hallow, hmem⟩))
  exact hJne (hask J H0 hJpoly hH0.1 hrunEq)

end PEqualNP.Outside.L_lib_2044

open PEqualNP.Outside.L_lib_2044

theorem PEqualNP.Outside.L_lib_2044 :letI : ∀ p : Prop, Decidable p := Classical.propDecidable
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
  let pool := fun (N : Nat) (H : Nat × Nat → Nat) =>
    ∃ F : Fin N → (Fin n → Fin n), (∀ t, F t ∈ layouts) ∧
      ∀ x y : Nat, H (x,y) = (Finset.univ.filter (fun t : Fin N =>
        ∃ z : Fin n, z.val = 2*x ∧ (F t z).val = 2*y+1)).card
  let d := if r = 0 ∨ s = 0 then 0 else 2*r*s+1-(r+s)
  (∃ Q : Finset (Nat × Nat), Q.card = d ∧
    ∀ (N : Nat) (H J : Nat × Nat → Nat), pool N H → pool N J →
      (∀ e ∈ Q, H e = J e) → H = J) ∧
    ∀ N k : Nat, min (2 * (r+s).choose r) (4*(r+s)+2) ≤ N →
      ((∃ ask : List Nat → Nat × Nat,
        let run := fun H : Nat × Nat → Nat => (List.range k).foldl
          (fun history _ => H (ask history) :: history) ([] : List Nat)
        ∀ H J, pool N H → pool N J → run H = run J → H = J) ↔ d ≤ k)
:= by
  intro r s m n b sites singles starts layouts pool d
  have hbase := fun (N : Nat) (H : Nat × Nat → Nat) => main_2043 r s N H
  constructor
  · by_cases hdeg : r = 0 ∨ s = 0
    · refine ⟨∅, ?_, ?_⟩
      · simp [d, hdeg]
      · intro N H J hH hJ hq
        have hH' := (hbase N H).mp hH
        have hJ' := (hbase N J).mp hJ
        rw [@ite_t (r = 0 ∨ s = 0) (Classical.propDecidable _) _ _ _ hdeg] at hH' hJ'
        funext p
        rcases p with ⟨x, y⟩
        rw [hH' x y, hJ' x y]
    · have hr : 0 < r := Nat.pos_of_ne_zero (fun hr => hdeg (Or.inl hr))
      have hs : 0 < s := Nat.pos_of_ne_zero (fun hs => hdeg (Or.inr hs))
      let Q := querySet r s
      refine ⟨Q, ?_, ?_⟩
      · simpa [Q, d, hdeg] using card_querySet hr hs
      · intro N H J hH hJ hq
        have hH' := (hbase N H).mp hH
        have hJ' := (hbase N J).mp hJ
        rw [@ite_f (r = 0 ∨ s = 0) (Classical.propDecidable _) _ _ _ hdeg] at hH' hJ'
        have hHP : isPoly r s N H := by
          simpa [isPoly, allowed, leftIn, leftOut, rightIn, rightOut, m, ite_classical_eq, sum_range_if_eq_zero] using hH'
        have hJP : isPoly r s N J := by
          simpa [isPoly, allowed, leftIn, leftOut, rightIn, rightOut, m, ite_classical_eq, sum_range_if_eq_zero] using hJ'
        exact eq_of_eq_on_querySet hr hs H J hHP hJP hq
  · intro N k hN
    constructor
    · rintro ⟨ask, hask⟩
      by_cases hdeg : r = 0 ∨ s = 0
      · have hk0 : d = 0 := by simp [d, hdeg]
        rw [hk0]
        exact Nat.zero_le k
      · have hr : 0 < r := Nat.pos_of_ne_zero (fun hr => hdeg (Or.inl hr))
        have hs : 0 < s := Nat.pos_of_ne_zero (fun hs => hdeg (Or.inr hs))
        by_contra hdk
        have hklt : k < 2 * r * s + 1 - (r + s) := by
          simpa [d, hdeg] using (Nat.lt_of_not_ge hdk)
        have hnot := no_ask_of_lt_d hr hs hN hklt
        apply hnot
        refine ⟨ask, ?_⟩
        intro H J hHP hJP hrun
        have hH : pool N H := by
          apply (hbase N H).mpr
          rw [@ite_f (r = 0 ∨ s = 0) (Classical.propDecidable _) _ _ _ hdeg]
          simpa [isPoly, allowed, leftIn, leftOut, rightIn, rightOut, m, ite_classical_eq, sum_range_if_eq_zero] using hHP
        have hJ : pool N J := by
          apply (hbase N J).mpr
          rw [@ite_f (r = 0 ∨ s = 0) (Classical.propDecidable _) _ _ _ hdeg]
          simpa [isPoly, allowed, leftIn, leftOut, rightIn, rightOut, m, ite_classical_eq, sum_range_if_eq_zero] using hJP
        apply hask H J hH hJ
        simpa [runAsk] using hrun
    · intro hdk
      by_cases hdeg : r = 0 ∨ s = 0
      · refine ⟨fun _ => (0, 0), ?_⟩
        intro run H J hH hJ hrun
        have hH' := (hbase N H).mp hH
        have hJ' := (hbase N J).mp hJ
        rw [@ite_t (r = 0 ∨ s = 0) (Classical.propDecidable _) _ _ _ hdeg] at hH' hJ'
        funext p
        rcases p with ⟨x, y⟩
        rw [hH' x y, hJ' x y]
      · have hr : 0 < r := Nat.pos_of_ne_zero (fun hr => hdeg (Or.inl hr))
        have hs : 0 < s := Nat.pos_of_ne_zero (fun hs => hdeg (Or.inr hs))
        let Q := querySet r s
        have hQcard : Q.card = d := by
          simpa [Q, d, hdeg] using card_querySet hr hs
        have hQle : Q.card ≤ k := by rw [hQcard]; exact hdk
        obtain ⟨ask, hask⟩ := exists_ask_of_querySet Q k hQle
        refine ⟨ask, ?_⟩
        intro run H J hH hJ hrun
        have hH' := (hbase N H).mp hH
        have hJ' := (hbase N J).mp hJ
        rw [@ite_f (r = 0 ∨ s = 0) (Classical.propDecidable _) _ _ _ hdeg] at hH' hJ'
        have hHP : isPoly r s N H := by
          simpa [isPoly, allowed, leftIn, leftOut, rightIn, rightOut, m, ite_classical_eq, sum_range_if_eq_zero] using hH'
        have hJP : isPoly r s N J := by
          simpa [isPoly, allowed, leftIn, leftOut, rightIn, rightOut, m, ite_classical_eq, sum_range_if_eq_zero] using hJ'
        have hrun' : runAsk ask k H = runAsk ask k J := by simpa [run, runAsk] using hrun
        have hq : ∀ e ∈ Q, H e = J e := hask H J hrun'
        exact eq_of_eq_on_querySet hr hs H J hHP hJP hq
