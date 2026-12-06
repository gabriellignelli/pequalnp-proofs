import Mathlib

namespace PEqualNP.Outside.L_lib_3017

def endsOf {m : ℕ} (p : {ij : Fin m × Fin m // ij.1 < ij.2}) : Finset (Fin m) :=
  {p.val.1, p.val.2}

def colorClass {m : ℕ} (ban : Fin m → Fin 3) (c : Fin 3) : Finset (Fin m) :=
  Finset.univ.filter (fun z => ban z = c)

lemma fin3_third_of_ne {a b c x : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxa : x ≠ a) (hxb : x ≠ b) : x = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases x <;> simp_all

lemma fin3_pair_exists : ∀ c bu bv : Fin 3, (bu = bv → bu = c) →
    ∃ a b : Fin 3, a ≠ c ∧ b ≠ c ∧ a ≠ b ∧ a ≠ bu ∧ b ≠ bv := by
  decide

lemma fin3_eq_of_ne_two : ∀ c c' x y : Fin 3,
    c' ≠ c → x ≠ y → x ≠ c → y ≠ c → x = c' ∨ y = c' := by
  decide

lemma fin3_other_two (c : Fin 3) :
    ∃ c1 c2 : Fin 3, c1 ≠ c ∧ c2 ≠ c ∧ c1 ≠ c2 ∧ ∀ x : Fin 3, x = c ∨ x = c1 ∨ x = c2 := by
  fin_cases c
  · exact ⟨1, 2, by decide, by decide, by decide, fun x => by fin_cases x <;> simp⟩
  · exact ⟨0, 2, by decide, by decide, by decide, fun x => by fin_cases x <;> simp⟩
  · exact ⟨0, 1, by decide, by decide, by decide, fun x => by fin_cases x <;> simp⟩

lemma sum_colorClass_card {m : ℕ} (ban : Fin m → Fin 3) :
    (colorClass ban 0).card + (colorClass ban 1).card + (colorClass ban 2).card = m := by
  have hpart : (Finset.univ : Finset (Fin m)).card =
      ∑ c : Fin 3, (colorClass ban c).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := ban) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    rfl
  rw [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_three] at hpart
  exact hpart.symm

lemma sum_colorClass_card_perm {m : ℕ} (ban : Fin m → Fin 3) {c0 c1 c2 : Fin 3}
    (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h12 : c1 ≠ c2) :
    (colorClass ban c0).card + (colorClass ban c1).card + (colorClass ban c2).card = m := by
  have h := sum_colorClass_card ban
  fin_cases c0 <;> fin_cases c1 <;> fin_cases c2 <;> simp_all <;> omega

lemma mkK_of_ne {m : ℕ} {x y : Fin m} (hxy : x ≠ y) :
    ∃ e : {ij : Fin m × Fin m // ij.1 < ij.2}, endsOf e = {x, y} := by
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact ⟨⟨(x, y), hlt⟩, rfl⟩
  · exact ⟨⟨(y, x), hgt⟩, Finset.pair_comm y x⟩

lemma fits_iff {m : ℕ} (hm : 6 ≤ m) (ban : Fin m → Fin 3)
    (p : {ij : Fin m × Fin m // ij.1 < ij.2}) :
    (∃ col : Fin m → Fin 3, (∀ z, col z ≠ ban z) ∧
      ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
        (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf p))) ↔
    ∃ c : Fin 3, colorClass ban c ⊆ endsOf p ∧ (ban p.val.1 = ban p.val.2 → ban p.val.1 = c) := by
  let u := p.val.1
  let v := p.val.2
  have huv : u ≠ v := ne_of_lt p.property
  constructor
  · rintro ⟨col, hban, hcol⟩
    have hnot_sub : ¬ (Finset.univ : Finset (Fin m)) ⊆ endsOf p := by
      intro hsub
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ, Fintype.card_fin] at hle
      have hp2 : (endsOf p).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨z0, _, hz0⟩ := Finset.not_subset.mp hnot_sub
    let c := col z0
    have hcol_out : ∀ z : Fin m, z ∉ endsOf p → col z = c := by
      intro z hz
      by_cases hzz : z = z0
      · rw [hzz]
      · obtain ⟨e, he⟩ := mkK_of_ne hzz
        have hdisj : Disjoint (endsOf e) (endsOf p) := by
          rw [he, Finset.disjoint_left]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hz
          · exact hz0
        have heq := (hcol e).mpr hdisj
        have hmem1 : e.val.1 ∈ ({z, z0} : Finset (Fin m)) := by
          rw [← he]; exact Finset.mem_insert_self _ _
        have hmem2 : e.val.2 ∈ ({z, z0} : Finset (Fin m)) := by
          rw [← he]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
        have hne_e : e.val.1 ≠ e.val.2 := ne_of_lt e.property
        rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
        · exact absurd (h1.trans h2.symm) hne_e
        · rw [h1, h2] at heq; exact heq
        · rw [h1, h2] at heq; exact heq.symm
        · exact absurd (h1.trans h2.symm) hne_e
    have hcu : col u ≠ c := by
      have huz : u ≠ z0 := fun hEq => hz0 (hEq ▸ Finset.mem_insert_self u {v})
      obtain ⟨e, he⟩ := mkK_of_ne huz
      have hnd : ¬ Disjoint (endsOf e) (endsOf p) := by
        rw [he, Finset.not_disjoint_iff]
        exact ⟨u, Finset.mem_insert_self u {z0}, Finset.mem_insert_self u {v}⟩
      have hne := (hcol e).not.mpr hnd
      have hmem1 : e.val.1 ∈ ({u, z0} : Finset (Fin m)) := by
        rw [← he]; exact Finset.mem_insert_self _ _
      have hmem2 : e.val.2 ∈ ({u, z0} : Finset (Fin m)) := by
        rw [← he]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
      have hne_e : e.val.1 ≠ e.val.2 := ne_of_lt e.property
      rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hne_e
      · rw [h1, h2] at hne; exact hne
      · rw [h1, h2] at hne; exact Ne.symm hne
      · exact absurd (h1.trans h2.symm) hne_e
    have hcv : col v ≠ c := by
      have hvz : v ≠ z0 := fun hEq => hz0 (hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
      obtain ⟨e, he⟩ := mkK_of_ne hvz
      have hnd : ¬ Disjoint (endsOf e) (endsOf p) := by
        rw [he, Finset.not_disjoint_iff]
        exact ⟨v, Finset.mem_insert_self v {z0}, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩
      have hne := (hcol e).not.mpr hnd
      have hmem1 : e.val.1 ∈ ({v, z0} : Finset (Fin m)) := by
        rw [← he]; exact Finset.mem_insert_self _ _
      have hmem2 : e.val.2 ∈ ({v, z0} : Finset (Fin m)) := by
        rw [← he]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
      have hne_e : e.val.1 ≠ e.val.2 := ne_of_lt e.property
      rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hne_e
      · rw [h1, h2] at hne; exact hne
      · rw [h1, h2] at hne; exact Ne.symm hne
      · exact absurd (h1.trans h2.symm) hne_e
    have hcuv : col u ≠ col v := by
      have hnd : ¬ Disjoint (endsOf p) (endsOf p) := by
        rw [Finset.not_disjoint_iff]
        exact ⟨u, Finset.mem_insert_self u {v}, Finset.mem_insert_self u {v}⟩
      exact (hcol p).not.mpr hnd
    refine ⟨c, ?_, ?_⟩
    · intro z hz
      simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      by_contra hnot
      exact hban z ((hcol_out z hnot).trans hz.symm)
    · intro hbuv
      exact fin3_third_of_ne hcuv hcu hcv (hban u).symm (hbuv ▸ (hban v).symm)
  · rintro ⟨c, hsub, hbuv⟩
    obtain ⟨a, b, hac, hbc, hab, hau, hbv⟩ := fin3_pair_exists c (ban u) (ban v) hbuv
    let col : Fin m → Fin 3 := fun z => if z = u then a else if z = v then b else c
    refine ⟨col, ?_, ?_⟩
    · intro z
      dsimp only [col]
      by_cases hzu : z = u
      · subst hzu; simp [hau]
      · simp only [hzu, ↓reduceIte]
        by_cases hzv : z = v
        · subst hzv; simp [hbv]
        · simp only [hzv, ↓reduceIte]
          intro hcz
          have hmem : z ∈ colorClass ban c := by
            simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]; exact hcz.symm
          have hin := hsub hmem
          simp only [endsOf, Finset.mem_insert, Finset.mem_singleton] at hin
          rcases hin with rfl | rfl
          · exact hzu rfl
          · exact hzv rfl
    · intro e
      have hne_e : e.val.1 ≠ e.val.2 := ne_of_lt e.property
      have hdisj_iff : Disjoint (endsOf e) (endsOf p) ↔
          e.val.1 ≠ u ∧ e.val.1 ≠ v ∧ e.val.2 ≠ u ∧ e.val.2 ≠ v := by
        rw [Finset.disjoint_left]
        simp only [endsOf, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro h
          refine ⟨fun h1 => h (Or.inl rfl) (Or.inl h1),
                  fun h1 => h (Or.inl rfl) (Or.inr h1),
                  fun h2 => h (Or.inr rfl) (Or.inl h2),
                  fun h2 => h (Or.inr rfl) (Or.inr h2)⟩
        · rintro ⟨h1u, h1v, h2u, h2v⟩ x (rfl | rfl) (hx | hx)
          · exact h1u hx
          · exact h1v hx
          · exact h2u hx
          · exact h2v hx
      rw [hdisj_iff]
      dsimp only [col]
      by_cases h1u : e.val.1 = u
      · have h2u : e.val.2 ≠ u := fun h => hne_e (h1u.trans h.symm)
        by_cases h2v : e.val.2 = v
        · simp [h1u, h2v, huv.symm, hab]
        · simp [h1u, h2u, h2v, hac]
      · by_cases h1v : e.val.1 = v
        · have h2v : e.val.2 ≠ v := fun h => hne_e (h1v.trans h.symm)
          by_cases h2u : e.val.2 = u
          · simp [h1v, h2u, huv.symm, hab.symm]
          · simp [h1v, h2u, h2v, huv.symm, hbc]
        · by_cases h2u : e.val.2 = u
          · simp [h1u, h1v, h2u, hac.symm]
          · by_cases h2v : e.val.2 = v
            · simp [h1u, h1v, h2v, huv.symm, hbc.symm]
            · simp [h1u, h1v, h2u, h2v]

lemma main_iff {m : ℕ} (hm : 6 ≤ m) (F : Finset {ij : Fin m × Fin m // ij.1 < ij.2}) :
    (∃ ban : Fin m → Fin 3, ∀ p ∈ F,
      ∃ col : Fin m → Fin 3, (∀ z, col z ≠ ban z) ∧
        ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
          (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf p))) ↔
    (∃ bit : Fin m → Bool, ∀ p ∈ F, bit p.val.1 ≠ bit p.val.2) ∨
    (∃ D : Finset (Fin m), D.card ≤ 2 ∧ ∀ p ∈ F, ¬ Disjoint D (endsOf p)) := by
  constructor
  · rintro ⟨ban, hban⟩
    have hfit : ∀ p ∈ F, ∃ c : Fin 3,
        colorClass ban c ⊆ endsOf p ∧ (ban p.val.1 = ban p.val.2 → ban p.val.1 = c) :=
      fun p hp => (fits_iff hm ban p).mp (hban p hp)
    by_cases hempty : ∃ c : Fin 3, (colorClass ban c).card = 0
    · rcases hempty with ⟨c, hc0⟩
      obtain ⟨c1, c2, hc1c, hc2c, hc12, hall3⟩ := fin3_other_two c
      have hsum := sum_colorClass_card_perm ban hc1c.symm hc2c.symm hc12
      rw [hc0, zero_add] at hsum
      have hno_c : ∀ z : Fin m, ban z ≠ c := by
        intro z hzc
        have hmem : z ∈ colorClass ban c := by
          simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]; exact hzc
        have hpos : 0 < (colorClass ban c).card := Finset.card_pos.mpr ⟨z, hmem⟩
        omega
      by_cases hsmall : ∃ c' : Fin 3, c' ≠ c ∧ 1 ≤ (colorClass ban c').card ∧ (colorClass ban c').card ≤ 2
      · rcases hsmall with ⟨c', hc'ne, hc'1, hc'2⟩
        right
        refine ⟨colorClass ban c', hc'2, fun p hp => ?_⟩
        obtain ⟨cp, hsubp, hbuvp⟩ := hfit p hp
        by_cases hcpc : cp = c
        · have hne_b : ban p.val.1 ≠ ban p.val.2 := fun hEq => hno_c p.val.1 ((hbuvp hEq).trans hcpc)
          have hne_c1 : ban p.val.1 ≠ c := hno_c p.val.1
          have hne_c2 : ban p.val.2 ≠ c := hno_c p.val.2
          have hor : ban p.val.1 = c' ∨ ban p.val.2 = c' :=
            fin3_eq_of_ne_two c c' (ban p.val.1) (ban p.val.2) hc'ne hne_b hne_c1 hne_c2
          rw [Finset.not_disjoint_iff]
          rcases hor with h1 | h2
          · refine ⟨p.val.1, ?_, Finset.mem_insert_self _ _⟩
            simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]; exact h1
          · refine ⟨p.val.2, ?_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
            simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]; exact h2
        · by_cases hcpc' : cp = c'
          · subst hcpc'
            obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (colorClass ban cp).card)
            rw [Finset.not_disjoint_iff]
            exact ⟨x, hx, hsubp hx⟩
          · exfalso
            have hbig : 3 ≤ (colorClass ban cp).card := by
              have hsum_p := sum_colorClass_card_perm ban hc'ne.symm (Ne.symm hcpc) (Ne.symm hcpc')
              rw [hc0, zero_add] at hsum_p
              omega
            have hle := Finset.card_le_card hsubp
            have hp2 : (endsOf p).card ≤ 2 := Finset.card_le_two
            omega
      · left
        refine ⟨fun z => decide (ban z = c1), fun p hp => ?_⟩
        obtain ⟨cp, hsubp, hbuvp⟩ := hfit p hp
        have hcp0 : (colorClass ban cp).card = 0 := by
          have hle := Finset.card_le_card hsubp
          have hp2 : (endsOf p).card ≤ 2 := Finset.card_le_two
          by_contra hpos
          have hge1 : 1 ≤ (colorClass ban cp).card := by omega
          have hcp_ne : cp ≠ c := fun hEq => by rw [hEq, hc0] at hge1; omega
          exact hsmall ⟨cp, hcp_ne, hge1, by omega⟩
        have hno_cp : ban p.val.1 ≠ cp := by
          intro hEq
          have hmem : p.val.1 ∈ colorClass ban cp := by
            simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]; exact hEq
          have := Finset.card_pos.mpr ⟨p.val.1, hmem⟩
          omega
        have hne_b : ban p.val.1 ≠ ban p.val.2 := fun hEq => hno_cp (hbuvp hEq)
        have h1 := hall3 (ban p.val.1)
        have h2 := hall3 (ban p.val.2)
        have h1c := hno_c p.val.1
        have h2c := hno_c p.val.2
        rcases h1 with h1 | h1 | h1
        · exact absurd h1 h1c
        · rcases h2 with h2 | h2 | h2
          · exact absurd h2 h2c
          · exact absurd (h1.trans h2.symm) hne_b
          · simp [h1, h2, hc12.symm]
        · rcases h2 with h2 | h2 | h2
          · exact absurd h2 h2c
          · simp [h1, h2, hc12.symm]
          · exact absurd (h1.trans h2.symm) hne_b
    · push Not at hempty
      have hpos_all : ∀ c : Fin 3, 1 ≤ (colorClass ban c).card := fun c => Nat.pos_of_ne_zero (hempty c)
      let Small : Finset (Fin 3) := Finset.univ.filter (fun c => (colorClass ban c).card ≤ 2)
      have hmem_small : ∀ p ∈ F, ∃ c ∈ Small, colorClass ban c ⊆ endsOf p := by
        intro p hp
        obtain ⟨c, hsub, _⟩ := hfit p hp
        have hle := Finset.card_le_card hsub
        have hp2 : (endsOf p).card ≤ 2 := Finset.card_le_two
        exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, by omega⟩, hsub⟩
      by_cases hcard1 : ∃ c0 ∈ Small, (colorClass ban c0).card = 1
      · rcases hcard1 with ⟨c0, hc0S, hc01⟩
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc01
        obtain ⟨c1, c2, hc10, hc20, hc12, hall3⟩ := fin3_other_two c0
        have hsum := sum_colorClass_card_perm ban hc10.symm hc20.symm hc12
        rw [hc01] at hsum
        have hnot_both : ¬ (c1 ∈ Small ∧ c2 ∈ Small) := by
          rintro ⟨h1, h2⟩
          simp only [Small, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          omega
        right
        by_cases hc1S : c1 ∈ Small
        · have hc2nS : c2 ∉ Small := fun h2 => hnot_both ⟨hc1S, h2⟩
          obtain ⟨b, hb⟩ := Finset.card_pos.mp (hpos_all c1)
          refine ⟨{a, b}, Finset.card_le_two, fun p hp => ?_⟩
          obtain ⟨cp, hcpS, hsubp⟩ := hmem_small p hp
          rw [Finset.not_disjoint_iff]
          rcases hall3 cp with rfl | rfl | rfl
          · exact ⟨a, Finset.mem_insert_self a {b}, hsubp (ha.symm ▸ Finset.mem_singleton_self a)⟩
          · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b), hsubp hb⟩
          · exact absurd hcpS hc2nS
        · by_cases hc2S : c2 ∈ Small
          · obtain ⟨b, hb⟩ := Finset.card_pos.mp (hpos_all c2)
            refine ⟨{a, b}, Finset.card_le_two, fun p hp => ?_⟩
            obtain ⟨cp, hcpS, hsubp⟩ := hmem_small p hp
            rw [Finset.not_disjoint_iff]
            rcases hall3 cp with rfl | rfl | rfl
            · exact ⟨a, Finset.mem_insert_self a {b}, hsubp (ha.symm ▸ Finset.mem_singleton_self a)⟩
            · exact absurd hcpS hc1S
            · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b), hsubp hb⟩
          · refine ⟨{a}, by simp, fun p hp => ?_⟩
            obtain ⟨cp, hcpS, hsubp⟩ := hmem_small p hp
            rw [Finset.not_disjoint_iff]
            rcases hall3 cp with rfl | rfl | rfl
            · exact ⟨a, Finset.mem_singleton_self a, hsubp (ha.symm ▸ Finset.mem_singleton_self a)⟩
            · exact absurd hcpS hc1S
            · exact absurd hcpS hc2S
      · push Not at hcard1
        have hall2 : ∀ c ∈ Small, (colorClass ban c).card = 2 := by
          intro c hc
          have h1 := hpos_all c
          have h2 : (colorClass ban c).card ≤ 2 := (Finset.mem_filter.mp hc).2
          have hne1 := hcard1 c hc
          omega
        left
        let rep : Fin 3 → Fin m := fun c => Classical.choose (Finset.card_pos.mp (hpos_all c))
        have hrep_mem : ∀ c : Fin 3, rep c ∈ colorClass ban c :=
          fun c => Classical.choose_spec (Finset.card_pos.mp (hpos_all c))
        have hrep_ban : ∀ c : Fin 3, ban (rep c) = c := fun c =>
          (Finset.mem_filter.mp (hrep_mem c)).2
        refine ⟨fun z => decide (z = rep (ban z)), fun p hp => ?_⟩
        obtain ⟨cp, hcpS, hsubp⟩ := hmem_small p hp
        have hcard_p : (endsOf p).card = 2 := Finset.card_pair (ne_of_lt p.property)
        have hEq_set : colorClass ban cp = endsOf p :=
          Finset.eq_of_subset_of_card_le hsubp (by rw [hcard_p, hall2 cp hcpS])
        have h1_mem : p.val.1 ∈ colorClass ban cp := hEq_set.symm ▸ Finset.mem_insert_self _ _
        have h2_mem : p.val.2 ∈ colorClass ban cp :=
          hEq_set.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hb1 : ban p.val.1 = cp := (Finset.mem_filter.mp h1_mem).2
        have hb2 : ban p.val.2 = cp := (Finset.mem_filter.mp h2_mem).2
        have hrep_in : rep cp ∈ endsOf p := hEq_set ▸ hrep_mem cp
        simp only [endsOf, Finset.mem_insert, Finset.mem_singleton] at hrep_in
        have hne_p : p.val.1 ≠ p.val.2 := ne_of_lt p.property
        rcases hrep_in with h1 | h2
        · dsimp only; rw [hb1, hb2, h1]; simp [hne_p.symm]
        · dsimp only; rw [hb1, hb2, h2]; simp [hne_p]
  · rintro (⟨bit, hbit⟩ | ⟨D, hDcard, hDhit⟩)
    · let ban : Fin m → Fin 3 := fun z => if bit z then 0 else 1
      refine ⟨ban, fun p hp => (fits_iff hm ban p).mpr ⟨2, ?_, ?_⟩⟩
      · intro z hz
        simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, ban] at hz
        cases hbz : bit z <;> simp [hbz] at hz
      · intro hEq
        exfalso
        have hne := hbit p hp
        dsimp only [ban] at hEq
        cases h1 : bit p.val.1 <;> cases h2 : bit p.val.2 <;> simp_all
    · have hcases : D.card = 0 ∨ D.card = 1 ∨ D.card = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · have hD0 : D = ∅ := Finset.card_eq_zero.mp h0
        refine ⟨fun _ => 0, fun p hp => ?_⟩
        exfalso
        have := hDhit p hp
        rw [hD0] at this
        exact this (Finset.disjoint_empty_left _)
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
        let ban : Fin m → Fin 3 := fun z => if z = a then 0 else 1
        refine ⟨ban, fun p hp => (fits_iff hm ban p).mpr ⟨0, ?_, ?_⟩⟩
        · have ha_in : a ∈ endsOf p := by
            have hnd := hDhit p hp
            rw [Finset.not_disjoint_iff] at hnd
            rcases hnd with ⟨x, hx1, hx2⟩
            rw [Finset.mem_singleton.mp hx1] at hx2
            exact hx2
          intro z hz
          simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, ban] at hz
          by_cases hza : z = a
          · exact hza ▸ ha_in
          · simp [hza] at hz
        · intro hEq
          have ha_in : a ∈ endsOf p := by
            have hnd := hDhit p hp
            rw [Finset.not_disjoint_iff] at hnd
            rcases hnd with ⟨x, hx1, hx2⟩
            rw [Finset.mem_singleton.mp hx1] at hx2
            exact hx2
          simp only [endsOf, Finset.mem_insert, Finset.mem_singleton] at ha_in
          have hne_p : p.val.1 ≠ p.val.2 := ne_of_lt p.property
          dsimp only [ban] at hEq
          rcases ha_in with h1a | h2a
          · have h2ne : p.val.2 ≠ a := fun h => hne_p (h1a.symm.trans h.symm)
            rw [← h1a] at hEq; simp [h2ne] at hEq
          · have h1ne : p.val.1 ≠ a := fun h => hne_p (h.trans h2a)
            rw [← h2a] at hEq; simp [h1ne] at hEq
      · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
        let ban : Fin m → Fin 3 := fun z => if z = a then 0 else if z = b then 1 else 2
        refine ⟨ban, fun p hp => (fits_iff hm ban p).mpr ?_⟩
        have hhit : a ∈ endsOf p ∨ b ∈ endsOf p := by
          have hnd := hDhit p hp
          rw [Finset.not_disjoint_iff] at hnd
          rcases hnd with ⟨x, hx1, hx2⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
          rcases hx1 with rfl | rfl
          · exact Or.inl hx2
          · exact Or.inr hx2
        have hne_p : p.val.1 ≠ p.val.2 := ne_of_lt p.property
        rcases hhit with ha_in | hb_in
        · refine ⟨0, ?_, ?_⟩
          · intro z hz
            simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, ban] at hz
            by_cases hza : z = a
            · exact hza ▸ ha_in
            · by_cases hzb : z = b
              · simp [hzb, hab.symm] at hz
              · simp [hza, hzb] at hz
          · intro hEq
            simp only [endsOf, Finset.mem_insert, Finset.mem_singleton] at ha_in
            dsimp only [ban] at hEq
            rcases ha_in with h1a | h2a
            · have h2ne : p.val.2 ≠ a := fun h => hne_p (h1a.symm.trans h.symm)
              rw [← h1a] at hEq
              by_cases h2b : p.val.2 = b
              · simp [h2b, hab.symm] at hEq
              · simp [h2ne, h2b] at hEq
            · have h1ne : p.val.1 ≠ a := fun h => hne_p (h.trans h2a)
              rw [← h2a] at hEq
              by_cases h1b : p.val.1 = b
              · simp [h1b, hab.symm] at hEq
              · simp [h1ne, h1b] at hEq
        · refine ⟨1, ?_, ?_⟩
          · intro z hz
            simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, ban] at hz
            by_cases hza : z = a
            · simp [hza] at hz
            · by_cases hzb : z = b
              · exact hzb ▸ hb_in
              · simp [hza, hzb] at hz
          · intro hEq
            simp only [endsOf, Finset.mem_insert, Finset.mem_singleton] at hb_in
            dsimp only [ban] at hEq
            rcases hb_in with h1b | h2b
            · have h2ne : p.val.2 ≠ b := fun h => hne_p (h1b.symm.trans h.symm)
              rw [← h1b] at hEq
              by_cases h2a : p.val.2 = a
              · simp [hab.symm, h2a] at hEq
              · simp [hab.symm, h2a, h2ne] at hEq
            · have h1ne : p.val.1 ≠ b := fun h => hne_p (h.trans h2b)
              rw [← h2b] at hEq
              by_cases h1a : p.val.1 = a
              · simp [hab.symm, h1a] at hEq
              · simp [hab.symm, h1a, h1ne] at hEq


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

lemma exists_testBit_ne_lt_two_pow : ∀ k a b : ℕ, a < 2 ^ k → b < 2 ^ k → a ≠ b →
    ∃ r : Fin k, a.testBit r.val ≠ b.testBit r.val := by
  intro k
  induction k with
  | zero =>
      intro a b ha hb hne
      simp at ha hb
      omega
  | succ k ih =>
      intro a b ha hb hne
      by_cases h0 : a.testBit 0 ≠ b.testBit 0
      · exact ⟨⟨0, Nat.succ_pos k⟩, h0⟩
      · push Not at h0
        have hmod : a % 2 = b % 2 := by
          have ha0 := Nat.testBit_zero a
          have hb0 := Nat.testBit_zero b
          rw [ha0, hb0] at h0
          have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
          have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
          rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;> simp_all
        have hdiv_ne : a / 2 ≠ b / 2 := by omega
        have ha_div : a / 2 < 2 ^ k := by rw [Nat.pow_succ] at ha; omega
        have hb_div : b / 2 < 2 ^ k := by rw [Nat.pow_succ] at hb; omega
        obtain ⟨r, hr⟩ := ih (a / 2) (b / 2) ha_div hb_div hdiv_ne
        refine ⟨⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩, ?_⟩
        dsimp only
        rw [Nat.testBit_succ, Nat.testBit_succ]
        exact hr

lemma partition_finset_pairs {α : Type*} [DecidableEq α] :
    ∀ (s : ℕ) (D : Finset α), D.card ≤ 2 * s →
      ∃ P : Fin s → Finset α, (∀ j, (P j).card ≤ 2) ∧ ∀ x ∈ D, ∃ j : Fin s, x ∈ P j := by
  intro s
  induction s with
  | zero =>
      intro D hD
      have hD0 : D = ∅ := Finset.card_eq_zero.mp (by omega)
      refine ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun x hx => ?_⟩
      rw [hD0] at hx; exact absurd hx (Finset.notMem_empty x)
  | succ s ih =>
      intro D hD
      by_cases hle2 : D.card ≤ 2
      · refine ⟨fun j => if j.val = 0 then D else ∅, ?_, ?_⟩
        · intro j
          by_cases h0 : j.val = 0
          · simp [h0, hle2]
          · simp [h0]
        · intro x hx
          exact ⟨⟨0, Nat.succ_pos s⟩, by simp [hx]⟩
      · have hpos1 : 0 < D.card := by omega
        obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos1
        let D1 := D.erase a
        have hpos2 : 0 < D1.card := by rw [Finset.card_erase_of_mem ha]; omega
        obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos2
        let D2 := D1.erase b
        have hD2_card : D2.card ≤ 2 * s := by
          rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega
        obtain ⟨P', hP'card, hP'cov⟩ := ih D2 hD2_card
        refine ⟨fun j => if hlt : j.val < s then P' ⟨j.val, hlt⟩ else {a, b}, ?_, ?_⟩
        · intro j
          dsimp only
          by_cases hlt : j.val < s
          · rw [dite_t hlt]; exact hP'card ⟨j.val, hlt⟩
          · rw [dite_f hlt]; exact Finset.card_le_two
        · intro x hx
          by_cases hxa : x = a
          · refine ⟨⟨s, Nat.lt_succ_self s⟩, ?_⟩
            dsimp only
            have hnot : ¬ (s < s) := Nat.lt_irrefl s
            rw [dite_f hnot, hxa]; exact Finset.mem_insert_self a {b}
          · by_cases hxb : x = b
            · refine ⟨⟨s, Nat.lt_succ_self s⟩, ?_⟩
              dsimp only
              have hnot : ¬ (s < s) := Nat.lt_irrefl s
              rw [dite_f hnot, hxb]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
            · have hx2 : x ∈ D2 := Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
              obtain ⟨j, hj⟩ := hP'cov x hx2
              refine ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, ?_⟩
              dsimp only
              rw [dite_t j.isLt]
              exact hj

lemma main_2980 {m t : ℕ} (hm : 6 ≤ m) (F : Finset {ij : Fin m × Fin m // ij.1 < ij.2}) :
    (∃ ban : Fin t → Fin m → Fin 3, ∀ p ∈ F, ∃ j : Fin t,
      ∃ col : Fin m → Fin 3, (∀ z, col z ≠ ban j z) ∧
        ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
          (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf p))) ↔
    ∃ s ≤ t, ∃ D : Finset (Fin m), D.card ≤ 2 * s ∧
      ∃ code : Fin m → Fin (2 ^ (t - s)), ∀ p ∈ F, Disjoint D (endsOf p) →
        code p.val.1 ≠ code p.val.2 := by
  classical
  constructor
  · rintro ⟨ban, hban⟩
    let fitsB : (Fin m → Fin 3) → {ij : Fin m × Fin m // ij.1 < ij.2} → Prop :=
      fun b p => ∃ col : Fin m → Fin 3, (∀ z, col z ≠ b z) ∧
        ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
          (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf p))
    let Fj : Fin t → Finset {ij : Fin m × Fin m // ij.1 < ij.2} :=
      fun j => F.filter (fun p => fitsB (ban j) p)
    have hsplit : ∀ j : Fin t,
        (∃ bit : Fin m → Bool, ∀ p ∈ Fj j, bit p.val.1 ≠ bit p.val.2) ∨
        (∃ D : Finset (Fin m), D.card ≤ 2 ∧ ∀ p ∈ Fj j, ¬ Disjoint D (endsOf p)) := by
      intro j
      apply (main_iff hm (Fj j)).mp
      refine ⟨ban j, fun p hp => ?_⟩
      exact (Finset.mem_filter.mp hp).2
    let S : Finset (Fin t) := Finset.univ.filter (fun j =>
      ¬ ∃ bit : Fin m → Bool, ∀ p ∈ Fj j, bit p.val.1 ≠ bit p.val.2)
    let R : Finset (Fin t) := Finset.univ \ S
    let s := S.card
    have hs_le : s ≤ t := by
      calc s = S.card := rfl
        _ ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_le_card (Finset.subset_univ S)
        _ = t := by rw [Finset.card_univ, Fintype.card_fin]
    have hR_card : R.card = t - s := by
      have hdisj : Disjoint S R := disjoint_sdiff_self_right
      have hunion : S ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
      have htot := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin] at htot
      omega
    let Dj : Fin t → Finset (Fin m) := fun j =>
      if h : ∃ D : Finset (Fin m), D.card ≤ 2 ∧ ∀ p ∈ Fj j, ¬ Disjoint D (endsOf p) then
        Classical.choose h
      else ∅
    have hDj : ∀ j ∈ S, (Dj j).card ≤ 2 ∧ ∀ p ∈ Fj j, ¬ Disjoint (Dj j) (endsOf p) := by
      intro j hj
      have hnb : ¬ ∃ bit : Fin m → Bool, ∀ p ∈ Fj j, bit p.val.1 ≠ bit p.val.2 :=
        (Finset.mem_filter.mp hj).2
      have hex : ∃ D : Finset (Fin m), D.card ≤ 2 ∧ ∀ p ∈ Fj j, ¬ Disjoint D (endsOf p) :=
        (hsplit j).resolve_left hnb
      dsimp only [Dj]
      rw [dite_t hex]
      exact Classical.choose_spec hex
    let D : Finset (Fin m) := S.biUnion Dj
    have hD_card : D.card ≤ 2 * s := by
      calc D.card ≤ ∑ j ∈ S, (Dj j).card := Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ S, 2 := Finset.sum_le_sum fun j hj => (hDj j hj).1
        _ = 2 * s := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    let bitj : Fin t → Fin m → Bool := fun j =>
      if h : ∃ bit : Fin m → Bool, ∀ p ∈ Fj j, bit p.val.1 ≠ bit p.val.2 then
        Classical.choose h
      else fun _ => false
    have hbitj : ∀ j ∈ R, ∀ p ∈ Fj j, bitj j p.val.1 ≠ bitj j p.val.2 := by
      intro j hj
      have hnotS : j ∉ S := (Finset.mem_sdiff.mp hj).2
      have hex : ∃ bit : Fin m → Bool, ∀ p ∈ Fj j, bit p.val.1 ≠ bit p.val.2 := by
        by_contra hnb
        exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnb⟩)
      dsimp only [bitj]
      rw [dite_t hex]
      exact Classical.choose_spec hex
    let eR : Fin (t - s) ≃ R := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hR_card])).symm
    let ePow : (Fin (t - s) → Bool) ≃ Fin (2 ^ (t - s)) :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin])
    let code : Fin m → Fin (2 ^ (t - s)) := fun z =>
      ePow (fun idx => bitj (eR idx).val z)
    refine ⟨s, hs_le, D, hD_card, code, fun p hp hdisj => ?_⟩
    obtain ⟨j, hj⟩ := hban p hp
    have hpFj : p ∈ Fj j := Finset.mem_filter.mpr ⟨hp, hj⟩
    have hjR : j ∈ R := by
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ j, fun hjS => ?_⟩
      have hnd := (hDj j hjS).2 p hpFj
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨x, hxDj, hxp⟩
      exact Finset.disjoint_left.mp hdisj (Finset.mem_biUnion.mpr ⟨j, hjS, hxDj⟩) hxp
    intro hcodeEq
    have hvecEq : (fun idx => bitj (eR idx).val p.val.1) = (fun idx => bitj (eR idx).val p.val.2) :=
      ePow.injective hcodeEq
    let idx0 : Fin (t - s) := eR.symm ⟨j, hjR⟩
    have hbitEq := congrFun hvecEq idx0
    have heR0 : (eR idx0).val = j := congrArg Subtype.val (Equiv.apply_symm_apply eR ⟨j, hjR⟩)
    rw [heR0] at hbitEq
    exact hbitj j hjR p hpFj hbitEq
  · rintro ⟨s, hs_le, D, hD_card, code, hcode⟩
    obtain ⟨P, hPcard, hPcov⟩ := partition_finset_pairs s D hD_card
    have hban_cov : ∀ j : Fin s, ∃ b : Fin m → Fin 3,
        ∀ p ∈ F.filter (fun p => ¬ Disjoint (P j) (endsOf p)),
          ∃ col : Fin m → Fin 3, (∀ z, col z ≠ b z) ∧
            ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
              (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf p)) := by
      intro j
      apply (main_iff hm _).mpr
      right
      exact ⟨P j, hPcard j, fun p hp => (Finset.mem_filter.mp hp).2⟩
    have hban_bit : ∀ r : Fin (t - s), ∃ b : Fin m → Fin 3,
        ∀ p ∈ F.filter (fun p => (code p.val.1).val.testBit r.val ≠ (code p.val.2).val.testBit r.val),
          ∃ col : Fin m → Fin 3, (∀ z, col z ≠ b z) ∧
            ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
              (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf p)) := by
      intro r
      apply (main_iff hm _).mpr
      left
      exact ⟨fun z => (code z).val.testBit r.val, fun p hp => (Finset.mem_filter.mp hp).2⟩
    let ban : Fin t → Fin m → Fin 3 := fun j =>
      if hlt : j.val < s then Classical.choose (hban_cov ⟨j.val, hlt⟩)
      else Classical.choose (hban_bit ⟨j.val - s, by omega⟩)
    refine ⟨ban, fun p hp => ?_⟩
    by_cases hdisj : Disjoint D (endsOf p)
    · have hne : (code p.val.1).val ≠ (code p.val.2).val :=
        fun h => hcode p hp hdisj (Fin.ext h)
      obtain ⟨r, hr⟩ := exists_testBit_ne_lt_two_pow (t - s)
        (code p.val.1).val (code p.val.2).val (code p.val.1).isLt (code p.val.2).isLt hne
      let j : Fin t := ⟨s + r.val, by omega⟩
      refine ⟨j, ?_⟩
      dsimp only [ban]
      have hnot : ¬ (j.val < s) := by dsimp only [j]; omega
      rw [dite_f hnot]
      have hr' : (code p.val.1).val.testBit (j.val - s) ≠ (code p.val.2).val.testBit (j.val - s) := by
        have hval : j.val - s = r.val := by dsimp only [j]; omega
        rw [hval]; exact hr
      exact Classical.choose_spec (hban_bit ⟨j.val - s, by omega⟩) p (Finset.mem_filter.mpr ⟨hp, hr'⟩)
    · rw [Finset.not_disjoint_iff] at hdisj
      rcases hdisj with ⟨x, hxD, hxp⟩
      obtain ⟨j0, hj0⟩ := hPcov x hxD
      let j : Fin t := ⟨j0.val, by omega⟩
      refine ⟨j, ?_⟩
      dsimp only [ban]
      have hlt : j.val < s := j0.isLt
      rw [dite_t hlt]
      have hjEq : (⟨j.val, hlt⟩ : Fin s) = j0 := Fin.ext rfl
      rw [hjEq]
      have hnd : ¬ Disjoint (P j0) (endsOf p) := Finset.not_disjoint_iff.mpr ⟨x, hj0, hxp⟩
      exact Classical.choose_spec (hban_cov j0) p (Finset.mem_filter.mpr ⟨hp, hnd⟩)

lemma endsOf_inj {m : ℕ} {p q : {ij : Fin m × Fin m // ij.1 < ij.2}}
    (h : endsOf p = endsOf q) : p = q := by
  have hp1 : p.val.1 ∈ endsOf q := h ▸ Finset.mem_insert_self p.val.1 {p.val.2}
  have hp2 : p.val.2 ∈ endsOf q := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p.val.2)
  have h1 : p.val.1 = q.val.1 ∨ p.val.1 = q.val.2 := by
    simpa [endsOf] using hp1
  have h2 : p.val.2 = q.val.1 ∨ p.val.2 = q.val.2 := by
    simpa [endsOf] using hp2
  have hplt : p.val.1.val < p.val.2.val := p.property
  have hqlt : q.val.1.val < q.val.2.val := q.property
  apply Subtype.ext
  apply Prod.ext
  · rcases h1 with h1a | h1b
    · exact h1a
    · rcases h2 with h2a | h2b
      · have : p.val.1.val = q.val.2.val := congrArg Fin.val h1b
        have : p.val.2.val = q.val.1.val := congrArg Fin.val h2a
        omega
      · have : p.val.1.val = q.val.2.val := congrArg Fin.val h1b
        have : p.val.2.val = q.val.2.val := congrArg Fin.val h2b
        omega
  · rcases h2 with h2a | h2b
    · rcases h1 with h1a | h1b
      · have : p.val.1.val = q.val.1.val := congrArg Fin.val h1a
        have : p.val.2.val = q.val.1.val := congrArg Fin.val h2a
        omega
      · have : p.val.1.val = q.val.2.val := congrArg Fin.val h1b
        have : p.val.2.val = q.val.1.val := congrArg Fin.val h2a
        omega
    · exact h2b

def mkPair {m : ℕ} (u v : Fin m) (huv : u ≠ v) : {ij : Fin m × Fin m // ij.1 < ij.2} :=
  if h : u < v then ⟨(u, v), h⟩ else ⟨(v, u), lt_of_le_of_ne (le_of_not_gt h) huv.symm⟩

lemma endsOf_mkPair {m : ℕ} (u v : Fin m) (huv : u ≠ v) :
    endsOf (mkPair u v huv) = {u, v} := by
  dsimp only [mkPair]
  by_cases h : u < v
  · rw [dite_t h]; rfl
  · rw [dite_f h]; exact Finset.pair_comm v u

lemma card_K (m : ℕ) :
    (Finset.univ : Finset {ij : Fin m × Fin m // ij.1 < ij.2}).card = m.choose 2 := by
  have h1 : (Finset.univ : Finset {ij : Fin m × Fin m // ij.1 < ij.2}).card =
      ((Finset.univ : Finset (Fin m)).powersetCard 2).card := by
    refine Finset.card_bij (fun p _ => endsOf p) ?_ ?_ ?_
    · intro p _
      exact Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt p.property)⟩
    · intro p _ q _ h
      exact endsOf_inj h
    · intro S hS
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2
      exact ⟨mkPair x y hxy, Finset.mem_univ _, endsOf_mkPair x y hxy⟩
  rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma covers_Xp_iff {m : ℕ} (hm : 6 ≤ m)
    (p r : {ij : Fin m × Fin m // ij.1 < ij.2}) :
    (∀ e ∈ Finset.univ.filter (fun e : {ij : Fin m × Fin m // ij.1 < ij.2} =>
      ¬ Disjoint (endsOf e) (endsOf p)), ¬ Disjoint (endsOf e) (endsOf r)) ↔ r = p := by
  constructor
  · intro hcov
    by_contra hne
    have hendNe : endsOf p ≠ endsOf r := fun h => hne (endsOf_inj h.symm)
    have hnotSub : ¬ (endsOf p ⊆ endsOf r) := by
      intro hsub
      have hp2 : (endsOf p).card = 2 := Finset.card_pair (ne_of_lt p.property)
      have hr2 : (endsOf r).card = 2 := Finset.card_pair (ne_of_lt r.property)
      exact hendNe (Finset.eq_of_subset_of_card_le hsub (by omega))
    obtain ⟨u, hup, hur⟩ := Finset.not_subset.mp hnotSub
    have hunCard : (endsOf p ∪ endsOf r).card < (Finset.univ : Finset (Fin m)).card := by
      have hp2 : (endsOf p).card = 2 := Finset.card_pair (ne_of_lt p.property)
      have hr2 : (endsOf r).card = 2 := Finset.card_pair (ne_of_lt r.property)
      have hle : (endsOf p ∪ endsOf r).card ≤ (endsOf p).card + (endsOf r).card :=
        Finset.card_union_le _ _
      have hfin : (Finset.univ : Finset (Fin m)).card = m := by simp
      omega
    obtain ⟨w, _, hwNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hunCard
    have huw : u ≠ w := fun h => hwNot (h ▸ Finset.mem_union_left _ hup)
    let e := mkPair u w huw
    have heEnds : endsOf e = {u, w} := endsOf_mkPair u w huw
    have heXp : e ∈ Finset.univ.filter (fun e : {ij : Fin m × Fin m // ij.1 < ij.2} =>
        ¬ Disjoint (endsOf e) (endsOf p)) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩
      exact Finset.not_disjoint_iff.mpr ⟨u, heEnds ▸ Finset.mem_insert_self u {w}, hup⟩
    have hdisjR : Disjoint (endsOf e) (endsOf r) := by
      rw [heEnds, Finset.disjoint_left]
      intro v hv hvr
      rcases Finset.mem_insert.mp hv with rfl | hv2
      · exact hur hvr
      · rw [Finset.mem_singleton.mp hv2] at hvr
        exact hwNot (Finset.mem_union_right _ hvr)
    exact hcov e heXp hdisjR
  · rintro rfl e he
    exact (Finset.mem_filter.mp he).2

lemma two_mul_choose_two_add (x : ℕ) : 2 * x.choose 2 + x = x * x := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    linarith

lemma sum_choose_two_ge_balanced {k : ℕ} (hk : 0 < k) (n : ℕ) (f : Fin k → ℕ)
    (hsum : n ≤ ∑ c : Fin k, f c) :
    (k - n % k) * (n / k).choose 2 + (n % k) * (n / k + 1).choose 2 ≤
      ∑ c : Fin k, (f c).choose 2 := by
  let l := n / k
  let z := n % k
  have hzk : z < k := Nat.mod_lt n hk
  have hn_eq : k * l + z = n := Nat.div_add_mod n k
  have hpoint : ∀ x : ℕ, 2 * (l : ℤ) * (x : ℤ) ≤ 2 * ((x.choose 2 : ℕ) : ℤ) + (l : ℤ) * ((l : ℤ) + 1) := by
    intro x
    have hx := two_mul_choose_two_add x
    have hxZ : (2 * (x.choose 2 : ℕ) : ℤ) + (x : ℤ) = (x : ℤ) * (x : ℤ) := by exact_mod_cast hx
    have hquad : 0 ≤ ((x : ℤ) - (l : ℤ)) * ((x : ℤ) - (l : ℤ) - 1) := by
      by_cases h1 : (x : ℤ) ≤ (l : ℤ)
      · nlinarith
      · have h2 : (l : ℤ) + 1 ≤ (x : ℤ) := by omega
        nlinarith
    nlinarith
  have hsum_ineq :
      ∑ c : Fin k, (2 * (l : ℤ) * (f c : ℤ)) ≤
      ∑ c : Fin k, (2 * (((f c).choose 2 : ℕ) : ℤ) + (l : ℤ) * ((l : ℤ) + 1)) :=
    Finset.sum_le_sum (fun c _ => hpoint (f c))
  have hLHS : ∑ c : Fin k, (2 * (l : ℤ) * (f c : ℤ)) =
      2 * (l : ℤ) * ((∑ c : Fin k, f c : ℕ) : ℤ) := by
    rw [← Finset.mul_sum]
    push_cast
    rfl
  have hRHS : ∑ c : Fin k, (2 * (((f c).choose 2 : ℕ) : ℤ) + (l : ℤ) * ((l : ℤ) + 1)) =
      2 * ((∑ c : Fin k, (f c).choose 2 : ℕ) : ℤ) + (k : ℤ) * ((l : ℤ) * ((l : ℤ) + 1)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp
  rw [hLHS, hRHS] at hsum_ineq
  have hl1 : 2 * ((l.choose 2 : ℕ) : ℤ) + (l : ℤ) = (l : ℤ) * (l : ℤ) := by
    exact_mod_cast two_mul_choose_two_add l
  have hl2 : 2 * (((l + 1).choose 2 : ℕ) : ℤ) + ((l : ℤ) + 1) = ((l : ℤ) + 1) * ((l : ℤ) + 1) := by
    exact_mod_cast two_mul_choose_two_add (l + 1)
  have hkzZ : ((k - z : ℕ) : ℤ) = (k : ℤ) - (z : ℤ) := by omega
  have hsumZ : (n : ℤ) ≤ ((∑ c : Fin k, f c : ℕ) : ℤ) := by exact_mod_cast hsum
  have hnZ : (k : ℤ) * (l : ℤ) + (z : ℤ) = (n : ℤ) := by exact_mod_cast hn_eq
  have hS1 : (k : ℤ) * (l : ℤ) + (z : ℤ) ≤ ((∑ c : Fin k, f c : ℕ) : ℤ) := by linarith
  have h2l : 0 ≤ 2 * (l : ℤ) := by positivity
  have hmul : 2 * (l : ℤ) * ((k : ℤ) * (l : ℤ) + (z : ℤ)) ≤
      2 * (l : ℤ) * ((∑ c : Fin k, f c : ℕ) : ℤ) := by nlinarith
  have hgoalZ :
      ((k - z : ℕ) : ℤ) * ((l.choose 2 : ℕ) : ℤ) + (z : ℤ) * (((l + 1).choose 2 : ℕ) : ℤ) ≤
      ((∑ c : Fin k, (f c).choose 2 : ℕ) : ℤ) := by
    rw [hkzZ]
    nlinarith
  exact_mod_cast hgoalZ

lemma card_mono_pairs_eq {m k : ℕ} (D : Finset (Fin m)) (code : Fin m → Fin k) :
    ((Finset.univ : Finset {ij : Fin m × Fin m // ij.1 < ij.2}).filter
      (fun p => Disjoint D (endsOf p) ∧ code p.val.1 = code p.val.2)).card =
    ∑ c : Fin k, (((Finset.univ : Finset (Fin m)) \ D).filter (fun v => code v = c)).card.choose 2 := by
  let U := (Finset.univ : Finset (Fin m)) \ D
  let mono := (Finset.univ : Finset {ij : Fin m × Fin m // ij.1 < ij.2}).filter
    (fun p => Disjoint D (endsOf p) ∧ code p.val.1 = code p.val.2)
  change mono.card = ∑ c : Fin k, (U.filter (fun v => code v = c)).card.choose 2
  have hpart : mono = (Finset.univ : Finset (Fin k)).biUnion (fun c =>
      mono.filter (fun p => code p.val.1 = c)) := by
    ext p
    simp
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl (fun c _ => ?_)
    have hbij : (mono.filter (fun p => code p.val.1 = c)).card =
        ((U.filter (fun v => code v = c)).powersetCard 2).card := by
      refine Finset.card_bij (fun p _ => endsOf p) ?_ ?_ ?_
      · intro p hp
        have hpM : p ∈ mono := (Finset.mem_filter.mp hp).1
        have hc1 : code p.val.1 = c := (Finset.mem_filter.mp hp).2
        have hdisj : Disjoint D (endsOf p) := (Finset.mem_filter.mp hpM).2.1
        have hc12 : code p.val.1 = code p.val.2 := (Finset.mem_filter.mp hpM).2.2
        refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair (ne_of_lt p.property)⟩
        intro v hv
        have hvNotD : v ∉ D := Finset.disjoint_right.mp hdisj hv
        refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvNotD⟩, ?_⟩
        dsimp only [endsOf] at hv
        rcases Finset.mem_insert.mp hv with rfl | hv2
        · exact hc1
        · rw [Finset.mem_singleton.mp hv2]; exact hc12.symm.trans hc1
      · intro p _ q _ h
        exact endsOf_inj h
      · intro S hS
        have hsub : S ⊆ U.filter (fun v => code v = c) := (Finset.mem_powersetCard.mp hS).1
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2
        let p := mkPair x y hxy
        have hpEnds : endsOf p = {x, y} := endsOf_mkPair x y hxy
        have hx := Finset.mem_filter.mp (hsub (Finset.mem_insert_self x {y}))
        have hy := Finset.mem_filter.mp (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
        have hdisj : Disjoint D (endsOf p) := by
          rw [hpEnds, Finset.disjoint_right]
          intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv2
          · exact (Finset.mem_sdiff.mp hx.1).2
          · rw [Finset.mem_singleton.mp hv2]; exact (Finset.mem_sdiff.mp hy.1).2
        have hc1 : code p.val.1 = c := by
          have hp1 : p.val.1 ∈ ({x, y} : Finset (Fin m)) := hpEnds ▸ Finset.mem_insert_self _ _
          rcases Finset.mem_insert.mp hp1 with h | h
          · rw [h]; exact hx.2
          · rw [Finset.mem_singleton.mp h]; exact hy.2
        have hc2 : code p.val.2 = c := by
          have hp2 : p.val.2 ∈ ({x, y} : Finset (Fin m)) :=
            hpEnds ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          rcases Finset.mem_insert.mp hp2 with h | h
          · rw [h]; exact hx.2
          · rw [Finset.mem_singleton.mp h]; exact hy.2
        refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ p, hdisj, hc1.trans hc2.symm⟩, hc1⟩, hpEnds⟩
    rw [hbij, Finset.card_powersetCard]
  · intro c1 _ c2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)

lemma card_mod_class (n k : ℕ) (hk : 0 < k) (r : Fin k) :
    ((Finset.range n).filter (fun i => i % k = r.val)).card =
      if r.val < n % k then n / k + 1 else n / k := by
  let l := n / k
  let z := n % k
  have hn : k * l + z = n := Nat.div_add_mod n k
  split_ifs with hlt
  · have hbij : ((Finset.range n).filter (fun i => i % k = r.val)).card = (Finset.range (l + 1)).card := by
      refine Finset.card_bij (fun i _ => i / k) ?_ ?_ ?_
      · intro i hi
        have hiN : i < n := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        have hiMod : i % k = r.val := (Finset.mem_filter.mp hi).2
        have hdiv : k * (i / k) + i % k = i := Nat.div_add_mod i k
        refine Finset.mem_range.mpr ?_
        by_contra hge
        have h1 : l + 1 ≤ i / k := by omega
        have h2 : k * (l + 1) ≤ k * (i / k) := Nat.mul_le_mul_left k h1
        have hkl : k * (l + 1) = k * l + k := by ring
        have h3 : z < k := Nat.mod_lt n hk
        omega
      · intro i hi j hj hij
        have hiMod : i % k = r.val := (Finset.mem_filter.mp hi).2
        have hjMod : j % k = r.val := (Finset.mem_filter.mp hj).2
        have hdi : k * (i / k) + i % k = i := Nat.div_add_mod i k
        have hdj : k * (j / k) + j % k = j := Nat.div_add_mod j k
        have hmul : k * (i / k) = k * (j / k) := congrArg (k * ·) hij
        omega
      · intro q hq
        have hql : q ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
        refine ⟨k * q + r.val, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
          · have hmul : k * q ≤ k * l := Nat.mul_le_mul_left k hql
            omega
          · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
        · rw [Nat.mul_add_div hk, Nat.div_eq_of_lt r.isLt, add_zero]
    rw [hbij, Finset.card_range]
  · have hbij : ((Finset.range n).filter (fun i => i % k = r.val)).card = (Finset.range l).card := by
      refine Finset.card_bij (fun i _ => i / k) ?_ ?_ ?_
      · intro i hi
        have hiN : i < n := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        have hiMod : i % k = r.val := (Finset.mem_filter.mp hi).2
        have hdiv : k * (i / k) + i % k = i := Nat.div_add_mod i k
        refine Finset.mem_range.mpr ?_
        by_contra hge
        have h1 : l ≤ i / k := by omega
        have h2 : k * l ≤ k * (i / k) := Nat.mul_le_mul_left k h1
        omega
      · intro i hi j hj hij
        have hiMod : i % k = r.val := (Finset.mem_filter.mp hi).2
        have hjMod : j % k = r.val := (Finset.mem_filter.mp hj).2
        have hdi : k * (i / k) + i % k = i := Nat.div_add_mod i k
        have hdj : k * (j / k) + j % k = j := Nat.div_add_mod j k
        have hmul : k * (i / k) = k * (j / k) := congrArg (k * ·) hij
        omega
      · intro q hq
        have hql : q < l := Finset.mem_range.mp hq
        refine ⟨k * q + r.val, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
          · have hmul : k * (q + 1) ≤ k * l := Nat.mul_le_mul_left k hql
            have hkl : k * (q + 1) = k * q + k := by ring
            have hrlt : r.val < k := r.isLt
            omega
          · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
        · rw [Nat.mul_add_div hk, Nat.div_eq_of_lt r.isLt, add_zero]
    rw [hbij, Finset.card_range]

def actPair {m : ℕ} (σ : Equiv.Perm (Fin m)) (p : {ij : Fin m × Fin m // ij.1 < ij.2}) :
    {ij : Fin m × Fin m // ij.1 < ij.2} :=
  mkPair (σ p.val.1) (σ p.val.2) (fun h => ne_of_lt p.property (σ.injective h))

lemma endsOf_actPair {m : ℕ} (σ : Equiv.Perm (Fin m))
    (p : {ij : Fin m × Fin m // ij.1 < ij.2}) :
    endsOf (actPair σ p) = (endsOf p).image σ := by
  dsimp only [actPair]
  rw [endsOf_mkPair]
  simp [endsOf]

lemma actPair_mul {m : ℕ} (τ σ : Equiv.Perm (Fin m))
    (p : {ij : Fin m × Fin m // ij.1 < ij.2}) :
    actPair (τ * σ) p = actPair τ (actPair σ p) := by
  apply endsOf_inj
  rw [endsOf_actPair, endsOf_actPair, endsOf_actPair, Finset.image_image]
  rfl

lemma actPair_one {m : ℕ} (p : {ij : Fin m × Fin m // ij.1 < ij.2}) :
    actPair (1 : Equiv.Perm (Fin m)) p = p := by
  apply endsOf_inj
  rw [endsOf_actPair]
  simp

lemma exists_perm_actPair {m : ℕ} (p q : {ij : Fin m × Fin m // ij.1 < ij.2}) :
    ∃ τ : Equiv.Perm (Fin m), actPair τ p = q := by
  let τ1 : Equiv.Perm (Fin m) := Equiv.swap p.val.1 q.val.1
  let τ2 : Equiv.Perm (Fin m) := Equiv.swap (τ1 p.val.2) q.val.2
  refine ⟨τ2 * τ1, ?_⟩
  apply endsOf_inj
  rw [endsOf_actPair]
  have h1 : τ2 (τ1 p.val.1) = q.val.1 := by
    have ht1 : τ1 p.val.1 = q.val.1 := Equiv.swap_apply_left _ _
    rw [ht1]
    have hne1 : q.val.1 ≠ τ1 p.val.2 := by
      intro heq
      rw [← ht1] at heq
      exact ne_of_lt p.property (τ1.injective heq)
    have hne2 : q.val.1 ≠ q.val.2 := ne_of_lt q.property
    exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
  have h2 : τ2 (τ1 p.val.2) = q.val.2 := Equiv.swap_apply_left _ _
  simp [endsOf, h1, h2]

lemma fits_comp_perm {m : ℕ} (σ : Equiv.Perm (Fin m)) (b : Fin m → Fin 3)
    (p : {ij : Fin m × Fin m // ij.1 < ij.2})
    (h : ∃ col : Fin m → Fin 3, (∀ z, col z ≠ b z) ∧
      ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
        (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf (actPair σ p)))) :
    ∃ col : Fin m → Fin 3, (∀ z, col z ≠ b (σ z)) ∧
      ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
        (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf p)) := by
  rcases h with ⟨col, hcolBan, hcolEq⟩
  refine ⟨fun z => col (σ z), fun z => hcolBan (σ z), fun e => ?_⟩
  have hswap : col (σ e.val.1) = col (σ e.val.2) ↔
      col (actPair σ e).val.1 = col (actPair σ e).val.2 := by
    dsimp only [actPair, mkPair]
    by_cases hlt : σ e.val.1 < σ e.val.2
    · rw [dite_t hlt]
    · rw [dite_f hlt]; exact eq_comm
  rw [hswap, hcolEq (actPair σ e), endsOf_actPair, endsOf_actPair]
  constructor
  · intro hd
    rw [Finset.disjoint_left] at hd ⊢
    intro v hve hvp
    exact hd (Finset.mem_image_of_mem σ hve) (Finset.mem_image_of_mem σ hvp)
  · intro hd
    rw [Finset.disjoint_left] at hd ⊢
    intro w hwe hwp
    rcases Finset.mem_image.mp hwe with ⟨v1, hv1, rfl⟩
    rcases Finset.mem_image.mp hwp with ⟨v2, hv2, heq⟩
    have hv12 : v2 = v1 := σ.injective heq
    rw [hv12] at hv2
    exact hd hv1 hv2

lemma card_perm_actPair_mem {m : ℕ} (p0 : {ij : Fin m × Fin m // ij.1 < ij.2})
    (F0 : Finset {ij : Fin m × Fin m // ij.1 < ij.2}) :
    (Finset.univ : Finset {ij : Fin m × Fin m // ij.1 < ij.2}).card *
      ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => actPair σ p0 ∈ F0)).card =
    F0.card * (Finset.univ : Finset (Equiv.Perm (Fin m))).card := by
  have hfiber : ∀ q : {ij : Fin m × Fin m // ij.1 < ij.2},
      ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => actPair σ p0 = q)).card =
      ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => actPair σ p0 = p0)).card := by
    intro q
    obtain ⟨τ, hτ⟩ := exists_perm_actPair p0 q
    refine Finset.card_bij (fun σ _ => τ⁻¹ * σ) ?_ ?_ ?_
    · intro σ hσ
      have hq : actPair σ p0 = q := (Finset.mem_filter.mp hσ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [actPair_mul, hq, ← hτ, ← actPair_mul, inv_mul_cancel, actPair_one]
    · intro σ1 _ σ2 _ h
      exact mul_left_cancel h
    · intro σ hσ
      have hp : actPair σ p0 = p0 := (Finset.mem_filter.mp hσ).2
      refine ⟨τ * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [actPair_mul, hp, hτ]
      · simp
  set c0 := ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => actPair σ p0 = p0)).card
  have hsumF0 : ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => actPair σ p0 ∈ F0)).card =
      F0.card * c0 := by
    have hpart : (Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => actPair σ p0 ∈ F0) =
        F0.biUnion (fun q => (Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => actPair σ p0 = q)) := by
      ext σ; simp
    rw [hpart, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (fun q _ => hfiber q)]
      simp [c0]
    · intro q1 _ q2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro σ h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hsumAll : (Finset.univ : Finset (Equiv.Perm (Fin m))).card =
      (Finset.univ : Finset {ij : Fin m × Fin m // ij.1 < ij.2}).card * c0 := by
    have hpart : (Finset.univ : Finset (Equiv.Perm (Fin m))) =
        (Finset.univ : Finset {ij : Fin m × Fin m // ij.1 < ij.2}).biUnion
          (fun q => (Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => actPair σ p0 = q)) := by
      ext σ; simp
    conv_lhs => rw [hpart]
    rw [Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (fun q _ => hfiber q)]
      simp [c0]
    · intro q1 _ q2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro σ h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hsumF0, hsumAll]
  ring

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

def vol (n r g k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (min r k + 1), k.choose j * (n - g) ^ j * g ^ (k - j)

lemma prod_ite_const {d : ℕ} (E : Finset (Fin d)) (a c : ℕ) :
    ∏ b : Fin d, (if b ∈ E then a else c) = a ^ E.card * c ^ (d - E.card) := by
  rw [Finset.prod_ite]
  simp only [Finset.prod_const]
  have h1 : (Finset.univ : Finset (Fin d)).filter (fun b => b ∈ E) = E := by
    ext b; simp
  have h2 : ((Finset.univ : Finset (Fin d)).filter (fun b => b ∉ E)).card = d - E.card := by
    have hdisj : Disjoint ((Finset.univ : Finset (Fin d)).filter (fun b => b ∈ E))
        ((Finset.univ : Finset (Fin d)).filter (fun b => b ∉ E)) := by
      rw [Finset.disjoint_left]
      intro b hb1 hb2
      exact (Finset.mem_filter.mp hb2).2 (Finset.mem_filter.mp hb1).2
    have hun : (Finset.univ : Finset (Fin d)).filter (fun b => b ∈ E) ∪
        (Finset.univ : Finset (Fin d)).filter (fun b => b ∉ E) = Finset.univ := by
      ext b
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Classical.em (b ∈ E)
    have hadd := Finset.card_union_of_disjoint hdisj
    rw [hun, h1, Finset.card_univ, Fintype.card_fin] at hadd
    omega
  rw [h1, h2]

lemma card_miss_le_vol {n d r g : ℕ} (hgn : g ≤ n) (M : Fin d → Finset (Fin n))
    (hM : ∀ b, (M b).card ≤ g) :
    ((Finset.univ : Finset (Fin d → Fin n)).filter (fun x =>
      ((Finset.univ : Finset (Fin d)).filter (fun b => x b ∉ M b)).card ≤ r)).card ≤
    vol n r g d := by
  have hEnlarge : ∀ b : Fin d, ∃ M' : Finset (Fin n), M b ⊆ M' ∧ M'.card = g := by
    intro b
    have hdiff : g - (M b).card ≤ ((Finset.univ : Finset (Fin n)) \ M b).card := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (M b))
      have h2 : (Finset.univ : Finset (Fin n)).card = n := by simp
      have h3 := hM b
      omega
    obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hdiff
    refine ⟨M b ∪ E, Finset.subset_union_left, ?_⟩
    have hdisj : Disjoint (M b) E := by
      rw [Finset.disjoint_left]
      intro v hvM hvE
      exact (Finset.mem_sdiff.mp (hEsub hvE)).2 hvM
    rw [Finset.card_union_of_disjoint hdisj, hEcard]
    have h3 := hM b
    omega
  let M' : Fin d → Finset (Fin n) := fun b => Classical.choose (hEnlarge b)
  have hM'sub : ∀ b, M b ⊆ M' b := fun b => (Classical.choose_spec (hEnlarge b)).1
  have hM'card : ∀ b, (M' b).card = g := fun b => (Classical.choose_spec (hEnlarge b)).2
  let S := (Finset.univ : Finset (Fin d → Fin n)).filter (fun x =>
    ((Finset.univ : Finset (Fin d)).filter (fun b => x b ∉ M b)).card ≤ r)
  let S' := (Finset.univ : Finset (Fin d → Fin n)).filter (fun x =>
    ((Finset.univ : Finset (Fin d)).filter (fun b => x b ∉ M' b)).card ≤ r)
  have hSS' : S ⊆ S' := by
    intro x hx
    have hle := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_trans ?_ hle⟩
    apply Finset.card_le_card
    intro b hb
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, fun hmem => ?_⟩
    exact (Finset.mem_filter.mp hb).2 (hM'sub b hmem)
  have hS'card : S'.card = vol n r g d := by
    have hpart1 : S' = (Finset.range (min r d + 1)).biUnion (fun j =>
        ((Finset.univ : Finset (Fin d)).powersetCard j).biUnion (fun E =>
          S'.filter (fun x => (Finset.univ : Finset (Fin d)).filter (fun b => x b ∉ M' b) = E))) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, Finset.mem_filter]
      constructor
      · intro hx
        have hle : ((Finset.univ : Finset (Fin d)).filter (fun b => x b ∉ M' b)).card ≤ r :=
          (Finset.mem_filter.mp hx).2
        have hld : ((Finset.univ : Finset (Fin d)).filter (fun b => x b ∉ M' b)).card ≤ d := by
          have h1 := Finset.card_le_univ ((Finset.univ : Finset (Fin d)).filter (fun b => x b ∉ M' b))
          simpa using h1
        exact ⟨_, by omega, _, rfl, hx, rfl⟩
      · rintro ⟨_, _, _, _, hx, _⟩
        exact hx
    rw [hpart1, Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.card_biUnion]
      · have hEach : ∀ E ∈ (Finset.univ : Finset (Fin d)).powersetCard j,
            (S'.filter (fun x => (Finset.univ : Finset (Fin d)).filter (fun b => x b ∉ M' b) = E)).card =
            (n - g) ^ j * g ^ (d - j) := by
          intro E hE
          have hEcard : E.card = j := (Finset.mem_powersetCard.mp hE).2
          have hsetEq : S'.filter (fun x => (Finset.univ : Finset (Fin d)).filter (fun b => x b ∉ M' b) = E) =
              Fintype.piFinset (fun b => if b ∈ E then (Finset.univ : Finset (Fin n)) \ M' b else M' b) := by
            ext x
            simp only [Finset.mem_filter, Fintype.mem_piFinset, S', Finset.mem_univ, true_and]
            constructor
            · rintro ⟨_, hEq⟩ b
              by_cases hb : b ∈ E
              · rw [ite_t hb]
                have hbIn : b ∈ (Finset.univ : Finset (Fin d)).filter (fun b => x b ∉ M' b) := hEq.symm ▸ hb
                exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hbIn).2⟩
              · rw [ite_f hb]
                by_contra hnot
                have hbIn : b ∈ (Finset.univ : Finset (Fin d)).filter (fun b => x b ∉ M' b) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ b, hnot⟩
                rw [hEq] at hbIn
                exact hb hbIn
            · intro hpi
              have hEq : (Finset.univ : Finset (Fin d)).filter (fun b => x b ∉ M' b) = E := by
                ext b
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                have hpb := hpi b
                by_cases hb : b ∈ E
                · rw [ite_t hb] at hpb
                  exact ⟨fun _ => hb, fun _ => (Finset.mem_sdiff.mp hpb).2⟩
                · rw [ite_f hb] at hpb
                  exact ⟨fun hnot => False.elim (hnot hpb), fun h => False.elim (hb h)⟩
              refine ⟨?_, hEq⟩
              rw [hEq, hEcard]
              have hlt := Finset.mem_range.mp (by assumption : j ∈ Finset.range (min r d + 1))
              omega
          rw [hsetEq, Fintype.card_piFinset]
          have hcardEach : ∀ b : Fin d,
              (if b ∈ E then (Finset.univ : Finset (Fin n)) \ M' b else M' b).card =
              if b ∈ E then n - g else g := by
            intro b
            by_cases hb : b ∈ E
            · rw [ite_t hb, ite_t hb]
              have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (M' b))
              have h2 : (Finset.univ : Finset (Fin n)).card = n := by simp
              have h3 := hM'card b
              omega
            · rw [ite_f hb, ite_f hb]; exact hM'card b
          rw [Finset.prod_congr rfl (fun b _ => hcardEach b), prod_ite_const, hEcard]
        rw [Finset.sum_congr rfl hEach, Finset.sum_const, Finset.card_powersetCard,
            Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring
      · intro E1 _ E2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
    · intro j1 _ j2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_biUnion.mp hx1 with ⟨E1, hE1, hxE1⟩
      rcases Finset.mem_biUnion.mp hx2 with ⟨E2, hE2, hxE2⟩
      have hEq : E1 = E2 := (Finset.mem_filter.mp hxE1).2.symm.trans (Finset.mem_filter.mp hxE2).2
      have h1 : E1.card = j1 := (Finset.mem_powersetCard.mp hE1).2
      have h2 : E2.card = j2 := (Finset.mem_powersetCard.mp hE2).2
      exact hne (by rw [← h1, hEq, h2])
  exact le_trans (Finset.card_le_card hSS') (le_of_eq hS'card)

def unSuccAbove {d' : ℕ} (b0 b : Fin (d' + 1)) (h : b ≠ b0) : Fin d' :=
  if hlt : b.val < b0.val then
    ⟨b.val, by omega⟩
  else
    ⟨b.val - 1, by
      have hne : b.val ≠ b0.val := fun heq => h (Fin.ext heq)
      have h2 := b.isLt
      omega⟩

lemma succAbove_unSuccAbove {d' : ℕ} (b0 b : Fin (d' + 1)) (h : b ≠ b0) :
    b0.succAbove (unSuccAbove b0 b h) = b := by
  dsimp only [unSuccAbove]
  by_cases hlt : b.val < b0.val
  · rw [dite_t hlt]
    apply Fin.ext
    rw [Fin.succAbove_of_castSucc_lt]
    · rfl
    · change b.val < b0.val; exact hlt
  · rw [dite_f hlt]
    have hne : b.val ≠ b0.val := fun heq => h (Fin.ext heq)
    apply Fin.ext
    rw [Fin.succAbove_of_le_castSucc]
    · simp only [Fin.val_succ]; omega
    · change b0.val ≤ b.val - 1; omega

lemma pascal_step (n r g h B d' q : ℕ) :
    (∑ k ∈ Finset.range (min (d' + 1) q + 1),
      q.choose k * h ^ k * min (n ^ (d' + 1 - k)) (B * vol n r g (d' + 1 - k))) +
    h * (∑ k ∈ Finset.range (min d' q + 1),
      q.choose k * h ^ k * min (n ^ (d' - k)) (B * vol n r g (d' - k))) =
    ∑ k ∈ Finset.range (min (d' + 1) (q + 1) + 1),
      (q + 1).choose k * h ^ k * min (n ^ (d' + 1 - k)) (B * vol n r g (d' + 1 - k)) := by
  let f : ℕ → ℕ := fun k => h ^ k * min (n ^ (d' + 1 - k)) (B * vol n r g (d' + 1 - k))
  have h1 : ∑ k ∈ Finset.range (min (d' + 1) q + 1), q.choose k * f k =
      ∑ k ∈ Finset.range (min (d' + 1) (q + 1) + 1), q.choose k * f k := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro k hk1 hk2
    have hlt1 : k < min (d' + 1) (q + 1) + 1 := Finset.mem_range.mp hk1
    have hnot : ¬ (k < min (d' + 1) q + 1) := fun hc => hk2 (Finset.mem_range.mpr hc)
    have hqk : q < k := by omega
    rw [Nat.choose_eq_zero_of_lt hqk, zero_mul]
  have hminEq : min (d' + 1) (q + 1) = min d' q + 1 := by omega
  have hL : ∑ k ∈ Finset.range (min (d' + 1) q + 1),
      q.choose k * h ^ k * min (n ^ (d' + 1 - k)) (B * vol n r g (d' + 1 - k)) =
      ∑ k ∈ Finset.range (min (d' + 1) (q + 1) + 1), q.choose k * f k := by
    rw [← h1]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    dsimp only [f]; ring
  have hR : h * (∑ k ∈ Finset.range (min d' q + 1),
      q.choose k * h ^ k * min (n ^ (d' - k)) (B * vol n r g (d' - k))) =
      ∑ k ∈ Finset.range (min d' q + 1), q.choose k * f (k + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    dsimp only [f]
    rw [show d' + 1 - (k + 1) = d' - k by omega, pow_succ]
    ring
  rw [hL, hR, hminEq, Finset.sum_range_succ' (fun k => q.choose k * f k),
      Finset.sum_range_succ' (fun k => (q + 1).choose k * h ^ k * min (n ^ (d' + 1 - k)) (B * vol n r g (d' + 1 - k)))]
  have h0 : q.choose 0 * f 0 =
      (q + 1).choose 0 * h ^ 0 * min (n ^ (d' + 1 - 0)) (B * vol n r g (d' + 1 - 0)) := by
    dsimp only [f]; simp
  rw [add_assoc, add_comm (q.choose 0 * f 0), ← add_assoc, ← Finset.sum_add_distrib, h0]
  congr 1
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Nat.choose_succ_succ]
  dsimp only [f]
  ring

def liftAux {n d' q : ℕ}
    (ask : Fin (q + 1) → Finset (Fin (q + 1)) → Finset (Fin (d' + 1) × Finset (Fin n)))
    (b0 : Fin (d' + 1)) (v : Fin n) : ℕ → Finset (Fin q) → Finset (Fin (q + 1))
  | 0, _ => {⟨0, Nat.zero_lt_succ q⟩}
  | k + 1, A' =>
    if hk : k < q then
      let prev := liftAux ask b0 v k A'
      let cur := ask ⟨k + 1, Nat.succ_lt_succ hk⟩ prev
      if (∃ e ∈ cur, e.1 = b0 ∧ v ∈ e.2) ∨ (⟨k, hk⟩ ∈ A' ∧ ∃ e ∈ cur, e.1 ≠ b0) then
        insert ⟨k + 1, Nat.succ_lt_succ hk⟩ prev
      else prev
    else liftAux ask b0 v k A'

lemma liftAux_local {n d' q : ℕ}
    (ask : Fin (q + 1) → Finset (Fin (q + 1)) → Finset (Fin (d' + 1) × Finset (Fin n)))
    (b0 : Fin (d' + 1)) (v : Fin n) :
    ∀ k (A1 A2 : Finset (Fin q)),
      (∀ j : Fin q, j.val < k → (j ∈ A1 ↔ j ∈ A2)) →
      liftAux ask b0 v k A1 = liftAux ask b0 v k A2 := by
  intro k
  induction k with
  | zero => intro _ _ _; rfl
  | succ k ihk =>
    intro A1 A2 hEq
    dsimp only [liftAux]
    by_cases hk : k < q
    · rw [dite_t hk, dite_t hk]
      have hprev : liftAux ask b0 v k A1 = liftAux ask b0 v k A2 :=
        ihk A1 A2 (fun j hj => hEq j (Nat.lt_succ_of_lt hj))
      have hmem : (⟨k, hk⟩ : Fin q) ∈ A1 ↔ (⟨k, hk⟩ : Fin q) ∈ A2 :=
        hEq ⟨k, hk⟩ (Nat.lt_succ_self k)
      simp only [hprev, hmem]
    · rw [dite_f hk, dite_f hk]
      exact ihk A1 A2 (fun j hj => hEq j (Nat.lt_succ_of_lt hj))

lemma main_3016 {n B r g h : ℕ} (hgn : g ≤ n) :
    ∀ q d : ℕ,
    ∀ (ask : Fin q → Finset (Fin q) → Finset (Fin d × Finset (Fin n)))
      (menu : Finset (Fin q) → Fin B → Fin d → Finset (Fin n)),
      (∀ i A, (ask i A).card ≤ 1 ∧ ∀ e ∈ ask i A, e.2.card ≤ h) →
      (∀ A j b, (menu A j b).card ≤ g) →
      ((Finset.univ : Finset (Fin d → Fin n)).filter (fun x =>
        ∃ A : Finset (Fin q),
          (∀ i, i ∈ A ↔ ∃ e ∈ ask i (A.filter (fun j => j < i)), x e.1 ∈ e.2) ∧
          ∃ j : Fin B, ((Finset.univ : Finset (Fin d)).filter (fun b =>
            x b ∉ menu A j b)).card ≤ r)).card ≤
      ∑ k ∈ Finset.range (min d q + 1),
        q.choose k * h ^ k * min (n ^ (d - k)) (B * vol n r g (d - k)) := by
  intro q
  induction q with
  | zero =>
    intro d ask menu _ hmenu
    simp only [Nat.min_zero, zero_add, Finset.range_one, Finset.sum_singleton,
      Nat.choose_self, pow_zero, mul_one, one_mul, Nat.sub_zero]
    let good := (Finset.univ : Finset (Fin d → Fin n)).filter (fun x =>
      ∃ A : Finset (Fin 0),
        (∀ i, i ∈ A ↔ ∃ e ∈ ask i (A.filter (fun j => j < i)), x e.1 ∈ e.2) ∧
        ∃ j : Fin B, ((Finset.univ : Finset (Fin d)).filter (fun b =>
          x b ∉ menu A j b)).card ≤ r)
    change good.card ≤ min (n ^ d) (B * vol n r g d)
    refine le_min ?_ ?_
    · calc good.card ≤ (Finset.univ : Finset (Fin d → Fin n)).card := Finset.card_le_univ _
        _ = n ^ d := by simp
    · have hsub : good ⊆ (Finset.univ : Finset (Fin B)).biUnion (fun j =>
          (Finset.univ : Finset (Fin d → Fin n)).filter (fun x =>
            ((Finset.univ : Finset (Fin d)).filter (fun b => x b ∉ menu ∅ j b)).card ≤ r)) := by
        intro x hx
        rcases (Finset.mem_filter.mp hx).2 with ⟨A, _, j, hj⟩
        have hAempty : A = ∅ := Subsingleton.elim A ∅
        rw [hAempty] at hj
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hj⟩⟩
      calc good.card
          ≤ ∑ j : Fin B, ((Finset.univ : Finset (Fin d → Fin n)).filter (fun x =>
              ((Finset.univ : Finset (Fin d)).filter (fun b => x b ∉ menu ∅ j b)).card ≤ r)).card :=
            le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
        _ ≤ ∑ _j : Fin B, vol n r g d :=
            Finset.sum_le_sum (fun j _ => card_miss_le_vol hgn (menu ∅ j) (fun b => hmenu ∅ j b))
        _ = B * vol n r g d := by simp
  | succ q ih =>
    intro d ask menu hask hmenu
    let good := (Finset.univ : Finset (Fin d → Fin n)).filter (fun x =>
      ∃ A : Finset (Fin (q + 1)),
        (∀ i, i ∈ A ↔ ∃ e ∈ ask i (A.filter (fun j => j < i)), x e.1 ∈ e.2) ∧
        ∃ j : Fin B, ((Finset.univ : Finset (Fin d)).filter (fun b =>
          x b ∉ menu A j b)).card ≤ r)
    change good.card ≤ ∑ k ∈ Finset.range (min d (q + 1) + 1),
      (q + 1).choose k * h ^ k * min (n ^ (d - k)) (B * vol n r g (d - k))
    let ask0 := ask ⟨0, Nat.zero_lt_succ q⟩ ∅
    let askNO : Fin q → Finset (Fin q) → Finset (Fin d × Finset (Fin n)) :=
      fun i A' => ask i.succ (A'.image Fin.succ)
    let menuNO : Finset (Fin q) → Fin B → Fin d → Finset (Fin n) :=
      fun A' => menu (A'.image Fin.succ)
    have haskNO : ∀ i A', (askNO i A').card ≤ 1 ∧ ∀ e ∈ askNO i A', e.2.card ≤ h :=
      fun i A' => hask i.succ (A'.image Fin.succ)
    have hmenuNO : ∀ A' j b, (menuNO A' j b).card ≤ g :=
      fun A' j b => hmenu (A'.image Fin.succ) j b
    let goodNO := (Finset.univ : Finset (Fin d → Fin n)).filter (fun x =>
      ∃ A' : Finset (Fin q),
        (∀ i, i ∈ A' ↔ ∃ e ∈ askNO i (A'.filter (fun j => j < i)), x e.1 ∈ e.2) ∧
        ∃ j : Fin B, ((Finset.univ : Finset (Fin d)).filter (fun b =>
          x b ∉ menuNO A' j b)).card ≤ r)
    have hNObound : goodNO.card ≤ ∑ k ∈ Finset.range (min d q + 1),
        q.choose k * h ^ k * min (n ^ (d - k)) (B * vol n r g (d - k)) :=
      ih d askNO menuNO haskNO hmenuNO
    have hMemNO : ∀ x, (∃ A : Finset (Fin (q + 1)),
        ⟨0, Nat.zero_lt_succ q⟩ ∉ A ∧
        (∀ i, i ∈ A ↔ ∃ e ∈ ask i (A.filter (fun j => j < i)), x e.1 ∈ e.2) ∧
        ∃ j : Fin B, ((Finset.univ : Finset (Fin d)).filter (fun b =>
          x b ∉ menu A j b)).card ≤ r) → x ∈ goodNO := by
      rintro x ⟨A, h0not, hA, j, hj⟩
      let A' : Finset (Fin q) := Finset.univ.filter (fun i : Fin q => i.succ ∈ A)
      have hAimg : A'.image Fin.succ = A := by
        ext u
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, A']
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hu
          cases u using Fin.cases with
          | zero => exact False.elim (h0not hu)
          | succ i => exact ⟨i, hu, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, A', ?_, j, ?_⟩
      · intro i
        have hfiltEq : (A'.filter (fun k => k < i)).image Fin.succ = A.filter (fun u => u < i.succ) := by
          ext u
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, A']
          constructor
          · rintro ⟨k, ⟨hkA, hki⟩, rfl⟩
            exact ⟨hkA, Fin.succ_lt_succ_iff.mpr hki⟩
          · rintro ⟨huA, hult⟩
            cases u using Fin.cases with
            | zero => exact False.elim (h0not huA)
            | succ k => exact ⟨k, ⟨huA, Fin.succ_lt_succ_iff.mp hult⟩, rfl⟩
        dsimp only [askNO]
        rw [hfiltEq]
        have h1 : i ∈ A' ↔ i.succ ∈ A := by simp [A']
        rw [h1]
        exact hA i.succ
      · simp only [menuNO, hAimg]; exact hj
    by_cases hEmpty : ask0 = ∅
    · have hSubNO : good ⊆ goodNO := by
        intro x hx
        rcases (Finset.mem_filter.mp hx).2 with ⟨A, hA, j, hj⟩
        have h0not : ⟨0, Nat.zero_lt_succ q⟩ ∉ A := by
          intro h0in
          obtain ⟨e, he, _⟩ := (hA ⟨0, Nat.zero_lt_succ q⟩).mp h0in
          have hfilt0 : A.filter (fun k => k < ⟨0, Nat.zero_lt_succ q⟩) = ∅ := by
            ext k; simp
          rw [hfilt0] at he
          change e ∈ ask0 at he
          rw [hEmpty] at he
          exact Finset.notMem_empty e he
        exact hMemNO x ⟨A, h0not, hA, j, hj⟩
      have hMono : ∑ k ∈ Finset.range (min d q + 1),
            q.choose k * h ^ k * min (n ^ (d - k)) (B * vol n r g (d - k)) ≤
          ∑ k ∈ Finset.range (min d (q + 1) + 1),
            (q + 1).choose k * h ^ k * min (n ^ (d - k)) (B * vol n r g (d - k)) := by
        calc ∑ k ∈ Finset.range (min d q + 1),
              q.choose k * h ^ k * min (n ^ (d - k)) (B * vol n r g (d - k))
            ≤ ∑ k ∈ Finset.range (min d q + 1),
              (q + 1).choose k * h ^ k * min (n ^ (d - k)) (B * vol n r g (d - k)) := by
              refine Finset.sum_le_sum (fun k _ => ?_)
              have hch : q.choose k ≤ (q + 1).choose k := Nat.choose_le_succ q k
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hch)
          _ ≤ ∑ k ∈ Finset.range (min d (q + 1) + 1),
              (q + 1).choose k * h ^ k * min (n ^ (d - k)) (B * vol n r g (d - k)) :=
              Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.add_le_add_right (min_le_min_left d (Nat.le_succ q)) 1))
      exact le_trans (Finset.card_le_card hSubNO) (le_trans hNObound hMono)
    · obtain ⟨e0, he0⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
      have hAsk0Eq : ask0 = {e0} := by
        have hle1 : ask0.card ≤ 1 := (hask ⟨0, Nat.zero_lt_succ q⟩ ∅).1
        have hge1 : 1 ≤ ask0.card := Finset.one_le_card.mpr ⟨e0, he0⟩
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (le_antisymm hle1 hge1)
        have : e0 = a := Finset.mem_singleton.mp (ha ▸ he0)
        rw [ha, this]
      have hS0card : e0.2.card ≤ h := (hask ⟨0, Nat.zero_lt_succ q⟩ ∅).2 e0 he0
      let b0 : Fin d := e0.1
      cases d with
      | zero => exact Fin.elim0 b0
      | succ d' =>
        let goodY := good.filter (fun x => x b0 ∈ e0.2)
        let goodN := good.filter (fun x => x b0 ∉ e0.2)
        have hSplit : good.card = goodN.card + goodY.card := by
          have hdisj : Disjoint goodN goodY := by
            rw [Finset.disjoint_left]
            intro x h1 h2
            exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
          have hun : goodN ∪ goodY = good := by
            ext x
            simp only [Finset.mem_union, Finset.mem_filter, goodN, goodY]
            by_cases hmem : x b0 ∈ e0.2 <;> simp [hmem]
          rw [← Finset.card_union_of_disjoint hdisj, hun]
        have hgoodNsub : goodN ⊆ goodNO := by
          intro x hx
          have hxGood : x ∈ good := (Finset.mem_filter.mp hx).1
          have hxNotS0 : x b0 ∉ e0.2 := (Finset.mem_filter.mp hx).2
          rcases (Finset.mem_filter.mp hxGood).2 with ⟨A, hA, j, hj⟩
          have h0not : ⟨0, Nat.zero_lt_succ q⟩ ∉ A := by
            intro h0in
            obtain ⟨e, he, hxe⟩ := (hA ⟨0, Nat.zero_lt_succ q⟩).mp h0in
            have hfilt0 : A.filter (fun k => k < ⟨0, Nat.zero_lt_succ q⟩) = ∅ := by
              ext k; simp
            rw [hfilt0] at he
            change e ∈ ask0 at he
            rw [hAsk0Eq, Finset.mem_singleton] at he
            rw [he] at hxe
            exact hxNotS0 hxe
          exact hMemNO x ⟨A, h0not, hA, j, hj⟩
        have hNbound : goodN.card ≤ ∑ k ∈ Finset.range (min (d' + 1) q + 1),
            q.choose k * h ^ k * min (n ^ (d' + 1 - k)) (B * vol n r g (d' + 1 - k)) :=
          le_trans (Finset.card_le_card hgoodNsub) hNObound
        have hYeach : ∀ v ∈ e0.2,
            (goodY.filter (fun x => x b0 = v)).card ≤
            ∑ k ∈ Finset.range (min d' q + 1),
              q.choose k * h ^ k * min (n ^ (d' - k)) (B * vol n r g (d' - k)) := by
          intro v hvS0
          let askY : Fin q → Finset (Fin q) → Finset (Fin d' × Finset (Fin n)) := fun i A' =>
            let cur := ask i.succ (liftAux ask b0 v i.val A')
            ((cur.filter (fun e => e.1 ≠ b0)).attach).image
              (fun e : {e : Fin (d' + 1) × Finset (Fin n) // e ∈ cur.filter (fun e => e.1 ≠ b0)} =>
                (unSuccAbove b0 e.val.1 (Finset.mem_filter.mp e.property).2, e.val.2))
          let menuY : Finset (Fin q) → Fin B → Fin d' → Finset (Fin n) :=
            fun A' j b' => menu (liftAux ask b0 v q A') j (b0.succAbove b')
          have haskY : ∀ i A', (askY i A').card ≤ 1 ∧ ∀ p ∈ askY i A', p.2.card ≤ h := by
            intro i A'
            constructor
            · calc (askY i A').card
                  ≤ ((ask i.succ (liftAux ask b0 v i.val A')).filter (fun e => e.1 ≠ b0)).attach.card :=
                    Finset.card_image_le
                _ = ((ask i.succ (liftAux ask b0 v i.val A')).filter (fun e => e.1 ≠ b0)).card :=
                    Finset.card_attach
                _ ≤ (ask i.succ (liftAux ask b0 v i.val A')).card := Finset.card_filter_le _ _
                _ ≤ 1 := (hask i.succ (liftAux ask b0 v i.val A')).1
            · intro p hp
              rcases Finset.mem_image.mp hp with ⟨⟨e, he⟩, _, rfl⟩
              exact (hask i.succ (liftAux ask b0 v i.val A')).2 e (Finset.mem_filter.mp he).1
          have hmenuY : ∀ A' j b', (menuY A' j b').card ≤ g :=
            fun A' j b' => hmenu (liftAux ask b0 v q A') j (b0.succAbove b')
          let goodRed := (Finset.univ : Finset (Fin d' → Fin n)).filter (fun y =>
            ∃ A' : Finset (Fin q),
              (∀ i, i ∈ A' ↔ ∃ p ∈ askY i (A'.filter (fun j => j < i)), y p.1 ∈ p.2) ∧
              ∃ j : Fin B, ((Finset.univ : Finset (Fin d')).filter (fun b' =>
                y b' ∉ menuY A' j b')).card ≤ r)
          have hInjCard : (goodY.filter (fun x => x b0 = v)).card ≤ goodRed.card := by
            refine Finset.card_le_card_of_injOn (fun x b' => x (b0.succAbove b')) ?_ ?_
            · intro x hx
              have hxGood : x ∈ good := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
              have hxb0 : x b0 = v := (Finset.mem_filter.mp hx).2
              rcases (Finset.mem_filter.mp hxGood).2 with ⟨A, hA, j, hj⟩
              have h0in : ⟨0, Nat.zero_lt_succ q⟩ ∈ A := by
                apply (hA ⟨0, Nat.zero_lt_succ q⟩).mpr
                have hfilt0 : A.filter (fun k => k < ⟨0, Nat.zero_lt_succ q⟩) = ∅ := by
                  ext k; simp
                rw [hfilt0]
                exact ⟨e0, he0, hxb0 ▸ hvS0⟩
              let A' : Finset (Fin q) := Finset.univ.filter (fun i : Fin q =>
                i.succ ∈ A ∧ ∃ e ∈ ask i.succ (A.filter (fun u => u < i.succ)), e.1 ≠ b0)
              have hLiftEq : ∀ k, k ≤ q → liftAux ask b0 v k A' = A.filter (fun u => u.val ≤ k) := by
                intro k
                induction k with
                | zero =>
                  intro _
                  dsimp only [liftAux]
                  ext u
                  simp only [Finset.mem_singleton, Finset.mem_filter]
                  constructor
                  · rintro rfl; exact ⟨h0in, le_refl 0⟩
                  · rintro ⟨_, hle0⟩; exact Fin.ext (Nat.eq_zero_of_le_zero hle0)
                | succ k ihk =>
                  intro hkq
                  have hk : k < q := by omega
                  dsimp only [liftAux]
                  rw [dite_t hk]
                  have hprev : liftAux ask b0 v k A' = A.filter (fun u => u.val ≤ k) := ihk (by omega)
                  have hfiltEq : A.filter (fun u => u.val ≤ k) =
                      A.filter (fun u => u < ⟨k + 1, Nat.succ_lt_succ hk⟩) := by
                    ext u
                    simp only [Finset.mem_filter]
                    constructor
                    · rintro ⟨hu, hle⟩; exact ⟨hu, Nat.lt_succ_of_le hle⟩
                    · rintro ⟨hu, hlt⟩; exact ⟨hu, Nat.le_of_lt_succ hlt⟩
                  rw [hprev]
                  let cur := ask ⟨k + 1, Nat.succ_lt_succ hk⟩ (A.filter (fun u => u.val ≤ k))
                  have hCondIff : ((∃ e ∈ cur, e.1 = b0 ∧ v ∈ e.2) ∨
                      ((⟨k, hk⟩ : Fin q) ∈ A' ∧ ∃ e ∈ cur, e.1 ≠ b0)) ↔
                      ⟨k + 1, Nat.succ_lt_succ hk⟩ ∈ A := by
                    have hAk1 := hA ⟨k + 1, Nat.succ_lt_succ hk⟩
                    rw [← hfiltEq] at hAk1
                    constructor
                    · rintro (⟨e, he, he1, hv2⟩ | ⟨hkA', _⟩)
                      · exact hAk1.mpr ⟨e, he, by rw [he1, hxb0]; exact hv2⟩
                      · exact (Finset.mem_filter.mp hkA').2.1
                    · intro hkIn
                      obtain ⟨e, he, hxe⟩ := hAk1.mp hkIn
                      by_cases he1 : e.1 = b0
                      · left; exact ⟨e, he, he1, by rw [← hxb0, ← he1]; exact hxe⟩
                      · right
                        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkIn, ?_⟩, e, he, he1⟩
                        have hsucc : (⟨k, hk⟩ : Fin q).succ = ⟨k + 1, Nat.succ_lt_succ hk⟩ := rfl
                        rw [hsucc, ← hfiltEq]
                        exact ⟨e, he, he1⟩
                  ext u
                  by_cases hc : (∃ e ∈ cur, e.1 = b0 ∧ v ∈ e.2) ∨ ((⟨k, hk⟩ : Fin q) ∈ A' ∧ ∃ e ∈ cur, e.1 ≠ b0)
                  · rw [ite_t hc]
                    have hkIn : ⟨k + 1, Nat.succ_lt_succ hk⟩ ∈ A := hCondIff.mp hc
                    simp only [Finset.mem_insert, Finset.mem_filter]
                    constructor
                    · rintro (rfl | ⟨huA, hle⟩)
                      · exact ⟨hkIn, le_refl _⟩
                      · exact ⟨huA, Nat.le_succ_of_le hle⟩
                    · rintro ⟨huA, hle⟩
                      by_cases huEq : u.val = k + 1
                      · exact Or.inl (Fin.ext huEq)
                      · exact Or.inr ⟨huA, by omega⟩
                  · rw [ite_f hc]
                    have hkNot : ⟨k + 1, Nat.succ_lt_succ hk⟩ ∉ A := fun h => hc (hCondIff.mpr h)
                    simp only [Finset.mem_filter]
                    constructor
                    · rintro ⟨huA, hle⟩; exact ⟨huA, Nat.le_succ_of_le hle⟩
                    · rintro ⟨huA, hle⟩
                      by_cases huEq : u.val = k + 1
                      · have hEq : u = ⟨k + 1, Nat.succ_lt_succ hk⟩ := Fin.ext huEq
                        exact False.elim (hkNot (hEq ▸ huA))
                      · exact ⟨huA, by omega⟩
              have hLiftFull : liftAux ask b0 v q A' = A := by
                rw [hLiftEq q (le_refl q)]
                ext u
                simp only [Finset.mem_filter]
                exact ⟨fun h => h.1, fun h => ⟨h, Nat.le_of_lt_succ u.isLt⟩⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, A', ?_, j, ?_⟩
              · intro i
                have hLiftLoc : liftAux ask b0 v i.val (A'.filter (fun k => k < i)) =
                    A.filter (fun u => u < i.succ) := by
                  have hloc : liftAux ask b0 v i.val (A'.filter (fun k => k < i)) = liftAux ask b0 v i.val A' :=
                    liftAux_local ask b0 v i.val _ _ (fun k hk => by
                      simp only [Finset.mem_filter]
                      exact ⟨fun h => h.1, fun h => ⟨h, hk⟩⟩)
                  rw [hloc, hLiftEq i.val (Nat.le_of_lt i.isLt)]
                  ext u
                  simp only [Finset.mem_filter]
                  exact ⟨fun ⟨hu, hle⟩ => ⟨hu, Nat.lt_succ_of_le hle⟩,
                         fun ⟨hu, hlt⟩ => ⟨hu, Nat.le_of_lt_succ hlt⟩⟩
                dsimp only [askY]
                rw [hLiftLoc]
                have hA'mem : i ∈ A' ↔
                    i.succ ∈ A ∧ ∃ e ∈ ask i.succ (A.filter (fun u => u < i.succ)), e.1 ≠ b0 := by
                  simp [A']
                rw [hA'mem]
                constructor
                · rintro ⟨hiA, e, he, he1⟩
                  obtain ⟨e', he', hxe'⟩ := (hA i.succ).mp hiA
                  have heq : e' = e := by
                    have hle1 := (hask i.succ (A.filter (fun u => u < i.succ))).1
                    exact Finset.card_le_one.mp hle1 e' he' e he
                  rw [heq] at hxe'
                  refine ⟨(unSuccAbove b0 e.1 he1, e.2), ?_, ?_⟩
                  · refine Finset.mem_image.mpr ⟨⟨e, Finset.mem_filter.mpr ⟨he, he1⟩⟩,
                      Finset.mem_attach _ _, rfl⟩
                  · dsimp only
                    rw [succAbove_unSuccAbove b0 e.1 he1]
                    exact hxe'
                · rintro ⟨p, hp, hxp⟩
                  rcases Finset.mem_image.mp hp with ⟨⟨e, he⟩, _, rfl⟩
                  have heAsk : e ∈ ask i.succ (A.filter (fun u => u < i.succ)) := (Finset.mem_filter.mp he).1
                  have he1 : e.1 ≠ b0 := (Finset.mem_filter.mp he).2
                  dsimp only at hxp
                  rw [succAbove_unSuccAbove b0 e.1 he1] at hxp
                  exact ⟨(hA i.succ).mpr ⟨e, heAsk, hxp⟩, e, heAsk, he1⟩
              · refine le_trans ?_ hj
                refine Finset.card_le_card_of_injOn b0.succAbove ?_ ?_
                · intro b' hb'
                  have hnot : x (b0.succAbove b') ∉ menuY A' j b' := (Finset.mem_filter.mp hb').2
                  dsimp only [menuY] at hnot
                  rw [hLiftFull] at hnot
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
                · intro b1 _ b2 _ hEq
                  exact Fin.succAbove_right_injective hEq
            · intro x1 hx1 x2 hx2 hEq
              have h1 : x1 b0 = v := (Finset.mem_filter.mp hx1).2
              have h2 : x2 b0 = v := (Finset.mem_filter.mp hx2).2
              funext b
              by_cases hb : b = b0
              · rw [hb, h1, h2]
              · have hfun := congrFun hEq (unSuccAbove b0 b hb)
                simpa only [succAbove_unSuccAbove b0 b hb] using hfun
          exact le_trans hInjCard (ih d' askY menuY haskY hmenuY)
        have hYbound : goodY.card ≤ h * (∑ k ∈ Finset.range (min d' q + 1),
            q.choose k * h ^ k * min (n ^ (d' - k)) (B * vol n r g (d' - k))) := by
          have hpartY : goodY = e0.2.biUnion (fun v => goodY.filter (fun x => x b0 = v)) := by
            ext x
            simp only [Finset.mem_biUnion, Finset.mem_filter, goodY]
            constructor
            · rintro ⟨hx, hmem⟩; exact ⟨x b0, hmem, ⟨hx, hmem⟩, rfl⟩
            · rintro ⟨_, _, h, _⟩; exact h
          calc goodY.card
              ≤ ∑ v ∈ e0.2, (goodY.filter (fun x => x b0 = v)).card := by
                conv_lhs => rw [hpartY]
                exact Finset.card_biUnion_le
            _ ≤ ∑ _v ∈ e0.2, (∑ k ∈ Finset.range (min d' q + 1),
                  q.choose k * h ^ k * min (n ^ (d' - k)) (B * vol n r g (d' - k))) :=
                Finset.sum_le_sum (fun v hv => hYeach v hv)
            _ = e0.2.card * (∑ k ∈ Finset.range (min d' q + 1),
                  q.choose k * h ^ k * min (n ^ (d' - k)) (B * vol n r g (d' - k))) := by
                simp
            _ ≤ h * (∑ k ∈ Finset.range (min d' q + 1),
                  q.choose k * h ^ k * min (n ^ (d' - k)) (B * vol n r g (d' - k))) :=
                Nat.mul_le_mul_right _ hS0card
        rw [hSplit, ← pascal_step n r g h B d' q]
        exact Nat.add_le_add hNbound hYbound

lemma filter_card_congr_dec {α : Type*} (s : Finset α) (p : α → Prop)
    (d1 d2 : DecidablePred p) :
    (@Finset.filter α p d1 s).card = (@Finset.filter α p d2 s).card := by
  congr 1
  ext x
  simp only [Finset.mem_filter]

lemma card_miss_eq_vol {n d r g : ℕ} (hgn : g ≤ n) (M : Fin d → Finset (Fin n))
    (hM : ∀ b, (M b).card = g) :
    ((Finset.univ : Finset (Fin d → Fin n)).filter (fun x =>
      ((Finset.univ : Finset (Fin d)).filter (fun b => x b ∉ M b)).card ≤ r)).card =
    vol n r g d := by
  let S' := (Finset.univ : Finset (Fin d → Fin n)).filter (fun x =>
    ((Finset.univ : Finset (Fin d)).filter (fun b => x b ∉ M b)).card ≤ r)
  change S'.card = vol n r g d
  have hpart1 : S' = (Finset.range (min r d + 1)).biUnion (fun j =>
      ((Finset.univ : Finset (Fin d)).powersetCard j).biUnion (fun E =>
        S'.filter (fun x => (Finset.univ : Finset (Fin d)).filter (fun b => x b ∉ M b) = E))) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, Finset.mem_filter]
    constructor
    · intro hx
      have hle : ((Finset.univ : Finset (Fin d)).filter (fun b => x b ∉ M b)).card ≤ r :=
        (Finset.mem_filter.mp hx).2
      have hld : ((Finset.univ : Finset (Fin d)).filter (fun b => x b ∉ M b)).card ≤ d := by
        have h1 := Finset.card_le_univ ((Finset.univ : Finset (Fin d)).filter (fun b => x b ∉ M b))
        simpa using h1
      exact ⟨_, by omega, _, rfl, hx, rfl⟩
    · rintro ⟨_, _, _, _, hx, _⟩
      exact hx
  rw [hpart1, Finset.card_biUnion]
  · refine Finset.sum_congr rfl (fun j hj => ?_)
    have hjlt : j < min r d + 1 := Finset.mem_range.mp hj
    rw [Finset.card_biUnion]
    · have hEach : ∀ E ∈ (Finset.univ : Finset (Fin d)).powersetCard j,
          (S'.filter (fun x => (Finset.univ : Finset (Fin d)).filter (fun b => x b ∉ M b) = E)).card =
          (n - g) ^ j * g ^ (d - j) := by
        intro E hE
        have hEcard : E.card = j := (Finset.mem_powersetCard.mp hE).2
        have hsetEq : S'.filter (fun x => (Finset.univ : Finset (Fin d)).filter (fun b => x b ∉ M b) = E) =
            Fintype.piFinset (fun b => if b ∈ E then (Finset.univ : Finset (Fin n)) \ M b else M b) := by
          ext x
          simp only [Finset.mem_filter, Fintype.mem_piFinset, S', Finset.mem_univ, true_and]
          constructor
          · rintro ⟨_, hEq⟩ b
            by_cases hb : b ∈ E
            · rw [ite_t hb]
              have hbIn : b ∈ (Finset.univ : Finset (Fin d)).filter (fun b => x b ∉ M b) := hEq.symm ▸ hb
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hbIn).2⟩
            · rw [ite_f hb]
              by_contra hnot
              have hbIn : b ∈ (Finset.univ : Finset (Fin d)).filter (fun b => x b ∉ M b) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ b, hnot⟩
              rw [hEq] at hbIn
              exact hb hbIn
          · intro hpi
            have hEq : (Finset.univ : Finset (Fin d)).filter (fun b => x b ∉ M b) = E := by
              ext b
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have hpb := hpi b
              by_cases hb : b ∈ E
              · rw [ite_t hb] at hpb
                exact ⟨fun _ => hb, fun _ => (Finset.mem_sdiff.mp hpb).2⟩
              · rw [ite_f hb] at hpb
                exact ⟨fun hnot => False.elim (hnot hpb), fun h => False.elim (hb h)⟩
            refine ⟨?_, hEq⟩
            rw [hEq, hEcard]
            omega
        rw [hsetEq, Fintype.card_piFinset]
        have hcardEach : ∀ b : Fin d,
            (if b ∈ E then (Finset.univ : Finset (Fin n)) \ M b else M b).card =
            if b ∈ E then n - g else g := by
          intro b
          by_cases hb : b ∈ E
          · rw [ite_t hb, ite_t hb]
            have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (M b))
            have h2 : (Finset.univ : Finset (Fin n)).card = n := by simp
            have h3 := hM b
            omega
          · rw [ite_f hb, ite_f hb]; exact hM b
        rw [Finset.prod_congr rfl (fun b _ => hcardEach b), prod_ite_const, hEcard]
      rw [Finset.sum_congr rfl hEach, Finset.sum_const, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    · intro E1 _ E2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
  · intro j1 _ j2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_biUnion.mp hx1 with ⟨E1, hE1, hxE1⟩
    rcases Finset.mem_biUnion.mp hx2 with ⟨E2, hE2, hxE2⟩
    have hEq : E1 = E2 := (Finset.mem_filter.mp hxE1).2.symm.trans (Finset.mem_filter.mp hxE2).2
    have h1 : E1.card = j1 := (Finset.mem_powersetCard.mp hE1).2
    have h2 : E2.card = j2 := (Finset.mem_powersetCard.mp hE2).2
    exact hne (by rw [← h1, hEq, h2])

lemma mul_sub_le_half (m a : ℕ) (ha : a ≤ m) :
    a * (m - a) ≤ (m / 2) * (m - m / 2) := by
  have hm : m = 2 * (m / 2) ∨ m = 2 * (m / 2) + 1 := by omega
  have h1 : (a : ℤ) * ((m : ℤ) - (a : ℤ)) ≤ ((m / 2 : ℕ) : ℤ) * ((m : ℤ) - ((m / 2 : ℕ) : ℤ)) := by
    rcases hm with hev | hodd
    · have hevZ : (m : ℤ) = 2 * ((m / 2 : ℕ) : ℤ) := by exact_mod_cast hev
      have hsq : 0 ≤ ((a : ℤ) - ((m / 2 : ℕ) : ℤ)) ^ 2 := sq_nonneg _
      nlinarith
    · have hoddZ : (m : ℤ) = 2 * ((m / 2 : ℕ) : ℤ) + 1 := by exact_mod_cast hodd
      by_cases hle : (a : ℤ) ≤ ((m / 2 : ℕ) : ℤ)
      · nlinarith
      · have hge : ((m / 2 : ℕ) : ℤ) + 1 ≤ (a : ℤ) := by omega
        nlinarith
  have hsub1 : ((m - a : ℕ) : ℤ) = (m : ℤ) - (a : ℤ) := by omega
  have hsub2 : ((m - m / 2 : ℕ) : ℤ) = (m : ℤ) - ((m / 2 : ℕ) : ℤ) := by omega
  have hgoalZ : ((a * (m - a) : ℕ) : ℤ) ≤ (((m / 2) * (m - m / 2) : ℕ) : ℤ) := by
    push_cast
    rw [hsub1, hsub2]
    exact h1
  exact_mod_cast hgoalZ

lemma two_mul_sub_three_le_half_prod {m : ℕ} (hm : 6 ≤ m) :
    2 * m - 3 ≤ (m / 2) * (m - m / 2) := by
  have hq : 3 ≤ m / 2 := by omega
  have hr : 3 ≤ m - m / 2 := by omega
  have hsum : m / 2 + (m - m / 2) = m := by omega
  have h : 2 * m ≤ (m / 2) * (m - m / 2) + 3 := by nlinarith
  omega

lemma half_prod_le_choose_two {m : ℕ} (hm : 6 ≤ m) :
    (m / 2) * (m - m / 2) ≤ m.choose 2 := by
  have h2 := two_mul_choose_two_add m
  have hq : 3 ≤ m / 2 := by omega
  have hr : 3 ≤ m - m / 2 := by omega
  have hsum : m / 2 + (m - m / 2) = m := by omega
  nlinarith

lemma card_inc_K {m : ℕ} (u : Fin m) :
    ((Finset.univ : Finset {ij : Fin m × Fin m // ij.1 < ij.2}).filter (fun p => u ∈ endsOf p)).card = m - 1 := by
  have hbij : ((Finset.univ : Finset {ij : Fin m × Fin m // ij.1 < ij.2}).filter (fun p => u ∈ endsOf p)).card =
      ((Finset.univ : Finset (Fin m)).erase u).card := by
    refine Finset.card_bij (fun p _ => if p.val.1 = u then p.val.2 else p.val.1) ?_ ?_ ?_
    · intro p hp
      have hu : u ∈ endsOf p := (Finset.mem_filter.mp hp).2
      have hne : p.val.1 ≠ p.val.2 := ne_of_lt p.property
      by_cases h1 : p.val.1 = u
      · rw [ite_t h1]
        exact Finset.mem_erase.mpr ⟨h1 ▸ hne.symm, Finset.mem_univ _⟩
      · rw [ite_f h1]
        exact Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩
    · intro p1 hp1 p2 hp2 hEq
      have hu1 : u ∈ endsOf p1 := (Finset.mem_filter.mp hp1).2
      have hu2 : u ∈ endsOf p2 := (Finset.mem_filter.mp hp2).2
      have hEnds1 : endsOf p1 = {u, if p1.val.1 = u then p1.val.2 else p1.val.1} := by
        dsimp only [endsOf] at hu1 ⊢
        rcases Finset.mem_insert.mp hu1 with h1 | h2
        · rw [ite_t h1.symm, h1]
        · have h2' : u = p1.val.2 := Finset.mem_singleton.mp h2
          have hne : p1.val.1 ≠ u := h2' ▸ ne_of_lt p1.property
          rw [ite_f hne, h2', Finset.pair_comm]
      have hEnds2 : endsOf p2 = {u, if p2.val.1 = u then p2.val.2 else p2.val.1} := by
        dsimp only [endsOf] at hu2 ⊢
        rcases Finset.mem_insert.mp hu2 with h1 | h2
        · rw [ite_t h1.symm, h1]
        · have h2' : u = p2.val.2 := Finset.mem_singleton.mp h2
          have hne : p2.val.1 ≠ u := h2' ▸ ne_of_lt p2.property
          rw [ite_f hne, h2', Finset.pair_comm]
      exact endsOf_inj (by rw [hEnds1, hEnds2, hEq])
    · intro v hv
      have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
      let p := mkPair u v hvu.symm
      have hpEnds : endsOf p = {u, v} := endsOf_mkPair u v hvu.symm
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpEnds ▸ Finset.mem_insert_self u {v}⟩, ?_⟩
      have hp1 : p.val.1 ∈ ({u, v} : Finset (Fin m)) := hpEnds ▸ Finset.mem_insert_self _ _
      have hp2 : p.val.2 ∈ ({u, v} : Finset (Fin m)) :=
        hpEnds ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      by_cases h1 : p.val.1 = u
      · rw [ite_t h1]
        rcases Finset.mem_insert.mp hp2 with h2a | h2b
        · exact False.elim (ne_of_lt p.property (h1.trans h2a.symm))
        · exact Finset.mem_singleton.mp h2b
      · rw [ite_f h1]
        rcases Finset.mem_insert.mp hp1 with h1a | h1b
        · exact False.elim (h1 h1a)
        · exact Finset.mem_singleton.mp h1b
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]

lemma card_fits_le_k {m : ℕ} (hm : 6 ≤ m) (b : Fin m → Fin 3) :
    (@Finset.filter {ij : Fin m × Fin m // ij.1 < ij.2} (fun p =>
      ∃ col : Fin m → Fin 3, (∀ z, col z ≠ b z) ∧
        ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
          (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf p)))
      (Classical.decPred _) Finset.univ).card ≤ (m / 2) * (m - m / 2) := by
  let F := @Finset.filter {ij : Fin m × Fin m // ij.1 < ij.2} (fun p =>
    ∃ col : Fin m → Fin 3, (∀ z, col z ≠ b z) ∧
      ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
        (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf p)))
    (Classical.decPred _) Finset.univ
  have hFcov : ∀ p ∈ F, ∃ col : Fin m → Fin 3, (∀ z, col z ≠ b z) ∧
      ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
        (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf p)) :=
    fun p hp => ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hp).2
  rcases (main_iff hm F).mp ⟨b, hFcov⟩ with ⟨c, hc⟩ | ⟨D, hDcard, hDcov⟩
  · let S := (Finset.univ : Finset (Fin m)).filter (fun v => c v = true)
    have hInj : F.card ≤ (S ×ˢ ((Finset.univ : Finset (Fin m)) \ S)).card := by
      refine Finset.card_le_card_of_injOn
        (fun p => if c p.val.1 = true then (p.val.1, p.val.2) else (p.val.2, p.val.1)) ?_ ?_
      · intro p hp
        dsimp only
        have hne : c p.val.1 ≠ c p.val.2 := hc p hp
        by_cases h1 : c p.val.1 = true
        · rw [ite_t h1]
          refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h2 => hne (h1.trans (Finset.mem_filter.mp h2).2.symm)⟩⟩
        · rw [ite_f h1]
          have h1f : c p.val.1 = false := by cases hc1 : c p.val.1 <;> simp_all
          have h2t : c p.val.2 = true := by cases hc2 : c p.val.2 <;> simp_all
          refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2t⟩,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h1in => h1 (Finset.mem_filter.mp h1in).2⟩⟩
      · intro p1 _ p2 _ hEq
        dsimp only at hEq
        have hEnds : ∀ p : {ij : Fin m × Fin m // ij.1 < ij.2},
            endsOf p = {(if c p.val.1 = true then (p.val.1, p.val.2) else (p.val.2, p.val.1)).1,
                        (if c p.val.1 = true then (p.val.1, p.val.2) else (p.val.2, p.val.1)).2} := by
          intro p
          by_cases h1 : c p.val.1 = true
          · rw [ite_t h1]; rfl
          · rw [ite_f h1]; exact Finset.pair_comm p.val.1 p.val.2
        exact endsOf_inj (by rw [hEnds p1, hEnds p2, hEq])
    rw [Finset.card_product] at hInj
    have hSdiff : ((Finset.univ : Finset (Fin m)) \ S).card = m - S.card := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      have h2 : (Finset.univ : Finset (Fin m)).card = m := by simp
      omega
    have hSle : S.card ≤ m := by
      have h1 := Finset.card_le_univ S
      simpa using h1
    rw [hSdiff] at hInj
    exact le_trans hInj (mul_sub_le_half m S.card hSle)
  · have hbound : F.card ≤ 2 * m - 3 := by
      have hD012 : D.card = 0 ∨ D.card = 1 ∨ D.card = 2 := by omega
      rcases hD012 with h0 | h1 | h2
      · have hDe : D = ∅ := Finset.card_eq_zero.mp h0
        have hFe : F = ∅ := by
          ext p
          simp only [Finset.notMem_empty, iff_false]
          intro hp
          exact hDcov p hp (hDe ▸ Finset.disjoint_empty_left _)
        rw [hFe]; simp
      · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
        have hsub : F ⊆ (Finset.univ : Finset {ij : Fin m × Fin m // ij.1 < ij.2}).filter (fun p => u ∈ endsOf p) := by
          intro p hp
          rcases Finset.not_disjoint_iff.mp (hDcov p hp) with ⟨v, hvD, hvp⟩
          rw [hu, Finset.mem_singleton] at hvD
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, hvD ▸ hvp⟩
        have hle := Finset.card_le_card hsub
        rw [card_inc_K u] at hle
        omega
      · obtain ⟨u, v, huv, hDuv⟩ := Finset.card_eq_two.mp h2
        let Iu := (Finset.univ : Finset {ij : Fin m × Fin m // ij.1 < ij.2}).filter (fun p => u ∈ endsOf p)
        let Iv := (Finset.univ : Finset {ij : Fin m × Fin m // ij.1 < ij.2}).filter (fun p => v ∈ endsOf p)
        have hsub : F ⊆ Iu ∪ Iv := by
          intro p hp
          rcases Finset.not_disjoint_iff.mp (hDcov p hp) with ⟨w, hwD, hwp⟩
          rw [hDuv] at hwD
          rcases Finset.mem_insert.mp hwD with rfl | hw2
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hwp⟩)
          · rw [Finset.mem_singleton.mp hw2] at hwp
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hwp⟩)
        have hinter : 1 ≤ (Iu ∩ Iv).card := by
          refine Finset.one_le_card.mpr ⟨mkPair u v huv, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [endsOf_mkPair]; exact Finset.mem_insert_self _ _⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [endsOf_mkPair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
        have hadd := Finset.card_union_add_card_inter Iu Iv
        have hIu : Iu.card = m - 1 := card_inc_K u
        have hIv : Iv.card = m - 1 := card_inc_K v
        have hFle := Finset.card_le_card hsub
        omega
    exact le_trans hbound (two_mul_sub_three_le_half_prod hm)

lemma exists_ban_card_eq_k {m : ℕ} (hm : 6 ≤ m) :
    ∃ b : Fin m → Fin 3,
      (@Finset.filter {ij : Fin m × Fin m // ij.1 < ij.2} (fun p =>
        ∃ col : Fin m → Fin 3, (∀ z, col z ≠ b z) ∧
          ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
            (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf p)))
        (Classical.decPred _) Finset.univ).card = (m / 2) * (m - m / 2) := by
  let F0 : Finset {ij : Fin m × Fin m // ij.1 < ij.2} :=
    Finset.univ.filter (fun p => p.val.1.val < m / 2 ∧ m / 2 ≤ p.val.2.val)
  have hF0card : F0.card = (m / 2) * (m - m / 2) := by
    let S1 := (Finset.univ : Finset (Fin m)).filter (fun v : Fin m => v.val < m / 2)
    let S2 := (Finset.univ : Finset (Fin m)).filter (fun v : Fin m => m / 2 ≤ v.val)
    have hbij : F0.card = (S1 ×ˢ S2).card := by
      refine Finset.card_bij (fun p _ => (p.val.1, p.val.2)) ?_ ?_ ?_
      · intro p hp
        have h := (Finset.mem_filter.mp hp).2
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩⟩
      · intro p1 _ p2 _ h; exact Subtype.ext h
      · intro uv huv
        rcases Finset.mem_product.mp huv with ⟨h1, h2⟩
        have h1' : uv.1.val < m / 2 := (Finset.mem_filter.mp h1).2
        have h2' : m / 2 ≤ uv.2.val := (Finset.mem_filter.mp h2).2
        have hlt : uv.1 < uv.2 := by change uv.1.val < uv.2.val; omega
        exact ⟨⟨uv, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1', h2'⟩, rfl⟩
    have hS1 : S1.card = m / 2 := by
      have hb : S1.card = (Finset.range (m / 2)).card := by
        refine Finset.card_bij (fun v _ => v.val) ?_ ?_ ?_
        · intro v hv; exact Finset.mem_range.mpr (Finset.mem_filter.mp hv).2
        · intro v1 _ v2 _ h; exact Fin.ext h
        · intro i hi
          have hilt : i < m / 2 := Finset.mem_range.mp hi
          exact ⟨⟨i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hilt⟩, rfl⟩
      rw [hb, Finset.card_range]
    have hS2 : S2.card = m - m / 2 := by
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro v h1 h2
        have a1 := (Finset.mem_filter.mp h1).2
        have a2 := (Finset.mem_filter.mp h2).2
        omega
      have hun : S1 ∪ S2 = Finset.univ := by
        ext v
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, S1, S2]
        exact lt_or_ge v.val (m / 2)
      have hadd := Finset.card_union_of_disjoint hdisj
      rw [hun, Finset.card_univ, Fintype.card_fin, hS1] at hadd
      omega
    rw [hbij, Finset.card_product, hS1, hS2]
  obtain ⟨b, hb⟩ := (main_iff hm F0).mpr (Or.inl ⟨fun v => decide (v.val < m / 2), fun p hp => by
    dsimp only
    have h := (Finset.mem_filter.mp hp).2
    have h1 : decide (p.val.1.val < m / 2) = true := decide_eq_true h.1
    have h2 : decide (p.val.2.val < m / 2) = false := decide_eq_false (by omega)
    rw [h1, h2]; decide⟩)
  refine ⟨b, le_antisymm (card_fits_le_k hm b) ?_⟩
  rw [← hF0card]
  apply Finset.card_le_card
  intro p hp
  exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ p, hb p hp⟩

lemma vol_mul_scale (N r k c0 d' : ℕ) :
    vol (N * c0) r (k * c0) d' = c0 ^ d' * vol N r k d' := by
  dsimp only [vol]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hjlt : j < min r d' + 1 := Finset.mem_range.mp hj
  have hjd : j ≤ d' := by omega
  rw [← Nat.sub_mul, mul_pow, mul_pow]
  have hpow : c0 ^ j * c0 ^ (d' - j) = c0 ^ d' := by
    rw [← pow_add, show j + (d' - j) = d' by omega]
  calc d'.choose j * ((N - k) ^ j * c0 ^ j) * (k ^ (d' - j) * c0 ^ (d' - j))
      = (c0 ^ j * c0 ^ (d' - j)) * (d'.choose j * (N - k) ^ j * k ^ (d' - j)) := by ring
    _ = c0 ^ d' * (d'.choose j * (N - k) ^ j * k ^ (d' - j)) := by rw [hpow]

lemma mul_vol_le_vol_succ (N r k d' : ℕ) :
    k * vol N r k d' ≤ vol N r k (d' + 1) := by
  dsimp only [vol]
  rw [Finset.mul_sum]
  calc ∑ j ∈ Finset.range (min r d' + 1), k * (d'.choose j * (N - k) ^ j * k ^ (d' - j))
      ≤ ∑ j ∈ Finset.range (min r d' + 1), (d' + 1).choose j * (N - k) ^ j * k ^ (d' + 1 - j) := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        have hjlt : j < min r d' + 1 := Finset.mem_range.mp hj
        have hjd : j ≤ d' := by omega
        have hpow : k * k ^ (d' - j) = k ^ (d' + 1 - j) := by
          rw [show d' + 1 - j = (d' - j) + 1 by omega, pow_succ]; ring
        have hrew : k * (d'.choose j * (N - k) ^ j * k ^ (d' - j)) =
            d'.choose j * (N - k) ^ j * k ^ (d' + 1 - j) := by
          calc k * (d'.choose j * (N - k) ^ j * k ^ (d' - j))
              = d'.choose j * (N - k) ^ j * (k * k ^ (d' - j)) := by ring
            _ = d'.choose j * (N - k) ^ j * k ^ (d' + 1 - j) := by rw [hpow]
        rw [hrew]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_succ d' j))
    _ ≤ ∑ j ∈ Finset.range (min r (d' + 1) + 1),
          (d' + 1).choose j * (N - k) ^ j * k ^ (d' + 1 - j) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.add_le_add_right (min_le_min_left r (Nat.le_succ d')) 1))

lemma pow_mul_vol_le (N r k d j : ℕ) (hjd : j ≤ d) :
    k ^ j * vol N r k (d - j) ≤ vol N r k d := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 : d - j = (d - (j + 1)) + 1 := by omega
    have h3 : k * vol N r k (d - (j + 1)) ≤ vol N r k (d - j) := by
      rw [h2]; exact mul_vol_le_vol_succ N r k (d - (j + 1))
    calc k ^ (j + 1) * vol N r k (d - (j + 1))
        = k ^ j * (k * vol N r k (d - (j + 1))) := by rw [pow_succ]; ring
      _ ≤ k ^ j * vol N r k (d - j) := Nat.mul_le_mul_left _ h3
      _ ≤ vol N r k d := h1

lemma card_perm_actPair_eq_const {m : ℕ} (p0 e f : {ij : Fin m × Fin m // ij.1 < ij.2}) :
    ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => actPair σ e = f)).card =
    ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => actPair σ p0 = p0)).card := by
  obtain ⟨τ1, hτ1⟩ := exists_perm_actPair p0 e
  obtain ⟨τ2, hτ2⟩ := exists_perm_actPair e f
  refine Finset.card_bij (fun σ _ => τ1⁻¹ * (τ2⁻¹ * σ) * τ1) ?_ ?_ ?_
  · intro σ hσ
    have hsf : actPair σ e = f := (Finset.mem_filter.mp hσ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [actPair_mul, hτ1, actPair_mul, actPair_mul, hsf, ← hτ2, ← actPair_mul, ← actPair_mul]
    rw [show τ1⁻¹ * τ2⁻¹ * τ2 = τ1⁻¹ by group, ← hτ1, ← actPair_mul, inv_mul_cancel, actPair_one]
  · intro σ1 _ σ2 _ h
    have h1 := mul_right_cancel h
    have h2 := mul_left_cancel h1
    exact mul_left_cancel h2
  · intro σ hσ
    have hp : actPair σ p0 = p0 := (Finset.mem_filter.mp hσ).2
    refine ⟨τ2 * (τ1 * σ * τ1⁻¹), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [show τ2 * (τ1 * σ * τ1⁻¹) = (τ2 * τ1) * (σ * τ1⁻¹) by group,
          actPair_mul, ← hτ1,
          show actPair (σ * τ1⁻¹) (actPair τ1 p0) = actPair (σ * τ1⁻¹ * τ1) p0 from (actPair_mul _ _ _).symm,
          show σ * τ1⁻¹ * τ1 = σ by group, hp, actPair_mul, hτ1, hτ2]
    · group

lemma main_3017 {m d q B r : ℕ} (hm : 6 ≤ m) :
    let N := m.choose 2
    let k := (m / 2) * (m - m / 2)
    let w := vol N r k d
    let can := ∃ seeds : ℕ, 0 < seeds ∧
      ∃ (ask : Fin seeds → Fin q → Finset (Fin q) → Finset (Fin d × {ij : Fin m × Fin m // ij.1 < ij.2}))
        (menu : Fin seeds → Finset (Fin q) → Fin B → Fin d → Fin m → Fin 3),
        (∀ u i A, (ask u i A).card ≤ 1) ∧
        ∀ X : Fin d → Finset {ij : Fin m × Fin m // ij.1 < ij.2},
          (∀ b, ∃ p : {ij : Fin m × Fin m // ij.1 < ij.2}, ∀ e ∈ X b, ¬ Disjoint (endsOf e) (endsOf p)) →
          seeds ≤ 2 * (@Finset.filter (Fin seeds) (fun u =>
            ∃ A : Finset (Fin q),
              (∀ i, i ∈ A ↔ ∃ e ∈ ask u i (A.filter (fun j => j < i)), e.2 ∈ X e.1) ∧
              ∃ z : Fin B, (@Finset.filter (Fin d) (fun b =>
                ¬ ∃ p : {ij : Fin m × Fin m // ij.1 < ij.2},
                  (∀ e ∈ X b, ¬ Disjoint (endsOf e) (endsOf p)) ∧
                  ∃ col : Fin m → Fin 3, (∀ v, col v ≠ menu u A z b v) ∧
                    ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
                      (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf p)))
                (Classical.decPred _) Finset.univ).card ≤ r)
            (Classical.decPred _) Finset.univ).card
    (can → N ^ d * k ^ q ≤ 2 * B * w * (k + 4) ^ q) ∧
      (2 * (N ^ d - w) ^ B ≤ (N ^ d) ^ B → can) := by
  dsimp only
  let N := m.choose 2
  let k := (m / 2) * (m - m / 2)
  let w := vol N r k d
  have hkN : k ≤ N := half_prod_le_choose_two hm
  have hKcard : (Finset.univ : Finset {ij : Fin m × Fin m // ij.1 < ij.2}).card = N := card_K m
  let v0 : Fin m := ⟨0, by omega⟩
  let v1 : Fin m := ⟨1, by omega⟩
  let v2 : Fin m := ⟨2, by omega⟩
  let v3 : Fin m := ⟨3, by omega⟩
  let v4 : Fin m := ⟨4, by omega⟩
  let v5 : Fin m := ⟨5, by omega⟩
  let p0 : {ij : Fin m × Fin m // ij.1 < ij.2} := ⟨(v0, v1), by change 0 < 1; omega⟩
  let e1 : {ij : Fin m × Fin m // ij.1 < ij.2} := ⟨(v0, v2), by change 0 < 2; omega⟩
  let e2 : {ij : Fin m × Fin m // ij.1 < ij.2} := ⟨(v0, v3), by change 0 < 3; omega⟩
  let e3 : {ij : Fin m × Fin m // ij.1 < ij.2} := ⟨(v1, v4), by change 1 < 4; omega⟩
  let e4 : {ij : Fin m × Fin m // ij.1 < ij.2} := ⟨(v1, v5), by change 1 < 5; omega⟩
  let W0 : Finset {ij : Fin m × Fin m // ij.1 < ij.2} := {e1, e2, e3, e4}
  have hW0card : W0.card ≤ 4 := by
    change ({e1, e2, e3, e4} : Finset {ij : Fin m × Fin m // ij.1 < ij.2}).card ≤ 4
    have h1 := Finset.card_insert_le e1 {e2, e3, e4}
    have h2 := Finset.card_insert_le e2 {e3, e4}
    have h3 : ({e3, e4} : Finset {ij : Fin m × Fin m // ij.1 < ij.2}).card ≤ 2 := Finset.card_le_two
    omega
  have hW0cov : ∀ r : {ij : Fin m × Fin m // ij.1 < ij.2},
      (∀ e ∈ W0, ¬ Disjoint (endsOf e) (endsOf r)) ↔ r = p0 := by
    intro r0
    constructor
    · intro hcov
      have hv0 : v0 ∈ endsOf r0 := by
        by_contra hnot
        have hv2 : v2 ∈ endsOf r0 := by
          rcases Finset.not_disjoint_iff.mp (hcov e1 (by simp [W0])) with ⟨x, hxe, hxr⟩
          dsimp only [endsOf, e1] at hxe
          rcases Finset.mem_insert.mp hxe with rfl | h2
          · exact False.elim (hnot hxr)
          · rw [Finset.mem_singleton.mp h2] at hxr; exact hxr
        have hv3 : v3 ∈ endsOf r0 := by
          rcases Finset.not_disjoint_iff.mp (hcov e2 (by simp [W0])) with ⟨x, hxe, hxr⟩
          dsimp only [endsOf, e2] at hxe
          rcases Finset.mem_insert.mp hxe with rfl | h2
          · exact False.elim (hnot hxr)
          · rw [Finset.mem_singleton.mp h2] at hxr; exact hxr
        have hsub : ({v2, v3} : Finset (Fin m)) ⊆ endsOf r0 := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | h2
          · exact hv2
          · rw [Finset.mem_singleton.mp h2]; exact hv3
        have hEq : ({v2, v3} : Finset (Fin m)) = endsOf r0 := by
          have h23 : v2 ≠ v3 := by intro h; have := congrArg Fin.val h; dsimp only [v2, v3] at this; omega
          have h1 : ({v2, v3} : Finset (Fin m)).card = 2 := Finset.card_pair h23
          have h2 : (endsOf r0).card = 2 := Finset.card_pair (ne_of_lt r0.property)
          exact Finset.eq_of_subset_of_card_le hsub (by omega)
        rcases Finset.not_disjoint_iff.mp (hcov e3 (by simp [W0])) with ⟨x, hxe, hxr⟩
        rw [← hEq] at hxr
        dsimp only [endsOf, e3] at hxe
        rcases Finset.mem_insert.mp hxe with rfl | h2
        · rcases Finset.mem_insert.mp hxr with h | h
          · have := congrArg Fin.val h; dsimp only [v1, v2] at this; omega
          · have := congrArg Fin.val (Finset.mem_singleton.mp h); dsimp only [v1, v3] at this; omega
        · rw [Finset.mem_singleton.mp h2] at hxr
          rcases Finset.mem_insert.mp hxr with h | h
          · have := congrArg Fin.val h; dsimp only [v4, v2] at this; omega
          · have := congrArg Fin.val (Finset.mem_singleton.mp h); dsimp only [v4, v3] at this; omega
      have hv1 : v1 ∈ endsOf r0 := by
        by_contra hnot
        have hv4 : v4 ∈ endsOf r0 := by
          rcases Finset.not_disjoint_iff.mp (hcov e3 (by simp [W0])) with ⟨x, hxe, hxr⟩
          dsimp only [endsOf, e3] at hxe
          rcases Finset.mem_insert.mp hxe with rfl | h2
          · exact False.elim (hnot hxr)
          · rw [Finset.mem_singleton.mp h2] at hxr; exact hxr
        have hv5 : v5 ∈ endsOf r0 := by
          rcases Finset.not_disjoint_iff.mp (hcov e4 (by simp [W0])) with ⟨x, hxe, hxr⟩
          dsimp only [endsOf, e4] at hxe
          rcases Finset.mem_insert.mp hxe with rfl | h2
          · exact False.elim (hnot hxr)
          · rw [Finset.mem_singleton.mp h2] at hxr; exact hxr
        have hsub : ({v4, v5} : Finset (Fin m)) ⊆ endsOf r0 := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | h2
          · exact hv4
          · rw [Finset.mem_singleton.mp h2]; exact hv5
        have hEq : ({v4, v5} : Finset (Fin m)) = endsOf r0 := by
          have h45 : v4 ≠ v5 := by intro h; have := congrArg Fin.val h; dsimp only [v4, v5] at this; omega
          have h1 : ({v4, v5} : Finset (Fin m)).card = 2 := Finset.card_pair h45
          have h2 : (endsOf r0).card = 2 := Finset.card_pair (ne_of_lt r0.property)
          exact Finset.eq_of_subset_of_card_le hsub (by omega)
        rw [← hEq] at hv0
        rcases Finset.mem_insert.mp hv0 with h | h
        · have := congrArg Fin.val h; dsimp only [v0, v4] at this; omega
        · have := congrArg Fin.val (Finset.mem_singleton.mp h); dsimp only [v0, v5] at this; omega
      have hsub : endsOf p0 ⊆ endsOf r0 := by
        intro x hx
        dsimp only [endsOf, p0] at hx
        rcases Finset.mem_insert.mp hx with rfl | h2
        · exact hv0
        · rw [Finset.mem_singleton.mp h2]; exact hv1
      have hEq : endsOf p0 = endsOf r0 := by
        have h1 : (endsOf p0).card = 2 := Finset.card_pair (ne_of_lt p0.property)
        have h2 : (endsOf r0).card = 2 := Finset.card_pair (ne_of_lt r0.property)
        exact Finset.eq_of_subset_of_card_le hsub (by omega)
      exact endsOf_inj hEq.symm
    · rintro rfl e he
      simp only [W0, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact Finset.not_disjoint_iff.mpr ⟨v0, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
      · exact Finset.not_disjoint_iff.mpr ⟨v0, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
      · exact Finset.not_disjoint_iff.mpr ⟨v1, Finset.mem_insert_self _ _,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      · exact Finset.not_disjoint_iff.mpr ⟨v1, Finset.mem_insert_self _ _,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  let M := Fintype.card (Equiv.Perm (Fin m))
  let eP : Fin M ≃ Equiv.Perm (Fin m) := (Fintype.equivFin (Equiv.Perm (Fin m))).symm
  let c0 := ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => actPair σ p0 = p0)).card
  have hc0Pos : 0 < c0 :=
    Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, actPair_one p0⟩⟩
  have hMN : M = N * c0 := by
    have h1 := card_perm_actPair_mem p0 (Finset.univ : Finset {ij : Fin m × Fin m // ij.1 < ij.2})
    have h2 : ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => actPair σ p0 ∈ (Finset.univ : Finset _))).card = M := by
      simp [M]
    have h3 : (Finset.univ : Finset (Equiv.Perm (Fin m))).card = M := Finset.card_univ
    have h4 : N * c0 = M := by
      have hpart : (Finset.univ : Finset (Equiv.Perm (Fin m))) =
          (Finset.univ : Finset {ij : Fin m × Fin m // ij.1 < ij.2}).biUnion
            (fun q => (Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => actPair σ p0 = q)) := by
        ext σ; simp
      have hc : M = ((Finset.univ : Finset {ij : Fin m × Fin m // ij.1 < ij.2}).biUnion
          (fun q => (Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => actPair σ p0 = q))).card := by
        rw [← hpart]; exact Finset.card_univ.symm
      rw [Finset.card_biUnion] at hc
      · rw [Finset.sum_congr rfl (fun q _ => card_perm_actPair_eq_const p0 p0 q)] at hc
        simp only [Finset.sum_const, hKcard, smul_eq_mul] at hc
        exact hc.symm
      · intro q1 _ q2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro σ h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    exact h4.symm
  have hFiberAny : ∀ (p : {ij : Fin m × Fin m // ij.1 < ij.2})
      (F : Finset {ij : Fin m × Fin m // ij.1 < ij.2}),
      ((Finset.univ : Finset (Fin M)).filter (fun y => actPair (eP y) p ∈ F)).card = F.card * c0 := by
    intro p F
    have hbij : ((Finset.univ : Finset (Fin M)).filter (fun y => actPair (eP y) p ∈ F)).card =
        ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => actPair σ p ∈ F)).card := by
      refine Finset.card_bij (fun y _ => eP y) ?_ ?_ ?_
      · intro y hy; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
      · intro y1 _ y2 _ h; exact eP.injective h
      · intro σ hσ
        refine ⟨eP.symm σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eP.apply_symm_apply σ⟩
        simpa using (Finset.mem_filter.mp hσ).2
    rw [hbij]
    have hpart : (Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => actPair σ p ∈ F) =
        F.biUnion (fun q => (Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => actPair σ p = q)) := by
      ext σ; simp
    rw [hpart, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (fun q _ => card_perm_actPair_eq_const p0 p q)]
      simp [c0]
    · intro q1 _ q2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro σ h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  constructor
  · rintro ⟨seeds, hseeds, ask, menu, hask, hcan⟩
    let W : Equiv.Perm (Fin m) → Finset {ij : Fin m × Fin m // ij.1 < ij.2} :=
      fun σ => W0.image (actPair σ)
    have hWcov : ∀ (σ : Equiv.Perm (Fin m)) (r0 : {ij : Fin m × Fin m // ij.1 < ij.2}),
        (∀ e ∈ W σ, ¬ Disjoint (endsOf e) (endsOf r0)) ↔ r0 = actPair σ p0 := by
      intro σ r0
      have hdisj : ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
          Disjoint (endsOf (actPair σ e)) (endsOf r0) ↔
          Disjoint (endsOf e) (endsOf (actPair σ⁻¹ r0)) := by
        intro e
        rw [endsOf_actPair, endsOf_actPair]
        constructor
        · intro hd
          rw [Finset.disjoint_left] at hd ⊢
          intro v hve hvr
          rcases Finset.mem_image.mp hvr with ⟨w, hwr, hwv⟩
          have hsw : σ v = w := by rw [← hwv]; simp
          exact hd (Finset.mem_image_of_mem σ hve) (hsw ▸ hwr)
        · intro hd
          rw [Finset.disjoint_left] at hd ⊢
          intro w hwe hwr
          rcases Finset.mem_image.mp hwe with ⟨v, hve, rfl⟩
          exact hd hve (Finset.mem_image.mpr ⟨σ v, hwr, by simp⟩)
      have hiff : (∀ e ∈ W σ, ¬ Disjoint (endsOf e) (endsOf r0)) ↔
          (∀ e ∈ W0, ¬ Disjoint (endsOf e) (endsOf (actPair σ⁻¹ r0))) := by
        constructor
        · intro h e he
          have h1 := h (actPair σ e) (Finset.mem_image_of_mem _ he)
          rwa [hdisj e] at h1
        · intro h e' he'
          rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
          have h1 := h e he
          rwa [← hdisj e] at h1
      rw [hiff, hW0cov]
      constructor
      · intro h
        rw [← h, ← actPair_mul, mul_inv_cancel, actPair_one]
      · intro h
        rw [h, ← actPair_mul, inv_mul_cancel, actPair_one]
    have hWload : ∀ f : {ij : Fin m × Fin m // ij.1 < ij.2},
        ((Finset.univ : Finset (Fin M)).filter (fun y => f ∈ W (eP y))).card ≤ 4 * c0 := by
      intro f
      have hbij : ((Finset.univ : Finset (Fin M)).filter (fun y => f ∈ W (eP y))).card =
          ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => f ∈ W σ)).card := by
        refine Finset.card_bij (fun y _ => eP y) ?_ ?_ ?_
        · intro y hy; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
        · intro y1 _ y2 _ h; exact eP.injective h
        · intro σ hσ
          refine ⟨eP.symm σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eP.apply_symm_apply σ⟩
          simpa using (Finset.mem_filter.mp hσ).2
      rw [hbij]
      have hsub : (Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => f ∈ W σ) ⊆
          W0.biUnion (fun e => (Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => actPair σ e = f)) := by
        intro σ hσ
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hσ).2 with ⟨e, he, hef⟩
        exact Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hef⟩⟩
      calc ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => f ∈ W σ)).card
          ≤ ∑ e ∈ W0, ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => actPair σ e = f)).card :=
            le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
        _ = ∑ _e ∈ W0, c0 := Finset.sum_congr rfl (fun e _ => card_perm_actPair_eq_const p0 e f)
        _ = W0.card * c0 := by simp
        _ ≤ 4 * c0 := Nat.mul_le_mul_right c0 hW0card
    let succUX : Fin seeds → (Fin d → Fin M) → Prop := fun u x =>
      ∃ A : Finset (Fin q),
        (∀ i, i ∈ A ↔ ∃ e ∈ ask u i (A.filter (fun j => j < i)), e.2 ∈ W (eP (x e.1))) ∧
        ∃ z : Fin B, (@Finset.filter (Fin d) (fun b =>
          ¬ ∃ p : {ij : Fin m × Fin m // ij.1 < ij.2},
            (∀ e ∈ W (eP (x b)), ¬ Disjoint (endsOf e) (endsOf p)) ∧
            ∃ col : Fin m → Fin 3, (∀ v, col v ≠ menu u A z b v) ∧
              ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
                (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf p)))
          (Classical.decPred _) Finset.univ).card ≤ r
    have hPerX : ∀ x : Fin d → Fin M,
        seeds ≤ 2 * (@Finset.filter (Fin seeds) (fun u => succUX u x)
          (Classical.decPred _) Finset.univ).card := by
      intro x
      exact hcan (fun b => W (eP (x b))) (fun b => ⟨actPair (eP (x b)) p0, (hWcov (eP (x b)) _).mpr rfl⟩)
    have hPerU : ∀ u : Fin seeds,
        k ^ q * (@Finset.filter (Fin d → Fin M) (fun x => succUX u x)
          (Classical.decPred _) Finset.univ).card ≤
        c0 ^ d * B * w * (k + 4) ^ q := by
      intro u
      let ask' : Fin q → Finset (Fin q) → Finset (Fin d × Finset (Fin M)) := fun i A =>
        (ask u i A).image (fun e => (e.1, Finset.univ.filter (fun y : Fin M => e.2 ∈ W (eP y))))
      let menu' : Finset (Fin q) → Fin B → Fin d → Finset (Fin M) := fun A z b =>
        @Finset.filter (Fin M) (fun y =>
          ∃ col : Fin m → Fin 3, (∀ v, col v ≠ menu u A z b v) ∧
            ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
              (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf (actPair (eP y) p0))))
          (Classical.decPred _) Finset.univ
      have hask' : ∀ i A, (ask' i A).card ≤ 1 ∧ ∀ e' ∈ ask' i A, e'.2.card ≤ 4 * c0 := by
        intro i A
        refine ⟨le_trans Finset.card_image_le (hask u i A), fun e' he' => ?_⟩
        rcases Finset.mem_image.mp he' with ⟨e, _, rfl⟩
        exact hWload e.2
      have hmenu' : ∀ A z b, (menu' A z b).card ≤ k * c0 := by
        intro A z b
        let Fb := @Finset.filter {ij : Fin m × Fin m // ij.1 < ij.2} (fun p =>
          ∃ col : Fin m → Fin 3, (∀ v, col v ≠ menu u A z b v) ∧
            ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
              (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf p)))
          (Classical.decPred _) Finset.univ
        have hEqM : menu' A z b = (Finset.univ : Finset (Fin M)).filter (fun y => actPair (eP y) p0 ∈ Fb) := by
          ext y
          simp only [menu', Fb]
          rw [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_filter,
              @Finset.mem_filter _ _ (Classical.decPred _)]
          simp
        rw [hEqM, hFiberAny p0 Fb]
        exact Nat.mul_le_mul_right c0 (card_fits_le_k hm (menu u A z b))
      have hSetEq : (@Finset.filter (Fin d → Fin M) (fun x => succUX u x)
            (Classical.decPred _) Finset.univ) =
          (Finset.univ : Finset (Fin d → Fin M)).filter (fun x =>
            ∃ A : Finset (Fin q),
              (∀ i, i ∈ A ↔ ∃ e ∈ ask' i (A.filter (fun j => j < i)), x e.1 ∈ e.2) ∧
              ∃ z : Fin B, ((Finset.univ : Finset (Fin d)).filter (fun b =>
                x b ∉ menu' A z b)).card ≤ r) := by
        ext x
        rw [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, succUX]
        constructor <;> rintro ⟨A, hA, z, hz⟩ <;> refine ⟨A, fun i => ?_, z, ?_⟩
        · rw [hA i]
          constructor
          · rintro ⟨e, he, hmem⟩
            exact ⟨(e.1, Finset.univ.filter (fun y : Fin M => e.2 ∈ W (eP y))),
              Finset.mem_image_of_mem _ he, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩
          · rintro ⟨e', he', hmem⟩
            rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
            exact ⟨e, he, (Finset.mem_filter.mp hmem).2⟩
        · have hfeq : (Finset.univ : Finset (Fin d)).filter (fun b => x b ∉ menu' A z b) =
              @Finset.filter (Fin d) (fun b =>
                ¬ ∃ p : {ij : Fin m × Fin m // ij.1 < ij.2},
                  (∀ e ∈ W (eP (x b)), ¬ Disjoint (endsOf e) (endsOf p)) ∧
                  ∃ col : Fin m → Fin 3, (∀ v, col v ≠ menu u A z b v) ∧
                    ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
                      (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf p)))
                (Classical.decPred _) Finset.univ := by
            ext b
            rw [Finset.mem_filter, @Finset.mem_filter _ _ (Classical.decPred _)]
            simp only [Finset.mem_univ, true_and]
            rw [@Finset.mem_filter _ _ (Classical.decPred _)]
            simp only [Finset.mem_univ, true_and]
            constructor
            · rintro hnot ⟨p, hpcov, hpfit⟩
              have hpEq := (hWcov (eP (x b)) p).mp hpcov
              subst hpEq
              exact hnot hpfit
            · intro hnot hfit
              exact hnot ⟨actPair (eP (x b)) p0, (hWcov (eP (x b)) _).mpr rfl, hfit⟩
          rw [hfeq]; exact hz
        · rw [hA i]
          constructor
          · rintro ⟨e', he', hmem⟩
            rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
            exact ⟨e, he, (Finset.mem_filter.mp hmem).2⟩
          · rintro ⟨e, he, hmem⟩
            exact ⟨(e.1, Finset.univ.filter (fun y : Fin M => e.2 ∈ W (eP y))),
              Finset.mem_image_of_mem _ he, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩
        · have hfeq : @Finset.filter (Fin d) (fun b =>
                ¬ ∃ p : {ij : Fin m × Fin m // ij.1 < ij.2},
                  (∀ e ∈ W (eP (x b)), ¬ Disjoint (endsOf e) (endsOf p)) ∧
                  ∃ col : Fin m → Fin 3, (∀ v, col v ≠ menu u A z b v) ∧
                    ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
                      (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf p)))
                (Classical.decPred _) Finset.univ =
              (Finset.univ : Finset (Fin d)).filter (fun b => x b ∉ menu' A z b) := by
            ext b
            rw [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_filter]
            simp only [Finset.mem_univ, true_and, menu']
            rw [@Finset.mem_filter _ _ (Classical.decPred _)]
            simp only [Finset.mem_univ, true_and]
            constructor
            · intro hnot hfit
              exact hnot ⟨actPair (eP (x b)) p0, (hWcov (eP (x b)) _).mpr rfl, hfit⟩
            · rintro hnot ⟨p, hpcov, hpfit⟩
              have hpEq := (hWcov (eP (x b)) p).mp hpcov
              subst hpEq
              exact hnot hpfit
          rw [hfeq]; exact hz
      rw [hSetEq]
      have hkc0 : k * c0 ≤ M := by rw [hMN]; exact Nat.mul_le_mul_right c0 hkN
      have h1 := main_3016 (r := r) hkc0 q d ask' menu' hask' hmenu'
      have h2 : ((Finset.univ : Finset (Fin d → Fin M)).filter (fun x =>
            ∃ A : Finset (Fin q),
              (∀ i, i ∈ A ↔ ∃ e ∈ ask' i (A.filter (fun j => j < i)), x e.1 ∈ e.2) ∧
              ∃ z : Fin B, ((Finset.univ : Finset (Fin d)).filter (fun b =>
                x b ∉ menu' A z b)).card ≤ r)).card ≤
          ∑ j ∈ Finset.range (min d q + 1),
            q.choose j * (4 * c0) ^ j * (B * vol (N * c0) r (k * c0) (d - j)) := by
        refine le_trans h1 (Finset.sum_le_sum (fun j _ => ?_))
        rw [← hMN]
        exact Nat.mul_le_mul_left _ (min_le_right _ _)
      have h3 : k ^ q * ((Finset.univ : Finset (Fin d → Fin M)).filter (fun x =>
            ∃ A : Finset (Fin q),
              (∀ i, i ∈ A ↔ ∃ e ∈ ask' i (A.filter (fun j => j < i)), x e.1 ∈ e.2) ∧
              ∃ z : Fin B, ((Finset.univ : Finset (Fin d)).filter (fun b =>
                x b ∉ menu' A z b)).card ≤ r)).card ≤
          ∑ j ∈ Finset.range (min d q + 1),
            c0 ^ d * B * w * (q.choose j * 4 ^ j * k ^ (q - j)) := by
        calc k ^ q * _
            ≤ k ^ q * ∑ j ∈ Finset.range (min d q + 1),
                q.choose j * (4 * c0) ^ j * (B * vol (N * c0) r (k * c0) (d - j)) :=
              Nat.mul_le_mul_left _ h2
          _ = ∑ j ∈ Finset.range (min d q + 1),
                k ^ q * (q.choose j * (4 * c0) ^ j * (B * vol (N * c0) r (k * c0) (d - j))) :=
              Finset.mul_sum _ _ _
          _ ≤ ∑ j ∈ Finset.range (min d q + 1),
                c0 ^ d * B * w * (q.choose j * 4 ^ j * k ^ (q - j)) := by
              refine Finset.sum_le_sum (fun j hj => ?_)
              have hlt : j < min d q + 1 := Finset.mem_range.mp hj
              have hjd : j ≤ d := by omega
              have hjq : j ≤ q := by omega
              rw [vol_mul_scale, mul_pow 4 c0 j]
              have hc0pow : c0 ^ j * c0 ^ (d - j) = c0 ^ d := by
                rw [← pow_add, show j + (d - j) = d by omega]
              have hkpow : k ^ q = k ^ (q - j) * k ^ j := by
                rw [← pow_add, show (q - j) + j = q by omega]
              have hvolLe : k ^ j * vol N r k (d - j) ≤ w := pow_mul_vol_le N r k d j hjd
              calc k ^ q * (q.choose j * (4 ^ j * c0 ^ j) * (B * (c0 ^ (d - j) * vol N r k (d - j))))
                  = (c0 ^ j * c0 ^ (d - j)) * B * (k ^ j * vol N r k (d - j)) *
                      (q.choose j * 4 ^ j * k ^ (q - j)) := by rw [hkpow]; ring
                _ = c0 ^ d * B * (k ^ j * vol N r k (d - j)) *
                      (q.choose j * 4 ^ j * k ^ (q - j)) := by rw [hc0pow]
                _ ≤ c0 ^ d * B * w * (q.choose j * 4 ^ j * k ^ (q - j)) :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hvolLe)
      have h4 : ∑ j ∈ Finset.range (min d q + 1),
            c0 ^ d * B * w * (q.choose j * 4 ^ j * k ^ (q - j)) ≤
          c0 ^ d * B * w * (k + 4) ^ q := by
        rw [← Finset.mul_sum]
        refine Nat.mul_le_mul_left _ ?_
        calc ∑ j ∈ Finset.range (min d q + 1), q.choose j * 4 ^ j * k ^ (q - j)
            ≤ ∑ j ∈ Finset.range (q + 1), q.choose j * 4 ^ j * k ^ (q - j) :=
              Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.add_le_add_right (min_le_right d q) 1))
          _ = (4 + k) ^ q := by
              rw [add_pow]
              refine Finset.sum_congr rfl (fun j _ => by simp only [Nat.cast_id]; ring)
          _ = (k + 4) ^ q := by rw [add_comm]
      exact le_trans h3 h4
    have hDouble : M ^ d * seeds ≤ 2 * ∑ u : Fin seeds,
        (@Finset.filter (Fin d → Fin M) (fun x => succUX u x)
          (Classical.decPred _) Finset.univ).card := by
      have h1 : M ^ d * seeds ≤ 2 * ∑ x : Fin d → Fin M,
          (@Finset.filter (Fin seeds) (fun u => succUX u x)
            (Classical.decPred _) Finset.univ).card := by
        calc M ^ d * seeds
            = ∑ _x : Fin d → Fin M, seeds := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                  Fintype.card_fin, smul_eq_mul]
          _ ≤ ∑ x : Fin d → Fin M, 2 * (@Finset.filter (Fin seeds) (fun u => succUX u x)
                (Classical.decPred _) Finset.univ).card :=
              Finset.sum_le_sum (fun x _ => hPerX x)
          _ = 2 * ∑ x : Fin d → Fin M, (@Finset.filter (Fin seeds) (fun u => succUX u x)
                (Classical.decPred _) Finset.univ).card := by rw [Finset.mul_sum]
      have hswap : ∑ x : Fin d → Fin M, (@Finset.filter (Fin seeds) (fun u => succUX u x)
            (Classical.decPred _) Finset.univ).card =
          ∑ u : Fin seeds, (@Finset.filter (Fin d → Fin M) (fun x => succUX u x)
            (Classical.decPred _) Finset.univ).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      rwa [hswap] at h1
    have hTotal : (seeds * c0 ^ d) * (N ^ d * k ^ q) ≤ (seeds * c0 ^ d) * (2 * B * w * (k + 4) ^ q) := by
      have hMd : M ^ d = N ^ d * c0 ^ d := by rw [hMN, mul_pow]
      calc (seeds * c0 ^ d) * (N ^ d * k ^ q)
          = k ^ q * (M ^ d * seeds) := by rw [hMd]; ring
        _ ≤ k ^ q * (2 * ∑ u : Fin seeds,
              (@Finset.filter (Fin d → Fin M) (fun x => succUX u x)
                (Classical.decPred _) Finset.univ).card) := Nat.mul_le_mul_left _ hDouble
        _ = 2 * ∑ u : Fin seeds, k ^ q *
              (@Finset.filter (Fin d → Fin M) (fun x => succUX u x)
                (Classical.decPred _) Finset.univ).card := by
              rw [← mul_assoc, mul_comm (k ^ q) 2, mul_assoc, Finset.mul_sum]
        _ ≤ 2 * ∑ _u : Fin seeds, (c0 ^ d * B * w * (k + 4) ^ q) :=
              Nat.mul_le_mul_left 2 (Finset.sum_le_sum (fun u _ => hPerU u))
        _ = (seeds * c0 ^ d) * (2 * B * w * (k + 4) ^ q) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
    have hPos : 0 < seeds * c0 ^ d := Nat.mul_pos hseeds (pow_pos hc0Pos d)
    exact Nat.le_of_mul_le_mul_left hTotal hPos
  · intro hProb
    obtain ⟨ban0, hban0Card⟩ := exists_ban_card_eq_k hm
    let F0 := @Finset.filter {ij : Fin m × Fin m // ij.1 < ij.2} (fun p =>
      ∃ col : Fin m → Fin 3, (∀ z, col z ≠ ban0 z) ∧
        ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
          (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf p)))
      (Classical.decPred _) Finset.univ
    have hF0card : F0.card = k := hban0Card
    let SeedType := Fin B → Fin d → Fin M
    let seeds := Fintype.card SeedType
    have hMpos : 0 < M := Fintype.card_pos_iff.mpr ⟨1⟩
    have hseedsEq : seeds = (M ^ d) ^ B := by
      dsimp only [seeds, SeedType]
      simp [Fintype.card_fin]
    have hseedsPos : 0 < seeds := by
      rw [hseedsEq]
      exact pow_pos (pow_pos hMpos d) B
    let eS : Fin seeds ≃ SeedType := (Fintype.equivFin SeedType).symm
    let ask : Fin seeds → Fin q → Finset (Fin q) → Finset (Fin d × {ij : Fin m × Fin m // ij.1 < ij.2}) :=
      fun _ _ _ => ∅
    let menu : Fin seeds → Finset (Fin q) → Fin B → Fin d → Fin m → Fin 3 :=
      fun u _ z b v => ban0 (eP (eS u z b) v)
    refine ⟨seeds, hseedsPos, ask, menu, fun _ _ _ => by simp [ask], fun X hX => ?_⟩
    let p : Fin d → {ij : Fin m × Fin m // ij.1 < ij.2} := fun b => Classical.choose (hX b)
    have hpCov : ∀ b, ∀ e ∈ X b, ¬ Disjoint (endsOf e) (endsOf (p b)) :=
      fun b => Classical.choose_spec (hX b)
    let Mset : Fin d → Finset (Fin M) := fun b =>
      (Finset.univ : Finset (Fin M)).filter (fun y => actPair (eP y) (p b) ∈ F0)
    have hMsetCard : ∀ b, (Mset b).card = k * c0 := by
      intro b
      rw [hFiberAny (p b) F0, hF0card]
    let GoodOne : Finset (Fin d → Fin M) :=
      (Finset.univ : Finset (Fin d → Fin M)).filter (fun x =>
        ((Finset.univ : Finset (Fin d)).filter (fun b => x b ∉ Mset b)).card ≤ r)
    have hkc0 : k * c0 ≤ M := by rw [hMN]; exact Nat.mul_le_mul_right c0 hkN
    have hGoodOneCard : GoodOne.card = c0 ^ d * w := by
      have h1 : GoodOne.card = vol M r (k * c0) d := card_miss_eq_vol (r := r) hkc0 Mset hMsetCard
      have h2 : vol M r (k * c0) d = c0 ^ d * w := by rw [hMN, vol_mul_scale]
      exact h1.trans h2
    let BadOne : Finset (Fin d → Fin M) := (Finset.univ : Finset (Fin d → Fin M)) \ GoodOne
    have hMd : M ^ d = N ^ d * c0 ^ d := by rw [hMN, mul_pow]
    have hGoodLe : c0 ^ d * w ≤ c0 ^ d * N ^ d := by
      have h1 : GoodOne.card ≤ (Finset.univ : Finset (Fin d → Fin M)).card := Finset.card_le_univ _
      have h2 : (Finset.univ : Finset (Fin d → Fin M)).card = M ^ d := by
        simp [Fintype.card_fin]
      rw [hGoodOneCard, h2, hMd] at h1
      linarith
    have hwLe : w ≤ N ^ d := Nat.le_of_mul_le_mul_left hGoodLe (pow_pos hc0Pos d)
    have hBadOneCard : BadOne.card = c0 ^ d * (N ^ d - w) := by
      have h1 : BadOne.card + GoodOne.card = (Finset.univ : Finset (Fin d → Fin M)).card :=
        Finset.card_sdiff_add_card_eq_card (Finset.subset_univ GoodOne)
      have hcard : (Finset.univ : Finset (Fin d → Fin M)).card = M ^ d := by
        simp [Fintype.card_fin]
      rw [hGoodOneCard, hcard, hMd] at h1
      have h2 : c0 ^ d * (N ^ d - w) + c0 ^ d * w = N ^ d * c0 ^ d := by
        rw [← mul_add, Nat.sub_add_cancel hwLe, mul_comm]
      omega
    let BadAll : Finset SeedType := Fintype.piFinset (fun _ : Fin B => BadOne)
    have hBadAllCard : BadAll.card = (c0 ^ d) ^ B * (N ^ d - w) ^ B := by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          hBadOneCard, mul_pow]
    let GoodAll : Finset SeedType := (Finset.univ : Finset SeedType) \ BadAll
    have hGoodAllBound : seeds ≤ 2 * GoodAll.card := by
      have h1 : GoodAll.card + BadAll.card = seeds := by
        have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ BadAll)
        rw [Finset.card_univ] at h
        exact h
      have hseedsFact : seeds = (c0 ^ d) ^ B * (N ^ d) ^ B := by
        rw [hseedsEq, hMN, mul_pow, mul_pow, mul_comm]
      have h2 : 2 * BadAll.card ≤ seeds := by
        rw [hBadAllCard, hseedsFact]
        calc 2 * ((c0 ^ d) ^ B * (N ^ d - w) ^ B)
            = (c0 ^ d) ^ B * (2 * (N ^ d - w) ^ B) := by ring
          _ ≤ (c0 ^ d) ^ B * (N ^ d) ^ B := Nat.mul_le_mul_left _ hProb
      omega
    have hInj : GoodAll.card ≤ (@Finset.filter (Fin seeds) (fun u =>
        ∃ A : Finset (Fin q),
          (∀ i, i ∈ A ↔ ∃ e ∈ ask u i (A.filter (fun j => j < i)), e.2 ∈ X e.1) ∧
          ∃ z : Fin B, (@Finset.filter (Fin d) (fun b =>
            ¬ ∃ p' : {ij : Fin m × Fin m // ij.1 < ij.2},
              (∀ e ∈ X b, ¬ Disjoint (endsOf e) (endsOf p')) ∧
              ∃ col : Fin m → Fin 3, (∀ v, col v ≠ menu u A z b v) ∧
                ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
                  (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf p')))
            (Classical.decPred _) Finset.univ).card ≤ r)
        (Classical.decPred _) Finset.univ).card := by
      refine Finset.card_le_card_of_injOn (fun s => eS.symm s) ?_ (fun _ _ _ _ h => eS.symm.injective h)
      intro s hs
      have hsNotBad : s ∉ BadAll := (Finset.mem_sdiff.mp hs).2
      have hexZ : ∃ z : Fin B, s z ∈ GoodOne := by
        by_contra hall
        push Not at hall
        apply hsNotBad
        rw [Fintype.mem_piFinset]
        intro z
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hall z⟩
      obtain ⟨z, hzGood⟩ := hexZ
      have hzLe : ((Finset.univ : Finset (Fin d)).filter (fun b => s z b ∉ Mset b)).card ≤ r :=
        (Finset.mem_filter.mp hzGood).2
      refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _, ∅, ?_, z, ?_⟩
      · intro i; simp [ask]
      · refine le_trans (Finset.card_le_card ?_) hzLe
        intro b hb
        have hnot := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hb).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, fun hmem => hnot ?_⟩
        have hact : actPair (eP (s z b)) (p b) ∈ F0 := (Finset.mem_filter.mp hmem).2
        have hfit0 := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hact).2
        have hfit := fits_comp_perm (eP (s z b)) ban0 (p b) hfit0
        refine ⟨p b, hpCov b, ?_⟩
        simpa [menu] using hfit
    omega

lemma pair_eq_endsOf {m : ℕ} (d : DecidableEq (Fin m)) (p : {ij : Fin m × Fin m // ij.1 < ij.2}) :
    @Insert.insert (Fin m) (Finset (Fin m)) (@Finset.instInsert (Fin m) d) p.val.1 {p.val.2} = endsOf p := by
  ext x
  rw [@Finset.mem_insert _ d, Finset.mem_singleton]
  simp only [endsOf, Finset.mem_insert, Finset.mem_singleton]

lemma bridge_3017 {m d q B r : ℕ} (hm : 6 ≤ m)
    (ends' : {ij : Fin m × Fin m // ij.1 < ij.2} → Finset (Fin m))
    (hends : ∀ p, ends' p = endsOf p)
    (dF : ∀ (i : Fin q) (_A : Finset (Fin q)), DecidablePred (fun j : Fin q => j < i))
    (dM : ∀ (seeds : ℕ) (menu : Fin seeds → Finset (Fin q) → Fin B → Fin d → Fin m → Fin 3)
            (X : Fin d → Finset {ij : Fin m × Fin m // ij.1 < ij.2})
            (u : Fin seeds) (A : Finset (Fin q)) (z : Fin B),
      DecidablePred (fun b : Fin d =>
        ¬ ∃ p : {ij : Fin m × Fin m // ij.1 < ij.2},
          (∀ e ∈ X b, ¬ Disjoint (ends' e) (ends' p)) ∧
          ∃ col : Fin m → Fin 3, (∀ v, col v ≠ menu u A z b v) ∧
            ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
              (col e.val.1 = col e.val.2 ↔ Disjoint (ends' e) (ends' p))))
    (dU : ∀ (seeds : ℕ)
            (ask : Fin seeds → Fin q → Finset (Fin q) → Finset (Fin d × {ij : Fin m × Fin m // ij.1 < ij.2}))
            (menu : Fin seeds → Finset (Fin q) → Fin B → Fin d → Fin m → Fin 3)
            (X : Fin d → Finset {ij : Fin m × Fin m // ij.1 < ij.2}),
      DecidablePred (fun u : Fin seeds =>
        ∃ A : Finset (Fin q),
          (∀ i, i ∈ A ↔ ∃ e ∈ ask u i (@Finset.filter (Fin q) (fun j => j < i) (dF i A) A), e.2 ∈ X e.1) ∧
          ∃ z : Fin B, (@Finset.filter (Fin d) _ (dM seeds menu X u A z) Finset.univ).card ≤ r)) :
    let N := m.choose 2
    let k := (m / 2) * (m - m / 2)
    let w := vol N r k d
    let can' := ∃ seeds : ℕ, 0 < seeds ∧
      ∃ (ask : Fin seeds → Fin q → Finset (Fin q) → Finset (Fin d × {ij : Fin m × Fin m // ij.1 < ij.2}))
        (menu : Fin seeds → Finset (Fin q) → Fin B → Fin d → Fin m → Fin 3),
        (∀ u i A, (ask u i A).card ≤ 1) ∧
        ∀ X : Fin d → Finset {ij : Fin m × Fin m // ij.1 < ij.2},
          (∀ b, ∃ p : {ij : Fin m × Fin m // ij.1 < ij.2}, ∀ e ∈ X b, ¬ Disjoint (ends' e) (ends' p)) →
          seeds ≤ 2 * (@Finset.filter (Fin seeds) _ (dU seeds ask menu X) Finset.univ).card
    (can' → N ^ d * k ^ q ≤ 2 * B * w * (k + 4) ^ q) ∧
      (2 * (N ^ d - w) ^ B ≤ (N ^ d) ^ B → can') := by
  have hEq : ends' = endsOf := funext hends
  subst hEq
  dsimp only
  have hMain := main_3017 (d := d) (q := q) (B := B) (r := r) hm
  have hCanIff :
      (∃ seeds : ℕ, 0 < seeds ∧
        ∃ (ask : Fin seeds → Fin q → Finset (Fin q) → Finset (Fin d × {ij : Fin m × Fin m // ij.1 < ij.2}))
          (menu : Fin seeds → Finset (Fin q) → Fin B → Fin d → Fin m → Fin 3),
          (∀ u i A, (ask u i A).card ≤ 1) ∧
          ∀ X : Fin d → Finset {ij : Fin m × Fin m // ij.1 < ij.2},
            (∀ b, ∃ p : {ij : Fin m × Fin m // ij.1 < ij.2}, ∀ e ∈ X b, ¬ Disjoint (endsOf e) (endsOf p)) →
            seeds ≤ 2 * (@Finset.filter (Fin seeds) _ (dU seeds ask menu X) Finset.univ).card) ↔
      (∃ seeds : ℕ, 0 < seeds ∧
        ∃ (ask : Fin seeds → Fin q → Finset (Fin q) → Finset (Fin d × {ij : Fin m × Fin m // ij.1 < ij.2}))
          (menu : Fin seeds → Finset (Fin q) → Fin B → Fin d → Fin m → Fin 3),
          (∀ u i A, (ask u i A).card ≤ 1) ∧
          ∀ X : Fin d → Finset {ij : Fin m × Fin m // ij.1 < ij.2},
            (∀ b, ∃ p : {ij : Fin m × Fin m // ij.1 < ij.2}, ∀ e ∈ X b, ¬ Disjoint (endsOf e) (endsOf p)) →
            seeds ≤ 2 * (@Finset.filter (Fin seeds) (fun u =>
              ∃ A : Finset (Fin q),
                (∀ i, i ∈ A ↔ ∃ e ∈ ask u i (A.filter (fun j => j < i)), e.2 ∈ X e.1) ∧
                ∃ z : Fin B, (@Finset.filter (Fin d) (fun b =>
                  ¬ ∃ p : {ij : Fin m × Fin m // ij.1 < ij.2},
                    (∀ e ∈ X b, ¬ Disjoint (endsOf e) (endsOf p)) ∧
                    ∃ col : Fin m → Fin 3, (∀ v, col v ≠ menu u A z b v) ∧
                      ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
                        (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf p)))
                  (Classical.decPred _) Finset.univ).card ≤ r)
              (Classical.decPred _) Finset.univ).card) := by
    have hcardEq : ∀ (seeds : ℕ)
        (ask : Fin seeds → Fin q → Finset (Fin q) → Finset (Fin d × {ij : Fin m × Fin m // ij.1 < ij.2}))
        (menu : Fin seeds → Finset (Fin q) → Fin B → Fin d → Fin m → Fin 3)
        (X : Fin d → Finset {ij : Fin m × Fin m // ij.1 < ij.2}),
        (@Finset.filter (Fin seeds) _ (dU seeds ask menu X) Finset.univ).card =
        (@Finset.filter (Fin seeds) (fun u =>
          ∃ A : Finset (Fin q),
            (∀ i, i ∈ A ↔ ∃ e ∈ ask u i (A.filter (fun j => j < i)), e.2 ∈ X e.1) ∧
            ∃ z : Fin B, (@Finset.filter (Fin d) (fun b =>
              ¬ ∃ p : {ij : Fin m × Fin m // ij.1 < ij.2},
                (∀ e ∈ X b, ¬ Disjoint (endsOf e) (endsOf p)) ∧
                ∃ col : Fin m → Fin 3, (∀ v, col v ≠ menu u A z b v) ∧
                  ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
                    (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf p)))
              (Classical.decPred _) Finset.univ).card ≤ r)
          (Classical.decPred _) Finset.univ).card := by
      intro seeds ask menu X
      congr 1
      ext u
      rw [@Finset.mem_filter _ _ (dU seeds ask menu X), @Finset.mem_filter _ _ (Classical.decPred _)]
      simp only [Finset.mem_univ, true_and]
      constructor <;> rintro ⟨A, hA, z, hz⟩ <;> refine ⟨A, fun i => ?_, z, ?_⟩
      · have hf : @Finset.filter (Fin q) (fun j => j < i) (dF i A) A = A.filter (fun j => j < i) := by
          ext j; simp only [Finset.mem_filter]
        rw [← hf]; exact hA i
      · rwa [filter_card_congr_dec _ _ (dM seeds menu X u A z) (Classical.decPred _)] at hz
      · have hf : @Finset.filter (Fin q) (fun j => j < i) (dF i A) A = A.filter (fun j => j < i) := by
          ext j; simp only [Finset.mem_filter]
        rw [hf]; exact hA i
      · rwa [filter_card_congr_dec _ _ (Classical.decPred _) (dM seeds menu X u A z)] at hz
    constructor
    · rintro ⟨seeds, hseeds, ask, menu, hask, hX⟩
      refine ⟨seeds, hseeds, ask, menu, hask, fun X hc => ?_⟩
      rw [← hcardEq seeds ask menu X]; exact hX X hc
    · rintro ⟨seeds, hseeds, ask, menu, hask, hX⟩
      refine ⟨seeds, hseeds, ask, menu, hask, fun X hc => ?_⟩
      rw [hcardEq seeds ask menu X]; exact hX X hc
  exact ⟨fun hc => hMain.1 (hCanIff.mp hc), fun hp => hCanIff.mpr (hMain.2 hp)⟩

end PEqualNP.Outside.L_lib_3017

theorem PEqualNP.Outside.L_lib_3017 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m d q B r : ℕ, 6 ≤ m →
  let V := Fin m
  let K := {ij : V × V // ij.1 < ij.2}
  let ends := fun p : K => ({p.val.1, p.val.2} : Finset V)
  let covers := fun (X : Finset K) (p : K) => ∀ e ∈ X, ¬ Disjoint (ends e) (ends p)
  let fits := fun (ban : V → Fin 3) (p : K) =>
    ∃ col : V → Fin 3, (∀ z, col z ≠ ban z) ∧ ∀ e : K,
      (col e.val.1 = col e.val.2 ↔ Disjoint (ends e) (ends p))
  let N := m.choose 2
  let k := (m/2)*(m-m/2)
  let w := ∑ j ∈ Finset.range (min r d + 1), d.choose j * (N-k)^j * k^(d-j)
  let Addr := Fin d × K
  let can := ∃ seeds : ℕ, 0 < seeds ∧
    ∃ (ask : Fin seeds → Fin q → Finset (Fin q) → Finset Addr)
      (menu : Fin seeds → Finset (Fin q) → Fin B → Fin d → V → Fin 3),
      (∀ u i A, (ask u i A).card ≤ 1) ∧
      ∀ X : Fin d → Finset K, (∀ b, ∃ p : K, covers (X b) p) →
        seeds ≤ 2*((Finset.univ : Finset (Fin seeds)).filter (fun u =>
          ∃ A : Finset (Fin q),
            (∀ i, i ∈ A ↔ ∃ e ∈ ask u i (A.filter (fun j => j < i)), e.2 ∈ X e.1) ∧
            ∃ z : Fin B, ((Finset.univ : Finset (Fin d)).filter (fun b =>
              ¬ ∃ p : K, covers (X b) p ∧ fits (menu u A z b) p)).card ≤ r)).card
  (can → N^d * k^q ≤ 2*B*w*(k+4)^q) ∧
    (2*(N^d-w)^B ≤ (N^d)^B → can) := by
  intro m d q B r hm
  exact PEqualNP.Outside.L_lib_3017.bridge_3017 (d := d) (q := q) (B := B) (r := r) hm _
    (fun p => PEqualNP.Outside.L_lib_3017.pair_eq_endsOf _ p)
    (fun _ _ _ => Classical.propDecidable _)
    (fun _ _ _ _ _ _ _ => Classical.propDecidable _)
    (fun _ _ _ _ _ => Classical.propDecidable _)
