import Mathlib

namespace PEqualNP.Outside.L_lib_3016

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

lemma card_filter_le_card_filter_of_imp {α : Type*} {s1 s2 : Finset α}
    {p1 p2 : α → Prop} (d1 : DecidablePred p1) (d2 : DecidablePred p2)
    (h : ∀ x ∈ s1, p1 x → x ∈ s2 ∧ p2 x) :
    (@Finset.filter α p1 d1 s1).card ≤ (@Finset.filter α p2 d2 s2).card := by
  apply Finset.card_le_card
  intro x hx
  have h1 := (@Finset.mem_filter _ _ d1 _ _).mp hx
  exact (@Finset.mem_filter _ _ d2 _ _).mpr (h x h1.1 h1.2)

lemma bridge_3016 {n d q B r g h : ℕ} (hgn : g ≤ n)
    (ask : Fin q → Finset (Fin q) → Finset (Fin d × Finset (Fin n)))
    (menu : Finset (Fin q) → Fin B → Fin d → Finset (Fin n))
    (hask : ∀ i A, (ask i A).card ≤ 1 ∧ ∀ e ∈ ask i A, e.2.card ≤ h)
    (hmenu : ∀ A j b, (menu A j b).card ≤ g)
    (sU : Finset (Fin d → Fin n))
    (dF : ∀ (i : Fin q) (_A : Finset (Fin q)), DecidablePred (fun j : Fin q => j < i))
    (dM : ∀ (A : Finset (Fin q)) (j : Fin B) (x : Fin d → Fin n),
      DecidablePred (fun b : Fin d => x b ∉ menu A j b))
    (dG : DecidablePred (fun x : Fin d → Fin n =>
      ∃ A : Finset (Fin q),
        (∀ i, i ∈ A ↔ ∃ e ∈ ask i (@Finset.filter (Fin q) (fun j => j < i) (dF i A) A), x e.1 ∈ e.2) ∧
        ∃ j : Fin B, (@Finset.filter (Fin d) (fun b => x b ∉ menu A j b) (dM A j x) Finset.univ).card ≤ r)) :
    (@Finset.filter (Fin d → Fin n)
      (fun x : Fin d → Fin n =>
        ∃ A : Finset (Fin q),
          (∀ i, i ∈ A ↔ ∃ e ∈ ask i (@Finset.filter (Fin q) (fun j => j < i) (dF i A) A), x e.1 ∈ e.2) ∧
          ∃ j : Fin B, (@Finset.filter (Fin d) (fun b => x b ∉ menu A j b) (dM A j x) Finset.univ).card ≤ r)
      dG sU).card ≤
      ∑ k ∈ Finset.range (min d q + 1),
        q.choose k * h ^ k * min (n ^ (d - k)) (B * vol n r g (d - k)) := by
  refine le_trans (card_filter_le_card_filter_of_imp dG _ (fun x _ hx => ?_))
    (main_3016 (r := r) hgn q d ask menu hask hmenu)
  refine ⟨Finset.mem_univ x, ?_⟩
  rcases hx with ⟨A, hA, j, hj⟩
  refine ⟨A, fun i => ?_, j, ?_⟩
  · have hf : @Finset.filter (Fin q) (fun j => j < i) (dF i A) A = A.filter (fun j => j < i) := by
      ext u; rw [@Finset.mem_filter _ _ (dF i A), Finset.mem_filter]
    rw [← hf]; exact hA i
  · rwa [filter_card_congr_dec _ _ (dM A j x) _] at hj

end PEqualNP.Outside.L_lib_3016

theorem PEqualNP.Outside.L_lib_3016 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n d q B r g h : ℕ, 0 < g → g ≤ n →
  let Addr := Fin d × Finset (Fin n)
  ∀ (ask : Fin q → Finset (Fin q) → Finset Addr)
    (menu : Finset (Fin q) → Fin B → Fin d → Finset (Fin n)),
    (∀ i A, (ask i A).card ≤ 1 ∧ ∀ e ∈ ask i A, e.2.card ≤ h) →
    (∀ A j b, (menu A j b).card ≤ g) →
    let good := (Finset.univ : Finset (Fin d → Fin n)).filter (fun x =>
      ∃ A : Finset (Fin q),
        (∀ i, i ∈ A ↔ ∃ e ∈ ask i (A.filter (fun j => j < i)), x e.1 ∈ e.2) ∧
        ∃ j : Fin B, ((Finset.univ : Finset (Fin d)).filter (fun b =>
          x b ∉ menu A j b)).card ≤ r)
    let vol := fun k : ℕ => ∑ j ∈ Finset.range (min r k + 1),
      k.choose j * (n-g)^j * g^(k-j)
    good.card ≤ ∑ k ∈ Finset.range (min d q + 1),
      q.choose k * h^k * min (n^(d-k)) (B * vol (d-k)) := by
  intro n d q B r g h _ hgn _ ask menu hask hmenu
  exact PEqualNP.Outside.L_lib_3016.bridge_3016 (r := r) hgn ask menu hask hmenu _
    (fun _ _ _ => Classical.propDecidable _)
    (fun _ _ _ _ => Classical.propDecidable _)
    (fun _ => Classical.propDecidable _)
