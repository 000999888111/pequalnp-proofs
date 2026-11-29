import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2974_aux

open Classical

private def neg3 (x : Fin 3) : Fin 3 :=
  if x = 0 then 0 else if x = 1 then 2 else 1

private lemma fin3_add_self3 (x : Fin 3) : x + x + x = 0 := by
  fin_cases x <;> decide

private lemma fin3_add_neg3 (x : Fin 3) : x + neg3 x = 0 := by
  fin_cases x <;> decide

private lemma fin3_neg3_add (x y : Fin 3) : neg3 x + neg3 y + (x + y) = 0 := by
  fin_cases x <;> fin_cases y <;> decide

private lemma fin3_neg3_inj {x y : Fin 3} (h : neg3 x = neg3 y) : x = y := by
  fin_cases x <;> fin_cases y <;> simp_all [neg3]

private lemma fin3_bin_sum_zero {x y z : Fin 3}
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (hz : z = 0 ∨ z = 1)
    (h : x + y + z = 0) : x = y ∧ y = z := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    simp_all

private lemma fin3_neg_bin_sum_zero {x y z : Fin 3}
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (hz : z = 0 ∨ z = 1)
    (h : neg3 x + neg3 y + neg3 z = 0) : x = y ∧ y = z := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    simp_all [neg3]

private lemma fin3_neg_eq_add {x y : Fin 3}
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1)
    (h : neg3 x = x + y) : x = y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all [neg3]

private lemma fin3_add_neg_zero {x y : Fin 3} (h : x + neg3 y = 0) : x = y := by
  fin_cases x <;> fin_cases y <;> simp_all [neg3]

private lemma fin3_sum_zero_iff_bank (x y z : Fin 3) :
    x + y + z = 0 ↔ (x = y ∧ y = z) ∨ (x ≠ y ∧ x ≠ z ∧ y ≠ z) := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> decide

private def binBit (x j : Nat) : Fin 3 :=
  if (x / 2 ^ j) % 2 = 0 then 0 else 1

private lemma binBit_is01 (x j : Nat) : binBit x j = 0 ∨ binBit x j = 1 := by
  unfold binBit
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma binBit_inj : ∀ L x y : Nat, x < 2 ^ L → y < 2 ^ L →
    (∀ j : Nat, j < L → binBit x j = binBit y j) → x = y := by
  intro L
  induction L with
  | zero =>
    intro x y hx hy _
    simp only [Nat.pow_zero] at hx hy
    omega
  | succ L ih =>
    intro x y hx hy hbit
    have h0 := hbit 0 (Nat.zero_lt_succ L)
    unfold binBit at h0
    simp only [Nat.pow_zero, Nat.div_one] at h0
    have hmod : x % 2 = y % 2 := by
      by_cases hx0 : x % 2 = 0 <;> by_cases hy0 : y % 2 = 0 <;> simp [hx0, hy0] at h0 <;> omega
    have hdiv : x / 2 = y / 2 := by
      apply ih (x / 2) (y / 2)
      · rw [Nat.pow_succ] at hx; omega
      · rw [Nat.pow_succ] at hy; omega
      · intro j hj
        have hstep := hbit (j + 1) (Nat.succ_lt_succ hj)
        have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
        unfold binBit at hstep ⊢
        simp_rw [Nat.div_div_eq_div_mul, ← hpow]
        exact hstep
    omega

private lemma isLegal_of_card_le_two {L : Nat} (B : Finset (Fin L → Fin 3)) (hB : B.card ≤ 2) :
    ∀ i : Fin L, (∀ u ∈ B, ∀ v ∈ B, u i = v i) ∨
      (∀ u ∈ B, ∀ v ∈ B, u i = v i → u = v) := by
  intro i
  by_cases hconst : ∀ u ∈ B, ∀ v ∈ B, u i = v i
  · exact Or.inl hconst
  · right
    push_neg at hconst
    obtain ⟨u0, hu0, v0, hv0, hne_i⟩ := hconst
    have hu0v0 : u0 ≠ v0 := fun h => hne_i (congrArg (fun f => f i) h)
    have hBeq : ({u0, v0} : Finset (Fin L → Fin 3)) = B := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact hu0
        · rw [Finset.mem_singleton.mp hw]; exact hv0
      · rw [Finset.card_pair hu0v0]; exact hB
    intro u hu v hv hui
    rw [← hBeq] at hu hv
    rcases Finset.mem_insert.mp hu with rfl | hu
    · rcases Finset.mem_insert.mp hv with rfl | hv
      · rfl
      · rw [Finset.mem_singleton.mp hv] at hui; exact absurd hui hne_i
    · rw [Finset.mem_singleton.mp hu] at hui ⊢
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact absurd hui.symm hne_i
      · rw [Finset.mem_singleton.mp hv]

private lemma isLegal_card_le_three {L : Nat} (B : Finset (Fin L → Fin 3))
    (hleg : ∀ i : Fin L, (∀ u ∈ B, ∀ v ∈ B, u i = v i) ∨
      (∀ u ∈ B, ∀ v ∈ B, u i = v i → u = v)) : B.card ≤ 3 := by
  by_cases h1 : B.card ≤ 1
  · omega
  · have h2 : 1 < B.card := by omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h2
    have hdiff : ∃ i : Fin L, u i ≠ v i := by
      by_contra hall
      push_neg at hall
      exact huv (funext hall)
    obtain ⟨i, hi⟩ := hdiff
    rcases hleg i with hconst | hinj
    · exact absurd (hconst u hu v hv) hi
    · have hcard : B.card = (B.image (fun w => w i)).card :=
        (Finset.card_image_of_injOn (fun x hx y hy hxy => hinj x hx y hy hxy)).symm
      rw [hcard]
      calc (B.image (fun w => w i)).card ≤ (Finset.univ : Finset (Fin 3)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = 3 := by simp

private lemma isLegal_card_three_sum_zero {L : Nat} (B : Finset (Fin L → Fin 3))
    (hleg : ∀ i : Fin L, (∀ u ∈ B, ∀ v ∈ B, u i = v i) ∨
      (∀ u ∈ B, ∀ v ∈ B, u i = v i → u = v))
    (h3 : B.card = 3) : B.sum (fun w => w) = 0 := by
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp h3
  funext i
  rw [Finset.sum_apply]
  have hsum : ({u, v, w} : Finset (Fin L → Fin 3)).sum (fun f => f i) = u i + v i + w i := by
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, add_assoc]
    · simp [hvw]
    · simp [huv, huw]
  rw [hsum, Pi.zero_apply, fin3_sum_zero_iff_bank]
  rcases hleg i with hconst | hinj
  · left
    exact ⟨hconst u (by simp) v (by simp), hconst v (by simp) w (by simp)⟩
  · right
    refine ⟨fun h => huv (hinj u (by simp) v (by simp) h),
      fun h => huw (hinj u (by simp) w (by simp) h),
      fun h => hvw (hinj v (by simp) w (by simp) h)⟩

private lemma line_isLegal {L : Nat} (u v w : Fin L → Fin 3)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hsum : u + v + w = 0) :
    ∀ i : Fin L, (∀ x ∈ ({u, v, w} : Finset _), ∀ y ∈ ({u, v, w} : Finset _), x i = y i) ∨
      (∀ x ∈ ({u, v, w} : Finset _), ∀ y ∈ ({u, v, w} : Finset _), x i = y i → x = y) := by
  intro i
  have hi : u i + v i + w i = 0 := by
    have := congrFun hsum i
    simpa [Pi.add_apply] using this
  rcases (fin3_sum_zero_iff_bank (u i) (v i) (w i)).mp hi with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · left
    intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp_all
  · right
    intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp_all

private abbrev WLen (k h r : Nat) : Nat := 1 + max (k + h + 2) (r + 1)
private abbrev Word (k h r : Nat) : Type := Fin (WLen k h r) → Fin 3
private abbrev Idx (n m r : Nat) : Type := (Fin n × Fin 3) ⊕ ((Fin m × Fin 4) ⊕ Fin (2 ^ (r + 1)))

private def mkNonPad (k h r : Nat) (vblk eblk : Nat → Fin 3) (α β : Fin 3) : Word k h r :=
  fun i =>
    if i.val = 0 then 0
    else if i.val < 1 + k then vblk (i.val - 1)
    else if i.val < 1 + k + h then eblk (i.val - (1 + k))
    else if i.val = 1 + k + h then α
    else if i.val = 1 + k + h + 1 then β
    else 0

private def mkPad (k h r : Nat) (j : Fin (2 ^ (r + 1))) : Word k h r :=
  fun i =>
    if i.val = 0 then 1
    else if i.val < 1 + (r + 1) then binBit j.val (i.val - 1)
    else 0

private def edgeCode (n m k h r : Nat) (a : Fin m × Bool → Fin n × Fin 3)
    (z : Fin m × Fin 4) : Word k h r :=
  let e := z.1
  let s := z.2
  let v0 := (a (e, false)).1
  let t0 := (a (e, false)).2
  let v1 := (a (e, true)).1
  let t1 := (a (e, true)).2
  if s.val = 0 then
    mkNonPad k h r (fun j => neg3 (binBit v0.val j)) (fun j => neg3 (binBit e.val j)) 2 (neg3 t0)
  else if s.val = 1 then
    mkNonPad k h r (fun j => neg3 (binBit v1.val j)) (fun j => neg3 (binBit e.val j)) 2 (neg3 t1)
  else if s.val = 2 then
    mkNonPad k h r (fun _ => 0) (binBit e.val) 1 0
  else
    mkNonPad k h r (fun j => binBit v0.val j + binBit v1.val j)
      (fun j => neg3 (binBit e.val j)) 2 (t0 + t1)

private def code (n m k h r : Nat) (a : Fin m × Bool → Fin n × Fin 3) :
    Idx n m r → Word k h r :=
  Sum.elim
    (fun vt => mkNonPad k h r (binBit vt.1.val) (fun _ => 0) 0 vt.2)
    (Sum.elim (edgeCode n m k h r a) (mkPad k h r))

private def iTag (k h r : Nat) : Fin (WLen k h r) := ⟨0, by unfold WLen; omega⟩
private def iAlpha (k h r : Nat) : Fin (WLen k h r) := ⟨1 + k + h, by unfold WLen; omega⟩
private def iBeta (k h r : Nat) : Fin (WLen k h r) := ⟨1 + k + h + 1, by unfold WLen; omega⟩
private def iV (k h r : Nat) (j : Nat) (hj : j < k) : Fin (WLen k h r) :=
  ⟨1 + j, by unfold WLen; omega⟩
private def iE (k h r : Nat) (j : Nat) (hj : j < h) : Fin (WLen k h r) :=
  ⟨1 + k + j, by unfold WLen; omega⟩
private def iP (k h r : Nat) (j : Nat) (hj : j < r + 1) : Fin (WLen k h r) :=
  ⟨1 + j, by unfold WLen; omega⟩

private lemma mkNonPad_tag (k h r : Nat) (vb eb : Nat → Fin 3) (α β : Fin 3) :
    mkNonPad k h r vb eb α β (iTag k h r) = 0 := by
  simp [mkNonPad, iTag]

private lemma mkPad_tag (k h r : Nat) (j : Fin (2 ^ (r + 1))) :
    mkPad k h r j (iTag k h r) = 1 := by
  simp [mkPad, iTag]

private lemma mkNonPad_alpha (k h r : Nat) (vb eb : Nat → Fin 3) (α β : Fin 3) :
    mkNonPad k h r vb eb α β (iAlpha k h r) = α := by
  unfold mkNonPad iAlpha
  have h1 : ¬ (1 + k + h = 0) := by omega
  have h2 : ¬ (1 + k + h < 1 + k) := by omega
  have h3 : ¬ (1 + k + h < 1 + k + h) := by omega
  simp [h1, h2, h3]

private lemma mkNonPad_beta (k h r : Nat) (vb eb : Nat → Fin 3) (α β : Fin 3) :
    mkNonPad k h r vb eb α β (iBeta k h r) = β := by
  unfold mkNonPad iBeta
  have h1 : ¬ (1 + k + h + 1 = 0) := by omega
  have h2 : ¬ (1 + k + h + 1 < 1 + k) := by omega
  have h3 : ¬ (1 + k + h + 1 < 1 + k + h) := by omega
  have h4 : ¬ (1 + k + h + 1 = 1 + k + h) := by omega
  simp [h1, h2, h3, h4]

private lemma mkNonPad_V (k h r : Nat) (vb eb : Nat → Fin 3) (α β : Fin 3)
    (j : Nat) (hj : j < k) :
    mkNonPad k h r vb eb α β (iV k h r j hj) = vb j := by
  unfold mkNonPad iV
  have h1 : ¬ (1 + j = 0) := by omega
  have h2 : 1 + j < 1 + k := by omega
  have h3 : 1 + j - 1 = j := by omega
  simp [h1, h2, h3]

private lemma mkNonPad_E (k h r : Nat) (vb eb : Nat → Fin 3) (α β : Fin 3)
    (j : Nat) (hj : j < h) :
    mkNonPad k h r vb eb α β (iE k h r j hj) = eb j := by
  unfold mkNonPad iE
  have h1 : ¬ (1 + k + j = 0) := by omega
  have h2 : ¬ (1 + k + j < 1 + k) := by omega
  have h3 : 1 + k + j < 1 + k + h := by omega
  have h4 : 1 + k + j - (1 + k) = j := by omega
  simp [h1, h2, h3, h4]

private lemma mkPad_P (k h r : Nat) (x : Fin (2 ^ (r + 1))) (j : Nat) (hj : j < r + 1) :
    mkPad k h r x (iP k h r j hj) = binBit x.val j := by
  unfold mkPad iP
  have h1 : ¬ (1 + j = 0) := by omega
  have h2 : 1 + j < 1 + (r + 1) := by omega
  have h3 : 1 + j - 1 = j := by omega
  simp [h1, h2, h3]

private lemma set_eq_fin3 {α : Type*} [DecidableEq α] (f : Fin 3 → α) (t1 t2 t3 : Fin 3)
    (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3) :
    ({f t1, f t2, f t3} : Finset α) = {f 0, f 1, f 2} := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  fin_cases t1 <;> fin_cases t2 <;> fin_cases t3 <;>
    (try simp_all; done) <;> tauto

private lemma set_eq_fin4_013 {α : Type*} [DecidableEq α] (f : Fin 4 → α) (s1 s2 s3 : Fin 4)
    (h1 : s1.val ≠ 2) (h2 : s2.val ≠ 2) (h3 : s3.val ≠ 2)
    (h12 : s1 ≠ s2) (h13 : s1 ≠ s3) (h23 : s2 ≠ s3) :
    ({f s1, f s2, f s3} : Finset α) = {f 0, f 1, f 3} := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  fin_cases s1 <;> fin_cases s2 <;> fin_cases s3 <;>
    (try simp_all; done) <;> tauto

private lemma set3_swap23 {α : Type*} [DecidableEq α] (x y z : α) :
    ({x, y, z} : Finset α) = {x, z, y} := by ext w; simp; tauto

private lemma set3_swap12 {α : Type*} [DecidableEq α] (x y z : α) :
    ({x, y, z} : Finset α) = {y, x, z} := by ext w; simp; tauto

private lemma set3_rotL {α : Type*} [DecidableEq α] (x y z : α) :
    ({x, y, z} : Finset α) = {y, z, x} := by ext w; simp; tauto

private lemma set3_rotR {α : Type*} [DecidableEq α] (x y z : α) :
    ({x, y, z} : Finset α) = {z, x, y} := by ext w; simp; tauto

private lemma fin4_has_three (s1 s2 s3 : Fin 4)
    (h1 : s1.val ≠ 2) (h2 : s2.val ≠ 2) (h3 : s3.val ≠ 2)
    (h12 : s1 ≠ s2) (h13 : s1 ≠ s3) (h23 : s2 ≠ s3) :
    s1 = 3 ∨ s2 = 3 ∨ s3 = 3 := by
  fin_cases s1 <;> fin_cases s2 <;> fin_cases s3 <;> simp_all

private lemma set3_rev {α : Type*} [DecidableEq α] (x y z : α) :
    ({x, y, z} : Finset α) = {z, y, x} := by ext w; simp; tauto

private lemma code_alpha_vert (n m k h r : Nat) (a : Fin m × Bool → Fin n × Fin 3)
    (vt : Fin n × Fin 3) :
    code n m k h r a (Sum.inl vt) (iAlpha k h r) = 0 := by
  simp only [code, Sum.elim_inl]
  exact mkNonPad_alpha k h r _ _ _ _

private lemma code_alpha_edge (n m k h r : Nat) (a : Fin m × Bool → Fin n × Fin 3)
    (e : Fin m) (s : Fin 4) :
    code n m k h r a (Sum.inr (Sum.inl (e, s))) (iAlpha k h r) = if s.val = 2 then 1 else 2 := by
  simp only [code, Sum.elim_inr, Sum.elim_inl, edgeCode]
  fin_cases s <;> simp [mkNonPad_alpha]

private lemma code_inj (n m k h r : Nat) (hn : n ≤ 2 ^ k) (hm : m ≤ 2 ^ h)
    (a : Fin m × Bool → Fin n × Fin 3) (ha_ne : ∀ e, (a (e, false)).1 ≠ (a (e, true)).1) :
    Function.Injective (code n m k h r a) := by
  intro x y hxy
  have htag : code n m k h r a x (iTag k h r) = code n m k h r a y (iTag k h r) :=
    congrFun hxy (iTag k h r)
  rcases x with ⟨v1, t1⟩ | (⟨e1, s1⟩ | p1) <;> rcases y with ⟨v2, t2⟩ | (⟨e2, s2⟩ | p2)
  · have hv : v1 = v2 := by
      apply Fin.ext
      apply binBit_inj k v1.val v2.val (lt_of_lt_of_le v1.isLt hn) (lt_of_lt_of_le v2.isLt hn)
      intro j hj
      have := congrFun hxy (iV k h r j hj)
      simpa [code, mkNonPad_V] using this
    have ht : t1 = t2 := by
      have := congrFun hxy (iBeta k h r)
      simpa [code, mkNonPad_beta] using this
    subst hv; subst ht; rfl
  · have ha := congrFun hxy (iAlpha k h r)
    rw [code_alpha_vert, code_alpha_edge] at ha
    split_ifs at ha <;> cases ha
  · simp only [code, Sum.elim_inl, Sum.elim_inr, mkNonPad_tag, mkPad_tag] at htag
    cases htag
  · have ha := congrFun hxy (iAlpha k h r)
    rw [code_alpha_vert, code_alpha_edge] at ha
    split_ifs at ha <;> cases ha
  · have ha := congrFun hxy (iAlpha k h r)
    rw [code_alpha_edge, code_alpha_edge] at ha
    have he : e1 = e2 := by
      apply Fin.ext
      apply binBit_inj h e1.val e2.val (lt_of_lt_of_le e1.isLt hm) (lt_of_lt_of_le e2.isLt hm)
      intro j hj
      have hEj := congrFun hxy (iE k h r j hj)
      fin_cases s1 <;> fin_cases s2 <;>
        simp [code, edgeCode, mkNonPad_E] at ha hEj ⊢
      all_goals first | exact hEj | exact fin3_neg3_inj hEj
    subst he
    have hs : s1 = s2 := by
      have h30 : (3 : Nat) ≠ 0 := by decide
      have h31 : (3 : Nat) ≠ 1 := by decide
      have h32 : (3 : Nat) ≠ 2 := by decide
      fin_cases s1 <;> fin_cases s2
      all_goals try rfl
      all_goals try (simp at ha; done)
      all_goals
        exfalso
        apply ha_ne e1
        apply Fin.ext
        apply binBit_inj k (a (e1, false)).1.val (a (e1, true)).1.val
          (lt_of_lt_of_le (a (e1, false)).1.isLt hn) (lt_of_lt_of_le (a (e1, true)).1.isLt hn)
        intro j hj
        have hVj := congrFun hxy (iV k h r j hj)
        simp only [code, Sum.elim_inr, Sum.elim_inl, edgeCode,
          Fin.val_zero, Fin.val_one, Fin.val_two, h30, h31, h32,
          ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, mkNonPad_V] at hVj
      · exact fin3_neg3_inj hVj
      · exact fin3_neg_eq_add (binBit_is01 _ j) (binBit_is01 _ j) hVj
      · exact (fin3_neg3_inj hVj).symm
      · rw [add_comm] at hVj
        exact (fin3_neg_eq_add (binBit_is01 _ j) (binBit_is01 _ j) hVj).symm
      · exact fin3_neg_eq_add (binBit_is01 _ j) (binBit_is01 _ j) hVj.symm
      · rw [add_comm] at hVj
        exact (fin3_neg_eq_add (binBit_is01 _ j) (binBit_is01 _ j) hVj.symm).symm
    subst hs; rfl
  · simp only [code, Sum.elim_inr, Sum.elim_inl, edgeCode, mkPad_tag] at htag
    split_ifs at htag <;> (rw [mkNonPad_tag] at htag; cases htag)
  · simp only [code, Sum.elim_inl, Sum.elim_inr, mkNonPad_tag, mkPad_tag] at htag
    cases htag
  · simp only [code, Sum.elim_inr, Sum.elim_inl, edgeCode, mkPad_tag] at htag
    split_ifs at htag <;> (rw [mkNonPad_tag] at htag; cases htag)
  · have hp : p1 = p2 := by
      apply Fin.ext
      apply binBit_inj (r + 1) p1.val p2.val p1.isLt p2.isLt
      intro j hj
      have := congrFun hxy (iP k h r j hj)
      simpa [code, mkPad_P] using this
    subst hp; rfl

-- Canonical lines
private def lineV (n m k h r : Nat) (a : Fin m × Bool → Fin n × Fin 3) (v : Fin n) :
    Finset (Word k h r) :=
  {code n m k h r a (Sum.inl (v, 0)),
   code n m k h r a (Sum.inl (v, 1)),
   code n m k h r a (Sum.inl (v, 2))}

private def lineE0 (n m k h r : Nat) (a : Fin m × Bool → Fin n × Fin 3) (e : Fin m) :
    Finset (Word k h r) :=
  {code n m k h r a (Sum.inl (a (e, false))),
   code n m k h r a (Sum.inr (Sum.inl (e, 0))),
   code n m k h r a (Sum.inr (Sum.inl (e, 2)))}

private def lineE1 (n m k h r : Nat) (a : Fin m × Bool → Fin n × Fin 3) (e : Fin m) :
    Finset (Word k h r) :=
  {code n m k h r a (Sum.inl (a (e, true))),
   code n m k h r a (Sum.inr (Sum.inl (e, 1))),
   code n m k h r a (Sum.inr (Sum.inl (e, 2)))}

private def lineOff (n m k h r : Nat) (a : Fin m × Bool → Fin n × Fin 3) (e : Fin m) :
    Finset (Word k h r) :=
  {code n m k h r a (Sum.inr (Sum.inl (e, 0))),
   code n m k h r a (Sum.inr (Sum.inl (e, 1))),
   code n m k h r a (Sum.inr (Sum.inl (e, 3)))}

private lemma sum_lineV (n m k h r : Nat) (a : Fin m × Bool → Fin n × Fin 3) (v : Fin n) :
    code n m k h r a (Sum.inl (v, 0)) + code n m k h r a (Sum.inl (v, 1)) +
      code n m k h r a (Sum.inl (v, 2)) = 0 := by
  funext i
  simp only [Pi.add_apply, Pi.zero_apply, code, Sum.elim_inl, mkNonPad]
  split_ifs
  · decide
  · exact fin3_add_self3 _
  · decide
  · decide
  · decide
  · decide

private lemma sum_lineE0 (n m k h r : Nat) (a : Fin m × Bool → Fin n × Fin 3) (e : Fin m) :
    code n m k h r a (Sum.inl (a (e, false))) + code n m k h r a (Sum.inr (Sum.inl (e, 0))) +
      code n m k h r a (Sum.inr (Sum.inl (e, 2))) = 0 := by
  funext i
  simp only [Pi.add_apply, Pi.zero_apply, code, Sum.elim_inl, Sum.elim_inr, edgeCode,
    Fin.val_zero, Fin.val_two, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, mkNonPad]
  split_ifs
  · decide
  · rw [fin3_add_neg3, zero_add]
  · rw [zero_add, add_comm, fin3_add_neg3]
  · decide
  · rw [fin3_add_neg3, zero_add]
  · decide

private lemma sum_lineE1 (n m k h r : Nat) (a : Fin m × Bool → Fin n × Fin 3) (e : Fin m) :
    code n m k h r a (Sum.inl (a (e, true))) + code n m k h r a (Sum.inr (Sum.inl (e, 1))) +
      code n m k h r a (Sum.inr (Sum.inl (e, 2))) = 0 := by
  funext i
  simp only [Pi.add_apply, Pi.zero_apply, code, Sum.elim_inl, Sum.elim_inr, edgeCode,
    Fin.val_one, Fin.val_two, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
    mkNonPad]
  split_ifs
  · decide
  · rw [fin3_add_neg3, zero_add]
  · rw [zero_add, add_comm, fin3_add_neg3]
  · decide
  · rw [fin3_add_neg3, zero_add]
  · decide

private lemma sum_lineOff (n m k h r : Nat) (a : Fin m × Bool → Fin n × Fin 3) (e : Fin m) :
    code n m k h r a (Sum.inr (Sum.inl (e, 0))) + code n m k h r a (Sum.inr (Sum.inl (e, 1))) +
      code n m k h r a (Sum.inr (Sum.inl (e, 3))) = 0 := by
  funext i
  have h30 : ((3 : Fin 4).val) ≠ 0 := by decide
  have h31 : ((3 : Fin 4).val) ≠ 1 := by decide
  have h32 : ((3 : Fin 4).val) ≠ 2 := by decide
  simp only [Pi.add_apply, Pi.zero_apply, code, Sum.elim_inr, Sum.elim_inl, edgeCode,
    Fin.val_zero, Fin.val_one, h30, h31, h32, ↓reduceIte, one_ne_zero, mkNonPad]
  split_ifs
  · decide
  · exact fin3_neg3_add _ _
  · exact fin3_add_self3 _
  · decide
  · exact fin3_neg3_add _ _
  · decide

private lemma lineV_card (n m k h r : Nat) (hn : n ≤ 2 ^ k) (hm : m ≤ 2 ^ h)
    (a : Fin m × Bool → Fin n × Fin 3) (ha_ne : ∀ e, (a (e, false)).1 ≠ (a (e, true)).1)
    (v : Fin n) : (lineV n m k h r a v).card = 3 := by
  have hinj := code_inj n m k h r hn hm a ha_ne
  unfold lineV
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hinj.eq_iff]
  · simp [hinj.eq_iff]

private lemma lineE0_card (n m k h r : Nat) (hn : n ≤ 2 ^ k) (hm : m ≤ 2 ^ h)
    (a : Fin m × Bool → Fin n × Fin 3) (ha_ne : ∀ e, (a (e, false)).1 ≠ (a (e, true)).1)
    (e : Fin m) : (lineE0 n m k h r a e).card = 3 := by
  have hinj := code_inj n m k h r hn hm a ha_ne
  unfold lineE0
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hinj.eq_iff]
  · simp [hinj.eq_iff]

private lemma lineE1_card (n m k h r : Nat) (hn : n ≤ 2 ^ k) (hm : m ≤ 2 ^ h)
    (a : Fin m × Bool → Fin n × Fin 3) (ha_ne : ∀ e, (a (e, false)).1 ≠ (a (e, true)).1)
    (e : Fin m) : (lineE1 n m k h r a e).card = 3 := by
  have hinj := code_inj n m k h r hn hm a ha_ne
  unfold lineE1
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hinj.eq_iff]
  · simp [hinj.eq_iff]

private lemma lineOff_card (n m k h r : Nat) (hn : n ≤ 2 ^ k) (hm : m ≤ 2 ^ h)
    (a : Fin m × Bool → Fin n × Fin 3) (ha_ne : ∀ e, (a (e, false)).1 ≠ (a (e, true)).1)
    (e : Fin m) : (lineOff n m k h r a e).card = 3 := by
  have hinj := code_inj n m k h r hn hm a ha_ne
  unfold lineOff
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hinj.eq_iff]
  · simp [hinj.eq_iff]

private lemma lineV_legal (n m k h r : Nat) (hn : n ≤ 2 ^ k) (hm : m ≤ 2 ^ h)
    (a : Fin m × Bool → Fin n × Fin 3) (ha_ne : ∀ e, (a (e, false)).1 ≠ (a (e, true)).1)
    (v : Fin n) :
    ∀ i : Fin (WLen k h r),
      (∀ u ∈ lineV n m k h r a v, ∀ w ∈ lineV n m k h r a v, u i = w i) ∨
      (∀ u ∈ lineV n m k h r a v, ∀ w ∈ lineV n m k h r a v, u i = w i → u = w) := by
  have hinj := code_inj n m k h r hn hm a ha_ne
  exact line_isLegal _ _ _ (by simp [hinj.eq_iff]) (by simp [hinj.eq_iff]) (by simp [hinj.eq_iff])
    (sum_lineV n m k h r a v)

private lemma lineE0_legal (n m k h r : Nat) (hn : n ≤ 2 ^ k) (hm : m ≤ 2 ^ h)
    (a : Fin m × Bool → Fin n × Fin 3) (ha_ne : ∀ e, (a (e, false)).1 ≠ (a (e, true)).1)
    (e : Fin m) :
    ∀ i : Fin (WLen k h r),
      (∀ u ∈ lineE0 n m k h r a e, ∀ w ∈ lineE0 n m k h r a e, u i = w i) ∨
      (∀ u ∈ lineE0 n m k h r a e, ∀ w ∈ lineE0 n m k h r a e, u i = w i → u = w) := by
  have hinj := code_inj n m k h r hn hm a ha_ne
  exact line_isLegal _ _ _ (by simp [hinj.eq_iff]) (by simp [hinj.eq_iff]) (by simp [hinj.eq_iff])
    (sum_lineE0 n m k h r a e)

private lemma lineE1_legal (n m k h r : Nat) (hn : n ≤ 2 ^ k) (hm : m ≤ 2 ^ h)
    (a : Fin m × Bool → Fin n × Fin 3) (ha_ne : ∀ e, (a (e, false)).1 ≠ (a (e, true)).1)
    (e : Fin m) :
    ∀ i : Fin (WLen k h r),
      (∀ u ∈ lineE1 n m k h r a e, ∀ w ∈ lineE1 n m k h r a e, u i = w i) ∨
      (∀ u ∈ lineE1 n m k h r a e, ∀ w ∈ lineE1 n m k h r a e, u i = w i → u = w) := by
  have hinj := code_inj n m k h r hn hm a ha_ne
  exact line_isLegal _ _ _ (by simp [hinj.eq_iff]) (by simp [hinj.eq_iff]) (by simp [hinj.eq_iff])
    (sum_lineE1 n m k h r a e)

private lemma lineOff_legal (n m k h r : Nat) (hn : n ≤ 2 ^ k) (hm : m ≤ 2 ^ h)
    (a : Fin m × Bool → Fin n × Fin 3) (ha_ne : ∀ e, (a (e, false)).1 ≠ (a (e, true)).1)
    (e : Fin m) :
    ∀ i : Fin (WLen k h r),
      (∀ u ∈ lineOff n m k h r a e, ∀ w ∈ lineOff n m k h r a e, u i = w i) ∨
      (∀ u ∈ lineOff n m k h r a e, ∀ w ∈ lineOff n m k h r a e, u i = w i → u = w) := by
  have hinj := code_inj n m k h r hn hm a ha_ne
  exact line_isLegal _ _ _ (by simp [hinj.eq_iff]) (by simp [hinj.eq_iff]) (by simp [hinj.eq_iff])
    (sum_lineOff n m k h r a e)

private def activePred (n m r : Nat) (on : Fin m → Bool) (d : Nat) : Idx n m r → Bool :=
  Sum.elim (fun _ => true)
    (Sum.elim (fun z : Fin m × Fin 4 =>
      decide (z.2 < 2) || (if on z.1 then decide (z.2 = 2) else decide (z.2 = 3)))
      (fun j : Fin (2 ^ (r + 1)) => decide (j.val < d)))

private lemma activeI_card (n m r : Nat) (on : Fin m → Bool) (d : Nat) (hd : d ≤ 2 ^ (r + 1)) :
    (Finset.univ.filter (fun i : Idx n m r => activePred n m r on d i = true)).card =
      3 * n + 3 * m + d := by
  have h1 : (Finset.univ.filter (fun i : Idx n m r => activePred n m r on d i = true)).card =
      (Finset.univ.filter (fun _ : Fin n × Fin 3 => true)).card +
      ((Finset.univ.filter (fun z : Fin m × Fin 4 =>
        (decide (z.2 < 2) || (if on z.1 then decide (z.2 = 2) else decide (z.2 = 3))) = true)).card +
       (Finset.univ.filter (fun j : Fin (2 ^ (r + 1)) => decide (j.val < d) = true)).card) := by
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_filter]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    rfl
  rw [h1]
  have hc1 : (Finset.univ.filter (fun _ : Fin n × Fin 3 => true)).card = 3 * n := by
    simp [Nat.mul_comm]
  have hc2 : (Finset.univ.filter (fun z : Fin m × Fin 4 =>
      (decide (z.2 < 2) || (if on z.1 then decide (z.2 = 2) else decide (z.2 = 3))) = true)).card =
      3 * m := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    have hrow : ∀ e : Fin m, ∑ s : Fin 4,
        (if (decide (s < 2) || (if on e then decide (s = 2) else decide (s = 3))) = true then 1 else 0) = 3 := by
      intro e
      cases hon : on e <;> decide
    simp_rw [hrow]
    simp [Nat.mul_comm]
  have hc3 : (Finset.univ.filter (fun j : Fin (2 ^ (r + 1)) => decide (j.val < d) = true)).card = d := by
    have hbij : (Finset.univ.filter (fun j : Fin (2 ^ (r + 1)) => decide (j.val < d) = true)) =
        (Finset.univ : Finset (Fin d)).image (fun t => ⟨t.val, lt_of_lt_of_le t.isLt hd⟩) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, Finset.mem_image]
      constructor
      · intro hlt
        exact ⟨⟨j.val, hlt⟩, rfl⟩
      · rintro ⟨t, rfl⟩
        exact t.isLt
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro x y hxy
      exact Fin.ext (by simpa using congrArg Fin.val hxy)
  omega

-- Helper to classify an ordered triple (alpha = 0, 1, 2)
private lemma classify_012 (n m k h r : Nat) (hn : n ≤ 2 ^ k) (hm : m ≤ 2 ^ h)
    (a : Fin m × Bool → Fin n × Fin 3) (on : Fin m → Bool) (d : Nat)
    (i1 i2 i3 : Idx n m r)
    (h1 : activePred n m r on d i1 = true)
    (h2 : activePred n m r on d i2 = true)
    (h3 : activePred n m r on d i3 = true)
    (v : Fin n) (t : Fin 3) (hi1 : i1 = Sum.inl (v, t))
    (e2 : Fin m) (hi2 : i2 = Sum.inr (Sum.inl (e2, 2)))
    (e3 : Fin m) (s3 : Fin 4) (hi3 : i3 = Sum.inr (Sum.inl (e3, s3))) (hs3ne : s3.val ≠ 2)
    (hsum : code n m k h r a i1 + code n m k h r a i2 + code n m k h r a i3 = 0) :
    on e2 = true ∧
      ((({code n m k h r a i1, code n m k h r a i2, code n m k h r a i3} : Finset _) =
          lineE0 n m k h r a e2) ∨
       (({code n m k h r a i1, code n m k h r a i2, code n m k h r a i3} : Finset _) =
          lineE1 n m k h r a e2)) := by
  subst hi1 hi2 hi3
  have hon2 : on e2 = true := by
    simp only [activePred, Sum.elim_inr, Sum.elim_inl] at h2
    cases hon : on e2 <;> simp [hon] at h2
    rfl
  have he23 : e2 = e3 := by
    apply Fin.ext
    apply binBit_inj h e2.val e3.val (lt_of_lt_of_le e2.isLt hm) (lt_of_lt_of_le e3.isLt hm)
    intro j hj
    have hEj := congrFun hsum (iE k h r j hj)
    have h30 : (3 : Nat) ≠ 0 := by decide
    have h31 : (3 : Nat) ≠ 1 := by decide
    have h32 : (3 : Nat) ≠ 2 := by decide
    simp only [Pi.add_apply, Pi.zero_apply, code, Sum.elim_inl, Sum.elim_inr, edgeCode,
      Fin.val_two, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, mkNonPad_E, zero_add] at hEj
    fin_cases s3
    · simp only [Fin.val_zero, ↓reduceIte, mkNonPad_E] at hEj
      exact fin3_add_neg_zero hEj
    · simp only [Fin.val_one, one_ne_zero, ↓reduceIte, mkNonPad_E] at hEj
      exact fin3_add_neg_zero hEj
    · exact absurd rfl hs3ne
    · simp only [h30, h31, h32, ↓reduceIte, mkNonPad_E] at hEj
      exact fin3_add_neg_zero hEj
  subst he23
  have hs3_not3 : s3 ≠ 3 := by
    intro h3eq
    subst h3eq
    simp [activePred, hon2] at h3
  refine ⟨hon2, ?_⟩
  fin_cases s3
  · left
    have hv : v = (a (e2, false)).1 := by
      apply Fin.ext
      apply binBit_inj k v.val (a (e2, false)).1.val
        (lt_of_lt_of_le v.isLt hn) (lt_of_lt_of_le (a (e2, false)).1.isLt hn)
      intro j hj
      have hVj := congrFun hsum (iV k h r j hj)
      simp only [Pi.add_apply, Pi.zero_apply, code, Sum.elim_inl, Sum.elim_inr, edgeCode,
        Fin.val_zero, Fin.val_two, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
        mkNonPad_V, add_zero] at hVj
      exact fin3_add_neg_zero hVj
    have ht : t = (a (e2, false)).2 := by
      have hB := congrFun hsum (iBeta k h r)
      simp only [Pi.add_apply, Pi.zero_apply, code, Sum.elim_inl, Sum.elim_inr, edgeCode,
        Fin.val_zero, Fin.val_two, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
        mkNonPad_beta, add_zero] at hB
      exact fin3_add_neg_zero hB
    have hvt : (v, t) = a (e2, false) := Prod.ext hv ht
    rw [hvt]
    exact set3_swap23 _ _ _
  · right
    have hv : v = (a (e2, true)).1 := by
      apply Fin.ext
      apply binBit_inj k v.val (a (e2, true)).1.val
        (lt_of_lt_of_le v.isLt hn) (lt_of_lt_of_le (a (e2, true)).1.isLt hn)
      intro j hj
      have hVj := congrFun hsum (iV k h r j hj)
      simp only [Pi.add_apply, Pi.zero_apply, code, Sum.elim_inl, Sum.elim_inr, edgeCode,
        Fin.val_one, Fin.val_two, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
        mkNonPad_V, add_zero] at hVj
      exact fin3_add_neg_zero hVj
    have ht : t = (a (e2, true)).2 := by
      have hB := congrFun hsum (iBeta k h r)
      simp only [Pi.add_apply, Pi.zero_apply, code, Sum.elim_inl, Sum.elim_inr, edgeCode,
        Fin.val_one, Fin.val_two, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
        mkNonPad_beta, add_zero] at hB
      exact fin3_add_neg_zero hB
    have hvt : (v, t) = a (e2, true) := Prod.ext hv ht
    rw [hvt]
    exact set3_swap23 _ _ _
  · exact absurd rfl hs3ne
  · exact absurd rfl hs3_not3

private lemma classify_line (n m k h r : Nat) (hn : n ≤ 2 ^ k) (hm : m ≤ 2 ^ h)
    (a : Fin m × Bool → Fin n × Fin 3) (on : Fin m → Bool) (d : Nat) (s : Finset (Word k h r))
    (hsub : s ⊆ (Finset.univ.filter (fun i : Idx n m r => activePred n m r on d i = true)).image
      (code n m k h r a))
    (hcard : s.card = 3) (hsum0 : s.sum (fun w => w) = 0) :
    (∃ v : Fin n, s = lineV n m k h r a v) ∨
    (∃ e : Fin m, on e = true ∧ (s = lineE0 n m k h r a e ∨ s = lineE1 n m k h r a e)) ∨
    (∃ e : Fin m, on e = false ∧ s = lineOff n m k h r a e) := by
  obtain ⟨w1, w2, w3, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hcard
  have hw1 : w1 ∈ _ := hsub (by simp)
  have hw2 : w2 ∈ _ := hsub (by simp)
  have hw3 : w3 ∈ _ := hsub (by simp)
  obtain ⟨i1, hi1a, rfl⟩ := Finset.mem_image.mp hw1
  obtain ⟨i2, hi2a, rfl⟩ := Finset.mem_image.mp hw2
  obtain ⟨i3, hi3a, rfl⟩ := Finset.mem_image.mp hw3
  have ha1 : activePred n m r on d i1 = true := (Finset.mem_filter.mp hi1a).2
  have ha2 : activePred n m r on d i2 = true := (Finset.mem_filter.mp hi2a).2
  have ha3 : activePred n m r on d i3 = true := (Finset.mem_filter.mp hi3a).2
  have hi12 : i1 ≠ i2 := fun h => h12 (congrArg _ h)
  have hi13 : i1 ≠ i3 := fun h => h13 (congrArg _ h)
  have hi23 : i2 ≠ i3 := fun h => h23 (congrArg _ h)
  have hsum : code n m k h r a i1 + code n m k h r a i2 + code n m k h r a i3 = 0 := by
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, ← add_assoc] at hsum0
    · exact hsum0
    · simp [h23]
    · simp [h12, h13]
  -- Check tag coordinate: all 3 must have equal tag (0 or 1), and 3 pads are impossible
  have htag01 : ∀ x : Idx n m r,
      code n m k h r a x (iTag k h r) = 0 ∨ code n m k h r a x (iTag k h r) = 1 := by
    intro x
    rcases x with vt | (⟨e, s⟩ | p)
    · left; simp only [code, Sum.elim_inl]; exact mkNonPad_tag k h r _ _ _ _
    · left; simp only [code, Sum.elim_inr, Sum.elim_inl, edgeCode]; split_ifs <;> exact mkNonPad_tag k h r _ _ _ _
    · right; simp only [code, Sum.elim_inr]; exact mkPad_tag k h r p
  have htag_sum : code n m k h r a i1 (iTag k h r) + code n m k h r a i2 (iTag k h r) +
      code n m k h r a i3 (iTag k h r) = 0 := by
    have := congrFun hsum (iTag k h r)
    simpa [Pi.add_apply] using this
  obtain ⟨ht12, ht23⟩ := fin3_bin_sum_zero (htag01 i1) (htag01 i2) (htag01 i3) htag_sum
  -- Eliminate pad case
  have hnotpad : ∀ x : Idx n m r, code n m k h r a x (iTag k h r) = 1 →
      ∃ p : Fin (2 ^ (r + 1)), x = Sum.inr (Sum.inr p) := by
    intro x hx
    rcases x with vt | (⟨e, s⟩ | p)
    · simp only [code, Sum.elim_inl, mkNonPad_tag] at hx
      cases hx
    · have h0 : code n m k h r a (Sum.inr (Sum.inl (e, s))) (iTag k h r) = 0 := by
        simp only [code, Sum.elim_inr, Sum.elim_inl, edgeCode]; split_ifs <;> exact mkNonPad_tag k h r _ _ _ _
      rw [h0] at hx; cases hx
    · exact ⟨p, rfl⟩
  rcases htag01 i1 with htag0 | htag1
  · -- All 3 are non-pads!
    have hnp : ∀ x : Idx n m r, code n m k h r a x (iTag k h r) = 0 →
        (∃ vt : Fin n × Fin 3, x = Sum.inl vt) ∨ (∃ es : Fin m × Fin 4, x = Sum.inr (Sum.inl es)) := by
      intro x hx
      rcases x with vt | (es | p)
      · exact Or.inl ⟨vt, rfl⟩
      · exact Or.inr ⟨es, rfl⟩
      · simp only [code, Sum.elim_inr, mkPad_tag] at hx
        cases hx
    have hα : code n m k h r a i1 (iAlpha k h r) + code n m k h r a i2 (iAlpha k h r) +
        code n m k h r a i3 (iAlpha k h r) = 0 := by
      have := congrFun hsum (iAlpha k h r)
      simpa [Pi.add_apply] using this
    -- Helper to extract role from alpha
    have hα0 : ∀ x : Idx n m r, code n m k h r a x (iTag k h r) = 0 →
        code n m k h r a x (iAlpha k h r) = 0 → ∃ v t, x = Sum.inl (v, t) := by
      intro x hx0 hxα
      rcases hnp x hx0 with ⟨⟨v, t⟩, rfl⟩ | ⟨⟨e, s⟩, rfl⟩
      · exact ⟨v, t, rfl⟩
      · rw [code_alpha_edge] at hxα; split_ifs at hxα <;> cases hxα
    have hα1 : ∀ x : Idx n m r, code n m k h r a x (iTag k h r) = 0 →
        code n m k h r a x (iAlpha k h r) = 1 → ∃ e, x = Sum.inr (Sum.inl (e, 2)) := by
      intro x hx0 hxα
      rcases hnp x hx0 with ⟨⟨v, t⟩, rfl⟩ | ⟨⟨e, s⟩, rfl⟩
      · rw [code_alpha_vert] at hxα; cases hxα
      · rw [code_alpha_edge] at hxα
        split_ifs at hxα with hs2
        · exact ⟨e, by congr 2; exact Prod.ext rfl (Fin.ext hs2)⟩
        · cases hxα
    have hα2 : ∀ x : Idx n m r, code n m k h r a x (iTag k h r) = 0 →
        code n m k h r a x (iAlpha k h r) = 2 → ∃ e s, x = Sum.inr (Sum.inl (e, s)) ∧ s.val ≠ 2 := by
      intro x hx0 hxα
      rcases hnp x hx0 with ⟨⟨v, t⟩, rfl⟩ | ⟨⟨e, s⟩, rfl⟩
      · rw [code_alpha_vert] at hxα; cases hxα
      · rw [code_alpha_edge] at hxα
        split_ifs at hxα with hs2
        · cases hxα
        · exact ⟨e, s, rfl, hs2⟩
    have ht1 : code n m k h r a i1 (iTag k h r) = 0 := htag0
    have ht2 : code n m k h r a i2 (iTag k h r) = 0 := ht12.symm.trans htag0
    have ht3 : code n m k h r a i3 (iTag k h r) = 0 := ht23.symm.trans ht2
    -- Dispatch on (α1, α2, α3)
    generalize hA1 : code n m k h r a i1 (iAlpha k h r) = a1 at hα
    generalize hA2 : code n m k h r a i2 (iAlpha k h r) = a2 at hα
    generalize hA3 : code n m k h r a i3 (iAlpha k h r) = a3 at hα
    fin_cases a1 <;> fin_cases a2 <;> fin_cases a3
    all_goals try (exfalso; revert hα; decide)
    · -- (0, 0, 0): 3 vertex points -> lineV
      obtain ⟨v1, t1, rfl⟩ := hα0 i1 ht1 hA1
      obtain ⟨v2, t2, rfl⟩ := hα0 i2 ht2 hA2
      obtain ⟨v3, t3, rfl⟩ := hα0 i3 ht3 hA3
      have hv12 : v1 = v2 := by
        apply Fin.ext
        apply binBit_inj k v1.val v2.val (lt_of_lt_of_le v1.isLt hn) (lt_of_lt_of_le v2.isLt hn)
        intro j hj
        have hVj := congrFun hsum (iV k h r j hj)
        simp only [Pi.add_apply, Pi.zero_apply, code, Sum.elim_inl, mkNonPad_V] at hVj
        exact (fin3_bin_sum_zero (binBit_is01 _ j) (binBit_is01 _ j) (binBit_is01 _ j) hVj).1
      have hv23 : v2 = v3 := by
        apply Fin.ext
        apply binBit_inj k v2.val v3.val (lt_of_lt_of_le v2.isLt hn) (lt_of_lt_of_le v3.isLt hn)
        intro j hj
        have hVj := congrFun hsum (iV k h r j hj)
        simp only [Pi.add_apply, Pi.zero_apply, code, Sum.elim_inl, mkNonPad_V] at hVj
        exact (fin3_bin_sum_zero (binBit_is01 _ j) (binBit_is01 _ j) (binBit_is01 _ j) hVj).2
      subst hv12 hv23
      left
      refine ⟨v1, ?_⟩
      have ht12' : t1 ≠ t2 := fun h => hi12 (by rw [h])
      have ht13' : t1 ≠ t3 := fun h => hi13 (by rw [h])
      have ht23' : t2 ≠ t3 := fun h => hi23 (by rw [h])
      exact set_eq_fin3 (fun t => code n m k h r a (Sum.inl (v1, t))) t1 t2 t3 ht12' ht13' ht23'
    · -- (0, 1, 2)
      obtain ⟨v, t, hv⟩ := hα0 i1 ht1 hA1
      obtain ⟨e2, he2⟩ := hα1 i2 ht2 hA2
      obtain ⟨e3, s3, he3, hs3⟩ := hα2 i3 ht3 hA3
      right; left
      exact ⟨e2, classify_012 n m k h r hn hm a on d i1 i2 i3 ha1 ha2 ha3
        v t hv e2 he2 e3 s3 he3 hs3 hsum⟩
    · -- (0, 2, 1)
      obtain ⟨v, t, hv⟩ := hα0 i1 ht1 hA1
      obtain ⟨e3, s3, he3, hs3⟩ := hα2 i2 ht2 hA2
      obtain ⟨e2, he2⟩ := hα1 i3 ht3 hA3
      have hsum' : code n m k h r a i1 + code n m k h r a i3 + code n m k h r a i2 = 0 := by
        rw [add_right_comm]; exact hsum
      have hres := classify_012 n m k h r hn hm a on d i1 i3 i2 ha1 ha3 ha2
        v t hv e2 he2 e3 s3 he3 hs3 hsum'
      rw [set3_swap23]; right; left; exact ⟨e2, hres⟩
    · -- (1, 0, 2)
      obtain ⟨e2, he2⟩ := hα1 i1 ht1 hA1
      obtain ⟨v, t, hv⟩ := hα0 i2 ht2 hA2
      obtain ⟨e3, s3, he3, hs3⟩ := hα2 i3 ht3 hA3
      have hsum' : code n m k h r a i2 + code n m k h r a i1 + code n m k h r a i3 = 0 := by
        rw [add_comm (code n m k h r a i2)]; exact hsum
      have hres := classify_012 n m k h r hn hm a on d i2 i1 i3 ha2 ha1 ha3
        v t hv e2 he2 e3 s3 he3 hs3 hsum'
      rw [set3_swap12]; right; left; exact ⟨e2, hres⟩
    · -- (1, 1, 1): impossible
      exfalso
      obtain ⟨e1, rfl⟩ := hα1 i1 ht1 hA1
      obtain ⟨e2, rfl⟩ := hα1 i2 ht2 hA2
      obtain ⟨e3, rfl⟩ := hα1 i3 ht3 hA3
      have he12 : e1 = e2 := by
        apply Fin.ext
        apply binBit_inj h e1.val e2.val (lt_of_lt_of_le e1.isLt hm) (lt_of_lt_of_le e2.isLt hm)
        intro j hj
        have hEj := congrFun hsum (iE k h r j hj)
        simp only [Pi.add_apply, Pi.zero_apply, code, Sum.elim_inr, Sum.elim_inl, edgeCode,
          Fin.val_two, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, mkNonPad_E] at hEj
        exact (fin3_bin_sum_zero (binBit_is01 _ j) (binBit_is01 _ j) (binBit_is01 _ j) hEj).1
      exact hi12 (by rw [he12])
    · -- (1, 2, 0)
      obtain ⟨e2, he2⟩ := hα1 i1 ht1 hA1
      obtain ⟨e3, s3, he3, hs3⟩ := hα2 i2 ht2 hA2
      obtain ⟨v, t, hv⟩ := hα0 i3 ht3 hA3
      have hsum' : code n m k h r a i3 + code n m k h r a i1 + code n m k h r a i2 = 0 := by
        rw [← hsum]; abel
      have hres := classify_012 n m k h r hn hm a on d i3 i1 i2 ha3 ha1 ha2
        v t hv e2 he2 e3 s3 he3 hs3 hsum'
      rw [set3_rotR]; right; left; exact ⟨e2, hres⟩
    · -- (2, 0, 1)
      obtain ⟨e3, s3, he3, hs3⟩ := hα2 i1 ht1 hA1
      obtain ⟨v, t, hv⟩ := hα0 i2 ht2 hA2
      obtain ⟨e2, he2⟩ := hα1 i3 ht3 hA3
      have hsum' : code n m k h r a i2 + code n m k h r a i3 + code n m k h r a i1 = 0 := by
        rw [← hsum]; abel
      have hres := classify_012 n m k h r hn hm a on d i2 i3 i1 ha2 ha3 ha1
        v t hv e2 he2 e3 s3 he3 hs3 hsum'
      rw [set3_rotL]; right; left; exact ⟨e2, hres⟩
    · -- (2, 1, 0)
      obtain ⟨e3, s3, he3, hs3⟩ := hα2 i1 ht1 hA1
      obtain ⟨e2, he2⟩ := hα1 i2 ht2 hA2
      obtain ⟨v, t, hv⟩ := hα0 i3 ht3 hA3
      have hsum' : code n m k h r a i3 + code n m k h r a i2 + code n m k h r a i1 = 0 := by
        rw [← hsum]; abel
      have hres := classify_012 n m k h r hn hm a on d i3 i2 i1 ha3 ha2 ha1
        v t hv e2 he2 e3 s3 he3 hs3 hsum'
      rw [set3_rev]; right; left; exact ⟨e2, hres⟩
    · -- (2, 2, 2): 3 arm/cap words -> lineOff
      obtain ⟨e1, s1, rfl, hs1⟩ := hα2 i1 ht1 hA1
      obtain ⟨e2, s2, rfl, hs2⟩ := hα2 i2 ht2 hA2
      obtain ⟨e3, s3, rfl, hs3⟩ := hα2 i3 ht3 hA3
      have hE_eq : ∀ (e : Fin m) (s : Fin 4), s.val ≠ 2 → ∀ j (hj : j < h),
          code n m k h r a (Sum.inr (Sum.inl (e, s))) (iE k h r j hj) = neg3 (binBit e.val j) := by
        intro e s hs j hj
        fin_cases s
        · simp [code, edgeCode, mkNonPad_E]
        · simp [code, edgeCode, mkNonPad_E]
        · exact absurd rfl hs
        · have h30 : ((3 : Fin 4).val) ≠ 0 := by decide
          have h31 : ((3 : Fin 4).val) ≠ 1 := by decide
          have h32 : ((3 : Fin 4).val) ≠ 2 := by decide
          simp [code, edgeCode, h30, h31, h32, mkNonPad_E]
      have he12 : e1 = e2 := by
        apply Fin.ext
        apply binBit_inj h e1.val e2.val (lt_of_lt_of_le e1.isLt hm) (lt_of_lt_of_le e2.isLt hm)
        intro j hj
        have hEj := congrFun hsum (iE k h r j hj)
        simp only [Pi.add_apply, Pi.zero_apply] at hEj
        rw [hE_eq e1 s1 hs1 j hj, hE_eq e2 s2 hs2 j hj, hE_eq e3 s3 hs3 j hj] at hEj
        exact (fin3_neg_bin_sum_zero (binBit_is01 _ j) (binBit_is01 _ j) (binBit_is01 _ j) hEj).1
      have he23 : e2 = e3 := by
        apply Fin.ext
        apply binBit_inj h e2.val e3.val (lt_of_lt_of_le e2.isLt hm) (lt_of_lt_of_le e3.isLt hm)
        intro j hj
        have hEj := congrFun hsum (iE k h r j hj)
        simp only [Pi.add_apply, Pi.zero_apply] at hEj
        rw [hE_eq e1 s1 hs1 j hj, hE_eq e2 s2 hs2 j hj, hE_eq e3 s3 hs3 j hj] at hEj
        exact (fin3_neg_bin_sum_zero (binBit_is01 _ j) (binBit_is01 _ j) (binBit_is01 _ j) hEj).2
      subst he12 he23
      have hs12' : s1 ≠ s2 := fun h => hi12 (by rw [h])
      have hs13' : s1 ≠ s3 := fun h => hi13 (by rw [h])
      have hs23' : s2 ≠ s3 := fun h => hi23 (by rw [h])
      have hon_false : on e1 = false := by
        have h3mem : s1 = 3 ∨ s2 = 3 ∨ s3 = 3 :=
          fin4_has_three s1 s2 s3 hs1 hs2 hs3 hs12' hs13' hs23'
        rcases h3mem with rfl | rfl | rfl
        · simp only [activePred, Sum.elim_inr, Sum.elim_inl] at ha1
          cases hon : on e1 <;> simp [hon] at ha1; rfl
        · simp only [activePred, Sum.elim_inr, Sum.elim_inl] at ha2
          cases hon : on e1 <;> simp [hon] at ha2; rfl
        · simp only [activePred, Sum.elim_inr, Sum.elim_inl] at ha3
          cases hon : on e1 <;> simp [hon] at ha3; rfl
      right; right
      refine ⟨e1, hon_false, ?_⟩
      exact set_eq_fin4_013 (fun s => code n m k h r a (Sum.inr (Sum.inl (e1, s))))
        s1 s2 s3 hs1 hs2 hs3 hs12' hs13' hs23'
  · -- All 3 are pads -> impossible!
    exfalso
    obtain ⟨p1, rfl⟩ := hnotpad i1 htag1
    obtain ⟨p2, rfl⟩ := hnotpad i2 (ht12.symm.trans htag1)
    obtain ⟨p3, rfl⟩ := hnotpad i3 (ht23.symm.trans (ht12.symm.trans htag1))
    have hp12 : p1 = p2 := by
      apply Fin.ext
      apply binBit_inj (r + 1) p1.val p2.val p1.isLt p2.isLt
      intro j hj
      have hPj := congrFun hsum (iP k h r j hj)
      simp only [Pi.add_apply, Pi.zero_apply, code, Sum.elim_inr, mkPad_P] at hPj
      exact (fin3_bin_sum_zero (binBit_is01 _ j) (binBit_is01 _ j) (binBit_is01 _ j) hPj).1
    exact hi12 (by rw [hp12])

private lemma degree_le_two (n m k h r : Nat) (hn : n ≤ 2 ^ k) (hm : m ≤ 2 ^ h)
    (a : Fin m × Bool → Fin n × Fin 3) (ha_inj : Function.Injective a)
    (ha_ne : ∀ e, (a (e, false)).1 ≠ (a (e, true)).1)
    (on : Fin m → Bool) (d : Nat) :
    let A := (Finset.univ.filter (fun i : Idx n m r => activePred n m r on d i = true)).image
      (code n m k h r a)
    let lines := A.powerset.filter (fun s => s.card = 3 ∧ s.sum (fun w => w) = 0)
    ∀ w ∈ A, (lines.filter (fun s => w ∈ s)).card ≤ 2 := by
  intro A lines w hw
  have hinj := code_inj n m k h r hn hm a ha_ne
  obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hw
  have hcls : ∀ s ∈ lines.filter (fun s => code n m k h r a idx ∈ s),
      code n m k h r a idx ∈ s ∧
      ((∃ v : Fin n, s = lineV n m k h r a v) ∨
       (∃ e : Fin m, on e = true ∧ (s = lineE0 n m k h r a e ∨ s = lineE1 n m k h r a e)) ∨
       (∃ e : Fin m, on e = false ∧ s = lineOff n m k h r a e)) := by
    intro s hs
    have hsl := (Finset.mem_filter.mp hs).1
    have hw_in := (Finset.mem_filter.mp hs).2
    have hpow := (Finset.mem_filter.mp hsl).1
    have hcs := (Finset.mem_filter.mp hsl).2
    exact ⟨hw_in, classify_line n m k h r hn hm a on d s (Finset.mem_powerset.mp hpow) hcs.1 hcs.2⟩
  rcases idx with ⟨v, t⟩ | (⟨e, s0⟩ | p)
  · -- Vertex (v, t): in lineV v, and at most one edge line (by injectivity of a)
    by_cases hex : ∃ eb : Fin m × Bool, a eb = (v, t)
    · obtain ⟨⟨e0, side0⟩, heb⟩ := hex
      let L2 : Finset (Word k h r) :=
        if side0 then lineE1 n m k h r a e0 else lineE0 n m k h r a e0
      have hsub2 : lines.filter (fun s => code n m k h r a (Sum.inl (v, t)) ∈ s) ⊆
          {lineV n m k h r a v, L2} := by
        intro s hs
        obtain ⟨hmem, htype⟩ := hcls s hs
        rcases htype with ⟨v', rfl⟩ | ⟨e', _, rfl | rfl⟩ | ⟨e', _, rfl⟩
        · simp only [lineV, Finset.mem_insert, Finset.mem_singleton, hinj.eq_iff, Sum.inl.injEq,
            Prod.mk.injEq] at hmem
          have hv' : v = v' := by rcases hmem with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
          subst hv'; simp
        · simp only [lineE0, Finset.mem_insert, Finset.mem_singleton, hinj.eq_iff] at hmem
          rcases hmem with hmem | hmem | hmem
          · have haeq : a (e', false) = a (e0, side0) := by
              rw [heb]; exact (Sum.inl.inj hmem).symm
            have heq := ha_inj haeq
            have he' : e' = e0 := congrArg Prod.fst heq
            have hs' : false = side0 := congrArg Prod.snd heq
            subst he'; subst hs'; simp [L2]
          · cases hmem
          · cases hmem
        · simp only [lineE1, Finset.mem_insert, Finset.mem_singleton, hinj.eq_iff] at hmem
          rcases hmem with hmem | hmem | hmem
          · have haeq : a (e', true) = a (e0, side0) := by
              rw [heb]; exact (Sum.inl.inj hmem).symm
            have heq := ha_inj haeq
            have he' : e' = e0 := congrArg Prod.fst heq
            have hs' : true = side0 := congrArg Prod.snd heq
            subst he'; subst hs'; simp [L2]
          · cases hmem
          · cases hmem
        · simp only [lineOff, Finset.mem_insert, Finset.mem_singleton, hinj.eq_iff] at hmem
          rcases hmem with h | h | h <;> cases h
      exact le_trans (Finset.card_le_card hsub2) Finset.card_le_two
    · have hsub1 : lines.filter (fun s => code n m k h r a (Sum.inl (v, t)) ∈ s) ⊆
          {lineV n m k h r a v} := by
        intro s hs
        obtain ⟨hmem, htype⟩ := hcls s hs
        rcases htype with ⟨v', rfl⟩ | ⟨e', _, rfl | rfl⟩ | ⟨e', _, rfl⟩
        · simp only [lineV, Finset.mem_insert, Finset.mem_singleton, hinj.eq_iff, Sum.inl.injEq,
            Prod.mk.injEq] at hmem
          have hv' : v = v' := by rcases hmem with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
          subst hv'; simp
        · simp only [lineE0, Finset.mem_insert, Finset.mem_singleton, hinj.eq_iff] at hmem
          rcases hmem with h | h | h
          · exact absurd ⟨(e', false), (Sum.inl.inj h).symm⟩ hex
          · cases h
          · cases h
        · simp only [lineE1, Finset.mem_insert, Finset.mem_singleton, hinj.eq_iff] at hmem
          rcases hmem with h | h | h
          · exact absurd ⟨(e', true), (Sum.inl.inj h).symm⟩ hex
          · cases h
          · cases h
        · simp only [lineOff, Finset.mem_insert, Finset.mem_singleton, hinj.eq_iff] at hmem
          rcases hmem with h | h | h <;> cases h
      exact le_trans (Finset.card_le_card hsub1) (by simp)
  · -- Edge point (e, s0): subset of {lineE0 e, lineE1 e} if on e else {lineOff e}
    have hsub2 : lines.filter (fun s => code n m k h r a (Sum.inr (Sum.inl (e, s0))) ∈ s) ⊆
        if on e = true then {lineE0 n m k h r a e, lineE1 n m k h r a e} else {lineOff n m k h r a e} := by
      intro s hs
      obtain ⟨hmem, htype⟩ := hcls s hs
      rcases htype with ⟨v', rfl⟩ | ⟨e', hon', rfl | rfl⟩ | ⟨e', hoff', rfl⟩
      · simp only [lineV, Finset.mem_insert, Finset.mem_singleton, hinj.eq_iff] at hmem
        rcases hmem with h | h | h <;> cases h
      · simp only [lineE0, Finset.mem_insert, Finset.mem_singleton, hinj.eq_iff] at hmem
        rcases hmem with h | h | h
        · cases h
        · have he' : e = e' := congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj h))
          subst he'; simp [hon']
        · have he' : e = e' := congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj h))
          subst he'; simp [hon']
      · simp only [lineE1, Finset.mem_insert, Finset.mem_singleton, hinj.eq_iff] at hmem
        rcases hmem with h | h | h
        · cases h
        · have he' : e = e' := congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj h))
          subst he'; simp [hon']
        · have he' : e = e' := congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj h))
          subst he'; simp [hon']
      · simp only [lineOff, Finset.mem_insert, Finset.mem_singleton, hinj.eq_iff] at hmem
        rcases hmem with h | h | h <;>
          (have he' : e = e' := congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj h)); subst he'; simp [hoff'])
    calc (lines.filter _).card
        ≤ (if on e = true then ({lineE0 n m k h r a e, lineE1 n m k h r a e} : Finset _)
            else {lineOff n m k h r a e}).card := Finset.card_le_card hsub2
      _ ≤ 2 := by
        split_ifs
        · exact Finset.card_le_two
        · simp
  · -- Pad point p: in ZERO lines!
    have hempty : lines.filter (fun s => code n m k h r a (Sum.inr (Sum.inr p)) ∈ s) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro s hs
      obtain ⟨hmem, htype⟩ := hcls s hs
      rcases htype with ⟨v', rfl⟩ | ⟨e', _, rfl | rfl⟩ | ⟨e', _, rfl⟩ <;>
        (simp only [lineV, lineE0, lineE1, lineOff, Finset.mem_insert, Finset.mem_singleton,
          hinj.eq_iff] at hmem; rcases hmem with h | h | h <;> cases h)
    rw [hempty]; simp

private lemma bank_iff_indep (n m k h r : Nat) (hn : n ≤ 2 ^ k) (hm : m ≤ 2 ^ h)
    (a : Fin m × Bool → Fin n × Fin 3) (ha_inj : Function.Injective a)
    (ha_ne : ∀ e, (a (e, false)).1 ≠ (a (e, true)).1)
    (on : Fin m → Bool) (d : Nat) (hd : d ≤ 2 ^ (r + 1)) (b : Nat) :
    let A := (Finset.univ.filter (fun i : Idx n m r => activePred n m r on d i = true)).image
      (code n m k h r a)
    (∃ bank : Fin b → Finset (Word k h r), (∀ w, w ∈ A ↔ ∃ j, w ∈ bank j) ∧
      ∀ j i, (∀ u ∈ bank j, ∀ v ∈ bank j, u i = v i) ∨
        (∀ u ∈ bank j, ∀ v ∈ bank j, u i = v i → u = v)) ↔
    ∃ S : Finset (Fin n), 3 * n + 2 * m + d ≤ 2 * b + S.card ∧
      ∀ e, on e = true → ¬ ((a (e, false)).1 ∈ S ∧ (a (e, true)).1 ∈ S) := by
  intro A
  have hinj := code_inj n m k h r hn hm a ha_ne
  have hAcard : A.card = 3 * n + 3 * m + d := by
    rw [Finset.card_image_of_injective _ hinj]
    exact activeI_card n m r on d hd
  constructor
  · -- Forward: b legal banks -> independent set S
    rintro ⟨bank, hcov, hleg⟩
    let disj : Fin b → Finset (Word k h r) := fun j =>
      (bank j).filter (fun w => ∀ j' : Fin b, j' < j → w ∉ bank j')
    have hdisj_sub : ∀ j, disj j ⊆ bank j := fun j => Finset.filter_subset _ _
    have hdisj_A : ∀ j, disj j ⊆ A := fun j w hw => (hcov w).mpr ⟨j, hdisj_sub j hw⟩
    have hdisj_leg : ∀ j i, (∀ u ∈ disj j, ∀ v ∈ disj j, u i = v i) ∨
        (∀ u ∈ disj j, ∀ v ∈ disj j, u i = v i → u = v) := by
      intro j i
      rcases hleg j i with hc | hi
      · exact Or.inl (fun u hu v hv => hc u (hdisj_sub j hu) v (hdisj_sub j hv))
      · exact Or.inr (fun u hu v hv => hi u (hdisj_sub j hu) v (hdisj_sub j hv))
    have hdisj_pw : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin b))) disj := by
      intro j1 _ j2 _ hne
      change Disjoint (disj j1) (disj j2)
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (Finset.mem_filter.mp hw2).2 j1 hlt (Finset.mem_filter.mp hw1).1
      · exact (Finset.mem_filter.mp hw1).2 j2 hgt (Finset.mem_filter.mp hw2).1
    have hbiUnion : Finset.univ.biUnion disj = A := by
      ext w
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hw⟩; exact hdisj_A j hw
      · intro hw
        have hex : ∃ j : Fin b, w ∈ bank j := (hcov w).mp hw
        have hexN : ∃ k : Nat, ∃ hk : k < b, w ∈ bank ⟨k, hk⟩ := by
          obtain ⟨j, hj⟩ := hex; exact ⟨j.val, j.isLt, hj⟩
        let k0 := Nat.find hexN
        obtain ⟨hk0, hw0⟩ := Nat.find_spec hexN
        refine ⟨⟨k0, hk0⟩, Finset.mem_filter.mpr ⟨hw0, fun j' hj' hw' => ?_⟩⟩
        exact Nat.find_min hexN hj' ⟨j'.isLt, hw'⟩
    have hsum_card : ∑ j : Fin b, (disj j).card = 3 * n + 3 * m + d := by
      rw [← Finset.card_biUnion hdisj_pw, hbiUnion, hAcard]
    let J3 := Finset.univ.filter (fun j : Fin b => (disj j).card = 3)
    have hcard_bound : 3 * n + 3 * m + d ≤ 2 * b + J3.card := by
      have hle : ∀ j : Fin b, (disj j).card ≤ 2 + if j ∈ J3 then 1 else 0 := by
        intro j
        have h3 := isLegal_card_le_three (disj j) (hdisj_leg j)
        by_cases hj : j ∈ J3
        · rw [if_pos hj]; omega
        · rw [if_neg hj]
          have hne3 : (disj j).card ≠ 3 := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
          omega
      have h1 := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hle j)
      rw [hsum_card, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, Finset.sum_boole, Finset.filter_mem_eq_inter,
        Finset.univ_inter] at h1
      simp only [Nat.cast_id] at h1
      omega
    -- Classify every j ∈ J3
    have hJ3_cls : ∀ j ∈ J3,
        (∃ v : Fin n, disj j = lineV n m k h r a v) ∨
        (∃ e : Fin m, (on e = true ∧ (disj j = lineE0 n m k h r a e ∨ disj j = lineE1 n m k h r a e)) ∨
          (on e = false ∧ disj j = lineOff n m k h r a e)) := by
      intro j hj
      have hc3 : (disj j).card = 3 := (Finset.mem_filter.mp hj).2
      have hs0 := isLegal_card_three_sum_zero (disj j) (hdisj_leg j) hc3
      rcases classify_line n m k h r hn hm a on d (disj j) (hdisj_A j) hc3 hs0 with
        hV | ⟨e, hon, hE⟩ | ⟨e, hoff, hO⟩
      · exact Or.inl hV
      · exact Or.inr ⟨e, Or.inl ⟨hon, hE⟩⟩
      · exact Or.inr ⟨e, Or.inr ⟨hoff, hO⟩⟩
    let S0 : Finset (Fin n) := Finset.univ.filter (fun v => ∃ j ∈ J3, disj j = lineV n m k h r a v)
    let Ecov : Finset (Fin m) := Finset.univ.filter (fun e => ∃ j ∈ J3,
      (on e = true ∧ (disj j = lineE0 n m k h r a e ∨ disj j = lineE1 n m k h r a e)) ∨
      (on e = false ∧ disj j = lineOff n m k h r a e))
    let J3V := J3.filter (fun j => ∃ v : Fin n, disj j = lineV n m k h r a v)
    let J3E := J3.filter (fun j => ¬ ∃ v : Fin n, disj j = lineV n m k h r a v)
    have hJ3_split : J3.card = J3V.card + J3E.card := by
      have hdisjVE : Disjoint J3V J3E := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [← Finset.card_union_of_disjoint hdisjVE]
      congr 1
      ext j
      simp only [J3V, J3E, Finset.mem_union, Finset.mem_filter]
      tauto
    have hdisj_inj3 : Set.InjOn disj (↑J3 : Set (Fin b)) := by
      intro j1 hj1 j2 hj2 heq
      by_contra hne
      have hd12 := hdisj_pw (Finset.mem_univ j1) (Finset.mem_univ j2) hne
      have hc1 : (disj j1).card = 3 := (Finset.mem_filter.mp hj1).2
      have hne1 : (disj j1).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨w, hw⟩ := hne1
      exact Finset.disjoint_left.mp hd12 hw (heq ▸ hw)
    have hJ3V_le : J3V.card ≤ S0.card := by
      have hsub : J3V.image disj ⊆ S0.image (lineV n m k h r a) := by
        intro B hB
        obtain ⟨j, hjV, rfl⟩ := Finset.mem_image.mp hB
        have hj3 : j ∈ J3 := (Finset.mem_filter.mp hjV).1
        obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hjV).2
        refine Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, j, hj3, hv⟩, hv.symm⟩
      calc J3V.card = (J3V.image disj).card :=
            (Finset.card_image_of_injOn (hdisj_inj3.mono (Finset.filter_subset _ _))).symm
        _ ≤ (S0.image (lineV n m k h r a)).card := Finset.card_le_card hsub
        _ ≤ S0.card := Finset.card_image_le
    let anchor : Fin m → Word k h r := fun e =>
      if on e = true then code n m k h r a (Sum.inr (Sum.inl (e, 2)))
      else code n m k h r a (Sum.inr (Sum.inl (e, 3)))
    have hJ3E_le : J3E.card ≤ Ecov.card := by
      have hhit : ∀ j ∈ J3E, 1 ≤ (disj j ∩ Ecov.image anchor).card := by
        intro j hjE
        have hj3 : j ∈ J3 := (Finset.mem_filter.mp hjE).1
        have hnotV := (Finset.mem_filter.mp hjE).2
        rcases hJ3_cls j hj3 with hV | ⟨e, he⟩
        · exact absurd hV hnotV
        · have he_in : e ∈ Ecov := Finset.mem_filter.mpr ⟨Finset.mem_univ e, j, hj3, he⟩
          have hanc_in : anchor e ∈ disj j := by
            rcases he with ⟨hon, hE0 | hE1⟩ | ⟨hoff, hO⟩
            · simp only [anchor, hon, ↓reduceIte, hE0, lineE0]; simp
            · simp only [anchor, hon, ↓reduceIte, hE1, lineE1]; simp
            · simp only [anchor, hoff, Bool.false_eq_true, ↓reduceIte, hO, lineOff]; simp
          exact Finset.card_pos.mpr ⟨anchor e, Finset.mem_inter.mpr ⟨hanc_in, Finset.mem_image_of_mem _ he_in⟩⟩
      have hpw' : Set.PairwiseDisjoint (↑J3E : Set (Fin b)) (fun j => disj j ∩ Ecov.image anchor) := by
        intro j1 _ j2 _ hne
        exact (hdisj_pw (Finset.mem_univ j1) (Finset.mem_univ j2) hne).mono
          Finset.inter_subset_left Finset.inter_subset_left
      calc J3E.card = ∑ _j ∈ J3E, 1 := by simp
        _ ≤ ∑ j ∈ J3E, (disj j ∩ Ecov.image anchor).card := Finset.sum_le_sum hhit
        _ = (J3E.biUnion (fun j => disj j ∩ Ecov.image anchor)).card := (Finset.card_biUnion hpw').symm
        _ ≤ (Ecov.image anchor).card := by
            apply Finset.card_le_card
            intro w hw
            obtain ⟨_, _, hw'⟩ := Finset.mem_biUnion.mp hw
            exact (Finset.mem_inter.mp hw').2
        _ ≤ Ecov.card := Finset.card_image_le
    let Bad : Finset (Fin m) := Finset.univ.filter (fun e =>
      on e = true ∧ (a (e, false)).1 ∈ S0 ∧ (a (e, true)).1 ∈ S0)
    have hdisj_EB : Disjoint Ecov Bad := by
      rw [Finset.disjoint_left]
      intro e heE heB
      obtain ⟨hon, hv0, hv1⟩ := (Finset.mem_filter.mp heB).2
      obtain ⟨jE, hjE, htype⟩ := (Finset.mem_filter.mp heE).2
      obtain ⟨j0, hj0, hV0⟩ := (Finset.mem_filter.mp hv0).2
      obtain ⟨j1, hj1, hV1⟩ := (Finset.mem_filter.mp hv1).2
      rcases htype with ⟨_, hE0 | hE1⟩ | ⟨hoff, _⟩
      · have hne : jE ≠ j0 := by
          intro heq; rw [heq, hV0] at hE0
          have hmem : code n m k h r a (Sum.inr (Sum.inl (e, 2))) ∈ lineV n m k h r a (a (e, false)).1 := by
            rw [hE0]; simp [lineE0]
          simp only [lineV, Finset.mem_insert, Finset.mem_singleton, hinj.eq_iff] at hmem
          rcases hmem with h1 | h1 | h1 <;> cases h1
        have hd : Disjoint (disj jE) (disj j0) := hdisj_pw (Finset.mem_univ jE) (Finset.mem_univ j0) hne
        rw [hE0, hV0] at hd
        have hmemV : code n m k h r a (Sum.inl (a (e, false))) ∈ lineV n m k h r a (a (e, false)).1 := by
          rcases hpair : a (e, false) with ⟨vv, tt⟩
          fin_cases tt <;> simp [lineV]
        exact Finset.disjoint_left.mp hd (by simp [lineE0]) hmemV
      · have hne : jE ≠ j1 := by
          intro heq; rw [heq, hV1] at hE1
          have hmem : code n m k h r a (Sum.inr (Sum.inl (e, 2))) ∈ lineV n m k h r a (a (e, true)).1 := by
            rw [hE1]; simp [lineE1]
          simp only [lineV, Finset.mem_insert, Finset.mem_singleton, hinj.eq_iff] at hmem
          rcases hmem with h1 | h1 | h1 <;> cases h1
        have hd : Disjoint (disj jE) (disj j1) := hdisj_pw (Finset.mem_univ jE) (Finset.mem_univ j1) hne
        rw [hE1, hV1] at hd
        have hmemV : code n m k h r a (Sum.inl (a (e, true))) ∈ lineV n m k h r a (a (e, true)).1 := by
          rcases hpair : a (e, true) with ⟨vv, tt⟩
          fin_cases tt <;> simp [lineV]
        exact Finset.disjoint_left.mp hd (by simp [lineE1]) hmemV
      · rw [hon] at hoff; cases hoff
    have hEB_card : Ecov.card + Bad.card ≤ m := by
      rw [← Finset.card_union_of_disjoint hdisj_EB]
      calc (Ecov ∪ Bad).card ≤ (Finset.univ : Finset (Fin m)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = m := by simp
    let S : Finset (Fin n) := S0 \ Bad.image (fun e => (a (e, false)).1)
    have hS0_le : S0.card ≤ S.card + Bad.card := by
      have h1 : S0.card ≤ S.card + (Bad.image (fun e => (a (e, false)).1)).card := by
        have hsub : S0 ⊆ S ∪ Bad.image (fun e => (a (e, false)).1) := by
          intro x hx
          by_cases hmem : x ∈ Bad.image (fun e => (a (e, false)).1)
          · exact Finset.mem_union_right _ hmem
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hmem⟩)
        exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have h2 : (Bad.image (fun e => (a (e, false)).1)).card ≤ Bad.card := Finset.card_image_le
      omega
    have hgoal : 3 * n + 2 * m + d ≤ 2 * b + S.card := by omega
    refine ⟨S, hgoal, fun e hon ⟨hf, ht⟩ => ?_⟩
    have hf0 : (a (e, false)).1 ∈ S0 := (Finset.mem_sdiff.mp hf).1
    have ht0 : (a (e, true)).1 ∈ S0 := (Finset.mem_sdiff.mp ht).1
    have heBad : e ∈ Bad := Finset.mem_filter.mpr ⟨Finset.mem_univ e, hon, hf0, ht0⟩
    exact (Finset.mem_sdiff.mp hf).2 (Finset.mem_image_of_mem _ heBad)
  · -- Backward: independent set S -> b legal banks
    rintro ⟨S, hSbound, hSind⟩
    let LV : List (Finset (Word k h r)) := S.toList.map (lineV n m k h r a)
    let edgeLine : Fin m → Finset (Word k h r) := fun e =>
      if on e = false then lineOff n m k h r a e
      else if (a (e, false)).1 ∉ S then lineE0 n m k h r a e
      else lineE1 n m k h r a e
    let LE : List (Finset (Word k h r)) := (List.finRange m).map edgeLine
    let Ls : List (Finset (Word k h r)) := LV ++ LE
    have hq : Ls.length = S.card + m := by
      simp [Ls, LV, LE]
    have hLs_sub : ∀ B ∈ Ls, B ⊆ A := by
      intro B hB
      simp only [Ls, List.mem_append, LV, LE, List.mem_map, Finset.mem_toList,
        List.mem_finRange, true_and] at hB
      rcases hB with ⟨v, _, rfl⟩ | ⟨e, rfl⟩
      · intro w hw
        simp only [lineV, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;>
          exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      · dsimp only [edgeLine]
        by_cases hoff : on e = false
        · rw [if_pos hoff]
          intro w hw
          simp only [lineOff, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;>
            (refine Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩);
             simp [activePred, hoff])
        · rw [if_neg hoff]
          have hon : on e = true := by cases h' : on e <;> simp_all
          by_cases hnotS : (a (e, false)).1 ∉ S
          · rw [if_pos hnotS]
            intro w hw
            simp only [lineE0, Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl <;>
              (refine Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩);
               simp [activePred, hon])
          · rw [if_neg hnotS]
            intro w hw
            simp only [lineE1, Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl <;>
              (refine Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩);
               simp [activePred, hon])
    have hLs_card : ∀ B ∈ Ls, B.card = 3 := by
      intro B hB
      simp only [Ls, List.mem_append, LV, LE, List.mem_map, Finset.mem_toList,
        List.mem_finRange, true_and] at hB
      rcases hB with ⟨v, _, rfl⟩ | ⟨e, rfl⟩
      · exact lineV_card n m k h r hn hm a ha_ne v
      · dsimp only [edgeLine]
        by_cases hoff : on e = false
        · rw [if_pos hoff]; exact lineOff_card n m k h r hn hm a ha_ne e
        · rw [if_neg hoff]
          by_cases hnotS : (a (e, false)).1 ∉ S
          · rw [if_pos hnotS]; exact lineE0_card n m k h r hn hm a ha_ne e
          · rw [if_neg hnotS]; exact lineE1_card n m k h r hn hm a ha_ne e
    have hLs_leg : ∀ B ∈ Ls, ∀ i : Fin (WLen k h r),
        (∀ u ∈ B, ∀ v ∈ B, u i = v i) ∨ (∀ u ∈ B, ∀ v ∈ B, u i = v i → u = v) := by
      intro B hB
      simp only [Ls, List.mem_append, LV, LE, List.mem_map, Finset.mem_toList,
        List.mem_finRange, true_and] at hB
      rcases hB with ⟨v, _, rfl⟩ | ⟨e, rfl⟩
      · exact lineV_legal n m k h r hn hm a ha_ne v
      · dsimp only [edgeLine]
        by_cases hoff : on e = false
        · rw [if_pos hoff]; exact lineOff_legal n m k h r hn hm a ha_ne e
        · rw [if_neg hoff]
          by_cases hnotS : (a (e, false)).1 ∉ S
          · rw [if_pos hnotS]; exact lineE0_legal n m k h r hn hm a ha_ne e
          · rw [if_neg hnotS]; exact lineE1_legal n m k h r hn hm a ha_ne e
    have hdisj_VV : ∀ v1 v2 : Fin n, v1 ≠ v2 →
        Disjoint (lineV n m k h r a v1) (lineV n m k h r a v2) := by
      intro v1 v2 hne
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [lineV, Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
      rcases hw1 with rfl | rfl | rfl <;> rcases hw2 with h' | h' | h' <;>
        (have := hinj h'; simp [hne] at this)
    have hdisj_VE : ∀ v ∈ S, ∀ e : Fin m, Disjoint (lineV n m k h r a v) (edgeLine e) := by
      intro v hv e
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [lineV, Finset.mem_insert, Finset.mem_singleton] at hw1
      dsimp only [edgeLine] at hw2
      by_cases hoff : on e = false
      · rw [if_pos hoff] at hw2
        simp only [lineOff, Finset.mem_insert, Finset.mem_singleton] at hw2
        rcases hw1 with rfl | rfl | rfl <;> rcases hw2 with h' | h' | h' <;>
          (have := hinj h'; cases this)
      · rw [if_neg hoff] at hw2
        have hon : on e = true := by cases h' : on e <;> simp_all
        by_cases hnotS : (a (e, false)).1 ∉ S
        · rw [if_pos hnotS] at hw2
          simp only [lineE0, Finset.mem_insert, Finset.mem_singleton] at hw2
          rcases hw1 with rfl | rfl | rfl <;> rcases hw2 with h' | h' | h' <;>
            (have := hinj h'; try cases this)
          all_goals
            have hvf : v = (a (e, false)).1 := congrArg Prod.fst (Sum.inl.inj this)
            exact hnotS (hvf ▸ hv)
        · rw [if_neg hnotS] at hw2
          have hfinS : (a (e, false)).1 ∈ S := Classical.not_not.mp hnotS
          have hv1notS : (a (e, true)).1 ∉ S := fun ht => hSind e hon ⟨hfinS, ht⟩
          simp only [lineE1, Finset.mem_insert, Finset.mem_singleton] at hw2
          rcases hw1 with rfl | rfl | rfl <;> rcases hw2 with h' | h' | h' <;>
            (have := hinj h'; try cases this)
          all_goals
            have hvt : v = (a (e, true)).1 := congrArg Prod.fst (Sum.inl.inj this)
            exact hv1notS (hvt ▸ hv)
    have hdisj_EE : ∀ e1 e2 : Fin m, e1 ≠ e2 → Disjoint (edgeLine e1) (edgeLine e2) := by
      intro e1 e2 hne
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      have hmemE : ∀ e w, w ∈ edgeLine e →
          (∃ side : Bool, w = code n m k h r a (Sum.inl (a (e, side)))) ∨
          (∃ s : Fin 4, w = code n m k h r a (Sum.inr (Sum.inl (e, s)))) := by
        intro e w hw
        dsimp only [edgeLine] at hw
        by_cases hoff : on e = false
        · rw [if_pos hoff] at hw
          simp only [lineOff, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact Or.inr ⟨0, rfl⟩
          · exact Or.inr ⟨1, rfl⟩
          · exact Or.inr ⟨3, rfl⟩
        · rw [if_neg hoff] at hw
          by_cases hnotS : (a (e, false)).1 ∉ S
          · rw [if_pos hnotS] at hw
            simp only [lineE0, Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl
            · exact Or.inl ⟨false, rfl⟩
            · exact Or.inr ⟨0, rfl⟩
            · exact Or.inr ⟨2, rfl⟩
          · rw [if_neg hnotS] at hw
            simp only [lineE1, Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl
            · exact Or.inl ⟨true, rfl⟩
            · exact Or.inr ⟨1, rfl⟩
            · exact Or.inr ⟨2, rfl⟩
      rcases hmemE e1 w hw1 with ⟨side1, rfl⟩ | ⟨s1, rfl⟩ <;>
        rcases hmemE e2 _ hw2 with ⟨side2, h'⟩ | ⟨s2, h'⟩
      · have h1 := Sum.inl.inj (hinj h')
        exact hne (congrArg Prod.fst (ha_inj h1))
      · cases hinj h'
      · cases hinj h'
      · have h1 := congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj (hinj h')))
        exact hne h1
    have hLV_len : LV.length = S.card := by simp [LV]
    have hLs_pw : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin Ls.length)))
        (fun i : Fin Ls.length => Ls[i.val]) := by
      intro i _ j _ hij
      change Disjoint Ls[i.val] Ls[j.val]
      have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      by_cases hi : i.val < LV.length
      · have hvi_get : Ls[i.val] = lineV n m k h r a (S.toList[i.val]'(by simpa [LV] using hi)) := by
          simp [Ls, List.getElem_append_left hi, LV]
        have hvi_mem : S.toList[i.val]'(by simpa [LV] using hi) ∈ S :=
          Finset.mem_toList.mp (List.getElem_mem _)
        by_cases hj : j.val < LV.length
        · have hvj_get : Ls[j.val] = lineV n m k h r a (S.toList[j.val]'(by simpa [LV] using hj)) := by
            simp [Ls, List.getElem_append_left hj, LV]
          rw [hvi_get, hvj_get]
          apply hdisj_VV
          intro heq
          have hnd := S.nodup_toList
          exact hne ((List.Nodup.getElem_inj_iff hnd).mp heq)
        · have hjE : j.val - LV.length < m := by have := j.isLt; omega
          have hvj_get : Ls[j.val] = edgeLine ⟨j.val - LV.length, hjE⟩ := by
            have hjge : LV.length ≤ j.val := by omega
            simp [Ls, List.getElem_append_right hjge, LE]
          rw [hvi_get, hvj_get]
          exact hdisj_VE _ hvi_mem _
      · have hiE : i.val - LV.length < m := by have := i.isLt; omega
        have hige : LV.length ≤ i.val := by omega
        have hvi_get : Ls[i.val] = edgeLine ⟨i.val - LV.length, hiE⟩ := by
          simp [Ls, List.getElem_append_right hige, LE]
        by_cases hj : j.val < LV.length
        · have hvj_get : Ls[j.val] = lineV n m k h r a (S.toList[j.val]'(by simpa [LV] using hj)) := by
            simp [Ls, List.getElem_append_left hj, LV]
          have hvj_mem : S.toList[j.val]'(by simpa [LV] using hj) ∈ S :=
            Finset.mem_toList.mp (List.getElem_mem _)
          rw [hvi_get, hvj_get]
          exact (hdisj_VE _ hvj_mem _).symm
        · have hjE : j.val - LV.length < m := by have := j.isLt; omega
          have hjge : LV.length ≤ j.val := by omega
          have hvj_get : Ls[j.val] = edgeLine ⟨j.val - LV.length, hjE⟩ := by
            simp [Ls, List.getElem_append_right hjge, LE]
          rw [hvi_get, hvj_get]
          apply hdisj_EE
          intro heq
          have : i.val - LV.length = j.val - LV.length := congrArg Fin.val heq
          omega
    let U : Finset (Word k h r) := Finset.univ.biUnion (fun i : Fin Ls.length => Ls[i.val])
    have hU_sub : U ⊆ A := by
      intro w hw
      obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp hw
      exact hLs_sub _ (List.getElem_mem i.isLt) hwi
    have hU_card : U.card = 3 * Ls.length := by
      rw [Finset.card_biUnion hLs_pw]
      have h3 : ∀ i : Fin Ls.length, (Ls[i.val]).card = 3 :=
        fun i => hLs_card _ (List.getElem_mem i.isLt)
      simp_rw [h3]
      simp [Nat.mul_comm]
    have hU_le_A : 3 * Ls.length ≤ 3 * n + 3 * m + d := by
      rw [← hU_card, ← hAcard]
      exact Finset.card_le_card hU_sub
    have hqb : Ls.length ≤ b := by omega
    let Rem : Finset (Word k h r) := A \ U
    let rem : List (Word k h r) := Rem.toList
    have hrem_len : rem.length ≤ 2 * (b - Ls.length) := by
      have hRem_card : Rem.card = A.card - U.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hU_sub]
      have hlen : rem.length = Rem.card := Finset.length_toList Rem
      omega
    let bank : Fin b → Finset (Word k h r) := fun j =>
      if hj : j.val < Ls.length then Ls[j.val]
      else ((rem.drop (2 * (j.val - Ls.length))).take 2).toFinset
    refine ⟨bank, ?_, ?_⟩
    · intro w
      constructor
      · intro hw
        by_cases hwU : w ∈ U
        · obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp hwU
          refine ⟨⟨i.val, lt_of_lt_of_le i.isLt hqb⟩, ?_⟩
          simp only [bank, dif_pos i.isLt]
          exact hwi
        · have hwR : w ∈ rem := Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hw, hwU⟩)
          obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hwR
          let t := idx / 2
          have ht_lt : t < b - Ls.length := by omega
          have hj_lt : Ls.length + t < b := by omega
          refine ⟨⟨Ls.length + t, hj_lt⟩, ?_⟩
          have hnot : ¬ (Ls.length + t < Ls.length) := by omega
          simp only [bank, dif_neg hnot]
          rw [List.mem_toFinset]
          have hsub_eq : Ls.length + t - Ls.length = t := by omega
          rw [hsub_eq]
          have hdrop_len : idx - 2 * t < (rem.drop (2 * t)).length := by
            rw [List.length_drop]; omega
          have htake_lt : idx - 2 * t < ((rem.drop (2 * t)).take 2).length := by
            rw [List.length_take]; omega
          rw [← hget]
          have hget2 : ((rem.drop (2 * t)).take 2)[idx - 2 * t]'htake_lt = rem[idx]'hidx := by
            rw [List.getElem_take, List.getElem_drop]
            congr 1
            omega
          rw [← hget2]
          exact List.getElem_mem htake_lt
      · rintro ⟨j, hwj⟩
        by_cases hj : j.val < Ls.length
        · simp only [bank, dif_pos hj] at hwj
          exact hLs_sub _ (List.getElem_mem hj) hwj
        · simp only [bank, dif_neg hj, List.mem_toFinset] at hwj
          have hw_drop := List.mem_of_mem_take hwj
          have hw_rem := List.mem_of_mem_drop hw_drop
          exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hw_rem)).1
    · intro j
      by_cases hj : j.val < Ls.length
      · simp only [bank, dif_pos hj]
        exact hLs_leg _ (List.getElem_mem hj)
      · simp only [bank, dif_neg hj]
        apply isLegal_of_card_le_two
        calc ((rem.drop (2 * (j.val - Ls.length))).take 2).toFinset.card
            ≤ ((rem.drop (2 * (j.val - Ls.length))).take 2).length := List.toFinset_card_le _
          _ ≤ 2 := List.length_take_le _ _

end PEqualNP.Outside.L_lib_2974_aux

theorem PEqualNP.Outside.L_lib_2974 :
∀ n m k h r : Nat, n ≤ 2^k → m ≤ 2^h →
  ∀ a : Fin m × Bool → Fin n × Fin 3, Function.Injective a →
  (∀ e, (a (e,false)).1 ≠ (a (e,true)).1) →
  let C := 2^(r+1)
  let W := Fin (1 + max (k+h+2) (r+1)) → Fin 3
  let I := (Fin n × Fin 3) ⊕ ((Fin m × Fin 4) ⊕ Fin C)
  ∃ code : I → W, Function.Injective code ∧
    ∀ (on : Fin m → Bool) (d : Nat), d ≤ C →
    let A := (Finset.univ.filter (fun i : I => Sum.elim (fun _ => true)
      (Sum.elim (fun z : Fin m × Fin 4 =>
        decide (z.2 < 2) || (if on z.1 then decide (z.2 = 2) else decide (z.2 = 3)))
        (fun j : Fin C => decide (j.val < d))) i)).image code
    let lines := A.powerset.filter (fun s => s.card = 3 ∧ s.sum (fun w => w) = 0)
    A.card = 3*n + 3*m + d ∧
    (∀ w ∈ A, (lines.filter (fun s => w ∈ s)).card ≤ 2) ∧
    ∀ b : Nat,
      (∃ bank : Fin b → Finset W, (∀ w, w ∈ A ↔ ∃ j, w ∈ bank j) ∧
        ∀ j i, (∀ u ∈ bank j, ∀ v ∈ bank j, u i = v i) ∨
          (∀ u ∈ bank j, ∀ v ∈ bank j, u i = v i → u = v)) ↔
      ∃ S : Finset (Fin n), 3*n + 2*m + d ≤ 2*b + S.card ∧
        ∀ e, on e = true → ¬ ((a (e,false)).1 ∈ S ∧ (a (e,true)).1 ∈ S) := by
  intro n m k h r hn hm a ha_inj ha_ne C W I
  refine ⟨PEqualNP.Outside.L_lib_2974_aux.code n m k h r a,
    PEqualNP.Outside.L_lib_2974_aux.code_inj n m k h r hn hm a ha_ne, ?_⟩
  intro on d hd A lines
  have hinj := PEqualNP.Outside.L_lib_2974_aux.code_inj n m k h r hn hm a ha_ne
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj]
    exact PEqualNP.Outside.L_lib_2974_aux.activeI_card n m r on d hd
  · exact PEqualNP.Outside.L_lib_2974_aux.degree_le_two n m k h r hn hm a ha_inj ha_ne on d
  · intro b
    exact PEqualNP.Outside.L_lib_2974_aux.bank_iff_indep n m k h r hn hm a ha_inj ha_ne on d hd b

