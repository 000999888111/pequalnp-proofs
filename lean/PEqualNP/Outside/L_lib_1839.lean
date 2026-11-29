import Mathlib

namespace PEqualNP.Outside.L_lib_1839

lemma sum_eq_of_le {k : Nat} (x y : Fin k → Fin 4) (hxy : x ≤ y)
    (h : ∑ v, (y v).val ≤ ∑ v, (x v).val) : x = y := by
  funext i
  by_contra hne
  have hlt : (x i).val < (y i).val := lt_of_le_of_ne (hxy i) (fun h => hne (Fin.ext h))
  have : ∑ v, (x v).val < ∑ v, (y v).val :=
    Finset.sum_lt_sum (fun v _ => hxy v) ⟨i, Finset.mem_univ _, hlt⟩
  omega

/-- A lattice of height vectors has a chain that meets every coordinate value. -/
lemma chain_exists {n : Nat} (L : Finset (Fin n → Fin 4))
    (h0 : (fun _ => 0) ∈ L) (h3 : (fun _ => 3) ∈ L)
    (hsup : ∀ x ∈ L, ∀ y ∈ L, x ⊔ y ∈ L) (hinf : ∀ x ∈ L, ∀ y ∈ L, x ⊓ y ∈ L) :
    ∃ C : Finset (Fin n → Fin 4), C ⊆ L ∧ (∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x) ∧
      (fun _ => 0) ∈ C ∧ (fun _ => 3) ∈ C ∧ ∀ h ∈ L, ∀ i, ∃ c ∈ C, c i = h i := by
  classical
  have le3 : ∀ a : Fin 4, a ≤ 3 := by decide
  have le0 : ∀ a : Fin 4, 0 ≤ a := by decide
  set P := L.powerset.filter (fun C => (∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x) ∧
    (fun _ => 0) ∈ C ∧ (fun _ => 3) ∈ C) with hP
  have hne : P.Nonempty := by
    refine ⟨{(fun _ => 0), (fun _ => 3)}, ?_⟩
    rw [hP, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_, by simp, by simp⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h0
      · exact h3
    · intro x hx y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl
      · exact Or.inl (fun v => le0 _)
      · exact Or.inr (fun v => le3 _)
  obtain ⟨C, hC, hmax⟩ := Finset.exists_max_image P Finset.card hne
  rw [hP, Finset.mem_filter, Finset.mem_powerset] at hC
  obtain ⟨hCL, hch, hb, ht⟩ := hC
  refine ⟨C, hCL, hch, hb, ht, ?_⟩
  intro h hh i
  by_contra hno
  have hno' : ∀ c ∈ C, c i ≠ h i := fun c hc e => hno ⟨c, hc, e⟩
  have blo : (fun _ => 0) ∈ C.filter (fun c => c i < h i) :=
    Finset.mem_filter.mpr ⟨hb, lt_of_le_of_ne (le0 _) (hno' _ hb)⟩
  have bhi : (fun _ => 3) ∈ C.filter (fun c => h i < c i) :=
    Finset.mem_filter.mpr ⟨ht, lt_of_le_of_ne (le3 _) (Ne.symm (hno' _ ht))⟩
  obtain ⟨u, hu, humax⟩ := Finset.exists_max_image _ (fun c => ∑ v, (c v).val) ⟨_, blo⟩
  obtain ⟨w, hw, hwmin⟩ := Finset.exists_min_image _ (fun c => ∑ v, (c v).val) ⟨_, bhi⟩
  have hu' := Finset.mem_filter.mp hu
  have hw' := Finset.mem_filter.mp hw
  have lou : ∀ c ∈ C, c i < h i → c ≤ u := by
    intro c hc hlt
    rcases hch c hc u hu'.1 with h1 | h1
    · exact h1
    · have := sum_eq_of_le u c h1 (humax c (Finset.mem_filter.mpr ⟨hc, hlt⟩))
      exact this ▸ le_rfl
  have hiw : ∀ c ∈ C, h i < c i → w ≤ c := by
    intro c hc hlt
    rcases hch w hw'.1 c hc with h1 | h1
    · exact h1
    · have := sum_eq_of_le c w h1 (hwmin c (Finset.mem_filter.mpr ⟨hc, hlt⟩))
      exact this ▸ le_rfl
  have uw : u ≤ w := by
    rcases hch u hu'.1 w hw'.1 with h1 | h1
    · exact h1
    · exact absurd (lt_of_le_of_lt (h1 i) hu'.2) (not_lt.mpr hw'.2.le)
  set x := (h ⊔ u) ⊓ w with hx
  have hxL : x ∈ L := hinf _ (hsup _ hh _ (hCL hu'.1)) _ (hCL hw'.1)
  have ux : u ≤ x := le_inf le_sup_right uw
  have xw : x ≤ w := inf_le_right
  have hxi : x i = h i := by
    show (h i ⊔ u i) ⊓ w i = h i
    rw [sup_eq_left.mpr hu'.2.le, inf_eq_left.mpr hw'.2.le]
  have hxC : x ∉ C := fun hc => hno' x hc hxi
  have comp : ∀ c ∈ C, x ≤ c ∨ c ≤ x := by
    intro c hc
    rcases lt_or_gt_of_ne (hno' c hc) with h1 | h1
    · exact Or.inr (le_trans (lou c hc h1) ux)
    · exact Or.inl (le_trans xw (hiw c hc h1))
  have hnew : insert x C ∈ P := by
    rw [hP, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.insert_subset hxL hCL, ?_, Finset.mem_insert_of_mem hb,
      Finset.mem_insert_of_mem ht⟩
    intro a ha b hb'
    rcases Finset.mem_insert.mp ha with e1 | ha1
    · rcases Finset.mem_insert.mp hb' with e2 | hb1
      · rw [e1, e2]; exact Or.inl le_rfl
      · rw [e1]; exact comp b hb1
    · rcases Finset.mem_insert.mp hb' with e2 | hb1
      · rw [e2]; exact (comp a ha1).symm
      · exact hch a ha1 b hb1
  have := hmax _ hnew
  rw [Finset.card_insert_of_notMem hxC] at this
  omega

/-- Select at most `3k+1` members of the chain, one for each terminal word. -/
lemma select {n k : Nat} (port : Fin k → Fin n) (C : Finset (Fin n → Fin 4))
    (hch : ∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x)
    (hb : (fun _ => 0) ∈ C) (ht : (fun _ => 3) ∈ C) :
    ∃ (l : Nat) (G : Fin (l+1) → Fin n → Fin 4), l ≤ 3*k ∧
      (∀ s, G s ∈ C) ∧
      (G 0 = (fun _ => 0) ∨ G 0 = (fun _ => 3)) ∧
      (G (Fin.last l) = (fun _ => 0) ∨ G (Fin.last l) = (fun _ => 3)) ∧
      (∀ c ∈ C, ∃ s, ∀ i, G s (port i) = c (port i)) ∧
      (∀ i, Monotone (fun s => G s (port i))) := by
  classical
  set σ : (Fin n → Fin 4) → Nat := fun c => ∑ i, (c (port i)).val with hσ
  have σle : ∀ c, σ c ≤ 3*k := by
    intro c
    have : ∑ i, (c (port i)).val ≤ ∑ _i : Fin k, 3 :=
      Finset.sum_le_sum (fun i _ => by have := (c (port i)).isLt; omega)
    simp at this
    simp only [hσ]
    omega
  have σ0 : σ (fun _ => 0) = 0 := by simp [hσ]
  have σ3 : σ (fun _ => 3) = 3*k := by
    have e : ((3 : Fin 4)).val = 3 := rfl
    simp [hσ, mul_comm]
  have same : ∀ x ∈ C, ∀ y ∈ C, σ x ≤ σ y → ∀ i, x (port i) ≤ y (port i) := by
    intro x hx y hy hxy i
    rcases hch x hx y hy with h | h
    · exact h _
    · have := sum_eq_of_le (fun i => y (port i)) (fun i => x (port i)) (fun i => h _) hxy
      exact le_of_eq (congrFun this i).symm
  set S := C.image σ with hS
  have S0 : 0 ∈ S := Finset.mem_image.mpr ⟨_, hb, σ0⟩
  have S3 : 3*k ∈ S := Finset.mem_image.mpr ⟨_, ht, σ3⟩
  have hSne : S.Nonempty := ⟨0, S0⟩
  have hpos : 0 < S.card := Finset.card_pos.mpr hSne
  have hcard : S.card ≤ 3*k+1 := by
    have : S ⊆ Finset.range (3*k+1) := by
      intro a ha
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (σle c))
    simpa using Finset.card_le_card this
  obtain ⟨l, hl⟩ : ∃ l, S.card = l+1 := ⟨S.card - 1, by omega⟩
  set em := S.orderEmbOfFin hl with hem
  have rep : ∀ a ∈ S, ∃ c ∈ C, σ c = a ∧ (a = 0 → c = (fun _ => 0)) ∧
      (a = 3*k → c = (fun _ => 0) ∨ c = (fun _ => 3)) := by
    intro a ha
    by_cases h1 : a = 0
    · exact ⟨_, hb, by rw [σ0, h1], fun _ => rfl, fun _ => Or.inl rfl⟩
    by_cases h2 : a = 3*k
    · exact ⟨_, ht, by rw [σ3, h2], fun h => absurd h h1, fun _ => Or.inr rfl⟩
    obtain ⟨c, hc, e⟩ := Finset.mem_image.mp ha
    exact ⟨c, hc, e, fun h => absurd h h1, fun h => absurd h h2⟩
  have memS : ∀ s, em s ∈ S := fun s => Finset.orderEmbOfFin_mem S hl s
  choose R hRC hRσ hR0 hR3 using fun s => rep (em s) (memS s)
  have surj : ∀ a ∈ S, ∃ s, em s = a := by
    intro a ha
    have : a ∈ Set.range em := by
      rw [hem, Finset.range_orderEmbOfFin]; exact ha
    exact this
  have first : em 0 = 0 := by
    obtain ⟨s, hs⟩ := surj 0 S0
    have := em.monotone (Fin.zero_le s)
    omega
  have last : em (Fin.last l) = 3*k := by
    obtain ⟨s, hs⟩ := surj _ S3
    have h1 := em.monotone (Fin.le_last s)
    have h2 := σle (R (Fin.last l))
    rw [hRσ] at h2
    omega
  refine ⟨l, R, by omega, hRC, Or.inl (hR0 0 first), hR3 _ last, ?_, ?_⟩
  · intro c hc
    obtain ⟨s, hs⟩ := surj (σ c) (Finset.mem_image_of_mem _ hc)
    have e : σ (R s) = σ c := by rw [hRσ, hs]
    exact ⟨s, fun i => le_antisymm (same _ (hRC s) _ hc e.le i) (same _ hc _ (hRC s) e.ge i)⟩
  · intro i s t hst
    refine same _ (hRC s) _ (hRC t) ?_ i
    rw [hRσ, hRσ]
    exact em.monotone hst

lemma crossing {l : Nat} (x : Fin (l+1) → Fin 4) (hx : Monotone x) (p : Nat) :
    (Finset.univ.filter (fun s : Fin l => (x s.castSucc).val < p ∧ p ≤ (x s.succ).val)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have : (x a.succ).val ≤ (x b.castSucc).val :=
      hx (show a.succ ≤ b.castSucc from Fin.succ_le_castSucc_iff.mpr h)
    omega
  · have : (x b.succ).val ≤ (x a.castSucc).val :=
      hx (show b.succ ≤ a.castSucc from Fin.succ_le_castSucc_iff.mpr h)
    omega

/-- Colour obtained from the base colour by a height. -/
def col (c : Fin 3) (h : Int) : Fin 3 :=
  ⟨(((c.val : Int) + 2 * h) % 3).toNat, by omega⟩

lemma col_val (c : Fin 3) (h : Int) : ((col c h).val : Int) = ((c.val : Int) + 2 * h) % 3 := by
  simp only [col]
  omega

lemma changes {l : Nat} (x : Fin (l+1) → Fin 4) (hx : Monotone x) (c a : Fin 3) :
    (Finset.univ.filter (fun s : Fin l =>
      ¬ (col c ((x s.castSucc).val) = a ↔ col c ((x s.succ).val) = a))).card ≤ 2 := by
  have key : ∃ p q : Nat, ∀ u v : Fin 4, u ≤ v → ¬ (col c u.val = a ↔ col c v.val = a) →
      (u.val < p ∧ p ≤ v.val) ∨ (u.val < q ∧ q ≤ v.val) := by
    revert c a
    intro c a
    have : ∀ c a : Fin 3, ∃ p : Fin 4, ∃ q : Fin 4, ∀ u v : Fin 4, u ≤ v →
        ¬ (col c u.val = a ↔ col c v.val = a) →
        (u.val < p.val ∧ p.val ≤ v.val) ∨ (u.val < q.val ∧ q.val ≤ v.val) := by
      unfold col
      decide
    obtain ⟨p, q, h⟩ := this c a
    exact ⟨p.val, q.val, h⟩
  obtain ⟨p, q, h⟩ := key
  refine le_trans (Finset.card_le_card (t :=
    (Finset.univ.filter (fun s : Fin l => (x s.castSucc).val < p ∧ p ≤ (x s.succ).val)) ∪
    (Finset.univ.filter (fun s : Fin l => (x s.castSucc).val < q ∧ q ≤ (x s.succ).val))) ?_)
    (le_trans (Finset.card_union_le _ _) (Nat.add_le_add (crossing x hx p) (crossing x hx q)))
  intro s hs
  rw [Finset.mem_filter] at hs
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  rcases h _ _ (hx (Fin.castSucc_lt_succ (i := s)).le) hs.2 with h1 | h1
  · exact Or.inl ⟨Finset.mem_univ _, h1⟩
  · exact Or.inr ⟨Finset.mem_univ _, h1⟩

/-- An edge function orthogonal to all circulations is a potential difference. -/
lemma potential {n m : Nat} (src dst : Fin m → Fin (n+1)) (δ : Fin m → Int)
    (conn : ∀ v : Fin (n+1), Relation.ReflTransGen
      (fun u v => ∃ e, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)) 0 v)
    (orth : ∀ d : Fin m → Int, (∀ v : Fin (n+1),
      (∑ e : Fin m, if src e = v then d e else 0) =
      (∑ e : Fin m, if dst e = v then d e else 0)) → ∑ e, d e * δ e = 0) :
    ∃ p : Fin (n+1) → Int, ∀ e, δ e = p (dst e) - p (src e) := by
  classical
  let dv : (Fin m → Int) → Fin (n+1) → Int := fun w x =>
    (∑ e : Fin m, if src e = x then w e else 0) - (∑ e : Fin m, if dst e = x then w e else 0)
  have dvadd : ∀ a b x, dv (a + b) x = dv a x + dv b x := by
    intro a b x
    have : ∀ f : Fin m → Fin (n+1), (∑ e : Fin m, if f e = x then (a+b) e else 0) =
        (∑ e : Fin m, if f e = x then a e else 0) + (∑ e : Fin m, if f e = x then b e else 0) := by
      intro f
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      split <;> simp
    simp only [dv, this]
    ring
  have dvsub : ∀ a b x, dv (a - b) x = dv a x - dv b x := by
    intro a b x
    have h := dvadd (a - b) b x
    rw [sub_add_cancel] at h
    omega
  have dvs : ∀ (e : Fin m) (c : Int) x, dv (Pi.single e c) x =
      (if src e = x then c else 0) - (if dst e = x then c else 0) := by
    intro e c x
    have : ∀ f : Fin m → Fin (n+1),
        (∑ e' : Fin m, if f e' = x then (Pi.single e c : Fin m → Int) e' else 0) =
        if f e = x then c else 0 := by
      intro f
      rw [Finset.sum_eq_single e]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    simp only [dv, this]
  have walk : ∀ v : Fin (n+1), ∃ w : Fin m → Int, ∀ x,
      dv w x = (if (0 : Fin (n+1)) = x then 1 else 0) - (if v = x then 1 else 0) := by
    intro v
    induction conn v with
    | refl => exact ⟨0, fun x => by simp [dv]⟩
    | tail _ hadj ih =>
      obtain ⟨w, hw⟩ := ih
      obtain ⟨e, he | he⟩ := hadj
      · refine ⟨w + Pi.single e 1, fun x => ?_⟩
        rw [dvadd, hw, dvs, he.1, he.2]
        ring
      · refine ⟨w + Pi.single e (-1), fun x => ?_⟩
        rw [dvadd, hw, dvs, he.1, he.2]
        split_ifs <;> omega
  choose W hW using walk
  refine ⟨fun v => ∑ e, W v e * δ e, fun e => ?_⟩
  have h := orth (W (src e) + Pi.single e 1 - W (dst e)) (by
    intro x
    have : dv (W (src e) + Pi.single e 1 - W (dst e)) x = 0 := by
      rw [dvsub, dvadd, hW, hW, dvs]
      ring
    simp only [dv] at this
    omega)
  have s1 : ∑ e', (Pi.single e 1 : Fin m → Int) e' * δ e' = δ e := by
    rw [Finset.sum_eq_single e]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  simp only [Pi.sub_apply, Pi.add_apply, sub_mul, add_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, s1] at h
  simp only
  omega

lemma circ_grad {n m : Nat} (src dst : Fin m → Fin (n+1)) (d : Fin m → Int)
    (hd : ∀ v : Fin (n+1),
      (∑ e : Fin m, if src e = v then d e else 0) =
      (∑ e : Fin m, if dst e = v then d e else 0))
    (h : Fin (n+1) → Int) : ∑ e, d e * (h (dst e) - h (src e)) = 0 := by
  have key : ∀ f : Fin m → Fin (n+1),
      ∑ e, d e * h (f e) = ∑ v, h v * (∑ e, if f e = v then d e else 0) := by
    intro f
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [Finset.sum_eq_single (f e)]
    · simp [mul_comm]
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [key dst, key src]
  simp only [hd, sub_self]

end PEqualNP.Outside.L_lib_1839

open PEqualNP.Outside.L_lib_1839 in
theorem PEqualNP.Outside.L_lib_1839 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n m k : Nat) (src dst : Fin m → Fin (n+1)) (port : Fin k → Fin (n+1)),
  let V := Fin (n+1)
  let adj := fun u v : V => ∃ e, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)
  let circ := fun (d : Fin m → Int) => ∀ v : V,
    (∑ e : Fin m, if src e = v then d e else 0) =
    (∑ e : Fin m, if dst e = v then d e else 0)
  let step := fun (f : V → Fin 3) (e : Fin m) =>
    if ((f (src e)).val+1) % 3 = (f (dst e)).val then (1 : Int) else -1
  let proper := fun (f : V → Fin 3) => ∀ e, f (src e) ≠ f (dst e)
  (∀ v : V, Relation.ReflTransGen adj 0 v) →
  ∀ (g : V → Fin 3), proper g → ∀ (A : V → Fin 3 → Bool),
  let good := fun f : V → Fin 3 => proper f ∧ (∀ v, A v (f v) = true) ∧
    ∀ d, circ d → (∑ e : Fin m, d e * step f e) = ∑ e : Fin m, d e * step g e
  ∀ b : V → Fin 3, good b →
  ∃ (l : Nat) (F : Fin (l+1) → V → Fin 3),
    l ≤ 3*k ∧ F 0 = b ∧ F (Fin.last l) = b ∧ (∀ s, good (F s)) ∧
    (∀ i a, (∃ f, good f ∧ f (port i) = a) ↔ ∃ s, F s (port i) = a) ∧
    ∀ i a, (Finset.univ.filter (fun s : Fin l =>
      ¬ (F s.castSucc (port i) = a ↔ F s.succ (port i) = a))).card ≤ 2 := by
  intro n m k src dst port V adj circ step proper conn g _ A good b hb
  obtain ⟨hbp, hbA, hbw⟩ := hb
  have cv : ∀ d : Fin m → Int, circ d → ∀ v : Fin (n+1),
      (∑ e : Fin m, if src e = v then d e else 0) =
      (∑ e : Fin m, if dst e = v then d e else 0) := by
    intro d h v
    convert h v
  have cv' : ∀ d : Fin m → Int, (∀ v : Fin (n+1),
      (∑ e : Fin m, if src e = v then d e else 0) =
      (∑ e : Fin m, if dst e = v then d e else 0)) → circ d := by
    intro d h v
    convert h v
  have sb : ∀ e, (step b e = 1 ∨ step b e = -1) ∧
      (((b (dst e)).val : Int) - (b (src e)).val - step b e) % 3 = 0 := by
    intro e
    have h1 := (b (src e)).isLt
    have h2 := (b (dst e)).isLt
    have h3 : (b (src e)).val ≠ (b (dst e)).val := fun h => hbp e (Fin.ext h)
    simp only [step]
    split_ifs <;> omega
  have st : ∀ f : V → Fin 3, ∀ e, f (src e) ≠ f (dst e) →
      (step f e = 1 ∨ step f e = -1) ∧
      (((f (dst e)).val : Int) - (f (src e)).val - step f e) % 3 = 0 := by
    intro f e hne
    have h1 := (f (src e)).isLt
    have h2 := (f (dst e)).isLt
    have h3 : (f (src e)).val ≠ (f (dst e)).val := fun h => hne (Fin.ext h)
    simp only [step]
    split_ifs <;> omega
  let valid : (V → Int) → Prop := fun h =>
    (∀ e, step b e + 2 * (h (dst e) - h (src e)) = 1 ∨
      step b e + 2 * (h (dst e) - h (src e)) = -1) ∧
    ∀ v, A v (col (b v) (h v)) = true
  -- valid heights give good colourings
  have vgood : ∀ h, valid h → good (fun v => col (b v) (h v)) := by
    intro h hv
    have pr : proper (fun v => col (b v) (h v)) := by
      intro e heq
      have e1 := congrArg (fun c : Fin 3 => (c.val : Int)) heq
      simp only [col_val] at e1
      have := hv.1 e
      have := (sb e).2
      omega
    have stp : ∀ e, step (fun v => col (b v) (h v)) e =
        step b e + 2 * (h (dst e) - h (src e)) := by
      intro e
      have h1 := st (fun v => col (b v) (h v)) e (pr e)
      have e1 := col_val (b (src e)) (h (src e))
      have e2 := col_val (b (dst e)) (h (dst e))
      have := hv.1 e
      have := (sb e).2
      omega
    refine ⟨pr, hv.2, fun d hd => ?_⟩
    rw [← hbw d hd]
    have z := circ_grad src dst d (cv d hd) h
    have : ∑ e, d e * step (fun v => col (b v) (h v)) e =
        ∑ e, d e * step b e + 2 * ∑ e, d e * (h (dst e) - h (src e)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      rw [stp]
      ring
    rw [this, z]
    ring
  -- every good colouring has a height
  have lift : ∀ f, good f → ∃ h, valid h ∧ ∀ v, col (b v) (h v) = f v := by
    intro f hf
    obtain ⟨hfp, hfA, hfw⟩ := hf
    obtain ⟨p, hp⟩ := potential src dst (fun e => step f e - step b e) conn (by
      intro d hd
      simp only [mul_sub, Finset.sum_sub_distrib]
      have hd' : circ d := cv' d hd
      rw [hfw d hd', hbw d hd', sub_self])
    have ind : ∀ v : V, (p v - p 0) % 2 = 0 ∧
        ((((f v).val : Int) - (b v).val) - (((f 0).val : Int) - (b 0).val) - (p v - p 0)) % 3 = 0 := by
      intro v
      induction conn v with
      | refl => simp
      | tail _ hadj ih =>
        obtain ⟨e, he⟩ := hadj
        have h1 := st f e (hfp e)
        have h2 := sb e
        have h3 := hp e
        rcases he with ⟨he1, he2⟩ | ⟨he1, he2⟩
        · rw [he1] at h1 h2 h3
          rw [he2] at h1 h2 h3
          omega
        · rw [he1] at h1 h2 h3
          rw [he2] at h1 h2 h3
          omega
    let h : V → Int := fun v => (p v - p 0) / 2 + 2 * (((f 0).val : Int) - (b 0).val)
    have hc : ∀ v, col (b v) (h v) = f v := by
      intro v
      apply Fin.ext
      have e1 := col_val (b v) (h v)
      have := ind v
      have := (f v).isLt
      simp only [h] at e1 ⊢
      omega
    refine ⟨h, ⟨fun e => ?_, fun v => by rw [hc]; exact hfA v⟩, hc⟩
    have h1 := (st f e (hfp e)).1
    have h3 := hp e
    have := (ind (src e)).1
    have := (ind (dst e)).1
    simp only [h]
    omega
  let H : (V → Fin 4) → V → Int := fun t v => ((t v).val : Int)
  let L : Finset (Fin (n+1) → Fin 4) := Finset.univ.filter (fun t => valid (H t))
  have memL : ∀ t, t ∈ L ↔ valid (H t) := fun t => by simp [L]
  have const : ∀ j : Fin 4, (∀ v, col (b v) (j.val : Int) = b v) → (fun _ => j) ∈ L := by
    intro j hj
    rw [memL]
    refine ⟨fun e => ?_, fun v => ?_⟩
    · have := (sb e).1
      simp only [H]
      omega
    · simp only [H]
      rw [hj]; exact hbA v
  have col0 : ∀ v, col (b v) (((0 : Fin 4)).val : Int) = b v := by
    intro v
    apply Fin.ext
    have e1 := col_val (b v) (((0 : Fin 4)).val : Int)
    have e2 : ((0 : Fin 4)).val = 0 := rfl
    have := (b v).isLt
    rw [e2] at e1 ⊢
    omega
  have col3 : ∀ v, col (b v) (((3 : Fin 4)).val : Int) = b v := by
    intro v
    apply Fin.ext
    have e1 := col_val (b v) (((3 : Fin 4)).val : Int)
    have e2 : ((3 : Fin 4)).val = 3 := rfl
    have := (b v).isLt
    rw [e2] at e1 ⊢
    omega
  have lat : ∀ x ∈ L, ∀ y ∈ L, x ⊔ y ∈ L ∧ x ⊓ y ∈ L := by
    intro x hx y hy
    rw [memL] at hx hy
    have vs : ∀ v, ((x ⊔ y) v).val = max (x v).val (y v).val ∧
        ((x ⊓ y) v).val = min (x v).val (y v).val := by
      intro v
      have : ∀ a c : Fin 4, (a ⊔ c).val = max a.val c.val ∧ (a ⊓ c).val = min a.val c.val := by
        decide
      exact this (x v) (y v)
    constructor
    · rw [memL]
      refine ⟨fun e => ?_, fun v => ?_⟩
      · have h1 := hx.1 e
        have h2 := hy.1 e
        have := (sb e).1
        have a := (vs (src e)).1
        have c := (vs (dst e)).1
        simp only [H] at h1 h2 ⊢
        omega
      · have a := (vs v).1
        rcases le_total (x v).val (y v).val with h | h
        · rw [max_eq_right h] at a
          have := hy.2 v
          simp only [H] at this ⊢
          rw [a]; exact this
        · rw [max_eq_left h] at a
          have := hx.2 v
          simp only [H] at this ⊢
          rw [a]; exact this
    · rw [memL]
      refine ⟨fun e => ?_, fun v => ?_⟩
      · have h1 := hx.1 e
        have h2 := hy.1 e
        have := (sb e).1
        have a := (vs (src e)).2
        have c := (vs (dst e)).2
        simp only [H] at h1 h2 ⊢
        omega
      · have a := (vs v).2
        rcases le_total (x v).val (y v).val with h | h
        · rw [min_eq_left h] at a
          have := hx.2 v
          simp only [H] at this ⊢
          rw [a]; exact this
        · rw [min_eq_right h] at a
          have := hy.2 v
          simp only [H] at this ⊢
          rw [a]; exact this
  obtain ⟨C, hCL, hch, h0, h3, hcov⟩ := chain_exists L (const 0 col0) (const 3 col3)
    (fun x hx y hy => (lat x hx y hy).1) (fun x hx y hy => (lat x hx y hy).2)
  obtain ⟨l, G, hl, hGC, hG0, hGl, hGcov, hGmono⟩ := select port C hch h0 h3
  let F : Fin (l+1) → V → Fin 3 := fun s v => col (b v) (H (G s) v)
  have Fgood : ∀ s, good (F s) := fun s => vgood _ ((memL _).mp (hCL (hGC s)))
  have Fend : ∀ s, (G s = (fun _ => 0) ∨ G s = (fun _ => 3)) → F s = b := by
    intro s hs
    funext v
    rcases hs with h | h
    · simp only [F, H, h]; exact col0 v
    · simp only [F, H, h]; exact col3 v
  refine ⟨l, F, hl, Fend _ hG0, Fend _ hGl, Fgood, ?_, ?_⟩
  · intro i a
    constructor
    · rintro ⟨f, hf, hfa⟩
      obtain ⟨h, hv, hc⟩ := lift f hf
      let c : Int := 3 * (h (port i) / 3)
      let t : V → Fin 4 := fun v => ⟨(min (max (h v - c) 0) 3).toNat, by omega⟩
      have tv : ∀ v, H t v = min (max (h v - c) 0) 3 := by
        intro v
        simp only [H, t]
        omega
      have tL : t ∈ L := by
        rw [memL]
        refine ⟨fun e => ?_, fun v => ?_⟩
        · have h1 := hv.1 e
          have := (sb e).1
          rw [tv, tv]
          omega
        · have cases3 : col (b v) (H t v) = col (b v) (h v) ∨ col (b v) (H t v) = b v := by
            have e1 := col_val (b v) (H t v)
            have e2 := col_val (b v) (h v)
            have := (b v).isLt
            have key : (H t v - h v) % 3 = 0 ∨ H t v % 3 = 0 := by
              rw [tv]
              simp only [c]
              omega
            rcases key with k1 | k1
            · left; apply Fin.ext; omega
            · right; apply Fin.ext; omega
          rcases cases3 with h1 | h1
          · rw [h1]; exact hv.2 v
          · rw [h1]; exact hbA v
      obtain ⟨x, hxC, hxi⟩ := hcov t tL (port i)
      obtain ⟨s, hs⟩ := hGcov x hxC
      refine ⟨s, ?_⟩
      rw [← hfa, ← hc]
      have e : H (G s) (port i) = H t (port i) := by
        simp only [H, hs i, hxi]
      apply Fin.ext
      have e1 := col_val (b (port i)) (H (G s) (port i))
      have e2 := col_val (b (port i)) (h (port i))
      have key : H t (port i) = h (port i) - c := by
        rw [tv]
        simp only [c]
        omega
      rw [e, key] at e1
      simp only [F]
      rw [e]
      rw [key]
      simp only [c] at e1 ⊢
      omega
    · rintro ⟨s, hs⟩
      exact ⟨F s, Fgood s, hs⟩
  · intro i a
    have := changes (fun s => G s (port i)) (hGmono i) (b (port i)) a
    convert this
