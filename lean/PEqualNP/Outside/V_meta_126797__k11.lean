import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126797__k11

-- RunD engine adapted from V_meta_126460__k10 and V_meta_126403__k10 by foudress, Apache-2.0.

theorem engine_credit_foudress_V_meta_126460_k10_Apache2 : True := trivial


open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

-- Backward extraction: NatReach d roots p bank + Avail d bank T -> RunD d (T &&& d) s ws!
theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

-- Essential variable lemma + lower_slice + lower_base + lower_iso!
theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

-- moveBits & lower_iso!
def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

-- lower_slice!
def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

-- poolCut (compact 52-bit hint!) + covers + eval6 + bar!
def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

-- covers, eval6, hw256, hk, bsr, bar, bar_all!
def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

-- Fast bitmask-decorated covers (150x faster than per-pair testBit!)
def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (_htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && zs.isPerm (S s i)


def probeSlot (hash displacement slotMask : Nat) : Nat :=
  let x := (hash ^^^ (displacement * 2654435769)) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  (y ^^^ (y >>> 13)) % (slotMask + 1)

def probeIndex (bucket slot : Nat → Nat) (bucketMask slotMask hash : Nat) : Nat :=
  let d := bucket (hash &&& bucketMask)
  if d = 0 then 0
  else slot (if d % 2 = 1 then d / 2 else probeSlot hash (d / 2) slotMask)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_true_eq]
        intro hj
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

-- Bridge: HasCircuitSize 8 fG s -> Lower mask256 xs256 (enc256 fG) lb -> lb <= s!
def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    -- Use gvN_step directly on roots=roots:
    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩


def rootCheck (dm T : Nat) (pairs : List (Nat × Nat)) (pool : List Nat)
    (S : Nat → Nat → List Nat) (htAt idxH : Nat → Nat → Nat)
    (count : Nat → Nat) (ori : List Nat → List Nat)
    (cutHitH : Nat → Nat → List Nat → Bool) (seed s : Nat) (ws : List Nat) : Bool :=
  decide (s + 1 < ws.length) || !(coversP pairs s ws) || scr dm T s pool ws ||
    (let zs := ori ws
     let h := hk seed zs
     cutHitH s h zs || foundH S count htAt idxH s h zs)

theorem lower_dag {dm T k : Nat} {roots : List Nat}
    {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH}
    (hd : dm &&& mask256 = dm)
    (hnc : isConstB dm T = false)
    (hnodup : (roots.map (· &&& dm)).Nodup)
    (hr1 : r1s = pairs.map Prod.fst) (hr2 : r2s = pairs.map Prod.snd)
    (hm : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (ho : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hdag : ∀ s ≤ k - 1, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true)
    (hroot : ∀ s < k, ((roots.map (· &&& dm)).sublists.all
      (rootCheck dm (T &&& dm) pairs pool S htAt idxH N ori cutHitH seed s)) = true) :
    Lower dm roots T k := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc' : ¬ IsConst dm T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  obtain ⟨s, ws, hs, hnd, hsub, hrun⟩ := reach_to_run hd hnc' hr ha
  let full := roots.map (· &&& dm)
  let zs := full.filter (fun x => decide (x ∈ ws))
  have hzsub : zs.Sublist full := List.filter_sublist
  have hp : ws.Perm zs := by
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ hnodup)).2 ?_
    intro x
    simp only [zs, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hsub x hx, hx⟩, fun h => h.2⟩
  have h := Run.perm hp hrun
  have hc := List.all_eq_true.1 (hroot s (by omega)) _ (List.mem_sublists.2 hzsub)
  have hl := run_len h
  simp only [rootCheck, show ¬ (s + 1 < zs.length) by omega, decide_false, Bool.false_or,
    coversP_ok hd pairs hpairs h, Bool.not_true, scr_no pool h, Bool.or_eq_true] at hc
  rcases hc with hcut' | hfound
  · exact hcut hcut' (ho h)
  · simp only [foundH, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hfound
    exact bar_all hd hr1 hr2 hm hSD hpairs ho hcut hdag s (by omega) _ hfound.1 (Run.perm hfound.2 (ho h))

theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl

def stateWires {α : Type} (read : Nat → α) (width : Nat) : Nat → Nat → List α
  | 0, _ => []
  | n + 1, ids => read (fld ids width 0) :: stateWires read width n (ids >>> width)

theorem stateWires_map {α β : Type} (f : α → β) (g : Nat → α)
    (h : Nat → β) (heq : ∀ i, h i = f (g i)) (width n ids : Nat) :
    stateWires h width n ids = (stateWires g width n ids).map f := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWires, heq, List.map_cons, ih]

def dom_17 : Nat := 0x1010101010101010
def goal_17 : Nat := 0x10000010101010
def roots_17 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_17
def pairsG : List (Nat × Nat) := [(36, 52), (60, 28), (36, 4), (60, 52), (44, 12), (36, 20), (44, 28), (44, 52), (36, 12), (60, 20), (44, 4), (60, 12), (36, 28), (44, 20), (60, 4)]
def r1sG : List Nat := [0x24, 0x3c, 0x24, 0x3c, 0x2c, 0x24, 0x2c, 0x2c, 0x24, 0x3c, 0x2c, 0x3c, 0x24, 0x2c, 0x3c]
def r2sG : List Nat := [0x34, 0x1c, 0x4, 0x34, 0xc, 0x14, 0x1c, 0x34, 0xc, 0x14, 0x4, 0xc, 0x1c, 0x14, 0x4]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x242424040404, 0x2c2c2c040404, 0x3c3c3c040404]
def goalM : Nat := goal_17 &&& dom_17
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HBW : Nat → Nat
  | 3 => 1
  | _ => 0
def HBM : Nat → Nat
  | 3 => 0
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x1
  | _, _ => 0
def HBAt (s i : Nat) := fld (HBD s (i / 512)) (HBW s) (i % 512)
def HVW : Nat → Nat
  | 3 => 1
  | _ => 0
def HVM : Nat → Nat
  | 3 => 1
  | _ => 0
def HVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x1
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x4040404000000002020000020200001000100010001000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1fffe5056eda
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x2259759952
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 61 (i % 128)
def p1At (i : Nat) := fld (W1 (i / 128)) 15 (i % 128)
def p2At (i : Nat) := fld (W2 (i / 128)) 15 (i % 128)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 3 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 3 0 = true)
def wireS (i : Nat) := if i < 3 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 3
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 256)) (SW s) (j % 256)
def SS (s j : Nat) := stateWires wireS 2 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 2 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (_ _ : Nat) : Nat := 0
def idxH (s h : Nat) := let p := HAt s h; if p = 0 then NN s else p - 1
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_17 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_17 goalM u ys) : RunD dom_17 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_17 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_17.map (· &&& dom_17)).sublists.all
  (rootCheck dom_17 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_17 roots_17 goal_17 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_17

theorem low_17 : Lower dom_17 roots_17 goal_17 4 := S_17.noCircuit

def dom_18 : Nat := 0x1111111111111111
def goal_18 : Nat := 0x111010111111111
def roots_18 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_18 : Lower dom_18 roots_18 goal_18 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1010101010101010, 32, 36)] (by decide +kernel) (by decide +kernel) low_17

def dom_195 : Nat := 0x22002200000000
def goal_195 : Nat := 0x20000200000000
def roots_195 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_195
def pairsG : List (Nat × Nat) := [(49, 53), (37, 53), (37, 33), (49, 33)]
def r1sG : List Nat := [0x31, 0x25, 0x25, 0x31]
def r2sG : List Nat := [0x35, 0x35, 0x21, 0x21]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x252525212121, 0x313131212121]
def goalM : Nat := goal_195 &&& dom_195
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HBW : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HBM : Nat → Nat
  | 2 => 0
  | 3 => 0
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x4
  | 3, 0 => 0x4
  | _, _ => 0
def HBAt (s i : Nat) := fld (HBD s (i / 512)) (HBW s) (i % 512)
def HVW : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 0
def HVM : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x4b
  | 3, 0 => 0x9c
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42d2e2
  | 3, 0 => 0xd238b83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x880000000000020002000000000080008000000000002200000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9696
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 54 (i % 128)
def p1At (i : Nat) := fld (W1 (i / 128)) 4 (i % 128)
def p2At (i : Nat) := fld (W2 (i / 128)) 4 (i % 128)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 4 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 4 0 = true)
def wireS (i : Nat) := if i < 4 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 4
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 256)) (SW s) (j % 256)
def SS (s j : Nat) := stateWires wireS 2 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 2 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (_ _ : Nat) : Nat := 0
def idxH (s h : Nat) := let p := HAt s h; if p = 0 then NN s else p - 1
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_195 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f0, 12)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_195 == dom_195) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_195 goalM u ys) : RunD dom_195 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_195 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_195.map (· &&& dom_195)).sublists.all
  (rootCheck dom_195 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_195 roots_195 goal_195 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_195

theorem low_195 : Lower dom_195 roots_195 goal_195 4 := S_195.noCircuit

def dom_196 : Nat := 0x22002200220022
def goal_196 : Nat := 0x20000200000000
def roots_196 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_196 : Lower dom_196 roots_196 goal_196 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22002200000000, 1, 33)] (by decide +kernel) (by decide +kernel) low_195

def dom_215 : Nat := 0x2222222200000000
def goal_215 : Nat := 0x20020200000000
def roots_215 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_215 : Lower dom_215 roots_215 goal_215 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2200220000000000, 53, 61)] (by decide +kernel) (by decide +kernel) low_195

def dom_216 : Nat := 0x2222222200000000
def goal_216 : Nat := 0x20020200000000
def roots_216 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_216
def pairsG : List (Nat × Nat) := [(49, 53), (37, 53), (37, 33), (45, 41), (61, 53), (49, 33), (57, 41), (57, 53), (37, 41), (45, 53), (49, 41), (45, 33), (61, 41), (57, 33), (61, 33)]
def r1sG : List Nat := [0x31, 0x25, 0x25, 0x2d, 0x3d, 0x31, 0x39, 0x39, 0x25, 0x2d, 0x31, 0x2d, 0x3d, 0x39, 0x3d]
def r2sG : List Nat := [0x35, 0x35, 0x21, 0x29, 0x35, 0x21, 0x29, 0x35, 0x29, 0x35, 0x29, 0x21, 0x29, 0x21, 0x21]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x252525212121, 0x2d2d2d212121, 0x313131212121]
def goalM : Nat := goal_216 &&& dom_216
def NN : Nat → Nat
  | 3 => 4
  | 4 => 4
  | 5 => 1
  | _ => 0
def HBW : Nat → Nat
  | 3 => 2
  | 4 => 2
  | 5 => 1
  | _ => 0
def HBM : Nat → Nat
  | 3 => 1
  | 4 => 1
  | 5 => 0
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0xb
  | 4, 0 => 0xb
  | 5, 0 => 0x1
  | _, _ => 0
def HBAt (s i : Nat) := fld (HBD s (i / 512)) (HBW s) (i % 512)
def HVW : Nat → Nat
  | 3 => 3
  | 4 => 3
  | 5 => 1
  | _ => 0
def HVM : Nat → Nat
  | 3 => 4
  | 4 => 4
  | 5 => 1
  | _ => 0
def HVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x10e2
  | 4, 0 => 0x20cc
  | 5, 0 => 0x1
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x8423410375337613
  | 4, 0 => 0x87434043037432474304
  | 5, 0 => 0x7433
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x22222020000000008888000000000002202220200000000880088880000000220022000000000080808080000000020200000000000000808080800000000000222200000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x7fffe9e3fbe7def7ad8b63d40412708b0e
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x2930527f5b3eb6154805260a4feb67d6c
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xc20084000008000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 62 (i % 128)
def p1At (i : Nat) := fld (W1 (i / 128)) 15 (i % 128)
def p2At (i : Nat) := fld (W2 (i / 128)) 15 (i % 128)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 9 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 9 0 = true)
def wireS (i : Nat) := if i < 9 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 9
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 256)) (SW s) (j % 256)
def SS (s j : Nat) := stateWires wireS 4 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 4 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (_ _ : Nat) : Nat := 0
def idxH (s h : Nat) := let p := HAt s h; if p = 0 then NN s else p - 1
def CBW : Nat → Nat
  | 3 => 6
  | 4 => 4
  | _ => 0
def CBM : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def CBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x901
  | 4, 0 => 0xae
  | 5, 0 => 0x0
  | _, _ => 0
def CBAt (s i : Nat) := fld (CBD s (i / 512)) (CBW s) (i % 512)
def CVW : Nat → Nat
  | 3 => 8
  | 4 => 7
  | _ => 0
def CVM : Nat → Nat
  | 3 => 7
  | 4 => 7
  | _ => 0
def CVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0xafcd000055d91a15
  | 4, 0 => 0xaa28ba2420003d
  | 5, 0 => 0x0
  | _, _ => 0
def CVAt (s i : Nat) := fld (CVD s (i / 512)) (CVW s) (i % 512)
def CAt (s h : Nat) := probeIndex (CBAt s) (CVAt s) (CBM s) (CVM s) h
def cutHintAt (i : Nat) := fld (HintB (i / 128)) 15 (i % 128)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_195 roots_195 4 s ws hint
  | 1 => checkCutEntry dom_215 roots_215 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let q := CAt s h
  decide (q ≠ 0) && ((q - 1) % 64 == h >>> 26) &&
    checkCutByIdx s ws (cutHintAt ((q - 1) / 64))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_216 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_195 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_215 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f0, 12)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_216 == dom_216) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_216 goalM u ys) : RunD dom_216 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_216 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_216.map (· &&& dom_216)).sublists.all
  (rootCheck dom_216 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_216 roots_216 goal_216 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_216

theorem low_216 : Lower dom_216 roots_216 goal_216 6 := S_216.noCircuit

def dom_217 : Nat := 0x2222222222222222
def goal_217 : Nat := 0x20020200000000
def roots_217 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_217 : Lower dom_217 roots_217 goal_217 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2222222200000000, 1, 33)] (by decide +kernel) (by decide +kernel) low_216

def dom_376 : Nat := 0x3000300030003
def goal_376 : Nat := 0x1000300010001
def roots_376 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_376
def pairsG : List (Nat × Nat) := [(1, 33), (1, 0), (49, 48), (17, 16), (49, 33), (1, 32), (17, 33), (1, 16), (17, 48), (17, 0), (49, 16), (49, 32), (1, 48), (17, 32), (49, 0)]
def r1sG : List Nat := [0x1, 0x1, 0x31, 0x11, 0x31, 0x1, 0x11, 0x1, 0x11, 0x11, 0x31, 0x31, 0x1, 0x11, 0x31]
def r2sG : List Nat := [0x21, 0x0, 0x30, 0x10, 0x21, 0x20, 0x21, 0x10, 0x30, 0x0, 0x10, 0x20, 0x30, 0x20, 0x0]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x10101000000, 0x111111000000, 0x313131000000]
def goalM : Nat := goal_376 &&& dom_376
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HBW : Nat → Nat
  | 3 => 1
  | _ => 0
def HBM : Nat → Nat
  | 3 => 0
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x1
  | _, _ => 0
def HBAt (s i : Nat) := fld (HBD s (i / 512)) (HBW s) (i % 512)
def HVW : Nat → Nat
  | 3 => 1
  | _ => 0
def HVM : Nat → Nat
  | 3 => 1
  | _ => 0
def HVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x1
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x3000300000000c0000000c0002000200020002
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x130537ae7fff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xe5d4ac60051
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 50 (i % 128)
def p1At (i : Nat) := fld (W1 (i / 128)) 15 (i % 128)
def p2At (i : Nat) := fld (W2 (i / 128)) 15 (i % 128)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 3 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 3 0 = true)
def wireS (i : Nat) := if i < 3 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 3
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 256)) (SW s) (j % 256)
def SS (s j : Nat) := stateWires wireS 2 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 2 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (_ _ : Nat) : Nat := 0
def idxH (s h : Nat) := let p := HAt s h; if p = 0 then NN s else p - 1
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_376 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_376 goalM u ys) : RunD dom_376 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_376 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_376.map (· &&& dom_376)).sublists.all
  (rootCheck dom_376 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_376 roots_376 goal_376 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_376

theorem low_376 : Lower dom_376 roots_376 goal_376 4 := S_376.noCircuit

def dom_398 : Nat := 0x303030303030303
def goal_398 : Nat := 0x101030301010101
def roots_398 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_398
def pairsG : List (Nat × Nat) := [(9, 41), (1, 33), (1, 0), (25, 24), (49, 48), (17, 16), (57, 56), (49, 33), (57, 41), (9, 8), (1, 41), (25, 41), (1, 32), (9, 33), (9, 24), (17, 33), (17, 24), (25, 56), (1, 16), (49, 56), (17, 48), (49, 41), (1, 8), (9, 40), (17, 0), (57, 40), (9, 0), (57, 48), (49, 16), (25, 16), (57, 33), (57, 24), (25, 8), (49, 32), (17, 41), (1, 24), (9, 56), (17, 56), (1, 48), (1, 40), (49, 40), (17, 32), (9, 32), (25, 33), (9, 16), (25, 48), (49, 24), (17, 8), (25, 40), (25, 0), (57, 8), (57, 16), (57, 32), (49, 0), (1, 56), (9, 48), (17, 40), (25, 32), (49, 8), (57, 0)]
def r1sG : List Nat := [0x9, 0x1, 0x1, 0x19, 0x31, 0x11, 0x39, 0x31, 0x39, 0x9, 0x1, 0x19, 0x1, 0x9, 0x9, 0x11, 0x11, 0x19, 0x1, 0x31, 0x11, 0x31, 0x1, 0x9, 0x11, 0x39, 0x9, 0x39, 0x31, 0x19, 0x39, 0x39, 0x19, 0x31, 0x11, 0x1, 0x9, 0x11, 0x1, 0x1, 0x31, 0x11, 0x9, 0x19, 0x9, 0x19, 0x31, 0x11, 0x19, 0x19, 0x39, 0x39, 0x39, 0x31, 0x1, 0x9, 0x11, 0x19, 0x31, 0x39]
def r2sG : List Nat := [0x29, 0x21, 0x0, 0x18, 0x30, 0x10, 0x38, 0x21, 0x29, 0x8, 0x29, 0x29, 0x20, 0x21, 0x18, 0x21, 0x18, 0x38, 0x10, 0x38, 0x30, 0x29, 0x8, 0x28, 0x0, 0x28, 0x0, 0x30, 0x10, 0x10, 0x21, 0x18, 0x8, 0x20, 0x29, 0x18, 0x38, 0x38, 0x30, 0x28, 0x28, 0x20, 0x20, 0x21, 0x10, 0x30, 0x18, 0x8, 0x28, 0x0, 0x8, 0x10, 0x20, 0x0, 0x38, 0x30, 0x28, 0x20, 0x8, 0x0]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x10101000000, 0x90909000000, 0x111111000000]
def goalM : Nat := goal_398 &&& dom_398
def NN : Nat → Nat
  | _ => 0
def HBW : Nat → Nat
  | _ => 0
def HBM : Nat → Nat
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x0
  | _, _ => 0
def HBAt (s i : Nat) := fld (HBD s (i / 512)) (HBW s) (i % 512)
def HVW : Nat → Nat
  | _ => 0
def HVM : Nat → Nat
  | _ => 0
def HVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x0
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | _ => 0
def SB : Nat → Nat → Nat
  | _, _ => 0
def WB : Nat → Nat
  | _ => 0
def W1 : Nat → Nat
  | _ => 0
def W2 : Nat → Nat
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 58 (i % 128)
def p1At (i : Nat) := fld (W1 (i / 128)) 60 (i % 128)
def p2At (i : Nat) := fld (W2 (i / 128)) 60 (i % 128)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
private theorem wireChecked : ∀ i, 0 ≤ i → i < 0 → wireOK i = true := by omega
def wireS (i : Nat) := if i < 0 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 0 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 0
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 256)) (SW s) (j % 256)
def SS (s j : Nat) := stateWires wireS 1 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 1 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (_ _ : Nat) : Nat := 0
def idxH (s h : Nat) := let p := HAt s h; if p = 0 then NN s else p - 1
def CBW : Nat → Nat
  | 3 => 1
  | _ => 0
def CBM : Nat → Nat
  | 3 => 0
  | _ => 0
def CBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x1
  | _, _ => 0
def CBAt (s i : Nat) := fld (CBD s (i / 512)) (CBW s) (i % 512)
def CVW : Nat → Nat
  | 3 => 1
  | _ => 0
def CVM : Nat → Nat
  | 3 => 1
  | _ => 0
def CVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x1
  | _, _ => 0
def CVAt (s i : Nat) := fld (CVD s (i / 512)) (CVW s) (i % 512)
def CAt (s h : Nat) := probeIndex (CBAt s) (CVAt s) (CBM s) (CVM s) h
def cutHintAt (i : Nat) := fld (HintB (i / 128)) 1 (i % 128)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_376 roots_376 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let q := CAt s h
  decide (q ≠ 0) && ((q - 1) % 64 == h >>> 26) &&
    checkCutByIdx s ws (cutHintAt ((q - 1) / 64))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_398 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_376 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_398 goalM u ys) : RunD dom_398 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_398 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_398.map (· &&& dom_398)).sublists.all
  (rootCheck dom_398 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_398 roots_398 goal_398 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_398

theorem low_398 : Lower dom_398 roots_398 goal_398 4 := S_398.noCircuit

def dom_410 : Nat := 0x30003000300030
def goal_410 : Nat := 0x30000000100010
def roots_410 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_410
def pairsG : List (Nat × Nat) := [(21, 53), (37, 53), (36, 52), (5, 4), (36, 4), (21, 20), (5, 53), (36, 53), (21, 52), (36, 20), (5, 20), (37, 52), (21, 4), (37, 4), (5, 52), (37, 20)]
def r1sG : List Nat := [0x15, 0x25, 0x24, 0x5, 0x24, 0x15, 0x5, 0x24, 0x15, 0x24, 0x5, 0x25, 0x15, 0x25, 0x5, 0x25]
def r2sG : List Nat := [0x35, 0x35, 0x34, 0x4, 0x4, 0x14, 0x35, 0x35, 0x34, 0x14, 0x14, 0x34, 0x4, 0x4, 0x34, 0x14]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x50505040404, 0x151515040404, 0x242424040404]
def goalM : Nat := goal_410 &&& dom_410
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HBW : Nat → Nat
  | 3 => 2
  | _ => 0
def HBM : Nat → Nat
  | 3 => 0
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x2
  | _, _ => 0
def HBAt (s i : Nat) := fld (HBD s (i / 512)) (HBW s) (i % 512)
def HVW : Nat → Nat
  | 3 => 2
  | _ => 0
def HVM : Nat → Nat
  | 3 => 2
  | _ => 0
def HVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x21
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc000c0000000030000000300000800080008000810001000100010
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xaa961121fd6b0294
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x49c7cfe700c3ff3c
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 54 (i % 128)
def p1At (i : Nat) := fld (W1 (i / 128)) 16 (i % 128)
def p2At (i : Nat) := fld (W2 (i / 128)) 16 (i % 128)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 4 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 4 0 = true)
def wireS (i : Nat) := if i < 4 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 4
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 256)) (SW s) (j % 256)
def SS (s j : Nat) := stateWires wireS 2 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 2 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (_ _ : Nat) : Nat := 0
def idxH (s h : Nat) := let p := HAt s h; if p = 0 then NN s else p - 1
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_410 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_410 goalM u ys) : RunD dom_410 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_410 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_410.map (· &&& dom_410)).sublists.all
  (rootCheck dom_410 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_410 roots_410 goal_410 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_410

theorem low_410 : Lower dom_410 roots_410 goal_410 4 := S_410.noCircuit

def dom_427 : Nat := 0x3030000030300000
def goal_427 : Nat := 0x30000010100000
def roots_427 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_427
def pairsG : List (Nat × Nat) := [(21, 53), (60, 28), (61, 53), (29, 28), (60, 52), (21, 20), (21, 52), (29, 53), (60, 53), (21, 28), (60, 20), (61, 28), (29, 20), (61, 52), (29, 52), (61, 20)]
def r1sG : List Nat := [0x15, 0x3c, 0x3d, 0x1d, 0x3c, 0x15, 0x15, 0x1d, 0x3c, 0x15, 0x3c, 0x3d, 0x1d, 0x3d, 0x1d, 0x3d]
def r2sG : List Nat := [0x35, 0x1c, 0x35, 0x1c, 0x34, 0x14, 0x34, 0x35, 0x35, 0x1c, 0x14, 0x1c, 0x14, 0x34, 0x34, 0x14]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x151515141414, 0x1d1d1d141414, 0x3c3c3c141414]
def goalM : Nat := goal_427 &&& dom_427
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HBW : Nat → Nat
  | 3 => 3
  | 4 => 1
  | _ => 0
def HBM : Nat → Nat
  | 3 => 1
  | 4 => 0
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x14
  | 4, 0 => 0x1
  | _, _ => 0
def HBAt (s i : Nat) := fld (HBD s (i / 512)) (HBW s) (i % 512)
def HVW : Nat → Nat
  | 3 => 3
  | 4 => 1
  | _ => 0
def HVM : Nat → Nat
  | 3 => 7
  | 4 => 1
  | _ => 0
def HVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x1a2629
  | 4, 0 => 0x1
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3ea7ab3cc9e8cf547583
  | 4, 0 => 0x1ab3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c0000080800003030000000000000c0000000c0000003000000000000000808000008080000101000001010000000c0000000c00000000000030300000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffad16fd9ead16faed0512026152e9
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x61d561d50a0a00000185fe7af5f59e2a
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 62 (i % 128)
def p1At (i : Nat) := fld (W1 (i / 128)) 16 (i % 128)
def p2At (i : Nat) := fld (W2 (i / 128)) 16 (i % 128)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 8 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 8 0 = true)
def wireS (i : Nat) := if i < 8 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 8
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 256)) (SW s) (j % 256)
def SS (s j : Nat) := stateWires wireS 3 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 3 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (_ _ : Nat) : Nat := 0
def idxH (s h : Nat) := let p := HAt s h; if p = 0 then NN s else p - 1
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_427 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_427 goalM u ys) : RunD dom_427 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_427 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_427.map (· &&& dom_427)).sublists.all
  (rootCheck dom_427 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_427 roots_427 goal_427 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_427

theorem low_427 : Lower dom_427 roots_427 goal_427 5 := S_427.noCircuit

def dom_428 : Nat := 0x3030303030303030
def goal_428 : Nat := 0x30000010101010
def roots_428 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_428 : Lower dom_428 roots_428 goal_428 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3030000030300000, 36, 52)] (by decide +kernel) (by decide +kernel) low_427

def dom_434 : Nat := 0x33003300330033
def goal_434 : Nat := 0x31000300110011
def roots_434 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_434 : Lower dom_434 roots_434 goal_434 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22002200220022, 0, 1)] (by decide +kernel) (by decide +kernel) low_196

def dom_439 : Nat := 0x3300000033
def goal_439 : Nat := 0x300000011
def roots_439 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_439
def pairsG : List (Nat × Nat) := [(1, 33), (1, 0), (37, 33), (36, 32), (5, 4), (36, 4), (36, 33), (1, 32), (5, 33), (1, 4), (37, 32), (36, 0), (5, 0), (37, 4), (5, 32), (37, 0)]
def r1sG : List Nat := [0x1, 0x1, 0x25, 0x24, 0x5, 0x24, 0x24, 0x1, 0x5, 0x1, 0x25, 0x24, 0x5, 0x25, 0x5, 0x25]
def r2sG : List Nat := [0x21, 0x0, 0x21, 0x20, 0x4, 0x4, 0x21, 0x20, 0x21, 0x4, 0x20, 0x0, 0x0, 0x4, 0x20, 0x0]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x10101000000, 0x50505000000, 0x242424000000]
def goalM : Nat := goal_439 &&& dom_439
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HBW : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HBM : Nat → Nat
  | 3 => 1
  | 4 => 0
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x84
  | 4, 0 => 0x1
  | _, _ => 0
def HBAt (s i : Nat) := fld (HBD s (i / 512)) (HBW s) (i % 512)
def HVW : Nat → Nat
  | 3 => 3
  | 4 => 1
  | _ => 0
def HVM : Nat → Nat
  | 3 => 7
  | 4 => 1
  | _ => 0
def HVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0xd03a42
  | 4, 0 => 0x1
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3327a33fa9ea8eb07ab3
  | 4, 0 => 0x1ab3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc0000008b300000000c0000000c300000000088000000891000000110c0000000c000000033
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffac6cfd7cac6cf797086802835393
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x45cd45cd223000000145febaddcfba32
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 38 (i % 128)
def p1At (i : Nat) := fld (W1 (i / 128)) 16 (i % 128)
def p2At (i : Nat) := fld (W2 (i / 128)) 16 (i % 128)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 8 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 8 0 = true)
def wireS (i : Nat) := if i < 8 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 8
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 256)) (SW s) (j % 256)
def SS (s j : Nat) := stateWires wireS 3 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 3 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (_ _ : Nat) : Nat := 0
def idxH (s h : Nat) := let p := HAt s h; if p = 0 then NN s else p - 1
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_439 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_439 goalM u ys) : RunD dom_439 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_439 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_439.map (· &&& dom_439)).sublists.all
  (rootCheck dom_439 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_439 roots_439 goal_439 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_439

theorem low_439 : Lower dom_439 roots_439 goal_439 5 := S_439.noCircuit

def dom_449 : Nat := 0x33003300000000
def goal_449 : Nat := 0x31000300000000
def roots_449 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_449 : Lower dom_449 roots_449 goal_449 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22002200000000, 48, 49)] (by decide +kernel) (by decide +kernel) low_195

def dom_450 : Nat := 0x33003300330033
def goal_450 : Nat := 0x31000300110011
def roots_450 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_450
def pairsG : List (Nat × Nat) := [(49, 53), (1, 33), (21, 53), (37, 53), (36, 52), (1, 0), (37, 33), (49, 48), (36, 32), (5, 4), (17, 16), (49, 33), (36, 4), (21, 20), (5, 53), (36, 53), (17, 53), (36, 33), (21, 52), (36, 20), (1, 32), (17, 33), (17, 20), (49, 52), (1, 16), (17, 48), (5, 33), (36, 48), (5, 20), (37, 52), (1, 4), (17, 0), (21, 16), (37, 32), (36, 0), (21, 4), (49, 16), (5, 0), (37, 4), (49, 32), (1, 53), (5, 52), (1, 20), (17, 52), (1, 48), (5, 16), (37, 20), (17, 32), (21, 48), (49, 20), (5, 32), (37, 48), (36, 16), (21, 33), (17, 4), (37, 0), (21, 0), (49, 0), (1, 52), (5, 48), (49, 4), (21, 32), (37, 16)]
def r1sG : List Nat := [0x31, 0x1, 0x15, 0x25, 0x24, 0x1, 0x25, 0x31, 0x24, 0x5, 0x11, 0x31, 0x24, 0x15, 0x5, 0x24, 0x11, 0x24, 0x15, 0x24, 0x1, 0x11, 0x11, 0x31, 0x1, 0x11, 0x5, 0x24, 0x5, 0x25, 0x1, 0x11, 0x15, 0x25, 0x24, 0x15, 0x31, 0x5, 0x25, 0x31, 0x1, 0x5, 0x1, 0x11, 0x1, 0x5, 0x25, 0x11, 0x15, 0x31, 0x5, 0x25, 0x24, 0x15, 0x11, 0x25, 0x15, 0x31, 0x1, 0x5, 0x31, 0x15, 0x25]
def r2sG : List Nat := [0x35, 0x21, 0x35, 0x35, 0x34, 0x0, 0x21, 0x30, 0x20, 0x4, 0x10, 0x21, 0x4, 0x14, 0x35, 0x35, 0x35, 0x21, 0x34, 0x14, 0x20, 0x21, 0x14, 0x34, 0x10, 0x30, 0x21, 0x30, 0x14, 0x34, 0x4, 0x0, 0x10, 0x20, 0x0, 0x4, 0x10, 0x0, 0x4, 0x20, 0x35, 0x34, 0x14, 0x34, 0x30, 0x10, 0x14, 0x20, 0x30, 0x14, 0x20, 0x30, 0x10, 0x21, 0x4, 0x0, 0x0, 0x0, 0x34, 0x30, 0x4, 0x20, 0x10]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x10101000000, 0x50505000000, 0x111111000000]
def goalM : Nat := goal_450 &&& dom_450
def NN : Nat → Nat
  | 2 => 1
  | 3 => 22
  | 4 => 189
  | 5 => 431
  | 6 => 125
  | 7 => 8
  | _ => 0
def HBW : Nat → Nat
  | 2 => 1
  | 3 => 5
  | 4 => 7
  | 5 => 8
  | 6 => 9
  | 7 => 4
  | _ => 0
def HBM : Nat → Nat
  | 2 => 0
  | 3 => 7
  | 4 => 63
  | 5 => 127
  | 6 => 31
  | 7 => 3
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x1
  | 3, 0 => 0x41086acd62
  | 4, 0 => 0xb77f1498108098023ceab12540da46063870e0ac2082021861600042010e2c901060dc2ec35af110e04080024e1871247402084c00504
  | 5, 0 => 0x161c0880184c780a2e1004c31e1e2ab1a0120e080e062e020a0604482eab10082c08109710931287260c0a16264e4e0a400414062e040802160672361c420c4604520a79000428624477020e0202061602080853300a4f120e02c0024b1e0a086c0c0c160212023b022c12351a2602180a023302040e2c080e0e440204060221
  | 6, 0 => 0x30089e7d1d07016020c824020105a28282e17034c802010660a24008400e0104ce002
  | 7, 0 => 0xa822
  | _, _ => 0
def HBAt (s i : Nat) := fld (HBD s (i / 512)) (HBW s) (i % 512)
def HVW : Nat → Nat
  | 2 => 1
  | 3 => 5
  | 4 => 8
  | 5 => 9
  | 6 => 7
  | 7 => 4
  | _ => 0
def HVM : Nat → Nat
  | 2 => 1
  | 3 => 25
  | 4 => 220
  | 5 => 502
  | 6 => 145
  | 7 => 9
  | _ => 0
def HVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x1
  | 3, 0 => 0xc700645b2d00000738258e23e2aad1a2
  | 4, 0 => 0x3e248f009fb61771412c8e152640a64d2100b33c65882e8b3100bd510602a7097a87050000235f5a1a7800642d19001f252700704f5e00007b86b59a73470068009299006c0c303aa0ab000069534c33a4a1660dad128100201694ba35af22032f14003f2b6f0b4a019daea9001b0037bb850400596e63b7000000799c00088355b20000a2001e720f6077585d00005798007e95626700560045a55c3982741c7c34840eaa8d2a97137f444b0a363b9b6ba30749934e54188cb86a9638a8ac804611908a439eb46d617d508929b13291b91d7576bc525b483d421028b0
  | 5, 0 => 0x4d35a5a71434ccf4d30009ea238200006b2f6b80667b6c4ad62b354c814f70041d1aff5a6aef27a00001d2145f8a0fa0098e5001a8004ee32cfc818c01899aa64ab988fc91ed36b88c8000091c6b04db951bc004884000019c9580070172c136f8003494297512cbce8aa70b002d800778012e120732440de625e15b8494801d988004de3a008a82d093e8647aee0030d04003d11191fc74bf0006edab3cb8016a48e768c45d7d690d20c308d8c00cf94c00e4820ee1e000027341a30034b1b638b06deb647eaf800c0b75f582d3079fea000000e9b1141745ce4004a10106c8398004d664801aeb220051e393f445a73325d6331f0f2ab62c000000002b2b158000a21a004e2059e4ea82c38c222cb34b9219d80093002b8fce3832ad434ac8c0f48d96fcbc008e1a1a06b8116a9412002fd232d586a3b4000085021f8cb0e2981a001280001428c44d1460365eac0a3a99c4009b02b9c00001b6a8ac39a6684001f23890004a90e3a4efb0069e367b5c3943d8a25c01d000550a5e000000003b7287342a80c0a96f52006a81175977cb372aea003729b10542ec0128329265b4410a49ac0000539c0b30027cae001f0029e132a328ef529864800813110612b570ccc013ab13389c8f77064b9a513da1850bbb4470139a02f45e071fd573773263c5cd4362cb292d1808c16c96adc154878af64cda109e8f2e9a29e00706d7c7e1d12314f574eb7054845788b295958646af8b2fe9ac2a60f85d933ad0f576e90af6af3cdbd0ab7152098e8c4abe866ac0c570046e
  | 6, 0 => 0xb60000c029d169248fad40671e64c6b78003424a02622016003f7ab0f760013480a00001266037914df386ca6d05890111d38f529b1401168dd8c1ce4fca018c9e50c01b00011977c026c0ae20acea82bd93ab2ef3750b78abb9d76d2ac03b8db78af8019923e1640539ab281cb03fcc7630baa0ae04bf77920ed5784277374
  | 7, 0 => 0x2745803061
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 2 => 18
  | 3 => 32
  | 4 => 39
  | 5 => 39
  | 6 => 46
  | 7 => 39
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x2e432
  | 3, 0 => 0xed28f30131db5300ed29030175db530145d8f3e76e28340115f8f30115d8f3009518f300eda8b300f128f300edb0f3016e819300ed38f300d518f30171da43012ddb5300ed393301722bf301722bb301712a33016dda73
  | 4, 0 => 0xed28f300fd29402802dc576c900557ed54200d36ddb5401cedbf4e8039eeb715005b76d42a00b71da964016ddb55e8039d58afd005576c92a00d2edaae401ceac576801a9f2605007a76949a00b955fa540171db55c801da5263d00737e947a00b745da6401ce63f6a80353b6a3d005b64951a00a8eda8f401cee253e8039db8a8d007376947a00e6d4f8d4016df324a802dbb6a99005090edaa007e9478140131fb502802e3f6aa900736a6c9a00b894f81401ceaa5468039bf6a3900557ed4b200ceeda93401cdfa5208024bb6ac90035647c7a00e6d509340171fbb4a8039db8a7d005b76d12a73b6fd284501cda9f228039db8af10073aa94fa00b6ed28f4016e03b4a802dbb6a1900554a7c0a00e7c2dc5401cda9d268039bb4a4d005ca0fdaa0094eda81401dadc576801fa52605005c76d52a00b6d4f96400ed29302802dbf2c01005c7ed5320000eda8f301ceaa536803b5b4a8d0073bafdaa007ec928f4016dab2468028353e4d0069b6d51a00ab41db540155db54c802dd06a8d0072b6edaa00e77929a401ceda538802dd07cd5005d7ed4b200e694f94401ceb253e8033dc7ed5005b6a991a00b6f9aa6401eadc57e802dbb6ab1007380949a00b8edaab4012a035028039bf6a2d007ab715da00a0fda97401aadbb6880202526050073a2ec9a000171da53016dda5368039c57e4d003b64949a00e694f8f401cdfb61e8039c5764d005090d4fa00e6fd292401d2da53e803d5b4a8d003f6aa87a00c56ddb5401aae3b6a8033d576d5007394d51a00b951db54e76dfa506a03b3f4a3d007376d46a73b6ed28350141fb5288039a5464d003f6a340a007ed4b13400fdda51e8039be4a4d0067b6d51a00cf6df35400fdab21e802e35647d0073b715fa00e6fd38f4017683f6a8039db8aed0069b6ed2a00b715f81401cd29f268025353e0500507ed47a00e6f1293400edaa51e802dc57605005cb6ed2a00b74ddb540094f9302801fb54c3d0073b6951a00e76929f4016dda64a802dbb6a59007676949a00b69518140155fb5588039a5364d0073b68caa00ed6e33b401ceba53e80243f6a5900737ed46200e76d2a0401cee3f48801db5644d00736a7c7a00e72dfb5401568353e80283f6a2d006976d49a00e6fd39340171fa4028039db4a890073b694f20096fda814016d29f02802e3f6495005076d49a00b69519b401cdaa3268033bf6a3d003f76d47a00e76e0bb400edaa6268039db4a6d003b6aac7a00e76ea19401cdda5288034dba2ed005b4a6c0a00b8fd3254
  | 5, 0 => 0xe7a6abf6abcedbf4a8d6dd47eac0af3b715fb55016dda5029cf83f4a4d6db55c7c0af3b6fdf255e76e93554be39db7ec579db76951af3b715db55e76dfa530bcdaa53e4d79e1b6d4faf3ab41fb55e76dda526bceabb6a956dbf4a4c0af3b749fa55e785fb86ab6ddb564996abf6a940af3c76dfb55e792abf6abcedb55c6d79d57ed53280e755a9f4d56ddb502b6ddb564b57b73b694faf3b6fd29f5b751db502bcf95b7ed579deb6fd2af3b6fdca55e76daa546bcdfa5262979db7ef12a80b741a9f4e76dda53ebcedbe6a9579f0b6d55280e765a9f4e785fa526bcedab4a7d6dbf4a7c0af3e16deb55e719fa526bcf33f6a4d79db6ac8fa80e6eda934f1ced9f30bcedbf6ab1403f6a4c0a73d36da9f5e7b6dbf4abcee3f6aad7d5b7ec92af3e16dfa55e76dc253eb6dab23e056dd5a0fdaaf3d56dfb45e7c2dbb4ab6dfb558057b5b7eed2af3b6fdab05b8fdaab02a039dc7e9539f0b6ad2af37ee9a935e76dfa536bc2dbf4a0540737ed46a73b701aab5e76e8353ebcf7db7ed579f0b6d54af37ec92935e782abf6aa02e3f4a0539d27ed49adb6a94f815e76ddae4ab6dfbb6ac96dc06aac0a80e76e0254eb6dab23ebcf2db7ed579eeb6fdaaf3b6d591b5e76daa63ebceda53e696dbf5c940af37ed49885d36dfbb6abcf5db7ed579bf6a7c9af3b6fd28a5e7badbb6abcedc47e956dbb6ac95a80b7012814e6fda931abcf15b7ed579eeb6d55af3d571fb5501cedd1769cf3d57ed579dca8fdaaf3b6fd5255e755fb556bcf5db6aad79e6b6fdaaf36aacf93501cedc57e9cf0db7695407394d4fa73b6d529b5e76e7bb6ab6e83f76d5405b76c92a00e6fda914e76ddaa4abceabb6aad755c7ed40af3b719da55c36dfa502bcdfb54a5179e6b6edaa80e76e2bb4b951fb502bcedcf6aad6dcf7ed40af3d56e0355aafdaab02a039d57e952dc67e940af3ccfdaae5cd6dfb502a039a53e4d3c73b6b8faf3ab51fab5b6fddb54ca039d57695355b80d40a80aafd2814b75203502b6e83f70d57d73b694faf3e0d55935e76dfb550bcedcd7ed579bf6a4c8af3b6fd4a55b6fdd3502a039db4a8d3d5b7ed55280b6fda964e7a6dbf4abcedbb64954073b6f92a73b749db55e76e13f4abcf5353e4d6dbf64940af3a8d4f935e76e93556b6e93f6a0579bf6a947af3b96dfa55e7aaabb6abcedbf6a3579d5a8edaaf3b74dfb55e76dfb14abaaabf6a0579e7b6d4fad5a8fda815e7a2dbf6abcf0bf6a4d6dbf6a7c0af37ed55135e76ddb74ab72dbf4a0579c67ed49af3bcfdaae5e77edbf4abeadbf769579b5564c52f3aafd29f5e6fdeb526bcf55b6a8d79dba8d51adb6aacf815e7aadbe6abcedbf4c954073b694fa73b751f355e76dfb52cbcdfa5262579ca7eedaaf2b741fb55edcdfa526a039db78953cf3b694faf6e76e33f5e755ab23ebcf85b76d579edb6d55a80a0fda934b6fd32502a02da53e0539f1b6fd2af37eed2935e7c2db556bc2dbf6a0579edaafd2af37ead2935e76dfb522b9edbf76d579f0aafd2af3b745dae5e6fdab226bcdfb5524d7d5ba0fdaaf3b6d559b5e16daab02bceda53e4d7d5b76d52af3d2fda935e76d29f30bcf65b7ed579d56a94faf37ed55945e76eabb4aa03b5b76952dd57e940aebb6fdab25e76e23f6aa039db4a6d3d5b7ed532db76d57015d56da9f02a039bf4a513cdb7eed2adba8d4f815e741fb526bceda53e0579bb6a949af3c36ddb55e782dbf4aa02dbb6ac939db9cfdaaf3bd6d29f5
  | 5, 1 => 0x1cedc676d55fb54a4c0ae1b6fda815f1cedcf7eb6dfb554054069b6edaa73b6fd2895b719fb502bcedce76d579e1aafd2af37ed5313501cda9f269ceac67e9579e6aafdaaf3b4fdaa55e7aadb536bcdfb5563d79db7eed2af5e76d29f5e751fb528a02dd076d539f0b694faf3b6ed5a5501cdfa51e96dfbb4a057c73b6fcc280e76daa34f1cda9f26bcf83f709579e9b6fdaa80a121fb54b6fd5a502bceabf74d579db7e9412f3b694f9b5e76e13f6abcedbf6a15405b76d53273b6fdaaf5b749db564bcf4db76d56dbf6aa40adba0fda935e76d7253ebceabf649579e97ed572e9b6fda815e75693f6abcedbb709579db7ed58adb76d591f5b6fdaaf02beb9bf4a4d6dbf70940af3b6fd9a55e76e2bf4abcee3f6ab979bf4a4c7afacf6dfb55e77edbf6abceabf6a7d79ea7ed47af3b741db55e76e2bb4abcea3f6a3d79eab6fd8adba0fda815e792dbf6abcedbf6a994073b6d4fa73c36d29f5b6edaa502b71fb55c057d5b76d55af3a121fb55e755aab3ebcedc64a7d79d97ed4faf3cd6da9f5e76e0355cbcedbb6a9979e17ee12af0b6edab25b6fdaa602a02db53e0539e77ed49af37eeda935e725fb564a03d5b76950073aa94fa00e6f5a934e6fdaab26b6e0355c057bd57ed55af376d55935e7b6ab556a039ca76d539d87ed55adba0fda9657ed559302b6ddb564b940737e949a73e155aab5e7c2dc64aa0253f6a0539d47eac9af3b6fda255e76d9253ea039bb4a4d3cf37e949a80e76da9b4e76d4a53ebced3f6aad403f4a4c0a00cf6ddb54f5aadbb6abcf5556a7d7d5ba8edaaf3b6fd28f5e756a353ebcedc07e9579efb6f5aaf3b6fda865b74243f6abcf05b7ed579f0b6e9aa80e769fa54b6edab254a039db6a8539e1aafdaadb80fd2815e76daae46bceabf6aa979d58cfdaaf3bcd571f5e7a9db526bce53f6a0579d476d49a80e75dfa54e782abf4abcee3f6a95753f6a4c0adb7eed9255a8fda9302bcf75b7e9579db8afddafab6d591f5e6fd29302bcf3db76d579db7ed43af3d76dfa55e6fd29f26bcf75b76956e3f6a940a80e6fda8f4cf6dfb502bcedc06a954055a0fdaa73d2fdaad5e755fbb4ab6dfb5560579db9efd2af3aafd5a5501cedb53a9cf35b7e956dbb6aac0a80e76dda54d36ddb564bcdab23e4d6dc06a940af3aafdaa95016dfa5029cedb5560979dbaa94faf3b6f5a935
  | 6, 0 => 0x3d73b6fdaa56e76ead47ed58000e755fb5401db9db7e9579db7ed570160002dd07ed50073b6fdda55e76dfb55c7d8000e765fb5401cedbf56954073b6fdab2501cedbf6aa54073d36dfb5501cedbf709579eab6fddb56e76ea3f76d58073b741fb5501cedbb6a957cf3b6fdaa56016dfb54a054073b6fdaa6500039db6a7d39dba4fdab26e76ea3f70d5b9db7ed52936e76dfb5647d80737ed5593500039ca7ed50078e76da9f5e76dfb54a058000e6fd2934f5cedbf6aad8078e76dfae5e76dfb54a7db9f0b6fdab2601eb9db7e9579db7ed592e601cf53f6a4d79f0b6fdaa5601cea3f6a4d4073cf6dfb5501cedbf76d57d73d56dfb5600039db7ad53d73b751fb5601cedbf6aad79e6b6fdaab601cedbb6aad7cf3b6fdaab6e76dfb564a9805b7ed5581500039db7e950073b751fab500039db76950079e76dfa5501cedb55c7d4000b6fd2814e76dfb5564d8073b6fd2935f1cedbf70d58073aafdaa55e76dfb55605b9e9b6fdab2601cf55b76d57cf3d56dfb5601cedd476d5406ab6fda815016ea3f6a054073b6fd281501cedbf4a7d79dba8fda93600039bf6a4d39f0b6fdaab6e76dfb564998073b6d591f5e7aadbf6a05b9db7ed592d601cf85b7e9579db7eedaae6e76ea3f6a05b9eab6fda9f6e76dfb55cad8078e6fda93501cedb54a7d4073b6fd7255e7c355b7ed5b9dbaafdaa5600039db7ed50073c36dfa5501cedcf7ed54073aafdaab501cedc67e954073cd6dfb5500039db76d50000b6fda81400039d57e9539db7ed592b601cedbf74d54073b6fd925501cedd27ed579db7eedaa5601cf5557ed54073ab51fb55f1cedbf6a4d8073b6fda9f5e76dfb86a958073b6d559f5f1cedbf6a7d8000e76d29f401cf85b7ed579dbaafdaab601cf85b6aad4073b755fa55f1cf85b7ed58073b6edaae5f3cedbf6ab98073d56da9f501cedd46a7d405b7ed57015efcedbf6aad80737ed5293501cf0db7ed54073b6fdaaa501cedc67ed54073b6fdeb55
  | 7, 0 => 0xe76dfb54abcedbf6aad4073b6fd2a73d56dfb55e76ea3f6aa039db7ed53c73b6fdaaf3b6fdaae5
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x33003300330000cc00cc00c000c33003300220022cc00cc008000833003300110011cc00cc000c000f3003300030000cc00cc000000033003200330000cc00c400cc00c73003000330030cc00c000cc00833003000330000cc00c000c000c33003000220020cc00c0000000033002200330022cc008800cc00033002200300020cc0088000000033002000330020cc008000cc00033002000200020cc0080000000033001100330033cc004400cc00473001100110011cc0044000000033000300330003cc000400cc00cf3000000330033cc000000cc00033000000300000cc0000008800033000000200000cc0000004400033000000030000cc0000000000032003200320032c800c800c800032003200300030c800c80088008b2003200000000c800c000c800c32003000220000c800c0000000032000000330033c8000000c800cb2000000320000c8000000c000032000000000000c400c400cc00cf1003100310031c400c4004400471003100000000c400c0004400471001100310011c40044004400470003000330033c000c000c000c30003000300000c000c0008000830003000100010c000c0000000030002000300020c0004000c000430000000300000c000000000000220033002200228800880088008a200220022000088008800800082200220000000088008000880082200200000000088000000cc00ce20000002200008800000000000200020003300338000800080008200020000000004c004c004c004d30013000000004400cc0044004510011003300334400440044004510000001100110c000c00cc00cc30003002300230c000c004c004c30003000300330c000c000c000c30003000300000c000c0008000830003000100010c000c0000000030000000300000800080088008820002000200020400cc00cc00cc10001003300330400040044004400033003300330000cc000000cc00033000000300000cc0000008800033000000110000cc0000000000032003200320000c8000000c800032000000300000c800000000000300000003000008800000088000200000002000004c0000004c0001100330033000044000000cc000030033003300000c000000cc000030000000300000000cc00cc0000000220022
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1cfef237eabbef777ddfb17f9e477deefffffffffffffffff77ec5fe791df7bb4a690358a22a6766b6d6eeb75fdcefdd2dac8d6aaeb9dd9a53481ac511533b3cfef237eabbef777dfff57fdf77ffeefbffeaffbeefffddf7ffd5ff7ddfffbbcfef237eabbef777ddfb17f9e477deefbffeaffbeefffdda53481ac511533b3ffbfffefdfd5bbbf9f5e46dd1729666fbaf62fb34846acda51481a441001193efbfabeedb95bb379f5e46dd1729666fbaf62fb34846acda51481a441001192fddefef77ffffedd9b9c44ec577deca92120094088a99912424012811153322dd8e76670fd4b29dfb3dfdcebfab753bf67bfb9d7f56ea766c7113305ca590acc8c02640210a2159b1c44cc1729642b3230099008428852404012001001102490a22420b843204901004800400440ffffffffffffffffe7f791bf55df7bbbeefd8bfcf23bef77fffffffffffffffd29a40d6288a99d9f7ffd5ff7ddfffbbcfef237eabbef77694d206b14454cecbf67bfb9d7f56ea77ecf7f73afeadd4ecd8e22660b94b215991804c804214429202009000800881dbfbfedffeffeefda6f589bcf03bcd7204c2023140548ac40984046280a91588130808c501522b084c40034203ac4500080002040548886dfdff6fff7ff77ed37ac4de781de6b986e5013ca03ac5734deb1379e0779ae40984046280a91588130808c501522b1a6b589acd011893109880068407588a21210009000420040000000000000001ffffffffffffffffff7fffdfbfab777f3ebc8dba2e52ccdf75ec5f66908d59b4a29034882002327df7f57ddb72b766d28a40d2208008c97ecf7f73afeadd4ecd8e22660b94b214901004800400440ededff6bf775666ed35ac4d66808c4990221010880000120b294eca65fdced992120094088a99918130808c501522b0b5d6fcb77dffdcd800800020405488800000000000000007ecf7f73afeadd4efd9efee75fd5ba9cb214ec861f886519e46bfb0d7f14ea32c853b2187e21946490a22420b843204b214ec861f8865192020090008008812404012001001102490a22420b843205fb3dfdcebfab75396429d90c3f10ca3dbfbfedffeffeefcb596fca75dd598980000000000000006dfdff6fff7ff77e9938eeccfa35a6f522718998f02b4d6264e3bb33e8d69bd40984046280a91588130808c501522b1b7f7fdbffdffddfa64e3bb33e8d69bd489c62663c0ad3588130808c501522b122718998f02b4d626463bb13a882135488c62623400424808202a0892352264b5d6fcb77dffdcd860a1b922e8d69992d65bf29d775662618086e40aa20844410005401044000896b2df94ebbab3132d65bf29d7756626
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x1b0fffe4cffffb77de37efe53f7ffdefac2d9b822eb7c9df585b37045d6f93bfffffffffffffffff7dedddbd7dbe6ffec3dbb932fb7cddf585b37045d6f93bf30edfc44ffbfb37ffeffffffdeefbdedc5b7f597bcdf69d9836fe22779bc93b306dfc44ef379274e25afa43d66f94e8c091b002a85c09d18123600550b813b30edfc44ffbfb37e61dbf889ff7f66f8c2b5f003eefe8df185236005d4f91bf306dfc44ef37927660dbf889de6f24e8c091b002a85c09d18123600550b813bff7fffffef77def7feffffffdeefbdeffdffffffbddf7bd581b3704552b833bbefffedeffffb7fffeffffffdeefbdedfdb7f7dfbcdf6bd9836fe22779bc93a302d7c00eb3782746048d801542e04e8c091b002a85c09d9836fe22779bc93b3064ec44ae1712746048d801542e04e94624f4874effa5f08449e0069dfd0be51893d21d3bfe97c21005801253e42f84200b0024a7c85f28849e90e19be43a10002c008217007420005801042e00ed7d26f7df1cdf63d28849e90e19be43a10093c00c337807420127801866f00e84000b002085c01dffbffffff7bbef7bff7fffffef77def7feffffffdeefbdeac0d9b822a95c19dbfb6fefbf79bed7bff7fffffef77def7feffffffdeefbded7d26f7df1cdf63d28849e90e19be43a10093c00c337807420005801042e00e94424f4870cdf21d08001600410b803a10093c00c3378074a2127a43866f90e84024f0030cde01d08001600410b803a8092060810cf253c01000800211e427802001000423c84f004002000847909e00800400108f213c00000800000e006800001000001c00da7a4cafba293ec5a000004000007003400000800000e006d3d2657dd149f62d000002000003801a0000040000070037fffff7fffff1ff92c2d9a822eb609d2fffffdfffffc7fe5ff7ffbffef70dec3fefff7ffdee1bd85fdb7e7dfbcc36b0f7ffe9ffbef47fc5aef6c2de3cc8378bdfffa7fefbd1ff17bfdb0ffcf321fe2d77b616f1e641bc5a0f6c24c3cc83709416c841071904e16bbdb0b78f320de2505b21041c6413852064c0442c0012000100000021104210020000004220842f7ffe9ffbef47fc5ef7fd3ff6d60de83deffa7fedac1bd073f6e4ffd57a3f6267c901dd886436c4c192032910c86d090124041021904a133e480eec4321b6240490104086412844189112151a8e908830002422110d211060004844221a4200400000084410844100012100004800010000002110421000000000000000067c901dd886436c5cf5b93ff4560dc819e240776008099073f6e4ffd57a3f6267c901dd886436c48e92029a10c8258a9e9323ee8a41b100000000000000000
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x8c014814008c1030013040c004810400120400000e10300028414000a1040002840c000a1000002441000081050002040000061050001841000061030001840000051050000841400021040000840c00021000000001400000040000000c0000002000000040000000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 54 (i % 128)
def p1At (i : Nat) := fld (W1 (i / 128)) 63 (i % 128)
def p2At (i : Nat) := fld (W2 (i / 128)) 63 (i % 128)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 64 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 96 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_96 : ∀ i, 96 ≤ i → i < 123 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 27 96 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 123 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 wireChecked_96))
def wireS (i : Nat) := if i < 123 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 123 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 123
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 256)) (SW s) (j % 256)
def SS (s j : Nat) := stateWires wireS 7 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 7 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (_ _ : Nat) : Nat := 0
def idxH (s h : Nat) := let p := HAt s h; if p = 0 then NN s else p - 1
def CBW : Nat → Nat
  | 3 => 4
  | 4 => 9
  | 5 => 9
  | 6 => 9
  | _ => 0
def CBM : Nat → Nat
  | 3 => 1
  | 4 => 127
  | 5 => 255
  | 6 => 31
  | _ => 0
def CBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0xa6
  | 4, 0 => 0x64b653250700a2e021743404001504809037c849e60474b9c201a6eb6daa00040b008081000004cb0103804b50b2cc08a350a7c3022010a810101f04010021401004024da1408140c02800063e8381802070080006011dc0406010301402399c418080107814042580004022280818080201018221e808243b1389418190405c2a02020081000020082604000700602
  | 5, 0 => 0x5814061200818a4cb84014040c008858f04624545c4201031810802828080e5cc080a0f002e36bae86018120254cc002a88d800001305844760952c0800140281c1e5212262062f0100022070180c00030003d2d2308011150c210041a010203c0c01008040e0343c041401150280a030d21a068283024f90d01804087a820080802029d6df6a830046600038185a66810200a000a81402010080820070201c262300820040230d7e025eaec204c020082c18588001c04020188800568c8188f0120cde02000100804338081c0e0a01020023283004020202008040c154080c288489e02090089a26140180c1c010088212040681c04010881406000106c06040206202030f80827000100402020204610010004204010583e0d140000006
  | 6, 0 => 0xc19818028c15004141d01930190b0e050130136008041c00804040f01022044d0481428
  | 7, 0 => 0x0
  | _, _ => 0
def CBAt (s i : Nat) := fld (CBD s (i / 512)) (CBW s) (i % 512)
def CVW : Nat → Nat
  | 3 => 11
  | 4 => 11
  | 5 => 11
  | 6 => 9
  | _ => 0
def CVM : Nat → Nat
  | 3 => 8
  | 4 => 343
  | 5 => 827
  | 6 => 135
  | _ => 0
def CVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x14c7cc97f1695eddf03800000
  | 4, 0 => 0x20c94126000bf7755e20baba65294f265c3a1c400000acf2870f5eb000e98d90af92af0938bf12c496962be74b1b00002f1000a78005ce34e9ddcd63fc760652b800000b1cb03a611c1cc004de000e148d26e4a600295e3e7e2585241a00009cc002207300001f2e00000bc2c39d0128b30d8005b00009480094c9d00035000154b0c8000000d00037f920000003923d0001e4099592fca8e83ebf78452312f6940000054c7c2003148a12f4001da256a8c938d1dc1a5abb4001592b00012117336400163b53a2200000293000e61de474462001f880073f761f98006c3829d30540000000003c07a5b9695727a15b1f2800af42898048d756ff40019fca8001b9809000001ea000000b211499abf3845013d80fa944162a2aa4961d4ada28aa6d9b2434e06264bd53b2691dd75c47def56a701e5cf440e025a04cee9e822e78250c161597eb2a2f425d7fc87c5212f2b54b0dd40a4d8bd1f684ab8889afe8970ab5fa2482c5009b2b42c028a57a045d42c97288ee0c4aa6e1b98ad5c14f9e582a1aa0c4088172a40cdee8172b774c0cdfc4a1470193b0c69211dfbdfbd451d36bc52af27368c2abceae806bd483a6fca3e1d5e9884151524d6945f82f57300fc24a78ab6f080324bda6e212cc1128e9a685cb1c329a90722d
  | 5, 0 => 0x2dc44c33800b8c59c0042f0014301c8005c250cdcd1e3064fcb6079000000a695700094c1995a4426145b00004c54caa910ba84245180996e4780791e5e4564005ce2b09ad0bc2624a0005905a2e2000139717cc93c006380000005f17809600c0001c8b80f80049203c135100876e0569696363325e09983991450cbc02c07a00177259b9802c004a123729cca9230784ec0003a000000b60000015d8048002a777c00631260000b4800760000863472de282f10480002e255012000f0c2606e000001f0000072164000a8ab24d4004b76a312cb3000000000000720160000015207e0b814c826a37850f0000525f292000154b0abb80079e0d894189c3e000168003080981aad8001250ad8b600048000000582000bf178964585559290000fa30019000002f082313c0f699979270bb1802362f6000000292174100013f482554005ef41048c17a4c5ac1101a82100c00003260000969fa81417012010017070ff807e3806c5781f22209a0d4078000000dcd503a0dc67d25bbd22e4880625047400000526a1303161bf76de0c3132ec26c010aa0512ae058c000000b2e0173f8ba32d0948278604a4159b211e4d6ed02b124be83a3e012779106ca2c0a8f2f21395d4088162030848e40409144a162fccb50ec99c2588fbe6f34120535fc4164f86a0100fd288aa0049951b49a690639fcde427409492a3313e085a33e228a6d41ee0d03490a5f81430914516059bf80c02822b35aed4868332d2b21a3de027c4741fbf80480901600d2d056c5439d0c6068c400c92c46643af0050414b680110c0852919704a478038277ea09da225d23e094998624d40fdf20af2b69b006266010959c7b675b04c5090391aafd00896310c0e927ca107209c918220464adf280a044469313e233441423cb302e444c262f46a81646e3471b280081234182c8862c6274429b215458e9f8199a9288fa2fbcaf32e810b50414de0f0c1132
  | 5, 1 => 0x43e0000013409b5c498a830f66580a9120d8b415d389022000354247c6f881947a7589b83926d7aa48c003410005441501707a0000003eb9a5dc00101c1c000b5255aca0440003341d84297a7d22400308de100989000034054d5800025800001d582f2940516402a0a4f41309766e405896d5d0ba0300f3f92e8001742514beb540017a35b838a08007726f40805140955c11000000596e08590c0044098004480889b8137b60001d17eb9869034be3bee95c03236168084592e525e46c0017e5ba0d5f992b05a056868162445f1672220000c40011cc04054ae2db160001193e10000001c9b731527c8813928012e5b2ff6a6658c015e0f40b6e7e25000138000bd2f82fa9216b06e168991a57aa57400000290000120000f9564a49552f80000b8000001413f2530366cc0025379e134820082fc43977281000810005ca2aeebde599a5d60a0bf8000060009cdf679081055ca50e04bca283e00e50c010b329c2740009901d43d210060394b8b580000000000000bee0001282408e000a18090002b41a104a02000d11460fa522571af00127cb416504854c9000c001288a3800252b7d3419b0820e5e5adb220264c9bc3
  | 6, 0 => 0x318bef95903c984600b3c3c2625001880c299b0981930b40c412021c48c014f06146033e86c607306100b0740008c187a14004380004100e03e571b0c62000b70d2129b08570440005d40fa00000840000a80046e3503052b332125b801350388438000000294800e8507239aa53874000b0aa07111248204031180068399d0d64c261cc7c2000000f86297b6498140e13a88620f980b43f28
  | 7, 0 => 0x0
  | _, _ => 0
def CVAt (s i : Nat) := fld (CVD s (i / 512)) (CVW s) (i % 512)
def CAt (s h : Nat) := probeIndex (CBAt s) (CVAt s) (CBM s) (CVM s) h
def cutHintAt (i : Nat) := fld (HintB (i / 128)) 30 (i % 128)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_196 roots_196 5 s ws hint
  | 1 => checkCutEntry dom_376 roots_376 4 s ws hint
  | 2 => checkCutEntry dom_410 roots_410 4 s ws hint
  | 3 => checkCutEntry dom_434 roots_434 6 s ws hint
  | 4 => checkCutEntry dom_439 roots_439 5 s ws hint
  | 5 => checkCutEntry dom_449 roots_449 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let q := CAt s h
  decide (q ≠ 0) && ((q - 1) % 64 == h >>> 26) &&
    checkCutByIdx s ws (cutHintAt ((q - 1) / 64))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_450 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_196 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_376 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_410 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_434 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_439 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_449 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_450 goalM u ys) : RunD dom_450 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_450 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 22 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 22 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 128 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 64 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_128 : ∀ i, 128 ≤ i → i < 189 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 61 128 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 189 → Z 4 i = true := (range_split z4_0 (range_split z4_64 z4_128))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 64 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 64 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 64 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 64 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 64 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 431 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 47 384 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 431 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_64 z5_128)) (range_split (range_split z5_192 z5_256) (range_split z5_320 z5_384)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 125 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 61 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 125 → Z 6 i = true := (range_split z6_0 z6_64)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 8 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_450.map (· &&& dom_450)).sublists.all
  (rootCheck dom_450 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_450 roots_450 goal_450 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_450

theorem low_450 : Lower dom_450 roots_450 goal_450 8 := S_450.noCircuit

def dom_451 : Nat := 0x3333333333333333
def goal_451 : Nat := 0x131030311111111
def roots_451 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_451 : Lower dom_451 roots_451 goal_451 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3300330033003300, 52, 60)] (by decide +kernel) (by decide +kernel) low_450

def dom_460 : Nat := 0x330000003300
def goal_460 : Nat := 0x30000001100
def roots_460 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_460
def pairsG : List (Nat × Nat) := [(9, 41), (13, 12), (45, 41), (44, 40), (9, 8), (44, 12), (44, 41), (13, 41), (9, 12), (9, 40), (13, 8), (45, 40), (44, 8), (45, 12), (13, 40), (45, 8)]
def r1sG : List Nat := [0x9, 0xd, 0x2d, 0x2c, 0x9, 0x2c, 0x2c, 0xd, 0x9, 0x9, 0xd, 0x2d, 0x2c, 0x2d, 0xd, 0x2d]
def r2sG : List Nat := [0x29, 0xc, 0x29, 0x28, 0x8, 0xc, 0x29, 0x29, 0xc, 0x28, 0x8, 0x28, 0x8, 0xc, 0x28, 0x8]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x90909080808, 0xd0d0d080808, 0x2c2c2c080808]
def goalM : Nat := goal_460 &&& dom_460
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HBW : Nat → Nat
  | 3 => 3
  | 4 => 1
  | _ => 0
def HBM : Nat → Nat
  | 3 => 1
  | 4 => 0
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x32
  | 4, 0 => 0x1
  | _, _ => 0
def HBAt (s i : Nat) := fld (HBD s (i / 512)) (HBW s) (i % 512)
def HVW : Nat → Nat
  | 3 => 3
  | 4 => 1
  | _ => 0
def HVM : Nat → Nat
  | 3 => 7
  | 4 => 1
  | _ => 0
def HVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x8501ab
  | 4, 0 => 0x1
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3467583fa9e64f547ab3
  | 4, 0 => 0x1ab3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc000000880330000000000c0000000c00300000000000880000008801100000011000c0000000c0000000003300
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffb86cfceeb86cef97106803114793
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4acd4acd2122000000c5ff3adeddb532
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 46 (i % 128)
def p1At (i : Nat) := fld (W1 (i / 128)) 16 (i % 128)
def p2At (i : Nat) := fld (W2 (i / 128)) 16 (i % 128)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 8 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 8 0 = true)
def wireS (i : Nat) := if i < 8 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 8
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 256)) (SW s) (j % 256)
def SS (s j : Nat) := stateWires wireS 3 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 3 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (_ _ : Nat) : Nat := 0
def idxH (s h : Nat) := let p := HAt s h; if p = 0 then NN s else p - 1
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_460 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_460 goalM u ys) : RunD dom_460 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_460 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_460.map (· &&& dom_460)).sublists.all
  (rootCheck dom_460 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_460 roots_460 goal_460 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_460

theorem low_460 : Lower dom_460 roots_460 goal_460 5 := S_460.noCircuit

def dom_461 : Nat := 0x3300330033003300
def goal_461 : Nat := 0x100030011001100
def roots_461 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_461 : Lower dom_461 roots_461 goal_461 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3300000033000000, 41, 57)] (by decide +kernel) (by decide +kernel) low_460

def dom_475 : Nat := 0x333300003333
def goal_475 : Nat := 0x30300001111
def roots_475 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_475
def pairsG : List (Nat × Nat) := [(9, 41), (1, 33), (1, 0), (37, 33), (13, 12), (45, 41), (36, 32), (5, 4), (36, 4), (44, 40), (9, 8), (44, 12), (1, 41), (36, 33), (5, 12), (1, 32), (9, 33), (37, 41), (44, 41), (13, 41), (36, 40), (9, 12), (5, 33), (1, 8), (36, 12), (1, 4), (9, 40), (9, 0), (45, 33), (13, 8), (37, 32), (36, 0), (44, 32), (13, 4), (5, 0), (45, 40), (44, 8), (37, 4), (44, 4), (45, 12), (36, 41), (1, 12), (5, 41), (1, 40), (44, 33), (9, 32), (5, 8), (13, 40), (37, 40), (36, 8), (5, 32), (13, 33), (37, 12), (9, 4), (45, 32), (44, 0), (37, 0), (13, 0), (45, 4), (45, 8), (5, 40), (13, 32), (37, 8), (45, 0)]
def r1sG : List Nat := [0x9, 0x1, 0x1, 0x25, 0xd, 0x2d, 0x24, 0x5, 0x24, 0x2c, 0x9, 0x2c, 0x1, 0x24, 0x5, 0x1, 0x9, 0x25, 0x2c, 0xd, 0x24, 0x9, 0x5, 0x1, 0x24, 0x1, 0x9, 0x9, 0x2d, 0xd, 0x25, 0x24, 0x2c, 0xd, 0x5, 0x2d, 0x2c, 0x25, 0x2c, 0x2d, 0x24, 0x1, 0x5, 0x1, 0x2c, 0x9, 0x5, 0xd, 0x25, 0x24, 0x5, 0xd, 0x25, 0x9, 0x2d, 0x2c, 0x25, 0xd, 0x2d, 0x2d, 0x5, 0xd, 0x25, 0x2d]
def r2sG : List Nat := [0x29, 0x21, 0x0, 0x21, 0xc, 0x29, 0x20, 0x4, 0x4, 0x28, 0x8, 0xc, 0x29, 0x21, 0xc, 0x20, 0x21, 0x29, 0x29, 0x29, 0x28, 0xc, 0x21, 0x8, 0xc, 0x4, 0x28, 0x0, 0x21, 0x8, 0x20, 0x0, 0x20, 0x4, 0x0, 0x28, 0x8, 0x4, 0x4, 0xc, 0x29, 0xc, 0x29, 0x28, 0x21, 0x20, 0x8, 0x28, 0x28, 0x8, 0x20, 0x21, 0xc, 0x4, 0x20, 0x0, 0x0, 0x0, 0x4, 0x8, 0x28, 0x20, 0x8, 0x0]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x10101000000, 0x50505000000, 0x90909000000]
def goalM : Nat := goal_475 &&& dom_475
def NN : Nat → Nat
  | _ => 0
def HBW : Nat → Nat
  | _ => 0
def HBM : Nat → Nat
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x0
  | 4, 0 => 0x0
  | _, _ => 0
def HBAt (s i : Nat) := fld (HBD s (i / 512)) (HBW s) (i % 512)
def HVW : Nat → Nat
  | _ => 0
def HVM : Nat → Nat
  | _ => 0
def HVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x0
  | 4, 0 => 0x0
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | _ => 0
def SB : Nat → Nat → Nat
  | _, _ => 0
def WB : Nat → Nat
  | _ => 0
def W1 : Nat → Nat
  | _ => 0
def W2 : Nat → Nat
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 46 (i % 128)
def p1At (i : Nat) := fld (W1 (i / 128)) 64 (i % 128)
def p2At (i : Nat) := fld (W2 (i / 128)) 64 (i % 128)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
private theorem wireChecked : ∀ i, 0 ≤ i → i < 0 → wireOK i = true := by omega
def wireS (i : Nat) := if i < 0 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 0 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 0
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 256)) (SW s) (j % 256)
def SS (s j : Nat) := stateWires wireS 1 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 1 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (_ _ : Nat) : Nat := 0
def idxH (s h : Nat) := let p := HAt s h; if p = 0 then NN s else p - 1
def CBW : Nat → Nat
  | 3 => 1
  | 4 => 3
  | _ => 0
def CBM : Nat → Nat
  | 3 => 0
  | 4 => 0
  | _ => 0
def CBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x1
  | 4, 0 => 0x4
  | _, _ => 0
def CBAt (s i : Nat) := fld (CBD s (i / 512)) (CBW s) (i % 512)
def CVW : Nat → Nat
  | 3 => 6
  | 4 => 6
  | _ => 0
def CVM : Nat → Nat
  | 3 => 1
  | 4 => 2
  | _ => 0
def CVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x25
  | 4, 0 => 0x25025
  | _, _ => 0
def CVAt (s i : Nat) := fld (CVD s (i / 512)) (CVW s) (i % 512)
def CAt (s h : Nat) := probeIndex (CBAt s) (CVAt s) (CBM s) (CVM s) h
def cutHintAt (i : Nat) := fld (HintB (i / 128)) 1 (i % 128)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_439 roots_439 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let q := CAt s h
  decide (q ≠ 0) && ((q - 1) % 64 == h >>> 26) &&
    checkCutByIdx s ws (cutHintAt ((q - 1) / 64))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_475 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_439 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_475 goalM u ys) : RunD dom_475 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_475 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_475.map (· &&& dom_475)).sublists.all
  (rootCheck dom_475 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_475 roots_475 goal_475 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_475

theorem low_475 : Lower dom_475 roots_475 goal_475 5 := S_475.noCircuit

def dom_478 : Nat := 0x3333000033330000
def goal_478 : Nat := 0x131000011110000
def roots_478 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_478 : Lower dom_478 roots_478 goal_478 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3030000030300000, 49, 53)] (by decide +kernel) (by decide +kernel) low_427

def dom_486 : Nat := 0x3333333300000000
def goal_486 : Nat := 0x131030300000000
def roots_486 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_486 : Lower dom_486 roots_486 goal_486 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2222222200000000, 48, 49)] (by decide +kernel) (by decide +kernel) low_216

def dom_487 : Nat := 0x3333333333333333
def goal_487 : Nat := 0x131030311111111
def roots_487 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_487
def pairsG : List (Nat × Nat) := [(49, 53), (9, 41), (1, 33), (21, 53), (37, 53), (36, 52), (1, 0), (37, 33), (60, 56), (13, 12), (45, 41), (25, 24), (49, 48), (60, 28), (36, 32), (5, 4), (17, 16), (57, 56), (61, 53), (49, 33), (36, 4), (44, 40), (29, 28), (57, 41), (60, 52), (9, 8), (44, 12), (21, 20), (1, 41), (5, 53), (36, 53), (17, 53), (36, 33), (21, 52), (25, 41), (36, 20), (57, 53), (44, 56), (5, 12), (25, 28), (1, 32), (9, 33), (29, 53), (9, 24), (17, 33), (17, 24), (37, 41), (44, 28), (44, 41), (17, 20), (49, 52), (25, 56), (60, 53), (1, 16), (49, 56), (13, 28), (13, 41), (36, 40), (21, 28), (9, 12), (45, 53), (17, 48), (44, 52), (5, 33), (49, 41), (1, 8), (36, 48), (5, 20), (37, 52), (36, 12), (1, 4), (9, 40), (17, 0), (57, 40), (9, 0), (21, 16), (61, 56), (60, 24), (45, 33), (29, 12), (60, 20), (61, 41), (57, 48), (13, 8), (37, 32), (36, 0), (61, 28), (21, 4), (44, 32), (13, 4), (49, 16), (25, 16), (5, 0), (45, 40), (44, 8), (37, 4), (60, 40), (44, 4), (57, 33), (57, 24), (25, 8), (49, 32), (29, 24), (45, 12), (60, 12), (60, 48), (29, 20), (61, 52), (1, 53), (5, 52), (36, 56), (9, 28), (17, 41), (17, 28), (1, 24), (13, 53), (36, 28), (1, 20), (9, 56), (17, 56), (36, 41), (44, 53), (17, 52), (5, 28), (1, 48), (1, 12), (5, 41), (25, 53)]
def r1sG : List Nat := [0x31, 0x9, 0x1, 0x15, 0x25, 0x24, 0x1, 0x25, 0x3c, 0xd, 0x2d, 0x19, 0x31, 0x3c, 0x24, 0x5, 0x11, 0x39, 0x3d, 0x31, 0x24, 0x2c, 0x1d, 0x39, 0x3c, 0x9, 0x2c, 0x15, 0x1, 0x5, 0x24, 0x11, 0x24, 0x15, 0x19, 0x24, 0x39, 0x2c, 0x5, 0x19, 0x1, 0x9, 0x1d, 0x9, 0x11, 0x11, 0x25, 0x2c, 0x2c, 0x11, 0x31, 0x19, 0x3c, 0x1, 0x31, 0xd, 0xd, 0x24, 0x15, 0x9, 0x2d, 0x11, 0x2c, 0x5, 0x31, 0x1, 0x24, 0x5, 0x25, 0x24, 0x1, 0x9, 0x11, 0x39, 0x9, 0x15, 0x3d, 0x3c, 0x2d, 0x1d, 0x3c, 0x3d, 0x39, 0xd, 0x25, 0x24, 0x3d, 0x15, 0x2c, 0xd, 0x31, 0x19, 0x5, 0x2d, 0x2c, 0x25, 0x3c, 0x2c, 0x39, 0x39, 0x19, 0x31, 0x1d, 0x2d, 0x3c, 0x3c, 0x1d, 0x3d, 0x1, 0x5, 0x24, 0x9, 0x11, 0x11, 0x1, 0xd, 0x24, 0x1, 0x9, 0x11, 0x24, 0x2c, 0x11, 0x5, 0x1, 0x1, 0x5, 0x19]
def r2sG : List Nat := [0x35, 0x29, 0x21, 0x35, 0x35, 0x34, 0x0, 0x21, 0x38, 0xc, 0x29, 0x18, 0x30, 0x1c, 0x20, 0x4, 0x10, 0x38, 0x35, 0x21, 0x4, 0x28, 0x1c, 0x29, 0x34, 0x8, 0xc, 0x14, 0x29, 0x35, 0x35, 0x35, 0x21, 0x34, 0x29, 0x14, 0x35, 0x38, 0xc, 0x1c, 0x20, 0x21, 0x35, 0x18, 0x21, 0x18, 0x29, 0x1c, 0x29, 0x14, 0x34, 0x38, 0x35, 0x10, 0x38, 0x1c, 0x29, 0x28, 0x1c, 0xc, 0x35, 0x30, 0x34, 0x21, 0x29, 0x8, 0x30, 0x14, 0x34, 0xc, 0x4, 0x28, 0x0, 0x28, 0x0, 0x10, 0x38, 0x18, 0x21, 0xc, 0x14, 0x29, 0x30, 0x8, 0x20, 0x0, 0x1c, 0x4, 0x20, 0x4, 0x10, 0x10, 0x0, 0x28, 0x8, 0x4, 0x28, 0x4, 0x21, 0x18, 0x8, 0x20, 0x18, 0xc, 0xc, 0x30, 0x14, 0x34, 0x35, 0x34, 0x38, 0x1c, 0x29, 0x1c, 0x18, 0x35, 0x1c, 0x14, 0x38, 0x38, 0x29, 0x35, 0x34, 0x1c, 0x30, 0xc, 0x29, 0x35]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x10101000000, 0x50505000000, 0x90909000000]
def goalM : Nat := goal_487 &&& dom_487
def NN : Nat → Nat
  | 3 => 18
  | 4 => 194
  | 5 => 879
  | 6 => 1315
  | 7 => 325
  | 8 => 26
  | 9 => 1
  | _ => 0
def HBW : Nat → Nat
  | 3 => 4
  | 4 => 8
  | 5 => 9
  | 6 => 10
  | 7 => 9
  | 8 => 7
  | 9 => 1
  | _ => 0
def HBM : Nat → Nat
  | 3 => 7
  | 4 => 63
  | 5 => 255
  | 6 => 511
  | 7 => 127
  | 8 => 7
  | 9 => 0
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x423c1246
  | 4, 0 => 0x4022e029a8b02047f1a0a00427b1634440e77750c5f1c06343a1e0e14021c5d024f040a0604120e2202040808041c081402450a3b0808120a0608022e2f1b0c
  | 5, 0 => 0x2a06010bc01000047a2d258884a0c4e0b030063158244050b84c3041009585c35000607c9d3f00804030700928011a800b534060f03c020109820010b80c18010a810941b00844a35a1d048060604004780426d1a04250c028020722c002a2d0303c1e0b140a42c071e804081213804040201038200c008080e06008042e04028e02202058601a1402008120f010108900028080a090180412141002400290180812438281406140580414030088c3601030080a14010142e3881850000b1ac001c0b16c041403164ae0a090500445010680404100108604030100c0803010760604020082f1d0600402010902c2904010201a060080c1610830361c0200830040514034180105ca80201000080a06008101a070100c5e020c82202070b81001
  | 6, 0 => 0x1900000806090040104206002f1c04010000301e0100a008020081e0081403bb3083ad0407cea44e058061d0080681009018e9c2ae7c0a020020583a1482a01022e74040b8aa058000402200808e34301a018023632180008b5b0580400359d54020202e008600180a04820048060b00800b4f05b390203002074018160300a0401c0100a018a0008000002007b2d008140e8321300a0a802008080080400800c34060b80a0000e0030902006058100200801000be40cbd40423004042f3062e9038340080800824b74080604cb6ecf038000700a010020f00e02ac101002018020081e098020200605818af40cad4140401e028020200e00800040080401a0d8200080a022a70200c010020000404aa10129701008a3416002819ec06018080282003279080060b01004273008209ac0c00a6394c029464703006028268cc1a07004020040080e0f00a8ac0e8740e038100580e85c18040020482a030008541a0800401016028040021303a090080081dff7e42c001eb010080d9db009bb0180201820048006c4006b40c6ac066840a65c020100400191028020203400802008020080a0718f06004038100380062c08118225ed73009610095f56c0452c2607808018000100804016514040280a018000d008010120193d4e4084d40200002051310292948402474020711500806048020200200804008060700400808010020180401103020f90b0000080003848018ed38c020a00c078e1010040180435ccf0381605004060c32f4b100802010082749322c001cc6f1b402008080406516c1000806154140400200822058531180a0080c00808000080080403008134390dc020080600804008000b4060b81801002028020ac0c008020401d014080d80a
  | 7, 0 => 0x30017616032e4045a5a00a484620070081c03118640007058000c5680850100005008140401000281003008320d0393a160b060040c0125c208d02008000609008241813158fa043b838e202318100c5f070b82016020181002030080c4d218201c040b010660617810041e00050080203010100e0002808041e03000080001852060400018020d0580425118840c02
  | 8, 0 => 0x2111816088c511
  | 9, 0 => 0x1
  | _, _ => 0
def HBAt (s i : Nat) := fld (HBD s (i / 512)) (HBW s) (i % 512)
def HVW : Nat → Nat
  | 3 => 5
  | 4 => 8
  | 5 => 10
  | 6 => 11
  | 7 => 9
  | 8 => 5
  | 9 => 1
  | _ => 0
def HVM : Nat → Nat
  | 3 => 21
  | 4 => 226
  | 5 => 1025
  | 6 => 1534
  | 7 => 379
  | 8 => 30
  | 9 => 1
  | _ => 0
def HVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x10525b22806b001c23c5883048f
  | 4, 0 => 0x1d00001007974500b296570000949a7cbb7a2376420087007900b90f288b0349409f27633e00b6009c0064326a4c2c3baa334fa769006b00920000c2a500a20500887ea43643004e0039c111a3990a7f3560066c918f6e984474bf0100781800a000651e0012202d00b473025e0000505d6f59001c41b0008d15005ab72ec03c3a004b000db12575555f295458300434832437a831568e00130cab9d00897d85b5afb31f479b221746727190b84a219395adac5cbe8a160b48860e089e7b6168533fba8cae7051190984141b4d80526277bd5ba6bc6d662f2b678138261a3d2a82a1a9
  | 5, 0 => 0xc99775305a0016f35f1c00000a52d2c46723771e93061000c83ca793d0a873c08cc0f756a270001262d5b0009f690005e70d312866aaaaabc0039d0ca026783640af00047e3a226159600088d73510b438b0ecb62c121246407fcedec001ea001999d02852230cb85e5f6d5014d0d23043c08bd70f10533d00176a9844149825180000218d560e000ec002da0c09579e573d9583180054db61d0003ee8c745615c9b752767571c01ea35ad00d0c8a3000b8d3c0024400599b900361396cf1b9a54b2257d0d364400cc90dbc6c63351b86d418899c779eb11b0f630930113226c256b7520b93d94c00452a3a0c00514009f53abb2471b4000027e580710004095228949858db124ab6c214eb09860ab259d500039ae40e08206400260b59dc007636b002ef9ee0443c2bd36840e429d95e05c45f8dc42a59d0db6fd2880030a515a1da19639969db0eec8000ff19dbd596e27c8ae7b8000006c000003e2e54d0004418e00d5d8816b0408800299b8cbe9b2870028b0012f5b92985a6dbe98a2592800135a7aba01ec90e9c2cd229764f97280013ddf8fc00c84fc0fd8d50d671540060e9d69eea4fd06592d7d7dcd080015e8005b2b2c259a8c800002de031f536400a4c005e329386be001c9001b396c008f346b375068800ae51c3a800d07387ea8ab6000cbe9084209002ee352070018700000955e519ad35d17c204974ac06ac6082c91584a9a489c36aef6a240255a5008a9c093220bdefb1638ad6c0738ee1251ea5554bfa92b6f451acc32b33f5085d23c9d1fa06345b07a7198854e1374079196ba70855cfe1d55fa6e2ec6263d4d1a7f306c80ad975b12c4165552e2e9f37701aa05b21f03171a75465d64c4a49b93807c72da4860d764678945fb0c
  | 5, 1 => 0x8d1987302158d0e4b603a200000103b85f6651ac2f197001d400000d5a649105397d267854d564e0391a0b9c68c8cabc76659f343234de14219b1c0041d867c2c416e8e7c42d6a32586a2b904fa000cb648000003483eed79b156d34aac000890005400004f5782b350035a05edc228bdca800496666000092b49939ba98a6abc92000037138ed1ddc800314b59b80a9218035b0013b8062d0000023a68ce6a8001e2b0e13272d90033cd1d6990c1b1a400620003240015918d2ca092400ae30715000d8800000152e72757b05604a5bad0bd103603e780b189000a113368daaad654cf0036f002c29accab04d610efc24b33a9c806fea920df82c2f98459bb300063e98cc47d00027c4c23c7cdb002b698316b99e8a870070685000c7001179c0dca7c00b743dc06a5002610034ed81d500162a91c73019377400428571651151c000033603a423a099c2e6f8aabd2fc00b4464026a2241bb4ce33213101164d8987b54a1e04539875360f10448cf3500b7401a12ce0cca101003171bc9a75d05d30003f53c699be002f7adf66129371c31a172ce7e53e12ce9a0ab3d633ecae1f85f1b7dc009a6bbd096a0032c0035942400002e89d8c50035d0028f000338175121c477130200000a5c1cbd0001607307902afe4544c00000aac0eae68e5c5476e474d56b8c1000005fe3e8c5750025600018b2a485ecd218af5000009c63dd7ad07f5307b40a1d96d7ef37a360202c41001bc8527fa46f378c6393c6a00078ce8cc369c52daf87f8a7000002eca93603e8bda9c2affc92f044ad42bdcb74ecb0760bd8c0049d4b0014f6d6467499f000009cc9e00000b7d165299dbec00a823b38cef002e09797037c5161000231af4200029a7a3d61c001ff33800aae4b
  | 5, 2 => 0x79
  | 6, 0 => 0x20c71800000720eebd43db24d8304289e0007883a598bf04f0d6018d4c001cfa32f30ca8869483a1e5cf00932984ca9458037c9f0f5034524d31ec8cd10d1a4d165e9c2301a71e65e8563e26094155db5d6345800fc4a180918af8906930015f0c91a6158e93273ce2828f41a8eeb493cb4f2feab1929872b022224b5e6b9418379cc91b186129055948e0d1b528d4089d43c11726ba419fd936c1e273eb0fcec20b23ba14f8cbe3222466a40ba713325d1c00fe4df16498520388fd68e436490c6ccc2fd040425f224d704efe76a6d10e54c8120b4fa05980aed40e8246a43933632d181ba60ad6cded1d6170461e2ae32253e6b8325c51019aca0014c5046cc3756ce8f0b0087cbae742e765247e4fcc7296288ca33d836ece73867874de96cbe53731216784c54e2f5282c56a03ae07004a02dc099c790172b9501a073c8bd24b960863155e23f0a6c5db024f7791b53a87771a99d853f674d318a6332688f14e68387f6dbc279175af3fa5a3466b490cf747006b18866a0c69aa75e6b8786ea05b125741b3f45d87b0ec1c1052f39bd34a37bc34a2db6093cf3e2cccd6a771c40c64b8184d51fe7a1d3556c61c45158ad3fd0b23a8a05aa4421378c26d8ac418286fd7b48f54ce8df44b20f4a11402e37aaf446d16833d2ae5ca83a30e1a7dbc2316886342ee7927797d4201542b654374a004906c2e669cae41e8400229641724c56a7048e92c2325017ba4e4bee0c7f8ea51c98e6caf55f07e4b800f6b21a2229b03b283a87ba71e0320dd854842418879c31a4a5dd286e3c82be320a804cace399073c53adbda743ee3f26993951f0185ba248eceee140363e12893615772ea69cfb3e3f406e4882d43a5946896f3a0078c9806808ec62680e1fa1acd53037b87194618a770afc322a89286f05322d3fe961003a2108f9a289fc47335613b996b063800b414dc7d0731d48887710f9a80d86d1172e048546c74921
  | 6, 1 => 0x24f1f9e74b0234ea61eb640008ce70a14a440019a0752bc0020e98936222a6d2cb000ebcec00041e77e74ae48b92963a00000009c368004525e46a865000001188006100023e0008540020e07f14e104ae8000001f0a3cc10048dca1375643210b6202000d5022b395b822e86c8c4f0001ca2d69f04a51a8ed522e48944aa0005882aa527260000010499e290f400038f20672b28a230261914e0e28609eb1644e0011042c5d25da5600008ca1d5d22ba16950c44df464a54a951300031c12478000cde05bdf000d8e838631ae5ec00423000482389b82543ec004a165a0000018409c998049815bc0cdf48c1736002099805860b00822a0cd14e5d000670f21ab9c04f867c808005b4000c143f91236400000236001fc8c65ca0008a9f51220f9cc4870000000c9e08ce59d251b748145a458002da000000b626439c5e000819261d6bbd05eff5549e50f103c2bc7a9e213534000167009d20484ca00000311560729d91ac5f61e41598f1860014f29643488d9fb407dd300000003de4c64eba13fce74003ca392000c683c5d0ffc003d90002e04aa36139240004336541425b8ce0000010340a3aca88ba8a57150ba32cd66aa00264a8d000ff9520005a8c380003f6260c20c0720b6b415b80036600051d21270fa8004d80a520a2d85e000edc970000013dc7a351000d949d93a75839559023a4712dfe2860d4160fc4690010ac4f8000bac7509310914d2850b8f7af46a8fafe75400000302439150001c598400279800788988870000010c4001ab90a0017f90397b449640804feb4c0029b000fc1b4800504000722f48b40349b4015b00014413461f07a872c463d0a4000000008440021b1f30154995b0000d1b4290000001f7a8a0009f88a0008d8bb2772af6f23c80032617e2ae7900000000088ab17e93e5ec0000000028115190cde11e33085e85d78112679315084c8000094492c13a32ee1d87d8c649800000
  | 6, 2 => 0x5f4a6900524dc97534c4aa001a3800a1265c88150344000a2000a08e39b50002fcf9d77c583d28a07b85c188e55c2c340008548b00096c631d72dd4f6f4c004fa2e4c48000009462320409d4ac0868bb7e1c05919b3a037c72c0038b88e0022a800001092182739ea215f8cea214cb1ee8286184fc58814342001164e6410002131a486a000000c29de9e8004969380000041f02a23c00113000a9586ce0998000018009529a4ed80000087a6dbec7b6b7e621967c32cc40a6b0007acda92f6fa0006f0009345992232b53000000137844000680005e2a727245f4b8568f1c52134001321563640000004710540c4c3735b6d8523be09ed1186e977000421971da80e0000001c076c802d39c82a75d6a8001dc79854b7c0004f0002c9000000662c23aa9c9129ce7da90409aa1000ab542800432a8d4fcca6fe5b98492b48aee66731f82e80c004cd0011c94c8009b8001af9f315c0005f48e12eaaa5fa0533a0a5793f29a01880000077c251e808e6760023d8001b87a8001c21b74222f4be1eccc545bf32e32d4000004bc488db24b2aa0a944cb8a20ae0001a56ecfe0000e12a8ad9b5800000e44a3356a2904028bf700080439c4230c0004b25d28ae125e000320f58c1b6c832c65dd2267180140049958c5a40034329443492ce258e586493fa238ed4a1b1c8067d8a43230000011f1f208858c250ec6cc0001c80093c000004800b28f6860b52165cd5eb671f000000222000d08000000009809a8070be4300000068a6713086916400271874194224000ef000000300000111d665c950012c40e80023c0001bbb40005ad7cad1780002538612b2000fd8006dce680019a000000000002b8dc62625b6913f0004381606bca0cd48fb3755a00025a5e1c0bda9d8ed80900059c94c0004b59a0005d0fa4b51b9c80cf230f78c29927a4e245a42d000001922e16969d8003c795a24e578004091740046b8ae00206b77
  | 7, 0 => 0x75bf4609f4e4a5051987c30011e9fab0b42200000032429495091a0024cb0f937c5c1096951b88ea94317401005b9f6393941a9943239a4ac00de518016a3f9383cd4400006a4cd62caf59e005faad54008fb34c2001cb30013c0932c28003a2e80079740014e0001105db2d0007e42c717ce801132b00001046a1c93c001d000003e473ddb32f12bb9f8000b8017931a0b8800000031806003da6514366d00210f6103ec3600000d06621672bc64d56b9d86abe0030c000018b0980000002dd8fa46bc6713b2dbe1a218753d21c7a89320cc676990e440965154949b83ae0c1140008dfe00809fd62e0050020400060004eef9a84c013d26cf91e00004dd5a00880013a006d9709e800b1f800e952501761535801e4dc140a4a6dd594c089330018d120070ad94ab94ab4968e48c0463ae30013000aea2b7d6600289387b0b3895192b01ba045c0682b05e61d151f032e55450d240e329c284733c4a12ee76217c772e7f0f01ae61326a1a689b188580536459451b81bc008942845612d062a44921c483d511443ba3140104c21c5a6925920847532090bd0a991b4ae2b0f01e58d822c448c85458e24106
  | 8, 0 => 0x34c080000482f9592ca895d538e7a0d04c7c918
  | 9, 0 => 0x1
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 3 => 31
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 58
  | 9 => 49
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x14896309ae54896352240bc6c252234d84a9469a911c5e3612d1486a42f154d488d2f1ae5488d3469e0966a646978d68a42f1a91245e3672911a6a449984d84b5521a34bc4b3
  | 4, 0 => 0xb9bf0c2464a13b4ba4b452210bc0d455258bc004a13b4963549d9788c324a0c01485e4a0b0964a44a1470bc4b4a1290f85e454a34bc004b9aa12c5e4a0bc9485e4b9aa5285e4a0c00f04b4a0bbd485e4b9aa92c5e49da90bc57452258bc0a4a1309488245baa4bc00467291040a4b9a911a5e4a6be1485e4a0c65485e4a0a90bc594ac3e1525e48e1e0960a4b9a58bc41455a10bc074b9add485e452258f0774a13095ea4461291080a476a90700a4a1290bc5a4a13b5844b4a135584a44b9ae5528d4b9a99225e4a0b6184a4476b38960a44b1788c004a0b094887452178600c4b9b096ca447c290bc104a0ac9485e4b9978ac3e4521e04e104a0c5cbc4b476b09480a4a0c51844b47c1e096104b9a58bc4648a290f01047c1788c154a0be1485e47c298bc10454978a40045221cbc10458290bc0a4b9a58bc4b42f1508c00452210c210454a4cbc0045223cf0774a1210bc4b4a0c70bc484a0be0f04b4b9a90bc52476a913c61452210bc0a4a0be14c5e4b9a91265e4aa2a50e5e4a0a91086147d290bc10452210c20a4a0c25485e4a0c009638452234bc104421e0960a4b9a3cbc464a0c50bc4b4a1468bc4b4a1291085d4002911a5e3522591a5e4b9aa52661461290600a4a1290fa5e4b9c39525e47c339481048d290bc0a4a0a90bc204a0b7d485e4a0be9485e4a0bb584484a0a911a5e4b9a5cbc46452208bc0c4a09e096204b9d05704b4bba912c5e4a0be19ca44a0a91005e4bbbe152624a0c75485e4a11789630476978960c4b9b0948964a0c59485e48e290f00a4a130948844b9b095296452178600a467291080a4a0b95485e473b09480a49daa5005e4b9a9d2c5e4b9a34bc4643c12c600a4521f0bc0a4a0c5d485e4bba911e5e452235085e452258bc004a0c5184a4454a58bc0044b1e08c004b9adcbc464a0c2d485e4a12c1485e4a43e1525e461291040a4bf2912c5e4b9b09488f454a911a5e45224cbc0a4b9a912c5e47692c700a4b9aa52a5e4612bd480a4b9bf4c246452178a80048a290bc10452178b40a476b08960a46ab09480a4b9aa52c614b9978a6464b9ae552964a1358bc4b4bbbf548624b9a992c5e4bf290bc5447eaacbc46454a3cbc004a130948304a0c014838476b09480c48a1e09610467290600a4afbe1485e4a0c51485e4a1469485e4a0c0184a44b9978a446452208bc0a4b9a911e5e49dbe0bc464b9a4cbc46454a5cbc0045224d085e442178960a4bbaa51a5e4a1354bc4b4a0b60bc4b49dc51485e4a0a1cbc4b4411e0960a48d290f00a4b9a912e5e476978960a4b9aa5205e4ab2910e5e452178ae1049db60bc46452210bc0c4aba91085e454a91265e4aba910e5e4
  | 5, 0 => 0xb9b8d485e0829788c3008001684ed5497896b4171a90bc0059dc68bc46002aa52c5e0800168314521788cb73a0bc1525e5b9d05fa5e20adce345e23029682a95221cbcb739da10bc4b5b9d04bc46102dce82c2258c16e742769748cb739dc60bc465b9aa5085e06280152962f0012e7025497820b41812a4bc005b9d05e8a42f2dce90fd54979400f8521e0208ed54a90bc0a5b9d04bc58232bb54878230296eef85497820b73a6aa5145e5a0bf548783badce831a2f12d6e73b889788cb417739cbc465b9d5d52872f2dcda25e230556e6eb2f11820b73a0b09482b5a0c71525e002dcdd45e230416e65e230c420b737daa4bc105b9a912c5e082d04bc46188016e6fd2f11820b417e9788c005b9d7e82c2412dcd8aa94b1796e7412f12460aed521e0960a5a0c79525e002dccbc46180414017352258bc9412f11860005b9d05fea92f2dce8302521796e6a94217824b739dc68bc465a0aa52c5e002dce7cd42f1196eea44217820b739e9788c305b9d0600a92f2dce3878258415daa93c12c14a00a1291085e49db8d525e002dce765e208c16e6a92f0b820aed549e080105b9cedba5e232d09dac5521796e7418a97882b418e1e0ee4b5b9d0638a42f2dcdec5e230416825e258c000a00a0be148784bad05aa5e232dde82f8549796e6fe2f1182ab5f7eaa4bc005b9cede8a92f2d09daa44f179682a93f97800b77a0a90bc265a0b91525e002dce82f2549796e7418f290bcb7354a28bc105a6aa4bc26002dcd1478230416e67c2f11820b73a0c30bc415a0bb5487832adce76dc2f1196827c2f11800b73a0c2cbc415b9d062c5e232dce82fb549796e74152258bcb736129108105b9bb54838082dce82fd2f119682c25221000b737e9788c0a5b9aa52c8a2f2dcddace258416e74177aa4bcb739db8d485e59d9788c30002dda83142f1196e7152f11820b42a0a91085e576a90f06c052dcdce5e20841683152f11800b732f118600a5b9b095284082dcddaa91c041682c254a1000b7354a58bc0a5b9d05065e24adce7702549796e74d7c2a4bcb7376b0948105b9d7dfaa42f2dce82c2520996e7418caa4bcb73a0978821e5b9c30bc46082dce9aa42f0996830c2f11800b7ea0b0948845b9d05cec2232dce82f62f119401418a290bc941769788c405b9aa5085e072dce8d07549796e6ed612a420b73ac2a4bc265b9d06365e24adce24a92f041560a92f04000b41892a4bc005b9bc4bc46082dce825e228c16e741722a4bcb7353a10bc105b9d05528a2f2b9cbc46080016e73b2f11862b4176a908238576aa5365e052dce76fd2f1196e7412f1184ab73a0468bc465a0bb59c4b20adce82e76112d6e741821788cb737eb99525e576b2548783bad09dac1549796e73b2f11860b3b76aa4f0655b9d04bc4610adccbc460f041548842f04000b412f1183c005bbd0584a4182aa5085e0a829676ed329788cb73a0c1cbc4159daa4f65e00280283143c12d2ef414117896b42421788c005a0bb584a420ad0a76a9421796874176a90bcb77a0bb576a45b9bb57ca9082d05dabe548016e6b05217820b73a0c49485e554a10bc10002d0560a42f001508782304000b7376b094c105b9ba0bc46082a9104783b8416e6a92f0c018b737c2a4bc105b9d06165e232dde831a52179682ed5217890b73a0b0904465b99788c3e132dcdf078230416e65e2d11820b412f1688c005b9d057ca4422bb548782f841552964217800b73afaa4bc25554a1cbc10002bb5525e0a8296e6a93c09c20b737697886105b9aa4bc2a082bb4f0460a8296e755421788cb415497854005bf291085e082bb59ca9520296e6e72f11820b739d9f0bc465b9cecbc4612adce76c2522116e73e2f11860b73a0af952845b9bb4bc410aadce0e5e230416e7418a17882b41839788c005b9cee085e232dce82c2532116e7416120896b4176a913e5e5b9aa4bc26022dce76a43d9796e7074f1788cb7ea0ac1485e5b9cee2a5e232dcdf85e2304168741769e096b73a0bb57ca45b9d04bc4616adcd5a842f01d6e73b612a508b7352210bc105005cd52972f25cdaa5e20841682d52f10400b73a0c6984a45b9d55da5e232dddfaa42f0416e742421788cb735497860125bbd05dabc522dcd4896421796ef416a97896b73a09788c1c5b9c515278082dce82c2579196eea42f0c020b739dc29525e5
  | 5, 1 => 0xb9d05cebe54adcd485e2d0416e73d549783cb4152178b4005b9bb4bc46072dcddac2258416e6d56129020aa4421e0ee105a0bb5844b002d05aac2520016e741612108cb426b1788c005b9c60bc41082d06305e208016e74178a90bcb737697882105b9d5548842f2dce825e20899682a44217814b739e210bc465b9ced487c2f2d0a82ed2f12d6e74185aa4bcb4292bb5485e5bad04bc46182dce76e22f1195085e2304000b4299bb5485e5b9d0562a92f2dce82d72f1196fd7354a58bcb73a42a4bc265a0be152783badcdf05e230416831a5517800b73afaa5145e5bf50584af522d05da4b208e16e74154a2cbcaa94117820005b9d05848425ad05daa43c1816e6fd6729020b73a0bb584465b9ac0bc46082bb4bc460a829400ed3c12c1497ea0a90bc5a5a0ac0bc46002dce82a949979683075497800b7ea0bb5844b5bf505aac2522dce82d56712d683073c11800b7354a4cbc0a5b9b15145e082dcdda5e248416e6ed549789ab429dbb4bc465b9cee2aa92f2aa5085e0a8016e6ed2f10820aed63aa4bc105769788c10002d05525e0d8016e7412f11850b732f1184c105a09788c26002dce76c2522096e7418d2a0bcb4176b0896415b9c68bc41082d06345e208016e74176b0896b4152210be5e5b9d09ac5e232dcdda5e230455dac15497814b73549784c02576aa5485e072dcdce5e230556e74176a9074b4173a90bc415b9bb4bc44082dce770c54979682ed2f12c90b739d9788c2b5b9bb4bc41052dce767b2f1196e6a44117820b73a0a10bc495b9d75dace4daced525e2d0015da5e2584000b73a0c6d4c5e5b9d05dabe232dce28a92f041683145497800b738a1e08c105b9cf5a65e232dcd085e230416851a5497800b41421788c005b9d060ea42f2dce770a2f1196e68c2f11820b739dbc5525e5b9d0634c2232ced52842f0296e7412f11858b73a0be0bc465a1354bc46002c695278080016e73d421788cb7352210bc155a0b60bc46002dce791a2f1196e696421788cb739dbb584465b9d05485e0dab55525e080016e7417eb3948b739dc48bc465a0aa4fc5e002dcdd25e230415aa782304000b41439788c005b9ced085e20ad7d525e130016e7412f11854b73a0a98bc1e58d1788c10002dce82c5451796e6842f12c20b738c1788c105a0a10bc4b002ddee6fd54989683182f11800b739db095ea45b9bb4bc4605abb4bc46050016e74d7caa4bcb739da90bc5a5b9ceddac225adce76d5612916e7418a290bcb7376a58bc465b9d06185e1f2dde831c521796e73b8c17882b73549e0ac105b9d05aac2532d5948842f0016ef4162a9104b4152208bc415b9c694878082d050c5e230016e75f7c2a4bcb739dbb57c465b9bb4c246082bb8bc46080016e6ed2f12c20b736aa90bc105b9bb4bc4607ad05da782f92d6e7418a2a4bcb3b421788c005b9d0a34a92f2dce82d52f10d6e75f521784cb418d290f0775b9a10bc46052dfa82842f12d6e6a94b1788cb73a1354bc465b9a911278082dcdda5e228416e7418192c70b737eb54bc465b9d05b05e232dce830f2f1196f0a44217820b73a0c35525e5b9ced605e232dce82872f1196e71a2f11820b739f2a4bc1e5a0c68bc46002d05daaa2f12d6e6fd2f10420b414217896415b9aa51278082dfaaca4421796e7418e30948b42769748c005b9cf6345e232ddddaa4310416e73b2f1184cae35497820005a0a910e842f2d09daa42f1196e6ed66278f0b732f10460105b9bb4bc46052d04bc41180016e741849788cb736e9788c10576aacbc46082d05ba5e230016e741881788cb7776b0948105b9cee345e20adce78d22f119682ed5497894b739fb54bc465b9d04bc4614adcdda5e2304d6ef412f12c60afd521e0ee105b9bf5c0a92f2dce34a92f055400ed67290149418d17896005b9c68f0460aadce825e230916aea94397800b4fa0bb4bc465bbd05dac525adde82d562a916e6d52f1182ab417a2a4bc005b9d7682c2422dce9afd2f119682ed2f12c82b416aa90bc415b9bf55a5e232dcddc5e23041548783b8c020b73a6bf9525e5b9cee28a92f2dce82ed309196e7412f1588cb4176a90f04e5b9ced085e232dce82c2230c16e6ed3091814b73a6c79525e5b9b554c5e082bf4bc46080016e73c2f11860b77a0b0948845b9d3552962f2aa548842f0296e71a549e014b2e76aa4bc0a5
  | 5, 2 => 0xb9d05485e14adcdaa5e230416e65e230cc20b73a0c34bc465a0b54bc46002dcec8a92f0996e74154a10c2b412f11866005b9be9525e082dce77072f1196e75f5497836b739ec69525e5b9d7cbc46132dcd5284308296e7412f1043eb417692c70365b9d05485e122dce8309549796e73d6a9788caed55aa4bc105b9d0620a92f2dce9afd521796fd418d290bcb77a0c70bc4b5b9cedaa5e20adcd528d2f0416e7587eaa4bcb739fc68bc465ab3b4bc46002dce34a93c055682d52f12c00b418a3b5485e5b9d0952842eadcd52962f01d4017354a34bc973a0aa4bc565b9aa52c8d2f2dce8cd52f0f96eaed2f11820b738d1788c155b9be4bc46082d050a5e230016e7418d290bcafd54978200057e9e08c10002d08bc4618001682ed521789cb3b76a90bc415b9cee285e232aa4bc30080016e68a3c1b420b7362add525e53c1186010002dcebb41612096771a5497800b739db68bc465a0c5152a42f2dce831c6112d6e73b411788cb738d2a4bc0a59db54bc46002dce82fd3c1056e71a3c11814b739dc69085e5b9d05525e102dce7718549796e6d12f11820b73a09e08c205a13b4bc4b232dce82fa54979682d12f11800b736a9788c0a5bbd0584a4412bb5a0ab54841676dd5497800b739daa4bc295b9ced84a4182dcdfa5e230f96e7415f2a460b738e290f0105b9d05525e2c2dcdc65e23041682e32f11800b73a0c18bc465b9d05528d2f2dce76d12f1056831a8a290bcb739dc45525e5b9bf5485e082dce82c2530c16e73b5497848b73a0bb4bc4d5b9d35525e12ad0638a43c1dd6914176aa8bcaed521788c0a5b9a90bc30082dcebf41612115528a3c04000b7359aa4bc105549f0bc10002dce82852f1196e7417c9788cb739dc69485e5b9d04bc43182dce825e230bd682fd5497800b73a0b54bc455b9d05e85e232d05fa78230016ef41521783cb73a11788c305b9d0634a62f2dcdda5e230316831c2f11800b73a09788c1f5b9cedbaa42f2dce771a549796ef7354a58bcb77a0a90bc1c5b9c78bc46082ceddaa92f1396e73b6a9788cb739d9788c335b9b9d84a4082ceda25e23001691417697882b417692c6a005b9a58bc46082dcdfa78258416e6fd2f11804b77a0bb5844b5bbd05aac2522aa9085e08001682ed65a90f0b418e17896005b9d063aa92f2dcd488a3c0416e73f2f11860b73521f0bc105005cd2c5e232505487c2f0016eea44117820b73afbe5525e5b9d05faa42f2dcdfaa62f041684ed54a6cbcb77a0b1548305b99788c300aad05485e208c16e73b6c9788cb73a0c0cf04b5b9d05084b1aad05528a3c0016e6ed2f11824b73a0acd525e5b9d05e6a92f2dce825e208ad6e6f5549e02ab735317860105b9d0584a40e2dce8316549796e7416129906b7354210bc105b9a28bc46082dce831c2f119682ed52194bcb76a0c51525e5b9cf9aa5e232dce2aa92f041683155497800aed54a90bc0c5b9d05fc5e232d05bca92f0016fd41521f0bcb73a0bb584415b9d063c5e232dce82a9441796e6fd311788cb736129104105b9ceda25e232d0584a4410016e6a92f0c026b3576aa4bc105b9d052c5e232dce82fd3c12d6e6aa4217820b73769788c145b9d06385e25abb4bc4108001548842f04014b73862a4bc105a0c31525e002dccbc46158416825e230ac00b739db8cbc46554978b410002d05daa92f1016e7412f1185ca00a0c5148784b9d05da7325adddda5e258416eed55217820b73a0c64bc465bb3b4bc46052dcdeea93c055400a44217814973a0bf54c5e5a0ac5525e002d05ae5e230015f0a93c1dc20a00a13b4bc4b4a0bc5525e002deae6a94b1796aaa94217800b73a0bb584495b9a95085e082bb58aa42f029676a93e17800b73a0c55485e5b9bb49638082dce8d072f1196e6ec2f11820a00a0a910e5e4b9bb58446082dcebefd2f1196e73b2f11868b4176b088c005b9c48bc46082dfa82c252209683122f11800b7354a4cbc105b9d7dfca92f2dce9aa92f06d6e6842f10420b414217882005b9d34bc46132dce828a2f119682ed3b92c70b73afc79525e5b9d0584a411abb5489e2f0296e6a92f0b420b7354a58bc005b9cedfc5e232802e6a9499792e6c257a9020b73afaa52c5e5bbd05085e25ad0584af520016e6a64197820b73a0b79525e5003b5485e0525ce8301549796e74186290bcb3b76aa4ca5e5
  | 5, 3 => 0x5ce82a42f0a96e73b861788cb73a0c6984a95a0b58bc46002aa5085e050016e7417c2a4bca0076a90bc0c4769e0ee4b082b5548783b8416eeed62a9020b73a0be0f046576a90bc41082dce285e230415da5e2305400b73a0b5584465a0c50bc46002dce791a549796851a2f11800b739dc49525e5b9aa50e5e082ced60a92f0015f0a9521e020b2576a90bc0a5b9cf1aa5e232c69525e080016e6da2f11820b416d1788c0058d1e08c10002dcd045e23041682822f11800b73a0a98bc1d5b9d75dace4f2dcdce5e230295aa5e2304000b739daf95284576aa4f00a042dcd5284308416e71a4217820b3376a90bc0a5b9d0584af25adce8303520e16e7185497820b418d210bc005b9cfd085e232dce83083c12d683185497800b73a0c1cbc4656eaa4bc10002dce82d56112d6ef4162a9108b73421788c155b9d05f85e232dcd525e148416e6c2520c020b739d9788c1e5a0aa4bc29002dce825e2306d682c2520c000b737e1788c0a59dbb4bc46052dcd48842f0296e6a64217820b7354a912c5e5b9aa4bc24082dce825e23089682a92f09000b3b76aa53e5e5bbd05faa42f2d35faa92f0015da782590420b739dbb57ca95b9d060a5e232dce830361291684a94217400b739dac1485e5b9d7ddace4dadee76d52f1195daa43c1b414b4254a91085e5b9c69485e082d0a5ced549796e6ed54a78c2b418d290bc005b9d060c5e20aaad52842f0416e73b2f1688cb417697cbc4b5b9bb4bc460aadce830f549796e7418a1788cb73a0c61485e5b9d05085e23adce851a2f1196e6a94217826b7376b3136785b9ced525e152d05f0a9521e16ac842f11800b736ea90bc105b9c69525e082dce82a62f099682dd5217800b7ea0b0948305b9d06267825adce82d52f1256831a5497800b73a0b3896305bcd05487c2f2dcdfa78208416e6a92f0c01cb73a0c313c5e5
  | 6, 0 => 0xb9d05daa43c1a1ae7412f11860106005ce7cd5549796e75f9dbb5525e6b9d0634783b91980173a0bf4bc465b9d060eed54979ae7419dc68bc466b9d3682a92f0adae7419f3b4bc466b9d05daa450179ae7414f1788c306b9d05daa92f13dae741953b4bc466b9aa5085e23041ae74176b39529b6a0aa5085e2300180173a0c79525e5b9d3682ed61291ae741769e09e466bcdce82a93e179af5737eaa4bc106b9d8a76ed54979ae763a0bb584a46b9d6a82ed4f179ae75fa0b9d3c5e6b9d065eed54979ae7415497860026005ce82a94b1796e75ca0bb5525e6b9bb5485e2304180177a0a91085e5b9d05daa950179a82ed521788c006bcd05daa44f179af5735497860106005ce831c3c12d6e7418d3b4bc416b9505daa92f001afd73a0c69525e6b9d7e82ee54979ae74176aa4bc516005ce82a92f0b96e74176aa4bc496b9d05daa92f049ae97354a10bc106b9c95faa92f041afd73a0b54bc466b9d368ced2f119ae6ed549788c106bbd05daa42f041a82ed549788c006b9d0552672f0c1ae741549788c266bbdae82ed52179a9aed5497820006b9cee5aed54979ae76f9dbb5525e6b9ccdfaa92f041ad74d76aa4bc006bd505daa92f12daf5416aaa5485e6b9d0628ed54979aef4176a913c5e6b9d7d525e18041ae73d76aa4bc466afd05525e1800180173afbf5525e5a6bb5529e2f001ae73e92bb5525e6b9d0548842f119ae7418d41d525e6b9d065ced2f119ae7414f1f0bc466b9d05aa5e23105ae75f54a78bc306b9d0635073c11980173a6aa4bc265b9d05daa92f069ae74176aa4bc4e6b9ceddaa92f105ae741769789e076bf505daa42f119ae74da0bb54e5e6005ce82c25221140173a0bb548385b9c69da5e23041ae74162aa4bc2b6b9bb5525e1b841ae746a0bb4bc416a0c69da5e23001a82ed5497896006a0bb5525e1b801ae73b913b5525e6b9ceddaa92f13dae75fa0bb5365e6b9bb55278230558000076a90f00a4b9dca82ed52179ae74176b1584a46005ce82ed6712d6e74194bb5525e6005ce765e230c16e74d54a10bc106b9ab552842f041ae744a0bb552786a6d0552842f001af573a0bf5525e6b9d0630ed2f119ae75a9dbb53c5e6005ce83152f1194017376aa4bc0e5b9d0578b05497980173a0b9cbc415b9d05daa92f0e5ae73d76aa5385e6b9bf552783684180173a0b0952845b9d35529e4217980173a0bb552385b9d0548842f12dae74176a98bc496b9dae82ed61291ae74176a90bc466b9d05529e2f0adae744a0bb4bc466005cdda78208416e74d76aa5445e6b9d35daa42f041ae746a0b9d525e6a6d05daa42f001ae72076aa4bc106b9dae9aed52179ae74176b09489e6a0c81daa92f001ae71a549788c106b9bb578a92f041ae6c5582a4bc106a0c69525e23001a82ed5e2a4bc006a0b1560a92f001ae6ed2f11820076b9d057ea92f0c1ae75fa0a90bc306005ce82ed612916e74d76a913c5e6b9d06351454979ae74da0b9cbc466bbd7682ed52179800a94217820005b9d61daa92f041ae7418d450f0466b9d0552842f12dab14176aa4bc006b9daeb0ed54979a76ed549788c006bcceddaa94f17980173a0c30bc465b9d7d529e3e179ae72776aa4bc106b9d2682ed2f1199dac55497820006b9bb55aa92f041ae75876aa53c5e6b9bb5525e23029a82ee769788c006b9d3682a92f099ae74176b09529e6b9cedda842f119ae746769788c106a3505da5e2300180173a0bb584a95b9d05daa42f12dae74176a90bc376005ce8312549796ef73a0aa4bc1e6b9d3282ed5497980173739788c105b9d3682a44217980141739788c00500509da5e230016e7415e2a5085e676aa53c5e08001ae7419d9788c306b9d4282ed2f119ae766a0bb5525e6b9d05dac553979ae75fa0bb59ca46003b5525e080016e75f9dbb5365e6a0bb9525e23001ae74176aa4bc4b6003b4f046080016e758a0aa5085e6b9ced52842f119ae74176aa5385e6b9d05cea92f0f9ae73b94bb5525e6b9d0640ed52179ae7449dbb552786b9b1552842f041a82ed67a90f0776b9d0634a42f119ae74176af1485e6b9d05daa92f065ae74162ac1485e6a0b1552842f001ae741769e082106b9bb5489b3c041ae7415faa4f85e6b9d7682ed61291aed73769788c106b9d1a82842f119ae74191bb5525e6b9d19da78389198017352210bc105005ce825e230796e74176b31487860050548842f0016e74176a9d3c5e6b9d05faa93c1b5ae748a0b9d525e6b9d6282ed52179ae7418d1e0de466b9ceddaa42f119ae74173aa5365e6b9d0672ed61291ae7449dbb4bc466b9cf9daa92f049a82a94217820006b9dca76ed549799daa93c1c420006a0bb5489b3c1ddae74176b2d52786b9bb58aa42f041a82ed62a90bc006b9d05da7a3c119ae74176af9529e6b9d05daa62f119ae6ed2f1187c106b9aa53c842f041ae74176aa5305e6b9d05dac260a91a82ed2f1187c006a0aa53c842f001ae741769788c076b9dadda5e230f99daa94f1e0e2006b9d8e82ed52179ae74176aa4bc036005ce82ed5f2a5682ed549e0ec006b9d05cec52f119801739eb4d525e5b9d05dacc549e1ae758a0bb5525e6
  | 6, 1 => 0xb9d05da9e2f119ae73b76b44bc466a0bb5529f2f001aed73a0b54bc466b9d7ddaa44d9e1ae74154a10ce5e6005ce82842f12d6e74176aa4f05b6b9d067aed2f119ae7417eaa4f0466005ce83182f1194013b769788c005b9d2282db54979ae6a94217820006005cdda5e230296e75fa0a78bc306b9d05dac52f12dae7416ab15485e6b9bb5529e31179ae75f54a10bc106b9d365aed54979abf4154a10bc006b9d0676ed2f105ae7416a9788c3e6b9d05daa433979ae73b76aa4bc3e6bd5ce82a92f099ae743a0bb5525e6b9d05daa43c1a9ae72576a90bc106b9d05daa92f055ae6ed5faa4bc10676aa4f06d08001a832576a90bc006b9d0e82ed3c119ae741769e08c156a0bb57ea92f001ae75f76aa5445e6b9d7ddaa42f041ae73b68aa4bc466afd05daa42f001ae74161291085e6b9d3676d554979ae76bafbb5485e6b9d1a82ed2f0f9ae74173aa5425e6b9d05da9e2f12dae7416aa913c5e6005ce831a521e1400fd549e020005b9d7e82a92f0a9ae764a0b9d525e6b9ceddaa94d979a82ed549e0d6006b9ccddaa42f041ae75f76a913c5e6b9cedda9b3c119a833376a90bc006bbdce831a54979ae74190bb5525e6b9d0634a93c04180141771788c005b9d7e82e72f11980173a0bb4bc4b5a0aa952842f001ae74154a10c45e6b9d2282dd54979801739da10bc465b9d35daa92f13dae74176a90f0506b9bb552782f841ae758a0b8d525e6bbdce82d52f119abf4176aa4bc006b9ceddac52f119ae75fa0aa4bc266b9d0584a942179ae7418d1788c106bbd0552a44117980173a0bb4bc455b9dae831a2f119afd7354a10bc106b9d0662ed53179ae74176af5525e6b9d0658ed54979ae75da0bb4bc466b9bb4f07723041ae75f9ebb5525e6b9ced52842f055a82ed2f9788c006b9d06349e2f119aa74176a90f0776b9cedda5e23041ae741769e0e24b6b9d057ea942179a833b769788c006b9dae76ed2f119ae75fa0a91085e6005ce831a2f1196ef41983b5485e6b9cf666ed54979a832676aa4bc006b9d6282ed4f179ae741769788c0a6b9d05da5e23005ae73b76a78bc466bf5064aed52179ae74154a98bc306b9d05daa94f979ae73b9d3b5525e6bbd05daa42f119ae74176b04bc466005ce76ed2f1196e74154aa1085e6b9bb5487836841ae741769e0c4466b9d05dabf52179ae74176b1552a66b9ceddaa92f009afd4199bb5485e6b9d05da662f119ae74160ab9525e6005ce825e208c16e75f76aa4f0156b9d05da78258e1801737ea90f0105b9d05daa43c1ad80177a0bb584a45b9d06347838919aef737eaa4bc106b9cd9daa92f041ae73b76aa4bc156b9d1a82a92f0c1ae7499dbb58aa96b9cb5daa92f041aef73a0bb578a96b9cedda7823055a832d76aa4bc006b9d0634a933979adf4176aa4bc006b9d0676842f119ae73b76aa4f0056b9cedda7838919ae75fa0bb5485e6b9cedaac554979ae74176aa5465e6bbdcd525e18041ae74d9db45525e6b9d05ce5e23105ae765a6bb5525e6b9d36825e230c180173a0bd1525e5b9d05aa672f119801417eaa4f0005bf50676ed2f119aef4176a90bc4b6b9ceddaa933979ae75a9dbb4bc466b9d05daa93c02180173a0bb8bc465005cddaa92f0316e74176aa4f05c6bbdcddac554841ae74176b0976a46b9bb5525e20841ae745a0bb4bc466a0bb5525e20801ae741983b584a469dc95daa92f00180173a0b554c5e5005cdfa5e230416e741549788c2b6b9da282ed2f119ae741893b4bc466afceddaa92f001ae74176a9096386b9c95daa92f029801739dc6952785b9da67aed54979ae74176b0948466b9c89daa92f041ae6ed549789e106a0c89daa92f001a82ed549789e006b9bb4f04f23041a773376aa4bc006bbd05daa92f12daef416aaa5485e6b9d05aac154979ae74176a84bc466005ccbc46180416e7417697cbc46600504bc46180016e73376aa4bc0a6b9d0676ed2f119801739dc68bc465005cd52962f041401739f3b4bc46576aa548783b841ae74176aa496386b9d05dac254919ae741549787c306bbdce82c554a11ae74196bb5485e6a0c95dca92f001ae7419c3b5525e6b9dbe82ed5217980000b9aa52c5e4afd05dca92f001ae73c76aa4bc466005ce8302549796e75f9daa5085e6b9d7e82ed3c12dae7418c3b4bc416b9d05dac25212d80173a0bf548785b9d2282a92f0c1af573a0b54bc466a0ccddca92f001ae74154a6cbc30676aa4bc4608001ae74154a10bc4f6bbdce82fd54979aef58a0bb5525e6b9d0552a641979af54154a91045e6b9d05daa42f105ae73b92bb5485e6b9ceddabf54979ae759a0bb5525e6005cddaa92f0496e75f9dbb5485e6b9bb5085e23041ac14176aa4bc006a0bb5085e23001ae768afbb5525e6b9bb5527836829ae73b68b15525e6b9d05fa5e23041ae741629788c306005dddaa42f0416e7418d2a4bc006b9d0644ed52179ae75fa0bb54c5e6b9d05daa42f13dae73b76aa4f0086b9d05dace5226dae73b99bb5485e6b9d06771a549e1ae73b769788c3d6b9d05aaa950979ae7416a9788c006b9d05daa72f119ae74199bb54c5e6b9d7e82d52f119ae7689dbb4bc466
  | 6, 2 => 0x5ce830c549796e74d7ebb5525e6005ce825e230ad401737c2a4f0105b9d0660ed2f119ae6ed549e08c0a6b9d0635142f119ae7417eaa4f0776ac505daa93c1dda8d4176aa4bc006005de82ed2f12d40177a0b55485e5a0bb5487825905a8d41769e08c006b9d0634ed52179ae6e754a78bc106b9d05da7838119ae73b54a91085e6b9cee5ced5497980173a0bc5525e5a0b9d529e2f001800ed549e02a0a5b9d066eed54979a84ed54a78bc006b9d35da5e23041ae74195bb5525e6b9bb55a5e23041ae74162aa4bc1e6a6d05da5e23001ae74154a84bc306b9bb5487836041ae76ba6bb4bc466b9d0648ed54979ae764a0aa4bc306b9d0552a642179800ed521e0ee105b9d05daaa4f17980173a0bb496385b9d04bc4618001ae75f9db45525e6b9d96beed54979ae75fa09788c306b9d0552842f01d9daa94f1e020006005ce82ed611196e74d76a78bc466005ce7ca92f0c140173a0c48bc465005ce82842f105401739e3b4bc465b9d367eed54979ae74176af9529b6b9d2676a942179ae7418d2a5485e6b9bb5527836041ae74154a78bc1e6b9d7e76e35497980173a0aa4bc2d5003b4bc46080016e746a0aa5085e6a150552842f001ae741993b5525e6b9d05cec55217980173a0b095ea45bd52282ed54979ae7417697896466b9d05aaa42f119ae74da0a91045e6005ce82a6419796e74176b0948386b9d05ce5e230f9ae74d76aa4bc156b9d1276ed54979aef7354a10bc106b9d1276ed3c119ae7417697882106b9d3682842f119ae74b9f3b5525e6b9dae82ed2f105ae74176aa4f4786005ce84a94217940173a0bb5844b5005ce82d5612916e6ed549787c106a0bb5525e1f001ae746a0bb5485e6b9daddaa92f0f9ae74176a78bc416b9d3676e754979ae74176aa4f0036b9d05daa92f131ae74176a90f03f6005ce83182f1056e75f9dbb53c5e6b9d05cea44f179ae74276b15525e6bf5ce825e230c180173a0bb4bc415b9d05daa92f019ae746a0b68bc466a6d05aaa92f001ae74876aa4bc106bbd7e82ed52179ae741903b4bc466a4505daa92f001ae76ba43b5525e6b9d05dabc2f119ae6ed54a6cbc106a0bb5529b2f00180173a0be152785b9bb5489e3c041af54154a90bc306b9d35aaa94f179aef4199bb5485e6b9d21daa94f17980173421788c105a0bb548783b84180141421788c005b9d6282ed2f119ae73b769e0e0466b9d05cea92f011ae7419f2a4bc306b9d09daa94f179ae74176aa4bc3b6b9bb558a43c041ae6ed629788c106a0bb5489e3c1ddaef73a0aa4bc266a0bb58a5e23001ae7412f11882306b9d05da7838905ae7415226d085e6b9bb5489b3c1c5ae7419e3b4bc466b9d05daa93c195ae7416aaa4bc376b9cee34ed5497980173a0c1d525e5a0bb4bc4608001ae76b769788c106005ce83073c1196e741769e4f0466b5d05da5e23001ae7417698cbc466b9cfddac554979ae748a0aa5085e6b9ceddad52f119ae74176994bc466005ce82ed2f1256e6ed4f1788c106a0bb53c5e23001ae74154a6d085e6b9d05daa42f0f9ae76da0bb5525e6b9bf55278230418017354a10bc155b9d7e82a92f0adae73a76aa4bc106005cdda5e2304140173a0aa4bc1b5b9d0a82a942179a833a76aa4bc00600505da5e230016e74192bb584a46005ce825e230996e6ed2f11820096b9d058aa441179afd4176aa5365e6b9d7e82ed61291ae6ed62aa4bc156b9d3682ed2f12dae74da0b55485e6b9dba76ed54979a82ed5497804006b9d2282ed52179ae767a0bb5525e6005ce831a2f1056e74176a91365e6005ce7aed2f1196e73f76aa53c5e6b9d0666ed61291ae758a0b55525e6b9cedcec554979ae73b6aaa4bc466005ce76ed2f1056e741421788c106b9bb4f07123041ae7417399cbc466b9d1a831a54979ae74152279045e6b9d7e82ed612a5ae6ed672a548106a0bb4f07123001ae6d562aa4bc106005ce82ed2f111682d562aa4bc006b9bb5529e2f055ae75d76a913c786b9d05da662f105abb4176a90f0776b9d05daa94d979ae7414f210bc466b9d1a82d52f119ae6ed4f1e0e2466b9bb552672f041ae74199bb584a96005cddaa92f0556e74176a6cf0466a0bb552672f001ae74da0c68bc466b9aa508622f041801417697896005b9d1a76ed5497980173a0c51525e5005cdda78230556e74176aa4bc186b9d1a76ed3c11980173a0c50f0465b9d05daa22f119ae74176a91325e692bb5525e08001ae73b73aa53c5e6afbb5525e08001ae74d9dbb4bc466b5d7ddaa92f001ae74176ab148786b9d05cec154979801738d2a4f0105a0b55529e2f001801418d2a4f0005bd5cd52842f041ae74176a68bc46699bb5525e08001abeed54a78bc006b9d0674ed52179ae74da0b74bc466bedce831a2f119ae74154a10bc156b9d05da783911980173afaa4bc265b9d05da5e23041ae74176aa5325e6b9d05daa42f009801738d1788c105b9d1682ed2f105ae74176aa4f0696bb5ce831a54979801418d1788c005b9bb4bc4608029801739eb55525e5b9d05da5e23011ae73b54a6d085e6b9d05da9b3c12dae6ed64aa4f0776003b556a93c0416e75fa0bb54e5e6
  | 6, 3 => 0xb9d05da622f119ae6fd62aa4bc106b9d7682ed3c12dae75fa0a91045e6b9c95daa92f055ae74154a85085e6003b552a43c0296e74d54a78f85e6b9d0552842f979ae75f76aa4bc156b9d6282a92f0c1ae74176b39524b6b9d05085e23001ae6ed549789e3e6b9ced525e230c1ae74176b08bc466005ce7ca9421796e7418aaa4bc466b9b15525e18041ae741772a53c5e6b9d05cea92f105ae73376aa4bc156a0b15525e18001afd73769788c106b9d05aaa933979ae74176a90f0756b9d6a76ed54979ae75f9db9d525e6b9d05daa450979ae74176a90bc166b9cedda5e23055ae746a09788c306b9ceddaa93c19dae764a0bb5485e6b9bb4f06d23041ae7418d19cbc466b9d05dabf2f119a82ed3c1b48c006005d682ed2f1196f4ed54a90bc106afd05aaa92f001ae74173aa4bc4f6005cdfaa92f041401737e9e08c105b9d05da7835919ae73e76aa4bc106b9d7daaa94f179ae73b7699cbc466b9d05dac254a91ae76b9f3b5525e6b9aa53c5e18041ae6ed739788c106b9ca9daa92f041a82a94f17860006a0bb5ce5e23001a832a76aa4bc006b9d05daa82f119ae6ed2f11882106a0bb5527827801a82ed2f11882006b9cf9daa94f179ae741862a4bc466b9d05da782f919801739dc69525e5005ce771a3c119401739f351525e5b9bb4bc4f23041ae761a0bb5525e6bf5ce82842f119801739eaa4bc305005ce76d52f1196e6ed2f11878106b9ceddac154979ae6ed549e0da156a0bb4bc461e001aed73a09788c306005cddace520416e6e7549788c106a0b9d525e23001ae770a0bb5525e6a13b5525e23001ae74162a90bc306b9d4682ed549e1ae7419f2a5085e6b9d04bc461f0c1ae7417eb15525e676aa4f04608001ae74192bb4bc4b6005ce831c521e169b4176aa8bc006b9d05aabf54979ae75fa0bb4bc4b6b9d7e82d552179ae74176990bc466b9d3676a92f0c1ae74199bb4bc4b6b9bb5527837041ae74152278bc306b9d0654ed52179ae6a952210bc106b9d05525e23079ae72e76aa4bc106a0aa548842f001ae74176a90f04f6a0cb9daa92f001a82a94f1f0bc006b9ceddaa92f0f58017354a28f0105b9d065aed2f119af973a0c68bc466b9dbe82ed2f119aef73a09788c306b9d0634a93c1dd80173a0bf5525e5b9d064b1a2f119ae7418d1788c006005ce82fd3c1196e7419dc69525e6b9d05525e18011ae7419dc68f0466b9bb556a93c041ae73b76aa5425e6b9ceddaa92f059aef73a0bb58a466b9d067aa92f0c1ae7649dbb5525e6b9d0676d52f119ae74176b0952a66b9cee4aed2f119ae75f9dbb4bc466b9d05cea42f119ae74176b3948106b9d060eed2f119ae7416eaa5425e6afd05c6a92f001ae7418d1788c1e6b9d0644ed2f119ae741769789e466b9cee66ed2f119ae6ed54a90bc106b9d05dace52279af34176aa5365e6a0bb552a43c17dae6ed521e08c106005ce82e7612916e741769e0da4b6005ce76d12f1196e74176b01525e6b9d0650ed2f119aef7376aa4c4106b9d05dac354979aef4176a91365e6bf50552a442179afd41973b5525e6a0cd1daa92f001ae74276aa4bc466b9d4676ed549e1ae74d73aa4bc106a0bb548783b9198014155210bc005a6d05cea92f001a9b4276aa4bc006b9d05489e3e179abf4176a78bc006b9d060ea92f119ae74d73aa53c5e6bf5ce831a2f119ae74da0bb5545e6b9d05daa94e979a82ed62aa8bc006b9d7e5aed549799daad549e020006005de82a4411796e6fd549e0ee106b9d25daa94f179ae73b62aa4bc306b9d2a82ed54979ae6ed521e096106b9d04ce5e230c1aef73a0b558aa96b9d05aaa92f105ae74da0aa4bc1e6b9cedda7836919ae73b76aa4f0746b9d0628ed2f11980173a0aa514785b9d7e76d554979ae74173aa4bc376b9d05daa93c139a82ed55278bc006b9aa5085e0801da82ed521e0ee4b6b9d7e82e352179ae747a0bb4f04b6005ce82a62f0c16e71a76aa4bc106005ce82a8421796e7418d41cbc466a0c69daa92f001ae73f76aa4bc466b9ced529e2f0c1ae73b76b9cbc466b9cee54ed54979ae6ed549e096106b9d7e829e42179ae75f76aa4bc4f6b9cedda5e23105ae75da0bb59ca46b9d05dac25226daef4154a90bc306b9d0582a92f0c1ae6ed6a9788c106b9d2682a942179ae74176b15505e6a0bb5aa5e23001ae74154a85025e6b9d0676d12f119ae765a0bb4bc466b9d3682ed2f10580173a0c55525e5b9d35daa44d979ae74152208bc466ba5cdda5e23041a82ed549e0ee4b6b9d06511a2f119ae74da0b9d485e6bbd05dac554a91ae6ed549788c156a0bb4bc4b23001ae7418a2a4bc466b9d05cebc54979ae75b9ebb5525e6b9cedda5e230f1ae744a0bb5525e6b9d1282ed3c11980173a0b0948825b9d7682ed672a5ae6ed54a98bc106b9bb55aa43c041ae758a0b9d525e60050952842f0016e7719dbb5525e6b9cedcea92f119ae74176aa13c5e6b9d35daa94d979ae758a0b85525e6b9b9d8aa92f04180173a0aa9085e5b9b55525e23041a82e762aa4bc006a0b55525e23001801737697882105a13b58aa92f001af573a09788c30600505da5e208016e746a0b9cbc466
  | 6, 4 => 0x5ce82a92f0a96ef73769788c106b9d3682a92f0a5ae74176aa4f2786b9d35baa94f179a82ed3c11820006005fa82a4421796e74176aa4c65e6b9d058aa442179ae74176a99385e6005ce84ed2f1196e74176aa4ca5e6a0bb5525e02001ae6ed54a78bc106b9d063eed54979ae6ed2f11860106a0bb5529e2f001ae6ed4f1e08c106a0bb4bc4618001ae74173aa4bc026b9cf5daa92f041a82ed4f1e08c006bf505dac552179ae7417699cbc416b9dae7aed54979ae73b8d3b4bc466b9ceddaa92f0dd80173a0c1cbc465b9bb5529e2f011ae741772a4bc466b9d0548842f041ae6ed521e0e2106b9d064aed54179ae73d76aa53c5e6a6d05dca92f001ae75d76a9136786b9daa7ced54979ae7416aaa54c5e6b9d3676a942179ae6fd549788c106b9d05da7836119ae74152279085e6b9bb5489e3c1c5ae74176a90f0766b9d0666ed54179ae6ed642a4bc106b9d05da78258fd80173a0b54bc415bf505daa44f179ae6ed2f11820026b9aa4bc4618041ae74173aa4ce5e6a0aa4bc4618001aef73a0a10bc466b9d3676ed52179ae73b903b5525e6b9d75daa94d9e1ae6a942178200a6b9cee34a92f119ae73b76af1525e6b9ced8ab054979ae768a6bb5525e6b9d05daba54979ae74154a10bc046bd5ce82a92f079ae74176a91345e6b9d7dcea92f041a852576aa4bc006b9d3682dd52179ae74da0c69525e6005ce7eed2f1196bf4173aa4bc006b9bb5527833841ae7419eaa5085e6005cdda78258416bf4276aa4bc006a0bb55278338018013b54a10bc005b9d6276ed5497980173a0c5152785b9d05daa42f04180177a0a90bc305b9d064aed55179ae746a0c68bc466bbdcdaaa92f041ae75d76a913c5e6b9d7dcea94f179ae74da0b54bc466005cd52842f0296e748a0bb4bc466b9d05da783612da853376aa4bc0069dbb58aa92f001ae74176a90bc046b9d05da9b2f11980141769e0ee4b5b9bb4ce5e23041ae74176a913c5e6005de82ed62a9140173769788c155a0bb4ce5e230018014176a90bc415b9d1a76ed2f11980173a0c50bc465b9d05faa9521e1ae6ed62aa4bc0a6b9d0a82ed2f119ae74160ac1525e6005ce82a9439796e7417ebb4bc466005cddaa62f0416e75fa0aa4bc1e6005ce34a92f0416e75d76aa53c5e60050634a92f001401739db9cbc465005ce347823041401418d1e08c005b9cee3eed54979a76ed54a78bc006005cdaa5e230416e75a76aa4f015600505aa5e230016eeed54a90bc106b9d7682a442179ae6ed60aa4bc106b9d058aa92f09180173a0c61525e5a0bb582a92f001ae6ed54a78bc0a6b9bb552780a815a82ed549e0c4006bb5ce831a2f119ae741521788c306005cddaa92f0296e74da0bb9525e6a0bb98aa92f001ae74192bb4bc416005cdda78230296e73b62aa5085e6b9db282ed2f119ae75f76a91365e6b9d05faa92f119ae74173afd525e6b9bb4c45e23041ae7414219cbc466b9d7a82ed53179ae75fa0b9d485e6b9cf5daa92f04d80173a0aa4bc295b9d05daa43c19d801739da91085e5005ce82c2520c16e75da0aa5085e6005cddaa92f04d682a94217cbc006b9d067eed2f119af54176b0952a46b9ced52842f041ae741769e096106b9d7e82ed2f13da833b54a10bc006005ce82a6421796e748a0b55525e6b9ceddac55217980173a0aa4bc245b9d35525e18041ae74176a90f0386a0bb9529e2f001ae73b76ae9525e6b9d0552842f029a9b415497860006bd5cdda5e2304180173a6bf5525e5b9cedda5e230f9ae73b54a79085e6b9d05da9e3c12dae75f76aa5365e600505da78259056e73b76aa4f0766b9d0a4aed54979ae75da0bb5485e6b9d367ced54979ae743a0bb4bc466bbd0552a442179ae74160aa5085e6b9d05da5e23055aef41973b5525e6b9d05daa92f05dae74d54a78bc306b9d3654ed54979abf4176a90f0776b9d7dfaed54979ae74176b3948466005ce831a521796e7419cbb5485e6b9d05aac52f119afd4176b05525e6b9d0a66ed54979ae74176a98bc106b9cedda9b2f119ae73b76a913c5e6b9d0634a92f041ae76ba0bb54c5e6be5cdda5e23041aef73a0c68bc466b9d0676e72f119ae7418d1e08c106b9ceddaa94d179ae74d9db75525e6b9bb552a12f041ae6ed549782c106a7505daa92f001a82ed54a84bc006a0bb5525e0b001ae74176a90f0626b9d05daa64f179ae7416a9788c106b9c95da5e23041ae7418d2a53c5e6b2505daa92f001ae74176aa4f0606b9bb4bc4608001a8325769788c006b9d05525e1b8c1ae73b76aa4bc106b9d7dda5e23041ae73b769e08c106afd05da5e23001ae76bafbb4bc466005ce831a549796e7416aa78bc466b9ceddaa92f011ae73b76aa53c5e6b9ccdda5e23041ae73b769788c306bf50676a942179a8333769788c006b9cedda9e3c119ae75a9daa5085e6b9db2831a2f119ae74176aa4bc506b9d05dace5212dae7419da91085e6b9d7e7eed54979ae74176aa4bc136b9d05dcc554979ae74176b29489b6b9bb552780a821ae74da0a90bc306bd5cdaaa92f041ae7415e2a4bc306b9d0584a952211ae74176aa548386b9d0634a93c1c5a82ed551788c006
  | 6, 5 => 0x2e74176b11525e6a0c95daaa2f00180173a0bb584a65b9ceddaa92f119abf4176aa8bc006b9d2676ed2f119a9b3b76aa4bc006bbdce82c5548c1ae741773b4bc466b9bb5489e2f041ae7415497882306b9d058aa92f099a82ed52278bc006005ce7aa9421796e741739788c106b9bf552a43c041ae6ed54a68bc106a0bb58ca92f001a833376aa8bc006b9d7e76a92f0c1aef4176b0952a46b9d05dac260aa5a82ed54a68bc006b9d1a82ed2f119a8541769788c006005cddaa42f0416ed73a0a10bc46600505daa43c17d69b416eaa4bc006b9bf5da5e230418014154a1cbc005b9d05ce9e2f11980173a0bb4bc435a0bb5525e08001ae741549789e306
  | 7, 0 => 0x2e7418d1e08ca00b9ceddaa94f17980000b9d05aa5e232802ef4176aa5485e6005ce82ed60aa4bcc00005ce76ed5497940173a0bb5527831300001739dbb4f0465005ce76ed549e02ac00b9d0676a942179801739dbb5527838b002e75fa0bb548786005ce9b415497860c00bd5ce82ed2f119aef73afd05daa92f3dce833b76b15525e7b9d05daa9521788cf77b9d0666ed54979ee74176aa4f077083802f973a0bb4bc466b9d05daa94f1e0eef73a0ceddaa94f179c0173a0bb552a12f3002e74176aa4bc166005cec94176aa4bcc00b9d064aed2f11980173a0bb4bc46003002e7419dbb5525e6005cebf41769788cc00b9d0676ed3c11980000b9cf9daa92f2802e74199bb4bc466005eae7416aaa4bcd73a0c69daa92f119c0173a0b15525e183002fd73a0bb4bc466005ce82ed3c1b48cc00b9d7e82d554979ae74da0bb552a42f3802f54176aa5485e6005cebf3b76aa4f0c00b9d067ced5497980173a0aa53c5e183002e741953b5525e6005ce82ed549e09ec00b9d05da5e23105ae746a0bb5525e233deae74192bb5525e700002e74176b3948a00b9d05cea92f1198017376aa4f04608300282ed549e08c006be5cebf4176aa4bcf73a0c95daa92f001ee75fa0c95daa92f3dce82ed54a9136787b9d7e82ed5497800f76b9d05daa92f119c0173a0aa548842f3002e741973b5525e6005ce82a94f1f0bcd73a0ccddaa92f001ee74176b1552a42f3dce82ed66aa4f0717b9d4e82ed549e0eee00b9d7e82e354979ae74176aa5489e2f3802e74176aa5485e6bf5ce832576aa4bce00b9d05daa43c119aef73a0bb5525e233dce82ed549e08c107bf5ce833376aa4bce00b9d3682e75497980173afd05da9e2f35ce82ed54a90f0717005cddaad549e020c00b9d05daa43c12dae74192c89daa92f3802e7418d3b5525e600001daa93c04000a00b9d05daa93c12dae74da4505daa92f3dce82ed5499cbc467005ce82ed54a98bcc00b9d05cec55497980173a0b55525e2330000173a0bb4bc415005ceb14176aa4f0c00b9ceddaa93c11980173a3505daa92f3002e746a0bb4f046600002e6ed521e020a00b9d05cea94f17980177b9bb5525e08300282ed549e020006005ce9b41769788cc00b9d05daa43c1b180000a0bb548783ba802e6ed54a78f010600505daa94f1e000c00b9d05daa93c1b180000b9bb4bc460828000141769788c005be5ce82ed549788ce00bbdce82a942179ae74192bb5525e233dce82ed549788c007bcdce82ed54a78bcf73a0ceddaa93c119c0173a0bb5525e1f3002e74176a90f0106b9d05daa94f26cbce00b9d3682d55497980173a4505daa92f35dee74176aa4bc107005ce82ed54a6cbcd77b9dae82ed54979c0173a0bb5489e3c30000173a0a10bc465bbdce82ed54a78bce00b9d05dac52f119afd73a0bb5525e233802e741769788c106bd5ce9b4176aa4bce00b9dae82ed2f11980000b9bb55278052802e74176a78bc466b9d064b2076aa4bce00b9d0674ed5497980000b9d05da5e232df2e74da0bb5525e7005ce82ed5497804d73afd6282ed54979c017ab9bb5525e0835ce9b4176aa4bc007005cebb4176a90f0c00b9d05da7838919ae74da0ccddaa92f3802e74176b3952a46005ce82d562aa4bcc00b9d05daa9339798017392bb5525e083002832576aa4bc006005cebeed5497820c00b9ceddaa93c0418015fa0bb5525e003002e76bafbb5525e6005ce82d554a78bcc00005ce831a549e14017399bb5525e083002f573a0aa5085e6005cebeed54a78bcc00a0ccddaa92f001801739dbb5529e3c30000173a0c68bc465b9d05dacf549e0eee00005ce76ed2f1196f573a0bb5525e083deae76ba0bb5525e7005ce82a94217800d7cb9d05dac554979c0173afd0552842f35eae74176aa53c5e7b9d05dac55497800f73a0bb57ea94f179c0173ad4eddaa93c35ce832576aa5345e7005cddaa93c1b420c00b9d064aed5217980173a0bb57ea92f300282ed549e0da006005cebf4176a90bcd73a0c95daa92f041ef973a0bb5529e2f380001737eaa4f0105005ce82ed549e0d6c00b9d0666ed52179ae74192bb5529e2f3dce82ed54a78bc007b9d0666ed5497820f73afd05daa94f179c0173a0bb552782fb002e75fa0bb5525e6b9d0666ed54a78bce00bf5ce82a94217980173a0bb4f0772335ce82ed54a90f04b7005ce833b769788cd7eb9d05dac554979c0173a0bb5487836b5ceb5419dbb552787b9d05daa93c1b420f7eb9d05daa94f179ee74196bb5529e2f3dce82ed54a78f06d7005ce832d76aa4bcc00b9dbe82ed5497980177b9d05525e1830000173a0bf552785005dee74176b1552c00b9d05daa92f105801739dc95daa92f3002e75f9dbb5525e6b9d05daa94f1789ee00b9d0644ed5497980173a0bb5525e27b002e73b99bb5525e6005cddaa9521e020c00005ce825e230c16e74da0bb5525e233dce82ed54a90f06c700505daa9521e0eec00b9bb5525e230418014176aa4bc46003002e73b76aa4f06d6b9d7e82ed549e0eef73a0cee4aed54979ee75fa0ceddaa92f38000177a0bb5485e5b9d06773376aa4bcf73a0bb552a43c041ee74176aa5489e3c3802e74154a10bc466005ce82ed521788cc00bd5ce82a92f0c180173b9505daa92f35ce82ed549788c107b9dae82ed549788cf73a0ceddaa93c1b5ee74176aa53c5e233802e74176aa4f0706005ce82ed549788cc00b9d35daa92f0418014da0bb5525e003002e76ba6bb5525e6005cebf415497860c00b9d35daa94f179ae74199ca9daa92f3dcebb4176aa548787b9d4a82ed549e0daf73a0bb5527838919c0173a0c69da5e2335ce82ed62af1525e7005ce82ed549786ec00b9d3682a94217980000b9d05da7820a802e74da0bb5485e6005ce832076aa4bcc00b9d0634a92f11980173a0bb578a92f3002e74162ac1525e600002e6a94217820b73a0cce5ced54979c0000a0aa5085e002802e758a0bb5525e6
  | 7, 1 => 0x2e73b76aa4f0706005ce76ed549788cd73a6d05daa94f179c017376b15525e08300282ed62aa4bc006005ce8d41769788cd73a0c95daa952179c0000b9d05ce5e232dcebf4176aa5485e7005cddaa94f17820c00a0bb5529e2f00180000b9bb5525e082dce833376aa5485e70000282ed5497800a00005cdda782304140000a0bb4f046002802e74162aa5085e600002e73d76aa4bca00b9d05daa44d9e180176b9d05da5e2330000173a0a91085e5005ce82a94217820d73a0bb552783b919c017376aa4f07108300282ed549e0e2006005ce82ed62a90bcd73a0ceddaa92f119ee74176b15525e083802e741769788c3e6005ce82a94f210bcc00b9bb5529e3c1c5ae76ba0bb58aa92f3802e74176aa536786005ce82ed549e0ecc00005cddaa93c0556e74176b15529e2f3dce82ed54a90f06d7005ce9b3b76aa4bcc00b9d05daa44f17980173a0bb5529a2f35ce82ed54a78bc107005ce9b416eaa4bcc00005ce82ed521796e76ba0bb5529e2f3802e74176aa4bc106005dee741769788cc00b9d05da782304180173a0bb5525e023002e74176aa53c5e6005ce82ed4f1e08cc00b9d067aed5497980173a0bb5487838b002e74176aa4f0156005ce82a92f11860d73a6d05daa950979ee74da0ceddaa92f3802e73b76aa536786005cebf4173aa4bcc00b9d05daa93c19d80000b9ced52842f28000173a0bb4f04b5005dee7416aaa4bcd73a0bb58ac154979c01739dbb58aa92f3002bf4176aa4f0006005ce82ed339788cc00b9bb552783b84180000b9d05daa62f28000173a0c69525e5
  | 8, 0 => 0xb9d3682ed5497980173a0aa5085e5b9d05dac554979ae74176aa53c5e6005ce82ed5497940173a0bb4f0465b9d05daa93c1c5ae75fa0bb552786b9d05daa93c1ddae74176aa4f0466005cddaa93c0414014176aa4f0005005ce82ed521e16ef73a0bb5525e6b9d05daa93c041ae74176aa53c786005ce82ed2f119401739dbb552785bd5ce82ed54979ae74192bb5525e6b9d7e82ed54979ae7419dbb552786b9d0666ed54979ae74176aa4f06d6b9d05daa9521e1ae74176aa4bc466
  | 9, 0 => 0x173a0bb552785
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0000000cccc0003000000030300000c0000000c000c003000000030000000c0000000000000023232323030303038c8c0c0c8c8c0c0e22222222222222288888888000000022222020222220208888808088880002222202020202020888808088888888a2220202222202028888000088880002222000000000000880888088808880a0202222202022228080808080808082020202000000000808000008080000202000000000000080000000800000013131313333333334c4c4c4c4c4c4c4d3131313111111114c4c4c4c000000013131111131311114c4c00004c4c00011113333111133334444cccc4444444511133330000000044444444cccccccd111111111111111444400004444444501030301010303040404040c0c0c0c03330333033303330ccc0ccc0ccc00003330333030303030ccc0ccc000000003330303033303030ccc0000cccccccc3330000033300000ccc00000c0c00003330000000000000c8c0c8c0c8c0c8c3033333333333330c0ccccc0c0ccccc3033333000000000c0cc0c00c0cc0c03032323030323230c0c0c0ccccccccc3030303303030300c0c0c0c8c8c8c8c3030303111111110c0c0c0c0c0ccccc3030303030303030c0c0c0c0c0c00003030303030003000c0c0c0c040404043030303000003030c0c0c0c000000003030000333333330c0c0000cccc00003030000030300000c0c0000000000003000300030003000808cccc0808cccc20222222222222208080808cccccccc2020202222222220808080808080808202020200000000040404044444444403333333333333300cccccc00cccccc03333330000000000cc00cccccccccc03300330033003300cc00cc00cc000003300330030003000cc00cc0044004403300330003000300cc00cc0000000003300300033003000cc004400cc004403300030033000300cc0000cccccccc03300000033000000cc00000000000003100310031003100c400c40044004403033330030333300c000cc00c000cc03000303333333300c000c000cc00cc03000300030003000c000c00040004003000300000000000c0000000c0000002233330022333300880088cccccccc003333300033333000c000ccccccccc0030003000300030000cccccccccccc0003333303033330000cccc8888cccc0003333030333330000cccc00cccccc0003333000033330000cccc0000cc000003333000030300000cccc0000c0000003333000011110000cccc00000c0c0003333000000000000cc000000cc000003030303030300000c0c00000c0c0000222233333333000088888888888800022220000222200000c0ccccccccc000030300000303000000cc000000cc000000033333333
  | 1 => 0xcc080808cc08080b300333333333333cc00cccccc00cccf300333333003300cc00ccccc000c0c3300333311001111cc00cccc0000cccf300333300000000cc00ccc0ccc0ccc3300333033003330cc00cc88cc88cc8b300332233003322cc00cc880000888b300332200000000cc00cc0ccc00cc0f300330300000303cc00cc0c00000003300330033333333cc00cc00cc00cc03300330033000000cc00cc00c000c003300330011001100cc00cc000c000c03300330000003300cc00cc0000000003300303033003030cc00c000cccccccf300300033333030cc00c000cc00c003300300030003000cc00c00000000003300111133001111cc004400cccccccf300110033331111cc004400cc004403300110011001100cc00440000000003300030033000300cc000c000c000c03300000033333333cc000000cccc0003300000033003300cc000000cc000003300000030000000cc00000044000003300000003000000cc00000000000003232333322222222c8c8c8c8c0c0c0c3232323222222222c8c8c0c0c8c8c0c3232303022220000c8c88888c0c00003232222222222222c8c80000c0c00003131333331313333c4c4cccc00000003131313133333333c4c4c4c4c4c4c4c7131313131310000c4c4c4c4c400c403131313111111111c4c4c4c400000003131310031313100c4c44444c4c44447131111111111111c4c4444400000003131000031310000c4c4000044440003131000000000000c444cccc44444447101310111111111c400ccccc400cccf100333311003333c400cccc44004403100333300000000c400c4c4c400c4c7100310033333333c400c400c4c4c4c7100310031003100c400c40044004403100310000000000c0c0ccccc0c0cccf030333300003333c0c0cccc00000003030303033333333c0c0c0c0c0c0c0c3030303030300000c0c0c0c0c000c003030303010101010c0c0c0c00000c0c3030303000000000c0c0c040c0c0c043030300030303000c0c04040c0c04043030101000000000c0c00000cccccccf030000030300000c0c00000c0000003030000010100000c0c0000000000003010301030103010c040c04000000003010000030100000c000cccccccccccf000333330003333c000ccccc000c447000333330003030c000ccccc000c003000333330000000c000cccc4000cccf000333310001111c000cccc0000cccf000333300001111c000cccc00000003000330030003300c000c888c000c88b000303030003030c000c0c000000003000302030003020c000c000cccccccf000300033003300c000c000c0c0c0c3000300030003000c000c00040004003000300000000000c0004000c0004003000000033333333
  | 2 => 0x3333333333330000cccccccccc0ccc0f333333333003300cccccccccc000003333333330303030ccccccccc0c00003333333330003000cccccccc44444447333333303030303cccccccc0c0c0003333333300003333cccccccc00000003333333033333330ccccccc0ccc0ccc3333333000000000cccccc44cccccc47333331133113311cccccc4400000003333330333333303cccccc00cccccc03333330033303300cccccc00cc44cc03333330033003300cccccc00c0c0c003333330011111100cccccc0000000003333313133333131ccccc4c4cccc4447333313131313131ccccc4c400000003333303033333333ccccc0c0ccccc0c3333303033331010ccccc0c0cccc0003333303033003000ccccc0c0c4c4c0c3333303030303030ccccc0c044444043333303000000000ccccc000cccccccf333300033333000ccccc000c000c003333300000000000cccc8888cccc0003333202033332020cccc808080808083333131333331313cccc4c4c00000003333111133333333cccc4444cccc4447333111133001100cccc4444c4c44447333111130301010cccc444444444447333111100000000cccc0c0ccccccccf333030333330303cccc0c0ccccc0003333030303030303cccc0c0c00000003333000033333333cccc0000cccc0003333000033030000cccc0000cc000003333000030300000cccc000044440003333000003030000cccc000000000003331333133313331ccc4ccc4cc44cc47331333100000000ccc40000ccc40003330333333303333ccc0cccc00000003330333033333333ccc0ccc0ccc0ccc3330333033300000ccc0ccc0cc40cc43330333033003300ccc0ccc044404443330333000000000ccc0cc00ccc0cc03330330000000000ccc04440ccc04443330000033300000ccc0000000000003313331333133313cc44cccccc44cccf311331133333333cc44cc44cc44cc47311331133110000cc44cc44c040c043311331100000000cc44c040cc44c043311000033110000cc44000000000003303333333033333cc0ccccc00000003303330333333333cc0ccc0ccc8ccc8f303330333033303cc0ccc0ccc0c0003303330333003300cc0ccc0c44444447303330311011101cc0ccc0c0c0c0c0f303330300000000cc0ccc00cccccc03303330033033300cc0ccc00cc00cc03303330003030000cc0ccc0000000003303303033033030cc0c4404cc0c4407303030333030303cc0c0c0ccc000003303030303030303cc0c0c0c00000003303000033330000cc0c0000cc0c0003303000033000000cc0c00000c0c0003303000000000000cc08cc08cc88cc8b302330233023302cc08cc080808080b302330200000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x84830f5108c3b900241a34868945290800000f4100c3b800041004020944210800080f41024bb000019004000144230000000f410043b000001004000144210000000b01004330000010000001042100b4e798bcac5657d3386e7b94928f1cd7b4e79c7c0cc69fc32c6e3f969acf184ffcefbcfcbededfdbbdee7fd6bacf9edf000008aca456521110444010008e1491cc8b2cfcbededb19b5ce74d6a8cf9e9984830cfcacd6db11344e749688cf1c9948082cecb6deda1995c4445228ce9699fcefbc7c1ece9fcbadee3fd6bacf9a4fb4e79c7c0cc69fc32c6e3f969acf184f84830c7c0cc69b01244e349688cf18090000082c0446120100440010008e1001b4ef9cfc2e4ed7c339ee3f9492cf1e47786cbcc0b2dadcda9da04f423a4486de48082cc0b2dad818958044422844869800000880a0525010100040000004049000000c4000c2980004000402084400080000080000421000000000000004000000000c40004290000000040000440000fffff77f5fadafefefffbffffffbfb6fb7f7d33f4d2527e76a7fbbbdd7bb79670310432f452522254255803945ba71210310432f452522254255803945ba71218793433f4d252325625fb0bdc5bb79218483033d0c052301205e3094818b39017b7cf383f33964fedbb1cb697730e7f603104383e13160345211c029453065b003104383e13160345211c029453065b0fffff7535ba9adeeefbbbfefff71eb6e03104303412120244211802945306120000003010001200000100000010021004b186383f339603cd391c0696530e7b04b18674353a9a82cc791846b6d70e328fdf7f03c9cb40fffae6e7bdffa9bd8ff8593403c8cb40b35264e709fc89b58b9b5f7d03c8c3407f72a6e7b9dd29b58f70110402c8434023502444019409a50b1b4e7903c0c840fc32c6e3b969a8b184ffcefb47c1e8c8fcbadee3fd6bacb9a4f8483003c0c840b01244e3096888b18098483003c0c040301204e3094808b18010000002c0404020100440010008a1001fce7b03c9c940fdbac6e7bd6ba8b98dffffff4feffbccfffffeffffffefbdefffffff0beff3c47fffbeffbfdf6bbdef7031040aee53442355245c03944ba54b1cf9b60beff3c433df3cff0fde4bbdeb1fcefb0bcbe1c47dbb9ee7bd4b28b9ed7fcefb47c1e8c8fcbadee3fd6bacb9a4f4808246c168c8a0985c4045228ca9209fcefb47c1e8c8fcbadee3fd6bacb9a4f0000002c0404020100440010008a1001fcefb03c1e0c07cba9ee3bd4b28b9a47b4e7903c0c0407c3286e3b94928b18478483003c0c040301204e3094808b18018040803c0c040681084c0a94028a18030000002c0404020100440010008a10013064902c040406c308640b10128a10470000002c0404020100440010008a1001fcefb47c1e8c8fcbadee3fd6bacb9a4f8483047c0c848b01244e349688cb18098483003c0c040301204e3094808b18010000002c0404020100440010008a10018040801c0804068008080a9402820802fffff0beff3c47fffbeffbfdf6bbdef7fcefb4fcbe9ccfdbbdee7fd6bacb9edffcefb47c1e8c8fcbadee3fd6bacb9a4ffcefb47c1e8c8fcbadee3fd6bacb9a4fb4e7903c0c0407c3286e3b94928b18470000002c0404020100440010008a100100000000000000000000000000000000fffff4f2ffb8cdffffefffeffe79deff7ffff0a2f7b84dffffe7fb6bfe39d6ff031040a2e53040355245c029443854b1fdfff4709eb88dffafee7fcffa59daff7db7702094b0097fa666714bf819d0fd0593402084b009352646700bc81950b94910602094b0083d8644404b6818d0b9011040208430003502444009401850b135b750208430017722667109d01950f5011040208430003502444009401850b14d93602094b0093da646704be819d0b90593402004a009252646300bc819502934a7102004800943246631029809104dfcefb4701e888dcbadee3fc6ba499a4f04830020048009012446300288091009000000200400000100440000000810014910600090b0083c8600404b6810c0b8011040008030003402004009401040b07b7cf082f3b84cfedfa1cb6b7e30c6fe7934700090b0087e8620414b7810c0fcfdfff4509ab88dfeafaa7fcffa51cafe7db7700090b0097ea622714bf811c0fc4910600090b0083c8600404b6810c0b8011040008030003402004009401040b0011040008030003402004009401040b0000000000080080004000002080000087ffff0a2f7b84dffffe7fb6bfe39d6fffcefb4709e988ddbadee7fc6ba499adf7ffff0a2f73845fffbe7fb69f639d6f7fcefb4701e888dcbadee3fc6ba499a4f34a71020040001432066310090091045fffff4d2fbb8cdfeffabffeffe71cefe7b7cf4c2f3b8ccfedfa1cf6b7e70c6fefffff4d2fbb8cdfeffabffeffe71cefefffff092fb3845fefbabfbedf631cef67ffff082f3b84dfeffa3fb6bfe31c6fe7b7cf082f33844fedba1cb697630c6f60358c082e33844b45b81ca29463046b24b186082f338403cd381c0696430c6b003184082e33840345381c029443046b003104082e13040345201c029443044b03374d082e13044f65a21cb29563044f603104082e13040345201c029443044b0024880826308448059818a20062006024b1864c2f3b8c83cd781c46b6c70c6b84b186082f338403cd381c0696430c6b0fcefb4d0ba98cddabdaa7fc6ba418edefcefb4d0ba98cddabdaa7fc6ba418ede786cb080b21844da99a04b40320086d6fcefb4501a888dcaadaa3fc6ba418a4e30649000000004c208200b0012000046793470009030007e822041497010c0f4fcefb4501a888dcaadaa3fc6ba418a4e
  | 1 => 0xb4e79f7d0c47b7c3287e3f9493cf3947ffffffdffbfffffeffbbfffffff7effefb7cffdffb7ff6fedbb9cffd77f6eff68358cfdfeb7ff6b45b99cebd47f66fb24b186fcff37ff23cd391c47965f6e7b003104b8fe17772345211c03945b665b07b7cfb8ff37f76fedbb1cb7977b6e7f603104b8fe17772345211c03945b665b0cb58efdffbfffebcdf99ceff6ff6efbacb58efdffb7ff6bcdb99cefd67f6efb2feefbfdffbdfffdafdbbfff6bfe7afdefa6cbfdffb5ff6dad9b9cff437e6afd67a6cbb8ff35f76dad9b1cb7037a6a7d602000b8fe15772105011c03005a62590b26c9fdf6b4ff6c259b98fb417e62f4632649b8f614776c258318b3017a6254602000b8f614772005011803005a62500feefbfdf7bcfffcafdbbbff6bfe7af4e82488fdf6b4ff68059998eb407e62f0282000fdf6947f200501984b405e62d0002080fcf634ff2005191843005e6270002000b8f614772005011803005a6250082408b9f6947768058198ab407a62d0202488b8f634f768059918a3007a6270202000b8f614772005011803005a62500cb186fdffb7ff23cd399c4fd65f6efb0feefbfdf7bcfffcafdbbbff6bfe7af4ece8b2fdf7bcffb08f59bb4f6ade7af0882080fdf6b4ff200519984b405e62f0002080fcf634ff2005191843005e6270002000b8f614772005011803005a6250083104f5f4967b224421984bd45f66920feefbf5f5bcfbfcaedbbbff6bfe7ab4e86830f5f49c7bb00641bb4b68de7290882000f5f4947b200401984b405e6290002000b0f414732004011803005a6210002000b0f414732004011803005a6210080408f5d0847b68008180e9403c6290280408b1d0847368008180a9403862902fcefbf5d1acfbfcaadba3fd6bbc7ab4e84830f5d08c7bb00241a349689c7290880488f5d0a4fb68009980e9403c62b0280000f5d0847b2000018049401c6290000000f4d0047b2000010041001c6210000000b0d00473200001000100186210080000b1d08473200001800940186290000000b0d004732000010001001862100ffffffffffffffffffffffffffffffff4b186feff7fffa3dd7d5c47b6dfef7b9ffffffffffffffffffffffffffffffffcf9b6ffffffffb3df7dff4ffedffffb987934fffedf7fb35765ff4bfcdff7db900000feda4d7fa111454441209ce3599fcefbffdbedfffdbbdfe7fd6bbcfbfdf00000f6d04c7ba010454041209ce31097b7cffc3f3fbfcfedfb1cf6b7f74e7fe03104b83e17370345211c029453465b0ffffffd3fbfbfdfeffbbffefff75effe4b186fc3f3fbf83cd791c46b6d74e7b803104fc3e1f3f8345611c42b4d7465b803184fc3e37bf0345391c429457467b003104b83e17370345211c029453465b003104b83e17370345211c029453465b002080fc363cbf800559184220d64270803104f4341e3b8244611842b4d74612803104b0341633024421180294534612003104b0341633024421180294534612000000f4100c3b800041004020944210800000b0100433000001000000104210000000b0100433000001000000104210003104b83e17370345211c029453465b002000b836143700050118020052425007b7cffc3f37bf4fedbb1cf697774e7f67b7cfb83f37b74fedbb1cb697734e7f603104b83e17370345211c029453465b003104b83e17370345211c029453465b04b186fc3f37bf03cd391c4696574e7b0feefbfd37bcbfdcafdbbbfe6bf65af4e4a082fc373cbf808d59184622d64a70802080fc3634bf000519184200564270002000b8361437000501180200524250002000b836143700050118020052425007b7cffc3f3fbfcfedfb1cf6b7f74e7fe7b7cfb83f37b74fedbb1cb697734e7f603104b83e17370345211c029453465b0ffffffd3fbfbfdfeffbbffefff75effe4b186fc3f3fbf83cd791c46b6d74e7b803104fc3e1f3f8345611c42b4d7465b803184fc3e37bf0345391c429457467b003104b83e17370345211c029453465b04b186b83f37b703cd391c0696534e7b003104b83e17370345211c029453465b003184fc363ebf8245791842b4d74672802080fc363cbf800559184220d64270803104f4341e3b8244611842b4d74612803104b03416330244211802945346120fcefbf511acbbdcaadba3fc6bb45ab4e00000f4100c3b800041004020944210800000f410043b000001004000144210000000b0100433000001000000104210000000b0100433000001000000104210003184fc3636bf024539184294574672003104b8361637024521180294534652000000f410043b0000010040001442100ffffffd3fbfbfdfeffbbffefff75effe7b7cffc3f37bf4fedbb1cf697774e7f603184fc3e37bf0345391c429457467b04b186fc3f37bf03cd391c4696574e7b003184fc3e37bf0345391c429457467b003104fc3e173f0345211c429457465b07b7cfb83f37b74fedbb1cb697734e7f603104b83e17370345211c029453465b07b7cfb83f37b74fedbb1cb697734e7f603104b83e17370345211c029453465b003104b83e17370345211c029453465b002488fc3634bf48059918e20076427027a6cbfc3f35bf4dad9b1cf603764a7d64b186fc3f37bf03cd391c4696574e7b003104b83e17370345211c029453465b04a082fc3f35bf018d191c4602564a790feefbfd37bcbfdcafdbbbfe6bf65af4e82488fd36b4bf48059998ea407642f024a082fc373cbf808d59184622d64a70802080fc3634bf000519184200564270002000b8361437000501180200524250002000b8361437000501180200524250002000f434143b0004011842005642100fcefbf511acbbdcaadba3fc6bb45ab4e
  | 2 => 0x87934fffedf7fb35765ff4bfcdff7db9b7ffdfffef7ff7f77bffffbdd7ff7ff78358cfffef7ff6b55bddcebd47fe7fb383104fffed77f235525dc4bd45fe7db14b186feff7fffa3dd7d5c47b6dfef7b903104fefe5f7fa355655c43b4dfe75b903184fefe77ff23553d5c43945fe77b103104bafe57772355255c03945be75b1b7f7dbbfed7777f77a7ffbbdd7bf7df787934bbfed777335725ff0bdc5bf7db17b7cfbaff77f76ffdbf5cb7977bef7f703104bafe57772355255c03945be75b1cfdbefffffffffbdffdffeffefffffbbcb58effffffffebddfddceff6ffeffbb03104bafe57772355255c03945be75b187dbcfff6fefffa57fdfbebfcfff7f2b8358cfff6f6ff6a55bdd8ebd47fe7f2303104baf656772255255803945be7521b6ef9fff6fcfffc37dffbfb69fef3f4f86cb8fff6fcfff817ddfbeb68fef3f0b82488fff6fcffe815ddd8eb60fee3f0b82488fff6f4ff68159dd8eb407ee3f0382488fff6f4ff68159dd8eb407ee3f0302080fef67cffa0155d584320dee370902000baf654772015055803005ae350102000baf654772015055803005ae3501cf9b6ffffffffb3df7dff4ffedffffb987934fffedf7fb35765ff4bfcdff7db94b186feff7fffa3dd7d5c47b6dfef7b903104bafe57772355255c03945be75b1ffffffffffffffffffffffffffffffffcf9b6ffffffffb3df7dff4ffedffffb987934fffedf7fb35765ff4bfcdff7db987934fffedf7fb35765ff4bfcdff7db983184fffef7ff23553ddc4bd45fe7fb14b186feff7fffa3dd7d5c47b6dfef7b94b186feff7fffa3dd7d5c47b6dfef7b903104bafe57772355255c03945be75b103104bafe57772355255c03945be75b1feefbfff7fcfffcbfdffbff6bfefbf4f868b0fff6fcffb0175dfb4b68def3f0902080fef674ff20151d5843005ee370102000baf654772015055803005ae350184830ffdacd7fb11345e749689cf3d99cc8b2ffdbedffb19b5de74d6a9cfbf9948082fedb6dffa1995d4445229ceb799b7f7df7f4de7bfe76e7fbfbfdfff796f03104b2f456732254255803945be7121ffffff7f5fefbfefefffbffffffffb6f87934f7f4de7bb25665fb4bfcdff792983104f7f4d67b225425d84bd45fe792103104f6f45e7ba254655843b4dfe712903104f6f45e7ba254655843b4dfe712903104b2f456732254255803945be712103104b2f456732254255803945be7121fcefbf7d1ecfbfcbadfe3fd6bbcfbb4fb4e79f7d0cc7bfc32c7e3f969bcf394f84830f7d0cc7bb01245e349689cf3909b4e79b3d0c4737c3287e3b94938f394700000b2d0447320100540010018e3101fcefbf7d1ecfbfcbadfe3fd6bbcfbb4f84830f7d0cc7bb01245e349689cf390984830f7d0c47b301205e349481cf390180000f7d0c47b201005c049401ce390100000f6d04c7ba010454041209ce310900000b2d0447320100540010018e310184830b3d0c473301205e3094818f390100000b2d0447320100540010018e3101cb58efdffbfffebcdf99ceff6ff6efba8358cfdfeb7ff6b45b99cebd47f66fb203104b8fe17772345211c03945b665b080000f5d08c7ba000418049609c62908fb7cffdffbfffefedfb9cfff7ff6effe03104b8fe17772345211c03945b665b0ffffffdffbfffffeffbbfffffff7effecb58efdffbfffebcdf99ceff6ff6efba83104fdfe9f7fa345619c4bf4df66db88358cfdfeb7ff6b45b99cebd47f66fb28358cfdfeb7ff6b45b99cebd47f66fb203104b8fe17772345211c03945b665b003104b8fe17772345211c03945b665b082488fdf6bcffe805d998eb60fe62f0a02000b8f614772005011803005a6250083104f5f49e7ba24461984bf4df6692880000f5d08c7ba000418049609c6290800000b0d004732000010001001862100b7ffdfff6f6ff7e77bffbfbdd7ff7f67fb7cffdffb7ff6fedbb9cffd77f6eff6ffffffdf7befffeeffbbbffffff7ef6e8358cfdf6b6ff6a45b998ebd47f66f2283104fdf6967f224521984bd45f66d2003184fcf636ff2245391843945f6672003104b8f616772245211803945b6652083184fdf6b6ff224539984bd45f66f2080000f5d0847b2000018049401c6290000000b0d004732000010001001862100ffffffffff7ff7fffbfffffdf7fffff703104bafe57772355255c03945be75b1feefbfff7fcfffcbfdffbff6bfefbf4ffeefbfff7fcfffcbfdffbff6bfefbf4fb6ef9fff6f4ff7c379ffbfb497ef3f4786830fff6d47f301705fb4b485ef3d0182488fff6f4ff68159dd8eb407ee3f0302000baf654772015055803005ae350102000baf654772015055803005ae3501b6e79bbf6d4777c3787fbbb497af3d4702000baf654772015055803005ae350186cb8fff6fcfff817ddfbeb68fef3f0b86cb8fff6f4ff78179dfbeb487ef3f0382488fff6f4ff68159dd8eb407ee3f0386830bbf6d477301705fb0b485af3d0102000baf654772015055803005ae3501cf9b6fffff7ff33df3dff4fde5ffffb186830f7f4d47b301605fb4b485ef3901b4e79f7d0c47b7c3287e3f9493cf394780000f7d0c47b201005c049401ce3901b4e79b3d0c4737c3287e3b94938f394700000b2d0447320100540010018e310184830f7d0cc7bb01245e349689cf390984830f7d0c47b301205e349481cf390180000f7d0c47b201005c049401ce390184830b3d0c473301205e3094818f390100000b2d0447320100540010018e3101feefbfff7fcfffcbfdffbff6bfefbf4fb6ef9fff6f4ff7c379ffbfb497ef3f47b6e79bbf6d4777c3787fbbb497af3d4702000baf654772015055803005ae3501
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x83684480c41280804a2a888084128000832840000410008048280880840200028128180004080200c8080c0044022000812800000400000048080800040200000000000000000000000000000000000d3cd527d7d3e7f87b3797f35f2af5ddfd3cd527d7d3e7f87b3797f35f2af5ddfc30910040002400191115615f08c049fc30910040002400191115615f08c049f820810000000000010100410e0040019820810000000000010100410e0040019820810000000000010100410e0040019c30910040002400191115615f08c049fc30910040002400191115615f08c049f820810000000000010100410e0040019820810000000000010100410e004001941010004000240018101520510880486c30910040002400191115615f08c049f820810000000000010100410e0040019820810000000000010100410e0040019820810000000000010100410e0040019820810000000000010100410e0040019000000000000000000000000000000007df7efffffffffffefeffbef1ffbffe67df7efffffffffffefeffbef1ffbffe67df7efffffffffffefeffbef1ffbffe655c16a2521165295e34d532711aa55a63cf6effbfffdbffe6eeea9ea0f73fb601cf6ee480c45381c64eea8aa094339207df7efffffffffffefeffbef1ffbffe67df7efffffffffffefeffbef1ffbffe655c16a2521165295e34d532711aa55a63cf6effbfffdbffe6eeea9ea0f73fb603cf6effbfffdbffe6eeea9ea0f73fb603cf6efdadeedbd7e6ceea8ea0f53bb602c32ad8282c180784c8680ca0d50a2202c32ad8282c180784c8680ca0d50a220d7ed7e7fffbf7fdff37f7f3ffbbfddffd7ed7e6d2d177a9df37f7f3ff9af5dbfd7cd7a7d7d3e7f97f37d7f37f3af5dffd7c97a2521165295f35d5737f1ae55bfd7ed7e7d7d3f7f9ff37f7f3ffbaf5dffbefeffdadeedbd7e7cfeacfaef57bb7996ec7e480c05381c707e2c3ae907193996cc7a480c043814707c2c32e107193996c87a0000041014705c0432e1061139d3cd527d7d3e7f87b3797f35f2af5ddf79f7c7ffffffffefafebfbed1efbffc671c543ffffbeffe7ab697b6516bbdfc651c1422521165285a349532510aa558630c443ca8e84b8642868286004139b0051c5427d7d3e7f87a3697b2512ab5dc679f7c7ffffffffefafebfbed1efbffc679f3c7a7a3d7d2edafcbd3ed1cfaf78651c5427d7d3e7f87a3697b2512ab5dc679f7c7ffffffffefafebfbed1efbffc671c543ffffbeffe7ab697b6516bbdfc651c5427d7d3e7f87a3697b2512ab5dc651c5426d2d167a85a3697b2510ab5d8651c5427d611e7287a3497b2512aa5d8651c5427d7d3e7f87a3697b2512ab5dc651c14235713e5787a349532512aa55c651c1422521165285a349532510aa558638f6c7dadeedbd6e2ceaa8e80e53bb4018f6c6480c45380c24eaa8a80843390010c442480c043804206828200003190010c0420000041004204800200002110041c54059600a32830349682412a20d02610101b7f3bac7e38b01534516b8c6c641010004000240018101520510880486693785dedeebed6b8da3facd1ed9aec641010004000240018101520510880486410100040002400181015205108804864101000400024001810152051088048638f6c7fbfffdbfee2eeaa9e80e73fb40ff3fbfffffffefffffb7ffdffffdfefff7293fb7ffbfcffffb37575fffbdd6ffd7093a2521164295f3155717f1ac54bfbe3ebffedffded7efcb6bfdbef5dfafd96283e269fb54d5cf036171be91dd0fd96283e240d15481cf036171be90d50bd96283e268395405cf016171be91cd0bd96283e269fb54d5cf036171be91dd0fd96083a241d344d14f0341713e10d50fd96083a2401144014f0141713e10c50bd96283e028e85085c7036041ae915903996283e229fb50d5c7036051ae915d07996283e241d354d1cf036171be90d50fdbe3ebfdadeedad7e7cb6acdaef55ba7996283e000c05081c7036041ae905103996083a000004001470140412e104103996283e229fb50d5c7036051ae915d07996283e229fb50d5c7036051ae915d079e7293db7f3bbc7fbdb17575fffbcc6ff86283c2693b14558d016171be91cc0fdae3ebddadee9ad7a5cb6acdaef55aa7986283c029ea10d585036041ae915807986283c02828100585016041ae914803986283c02828100585016041ae9148039860838000000001050140412e104003986283c00000100185016041ae9040039e30911b7f3bac7e39b115755f6bcc6dfaa3e95dedee9ed6a9cb2bed9ee5daadd710103b7ffbecfe7ab21534516b9d6c6383687fedffded6eaca2bbc90e59fac4100002241d344d04a0201301000950c4693785fffffbefeb8fa3fbcd1ef9eec6693385b7f3fbc7eb8f83d3cd1ef8e6c6610101b7f3bac7e38b01534516b8c6c6610501ffffbaefe38b217b4516b9cec6612105b7ffbbcfeb8b23534d1eb9c6c6610101b7f3bac7e38b01534516b8c6c6610101b5611ac2a38b01534516a84686610101a7a392c2e18b01534514b8c686610101a52112c2a18b01534514a84686610101b7f3bac7e38b01534516b8c6c641010035713a47838301530512a844c641010025211242818301530510a8448661010191600a82a30b01404416a006022832858282c180680c8280c80c50a20020000182828080600800004004108200693785dedeebed6b8da3facd1ed9aec64101000400024001810152051088048641010004000240018101520510880486693785fffffbefeb8fa3fbcd1ef9eec641010035713a47838301530512a844c60000002693b04540800013010018c0c4283685dadee9ad6a0ca2a8c80e51aa40
  | 1 => 0x49d7c04c0042700185c9faa510ca2d8669f7c5fffffbffeb8febfbed1efbefc669d7c1fff3faf7e38fc9fbe516faefc669d7c1fd615af2a38fc9fbe516ea6f8669d3c1a7a3d2d2e18fc9d3e514fae78669d7c1fff3faf7e38fc9fbe516faefc661c141b7f3bad7e38b49536516bac7c641c14025211252818349532510aa458669f7c5dbe2cbb2eb0fcbe8ec1ef2af0269d7c1dbe2cab2e30fc9e8e416f2af0269d7c1dd604af2a38fc9fae516ea2f8669d7c1dd604af2a38fc9fae516ea2f8641c14005200252818349522510aa058641c14005200252818349522510aa058669d7c1fd717af7a38fc9fbe516ea6fc641c14035713a57838349532512aa45c641c14025211252818349532510aa458669f7c5dbfeebbfeb0febe8ec1ef3af4269d7c1d9604ab2a30fc9e8e416e22f0249d7c0492042328107c9e8a410e22d0269d3c181204292a10fc9c0e414e2270269d7c1d9604ab2a30fc9e8e416e22f0241c54059600a32830349682412a20d0261c14191600a92a30b49406416a2070241c14001200212810349402410a2050228d6c1ca82c0b0600cc8a8e00452ab0028f6c5dadee9bd6a0ceaa8e80e53ab4028f6c5ca8ec1b8680ceaa8e80c53ab0028d6c1c80040b0200cc8a8e004422b0028d2c180004090200cc880e00442230000c0400000001000004800200002010028d6c1fbf3f8b7e20ec8a9e00672eb4028f6c5dbfee9bfea0eeaa8e80e73ab4028f6c5dbfee9bfea0eeaa8e80e73ab4028d6c1d96048b2a20ec8a8e006622b0028d6c1d96048b2a20ec8a8e006622b0000c0400120001280024800200022010049d7c059604a328307c9e8a412e22d0241c54059600a32830349682412a20d0228f6c5dadee9bd6a0ceaa8e80e53ab4008f6c4480c41380804eaa8a80843290028d6c1d84048b0220cc8a8e006422b0008d6c0480040300004c8a8a00042290008d2c0000040100004c880a00042210008d6c0480040300004c8a8a00042290000c4404800003000004828200002090000c04000000010000048002000020100c709382521124291d3155717f1ac44bfef3bbd8682c3c079dd97d6dffddca6bfc709380400024011d1155617f18c04bfae3abd8282c180785c9684daed54a239860838000000001050140412e1040039cf3bbc0400434019d597d69ff9cc24bfc709380400024011d1155617f18c04bf8e3abc00004100185496849ae9442039ffffffffffffffffffffffffffffffffd7c97a2521165295f35d5737f1ae55bfbefefffbfffdbffe7efeadfaef77fb79befefffbfffdbffe7efeadfaef77fb799efefe692d553a9c76feadbae9677939bedefbf9615cb2b67edcadf2e7667b39befefffbfffdbffe7efeadfaef77fb7996c87a2121141294725c0532e1265139befeffd96c4dbabe7efeacfaef673b39befefffbfffdbffe7efeadfaef77fb79befefffbfffdbffe7efeadfaef77fb7996c87a2121141294725c0532e12651399efefe480c45381c74feacbae94739399efefe480c45381c74feacbae947393996c87a0000041014705c0432e10611397df7efffffffffffefeffbef1ffbffe638f6c7fbfffdbfee2eeaa9e80e73fb4069d7c1fff3faf7e38fc9fbe516faefc669d7c1fff3faf7e38fc9fbe516faefc669d7c1fd615af2a38fc9fbe516ea6f8641c14025211252818349532510aa458628d6c1fbf3f8b7e20ec8a9e00672eb4028f6c5dbfee9bfea0eeaa8e80e73ab4028f6c5dbfee9bfea0eeaa8e80e73ab4028d6c1d96048b2a20ec8a8e006622b0028d6c1d96048b2a20ec8a8e006622b0000c04001200012800248002000220100ef3bbdb7f3fbc7fbdf97d7dffffce6ffe70939b7f3bac7f3db155757f7bcc6ffc709382521124291d3155717f1ac44bfae3ebddadee9ad7a5cb6acdaef55aa79ae3abd8282c180785c9684daed54a2398e3abc00004100185496849ae9442039ae1ab980004080305c9484d2e5442239ae3abd8282c180785c9684daed54a239a60839828280807058140452e5148239860838000000001050140412e1040039ae3abd8282c180785c9684daed54a239ae3abd80004180385c9684daed442239ae3abd8282c180785c9684daed54a239860838000000001050140412e1040039ae3ebddadee9ad7a5cb6acdaef55aa798e3abc00004100185496849ae94420398e1ab8000040001054948492e14420398e3abc00004100185496849ae9442039860838000000001050140412e10400392c32ad8282c180784c8680ca0d50a220040028000000001040040002010000200c32ac00004100184486808a09402020693785fffffbefeb8fa3fbcd1ef9eec6691381b7f3fac7e38f81d3c516f8e6c6691381b7f3fac7e38f81d3c516f8e6c6691381a7a3d2c2e18f81d3c514f8e686691381a52152c2a18f81d3c514e8668649138025215242818781d38510e86486691381b7f3fac7e38f81d3c516f8e6c6691381b7f3fac7e38f81d3c516f8e6c6610101b7f3bac7e38b01534516b8c6c6610101b7f3bac7e38b01534516b8c6c641010025211242818301530510a8448669138191604a82a30f81c0c416e02602691381840042c0218d81d2c514c826862812818282c080600c8080c00450a2000000000000000000000000000000000028128180004080200c8080c004402200283685dadee9ad6a0ca2a8c80e51aa40281681d84048a0220c80a8c006402a002832858282c180680c8280c80c50a20028128180004080200c8080c00440220028128180004080200c8080c0044022000000000000000000000000000000000028128180004080200c8080c004402200283685dadee9ad6a0ca2a8c80e51aa40
  | 2 => 0xdffffe6d2d577a9df7ffffbff9ef7dbfffdffbfd7d7effb7fffdfff7f7ef7fffffdffbfd615ef2b7ffddfff7f7ee7fbfdfdffa6d21567295f7ddffb7f1ee7dbffffbffa7a3d7d2fdffdfd7fffdfef7bfdffbfe252157529df7dfd7bff9ee75bfffdbfba52156d2b5ffddd7f7f5ee77bfffffffffffffffffffffffffffffffffd7cd7a7d7d3e7f97f37d7f37f3af5dffd7cd7a6d2d167a95f37d7f37f1af5dbff7c97bb7f3bed7f7fb5d5777f7bed7ffd7c97a2521165295f35d5737f1ae55bfffffffdbeecfbaff7fffecfefff7bf3bffffffdbe2cfb2ff7fdfecfefff6bf3bd7c97a0120061295735d4436f1a6153bfffffffbffffbfff7fffedfefff7ff7bfffffffbffffbfff7fffedfefff7ff7bd7c97a2121161295735d4536f1a6553bfffffffd7d7fffbfffffffffffef7fffffffffd96c4fbabf7fffecfeffe73f3bffffffd9604fb2bf7fdfecfeffe63f3bffffffd96c4fbabf7fffecfeffe73f3bffdffbd9604eb2b77fddecf6f7e63f3bfffbff81204792bd7fdfc4fefde6373bffffffd96c4fbabf7fffecfeffe73f3bd7c97a0120061295735d4436f1a6153bbefefffbfffdbffe7efeadfaef77fb79befefffbfffdbffe7efeadfaef77fb79befefffbfffdbffe7efeadfaef77fb7996c87a2121141294725c0532e1265139befeffdadeedbd7e7cfeacfaef57bb79befeffca8ec5b87c7cfeacfaed57bb39befeffca8ec5b87c7cfeacfaed57bb399efefe480c45381c74feacbae9473939bedefbc80044b0347cdcacf2e5463b39befeffca8ec5b87c7cfeacfaed57bb39befaff8282c5907c7cde84faed56b339befeffca8ec5b87c7cfeacfaed57bb3996c87a0000041014705c0432e1061139befeffdadeedbd7e7cfeacfaef57bb79befeffc80c45b83c7cfeacfaed473b39bedafb80004490347cdc84f2e546333996c87a0000041014705c0432e1061139dffffe4c0c47781df5fffebff9cf3dbf9efefe480c45381c74feacbae947393996c87a0000041014705c0432e1061139ffffffffffffffffffffffffffffffffd7c97a2521165295f35d5737f1ae55bfbefefffbfffdbffe7efeadfaef77fb79befefffbfffdbffe7efeadfaef77fb79bedefbf9615cb2b67edcadf2e7667b39befefffbfffdbffe7efeadfaef77fb79befaffa3a3d592fc7ede85faed76f339befefffbfffdbffe7efeadfaef77fb7996c87a2121141294725c0532e1265139ffffffffffffffffffffffffffffffffdffffe7d7d7f7f9ff7ffffbffbef7dffdffffe6d2d577a9df7ffffbff9ef7dbfd7cd7a7d7d3e7f97f37d7f37f3af5dffd7c97a2521165295f35d5737f1ae55bfbefeffdadeedbd7e7cfeacfaef57bb799efefe480c45381c74feacbae94739399edefa480c44381474fcacb2e14739399edefa480044301474dcacb2e14639399efafe000045101c74de84bae94631399efefe480c45381c74feacbae947393996cc7a480c043814707c2c32e107193996c87a0000041014705c0432e1061139fffffffbffffbfff7fffedfefff7ff7bfffffffbffffbfff7fffedfefff7ff7bd7c97a2121161295735d4536f1a6553b9efefe480c45381c74feacbae9473939effffdfff3fbf7fbdfdffffffffeefffc7c9782521125291d35d5737f1ae45bfeffffddbfeebbffb5fffecfefff7af7beffffddbe2cbb2fb5fdfecfefff6af3bcffffc492043329957dfecbef9e62d3beffffddbe2cbb2fb5fdfecfefff6af3befdff9d9604ab2b35fddecf6f7e62f3beffffddbe2cbb2fb5fdfecfefff6af3bc7c9780120021291535d4436f1a6053beffffdd9604bb2bb5fdfecfeffe62f3bc7c9780120021291535d4436f1a6053baefefddbe2c9b2fa5edeacfaef76ab398efefc480041301854deacbae946293986c8780000001010505c0432e10601397df7efffffffffffefeffbef1ffbffe67df7efffffffffffefeffbef1ffbffe67df7effbffffbfff6fefe9ee1ff3ff627df7effbffffbfff6fefe9ee1ff3ff625df7ee692d573a9d67efe9ae19e37d227df3efa3a3d792fd6fcfc1ee1df2f72255c16a2121161295634d412611a255223cf6efca8ec5b87c6ceea8ea0d53bb201cf6ee480c45381c64eea8aa0943392014c06a0000041014604c00220102112079d7c3fffffeffe7afe9fbe516fbffc651c1422521165285a349532510aa558679f7c7ffffffffefafebfbed1efbffc679d7c3fd7d7effa7afe9fbe516eb7fc679d7c3fd7d7effa7afe9fbe516eb7fc659d7c26d2d567a85a7e9fba510eb7d8679d7c3fd615ef2a7afc9fbe516ea7f8679f7c7ffffffffefafebfbed1efbffc679d7c3fd7d7effa7afe9fbe516eb7fc651c5427d7d3e7f87a3697b2512ab5dc651c1422521165285a349532510aa558679f7c7d96c4fbaaf2febe8ec1ee33f0279d7c3d96c4ebaa72fe9e8e416e33f0279d7c3d9604eb2a72fc9e8e416e23f0251c542492c063a852369682410a31d0251c14201200612852349402410a2150238d6c3ca8ec4b8642ce8a8e00453bb0038d6c3f97d7cbfa62ee8a9e006637b4059d7c27d7d7e7f87a7e9fba512eb7dc659d7c26d21567285a7c9fba510ea7d8651c5427d7d3e7f87a3697b2512ab5dc651c1422521165285a349532510aa558618f6c6480c45380c24eaa8a80843390018d6c2480c44380424e8a8a00043390018d6c2480044300424c8a8a00042390010c442480c043804206828200003190010c0420000041004204800200002110069d7c1dd604af2a38fc9fae516ea2f8669d7c1dd604af2a38fc9fae516ea2f8641c14005200252818349522510aa058641c14005200252818349522510aa0586
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x14021008000a008824000500440a000280220400014011008000902080400031a240a00018d02050000c4890280006240814000311a40a000188c2050000c461020000614481400030a040a000184d2050000c2610280006130810000309240a00018482050000c2410200006048814000301c40a000180e2040000c0610200006030804000301440a000180a2040000c0410200006010810000300441200018022050000c0110200006008804000280c412000140220500004261028000213081000010984020000848205000042410200002120804000100840a0000804201000006808280000230420000011820c000008c10500000460820000023040c00001182020000051105000002808280000134424000009a20a000004c10900000260840000013041c000009820c000004c10500000260820000013040c000009820200000491060000024882800001244100000092202000004810800000240828000012041000000902060000048101000000908280000040414000001c212000000e108000000708380000038418000001c20a000000e104000000708180000038404000001a20e000000d103000000688080000030424000001820a000000c104000000608080000030400000001420c000000a10400000050818000002840400000122020000008104000000408080000018424000000c2100000006107000000308300000018414000000c20800000061010000002884800000144040000008212000000410500000020820000001040400000042120000002108000000108380000008418000000420a000000210400000010818000000840400000000120000000008000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0xaa0110280054344814002a1a040a0015012205000a80890280054038814002a01a40a001500a205000a8011028005123081400289184080014450205000a22410280051038814002881c408001440e201000a205102800510288100028814406001440a201000a2011048005100881400288044080014402201000a04610280050230810002809840a0014048205000a0081028005003080400280144080014009201000a00110280050008810002692040a001348d2050009a461028004d140814002689840a00134482050009a071028004d0088140026804408001304820800098241028004c1208100026018408001300820400098021020004c00882000249184080012450205000922610200049038814002481c4080012402205000920110200048020810002400441200058d02050002c2810280016134814000b09840a00058492050002c0210280015140814000a81c40a0005406205000286810280014140814000a02440a000500e2050002803102800122308140009118408000488c201000242690280012130820000909840a000484c2040002424902800121208140009090408000480e205000240610480012030810000901840200048082040002402102000120088140008898410000444c2040002207100800102348040008118408000404c204000202490200010018824000711840800038502050001c261028000e130810000709040a00038482040001c061008000e028804000701040800038062090001c029048000e010810000700840200038022090001c011028000e0088100007004402000340220500018241008000c0108040005118408000284d20500014261028000a1308100005090408000280e20400014061020000a03080400050104080002804204
  | 2 => 0x2c022071829600a340c14b0050a060a58028123052c014071829600a018c14b00500460a55240023042a81c01182150d1008c10a8468046081a350513050d1a024182868d0018c14346800460a1a140d13050d0a02418286850008c14342400460a1a054503050c8a06898286016140c1430090a060a16230063040b118011820584c030c102c2601460816130023040b022261820580c130c102a48098608151300a3040a8980318205012130c10008a81c40a00454062050022a0110280114230814008a09a40a004504c205002282490280114120814008a01c40a0045006205002280290280114010814008a00440a0035450205001aa09102800d5018814006a80840a0035402205001a828902800d4140814006a09240a0035048205001a809102800d4044814006a01440a0035006205001a802902800d4010814006a00440a0034450205001a224102800d100881400688044080034051205001a026902800d0130814006809240a0034049204001a024102800d01208100068014408003400a201001a004102000d001881000680084080034002205001a001102000d0008804004a89840a002540e2050012a0310280095008814004a0a040a002504d205001282610280091130810004881c412002440e204001220710080091018824004880c4080024402205001220110200090130820004809840a002404c20400120069008009001880c004800840800240042010012001102800900088100046898408002340c2010011a011028008d0088100046098410002304c20500118261020008c120810004601c402002300c20100118041020008c0108100046008402002300220900118011028008c008810004600440200154d0205000aa4690280055048814002a81c40a001540c205
  | 3 => 0xac81c48182d640e120c16b20312060b590188c305ac80c09182d6051038c16b02881460b5802850305ac01426982d600a130c16b0031a260b58018913058c9a803182c640c140c1632021a060b19008503058c12a07182c6095018c16304600460b181540e3058c0aa06982c6048008c1630071a060b18038503058c01c24182c600e018c16300700460b18028063058c01401182c6006340c16300312060b180188c3058c00c28182c6006120c16300302460b180180e3058c00c05182c6006008c16300281c60b18014063058a81c261824540e010c062a05008603150084c3048a80424180b6412140c15b20909060ad9048063056c82401182b6115018c15b08a80860ad8454023056c12a03182b6091018c15b04880460ad8154103056c0a246182b6051120c15b02881460ad8144063056c0a201182b6048008c15b00a8a060ad8044063056c01428182b600a134c15b00502460ad8028063056c01401182b6005140c15b00282460ad8014063056a8042618235051028c11a809118608d40484c3046a014261823500a030c05a80500c608d4028023046a00c2618235006028c11a803004608d40088c3014ca2803182a64d4018c15320b0a060a990584d3054c82c26182a6414038c15320a00c60a99048063054c82401182a640e140c15320709a60a99038123054c81c03182a640e008c1532031a060a99018503054c80c09182a6406038c15320300460a98454023054c1aa01182a60d4144c15306880460a98340063054c1a001182a6055008c15302880460a98140023054c09a01182a540e130c112a0701860295038023044a1a2011822504d008c10b20909060a590480e3052c8240118296115030c14b08a80460a58344483052c1a207182960d1008c14b04a81c60a5824402305
  | 4 => 0x2b22800460b5904848305
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 62 (i % 128)
def p1At (i : Nat) := fld (W1 (i / 128)) 128 (i % 128)
def p2At (i : Nat) := fld (W2 (i / 128)) 128 (i % 128)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 64 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 96 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_96 : ∀ i, 96 ≤ i → i < 128 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_128 : ∀ i, 128 ≤ i → i < 160 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_160 : ∀ i, 160 ≤ i → i < 192 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_192 : ∀ i, 192 ≤ i → i < 224 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_224 : ∀ i, 224 ≤ i → i < 256 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_256 : ∀ i, 256 ≤ i → i < 288 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_288 : ∀ i, 288 ≤ i → i < 320 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_320 : ∀ i, 320 ≤ i → i < 352 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_352 : ∀ i, 352 ≤ i → i < 383 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 31 352 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 383 → wireOK i = true := (range_split (range_split (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64)) (range_split wireChecked_96 (range_split wireChecked_128 wireChecked_160))) (range_split (range_split wireChecked_192 (range_split wireChecked_224 wireChecked_256)) (range_split wireChecked_288 (range_split wireChecked_320 wireChecked_352))))
def wireS (i : Nat) := if i < 383 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 383 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 383
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 256)) (SW s) (j % 256)
def SS (s j : Nat) := stateWires wireS 9 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 9 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (_ _ : Nat) : Nat := 0
def idxH (s h : Nat) := let p := HAt s h; if p = 0 then NN s else p - 1
def CBW : Nat → Nat
  | 3 => 3
  | 4 => 8
  | 5 => 10
  | 6 => 11
  | 7 => 9
  | 8 => 8
  | _ => 0
def CBM : Nat → Nat
  | 3 => 0
  | 4 => 31
  | 5 => 511
  | 6 => 1023
  | 7 => 255
  | 8 => 7
  | _ => 0
def CBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x4
  | 4, 0 => 0x3804e4224010111a0004243242120c0e0c02020426042802080007160c0102
  | 5, 0 => 0x700a0200802008012870f0209ec0e000e4008020080c060140900c0c0220d804068040a088080120b0bc00818010020001613a770780605060330b601806994163f01402812012531c80c9240a0b80803000072358c42e028460a22d150720002c88c36028001221f008020101e1403887462120128661100800009f7101f5188041e81801802089f301004038040185e0104012826110100c872028381681e76c042e0180080e734a00e8040186a0783601038078226b4060004a00002149a9111a704012010dc12044108120d014009910502e1802e0a18f010086240a0182e0485a0217d00804068020080611810020001301a0883a0197b028721100e010020497901808110060100a0200617018138a8038180003a1a0540a00603000010040400002804028045d4b8008020101a0080003971008740314310014000082793500064069230480e45d15020f73cc0e0900636c080188a028240901000802020d50780c06004160080d010008020b8060480605806068100f00c0100a008cf028020280a008020600a0080e078320001a018020100e0a0563242e00802000040b80c0100e0682c000102ec16030060500a02802010b90000c02012008220a008028060701a018080083217818008af0086600808028180380e010040302201026020a927c060001c01822008020b80c0089d0300e1fc1a0480200806008041d41c1946103800008021381217c5b000280180e020000c85e0100a0604d12c021100204008104020903903016100180bc18008040200e128020001800827040080001f028080081803802010240201003002010180180204406010020601602808008000080402822010040102412822000040481203810024240080202007
  | 6, 0 => 0x622060130120a4c24050140340497d80200415015010010018060060280b97680800c0c009010008008010060081000400c00c02805010014bac0300e5ce0080b0240040b028002014050180460283380e2e1008008010040840580201e0600480a2d900c0296980802c0f00a0060340305001a0040000400c0180982c00403c009678280040002d2c3004af401002014010000040640980d004028008052b5008040010040680580300a080aa401024008029508140600080400800c01008050028038170080080080229702c0614a80402c0802400650a0201f016008058070040700200600e0280800102c0740a93e80c0680113b8020080080726f008010080060040580624d00c01801016004100010020040080222f00402915800018001108201100100201e00886c1601c0540080500203885c0400e0081280300c0040880800e0080080c0060280a8090020107f40200c0007ec011e3018080011d70d4008e9802028060040040047240100402801000012382020da8840046bc011ad0080a0011a5004080d199d03000805002034048050042f6010020082e2018040042de00001012008050060402d20101406600856c2c0020280401201c00c0380215901c0081603e29e0d80707e0040201e00427a030130020140300100c06c088031350000589181a0640a801121004008060021ea0100601c0400580e03c0183840400a0080001300e00802005014004010010db0040500400e1a200801002004040120000040200200a0042fc0000e1760085882214e008150140300180402201c030010020240000c00405822c03006024098040020ee010328020c2010030080080000505f01c00827810050128020080860002080207e0500600c01c008020200040382301607a08815802040090010040041800401201c0200a00600007c020080040900800a02c0300900200401809812020008000000000101a004
  | 6, 1 => 0xbaf7544a004005734010d40100c80a0080000380100a0097040e026000080000060502b00f5bd02c182d5802014032d3da5000058220660440283f00400562c2403cb0a01abd80c03c0080300804801002002af201abb8040480381c0280700080201a03c0203a57500c0180304c0001f0100020595b6b2d6310007aa3812104008270800100080c5390040480900c0100e00702aa6a0b01814e160000294ff01c000020060a806000002048030150180102680305000003275804050130050100181b80800806407004000048088000160100500204a00c0701403405c2e80600a010008070ce0153a4030041080d80d05c0040c8090080180383002e054008094d701d33c0201c986078090360440784b0a600003260cbb1341980e00c00d2e4180160740500000a966018010129621680603c0100580e04294a050150060240103e00801004808002194048310020080324fc95044010190000052140108c0240281f002058010030040001280700e0940300d01a9061ba40c490700e0290280a41622080000c0100d43f872018080280080402d01a1140100201600c030060e80040100100a00c0100500208c0400402a0001180d01a03c0600600602c0a04000a83e0281101a01c0201c01e01403a038420000b8250320080220080200c0b0043ff7c6098010160b4020020020000380201a044048083d9048069e780c004f0c133bf0040101207c0000281c00c044ec40303204c010050020200b803002014008023830100080538100c008170180000080b09602cd6c3300a6ae01803002014078130140040100802c024030100060340b809002020d240103601801801008004cfc0104a020070070180041180105200c04003008004008020040c40a1988020080200200c0300200803a008018100100241680100803c0281b01400c02001323010068010a202c0181602800001801004004c84290040380018a81e
  | 7, 0 => 0x250480458100b11c1ad8e4404e2c7890080032070000a01040058901000043a320a30a3a140083414330a00804010a810040d0802c1c525d40414031380842030180c1e1f0a00d6f051d81c02af818695b091a8701a2c028183c100b80c241708aae0601000300c0d51c054102018092d070523b1906010040a0e0822624030d8001a83be40408000180474011083402010286032140280cf7060a8040803018540401000180e0205010e90939c0404010582802010201408010081c2e679100c020823c04183e8804c7901020e60e09010940205010201e00008080203068d6041400896041d8200c041d0600c31020080c2d15884181d0a0180446020101804098083404010600c202204814041c0081002090281620050080422010080a0a
  | 8, 0 => 0xfa0cc618002e0402
  | 9, 0 => 0x0
  | _, _ => 0
def CBAt (s i : Nat) := fld (CBD s (i / 512)) (CBW s) (i % 512)
def CVW : Nat → Nat
  | 3 => 15
  | 4 => 15
  | 5 => 16
  | 6 => 15
  | 7 => 15
  | 8 => 10
  | _ => 0
def CVM : Nat → Nat
  | 3 => 3
  | 4 => 121
  | 5 => 1846
  | 6 => 3825
  | 7 => 879
  | 8 => 30
  | _ => 0
def CVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0xf6f663339d
  | 4, 0 => 0x19c196be0000ceaa6a4042f6744b25c000078ad861113d9deb51719980f5c0eb6bea198400008cc80000e500801344eca78352ce97651e37e5297b35cb456d06079a86a2ce10000321e249c1f691b00000000235b297cc682cee80003388000047b404903e7000084d0000339c000046b01edb3be43633561655b16e03f87c180006ccef40e7cd19cd800007be0f3c00003ec07f002cc1e200002fd0c5422356cb38f04ce316441f0f013c2d9c1eb6338236600001f42d62d9420fc400003d5d86f8c0418433b4d9940f2ac6180bad940464bae1c453d99d8eb765e6cd3c760ce8d1c6e34d
  | 5, 0 => 0x3a0f24f2496200006c7b68f72720750b42057532185a49650d1720c06b483aef34531f3e2c3d497c6c280383597e41540000000001c4185200000723000001d14899071a29384cbd03b26cf8000021a202786de5187b00006b423af67b9b59f16df861e4238b184763007f25042904086b545919241a17e603810000494a03c77522000017fe0392591131761ede000000003adf4dd801fd11d82098038c0000000017d96717000002e4186b0000589c0337238a01c83b730383253e031b00000900752117c6654417d2031357a959f31844038c02d933a568121fa40d6a03ce755502dd7202489913ef31554d69495c0327099b000000000000243a58b218695db217d723bf03d91fa86a6f1f2500b802fb03bf317b316100642c2a2c1076311f1711fc7be55d7f0b82000009815dee6cca1ce400201a310000593e606e17c30314000033bc02e341a6620903cd62d5000023b141b00000000000005c9b5d4363224972000008a0314703fb0409042f6d8c317c1fa55d686b4f80466b7203f00187749a0308042e75232936115e23a702ad1f156f631fb5009a168714a5317302cc1f1047e9038b1869041000be5a0e11cf186f242d31742a7f60cb7507005c63143b1200011f3b752a1f8c41b2751c1a1f047c31750972078702af02dc5d6c01cb1859751d6bac5aa417e41f095d986b7d686962e4067948b329540e491d1539f725237f4874df185257a4419617fa3af133955dde3a2f59d61f275d8b6b4231571f24713111f5012d16b9169a116e65f46cfa18656f3e41ab2a47072857ba042d59be315e09c529011f1d5d9268f35aed00f0624b4212346c418601a3032f6ac173df01ef253e0480209b09dd1857045424eb5e6216815d4703ea033609715fbe4231099048b275505a0123a41f3e1844750831675ec803ee18411cd6033e2b2338df04293165046103d066db316e09df008803d9001e11f516910d65593233a0015a2a6e1f2318682fab02be241357a55d92314117dd24130b98755041ba17f218500cdd02f347d91fb21a1f42311915416c26a2628d1447314d7d3c03b91f406c180310013a16a003056c1a279f6c5f00c9489011d302f02a4b24385d8d17de3b23632611a2239b18572a6f41b0032e5958593811eb650c315c1866419f2959184903d4630608c25c5c7efc5da45db87ea778c66c1f08ba4941186060a6046b41ba03fe5dca238103d66e8a4194117025837f061f0b5b975da206cc6d9c75642faa5f0811ce752149513afc6dea031b6efe4bb9187164bf750a041762a21858185a030003236c3f5d4c6d57038e62d103ba744266ba1862754074ae46dd6dd116bd2a5a3b750a0058a116a7346537fb184c7d766b5c33a36b7e6c9717c816b16cd66aa41861452e185f033d20971f2e0644578916bc3b1e11db039d
  | 5, 1 => 0x6dc56b1d02e561766d2a4c3523fe57a824015e0041814f431a2403ae0000009662c1583202e0339000006c6c03be240c31646b505b0f109617d76cdf23a86340212633bf3178000011c733a867f27ff85bfa00003163000017de020e7383033f00001f8a02f75da017cc453d421b23b6240f17d61fbd646e02fd0000592d00005dfe596f00051abe00005ea200001743116e11ea06cc22d66dd262fa317d3153030b2a7403af008a044870a902d57c0962d011cf0000419703ef588262e10000099d3ac1240a16a42c9d041e16ae00003af05dd304760000242d241700bf000073e4725d011300006df66dcc5dd70453000017e55fce031862e01f0308f95da50325009552096ba2578a6a4b6b602a6759cb62df038c3ae703a700a717e5631f208475390138099325df047e191f2404040c03b90000493f0000187c187f2456000062ec11611f885cfe043b497409fb3176437a16970000313c038317d800aa00005f44003d03d07a7e000000005de32796240803f900af00005da23381144370797fb07f6703060000501d6c20047062da48a042352ad43afa41b223a52a6531761ece072303dd418169b311db1f9e00006a841f8855011f2b5d83316604591cc171442c266cd5243c57a3000000006001000000000406000043d95dc519ad6cda593300007b1567b200d63b455d89419c03f878bd591d1a4016b100001f2d00000382752d000017c74954631348a0191a07ba185647c900000000485810d55d97000023bb00000000455f0e3d11ea62d200001cdb6df0000001e60000389b5b0e315761090000047100b104920ba5008801de288402ec317f488557a6031b48b93b7727a909c86655291b3a7824f500007c4941a262a000000444031f6b7e185b042e043e0d0948bd41912a7903fb0000595d00003ac8045308e062b94ad667712501043745df00000000278303f42a7f729c26611fa41f3f163c0000630062dd606901f70000187a03aa000000004a7c17c50d7024282783752d3ae6187f733e4b8f1819187c009c0133000017e700006186187d241d20a848936b630000239d58231f1f75a9000017e52c9a6b4b070f239a18626b5c78675d9d033003dd0000047602d2659103d43141752b2503418c3b0000000f08186100000000000016c0314f73a40000419a02d0003d041003dd174c7fac62b11cce000017f86b7d03e316a102cc6ce7314911fb420e0d2e0b2c5b600472000017ce6cfa000018550cb10bf827a601e46dec7cb818673a585dcb1f356e284c9f5db80000000018653145000057ea11fb0000489c48aa59061f8f0000242010c2580c2537098c0399000003c55dd857c01f3b633b1687045818714af541b559e10000751c1f8603f3000007710000495819270000185c076d6894074118431693629802fb5d2e03ea
  | 5, 2 => 0x23bb21867dbe2a5b0000801b0000253c58d200004b12316c17f53169000000006cf60000681757bb17fa5797072e1f1a00004d602120000000004ba076f4315811e7187c0cc400007527420203261f3b7a9a0000208e5962339f00000653000069702a79038d0000192d8044339409d841a806464ca35a1e0000000062d324207e6b045000006fba0000000000000383044f67ed0000750700000000750b25d000001863008b422903f963360d7d243a000017dc11923b507bbc0000755d0000581623736b422a6b34756ce331511fb200007535187a316d17f61485751a00000000489548ac00000000241a2c1f2126278d1f355d4d044b03df008a41a425ff45152a63235e0000187202b06dd02d1903c76ddf1f0b1fbe41b2000031ff19036dca000016aa4196000007a84881000002d559fd69ec03004d32000075250441000063cf09fc1924000000002ba1009b03da02eb2501000018511f315de641b703c201e05dcf243f23b255bb5a751e35250b11d400000000193b67ad31506db1000030f701c46af9079462920d69417d7ac3071d00007706415d03e956b10bb70000038d191f17d011e66cf120ae71941cde1f016b78599c17cf497870f17de0628a20bf418300000d4b6d186c2c632a75371859000019010000707b2782239502f711fa16871f8258116c3c11d50000031f045402ee0711422734551844000080206df46ada030448d3000022bc185576a1184200007512000028da13f37520418b03f575220000633a09373b17419b18655a8859f25de209a202e900000000218f580c433601eb21a531da6dca5a330331420d593400002d52418e6c8702d923ae3ad81f084b0e3b5416890000000017f6693257ae242b0399240f03f10000688f0000116c0d2c03e0252009d003e809d66b780000075d316800003c5516a2000029310000000003c823a4000017f53c1e00000000000011c8000061e8675163180f2d169100005a8717db16b803fe1a27737a000048c000005d7175bc5dc533ae000018761f010000000057ac000021ac48b800002d4d00000000000017490312038f62b30000744717fa17cd000002c22c0d03da0d700000489700000000238d703d797903e375381800489259ae7be0070802e403a323bd17fc01ee1154045f000027ae11523b3802e1630b047203a711b503a40000000000002418765620b416a359de01fa00001cd517c23ae002c4578a000002de48b45db83b49752201c700000be6419e6ca65deb3ac5045859972372000000003ac76b7e7511000002c4278b629772df18523ae1751b315e1f1a3aed05fb6ddf42165d8b005b03e5046b5d7302fd000002d769370000075d6dce41b800000f3d669b000000003ad5630f23b517d63b7179b9752000001fad023f000000007cd3039d6d67662e555a
  | 5, 3 => 0x753a590a041d1843030a3ac702fb47f9667609b0494f11c00000488629be17f23b0c750f31617522031703104b9101e159e809e300005e0062ed18416ddc317d03b8790600007784030e184c250a000015de1f86072863250000242177db008f239848b5423202a7001d0000032411cd19310000315700002394000000d979dc000028967fb101b7042d62ac6dbf62880000000020b809d627a600000f29185c6fe017de2426169721a21fa70397000001cc04233b18750817fe17f06bb95912753111b103f02a456dd51cf759c358d06cd403e503e4239f00002399047d243441d56ce923bb418609cc74247b510cf403a80e67047b169c0000641c03a404793aca0000741f00006de65d59278366fa1863120000006b555e2859c12c0411ec17ff6ce802d803d402c972ff00003165316159f803d36d13041301c85d8b09fe00001ce807b917c364cc62b559ce0000000003d11a2d2ca0100911d6000000006dba0000239f57850000292f09d4752b02d802fa581000000000275c0000185703e35db00000386d18581f0a7534000016951cd1774623aa14bc11c3209400000000000071ed5d42020703c76dcb219d185102d348b7278a243d176d3ac96b4724353aef2dbb7525754003c9000000000b933aff48961199045a00001a7e4bbf585e6a0517f300003b3208c616a55c392128000048b1496a6cbf488d2ca502e201d1781d184d00005d5562bf62462a567e03000062a4317f3174344e5a37000003246e4d21136b6501c21f241fc00bcc240200000446000049761a1a18591841496703b1495c1850241e23950000043c0000421e74c716b800000000032217ca00a862c9593d41be243e00000000
  | 6, 0 => 0x936e0a5cebd27d80026c514be487611a8f12ac49b534fa9a48e559a995f530ae8e5c6b309e30600d8d0164a0a03d6eeb7aecb03880cc40ea04e303e830886064bee42e65a831f71d3c8d0b05ba8a44da889ef47020c2d15898ca370c4df0bf304410f813dba1193ef500c40c5012480db2692007055a82c7846305a8bfa09d83e305f451af25130f321db8155032a8f8211e996c82c726e015f419281f02fc60bac1c6847e43027cb4b589d01357c35c89cc04b911d05f341fc8a27058c8e3c442b1ee1afe0ffc0c5d07a04b4577002113ae0bda7c40198a1ad04eb1f706ab21ac1afa5f34f9e0067323e5f3882b97f00618ee9df01a3b02f40e6a816f0402c5a2083662215e9d6a306d8167038c2ff40bec8e284509317063421b236b59eca1cc19882f52d5c0c205eb122b58129564be7b1c4831e183d20917e4d6eab5b0b43045208800ae0b5147e108a64f127369353473f0930f91c28c2fcc6fe9a3147c763da1531096ad56083a0b8c0e4b40108ee1e2dd1982ed47600b9c1940d4a8366038823882e1523c2708fc8980000b627a4187c9ca2530d13823597e19ba86900be38904170463ce45708bf6d9cf5bc16395ee2f8b25a49ae41984772c94cdc682314e381e04032045c08587ef8c2f0e4008764d84c922c1701ca48fcc2389e32d2a0ce019e83fe219c5a00bfda39a093c11581710d430cf20e690e6986144f84742a370038848a07244f996ab9eaf2eac88d02b000e2359c62db1f9070e7390e66a38900b02a9d0debfb2059ea4fc2acb1e982c45ac0afa47dd47720430e666df907f0470a3f487dc08d24d2c2299dd2116627f8b4281b6870a35158b291d12fb0c5824b3a182436818e1a3017cd2fec0839723bba708ce41085c2ac1d2fcc9838e7a821626a63594c3f028026f853458f054004f838aac1ce419c367808982200d7a247827d4e6d843d5ac40ef002889c963826e0c2ab16831ac21e403368ba1027e5f4a6d79a1526f0c53543317e891368eb8fc5239fdb86d1ec22a2406049c2741d98c7ee855e11dd08b41af30d40aed9b78bc2016e0cd020b317e13fe0c16073c7290f2803f4f901799399819a4156935804e8850018c03352d2c355c16c80ee3f220bba713090e13944f04482846d117e03244e5045400eec6fcb569f39429c0ec831fb7581ad27cf3163cbe8128035645c48886089011e815c96bc252815389bab2e848628e843f517c301b25f826a18be562fab0060ca07f19c0e8604ae291c46392ec891a1832d06660b744559f17061009ac9ad17f508f4fe18156ba9341ee78d51db9f2f178e5f74e79a186062e019c23b046244ee5fd8cf68791
  | 6, 1 => 0x62a03867b1169c5aaa0001ab817da0ba6d2c05c633c2638c0be820202d600008e20000316100001180000239b000011884f7c8ba13ae0001536511d1237322c1214233051a5f340003360405ea7b016b8000689e5a6816f832030c201a95d082790c44d0f8bee471900008e060b48421471e84fe80e87d3933a010412f80000f1a19425d715c6526718c0000000c5aa6000069d830274f00bb4234470a3d88d5a8e6416ae831022ac1694239000064c4bf41a1a32020b0c91000008b688e306bc2911089930c4000042e060c6e68169a39434501ea5609800030c635f44ff00001c1a084c0003269000000010578000832340c254902b6489c0aec00008862538265c0003a352fae21c4bf78392576827f04f782228de42ae806341bf47580a98232293918320bb65b7829713ac012000046781aea00009d9800005f6d5e89391800089e0018af7800030d2892400007f947f46109d2e31c6844e04b416402c6081a0a0c032987d54e23885afb987339a20bda0db800000008458b50b1c946ca10460e1989300000000bfd87a61afa2e7000016b574bc00009ea0bab57ec4f880eace142fd611703d1000030d28ec43ac02895aba1dc000000004340deb800001de066027c806381040f4843527030bce830e10c8000000001e62ed644d3a4c00000bccf80806d5ab32c3c23d31f8428a849023009f63e405f6548182b847767e4090c0306c5dc61fc02088c008e02e850de84720732619c3234f4608727ce016e9e4e271a7c680ec045226bc3b704fd9a9108d098ccb5c8bbc3e64b0759fa9fc10268e8d948e03204842011cbf0b1698b1ac7b43d596ad2f9ae8153cab14f08448e5cc8df5102d38b56c164a2593e5c867948397db308a7e8003393730f9247716b30b8f75b2a4dcb49065f0880610401a807b08bc5ffc45700d385785fb017e046801ec4824b5080dc17fc419cbeb31512ff64d858ab1694051a5a109b097d217621e8dd0a4bae06729154be6057d03a928209f42d7e314008691dc06172bf90690f9934813d548dc89bbba4210f2ec741612d76721492bc235333203aa4ad4199047f6a868e5816431522d7badac09304a213ccb0891ac23b308148114f92045c1a3e2ea196a4d72242ea844b4bc88a002034145c9d38104fe86fc6adc966065c08549c7061283242aec9f31f333e4a3875a2297180aa20025083317f8fe85ff022fd49e084027d808493e2084a0e31bf3b4690f44109909189d5659e0cdc179c22b0560111886d833e06282a2020595f14a8222e4b56044483021f44024044b30d607e495323bf089c7b776ec04b0208a95fc1c5935f08bc22f1ffd9685
  | 6, 2 => 0x8e24894b4c0000000000020b34d5c355457b98aa86a5089210880fe03278fd011981810000073e7c50f8b338307aa0000b4629ea40fed278105343c3e78908ca8e185908f635e8000282295ea0000bf589f91ae6278c87b800005f81f2c234105a835108f022807c92390000023a82c021dc0c2818e3a4f0fcacd0cbfd218e4354e988140025663ac6164f9fc1b2067222104eb000074365a7142c006608c40c40aeb8000020c01640001b88064e906f6f5000074060000194ccb40000bd702ad800013a80000005a9ae62bc355c4e7b4809e84000011d1ef3854a8ee2797a3b25a9600000003b0f50f6107800000000000099400007c42ff411c91ac8000218c00004e508a100005fc821b87a81246000021a91fe17364f54060a92e581e00003c7844d0000074821b406585e94af56be87a5117e0b64e7ba3fe0878b02c13e82f80f1e0f0022f0bbe2bfe010500289c91166000224300000cb4a41d6a98283000029e0000023a06680001ac88e39a49a0000f8d87a900001dbc27782ac000003c90de3144000133e01e602fb063627fa5d100000654617810a000000001f48000031f000061f8e6a228b000000011cf17f29ec6b0196ba00002d0c22a1d3f43bb0001173417c84131af73384b439cc701b8566c9bf3a522bf8a4ce429a42421f03d3000003e8049261e71428000114a480800001d946be000017300d90000c9ac075000011c0687c21a02d0ab941394ae341a082883830000032f7aa932d04e5a93d08aa000022787cb001e23200004d4c30dc0c323981f020170000022482c72fbc00018a7a1260f5403720c68896638a0f34000420300012f480002a6408ae0c340000ddf13ecb04c00001f0086c00003d2ba6108bc724e6b600003dd600004e72d0b95c6d20264d206305b6114c94e0000066c000000004412bc18a851f717cc08ed06b4f9603df26ca5f580002b2000005fc9d0b01e32fd2cfac00012a7087a108669c00254734170c218c7db08ca0cd01688000470c1e0c1663a3b5a8c10f0bf0807c138eeb1c0000648986a0000af0000000f627a84ea89f701ce61b18ab804a13ca438486503ed31be48e810281a22fe086424b7000008da0308153800030a2092c5c300003de45a4417381a93c62082c14482c2047c04103b480006834000161380005272e8880f001e8474a7f54bd900008fa05fd8199894000004d6c00007f22fc8000019b96aa26ae4e710d0935f00007c260b106681c2a000000002aa116464680002c39057e031ce6404540186e68c1eb0d1484f121640e7ac10000073e011f800012785f70e8a831100000000450845535ac0001bf590e7
  | 6, 3 => 0x894e5ffc1809800088203d9e7b41a300009b7c963806208cc0aa414a807506800e2800000002d260000c301f2500008548000079f0000000000023ae64220000f8886b9a3ba07723ff8000465c5f8cb5482c55692303491c9a3f04c80024ae8c15531fa00035ad800007220000092b1f705600000d17137562be35ec07109dd82f40f940002d2d00001ecc000022b32207c8217d8000000057584663a581a160bc12df169f2f1abc8016588198b4421ac00002f700000a62ee07519474e00002204dd848440b9c0000000000003e15a9937606f20bd433a20f80000e0e4be517f205f91fd8000000083625f89a160327040a90604528000000064a236e184700008174be302c447784efa0d1845a091e091400004029ef04d309f917fe00000a3823707e13f12b5f402a0000286c0ff41cac19700002a4104e83d105361e1c8e188e10ac27e490c9c59d6c8c10a400008a000bf31e8134823f06122290fa018a00ef4de6c00001d12f901ef83bd2ab00c9807cc000000074fe0c4849e00fa0000ce70c3fc1897454c5686b900007ade2efcb42093104f086084600000066e00006b54bff26d207bc249b1338318f71c11318dc0000276c9a237fb0000e6eab8f02c90408a8a0ce900000cfa0b2c0000c3c23c07ca920084bd0000d54caef8000059a0000be48db1d6f0c2e400016a37aaa0fb818800009b7c000193c95e1139e00000003e7d490c6b80bfd09d39c802270cb6290c05f00c2816b009b00009660ce9800008aa0000000000005de0000bfc12ae2527262407f82e62d7a84eea0b02e12fbd06f49e20967417e11b08738000083c5f908ee8296301207fc0d698da081c000013c241c0000e8705e0045268d8ee2c000000030000058080047a766e0cdcbe59355412b056c00000008b7c000000000008324a0483dc97d00c00ba7c0001fa43f340cc80001d9f1aee5f3418d9cdf13fcd14800008e621ab5138180d34098a60374165800009440001242800008d25f90bf841b3000009ec000314a03ce4e7c4e780000ade7c483124cc70000006180929927a8d258d6bd00005bc62460b5b0bb200010b643e3a3a526ea224e7a180002fb51f8c21e423807bc0e4000000000000235022480ce30f6a4e827c0e3b05da11e5d674c7f13b306189df031a7e50275400041bb3f24000121f27c800000001209c58617400000180a92c13bce9d4233290a030519babb43b3f00005acdab7840a9b4e00005f089e223d17698e73ab6003f835463f7846163b4d1ba4ae2161758312509a13a5a08c5b74c01897f998a207ac02201e80744214816890cd2d280ed800031f72d18000047f09ff
  | 6, 4 => 0x1385063c17cc18d000122c09eccd710200104d70d191a835030784ea3bb43d9c10751cb0e2c03ae0001aba162a00012b11694825799440cb0000137e30f6042048c87ab63cabfdc4e7800056de038c6ae000039e4000129133d208f07e080000000832c57241784d980c5800019e0cd7530ae9ff845d4b877d041e1416d000047320c26a9696ad9ada0c001621a7a9f1e8e050d789d300013df020b023c42445fe621b09c110b80000f80ccaf04f801b445d00000f3ad37417a168f056e540444603022f9c091400847f42d020cf40003a465ad61150000000011401198e7413572fe722ac4f791f8d6e62374f9e800062b2114cf97a516061938f4243a13f83482760e7f88ce32621e623a022253e2e11d84fe0b9c2fd4a0edc8e800026f80718beb97d400f201fc45d1d8b07761ee44fd01df0000c7082bcb15900005f2213a00302c788e1155702fd08d6687528c135f01f42a8846447d76f7a077800001ee3e2c01d00e382eb00ff344548601e706171facab742162538841023c21b805df06b0c25e2bb5082000017a07c4070c00000000000000022bc23900000395341f16f0d5e1c5000009f5b24c6a9c097c0000ba413de473000016ae0f180b2c0ff80003ed913e817602ef00011f9c8e40000060c0ccc00031ab20920a44d03187a587e4b6e0dc8bc03e38080423604fd587015909ce4bd885ec35440d701f426f87e103d796b5000000000006b4230ec5fc65c2993e1862000015500002f8e4ac8000258213c22780228243360dad2f44e584767a1c8eca7bb84592fc68688c3c419b26ac7cc8180044b84745fed21f00000f5ec5cc000187508582a59209b17a1d7661085d902f58fb2c7c8b5a0d785ade0000f8797c400940ce63f284bfa012117225b37873e325f7c000136a00010a84af684350000018d6ac5d909dda27b824fcb12546e0001dcc3a0b00000174af58336273a1e30b4d191200000cb83db00008f8ce98c00002d3580c01f9d79800000011fd0bf800000000000000002fc44daeced214000000000ed8d9410ca8fea03a0000023801c27e68b42a419469c000051284732fa65fe41008000070a2274179aa47310006898be31fc8fa6017a11dbb2c74c20a441da12b0911a0001216190665f01ef4c3b015a150c805462f844f2f9e0fb8212012d0c6800019a202d9064cf5e58f6000003820000230629f2684e9a822489df2ff40c75964820c62c4acdc18f03ba08dca880000000004b800005c1047e08bc8dcc01501e863f60768c25806d2fc2481cbeb000008840cfd6834c252fa6000000003b5411a7c8017a84a600000b26ec4843183741770f8d13ef
  | 6, 5 => 0x1aa60be09bdc19608c8035895080000cae0bd44f791e308ac0000c96a1a80000039c4e88314aa0273b4f8088b4039c0000f6c17d752160000174022c47302a281d0064805d60890be6c14e0ecc0002370b3620891332955b97df13ec000424100004b6600e022097ef05200b3c000193d52707eb40002d54000000004e1a3ae2f853d79b5984588ff211040002d3134d411f4215b16942e65f74f9ba90476645f50f983d6463207b90006000092d4d1ec226854313fb34a423e800000ea6b38d7483ae0f6627dcd129f1e682aad6800045df007e22cc17b9846086a0fc800000360000a6f81e004012bda3544bf813b411320ad816ba422247d075410a97d1a59a3484a94ac2a2fca68203cb00009a940bdcb4911cd832000000003a57000086c815b000074d706a4e33846d00fa3544be4021b002e0e54ae0968d000010d890e9f8811220c918f3846c053a00003d031e268fc686a675821f0583061c5f4000030b80b48000751400e438e10db856300b60000b5e991d0bb2e61000009e36cece6760c587b799320060c28898a176c61d86a08ab83222e63ce66ac5f33ee00026c43ae6000061f80001f13000131811c4029a05c8864c10380000522152c00002c9274a00012213a6f0000aa5023047f80000000000045a7000086f0022d50d08a60a7c06d8000083a1198000077697dc57a83ccce23000008801250229aaad4b4400020e911292ed407d000064f60bec08a0e3c370a277dd12c3ad05a473e817eb467000011f12118000089a5738000472303e20000209936d0b8a5f84bfa8000000008b8146800011bb59840000000060ea7758d7968f05ce00a81479f16474a00006920000000064fcc4502f1aab4007c9a900007452484821309c63e640b94c3782c908fe0ca43bf8079061c5f180001a215836a7e855f31a2047b080c0d308c2000011280000d4f83604d48110800008a41e2044f8bfb68a4de0a9d0030108344dc8307861304fc0bbd51c88d2000000000001cd004420bad6a8291a2d10000071f80e505fe645806b8444250aa4d400000000000863c000090e00005ff036a987c83385ff40000000087408000000c2258300635310a13c139000001981f400000014400049b900005f38000044997227b7c07b8d5b000095c045f041030da1198174b14c0f12000000009f11a84000017089e508a67e581a0438813e40bcd61d2d58000068b16af15b6073403f8497029a1aa72fc8c230442c5f1b7ac000038ea0b6a10d8a9800023e04dfcb0003340f18000017e04210502000000002a29efc0b64c38c18c8fd47e3c08000002bfc0000c3393858594210433f1855
  | 6, 6 => 0x8e3c7ce43e080000001021000041b80001018000000007970e818d0495d300001968e7eaa560f1411741c7001b0000353a4ce2c2774b8b5a05f315fd8352ef9c1868446058e0a9932ecf488d8a4df000011c208bc03dcc9000c70000038441202c7908200002f19958088735e800004010fe68ec8bfb0d5d0792de9800004559a002214b570be4000000020dfb7a1000061e4f8416aa0436a05286409c28c86b05a3fc0795a33c480642300002d30e9e00000a2075a45a4c3b2b7362d1411fe0a91cff096400002318000c52456096050034322f0ea81de845997da90b02270000936809890382805300a0000000047d06445fd11c14ff1993a00589ab000023fc27d91ca02c7062217c264e9f1f0000b010c8496a911ac5bea8492a1b00000000bf5341f0648b06000047fd308406b000003ab3f9c353819b8000080a35861cc02ba000070440000d790799368a0cc9682000035d4f84800007f80b34f98a00605b011d4bf404b4979e8eac00000000f4090585c3045dadb608f013d00008ffd08d16150b8546ba481400000000f07054c6b89ce3744410600e781cf638a1098000000026f4000000000003c4211f4166a1122bb60b6887880000858072c1523f774842000095c09fd000106bc116aa8400005f5c000000001d40000b4689c38f00cb98234b48e00005f80aeb16530424356c55b000020be00020d2000000006844174bec90f728afa0d28403a27b25b09b290dfc5de5a39a458213059ac76000000002a600000000043f255c2ed82139fa70000017800031d4000035e10dca93627305fd0479210a759030d0205c2bb060d06dc8f81ce5000000009b480002d665fbcc3c842d275c7f1d60083363f1611a00000000054611d800011f5059a64b5d2c8000053f367506916a201b12c399cac8120001457d0d5c18e01d26bb444134b809789254000020d094400020ce8000000000000000297000009f854108c244ae01f42f384612fce5f10951936000000b8d6132414089600004f5800003a2de5c3d49cd500011f2410c83060586000000002c93e5e41ac109077500002a1400002bf9ee20bdc000040a63d8000000004720000113a6a605de00000001ab580001a0eb00c90d186a74b60c6000000002bdc0000ae8000080120bf000046fe05d247a816fcf7275928e88152423a75a210d81930214006a0c0d57309d6046a0b267a52a77976c000000009fd830cec0cbf6240c181c35e800034781120000000013583e4e984819844be74b2224168d82dd047d12c0bf1846313c20000c3735563dca4d486aa043534624f3c1ee889b05b6032e0c600002cca5f3417900e5
  | 6, 7 => 0x23228408000000011d39f1f322c7c84bf689f97b20000023202e99afe53558f617e813840bf6570800034626710000000008229f89780752613b800009a1254508aef51e0e00000118b266810713b868d6a1004ff95890856f5a80000000483a275632ac1a713b0eb9c0671cc7000106920d6a5a0937c7c584e94e96526ad1dc14812a2000010c811e03db00005930000487c8ff80000000192e090661b8000006930a8358818d1f04070a273dd12c58400000309220800032400ad99f84c821abc0001d0518731a84000264a842e0a1c0be03d4a0dc8230ee1816200007bce0000221a39b00005f78d3f17f5085800545cb02e3121e5ffc0001863000158f211f96b830d8115c00017db08f680e4b5f8a0700c40c64235004b00001ef13f780000f1e032819415cd1242098c0e717f053a6c39595b21141a2698ed9b701c92fe0382c0001f3e2ba2c584103a508087506856b78491062c2e9400002e9994e0000b4b1f1b0001066c10d82a0472200020d9079903b0998417416af3df7d43c18e892400872b5800017ef06049020000029b0000e57022117d326fc082c000190800001e180005db02534e80c036844d0796735d08280000cb611b44ea800030d87bac2aa01de
  | 7, 0 => 0x5e0196899a033c2790139414d10f71056246c24493db27ac000032c000010ce00000000eaf0cfa112c86eb1f20cac4f2018d0eb300000ab4000020321a604b054684e724640bcc0004f7d00be0c7c4a008320000192c43301d2000012f47c98c3a10f809fc185888c9eaa0da403e8c1f25140000ae7047a0000000009800000000090c1758041005627400000c1108d003246bc000000a427e8bec13460f7630a09e5000004920ca400001ef0b241f3c4e405a527f624dc014805706180140000000000000000271000015c230fc864005c102800000fe866a26e0017861d93f674ea0c880000fa204b800007c417f51154000000008110f7a5f4c51a08bd05aa00d400000000000285c000085200f6282848783150000249402d032d0000013c94600610cc60cb4186079121b6163c43a000027d211c04888023062a0cc9ab38412049c081c10902c9062401b887b80cc04e04f58868893b13f8000022901371f4a00018ea97e6003801b8000011f02b400000000050269409a4505000014640b1c13b00f9177a4f3800000d404c2576c00000000f1c437c226825d0d72000000000002788015c3230e8d089e08cc01800001d3a00003218000049400009ec093c12760000757008000000b7c0fa026a08fa10546ba0479062c0cc8125844f08ce047802082016aba11cc000012900004468000082800000ba07d380d805ec0868000000000f648bc209000008b04398185000000004dd0036037906684d0861080002fb243a8140137e13b61f388654f65022843dc40f13e901da015019e02e50cb048f4122067e1d6c0c7048f47e92ff43adc069844806240cf419006411d6cd5345740aa804c24304181845f252e0c2c139004904fae9b0220ba4527e20afc0e9b57606341e2818d890501c2086a7b793ee1aee0cd09a30890175c43f002bc7d406581954bf6813f04c0275c19b885f122401382358568046e07f09a1089c138e0b4c48e007a12023e187db02c9055c0c8822986791d14289087184571d1413409ea091d186cd5d049b066c13d60c942b1806a08f0133c09d8ac3063813d0352826227da011c14490cb2788119c4993544041e08400368a0d06024fa887e0317060209b40330a178f940160084882a05b210b832ab1db21ce01709e900f91fe201c002e97c9124211702608f9801f209300790fb406640c94153064400821f1c51213c204da037c49b040107620e983e3890e278a091819490ce08ac001c03e811a107a13f426c00fd1f1a4fb402586780b3c09ac608833f1ae05fac75d8064009a28249f682a001fa004c18c864121ca0aac506831101c6571076013f7
  | 7, 1 => 0x56a09a403d865108c00368000000000b64f7c000046701cc014c000000015200c6c066807327ca24a4175824914241178000055500000000874025a1d6443bc0000e8d15240c4816992870674012c137885f08a608e49ed005e06502144be7821b00cc2250131831200000a30337844413e81240aeb82161082116c9f610e8002419985ca04381ac80c1032902e9000024fe3fd00e005340174000026613cc1934444005f04ea11d42278041008a00008670ad4000008403cf0f8900002814162844d21e443e810f83120000000006882de1f1c09fc19000d10000e9bc189856600e201bc12982e4000028ec061821608e607e09f402dc1d362ee418a089821c607c01530304180c19a000002580cf809f87c503341592081803404fe08960000000006f74b81148607850008c60cb0000000001000000000045d127801d4420000004ac242cafa000000ca1930064807101de1e4c7de067a0cbe000000001ed0602106048690dc00a20ca400013650c9e3004000033704433df006e828401fa0a48236080f00f811047d20058049813a800007ea050c03d810d800005bc00009b080e60000010802182db000013a887a02560ff613042240d7510044b6c026025f0000203010b832a04520cb8000046c00000000000066c088e0000000083908aa3ed800012340fae43e98e5844821da20e822182492fc628c8224004b12740c087d993f20000094c49b8109082a2050bff8ea405e200007578000061e0a60188832a00c0019440f032e00000a643fc806b14433d2c139806d00001efc40c820f065c017445d00600000000003c892f063c316c000093300ee00006b447f0084e097c76e3a4f008e1004000000027a40000870013127e2247c18682dd08021f04000026d000049c802e0000040422b86b9893204ea000022f47e1052413bc00015ea09e8c7087df10d663ca0e106f90000
  | 8, 0 => 0x132432724c4470013b13d2e1e7341387a4351b000009bd3500124ca8474d91c4295a5027400069
  | 9, 0 => 0x0
  | _, _ => 0
def CVAt (s i : Nat) := fld (CVD s (i / 512)) (CVW s) (i % 512)
def CAt (s h : Nat) := probeIndex (CBAt s) (CVAt s) (CBM s) (CVM s) h
def cutHintAt (i : Nat) := fld (HintB (i / 128)) 41 (i % 128)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_18 roots_18 5 s ws hint
  | 1 => checkCutEntry dom_217 roots_217 7 s ws hint
  | 2 => checkCutEntry dom_398 roots_398 4 s ws hint
  | 3 => checkCutEntry dom_428 roots_428 6 s ws hint
  | 4 => checkCutEntry dom_450 roots_450 8 s ws hint
  | 5 => checkCutEntry dom_451 roots_451 9 s ws hint
  | 6 => checkCutEntry dom_461 roots_461 6 s ws hint
  | 7 => checkCutEntry dom_475 roots_475 5 s ws hint
  | 8 => checkCutEntry dom_478 roots_478 6 s ws hint
  | 9 => checkCutEntry dom_486 roots_486 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let q := CAt s h
  decide (q ≠ 0) && ((q - 1) % 64 == h >>> 26) &&
    checkCutByIdx s ws (cutHintAt ((q - 1) / 64))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_487 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_18 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_217 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_398 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_428 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_450 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_451 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_461 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_475 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_478 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_486 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_487 goalM u ys) : RunD dom_487 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_487 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 18 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 18 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 128 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 64 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_128 : ∀ i, 128 ≤ i → i < 192 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 64 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_192 : ∀ i, 192 ≤ i → i < 194 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 192 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 194 → Z 4 i = true := (range_split (range_split z4_0 z4_64) (range_split z4_128 z4_192))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 64 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 64 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 64 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 64 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 64 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 64 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_448 : ∀ i, 448 ≤ i → i < 512 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 64 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_512 : ∀ i, 512 ≤ i → i < 576 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 64 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_576 : ∀ i, 576 ≤ i → i < 640 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 64 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_640 : ∀ i, 640 ≤ i → i < 704 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 64 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_704 : ∀ i, 704 ≤ i → i < 768 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 64 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_768 : ∀ i, 768 ≤ i → i < 832 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 64 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_832 : ∀ i, 832 ≤ i → i < 879 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 47 832 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 879 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_64 z5_128)) (range_split (range_split z5_192 z5_256) (range_split z5_320 z5_384))) (range_split (range_split z5_448 (range_split z5_512 z5_576)) (range_split (range_split z5_640 z5_704) (range_split z5_768 z5_832))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_320 : ∀ i, 320 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_448 : ∀ i, 448 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_512 : ∀ i, 512 ≤ i → i < 576 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_576 : ∀ i, 576 ≤ i → i < 640 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_640 : ∀ i, 640 ≤ i → i < 704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_704 : ∀ i, 704 ≤ i → i < 768 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_768 : ∀ i, 768 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_832 : ∀ i, 832 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_896 : ∀ i, 896 ≤ i → i < 960 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_960 : ∀ i, 960 ≤ i → i < 1024 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1024 : ∀ i, 1024 ≤ i → i < 1088 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1088 : ∀ i, 1088 ≤ i → i < 1152 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1216 : ∀ i, 1216 ≤ i → i < 1280 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1280 : ∀ i, 1280 ≤ i → i < 1315 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 35 1280 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1315 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_64) (range_split z6_128 (range_split z6_192 z6_256))) (range_split (range_split z6_320 z6_384) (range_split z6_448 (range_split z6_512 z6_576)))) (range_split (range_split (range_split z6_640 z6_704) (range_split z6_768 (range_split z6_832 z6_896))) (range_split (range_split z6_960 (range_split z6_1024 z6_1088)) (range_split z6_1152 (range_split z6_1216 z6_1280)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 325 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 320 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 325 → Z 7 i = true := (range_split (range_split z7_0 (range_split z7_64 z7_128)) (range_split z7_192 (range_split z7_256 z7_320)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 26 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 26 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_487.map (· &&& dom_487)).sublists.all
  (rootCheck dom_487 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_487 roots_487 goal_487 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_487

theorem low_487 : Lower dom_487 roots_487 goal_487 10 := S_487.noCircuit

def dom_488 : Nat := 0xffffffffffffffff
def goal_488 : Nat := 0x5f50f0f15d51d1d
def roots_488 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_488 : Lower dom_488 roots_488 goal_488 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccccccccccc, 1, 3)] (by decide +kernel) (by decide +kernel) low_487

def target (x : Fin 6 → Bool) : Bool := (429265896948964637 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [9, 8]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 0]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [14, 13]⟩, ⟨.not, [15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_488.testBit r.val = true →
    roots_488.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_488.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_488, Avail mask256 roots_488 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_488 hfan 0 roots_488 roots_488 rfl hsup0
  set out := (execN C.gates roots_488).getD C.output 0
  have hout : out &&& dom_488 = goal_488 &&& dom_488 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_488.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_488 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_488 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_488).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_488)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_488).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_488 &&& mask256 = dom_488 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_488 = goal_488 &&& dom_488 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_488, hd63, hout]
  have hncT : ¬ IsConst dom_488 goal_488 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_488 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_488 roots_488 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_488, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_488 roots_488 0 roots_488 from rfl) hwsD
  have hL := low_488 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126797__k11

theorem PEqualNP.Outside.V_meta_126797__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (429265896948964637 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (429265896948964637 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126797__k11.upper, PEqualNP.Outside.V_meta_126797__k11.lower⟩
