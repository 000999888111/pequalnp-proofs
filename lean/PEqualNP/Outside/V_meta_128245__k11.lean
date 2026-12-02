import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128245__k11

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

def dom_45 : Nat := 0x11111111
def goal_45 : Nat := 0x11100010
def roots_45 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_45
def pairsG : List (Nat × Nat) := [(12, 28), (16, 20), (8, 24), (16, 24), (0, 4), (12, 4), (0, 24), (0, 20), (8, 28), (16, 28), (12, 20), (16, 4), (8, 4), (12, 24), (0, 28), (8, 20)]
def r1sG : List Nat := [0xc, 0x10, 0x8, 0x10, 0x0, 0xc, 0x0, 0x0, 0x8, 0x10, 0xc, 0x10, 0x8, 0xc, 0x0, 0x8]
def r2sG : List Nat := [0x1c, 0x14, 0x18, 0x18, 0x4, 0x4, 0x18, 0x14, 0x1c, 0x1c, 0x14, 0x4, 0x4, 0x18, 0x1c, 0x14]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xc0c0c040404]
def goalM : Nat := goal_45 &&& dom_45
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HBW : Nat → Nat
  | 3 => 3
  | _ => 0
def HBM : Nat → Nat
  | 3 => 0
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x4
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
  | 3, 0 => 0x6
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x88880004400440202020201010101
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xa0ab5252421dbde
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xe7cf634ddfb3204c
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 29 (i % 128)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_45 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_45 goalM u ys) : RunD dom_45 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_45 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_45.map (· &&& dom_45)).sublists.all
  (rootCheck dom_45 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_45 roots_45 goal_45 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_45

theorem low_45 : Lower dom_45 roots_45 goal_45 4 := S_45.noCircuit

def dom_120 : Nat := 0x5050000
def goal_120 : Nat := 0x1040000
def roots_120 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00]
namespace S_120
def pairsG : List (Nat × Nat) := [(16, 24), (16, 18), (26, 18), (26, 24)]
def r1sG : List Nat := [0x10, 0x10, 0x1a, 0x1a]
def r2sG : List Nat := [0x18, 0x12, 0x12, 0x18]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x1a1a1a121212, 0x1a1a1a181818]
def goalM : Nat := goal_120 &&& dom_120
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HBW : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 0
def HBM : Nat → Nat
  | 2 => 0
  | 3 => 0
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x2
  | 3, 0 => 0x2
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
  | 2, 0 => 0xd8
  | 3, 0 => 0x1b
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42e2d2
  | 3, 0 => 0x393388d2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa00000101000008080000050000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x9696
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 27 (i % 128)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_120 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc, 6)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_120 == dom_120) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_120 goalM u ys) : RunD dom_120 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_120 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_120.map (· &&& dom_120)).sublists.all
  (rootCheck dom_120 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_120 roots_120 goal_120 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_120

theorem low_120 : Lower dom_120 roots_120 goal_120 4 := S_120.noCircuit

def dom_128 : Nat := 0x5050505
def goal_128 : Nat := 0x1040004
def roots_128 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_128 : Lower dom_128 roots_128 goal_128 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5050000, 8, 24)] (by decide +kernel) (by decide +kernel) low_120

def dom_181 : Nat := 0x55550000
def goal_181 : Nat := 0x51540000
def roots_181 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_181 : Lower dom_181 roots_181 goal_181 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x50500000, 16, 20)] (by decide +kernel) (by decide +kernel) low_120

def dom_186 : Nat := 0x55555555
def goal_186 : Nat := 0x51540054
def roots_186 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_186 : Lower dom_186 roots_186 goal_186 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x50505050, 0, 4)] (by decide +kernel) (by decide +kernel) low_128

def dom_187 : Nat := 0x55555555
def goal_187 : Nat := 0x51540054
def roots_187 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_187
def pairsG : List (Nat × Nat) := [(14, 30), (12, 28), (0, 2), (16, 20), (26, 30), (8, 24), (16, 24), (0, 4), (16, 18), (26, 18), (10, 2), (26, 24), (12, 4), (14, 6), (0, 18), (16, 22), (0, 6), (0, 24), (0, 20), (10, 30), (8, 28), (16, 28), (12, 30), (12, 20), (16, 4), (26, 28), (8, 4), (12, 6), (12, 24), (10, 18), (14, 22), (10, 6), (10, 24), (16, 2), (8, 2), (14, 28), (26, 22), (26, 2), (14, 4), (14, 2), (0, 28), (8, 30), (16, 30), (0, 22), (10, 28), (8, 20), (12, 22), (16, 6), (8, 6), (10, 22), (8, 18), (12, 2), (26, 20), (26, 6), (14, 18), (14, 20), (10, 4), (14, 24), (0, 30), (8, 22), (10, 20), (12, 18), (26, 4)]
def r1sG : List Nat := [0xe, 0xc, 0x0, 0x10, 0x1a, 0x8, 0x10, 0x0, 0x10, 0x1a, 0xa, 0x1a, 0xc, 0xe, 0x0, 0x10, 0x0, 0x0, 0x0, 0xa, 0x8, 0x10, 0xc, 0xc, 0x10, 0x1a, 0x8, 0xc, 0xc, 0xa, 0xe, 0xa, 0xa, 0x10, 0x8, 0xe, 0x1a, 0x1a, 0xe, 0xe, 0x0, 0x8, 0x10, 0x0, 0xa, 0x8, 0xc, 0x10, 0x8, 0xa, 0x8, 0xc, 0x1a, 0x1a, 0xe, 0xe, 0xa, 0xe, 0x0, 0x8, 0xa, 0xc, 0x1a]
def r2sG : List Nat := [0x1e, 0x1c, 0x2, 0x14, 0x1e, 0x18, 0x18, 0x4, 0x12, 0x12, 0x2, 0x18, 0x4, 0x6, 0x12, 0x16, 0x6, 0x18, 0x14, 0x1e, 0x1c, 0x1c, 0x1e, 0x14, 0x4, 0x1c, 0x4, 0x6, 0x18, 0x12, 0x16, 0x6, 0x18, 0x2, 0x2, 0x1c, 0x16, 0x2, 0x4, 0x2, 0x1c, 0x1e, 0x1e, 0x16, 0x1c, 0x14, 0x16, 0x6, 0x6, 0x16, 0x12, 0x2, 0x14, 0x6, 0x12, 0x14, 0x4, 0x18, 0x1e, 0x16, 0x14, 0x12, 0x4]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0xa0a0a020202, 0xe0e0e020202, 0x1a1a1a020202]
def goalM : Nat := goal_187 &&& dom_187
def NN : Nat → Nat
  | 2 => 1
  | 3 => 10
  | 4 => 145
  | 5 => 237
  | 6 => 35
  | 7 => 2
  | _ => 0
def HBW : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 7
  | 5 => 9
  | 6 => 7
  | 7 => 2
  | _ => 0
def HBM : Nat → Nat
  | 2 => 0
  | 3 => 3
  | 4 => 63
  | 5 => 63
  | 6 => 15
  | 7 => 0
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x1
  | 3, 0 => 0xc8a044
  | 4, 0 => 0x6c1046d4c304040408604001041604000061d8c25d0c1acc908022c1000813f6a9d18258d82021008206426080a360860c325c7891400007
  | 5, 0 => 0x54a830c60a05060060a03860247e4b8202e239b8040206050182e030c0881c12030860a0a020580c2d008102210100140e0b01004080a1b02c390f8b8380a030402844038000012
  | 6, 0 => 0xa01000108d080c085201800304
  | 7, 0 => 0x2
  | _, _ => 0
def HBAt (s i : Nat) := fld (HBD s (i / 512)) (HBW s) (i % 512)
def HVW : Nat → Nat
  | 2 => 1
  | 3 => 4
  | 4 => 8
  | 5 => 8
  | 6 => 6
  | 7 => 2
  | _ => 0
def HVM : Nat → Nat
  | 2 => 1
  | 3 => 11
  | 4 => 169
  | 5 => 276
  | 6 => 40
  | 7 => 2
  | _ => 0
def HVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x1
  | 3, 0 => 0x804a73950612
  | 4, 0 => 0x25006885230018348783002e007452000600174b004d00004c190a210e159063813d6e405d45867d0d0000720076663f67591b0149006f7f118d29608f53008e3220003c6b690058483b040036002d3889847c2c0757618a7182104f00227e006400140b652b0516005b0079542400025f003a1f037313088c4641355c556d0f421d7a0931886c4e12373e910c50282a2f1c47397b277833624330265e701e5a8077441a6a56518b754a
  | 5, 0 => 0xc0534d83c4a0ea00eb0040110000093dac1d04ad107159006200001cbd419e2e2318ec00984c00008ae3e8000e9fe91eafccbc9b03073450b600748c6a61221a369d3a868d376cc9e45747de480000cf00707381008e0033caa6687dbf000088008fb227c635d8e2b4604e87a72b42000049e59990026bb05b0078c8004ba524b500be0a0029e777b9006980ab56382aa167df82d563bb66e61f94450000001b46d61528db1496d005a23f0600000000d11264304a317b0f00cbc17eda7c008bce262c1700c3aa25dd5c79589700853c89d93b2d92443900722f9c1376e06f915ec5cd0d207fdc937a51b15f00a8a3e10184d24fd42175083e0b6d6ebaa4d79a165aedc2b75d52551932b865b30ca9d3ae43c75495
  | 6, 0 => 0x1204f1ce71901f6c079754561334024322302250b44200459a19d80028c850
  | 7, 0 => 0x21
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 2 => 18
  | 3 => 32
  | 4 => 39
  | 5 => 46
  | 6 => 39
  | 7 => 32
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x2c3d2
  | 3, 0 => 0x8cc130f4b6ed30c400b8e0c3017a2b438d1580f400f580c30125eb0301620013017ac4030125e0e3
  | 4, 0 => 0x9319d9f4016e4ba3e802dd892f900463e586200930180d401464b03e802daf3e31005e68c0fa5b92c130f5011580c048024c63e59004960381200b6c930c4017971f188024ac3e0900304c346200bd6181f4016ec4018802dc980ed004960986a00c36ec40401464a62c802db03e31005bb1260200b700b0c400c0f8d18802dc93e4d00468ac0620092c1305401564c060802db8603100498cc07200931961f4016e4bb4c802cc960990049607c6a0093018014015d81f04802ab04c31005b767c6200b75a4c040124b0e048024b03e1500303e340a00b725d9f401253161a802dc980390055607c6200b1564c04016cf961880181f1805004078c06200b6c0e0c4012603020802ac9607d005bb125c200a3262b040125f30048024c62c39005c607c6200bd0180c40124f961a8023416099005b66c0fa00bd260304012603560802dc92439005b80305200bac0f8c4016d80e18802dac3e31004060301200b6c108c4b7262b01ea024c67cc1004980c0120092c0f894016e4c006801e303e3100589301e20092c0f90401258260e8024c560350055927cb200b715a0c4017981f1880249f2c05005b5c7c62009301e164011a03018802db03e11005bb101b2009ac0f8c4016e4c5688024b5607d004972c0fa009319d1f401263406096ea303e31405993158200607c602401624c004802d961c3123304c7c6280bc98b0c40119826188024c02c0900498cbcfa00b724a0e401624bc3e8024bb727d00498cdd820092e180240098b0c04802dc93e55004b92c0fa0092f0f9640178f96188023303e31005b7cc06200b1263404017981c188024c6567d0049767c1200b7424bb4017a49f2c802dc93e4500498cc0fa00b0c0f814b6c131918a024c68059004d927cb200af5581f4007cb0c048028b04c3100498ce182008d160b0401193161880249f2c09005192c13200ad263404012603000802f346099005b80c06200bd1580c4
  | 5, 0 => 0x498ac13025014a4c66099405b952581f50182dc980c14000b726030401624c6607d405b92c0f995015a4c66099405b6098f8c5016e49f2c31404960a8f8250002db04c3100498cc0f9650186dc93e5940009318f9640002dc95e7d005ba9262b05016e4b03e75405b9301802500024c56009005b93158245017e4c6607d40498d158265016ed498ac1405b92c1306500024b04c350056931981f5016e4b03e49405bb12601f5016e4bf607d405b68c130c5016e4bb3e65405b931582550182db03e31405bb12603050002db03e310049607cb8250002dd89301005492c13025016e4bc607d405eb6c0f8c5016e4c06cc1404960992025016e4b46099405b607c6065016e4c03e5940498cc151f50002dc9607d005bb0c130c5017a4b04c314049607cd825016e849606d4000b7260164016e4c56031405b92c0f865016e49f3259400092c0f8d4016da303e31405b931a030500024c68ac1005b9b2581f5016d81f18094000b725c30401258b03e09405092c0f8250002da62c31005b92d181f5016e4a63e59404960986025016e3304c31405ba925824501263303e5d4000ab25826401524c66099405bb0c0f8c5017a4b03e31404960b4f825016e4bb607d40498cc132450002dc9767d005ba92582550186dd8607d405ba525826501263303e6d405b927cb12501263304c95405bb12581f5016d81f2c3140498cc130d50002d9f2c31005bad258265016e4b6607d4049607c6025016e3303e31405baf2581f501424c6607d4000ab2581f40182dc93e59405fb6c0f8c5016e2b04c314000b724f964016e4b03e5140498cc130c500024b03e05005b92c130e5016d8223e3140009301e304016e4c36099405b931981f501263305a7d4058ab25826501263303e6140498cc0f8d5016eb49607d4054a3258265016e4c16099405b60a8f8c5016e4c0606d405b992581f5016e49f2c09405ba3258265016e7c9607d40498cc0f8c50002f304c31005b931d81f5016e4b03e39404980c0f8250002dc56031005b9319316501864c6607d404a92c0f8250162ac9607d4000b72580e40002dc9587d005b931581f500024c06009005bb124f965012581f3209405b92c139f5016e8496065405b60a130c5016e4b04c6d405b607cb8c5016ea304c31405b932181f500018261809005b609920c500024bc607d0000bcc0f8c401258263e09405b92c14265016e49f2c51405b607cd8c5016ea496099405b609928c5016e4c63e59405fb724f965016e4b04c0d405b930180c50126340607d405ba72582650002f49607d005bb5258265016d81f1829405b92c0f9b5016ec49547d405ba0c0f8c50186dc980c14000931a0304012582d3e6d40009b2581f4016e4b04c354000607c602401263303e654000b75d81f4016d826182d405b92c141f5016e4b1607d405b927cb0e5b7258263e31805ba92581f5016d82d3e3140008cc130c400024b03e090000b724b0e4016e4b04c2d405b92c130c501263304c7d405b92c0f835016e4c46099405b92c0f9e500024c66099005b92c0f985016d8261821405892c13025016e4b03e35405b931a2b05016d81f182d404e931981f50186db03e3140008cc0f8c4016ea494c59405b9301819500024a62c09005b93098265016e4b03e2d405b92c0f8c5016e4a64859405bab25826501824c6607d4000931981f401263304c8d405b927cd9650002dc97cc1005b9299296501624b03e09405b931580e5016e4c586c1405893198265016e8493e59405bb12569f5016e4b04c654049607cb025000249f2c090000a3258264016e4c582c1405b80c0f8c5016e4a62c31405bab2581f50126330527d40496080f82501263303e094000b70180c400024c64c59005b92c0f9a5016d81f3231405b9301e305
  | 6, 0 => 0x16e4c0607d405b9301825b92c0f995016d8261896e4b04c7d405b92c13200b6c0f8c4c16e4b03ea02dc9607d2dd892c132db92c0f825016e4a62c96e4c660996dd892c0fadb92c0f965016e49f2c96e4c6607d6fdb92c0fadb93158265b72582a3ea02dc98ac12dc9607cbadba925826501258260496e4b04c916dc9607cdadb92c13255b7424b03ea024b03e092dc9609862db92c169f501263304c96e4b03e3170db92c0fa80931981f4
  | 7, 0 => 0xb7258264b72581f4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x2aaaaa8055555050aaaa222355540156aaa802855550011aaaa000155515552aaa000055505550aaa0aa0155414142aa8000055445544aa88aa0155111112aa2000055115511aa22aa0154444446a88800055105510aa20000154015556a802a8055005000aa00220154000002a2a2a2a54545050a8a8000151415142a002a0051515151a2a2a0a1454444468a88028d1510000a2a0a2a1454141428a8000051115111a222222344014402880000050555055a0aa00ab415141528282aaad0505050a0a0202141400142828000050105010a0202021400140028000000445544558888aaab1111111222200004400440088000000455445548a888a8911155552222222244444400888880811110011222200004440444088008801100000020202020141414142828080850500000a020a021400140020282028404555502aa02aa0404040402aaaaa8055005500aa0000014001400222aaa804400440022aaaa00440044002aaaa80050055000a000a000155540002a8000005151
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x3dfffb7ffffc5fbde2f8c4fa5be0bb5bd87bde6c3fefb7fd10c234c80c9f2f720184219019045ac44308d320327cbdc80610864064116b1effdcbf7fb60f8ce0180018010005087bff72fdfed83e33f7fee5fbfdb07c678be103e16b00e84e0180018010005087bff72fdfed83e33f7fee5fbfdb07c674fc843e78820b8460180018010005087ffffffffffffffff7ffedfffff17ef7b0f7bcd87fdf6ffa0184219019045ac7bff72fdfed83e338060006004001421fffdeff7fb7dfadfdffb97eff6c1f19e2f840f85ac03a13d07ac4683da0346500c000c0080028439fd287cfd641f09e2f840f85ac03a138060006004001421cfe943e7eb20f84f9fd287cfd641f09aecdefce5df7f1ef45918994b3c16296b037bc1877df47b820046810093e0e60000840201208148559ac598b9a060468b2103216300c00c0000000000000002ecdefce5df7f1ef581bde0c3befa3dcab358b317340c08c00000000000000026c8cdca59e7f1cf08011a04024f83988b2103216300c00dfe7bde6fe6fba53a2c840c858c030034010800031802004000000000000000000000000000000022c840c858c0300340108000318020048b2103216300c00c00000000000000057f29dfbe32fefddfffef7fbfdbefd6f4fc843e78820b84601800180100050853f210f9e2082e118060006004001420b037bc1877df47b9606f7830efbe8f73fcfffcffdfff5ef581bde0c3befa3dca037981877c245a900462010cf048a504008d020127c1cc0001080402410290a035881073404089406b1020e6808110000000000000000401080003180200574defcde9cff3ff261ad79b039be5fe4030843203208b58ba6f7e6f4e7f9ff964dcc8d6986038c2a994e99d197e7ee7fff7bfdfedf7eb7180b5e0c0a6f83d83016bc1814df07b1fe7ffe7fefffaf784008d020127c1cc00010804024102900000000000000001fe7bde6fe6fba5380000000000000007f9fff9ffbffebde10023408049f0731fe7ffe7fefffaf784008d020127c1cc08011a04024f8398ff3def37f37dd29dde7b966fe6c1a11aecd6bcc5cd770a7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x1f6b3f8cb97f65bdfff7ff59fffffbfbffacfeb2effdb7f7ffffffffffffffffffbffacfffffdfdffd67f5977fedbfb7dacfe32e5fd96f7fffffffffffffffdf6b3f8cb97f65bddfb3ff59dfffb8fb3d24fe32a5fd10f77ecffd677ffee3ecf493f8ca97f443dae6fdfbffa7bef775c8cbe32e4f596e6b9bf7effe9efbddd7232f8cb93d65b9d790374917fe18fb2d206e1225fc10f75e40dd245ff863ecb481b84897f043dd790374917fe18fb2d206e1225fc10f71ca65fbe7decf3dc3000b84893d043986001709127a08730c002e1224f410e618005c2449e821cfeffffff77fefbcffdf7ff58effdf39b79acfe30c5f9863776cffd633ff6c26c2000b84013c0009dfb3ff59dfffb8fbbf67feb3bfff71f77e49fd655ffa63eefd9ffacefffdc7d9e927f1952fe887bbf67feb3bfff71f77ecffd677ffee3ecf493f8ca97f443dd790374917fe18fbaf206e922ffc31f618005c2449e821cc3000b84893d0439fdfffffeeffdf79ffbfffffddffbef3ff7fffffbbff7de7eeddffff67feda4fddb3ff58cffdb09bbb24feb08ff9213776cffd633ff6c26ce493f8c217e400dd590374807fc109bab206e900ff8213610005c2009e0004c2000b84013c0009fdffeef6edcdf79ddadf9dedda93ef2ab1bf3adba1279c55623270830246188840006000048001108000c0000900023efffe7fffedfffbadd9fcacefdbdc7553b9b1ef9fb73ceea72062922f6c31d44a40c4244ad821aa9c818a48bdb0c755390314917b618ea25206212256c10d54e40c5245ed863a81000884891904310200110912320862a32062900f6821148930029cc0093d911220000980125b02244000130024b6004000002200410c00800000440082181026005310002382616d80e6ad017784f7ffd1effb0fffd80800000440082183cfff47b76c2fbc679ffe8f6ed85f78c71acd020c109861166cfa1433616c2234b7e47b7680fbc2286fc8b6e801e704a37341cd1b0a691946408100161042230b6c0735680bbc2616d80e6ad0177844098014c40008e0904a6039a3404d210000000000000000412180408d013080
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x8c10349102481010e1030a1030a1020a101061030610206101051030510202103021020210100003000020000100000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 31 (i % 128)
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
private theorem wireChecked_96 : ∀ i, 96 ≤ i → i < 98 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 2 96 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 98 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 wireChecked_96))
def wireS (i : Nat) := if i < 98 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 98 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 98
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
  | 4 => 9
  | 5 => 7
  | 6 => 3
  | _ => 0
def CBM : Nat → Nat
  | 4 => 31
  | 5 => 63
  | 6 => 3
  | _ => 0
def CBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x0
  | 4, 0 => 0x9362942e0a178140e2907836024601804020c80020080803958040f0083838300c02607
  | 5, 0 => 0x4450818d21070e6c631a610810227cbac800010d02045ab889e7821a04c820e040a390441012d144811c3e10706102870a0a602021408312
  | 6, 0 => 0x8b3
  | 7, 0 => 0x0
  | _, _ => 0
def CBAt (s i : Nat) := fld (CBD s (i / 512)) (CBW s) (i % 512)
def CVW : Nat → Nat
  | 4 => 11
  | 5 => 11
  | 6 => 8
  | _ => 0
def CVM : Nat → Nat
  | 4 => 145
  | 5 => 225
  | 6 => 9
  | _ => 0
def CVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x0
  | 4, 0 => 0x11d23c5e21500081e1d99b37207f08524a792ee0000d1720005a454000000938aa8005d8274b984e0002020db0a054000a51cd28e4e4eb8a891c00147bbc1565887cc2c05c7f897c4e4964209c11f6d86cc1f02000044c000002661d81e965138000000b924507cab91d0925400004f084418000000910ba3f1196589bc9f9477ae4c99236e53c86c0004c09e00083c012ae9440c08903c49a1809001818c1210f6dc16606b5e05a164880360281f0910004bcd049905508c4ea118316b2970813290aa5081440b
  | 5, 0 => 0x147020050584ae0002f2bd2880849005b156000a492a210504140002445109700000a00000132098444ea8763e02280492d24c0414083c000000920006ec000321034a25980001e00044080c232e416c29870802000a2804180000871670d8000830b325e4e800026052060000001461cc950260001002d87908cc4c000b623057c03a670b62240900325c4cc7c89709c5e8b5076000000a2471128df0a40762fa1c01984e05e1cdbd84f09c5442b4391384785480009c5059616d110448001152020000002409623a150a712e0013785e2a85dc00000282c08a68522de2b033800000d441589f02c2c9850470f01e44711b01c1b0498a517e96c0b0aa0b21108e94010246896b4d2ca094b18220a8a98a701a2224c83f09e07418c38036066790b99230c60c4858b8212428058093d8478b1846
  | 6, 0 => 0x4e8a64b98e0054006cb3
  | 7, 0 => 0x0
  | _, _ => 0
def CVAt (s i : Nat) := fld (CVD s (i / 512)) (CVW s) (i % 512)
def CAt (s h : Nat) := probeIndex (CBAt s) (CVAt s) (CBM s) (CVM s) h
def cutHintAt (i : Nat) := fld (HintB (i / 128)) 20 (i % 128)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_45 roots_45 4 s ws hint
  | 1 => checkCutEntry dom_128 roots_128 5 s ws hint
  | 2 => checkCutEntry dom_181 roots_181 5 s ws hint
  | 3 => checkCutEntry dom_186 roots_186 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let q := CAt s h
  decide (q ≠ 0) && ((q - 1) % 64 == h >>> 26) &&
    checkCutByIdx s ws (cutHintAt ((q - 1) / 64))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_187 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_128 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_181 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_186 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_187 goalM u ys) : RunD dom_187 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_187 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 10 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 128 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 64 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_128 : ∀ i, 128 ≤ i → i < 145 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 17 128 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 145 → Z 4 i = true := (range_split z4_0 (range_split z4_64 z4_128))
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
private theorem z5_192 : ∀ i, 192 ≤ i → i < 237 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 45 192 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 237 → Z 5 i = true := (range_split (range_split z5_0 z5_64) (range_split z5_128 z5_192))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 35 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 35 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 2 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 0 = true)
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
def RootG (s : Nat) := ((roots_187.map (· &&& dom_187)).sublists.all
  (rootCheck dom_187 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_187 roots_187 goal_187 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_187

theorem low_187 : Lower dom_187 roots_187 goal_187 8 := S_187.noCircuit

def dom_313 : Nat := 0xaa00aa00
def goal_313 : Nat := 0xa2000200
def roots_313 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_313
def pairsG : List (Nat × Nat) := [(15, 31), (27, 31), (13, 29), (11, 9), (13, 9), (27, 25), (13, 31), (11, 31), (13, 25), (27, 29), (15, 29), (11, 25), (27, 9), (15, 9), (11, 29), (15, 25)]
def r1sG : List Nat := [0xf, 0x1b, 0xd, 0xb, 0xd, 0x1b, 0xd, 0xb, 0xd, 0x1b, 0xf, 0xb, 0x1b, 0xf, 0xb, 0xf]
def r2sG : List Nat := [0x1f, 0x1f, 0x1d, 0x9, 0x9, 0x19, 0x1f, 0x1f, 0x19, 0x1d, 0x1d, 0x19, 0x9, 0x9, 0x1d, 0x19]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xb0b0b090909, 0xd0d0d090909, 0xf0f0f090909]
def goalM : Nat := goal_313 &&& dom_313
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
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa000000a000a0008800880022002200
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1222a555feab0154
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcfe746c700c3ff3c
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 32 (i % 128)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_313 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_313 goalM u ys) : RunD dom_313 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_313 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_313.map (· &&& dom_313)).sublists.all
  (rootCheck dom_313 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_313 roots_313 goal_313 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_313

theorem low_313 : Lower dom_313 roots_313 goal_313 4 := S_313.noCircuit

def dom_329 : Nat := 0xaaaa0000
def goal_329 : Nat := 0xa2020000
def roots_329 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_329
def pairsG : List (Nat × Nat) := [(23, 31), (27, 31), (21, 29), (21, 17), (19, 17), (27, 25), (21, 31), (19, 31), (21, 25), (27, 29), (23, 29), (19, 25), (23, 17), (27, 17), (19, 29), (23, 25)]
def r1sG : List Nat := [0x17, 0x1b, 0x15, 0x15, 0x13, 0x1b, 0x15, 0x13, 0x15, 0x1b, 0x17, 0x13, 0x17, 0x1b, 0x13, 0x17]
def r2sG : List Nat := [0x1f, 0x1f, 0x1d, 0x11, 0x11, 0x19, 0x1f, 0x1f, 0x19, 0x1d, 0x1d, 0x19, 0x11, 0x11, 0x1d, 0x19]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x131313111111, 0x151515111111, 0x171717111111]
def goalM : Nat := goal_329 &&& dom_329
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
  | 3, 0 => 0x6
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa000000a0a000008888000022220000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x2222954dfeb3014c
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcfe746c700c3ff3c
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 32 (i % 128)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_329 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_329 goalM u ys) : RunD dom_329 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_329 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_329.map (· &&& dom_329)).sublists.all
  (rootCheck dom_329 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_329 roots_329 goal_329 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_329

theorem low_329 : Lower dom_329 roots_329 goal_329 4 := S_329.noCircuit

def dom_336 : Nat := 0xaaaaaaaa
def goal_336 : Nat := 0xa2020202
def roots_336 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_336 : Lower dom_336 roots_336 goal_336 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00, 21, 29)] (by decide +kernel) (by decide +kernel) low_313

def dom_382 : Nat := 0x30303030
def goal_382 : Nat := 0x30100010
def roots_382 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_382
def pairsG : List (Nat × Nat) := [(12, 28), (13, 29), (21, 29), (5, 4), (12, 4), (21, 20), (12, 29), (5, 29), (12, 20), (13, 28), (21, 28), (5, 20), (21, 4), (13, 4), (5, 28), (13, 20)]
def r1sG : List Nat := [0xc, 0xd, 0x15, 0x5, 0xc, 0x15, 0xc, 0x5, 0xc, 0xd, 0x15, 0x5, 0x15, 0xd, 0x5, 0xd]
def r2sG : List Nat := [0x1c, 0x1d, 0x1d, 0x4, 0x4, 0x14, 0x1d, 0x1d, 0x14, 0x1c, 0x1c, 0x14, 0x4, 0x4, 0x1c, 0x14]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x50505040404, 0xc0c0c040404, 0xd0d0d040404]
def goalM : Nat := goal_382 &&& dom_382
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
  | 3, 0 => 0x18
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
  | 0 => 0xc0c000030003000808080810101010
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1424a353feae0151
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcfe746c700c6ff39
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 30 (i % 128)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_382 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_382 goalM u ys) : RunD dom_382 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_382 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_382.map (· &&& dom_382)).sublists.all
  (rootCheck dom_382 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_382 roots_382 goal_382 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_382

theorem low_382 : Lower dom_382 roots_382 goal_382 4 := S_382.noCircuit

def dom_393 : Nat := 0x33
def goal_393 : Nat := 0x12
def roots_393 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0]
namespace S_393
def pairsG : List (Nat × Nat) := [(0, 1), (0, 4), (5, 4), (5, 1)]
def r1sG : List Nat := [0x0, 0x0, 0x5, 0x5]
def r2sG : List Nat := [0x1, 0x4, 0x4, 0x1]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x50505010101, 0x50505040404]
def goalM : Nat := goal_393 &&& dom_393
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HBW : Nat → Nat
  | 2 => 2
  | 3 => 3
  | _ => 0
def HBM : Nat → Nat
  | 2 => 0
  | 3 => 0
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x2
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
  | 2, 0 => 0x87
  | 3, 0 => 0x39
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42e2d2
  | 3, 0 => 0xe234b83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc22443
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x6969
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 6 (i % 128)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_393 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a, 3)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_393 == dom_393) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_393 goalM u ys) : RunD dom_393 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_393 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_393.map (· &&& dom_393)).sublists.all
  (rootCheck dom_393 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_393 roots_393 goal_393 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_393

theorem low_393 : Lower dom_393 roots_393 goal_393 4 := S_393.noCircuit

def dom_401 : Nat := 0x330000
def goal_401 : Nat := 0x120000
def roots_401 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0]
namespace S_401
def pairsG : List (Nat × Nat) := [(16, 17), (16, 20), (21, 17), (21, 20)]
def r1sG : List Nat := [0x10, 0x10, 0x15, 0x15]
def r2sG : List Nat := [0x11, 0x14, 0x11, 0x14]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x151515111111, 0x151515141414]
def goalM : Nat := goal_401 &&& dom_401
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HBW : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 0
def HBM : Nat → Nat
  | 2 => 0
  | 3 => 0
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x2
  | 3, 0 => 0x2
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
  | 2, 0 => 0x8d
  | 3, 0 => 0xd2
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x4282e2
  | 3, 0 => 0x8238b93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc000022000044000030000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xa5a5
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 22 (i % 128)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_401 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a, 3)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_401 == dom_401) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_401 goalM u ys) : RunD dom_401 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_401 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_401.map (· &&& dom_401)).sublists.all
  (rootCheck dom_401 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_401 roots_401 goal_401 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_401

theorem low_401 : Lower dom_401 roots_401 goal_401 4 := S_401.noCircuit

def dom_407 : Nat := 0x330033
def goal_407 : Nat := 0x120012
def roots_407 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_407
def pairsG : List (Nat × Nat) := [(0, 1), (16, 17), (16, 20), (0, 4), (21, 17), (5, 4), (5, 1), (21, 20), (0, 20), (0, 17), (16, 4), (5, 17), (16, 1), (5, 20), (21, 4), (21, 1)]
def r1sG : List Nat := [0x0, 0x10, 0x10, 0x0, 0x15, 0x5, 0x5, 0x15, 0x0, 0x0, 0x10, 0x5, 0x10, 0x5, 0x15, 0x15]
def r2sG : List Nat := [0x1, 0x11, 0x14, 0x4, 0x11, 0x4, 0x1, 0x14, 0x14, 0x11, 0x4, 0x11, 0x1, 0x14, 0x4, 0x1]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x50505010101, 0x151515010101, 0x50505040404]
def goalM : Nat := goal_407 &&& dom_407
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HBW : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HBM : Nat → Nat
  | 2 => 0
  | 3 => 0
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x1
  | 3, 0 => 0x2
  | _, _ => 0
def HBAt (s i : Nat) := fld (HBD s (i / 512)) (HBW s) (i % 512)
def HVW : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HVM : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x1
  | 3, 0 => 0x12
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42
  | 3, 0 => 0x20b83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc000c22002244004430003
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xe8f0e8f0170f170f
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x65ac9a5365ac9a53
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 22 (i % 128)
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
def CBW : Nat → Nat
  | 2 => 1
  | 3 => 3
  | _ => 0
def CBM : Nat → Nat
  | 2 => 0
  | 3 => 0
  | _ => 0
def CBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x1
  | 3, 0 => 0x4
  | _, _ => 0
def CBAt (s i : Nat) := fld (CBD s (i / 512)) (CBW s) (i % 512)
def CVW : Nat → Nat
  | 2 => 5
  | 3 => 6
  | _ => 0
def CVM : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def CVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x1c
  | 3, 0 => 0x3701c
  | _, _ => 0
def CVAt (s i : Nat) := fld (CVD s (i / 512)) (CVW s) (i % 512)
def CAt (s h : Nat) := probeIndex (CBAt s) (CVAt s) (CBM s) (CVM s) h
def cutHintAt (i : Nat) := fld (HintB (i / 128)) 1 (i % 128)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_393 roots_393 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let q := CAt s h
  decide (q ≠ 0) && ((q - 1) % 64 == h >>> 26) &&
    checkCutByIdx s ws (cutHintAt ((q - 1) / 64))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_407 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_393 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a, 3)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_407 == dom_407) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_407 goalM u ys) : RunD dom_407 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_407 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_407.map (· &&& dom_407)).sublists.all
  (rootCheck dom_407 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_407 roots_407 goal_407 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_407

theorem low_407 : Lower dom_407 roots_407 goal_407 4 := S_407.noCircuit

def dom_427 : Nat := 0x3333
def goal_427 : Nat := 0x212
def roots_427 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_427 : Lower dom_427 roots_427 goal_427 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3300, 4, 12)] (by decide +kernel) (by decide +kernel) low_393

def dom_436 : Nat := 0x33330000
def goal_436 : Nat := 0x33120000
def roots_436 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_436 : Lower dom_436 roots_436 goal_436 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x33000000, 16, 24)] (by decide +kernel) (by decide +kernel) low_401

def dom_441 : Nat := 0x33333333
def goal_441 : Nat := 0x33120212
def roots_441 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_441 : Lower dom_441 roots_441 goal_441 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x33330000, 8, 24)] (by decide +kernel) (by decide +kernel) low_427

def dom_442 : Nat := 0x33333333
def goal_442 : Nat := 0x33120212
def roots_442 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_442
def pairsG : List (Nat × Nat) := [(0, 1), (16, 17), (12, 28), (16, 20), (8, 24), (16, 24), (0, 4), (13, 29), (8, 9), (21, 29), (21, 17), (5, 4), (12, 4), (13, 9), (5, 1), (21, 20), (0, 9), (12, 29), (0, 24), (16, 25), (8, 25), (0, 20), (8, 28), (0, 17), (16, 28), (5, 29), (12, 20), (13, 25), (16, 4), (21, 25), (8, 4), (12, 24), (5, 17), (12, 9), (5, 9), (13, 28), (21, 28), (8, 1), (16, 1), (5, 20), (21, 4), (13, 4), (13, 1), (21, 1), (0, 28), (16, 29), (8, 29), (0, 25), (5, 25), (8, 17), (8, 20), (5, 28), (12, 25), (16, 9), (12, 1), (13, 17), (21, 9), (13, 24), (21, 24), (13, 20), (0, 29), (12, 17), (5, 24)]
def r1sG : List Nat := [0x0, 0x10, 0xc, 0x10, 0x8, 0x10, 0x0, 0xd, 0x8, 0x15, 0x15, 0x5, 0xc, 0xd, 0x5, 0x15, 0x0, 0xc, 0x0, 0x10, 0x8, 0x0, 0x8, 0x0, 0x10, 0x5, 0xc, 0xd, 0x10, 0x15, 0x8, 0xc, 0x5, 0xc, 0x5, 0xd, 0x15, 0x8, 0x10, 0x5, 0x15, 0xd, 0xd, 0x15, 0x0, 0x10, 0x8, 0x0, 0x5, 0x8, 0x8, 0x5, 0xc, 0x10, 0xc, 0xd, 0x15, 0xd, 0x15, 0xd, 0x0, 0xc, 0x5]
def r2sG : List Nat := [0x1, 0x11, 0x1c, 0x14, 0x18, 0x18, 0x4, 0x1d, 0x9, 0x1d, 0x11, 0x4, 0x4, 0x9, 0x1, 0x14, 0x9, 0x1d, 0x18, 0x19, 0x19, 0x14, 0x1c, 0x11, 0x1c, 0x1d, 0x14, 0x19, 0x4, 0x19, 0x4, 0x18, 0x11, 0x9, 0x9, 0x1c, 0x1c, 0x1, 0x1, 0x14, 0x4, 0x4, 0x1, 0x1, 0x1c, 0x1d, 0x1d, 0x19, 0x19, 0x11, 0x14, 0x1c, 0x19, 0x9, 0x1, 0x11, 0x9, 0x18, 0x18, 0x14, 0x1d, 0x11, 0x18]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x50505010101, 0xd0d0d010101, 0x151515010101]
def goalM : Nat := goal_442 &&& dom_442
def NN : Nat → Nat
  | 4 => 9
  | 5 => 21
  | 6 => 3
  | _ => 0
def HBW : Nat → Nat
  | 4 => 5
  | 5 => 6
  | 6 => 2
  | _ => 0
def HBM : Nat → Nat
  | 4 => 3
  | 5 => 7
  | 6 => 0
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x0
  | 4, 0 => 0x10c32
  | 5, 0 => 0x12601a187106
  | 6, 0 => 0x2
  | _, _ => 0
def HBAt (s i : Nat) := fld (HBD s (i / 512)) (HBW s) (i % 512)
def HVW : Nat → Nat
  | 4 => 4
  | 5 => 5
  | 6 => 2
  | _ => 0
def HVM : Nat → Nat
  | 4 => 10
  | 5 => 24
  | 6 => 3
  | _ => 0
def HVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x0
  | 4, 0 => 0x40658130297
  | 5, 0 => 0x53800d429ee3543000d32150138ad84
  | 6, 0 => 0xe4
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0x85104f5214fc954db854f6214fc524cb524c5204f8514
  | 5, 0 => 0xfc8755fec855f86515fca8550f8614fc85250fc854fc85150cb8540c85040fc524fc8535cb8655c86505fdc855fc65250fc6240f8514fc8635fdc865fc8545
  | 6, 0 => 0xfc854fc86550fc864
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcccc00033303330cc88cc8b3003300cc0000032323232c4c0c4c30303030c000c002222222244444445100110040404040303030300cc00cc0003333
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xa4052a062110c55bf7d3effb94bfe537efa7dff7297fca2ad6462acc5231940000000000000001bf643e7eb80bfa137efa7dff7297fca6fd90f9fae02fe8455a00c15180461093e243e74a803ba0183b78316aff88bfa0564022c452111440a0000508042008409bc18147f405eea94dcea99d6e735fadfd6afcef779d5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xfd3fe1335ffd0d7d7cf7ce7bfdfeeff3bfdfe3fd5efb3dbd739f01eab5f23b4ac33e03156bc0568e7fffffdffefff3ef0639cc6bb34d7e180c739857629acc2010e03006840508c7cfb19caa6d9e0e70609cc6ab24c3e460810188144003410182730aac130999fce319ea27594cd46307f0aa506e2581600f6650017941
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x8c1050e1050a1050a1040a10309103061050610302105021040210302102000050000400003000020000100000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 30 (i % 128)
def p1At (i : Nat) := fld (W1 (i / 128)) 63 (i % 128)
def p2At (i : Nat) := fld (W2 (i / 128)) 63 (i % 128)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 16 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 16 0 = true)
def wireS (i : Nat) := if i < 16 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 16 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 16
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
  | 4 => 6
  | 5 => 6
  | _ => 0
def CBM : Nat → Nat
  | 4 => 7
  | 5 => 15
  | _ => 0
def CBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x0
  | 4, 0 => 0x2c20c0e28401
  | 5, 0 => 0x47620408c1c4318001084086
  | 6, 0 => 0x0
  | _, _ => 0
def CBAt (s i : Nat) := fld (CBD s (i / 512)) (CBW s) (i % 512)
def CVW : Nat → Nat
  | 4 => 11
  | 5 => 10
  | _ => 0
def CVM : Nat → Nat
  | 4 => 32
  | 5 => 44
  | _ => 0
def CVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x0
  | 4, 0 => 0x215304000709f23acb522c3f807060d16a8a398654fea7682c7ad8b1ec000000b118f000000fa88175ea21b6014
  | 5, 0 => 0x2324f0f80fdd80342a378a87c0da198d600000190ad0e8db311ee26c2434400000008d5621ec000e40c08000360e9735e68441a3802618a3d
  | 6, 0 => 0x0
  | _, _ => 0
def CVAt (s i : Nat) := fld (CVD s (i / 512)) (CVW s) (i % 512)
def CAt (s h : Nat) := probeIndex (CBAt s) (CVAt s) (CBM s) (CVM s) h
def cutHintAt (i : Nat) := fld (HintB (i / 128)) 20 (i % 128)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_45 roots_45 4 s ws hint
  | 1 => checkCutEntry dom_382 roots_382 4 s ws hint
  | 2 => checkCutEntry dom_407 roots_407 4 s ws hint
  | 3 => checkCutEntry dom_427 roots_427 5 s ws hint
  | 4 => checkCutEntry dom_436 roots_436 5 s ws hint
  | 5 => checkCutEntry dom_441 roots_441 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let q := CAt s h
  decide (q ≠ 0) && ((q - 1) % 64 == h >>> 26) &&
    checkCutByIdx s ws (cutHintAt ((q - 1) / 64))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_442 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_382 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_407 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_427 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_436 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_441 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_442 goalM u ys) : RunD dom_442 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_442 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 21 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 21 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 3 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_442.map (· &&& dom_442)).sublists.all
  (rootCheck dom_442 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_442 roots_442 goal_442 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_442

theorem low_442 : Lower dom_442 roots_442 goal_442 7 := S_442.noCircuit

def dom_501 : Nat := 0xc0c0c0c0
def goal_501 : Nat := 0xc0400040
def roots_501 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_501
def pairsG : List (Nat × Nat) := [(14, 30), (23, 31), (15, 31), (23, 22), (7, 6), (14, 6), (7, 31), (14, 31), (7, 22), (14, 22), (23, 30), (15, 30), (15, 6), (23, 6), (7, 30), (15, 22)]
def r1sG : List Nat := [0xe, 0x17, 0xf, 0x17, 0x7, 0xe, 0x7, 0xe, 0x7, 0xe, 0x17, 0xf, 0xf, 0x17, 0x7, 0xf]
def r2sG : List Nat := [0x1e, 0x1f, 0x1f, 0x16, 0x6, 0x6, 0x1f, 0x1f, 0x16, 0x16, 0x1e, 0x1e, 0x6, 0x6, 0x1e, 0x16]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x70707060606, 0xe0e0e060606, 0xf0f0f060606]
def goalM : Nat := goal_501 &&& dom_501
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
  | 3, 0 => 0x9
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
  | 0 => 0xc0c00000c000c0008080808040404040
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x240a9aa5fd5e02a1
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcfcf4cc700c6ff39
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 32 (i % 128)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_501 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_501 goalM u ys) : RunD dom_501 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_501 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_501.map (· &&& dom_501)).sublists.all
  (rootCheck dom_501 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_501 roots_501 goal_501 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_501

theorem low_501 : Lower dom_501 roots_501 goal_501 4 := S_501.noCircuit

def dom_529 : Nat := 0xcccc0000
def goal_529 : Nat := 0xc0440000
def roots_529 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_529
def pairsG : List (Nat × Nat) := [(23, 31), (26, 30), (27, 31), (26, 18), (23, 22), (19, 18), (19, 31), (26, 31), (23, 30), (19, 22), (26, 22), (27, 30), (27, 18), (23, 18), (19, 30), (27, 22)]
def r1sG : List Nat := [0x17, 0x1a, 0x1b, 0x1a, 0x17, 0x13, 0x13, 0x1a, 0x17, 0x13, 0x1a, 0x1b, 0x1b, 0x17, 0x13, 0x1b]
def r2sG : List Nat := [0x1f, 0x1e, 0x1f, 0x12, 0x16, 0x12, 0x1f, 0x1f, 0x1e, 0x16, 0x16, 0x1e, 0x12, 0x12, 0x1e, 0x16]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x131313121212, 0x171717121212, 0x1a1a1a121212]
def goalM : Nat := goal_529 &&& dom_529
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HBW : Nat → Nat
  | 3 => 3
  | _ => 0
def HBM : Nat → Nat
  | 3 => 0
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x4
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
  | 3, 0 => 0x9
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
  | 0 => 0xcc000000c0c000008888000044440000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9c8e2111fb75048a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x49c7cfd700c5ff3a
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 32 (i % 128)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_529 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_529 goalM u ys) : RunD dom_529 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_529 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_529.map (· &&& dom_529)).sublists.all
  (rootCheck dom_529 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_529 roots_529 goal_529 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_529

theorem low_529 : Lower dom_529 roots_529 goal_529 4 := S_529.noCircuit

def dom_536 : Nat := 0xcccccccc
def goal_536 : Nat := 0xc0440044
def roots_536 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_536 : Lower dom_536 roots_536 goal_536 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0, 26, 30)] (by decide +kernel) (by decide +kernel) low_501

def dom_548 : Nat := 0xf
def goal_548 : Nat := 0x6
def roots_548 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc]
namespace S_548
def pairsG : List (Nat × Nat) := [(0, 1), (0, 2), (3, 2), (3, 1)]
def r1sG : List Nat := [0x0, 0x0, 0x3, 0x3]
def r2sG : List Nat := [0x1, 0x2, 0x2, 0x1]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x30303010101, 0x30303020202]
def goalM : Nat := goal_548 &&& dom_548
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
  | 3, 0 => 0x6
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
  | 2, 0 => 0xb1
  | 3, 0 => 0x8d
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe24282
  | 3, 0 => 0xe2e0c82
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xca53
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x6969
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 4 (i % 128)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_548 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222, 1)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_548 == dom_548) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_548 goalM u ys) : RunD dom_548 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_548 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_548.map (· &&& dom_548)).sublists.all
  (rootCheck dom_548 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_548 roots_548 goal_548 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_548

theorem low_548 : Lower dom_548 roots_548 goal_548 4 := S_548.noCircuit

def dom_562 : Nat := 0xf000f
def goal_562 : Nat := 0x60006
def roots_562 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000]
namespace S_562
def pairsG : List (Nat × Nat) := [(0, 1), (16, 17), (0, 2), (16, 18), (3, 2), (19, 18), (3, 1), (19, 17), (0, 18), (0, 17), (3, 18), (16, 2), (3, 17), (16, 1), (19, 2), (19, 1)]
def r1sG : List Nat := [0x0, 0x10, 0x0, 0x10, 0x3, 0x13, 0x3, 0x13, 0x0, 0x0, 0x3, 0x10, 0x3, 0x10, 0x13, 0x13]
def r2sG : List Nat := [0x1, 0x11, 0x2, 0x12, 0x2, 0x12, 0x1, 0x11, 0x12, 0x11, 0x12, 0x2, 0x11, 0x1, 0x2, 0x1]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x30303010101, 0x131313010101, 0x30303020202]
def goalM : Nat := goal_562 &&& dom_562
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HBW : Nat → Nat
  | 2 => 1
  | 3 => 3
  | _ => 0
def HBM : Nat → Nat
  | 2 => 0
  | 3 => 0
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x1
  | 3, 0 => 0x4
  | _, _ => 0
def HBAt (s i : Nat) := fld (HBD s (i / 512)) (HBW s) (i % 512)
def HVW : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HVM : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x1
  | 3, 0 => 0x9
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42
  | 3, 0 => 0xe4c82
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc000ca000a5000530003
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xd4f0d4f02b0f2b0f
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4d3cb2c34d3cb2c3
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 20 (i % 128)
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
def CBW : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def CBM : Nat → Nat
  | 2 => 0
  | 3 => 0
  | _ => 0
def CBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x1
  | 3, 0 => 0x2
  | _, _ => 0
def CBAt (s i : Nat) := fld (CBD s (i / 512)) (CBW s) (i % 512)
def CVW : Nat → Nat
  | 2 => 6
  | 3 => 6
  | _ => 0
def CVM : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def CVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x3f
  | 3, 0 => 0xa03f
  | _, _ => 0
def CVAt (s i : Nat) := fld (CVD s (i / 512)) (CVW s) (i % 512)
def CAt (s h : Nat) := probeIndex (CBAt s) (CVAt s) (CBM s) (CVM s) h
def cutHintAt (i : Nat) := fld (HintB (i / 128)) 1 (i % 128)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_548 roots_548 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let q := CAt s h
  decide (q ≠ 0) && ((q - 1) % 64 == h >>> 26) &&
    checkCutByIdx s ws (cutHintAt ((q - 1) / 64))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_562 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_548 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222, 1)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_562 == dom_562) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_562 goalM u ys) : RunD dom_562 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_562 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_562.map (· &&& dom_562)).sublists.all
  (rootCheck dom_562 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_562 roots_562 goal_562 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_562

theorem low_562 : Lower dom_562 roots_562 goal_562 4 := S_562.noCircuit

def dom_584 : Nat := 0xf0f
def goal_584 : Nat := 0x206
def roots_584 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00]
theorem low_584 : Lower dom_584 roots_584 goal_584 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf00, 2, 10)] (by decide +kernel) (by decide +kernel) low_548

def dom_590 : Nat := 0xf0f0000
def goal_590 : Nat := 0x3060000
def roots_590 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00]
theorem low_590 : Lower dom_590 roots_590 goal_590 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0000, 16, 17)] (by decide +kernel) (by decide +kernel) low_120

def dom_594 : Nat := 0xf0f0f0f
def goal_594 : Nat := 0x3060206
def roots_594 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_594 : Lower dom_594 roots_594 goal_594 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a, 0, 1)] (by decide +kernel) (by decide +kernel) low_128

def dom_595 : Nat := 0xf0f0f0f
def goal_595 : Nat := 0x3060206
def roots_595 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_595
def pairsG : List (Nat × Nat) := [(0, 1), (16, 17), (0, 2), (8, 24), (16, 24), (16, 18), (8, 9), (26, 18), (3, 2), (10, 2), (19, 18), (11, 9), (3, 1), (26, 24), (19, 17), (27, 25), (0, 9), (0, 18), (0, 24), (16, 25), (8, 25), (0, 17), (10, 18), (10, 9), (3, 9), (3, 18), (10, 24), (16, 2), (8, 2), (3, 17), (26, 25), (8, 1), (11, 25), (16, 1), (19, 25), (27, 24), (11, 2), (19, 2), (27, 9), (27, 18), (26, 2), (11, 1), (19, 1), (27, 17), (0, 25), (8, 17), (10, 25), (3, 25), (16, 9), (8, 18), (11, 24), (10, 1), (19, 24), (26, 9), (19, 9), (11, 18), (11, 17), (26, 17), (27, 2), (27, 1), (3, 24), (10, 17), (26, 1)]
def r1sG : List Nat := [0x0, 0x10, 0x0, 0x8, 0x10, 0x10, 0x8, 0x1a, 0x3, 0xa, 0x13, 0xb, 0x3, 0x1a, 0x13, 0x1b, 0x0, 0x0, 0x0, 0x10, 0x8, 0x0, 0xa, 0xa, 0x3, 0x3, 0xa, 0x10, 0x8, 0x3, 0x1a, 0x8, 0xb, 0x10, 0x13, 0x1b, 0xb, 0x13, 0x1b, 0x1b, 0x1a, 0xb, 0x13, 0x1b, 0x0, 0x8, 0xa, 0x3, 0x10, 0x8, 0xb, 0xa, 0x13, 0x1a, 0x13, 0xb, 0xb, 0x1a, 0x1b, 0x1b, 0x3, 0xa, 0x1a]
def r2sG : List Nat := [0x1, 0x11, 0x2, 0x18, 0x18, 0x12, 0x9, 0x12, 0x2, 0x2, 0x12, 0x9, 0x1, 0x18, 0x11, 0x19, 0x9, 0x12, 0x18, 0x19, 0x19, 0x11, 0x12, 0x9, 0x9, 0x12, 0x18, 0x2, 0x2, 0x11, 0x19, 0x1, 0x19, 0x1, 0x19, 0x18, 0x2, 0x2, 0x9, 0x12, 0x2, 0x1, 0x1, 0x11, 0x19, 0x11, 0x19, 0x19, 0x9, 0x12, 0x18, 0x1, 0x18, 0x9, 0x9, 0x12, 0x11, 0x11, 0x2, 0x1, 0x18, 0x11, 0x1]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x30303010101, 0xb0b0b010101, 0x131313010101]
def goalM : Nat := goal_595 &&& dom_595
def NN : Nat → Nat
  | 3 => 1
  | 4 => 11
  | 5 => 13
  | 6 => 2
  | _ => 0
def HBW : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 6
  | 6 => 2
  | _ => 0
def HBM : Nat → Nat
  | 3 => 0
  | 4 => 3
  | 5 => 3
  | 6 => 0
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x1
  | 4, 0 => 0x214c
  | 5, 0 => 0x84f02
  | 6, 0 => 0x2
  | _, _ => 0
def HBAt (s i : Nat) := fld (HBD s (i / 512)) (HBW s) (i % 512)
def HVW : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 4
  | 6 => 2
  | _ => 0
def HVM : Nat → Nat
  | 3 => 1
  | 4 => 12
  | 5 => 15
  | 6 => 2
  | _ => 0
def HVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x1
  | 4, 0 => 0x620b4819a735
  | 5, 0 => 0x5648d2bc9a10703
  | 6, 0 => 0x21
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x28833
  | 4, 0 => 0x82c8346ace44028e437946145a48343902047b103479061481c814590624590604
  | 5, 0 => 0x7aca3403ce40a3dcb3915eb3988a059c8047ace51a81eb20d01059c88079ca147b9672a81693911eb3906af59c815
  | 6, 0 => 0x7ace547ace44
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0f0c0cf0f0000f0c0f0cf0c0c0cf0a0f0af000f00f000c00f000000e0e0e0ec0c0c0cc000c00a0a0a0a50505053030303303000000f000f0000f0f
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x7ffdcfff6fc8ffb29ce21bdc9011c965fffbbff7df43ff23ffe67feb3e07fc07ffeeffdf7d0ffc8df5cd7b3a9a15591beb12f651302aa0271004e4200050407ffccffd67c0ff80fff99ffacf81ff01beb12f651302aa00eea477e91806e80622b7102dcff22ff00066005307e00fe00040008202000c8828ca131597aa9bb18ef211b7f71b4d
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x3796f9bd7e7ee7be672df11accfdc97453df47f57f7ebff0a4b68deaf2f53de7b7dfe4fe5bdf85b20eba09a8b3b50b0405340351072806080a6806a20e500c6febfff7fbfbdfe70904036034840f4800000000000000035b4ff23f0dcec21949601b81e4627bcf6fbfc9fcb7bf0b6cc53e03590f3806b7c517d95d312bd3cc69077299811b45
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x9013481130092000901880c008c10400134410004810000038410000a1040002840c000a1020002840000091000001841000061030001840800061000000841000021030000840800021010000840000000040000000c0000002000000040000000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 28 (i % 128)
def p1At (i : Nat) := fld (W1 (i / 128)) 63 (i % 128)
def p2At (i : Nat) := fld (W2 (i / 128)) 63 (i % 128)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 17 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 17 0 = true)
def wireS (i : Nat) := if i < 17 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 17 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 17
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 256)) (SW s) (j % 256)
def SS (s j : Nat) := stateWires wireS 5 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 5 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (_ _ : Nat) : Nat := 0
def idxH (s h : Nat) := let p := HAt s h; if p = 0 then NN s else p - 1
def CBW : Nat → Nat
  | 3 => 4
  | 4 => 6
  | 5 => 6
  | 6 => 1
  | _ => 0
def CBM : Nat → Nat
  | 3 => 1
  | 4 => 15
  | 5 => 15
  | 6 => 0
  | _ => 0
def CBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x84
  | 4, 0 => 0x84a54850de1852208e8820ba
  | 5, 0 => 0xa0279210241c34c0860c2081
  | 6, 0 => 0x1
  | _, _ => 0
def CBAt (s i : Nat) := fld (CBD s (i / 512)) (CBW s) (i % 512)
def CVW : Nat → Nat
  | 3 => 11
  | 4 => 11
  | 5 => 10
  | 6 => 5
  | _ => 0
def CVM : Nat → Nat
  | 3 => 7
  | 4 => 54
  | 5 => 43
  | 6 => 1
  | _ => 0
def CVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0xc3594cd4de00018d710000
  | 4, 0 => 0x5ae8fd1004aa08f32c63e71c80047644e000c19672c526d252b37e06600000016f4c0943ee2c5008002ea424764000000008d4dcae7b5d33ebf09157a6e18bba044aa19dab8038aa891195e
  | 5, 0 => 0x769da0e40a3f8b82b88f2e20a080138a4004a000000a80680e06c0a0e400024310500500000000020c83b03c0221c600f034260247e854
  | 6, 0 => 0x1b
  | _, _ => 0
def CVAt (s i : Nat) := fld (CVD s (i / 512)) (CVW s) (i % 512)
def CAt (s h : Nat) := probeIndex (CBAt s) (CVAt s) (CBM s) (CVM s) h
def cutHintAt (i : Nat) := fld (HintB (i / 128)) 30 (i % 128)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_128 roots_128 5 s ws hint
  | 1 => checkCutEntry dom_562 roots_562 4 s ws hint
  | 2 => checkCutEntry dom_584 roots_584 5 s ws hint
  | 3 => checkCutEntry dom_590 roots_590 5 s ws hint
  | 4 => checkCutEntry dom_594 roots_594 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let q := CAt s h
  decide (q ≠ 0) && ((q - 1) % 64 == h >>> 26) &&
    checkCutByIdx s ws (cutHintAt ((q - 1) / 64))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_595 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_128 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_562 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_584 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_590 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_594 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_595 goalM u ys) : RunD dom_595 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_595 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 11 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 13 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 2 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_595.map (· &&& dom_595)).sublists.all
  (rootCheck dom_595 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_595 roots_595 goal_595 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_595

theorem low_595 : Lower dom_595 roots_595 goal_595 7 := S_595.noCircuit

def dom_624 : Nat := 0xf0f0f0f0
def goal_624 : Nat := 0xf0500050
def roots_624 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_624
def pairsG : List (Nat × Nat) := [(14, 30), (23, 31), (15, 31), (12, 28), (13, 29), (21, 29), (23, 22), (5, 4), (7, 6), (12, 4), (14, 6), (21, 20), (12, 29), (7, 31), (14, 31), (21, 31), (13, 31), (12, 30), (5, 29), (12, 20), (12, 6), (7, 22), (14, 22), (23, 30), (21, 22), (15, 30), (14, 28), (15, 29), (13, 28), (21, 28), (23, 29), (5, 6), (5, 20), (7, 4), (14, 4), (21, 4), (13, 4), (15, 6), (23, 6), (23, 20), (5, 31), (12, 31), (21, 30), (13, 30), (7, 30), (5, 22), (12, 22), (5, 28), (7, 29), (14, 29), (15, 22), (7, 20), (13, 6), (14, 20), (21, 6), (13, 20), (15, 28), (23, 28), (23, 4), (15, 4), (5, 30), (13, 22), (7, 28), (15, 20)]
def r1sG : List Nat := [0xe, 0x17, 0xf, 0xc, 0xd, 0x15, 0x17, 0x5, 0x7, 0xc, 0xe, 0x15, 0xc, 0x7, 0xe, 0x15, 0xd, 0xc, 0x5, 0xc, 0xc, 0x7, 0xe, 0x17, 0x15, 0xf, 0xe, 0xf, 0xd, 0x15, 0x17, 0x5, 0x5, 0x7, 0xe, 0x15, 0xd, 0xf, 0x17, 0x17, 0x5, 0xc, 0x15, 0xd, 0x7, 0x5, 0xc, 0x5, 0x7, 0xe, 0xf, 0x7, 0xd, 0xe, 0x15, 0xd, 0xf, 0x17, 0x17, 0xf, 0x5, 0xd, 0x7, 0xf]
def r2sG : List Nat := [0x1e, 0x1f, 0x1f, 0x1c, 0x1d, 0x1d, 0x16, 0x4, 0x6, 0x4, 0x6, 0x14, 0x1d, 0x1f, 0x1f, 0x1f, 0x1f, 0x1e, 0x1d, 0x14, 0x6, 0x16, 0x16, 0x1e, 0x16, 0x1e, 0x1c, 0x1d, 0x1c, 0x1c, 0x1d, 0x6, 0x14, 0x4, 0x4, 0x4, 0x4, 0x6, 0x6, 0x14, 0x1f, 0x1f, 0x1e, 0x1e, 0x1e, 0x16, 0x16, 0x1c, 0x1d, 0x1d, 0x16, 0x14, 0x6, 0x14, 0x6, 0x14, 0x1c, 0x1c, 0x4, 0x4, 0x1e, 0x16, 0x1c, 0x14]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x50505040404, 0x70707040404, 0xc0c0c040404]
def goalM : Nat := goal_624 &&& dom_624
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
  | 0 => 0xf0f00000f000f00050505050
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x64004c861808862a9b64a341e5b561d00224204045a5609
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf3afff817feff87f53039f007e87f03ffffcfcffb7fa0fc9
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 32 (i % 128)
def p1At (i : Nat) := fld (W1 (i / 128)) 64 (i % 128)
def p2At (i : Nat) := fld (W2 (i / 128)) 64 (i % 128)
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
  | 3 => 7
  | _ => 0
def CVM : Nat → Nat
  | 3 => 1
  | _ => 0
def CVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x40
  | _, _ => 0
def CVAt (s i : Nat) := fld (CVD s (i / 512)) (CVW s) (i % 512)
def CAt (s h : Nat) := probeIndex (CBAt s) (CVAt s) (CBM s) (CVM s) h
def cutHintAt (i : Nat) := fld (HintB (i / 128)) 1 (i % 128)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_382 roots_382 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let q := CAt s h
  decide (q ≠ 0) && ((q - 1) % 64 == h >>> 26) &&
    checkCutByIdx s ws (cutHintAt ((q - 1) / 64))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_624 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_382 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_624 goalM u ys) : RunD dom_624 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_624 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_624.map (· &&& dom_624)).sublists.all
  (rootCheck dom_624 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_624 roots_624 goal_624 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_624

theorem low_624 : Lower dom_624 roots_624 goal_624 4 := S_624.noCircuit

def dom_647 : Nat := 0xff0000
def goal_647 : Nat := 0x560000
def roots_647 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
theorem low_647 : Lower dom_647 roots_647 goal_647 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc0000, 16, 18)] (by decide +kernel) (by decide +kernel) low_401

def dom_653 : Nat := 0xff00ff
def goal_653 : Nat := 0x560056
def roots_653 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_653 : Lower dom_653 roots_653 goal_653 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc, 0, 2)] (by decide +kernel) (by decide +kernel) low_407

def dom_672 : Nat := 0xff00ff00
def goal_672 : Nat := 0xf3000200
def roots_672 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_672 : Lower dom_672 roots_672 goal_672 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00, 8, 9)] (by decide +kernel) (by decide +kernel) low_313

def dom_673 : Nat := 0xff00ff00
def goal_673 : Nat := 0xf3000200
def roots_673 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_673
def pairsG : List (Nat × Nat) := [(14, 30), (15, 31), (12, 28), (26, 30), (8, 24), (27, 31), (13, 29), (8, 9), (11, 9), (26, 24), (13, 9), (27, 25), (12, 29), (14, 31), (8, 25), (13, 31), (10, 30), (11, 31), (26, 31), (8, 28), (12, 30), (13, 25), (26, 28), (12, 24), (27, 29), (10, 9), (10, 24), (12, 9), (15, 30), (14, 28), (15, 29), (13, 28), (26, 25), (11, 25), (27, 30), (27, 24), (27, 9), (15, 9), (8, 30), (8, 29), (12, 31), (10, 31), (10, 28), (11, 29), (13, 30), (26, 29), (10, 25), (14, 29), (12, 25), (11, 30), (11, 24), (26, 9), (15, 25), (27, 28), (14, 9), (13, 24), (14, 24), (15, 28), (8, 31), (10, 29), (14, 25), (11, 28), (15, 24)]
def r1sG : List Nat := [0xe, 0xf, 0xc, 0x1a, 0x8, 0x1b, 0xd, 0x8, 0xb, 0x1a, 0xd, 0x1b, 0xc, 0xe, 0x8, 0xd, 0xa, 0xb, 0x1a, 0x8, 0xc, 0xd, 0x1a, 0xc, 0x1b, 0xa, 0xa, 0xc, 0xf, 0xe, 0xf, 0xd, 0x1a, 0xb, 0x1b, 0x1b, 0x1b, 0xf, 0x8, 0x8, 0xc, 0xa, 0xa, 0xb, 0xd, 0x1a, 0xa, 0xe, 0xc, 0xb, 0xb, 0x1a, 0xf, 0x1b, 0xe, 0xd, 0xe, 0xf, 0x8, 0xa, 0xe, 0xb, 0xf]
def r2sG : List Nat := [0x1e, 0x1f, 0x1c, 0x1e, 0x18, 0x1f, 0x1d, 0x9, 0x9, 0x18, 0x9, 0x19, 0x1d, 0x1f, 0x19, 0x1f, 0x1e, 0x1f, 0x1f, 0x1c, 0x1e, 0x19, 0x1c, 0x18, 0x1d, 0x9, 0x18, 0x9, 0x1e, 0x1c, 0x1d, 0x1c, 0x19, 0x19, 0x1e, 0x18, 0x9, 0x9, 0x1e, 0x1d, 0x1f, 0x1f, 0x1c, 0x1d, 0x1e, 0x1d, 0x19, 0x1d, 0x19, 0x1e, 0x18, 0x9, 0x19, 0x1c, 0x9, 0x18, 0x18, 0x1c, 0x1f, 0x1d, 0x19, 0x1c, 0x18]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0xb0b0b090909, 0xd0d0d090909, 0xf0f0f090909]
def goalM : Nat := goal_673 &&& dom_673
def NN : Nat → Nat
  | 3 => 6
  | 4 => 21
  | 5 => 6
  | _ => 0
def HBW : Nat → Nat
  | 3 => 2
  | 4 => 6
  | 5 => 5
  | _ => 0
def HBM : Nat → Nat
  | 3 => 1
  | 4 => 7
  | 5 => 1
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0xa
  | 4, 0 => 0x10c78212408a
  | 5, 0 => 0xd6
  | _, _ => 0
def HBAt (s i : Nat) := fld (HBD s (i / 512)) (HBW s) (i % 512)
def HVW : Nat → Nat
  | 3 => 3
  | 4 => 5
  | 5 => 3
  | _ => 0
def HVM : Nat → Nat
  | 3 => 7
  | 4 => 24
  | 5 => 7
  | _ => 0
def HVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x40e8c5
  | 4, 0 => 0x208d904d405200005bcc874cf28b68a
  | 5, 0 => 0x8c0ab1
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 3 => 24
  | 4 => 24
  | 5 => 29
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x4d6239bd4149bd44404de539bdc149c5e14
  | 4, 0 => 0x7ace049c9ee49b96349c5e649bce647ad4049ca2f4a4deb49c56349c9e749ace349bd4649c1eb49c9ea4acde649ad4349bdaa47b96049bdc648bd6049bd8b4
  | 5, 0 => 0x26f5a92a09c5eb404deb3a026f5a926f5a90a09bdcb4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xff00aa00ff005500ff000000fc00fc00fa00fa00f500f500f000f000ee00ee00ec00ec00dd00dd00cc00cc00aa00aa00a000a00088008800550055003300330033002200130013000f000f000e000e00030003000000ff00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x315f1c1fe8b347b51d69e7dd2fdd7abd0050403a02881451effffcffffdefdbf9fbcc9f7cd95eb3dfd9f7e1fefdf6dfa7a32241f161688feffbf8ffdd9ebdafdff7f1ffbb3d7b5ff7fefff7fdf7bbff6fddc7eee8e56578ad860fb448a358a1480810681042216236083e510209223a93cf825dbae53a1204470222e35350040080040104220040101c008985094585cddbe0e9e9770a0b9b87c1d1c2ca02000060000420487fd7dfe2febbf5d7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x3fffffffffffffffffb7ffcff5fffa7fff6fff9febfff4feb88aff13c57ec1bdf3dfffbfdbffef7efa6bfccf5dfb27f5c457f89e2bf60de716fefdd6cdff7ac6015de2288bd835e7a6174cb4dfa23f08042688202f40567167aecd2c9bf78860055c020835831040003000006a022c74c289969b2043beff7b2efbfa17f53dfef65df7f42fea73fd443baee84f94a3ba80761d409f20416500cc288136028eea01d875027c8004800300a000580
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 32 (i % 128)
def p1At (i : Nat) := fld (W1 (i / 128)) 63 (i % 128)
def p2At (i : Nat) := fld (W2 (i / 128)) 63 (i % 128)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 22 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 22 0 = true)
def wireS (i : Nat) := if i < 22 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 22 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 22
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 256)) (SW s) (j % 256)
def SS (s j : Nat) := stateWires wireS 5 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 5 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (_ _ : Nat) : Nat := 0
def idxH (s h : Nat) := let p := HAt s h; if p = 0 then NN s else p - 1
def CBW : Nat → Nat
  | 4 => 6
  | 5 => 4
  | _ => 0
def CBM : Nat → Nat
  | 4 => 3
  | 5 => 0
  | _ => 0
def CBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x0
  | 4, 0 => 0x903044
  | 5, 0 => 0xc
  | _, _ => 0
def CBAt (s i : Nat) := fld (CBD s (i / 512)) (CBW s) (i % 512)
def CVW : Nat → Nat
  | 4 => 7
  | 5 => 6
  | _ => 0
def CVM : Nat → Nat
  | 4 => 12
  | 5 => 3
  | _ => 0
def CVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x0
  | 4, 0 => 0xe3985b0000c100f5814aa7
  | 5, 0 => 0xbd7b
  | _, _ => 0
def CVAt (s i : Nat) := fld (CVD s (i / 512)) (CVW s) (i % 512)
def CAt (s h : Nat) := probeIndex (CBAt s) (CVAt s) (CBM s) (CVM s) h
def cutHintAt (i : Nat) := fld (HintB (i / 128)) 1 (i % 128)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_313 roots_313 4 s ws hint
  | 1 => checkCutEntry dom_672 roots_672 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let q := CAt s h
  decide (q ≠ 0) && ((q - 1) % 64 == h >>> 26) &&
    checkCutByIdx s ws (cutHintAt ((q - 1) / 64))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_673 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_313 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_672 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_673 goalM u ys) : RunD dom_673 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_673 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 21 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 21 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_673.map (· &&& dom_673)).sublists.all
  (rootCheck dom_673 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_673 roots_673 goal_673 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_673

theorem low_673 : Lower dom_673 roots_673 goal_673 6 := S_673.noCircuit

def dom_682 : Nat := 0xffff
def goal_682 : Nat := 0x256
def roots_682 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_682 : Lower dom_682 roots_682 goal_682 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc, 0, 2)] (by decide +kernel) (by decide +kernel) low_427

def dom_688 : Nat := 0xffff0000
def goal_688 : Nat := 0xf3560000
def roots_688 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_688 : Lower dom_688 roots_688 goal_688 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000, 16, 17)] (by decide +kernel) (by decide +kernel) low_181

def dom_689 : Nat := 0xffff0000
def goal_689 : Nat := 0xf3560000
def roots_689 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_689
def pairsG : List (Nat × Nat) := [(23, 31), (16, 17), (16, 20), (26, 30), (27, 31), (16, 24), (16, 18), (21, 29), (26, 18), (23, 22), (21, 17), (19, 18), (26, 24), (19, 17), (27, 25), (21, 20), (16, 22), (16, 25), (21, 31), (19, 31), (26, 31), (16, 28), (21, 25), (26, 28), (27, 29), (23, 30), (21, 22), (19, 22), (21, 28), (26, 25), (23, 29), (26, 22), (19, 25), (27, 30), (23, 17), (27, 24), (27, 18), (27, 17), (23, 20), (23, 18), (16, 30), (16, 29), (21, 30), (19, 29), (26, 29), (19, 30), (19, 24), (19, 20), (26, 20), (23, 25), (27, 28), (21, 18), (27, 22), (21, 24), (26, 17), (23, 28), (16, 31), (19, 28), (27, 20), (23, 24)]
def r1sG : List Nat := [0x17, 0x10, 0x10, 0x1a, 0x1b, 0x10, 0x10, 0x15, 0x1a, 0x17, 0x15, 0x13, 0x1a, 0x13, 0x1b, 0x15, 0x10, 0x10, 0x15, 0x13, 0x1a, 0x10, 0x15, 0x1a, 0x1b, 0x17, 0x15, 0x13, 0x15, 0x1a, 0x17, 0x1a, 0x13, 0x1b, 0x17, 0x1b, 0x1b, 0x1b, 0x17, 0x17, 0x10, 0x10, 0x15, 0x13, 0x1a, 0x13, 0x13, 0x13, 0x1a, 0x17, 0x1b, 0x15, 0x1b, 0x15, 0x1a, 0x17, 0x10, 0x13, 0x1b, 0x17]
def r2sG : List Nat := [0x1f, 0x11, 0x14, 0x1e, 0x1f, 0x18, 0x12, 0x1d, 0x12, 0x16, 0x11, 0x12, 0x18, 0x11, 0x19, 0x14, 0x16, 0x19, 0x1f, 0x1f, 0x1f, 0x1c, 0x19, 0x1c, 0x1d, 0x1e, 0x16, 0x16, 0x1c, 0x19, 0x1d, 0x16, 0x19, 0x1e, 0x11, 0x18, 0x12, 0x11, 0x14, 0x12, 0x1e, 0x1d, 0x1e, 0x1d, 0x1d, 0x1e, 0x18, 0x14, 0x14, 0x19, 0x1c, 0x12, 0x16, 0x18, 0x11, 0x1c, 0x1f, 0x1c, 0x14, 0x18]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x131313111111, 0x151515111111, 0x171717111111]
def goalM : Nat := goal_689 &&& dom_689
def NN : Nat → Nat
  | 2 => 2
  | 3 => 9
  | 4 => 82
  | 5 => 254
  | 6 => 97
  | 7 => 7
  | _ => 0
def HBW : Nat → Nat
  | 2 => 2
  | 3 => 5
  | 4 => 7
  | 5 => 9
  | 6 => 7
  | 7 => 4
  | _ => 0
def HBM : Nat → Nat
  | 2 => 0
  | 3 => 3
  | 4 => 31
  | 5 => 63
  | 6 => 31
  | 7 => 1
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x2
  | 3, 0 => 0x2083a
  | 4, 0 => 0x3830902695c112154820605442026c4010a14d85046abdf040820206
  | 5, 0 => 0x20c070021aa805a0e0a08c1c363165010021327030b0112701c787903880123d3185c04050911802010082414050084c1a7c020802114074000608170641663010780a020200820
  | 6, 0 => 0x8268e1a2401e33140ac22045d1021070a02345810c261078e1830216
  | 7, 0 => 0x82
  | _, _ => 0
def HBAt (s i : Nat) := fld (HBD s (i / 512)) (HBW s) (i % 512)
def HVW : Nat → Nat
  | 2 => 2
  | 3 => 4
  | 4 => 7
  | 5 => 8
  | 6 => 7
  | 7 => 3
  | _ => 0
def HVM : Nat → Nat
  | 2 => 2
  | 3 => 10
  | 4 => 95
  | 5 => 296
  | 6 => 113
  | 7 => 8
  | _ => 0
def HVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x9
  | 3, 0 => 0x56019073428
  | 4, 0 => 0x1149c4a885598a86bdc8e48000006c011003718c8000ed3164a00fbf84e8000628284700b003da200b90022c01860ba0ab12d09cb4e5203e9214e4d04101ce5a7508c523c31e6f3c8871aa994c908e29a50d5e12
  | 5, 0 => 0x60006980264119470000384b0c072fb7e81c2b009e0000c40067b004f8bec50003cb1e963ea41100fb00090042d8a620009708e983234e65e449eaef9487dbd16c5644e25db9e600011082f1295b008dcf6330ee006bb15852da027300f900ed5c9016bc7a99a7ba00a22cd4e5c73651fa0aad17a95eaafd6dc25000d73581f3b5137f004fc088956ab8b4001885e30000000be09300d5f24c627dcd43553c79e1bdab786e15fe00748e45004d640e7cc8980522f53f7bf789f01bb2d206a5ce8bd3926f0077a0a800c3241a8aace7eb00b675ecca0d00c614001f9c9f40fc005357dc00008f59002e615f1d00afa3d600c1009b2500de7170df004800f63154007ed0bb322abf72463d333412dd273a9121849a8cf4ccd90fa1c98637763bae4a2d28686639b35a9d
  | 6, 0 => 0x2a5a2f140005e00051acb405e9b3cf80772c749087564c7f2b08020cc4800a00d32001ce0f630ebd000d80020096200b11801800a5c83aa8541916446c78205e606001a1e0c30db77a28b1456b9540854c922756ef957cd5c59bb3ae24108d3a62722920
  | 7, 0 => 0x22c0bf4
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 2 => 18
  | 3 => 32
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 39
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x76089b0c2
  | 3, 0 => 0x131da1300e1b1c30151d8c300d46023016289130002a3b2015253b301628bd398e1a0e4
  | 4, 0 => 0x70d4e024a2e0e0b4b145c1c4a2e14804a930e154a931e95498e0e02498e1802498e1098498f5c0249884e154a329c0b498f50954a2a4a8b4b146538470a5086472a508b4a331c0c4b14549549870a824a331c1149929c0249929292498a4a824a929aa14708460b4709460b4ab45c2940151a8c3a330a9149928a824708488b4991dc3447094b8b4a8e148a4a929a8c4b1310914a92a3154a331eb84425488b4a905aa94a8e180b498f508c4a8f5c0b470a908b498e19304a330e1547084e0b4a8e182e4a0e109c4a929aa24a529aa54b1454a64a2a4a9347ae108b4a870a8b4b15263d470ad08b4707058244270a8b4b131ea144a70a8b4a929a9c4a9325144a931c0c4a332515498d508c494e108b45284a8b4a928a8b498e108c494e05824a931c174a2e0e024a930a8c4525458249484a8b498f109c49884a8c498e108d4a929ab44a8e14884
  | 5, 0 => 0x264a70845acc9505c255a915c2916a026384271262942545acc82a529558ae129c16b31c2f52956c4c94e10a8098f5c214a93253838b31c335295405170a45a5b98e14a15b1314a12aa02a4c38552a4c5270aacc92e14a150131c2b42931c2b528562b852845ad470d5a2958ae14a516ae14a52c2d4058a2e14a4c70a518259b31c294ab5dc294a2d40549929c2009929aa14a93253852b325355285404c7070124c9495115598e149c04b51c29422d664a7084e2cc90e12a2501526292a931c21386966344a548ab84a84e0b5013109c2a96aa4c7071404c4a70aa4c5284e155a931c3438b529cc70a56dcc94e10ad398e129c50131c29049325ca7085404c94e10a4c94e14a159515c2516b325a94a55404c5284aa56a931c1c570a509e16b31c354271663858a50ab85284e8b58aa529516b6a6384a7166386884e280a9325154ab31c2942b52638386568cc70a532cc7094e0f59915c2518b31c214071663a70a52ad698e109c58ae148b0aae14a116095c294a2c12ca709508b501325212a931c213865664a5284aad49929c345a931c3738a0264870852ccc70a52acc94d5a2559921c2942aa52a12a2d6a4c7070aacc7ce14a15a931a292ab5a638528566344a70aacc86e14a2570a528b14b31c254231663f70a50acc70a5288570a532116b6a64a7095664a70d10acc7084e155b5314a52ab31c254245664a70947acc68a50955b14663852b51c29442d66345294aad270a528b59929c2140b31c294a0d662942547ad69929c21598a52951eb52645707166294280aacc70a52925af5263838b5a62942556b4c5294aad898a5321598a509526a028cc70712a386aa50ad198e149c582e14a516b325344a5566457084e2cc8ae129c598e109c2cb51c29462d664a7084facc4a84a9159929c253eb3e6385285674c70a52ad870a508b50151c1c168e12a3382d6a3852705ad498e109c59915eb84ab526384a71663860a12acc5294a9259911c294ab29c25442d663864a51acc80e14a55a93254570aa52a22a2d403842705a007094e0b470a509c16a01c304a2d1c3052945ad49915495598e109e38b52638380940519929c24c8a94e155a33253852ae14a1161d66384a8862cc7ae12a1501466292a92dc294a2d403852845a4c9515c2150141c2942931c29420566455284aad49929c215a9325384ab325354a8566294a58aacc94e14215af314a52ab5262942556a4c5294aacc52a10955989509c2ab3254670854038522c120094e108b40129c2516929c29422d653852945ad470d54a25a4e1aa94ab325384275402942545a005294a8b498e14a508b5a8cc70a56a3868a45acc5284e95570d129c16b4dc294a2d6a5298e14a8098e108c40131c2518931c2942316638529452da70a528b570a508b12ae1a29422d5c3452945a8098e10914b15263838ae14a51e2d664a4a84aa80a8e1a9c4a9320b852b51c35527166416aa52acc90e12a1598e109c16b4663852556b3852845acc70c128b59929c2118a026384a5d2a4c708ce2b852945885b131c2138b626384a71653868945acc70a5080598e14a500b4263852856a4c7070dad49929c22598e182e4ab325354a89694c94e12ab45294a8b50131095229314a12a456a4c5288aad898e14a1501526383894a6294a55405498e1824c9515c245a931c3052b31c294a416a4c70a4dad8a932538570a509516a02a4c7ae12638528812b868a45855
  | 6, 0 => 0x4c94e12a250002a4c70a5004c5295115500026384271000098e129c40131c294271400098e182540131c305295664570a5425601325b85295400098e14a1498e1aa94a89800098e14a540115c294a2d663868a528b698e14a84a85a64570a53a56b131c34529580009929c214000264a7095004c94e14a15013253852954038529508b500026294255000098a52954015263868a5404c70d129c5014e6385295404c70d54a15ad31c294a8da63852951156016a6385295404c70d14a150131c345295404c70a528f50131c294281405698e14a15015a6385295663852992a1601325386895664570a528b60131a294a556c4c8ae14a560131c29425566386ad14a5600e14a5442d6638529508b698e1a31529580549915c29501322b84a71664570a529c600028cc70a52c4c70a52a1698e14a84a8da64584e14a5601322b85285404c8ae14a550131c294a59405798e14a5500e14a5462d405498e14a1501526385295404c70a542150131c2542716638529509c698e1a2d5295a63868a529560001c29422d000070a528b401325457095664a8ae14a560131c294279404c70a509d501322a94a55404c94e12a159929c294a85a638529510b601314a542556c4c70a52a26ad322b85295804c70a5321598e1aa94a85803868a528b501526385289405298e14a5598e14a5462dab4c70a52a160131c29422d404c82e14a550152638528d405898e14a15016263852954000a931c1c40131c254671405498e149c598e14a54671a63852950956
  | 7, 0 => 0x131c294a8d404c70a50a0098e14a5498e1a294ab322b85295663852950acc70a52a25
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xfffc0000fffa0000fff80000fff00000ffee0000ffcc0000ffc00000ffaa0000ffa00000ff880000ff550000ff500000ff440000ff110000ff050000ff000000fefe0000fcfc0000fcf00000fccc0000fca80000fc000000fafa0000fac80000faaa0000fa000000f8f80000f8880000f5f00000f4f40000f3f30000f3f00000f3030000f1f10000f0fc0000f0f00000f0a00000f0550000f0000000eeee0000eee00000eeaa0000ee000000ecec0000eca00000ec000000e0e00000ddcc0000dcdc0000ccfc0000cccc0000cc000000c8c80000c0c00000aaaa0000a8a80000a0a00000888800005555000055000000545400005050000044440000333300003322000033000000303000002323000013130000111100000f0f00000f0a00000f0000000e0e00000c0c0000070700000505000003570000033300000303000000ff000000fa000000f0000000ee000000cc000000af000000aa000000770000005f00000055000000330000000f0000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xefffcffffdcff99efffcffffdcff99efffcffffdcff99cff14fef7d4d799efffcffffdcff99ed7f8ffeb987b19cd710fee3905319efffcffffdcff99cff14fef7d4d799ed7f8ffeb987b19555133aa1b3517e455103aa1905118455103aa1905118555133aa1b3517e555133aa1b3517e455103aa1905118efffcffffdcff99efffcffffdcff99cff14fef7d4d799ed7f8ffeb987b19efffcffffdcff99455103aa1905118ebeecff5f4cee91e96e8ff4b086a11ebeecff5f4cee91414003a01004010ebeecff5f4cee91e96e8ff4b086a118eb14c4f6d497898eb14c4f6d497899aa07c4566786e78aa04c4564486811000300002300669aa07c4566786e7aaaecc55e4cae818aa04c4564486818aa04c456448681100030000230066000000000000000efffcffffdcff99cff14fef7d4d799efffcffffdcff99455103aa1905118efffcffffdcff99cff14fef7d4d799455103aa19051188aa04c456448681ed7f8ffeb987b19ed7f8ffeb987b19efffcffffdcff99ed7f8ffeb987b19455103aa1905118e96e8ff4b086a1188200c442000201ebeecff5f4cee91ebeecff5f4cee918aa04c456448681e96e8ff4b086a111411300a0b3116e0411000a09011080411000a09011080000000000000000411000a09011081280700146784e60280400144484800000000000000000280400144484801280700146784e6100030000230066100030000230066755fb3ba9bb797e655f83ba9987918455103aa1905118655f83ba9987918655f83ba99879181411300a0b3116e1411300a0b3116e1000300002300661280700146784e6100030000230066baaefc55e6faee7aaaecc55e4cae818aa04c456448681aaaecc55e4cae81a82e8c54a082a01baaefc55e6faee7aaaecc55e4cae811280700146784e6300eb01082b28661000300002300661280700146784e6300eb01082b2866
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xfbfffdbffffdbfdff7ff6ffffff6bffb7ff4bffffd2bdfb7ff4bffffd2bdbfe7fbfffff7ffbbbe7f9bffff5bf9bb67f0bffff52b9be67f2f73fe74bbba67f0b73fe50b9ba67f0b73fe50b9fbfffdbffffdbfdfb7ff4bffffd2bdbbe7f9bffff5bf9fa7ff4b73fed0bdbae7f9b73fe59f9ba67f0b73fe50b97dfbff7ffffefdf79dbfd2dfbd8bdd795bf42dfbd829d39c3f92dfbd0bd93843f0253bc00993843f0253bc00997d7bf67ffffe69f3963f03ffff42993c63f2773fe649b3863f0373fe4099795bf42dfbd829d3843f0253bc0099fb5ff4adfbd92bd79dbfd2dfbd8bddff7ff6ffffff6bffb7ff4bffffd2bdbe67f2f73fe74bbfb5ff4adfbd92bd79dbfd2dfbd8bdd795bf42dfbd829d3843f0253bc009979dbfd2dfbd8bdd3843f0253bc009915a3fb7ef5f6fdb1123f03ef5f42991423f27635e649b1023f03635e40991183f92cf1d0bd91003f02431c00991003f02431c00991103f02cf1d0299bbc659a9ebd1b7979da5d29ebd8b5d519a5d28e1d8b5d11825928e1d0b591002502021c001911025028e1d021911025028e1d02191421a25615e64931001a00411c00911001a00411c00911000000001c0011ebde5da9ea19b6caa4650a12a0102869da5d29ea18b4c695a5429ea1820c01825928e010b48ee7da6d71e2f4a6ae65a2d71e274a2aa65a0971e250a06859a4051a080848625a2d614274a2ee7c06d30e2f426ea5c04810a0902486a40bd20427d62862402d2042742282240092042502004a00b520426d4200800900000094086a40bd20427d62828409800001960c7bc0fdac43ff66c63c06d2042f426862402d2042742245980f48c01af4645180648c01a60641180408c01820405800b48c012f4201800908c010b4004800b400002d4204000240000240245980f48c01af4645980f48c01af4641980d08c018b4444180640000a40604800b400002d42
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2480440a3809204120310200124418009220a0049102002488000038418001a20c000a1060005082800284100014204000a100000488200024408000c20c0006105000308200018408000c200000510000010830000841400042080002102000108000000018000000a000000400000018000000800000020000000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 32 (i % 128)
def p1At (i : Nat) := fld (W1 (i / 128)) 60 (i % 128)
def p2At (i : Nat) := fld (W2 (i / 128)) 60 (i % 128)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 64 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 92 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 28 64 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 92 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 92 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 92 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 92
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
  | 2 => 1
  | 3 => 6
  | 4 => 9
  | 5 => 10
  | 6 => 7
  | _ => 0
def CBM : Nat → Nat
  | 2 => 0
  | 3 => 3
  | 4 => 63
  | 5 => 255
  | 6 => 31
  | _ => 0
def CBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x1
  | 3, 0 => 0x226000
  | 4, 0 => 0x100874020414c0402991448a160b000a4760e0803cb2020001c2003040280e0810c6e35050b41402020603804108082004080806c020306c0c020f02008020502014130202c5404
  | 5, 0 => 0x10000002c0d00a0081a8ec0401012038460582a0481e040060080c0100001a21019f90380601010018000900206004008087a4260e80202002009df060040080073406039c30100202800119bb6cda768595049930482413000008220080c5fc005ed530300c0600e008080180c544020494f0400651406040044fc060080a0292f008024b5274840208804039190a80602915018080100402911018000010302901000ff018083ec1e01006018f9008063d4120600236404038d331ca729416000080000a2640225c02234000200c010890380621c1a078161cc04028020206f00008040041ac100006900812050020081202806008040101402804018040100219402030631640a0180415424008040104902045018430180201039000080cc1c0100203000040040580c02002010310382b0581b01c040180000c0105004
  | 6, 0 => 0x8a40274ad0e840c3815c04e0a0c0a4831408080b60448c0c0400c46
  | 7, 0 => 0x0
  | _, _ => 0
def CBAt (s i : Nat) := fld (CBD s (i / 512)) (CBW s) (i % 512)
def CVW : Nat → Nat
  | 2 => 11
  | 3 => 12
  | 4 => 12
  | 5 => 11
  | 6 => 9
  | _ => 0
def CVM : Nat → Nat
  | 2 => 1
  | 3 => 11
  | 4 => 213
  | 5 => 721
  | 6 => 115
  | _ => 0
def CVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x4d6
  | 3, 0 => 0x8568067ed0004d07d67e97c986b0007d74fd
  | 4, 0 => 0x87d2500004ad3c703308b20624951000383d33b0007c97c90007e142077900003026600000026e4c95bd05037469850955b1e339f4fd29285687c4f200014c0003b70000204903d61e626d00000000032a1c84f26f75184ca0004c10997f74fa29d5cb8740005c62150000f911a4995940770004d00001ff58b51b0003202b66fa0390003c167f5764ec0004f36347d831a03e00020c55a30d36948110815c00028a0932444c53350112830bd00041601a34b13948a27920847f00054612032012f36985e50d3d24327475190003925910000005a103e1d62747b51bb26651b25228d4d876900026f7147c325275721500074d35883c12e2fb85f00000016f1c14fb6da1d76fc2937ca03e0a54f82653ce4d42a26ca3844c730109c23d31a48337700677c4fe6fa3e35924106d849577d5d51f412d7df1184bc4d07c835e4f24cf
  | 5, 0 => 0x13a4060ad029025aa48d22c018dd8c80000ec5349103449e87000940e3f6b00091d0c00017a0013a5acd81e480003c8001d2000012c02ac00009248a468780001824a0c8b0000000000280b8160524b81dd0220080033826a4a401802b2a00083800022000000004fed6c4880000c19a8f91106e000f6947000001000252580005f00000016c1f00007600133000948564428000021bc0003a2722685600048c00057800a70064000ab3d073d32b36000000000006a4001a98006960dd28800000000291460000011811d1320f8001c10c43041da354fc025ba00042a2f5bf80055ca600038207c600178d70009149211f46c0004480002e055200000ecc518a8002500d28f800bfc3983d815000e505f80043c000398e30425e4a480000045c000110002c6ad8b612ad4ce503203a76c25b3c1fe0524a95c3e84f80b14143452c414db01cc586a127b2c9cc3a4f79229901d8566888f405d28a700d88e17360caf0ac9c34ea4e4961e42ff470b892d3953f8029d50394809abe816a234880cb71f5ec9295f0489a59ca0347a1552515d2700ac312b47921ecb394a7f7d9c90007a6e55810a3e06c561358640204dc3149b6560f59b51b0347f6460e028ef0773024466a9c18839933b994303c9401618088f04006e6597323035c0e01e23e2a4054329de95c1f4e3205da0249d52483da51043568231b981c29ad40615730402d4954fc7d4a281fc8126804c0d08d13c0944b9200ba8b42e87552d794bf09e6f0a280f1dfbcf47019b0716a4dd5990694633a42cf4130ded1385657038663d39060c481f06d00621c5c80f05e049a0a1130004c1d53811959ce1a66b180165305b48f5a893961a7c1a555b5325c0647a80b6ea26c97179a6882d460d64184f4ef15819c5d84c80249e0bdb611f0c48300d0ae0597d47e752dac4f58a80c03c049370800f65b8015b39d4e5b692c025d45d0497c40c9889e103063465db808
  | 5, 1 => 0xa013f2140005621b0007fc308040749554a5292720005e8ac00c5f28c0b20420000002d036031a0000000220080ef00007065153eed60c6426f1ce4cc9f57260a1d12282ba1138da203e4211014680070897c60002a220003a8000007796001b5540000b10f12a23c2907214487ce78004ea014200e3000a1c0006615c5e58300b11c00095853000a8e6bc3802e001c70a90341840005d03e014ba00005be0093508018014028006fefcc8b8070040029181e383464a48bf000cf400110ab24e29b87c1221bc0000012d20cbd25d0014699e01f41a3cc981204ce0013805d878000000170014a49b98005e9a87000081c858001046b4c182e8000800c19d0000009a8001ff00cc5008818b4405c259754020e6751dd0dcdd8003da6d80003a910
  | 6, 0 => 0x37a25be0019a6e611218d182d111d5b81215828062e360006d1a0083838009505cbc00009280a737c0041ed8201e068000b9c0f8781c0c1446c3d000a000be000e81296749487e17198b81e4f0e300bd29000000003031456402089444400284d040004f09c161a000880cb71f9fa4c251d0fd308f9c89c520a1bb014c380da286621
  | 7, 0 => 0x0
  | _, _ => 0
def CVAt (s i : Nat) := fld (CVD s (i / 512)) (CVW s) (i % 512)
def CAt (s h : Nat) := probeIndex (CBAt s) (CVAt s) (CBM s) (CVM s) h
def cutHintAt (i : Nat) := fld (HintB (i / 128)) 29 (i % 128)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_181 roots_181 5 s ws hint
  | 1 => checkCutEntry dom_329 roots_329 4 s ws hint
  | 2 => checkCutEntry dom_436 roots_436 5 s ws hint
  | 3 => checkCutEntry dom_529 roots_529 4 s ws hint
  | 4 => checkCutEntry dom_590 roots_590 5 s ws hint
  | 5 => checkCutEntry dom_647 roots_647 5 s ws hint
  | 6 => checkCutEntry dom_688 roots_688 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let q := CAt s h
  decide (q ≠ 0) && ((q - 1) % 64 == h >>> 26) &&
    checkCutByIdx s ws (cutHintAt ((q - 1) / 64))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_689 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_181 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_329 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_436 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_529 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_590 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_647 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_688 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_689 goalM u ys) : RunD dom_689 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_689 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 9 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 82 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 18 64 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 82 → Z 4 i = true := (range_split z4_0 z4_64)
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
private theorem z5_192 : ∀ i, 192 ≤ i → i < 254 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 62 192 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 254 → Z 5 i = true := (range_split (range_split z5_0 z5_64) (range_split z5_128 z5_192))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 97 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 33 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 97 → Z 6 i = true := (range_split z6_0 z6_64)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 7 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 0 = true)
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
def RootG (s : Nat) := ((roots_689.map (· &&& dom_689)).sublists.all
  (rootCheck dom_689 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_689 roots_689 goal_689 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_689

theorem low_689 : Lower dom_689 roots_689 goal_689 8 := S_689.noCircuit

def dom_696 : Nat := 0xffffffff
def goal_696 : Nat := 0xf3560256
def roots_696 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_696 : Lower dom_696 roots_696 goal_696 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa, 0, 1)] (by decide +kernel) (by decide +kernel) low_187

def dom_697 : Nat := 0xffffffff
def goal_697 : Nat := 0xf3560256
def roots_697 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_697
def pairsG : List (Nat × Nat) := [(14, 30), (23, 31), (15, 31), (0, 1), (16, 17), (12, 28), (0, 2), (16, 20), (26, 30), (8, 24), (27, 31), (16, 24), (0, 4), (13, 29), (16, 18), (8, 9), (21, 29), (26, 18), (3, 2), (23, 22), (21, 17), (10, 2), (19, 18), (11, 9), (3, 1), (26, 24), (5, 4), (19, 17), (7, 6), (12, 4), (13, 9), (5, 1), (27, 25), (14, 6), (21, 20), (0, 9), (12, 29), (0, 18), (16, 22), (7, 31), (14, 31), (0, 6), (0, 24), (16, 25), (8, 25), (21, 31), (0, 20), (13, 31), (10, 30), (19, 31), (11, 31), (26, 31), (8, 28), (0, 17), (16, 28), (12, 30), (5, 29), (12, 20), (13, 25), (3, 6), (16, 4), (21, 25), (26, 28), (8, 4), (12, 6), (12, 24), (27, 29), (10, 18), (10, 9), (7, 22), (5, 17), (14, 22), (3, 9), (3, 18), (10, 6), (23, 30), (21, 22), (10, 24), (12, 9), (15, 30), (16, 2), (8, 2), (14, 28), (3, 17), (5, 9), (15, 29), (19, 22), (13, 28), (21, 28), (26, 25), (23, 29), (26, 22), (8, 1), (11, 25), (16, 1), (5, 6), (19, 25), (27, 30), (5, 20), (23, 17), (27, 24), (11, 2), (7, 4), (19, 2), (27, 9), (27, 18), (26, 2), (14, 4), (11, 1), (21, 4), (19, 1), (13, 4), (15, 6), (27, 17), (23, 6), (13, 1), (7, 2), (21, 1), (23, 20), (14, 2), (23, 18), (15, 9), (7, 1), (0, 28), (8, 30), (16, 30), (5, 31), (16, 29)]
def r1sG : List Nat := [0xe, 0x17, 0xf, 0x0, 0x10, 0xc, 0x0, 0x10, 0x1a, 0x8, 0x1b, 0x10, 0x0, 0xd, 0x10, 0x8, 0x15, 0x1a, 0x3, 0x17, 0x15, 0xa, 0x13, 0xb, 0x3, 0x1a, 0x5, 0x13, 0x7, 0xc, 0xd, 0x5, 0x1b, 0xe, 0x15, 0x0, 0xc, 0x0, 0x10, 0x7, 0xe, 0x0, 0x0, 0x10, 0x8, 0x15, 0x0, 0xd, 0xa, 0x13, 0xb, 0x1a, 0x8, 0x0, 0x10, 0xc, 0x5, 0xc, 0xd, 0x3, 0x10, 0x15, 0x1a, 0x8, 0xc, 0xc, 0x1b, 0xa, 0xa, 0x7, 0x5, 0xe, 0x3, 0x3, 0xa, 0x17, 0x15, 0xa, 0xc, 0xf, 0x10, 0x8, 0xe, 0x3, 0x5, 0xf, 0x13, 0xd, 0x15, 0x1a, 0x17, 0x1a, 0x8, 0xb, 0x10, 0x5, 0x13, 0x1b, 0x5, 0x17, 0x1b, 0xb, 0x7, 0x13, 0x1b, 0x1b, 0x1a, 0xe, 0xb, 0x15, 0x13, 0xd, 0xf, 0x1b, 0x17, 0xd, 0x7, 0x15, 0x17, 0xe, 0x17, 0xf, 0x7, 0x0, 0x8, 0x10, 0x5, 0x10]
def r2sG : List Nat := [0x1e, 0x1f, 0x1f, 0x1, 0x11, 0x1c, 0x2, 0x14, 0x1e, 0x18, 0x1f, 0x18, 0x4, 0x1d, 0x12, 0x9, 0x1d, 0x12, 0x2, 0x16, 0x11, 0x2, 0x12, 0x9, 0x1, 0x18, 0x4, 0x11, 0x6, 0x4, 0x9, 0x1, 0x19, 0x6, 0x14, 0x9, 0x1d, 0x12, 0x16, 0x1f, 0x1f, 0x6, 0x18, 0x19, 0x19, 0x1f, 0x14, 0x1f, 0x1e, 0x1f, 0x1f, 0x1f, 0x1c, 0x11, 0x1c, 0x1e, 0x1d, 0x14, 0x19, 0x6, 0x4, 0x19, 0x1c, 0x4, 0x6, 0x18, 0x1d, 0x12, 0x9, 0x16, 0x11, 0x16, 0x9, 0x12, 0x6, 0x1e, 0x16, 0x18, 0x9, 0x1e, 0x2, 0x2, 0x1c, 0x11, 0x9, 0x1d, 0x16, 0x1c, 0x1c, 0x19, 0x1d, 0x16, 0x1, 0x19, 0x1, 0x6, 0x19, 0x1e, 0x14, 0x11, 0x18, 0x2, 0x4, 0x2, 0x9, 0x12, 0x2, 0x4, 0x1, 0x4, 0x1, 0x4, 0x6, 0x11, 0x6, 0x1, 0x2, 0x1, 0x14, 0x2, 0x12, 0x9, 0x1, 0x1c, 0x1e, 0x1e, 0x1f, 0x1d]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x30303010101, 0x50505010101, 0x70707010101]
def goalM : Nat := goal_697 &&& dom_697
def NN : Nat → Nat
  | 2 => 2
  | 3 => 10
  | 4 => 49
  | 5 => 460
  | 6 => 1383
  | 7 => 746
  | 8 => 80
  | 9 => 4
  | _ => 0
def HBW : Nat → Nat
  | 2 => 2
  | 3 => 4
  | 4 => 7
  | 5 => 9
  | 6 => 10
  | 7 => 9
  | 8 => 7
  | 9 => 2
  | _ => 0
def HBM : Nat → Nat
  | 2 => 0
  | 3 => 3
  | 4 => 15
  | 5 => 127
  | 6 => 511
  | 7 => 255
  | 8 => 31
  | 9 => 1
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x2
  | 3, 0 => 0xc820
  | 4, 0 => 0x4002500c198140c1081f1408288
  | 5, 0 => 0x2e4c0a83e000096832030780506760483432388014052222102c824409804040f1a4d4220706014080402808360d1780822280301c0a03060180e1b0189404360384c08020702c041b008007a11010001a03018204b0c020100c190083c46060106804030981412170200c3b01048202c010e420360501054020202062120403014061202860401801804340108c081a
  | 6, 0 => 0x580800ba9098100001c0e82400b990481c0480c08028e2c0e1282a05800e0c120c8000080addc3c0081c0281a038b6dbc020a00200b61d7c080080a0400ed6410d040a010040b0220300c01018018020000c00804080220433b0f05203032053332580003b2f140100080614016008501301204806038080a0600e0440e81202800073270083201854c6c380100801b0fc1c40bbc0000aed0100a15aeb08018b9c0803032030280d80a0c802052df1084a0283201802020020181603ad703802118040300a018021d00c08ad50100410808b141404aa309806038580a01a0300000862010000201c0700c08a9500806060320428d000080401409802a04260180801a7f0500400816068169cc0402002090200682a008020c81204002000160502c0900c06a6b00a6397c0800004000149741e94e45040100023f0800401235022230102800010030000301a040060400686e0904004009f90300a008047dc027bc06010060d01a070080b002000040100676c08011d100802008006a41a008000101466c140118f0582a5ec0401977000200200a5c54f030020300c028060194b48c000281c44c040980243c0a018ef01802030020102a0802c03008028060c0e70080206808384c5018080381a0400e0081c0380e028040180a2e40e008002bc022b40000806000ab028040102201008010a7294140080026c020200821c040380c010020300220c0608012010020086f0680c0386300861008550380a008020080203002018020084d0100800802028020100012c2a028021244302010000040000601000030020180401800104000fc12020080203d0082806039058080b40201006050290700204802030080281f040000082001003000120000a00418
  | 7, 0 => 0x96147002060d0100e05148281abd958545028030096b2058c945200048043e0c00ab20c0215860020555c1002090408d53020005cd01a51677270322968120907004380d0602c0210200081c0502000040701004040102024080f028040a0402004260200818163a040200c8e922364a050081c06010ea1a120141c04020940c08100a0200032063ec08f378848281e3b01020e11a03020220602008d3110182ccb628400c000a030400e070117a06032e42c100b0988c0457ab404144ba4c0c0c020186404488210a00180783402010200c1c09000ee7502008da04260400c080104004321719c480202028041a01010ba64298108a0a0501010020f10c10020c0300c3f08000042814860141f04008183e050f0041a0d8280405040c00406
  | 8, 0 => 0x4114f3d14114823810002040850204203062c48a04240070a3600a17
  | 9, 0 => 0xb
  | _, _ => 0
def HBAt (s i : Nat) := fld (HBD s (i / 512)) (HBW s) (i % 512)
def HVW : Nat → Nat
  | 2 => 2
  | 3 => 4
  | 4 => 6
  | 5 => 9
  | 6 => 11
  | 7 => 10
  | 8 => 7
  | 9 => 3
  | _ => 0
def HVM : Nat → Nat
  | 2 => 2
  | 3 => 11
  | 4 => 57
  | 5 => 536
  | 6 => 1613
  | 7 => 870
  | 8 => 93
  | 9 => 4
  | _ => 0
def HVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x12
  | 3, 0 => 0x329a1074568
  | 4, 0 => 0xa9dac2000009b8059592f14000ac2736d01f498a07993a4352500f10bb1c0406cc88e82119045a8c8c57799
  | 5, 0 => 0xd6d4c006c0050e760057ac14e1bbe23d2b46195173c0000000000b834e067bac2646ce0ddf89370c6004fc0000005f87600000000000bc58f30ce0280000893a154003742b2d2f9ad2350fc000008f5f500aab17c009e6c1edaba95d6255c2d2edbe6454638329f259e7987a8749c538a00599ba865a8f39326ca71000672fe1c016c3b801b936903bf8c35c2b54ec009ba804c00de22dac007fe9b3ac121e3239a3bea9572a182801f98127bf96754cb47adfc112801e61d600bf7ad12e12b96e5001c4c33a4430d398963d26aa00548c4f05b16026856d000033e270a14800180056def08001ed7f330f4f434006cc34000735a510468006d41fac0060a3723651355759ca858003eb5ac738e900211a744052d3762b67801d9b2bdbee62008843db06f2cd68acf420b68e43646ba2012adbbe222008b25a4af5cbe42084e1a0025d5e7139b8a201c3c35400004bc5bcab830800475948af258d1152496ec92b5c06569032e77100580800078e9cc0004eece5bbe465fe049200686ec004d3e9d57a62800890b39b5ed0538a8026951c7f0d4630006e40048a6a6000870051c8aba7cd7c08001552e3283552f11539005a40158d8bac4202a738740222b9fc7f8d483256c9b00298a200db69498008a700d2c8a7ea0c4ae8387f0c7076b6c006a002dd7a99e3801269e1440473778c28b3210375585c13946d235c8004d5bd3ee1175e4fd981f40d41a414227030455d9842a024664a4b0ca47b4a40a3b070c1d202561201b92d4d0965757165a65c83811c005c8d1fd4e2cc67c2f038ebae
  | 5, 1 => 0x1880042a12e390d8ae8cd00198da00b212402e78bbba3ac4c9800019b
  | 6, 0 => 0xc5cbc00006e000002ac5881dc748000000019122d0013982cd58244bdd474b18cebd626bb10008a89a2a55280015913f66943da38001a91587abe3362e0472a443ee8f9edc9e6c747d2a87f1c46f8e918f6145f1a4361312219d31490b67adca1c39fe4f05e2d88e0e24b8153842fd614c872e6f95890dc6503499855583e2580407625a928fe8350451469e54a67a3e8f8c9a4ea9b4b4b55608efdf92ab8344724104e79748c5dab386752c81c44498ff6124fc73d1cce50143095207e4f278a59dad4954f6fea953b20e099563422aba05c3184010244dd7c382dc3a9469801fee197144e10700a3a19d6213b0443f8578e492416b7de84d049c05b5369d10c73b4ae526a19a434e8e4d1a324455b2cbba48bf180d13922cc807bc25be0b22d060322c502c06e7b94ac8b2602fa4d511cb20ba00609c043cd540fe517166c01404ad0c227c97239459481aa4d1936e8212a5e1d1488d53ce12223caac8846242da0920517214ba00b4712da249e54050bd96a3041cfc56e4ca4804f40505a8c6df4a7b5278336e094a89f0e95a7d1c93941a6a50766eb2459346610672b1a08acc735e3936676e9d7d55c9074c49d1253ba1f8eb03a114db54c8f46e0e208dd4097c66e36aff4a63250789846e85d6737351e37c71b4c6b8ae02a3ba38c904a3509042da99f3f900a2a8b029723a47a9fd15034a9e1ba7ea647d6682a83043b174cfe87c0103a2666385ec17512a8a5928dc0084c7ccef8ce4ac00a7d401ac2521122e0258b5c0eb0701d57d9b2de0cb27e97a907d122ca12bb24ca8ca7338a6d1a55f3508aac859e2c0052054e70b75a8bf4a02a62b6066362d282a9a0a203c83d23d1fbdf612d35133cd5e80fc39d265353847c48c86d0d0ad15e73b308289cb4b617900be104c69562aeda1c9f27811438ef78730427da7a51e2282e44be4e9a9464035dab054de301f047a30a90d2941d56cc5a4b0ca4b939280cc5
  | 6, 1 => 0x8a13452541056be2a71c20000006d9305cc909ffd1d5dea74d45160008a40380025086e0c96f71e49dc600085abe51090f000276100006c149644cab270e59569050942f9750000000011a1e31a00026780076d184800002951b8babd018d041d42841508ee74906060344e80000004a4000004bf2cdea465a1b358000004f52f017aa000151c0055312043856041ac0eb00014b49d3d47bb692b804543ae5000aa44a4d88ee000003062cab744d3bd6d087c580d6000002290000008b9bb0eb87e8191140d00000055c940ab2d5a2b6f3dc002040000005d9323ea086001248008546e000157000000470009cad00001f21702beaf3f76fe2b968c6094aab801bec0310b9a2367894df8c1999575444000f6a3c29db13f37393c40013b0003216631e4a00020d849792fd80f8008460000017f0000001013ea28ead6b06c272001638a30000000010c786001f58007433723e80052a001398ad78c1c8004182c31bc003394a8000003495240023c800000e4425b1169417c8939961c0010680017e6053cc090205e40027781c0000038d652000d20002988500030f64a6f0f54a088c4c8dd08b9151c8b60005d0d619537b118120999940014f43d375000002264275222486f12b5d92a57180012e0027a1b550d1f0ffb1a00c3f8ac1bf50535cc380097e000005197ba19ccf53395c000139ada6ee3a3302d000000004ee0a500e8c08da735080043b80a000000ed6b6b666a8b620ee41afc843f6000c9d027ac29635bd87909a69c18d1452be9f2056d814c003d36e4ef9860007c93225eb77970a8a819ac07692d0e31f000408988d7aa80000006b772b851ec0b8869c9a5cd2342000000001fa9c484000a0a87a7152d5422869dbb790d339e8b2491c00197800a6a8297254416a0008b80072a199552c8960eee5d4d3a5875400211900658bd23644e0003aa47a52d6412a7000051c4aa8a942ff8001ab2becac284de
  | 6, 2 => 0x3c06c18c000902ccc0039b1875441242b000bfa6f8e7770bc8001ed5e6ea8a1b933680023f8007940027bcd90013e4e2c9367f1f944bf400071178c2c000f00000f0000bc0438006f89fce9a630000d9859d400076e2580000032eab9af0da99c002ee0015308890d57eff2a19b9a506b91022f000f68a69dc69c00193bb00008562429e0010f6649ec2a80592880000033c61145000001bc3d29968ada8800001380320d5a600e0cbbae4dc9f50ed10632b2da1c311b4c34000002340023445470b03095364066764001f0198ecc004b75262781c8003c40025399f001310001cf9ec429da31b05015e3b53407ca91611de0000015a1b7604746561f80006806ca160f882ca907b4ba0c800000068c4c004ea3e905e31439000b29f48000003814dc5f00159dcc000a11559d4a98188f3c4e1e788ee00884981c200276c1c734d084c8f326eb42b2a1200096078ab56acf320a0313c20008fb2e59e1a8004535a65dc0dbee33130238bd9345518401bd5ecb6c2200081e639c3c320545f809000000e08b500000096aad8001730a20b1512d057400233112361ba288104119020dd0009ac000cd334024002cd518000c59c152ca7e08a189e696472000920000000005831604d800000d755800034c001b70c12a14290d000108d4d963792da3ba51c7b55f565bd03d8826ed6ab8350b2980009373e0012b9183469d961800000f8a860d3168984fd2079ba7d800492000ef0341959830c08084f44a59a2dc4f4191793640746b170348a00dec9a77c6a0e22f4ab01e9cf4ba4cc5d99afedb5a62674620000ba2b33f53531d5380000054d57a000004752c6bee202780011083c000038158003203210280027408ef99c5283000b9d5bb31000001b335e9732886280040662a1d013390002b250b9f6630909e8000e5df3904998841e21d81528e9eac507162c540b03646ac6033a3000000003712c46da634e3a92002a7d62
  | 6, 3 => 0x23c00c88a7e4310237e154892000ab46c8001cc3673ae4b9e462b31e1e4b42463c8a085c30c3ec42800000919d22000005c4003356af4103c800955234004c33ae000003841f269d22919000000004a4000bac77c59a001f4001ef14d49e3210949f0d6741fe8ae131ebbad
  | 7, 0 => 0xac55f6616a21c15122d1595db2406149a165d0007fc009d602a58008c17727c0059a0f67c0008c4a800b63194e29c91000001dc004287800e676c0830cc003f4466b80000000354007b00b72dc80006086000b192f00225001009fd17336db5103e0000040456b550791904074000017fb70005d80087e89000af000da7411c2fd539c4a59d9730018a000000013f2ec62500f40469a39d3a001a98ac8140ab42d1c5235f87be95a4e7232eb71d40095cf715e107f4000e8c244c38a7822141225a0000011e7486c940003e251000b16ada21d95563e605a55d3742d00000298e0b31380002f14df54f1e110486015a0ab63c4244fb2619000d632a8d2b07311c0049e1a59c00b00007186977400b3800a0d880dd4d5e9c273a92126480000ca1e1205a6e1c800a3cfa0004b5b2775c4885880028400a800021000934599f8c400247811d8855ad268000340000000101947e506506bb000187b45f33de084586448cc0c93560d7d4b800926bca05b4572790950cac9030860d3604310a3a75e2958dd6b90e80f6d681ae02f9f336d259a6656154b4ca6c2ca0a2d4a9b061b160080a62d744f262d827646e891be150e5441aaa6df185d5a87aae3b036b100155a216a24c7de9fb4c34abd46af8fe04c6b8dae8b653676a1c71ca05299a4216bb0db93895172402a12c703cf11125f9114f2e25e5416f56d2a84e2a9bedd3716eb84a3ad5f41fcea5f89e96eab3eca269d341925816ce34fabf266b89d22f0c1e70fcd1250827c0aa525ba06d849869c7aee734ab98e4120ba9da1a569766b4ac973bc6a51d892c05ab7d5293a82514d4aeacf2f2b3665af4a5fb3b62e484962ccfc65c714cc7a8a20869142a96e9705fe6964323e88230eb6d5f689a539052c
  | 7, 1 => 0x1874902a8b1646f19c604de74c008fde605c10092850a2aa2e8ab19edaa282634ce60811bb8c000011fb5004000004e6ac4dc00000c1000f60708b002a243ab6000004f6c21794c171ac20006000657a5430020e1b5e4794004ee407886f342a6149189a8bd824ce00111198b90025aa39b30027898e3e73c07364852480045a344c400755eab36914568bb7a620f25400154000009ec1a65a31a850d27000156a331c93b21c40027d0ed05000630011d00130564002901ea40f04b6053d6b092dcd1a1bb3e6a935c000c67ab16bd8c8007b928001ccb2c0070d8c1e57037d5e5826866d0f89de8480008800083201954001ec8e9ceea48c70136e50000e64c0088ad02284c88e52520005e2030005da65bf00000000ff8cde32de946f4c09161d5edb7001a13851a00192001a36c4008d6a40663b450002b97909c006c9dc0009d9b58e0002b32270315d4971b882c7464400a5e593ba66001de0b0000d642b5ed8852e68deca8f5191f1ca000002b698000f37c81fa9c001f5a622400b88957e800000456357500172584002600a7f09b6784e562d21f980144a8aa24a30cc9390140e64f9f195a3009992800019d55d6d8e10b6d9c081d7c00190000003a5df
  | 8, 0 => 0x2b2e300347943b151ca1d010d58954026ca8004002660080088b4b9f6800880001804582813b25e91e3046d64804a0111374357369ee53034330cc86e3c9082d09604302c60562fa80e7b38da90efdc1c
  | 9, 0 => 0x308c
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 2 => 31
  | 3 => 40
  | 4 => 49
  | 5 => 58
  | 6 => 58
  | 7 => 67
  | 8 => 67
  | 9 => 58
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x1fa94189b9d4a313
  | 3, 0 => 0x73b991c314803991c31473b992831473b992031473a506227473b992431473b6d2831473a510e314933ad4a3148839d28314
  | 4, 0 => 0xe74a21c540e500409ced352200204f54a1bd000c64a21c448008ca50de11473b4d789418ac9a04e6470c5401108134d1a92675b991c31573b4d288718a80204f12d9251cec64a21c62a008839d8c9440049a04d34f2001cee663239001006b34d1c92675b99203150039dccc624a00202942d8450010069a390480093409a69f4003ad565e15239d7894378c564ceb4a0c44ea0080bf9285b473b99282a072c99d6e6490c564ceb6da5062a0073a510e31400401ccc64720015e5e15085000eb54178548e74a21cde3158139d288718a80204e7698f91d6e74a21c62a0073b998c9040039da69413200204f537925000eb2f0f05480073b190e494003adcea92f2001d6a62f0a9000e7733192480073b6d8c944803ad288718ac99ce94438c5400e76b2505480073b19284b4
  | 5, 0 => 0x3d5d6943797d40101803acb649500409ce943794d401198139da69450044dd6b24a179400e769af1280e500499286f2f93d400eb50a80de5f5004998c9443885401025e240de2250039d7890379b1401262f16c922150044da6c54a1794010273a510e2a5003ad245e150a54012c68a50bc2150044cde5e24885400e76b34d7894500405deeb4a1bd4010273ad9285b500409288736089400942f0a8420150049a04d347209401264a1bcbe385003ada6941103d400eb4a1785e0150034d3a5e108054000075abcbc2a4002c9285e10805401264e97c54215003c9d66f2f125401266997882215003ad5e942f0a94010869a50bc2150039d2890439b1400e769b197894500001ced669a51000d34a17844215003ad286f2f069401027396c923a5004c64d0269a394011c75a50bc2a5933ad8c94438c58009437978420850046604e74a16d400f375978923b500409ce5f248a9400e75e250b60e5003adced34a03d4012669a6cbc2150047dd6d346979401264e9785421500421d6ca4a1794010273ac8be4950039da694438394011075b4d1a5f50039da6942f0854006f2f124440050039da2942f0854011c69b15285e5004a9285e2d8854010273b3d28875003ad285b1103d4010280399a68e50039dacd34a21d401002f96c92215003ada65f1f005400eb73a38bc2a50039dacd34a1bd400eb73978922a500409cea44a1bd4012675ab4bc2a500409ce942d83d4011f75b4d245e50049a04e663239401084a178b621500250bc5b11085401108139cde49500409ce87248ed401024a1bc441d5003adceb22f1254010875b4d225e500250be5b10841401024a1bc6822500178923b10805400eb73a50b60f500499d6e6632394012675b998c495001bcbc49108014009437978420d50039da6c64a21d400e769b14bc49500499d6d358179400e74a21cb60e50047dcec54a179400e74a178b621500499d6d32f1114010273a50de1d5003ad8c94438054012669a90be215004a4de5e248854012c69a48bc215003fdced34a085400ed73a50be2a500409cee669a414010273b4d28825003acde5e248f14012681250de1d50049a02942d8854012669a38bc0e500401d6b64a16d4010273a50f26f50049a04d34712d4010273b99285b50039da65e2e1254011475b9cbc3b5003ad426f2f805400e72f96c920e500250be5b11045400eb6997882015003b5ce942f0a94012675b4d625e5004420494469bd4013069a48bc21500499d2d347179400eb4a17c5422500409cebc2d9254010259250be2250049a28eb2f0ed4012669a74bc1e5003adce942f0b1401198139cde4950039d786f248394012675b4d2c5e5002f1286f1104564ceb5e250de31600401d65f248a9400eb4a1c8bc2250039d285f2d8454010273a50de57500499d66f2f8fd4010273b4d1c87500409ced3439254012669a54bc21500499d65e208a9400ff73a50b621500421d6942f0a9400eb69a50bc085933adcc9415039800eb4a178542250034d1c5e10805400d32f1244201500401d6b22f925400e769a48bc21500442049437889400e75e250de115004d24d0269a39400e72f170b649500499d694438c5400eb59250bc225003acde491103d400f275978923b50044dd65e2d9254010175a50de1d500499d6af2f0a94012675aa8bc2a5003ad64942f8414012669b14bc41500421a6c54a1794011c75b4d1c5e5004991c5e150854011c75b4cbc4950034d8a942f0894010175b9d282a500498bc491508540108379789221500409ccd3470054010280b9d6494500409a6bc4a089400eb73ac8bc2a500401d6942d83d4006f2f124442150017cb649108054010273b99a692500409ced3439f1400eb739bc920f500499645e24885400942f0ec4201500401285e2d8854010273a1cb649500499acd34a085400fe73a50be5b50040600942d885401263797884215003ad285e2d821400e7439bc920e50039d285b28839400ec75b4d285e500409cebc3790d4005e2d92442015002510e6f11045400eb69a90be0150039cde5e2488564ceb4a21cde3160049a04e6470a9400eb6997892005003ada6942f0354012675b4cbc48593409d694438c5800eb74178923b50049a04eb698f9400e769a50bc0e5003f9cebc4a1bd4010273b4d284b5004ada6942f085400942f96c440e5004b4de5e248854010075b4d288250039d2887378454012c4a178542150040978942d8894010875978923b500409cee637925401273797892215003acbc491d88940126699788c215004cda6922f0854012675b998c90500466049437889400bc4a1bc440e500499d6d34a0994012c59250bc21500409ce94439614010269a510e225003ad6c9437841400e762a50bc5b50040a00d34721d401263797c7e21500499d6d34f97d401267334d1c0e5003acbc5b24801400eb4a178b60d500499d6a72f0a94010273a50b6535003adce8d2f0a9401264a178582150039d285e2d839400e74a17c54215003acbc491e0ed4010173a50b60e5003fdce6f248854010273ab0be5b500409ce82379254011362a50de5e500409ced14a21d4009437978421b5
  | 5, 1 => 0x499d6c643925400fe73a510e6f5004b1d6d32f125400d14a178420150039d8c942f96d400e74a17854215003ada6af2f0a94010273b212887500409cebc4816d400eb4717854015003acbc4915005401268134d1c235003adce942f0bd401024a21cb6225003adce922f0a9400e759250bc2150034d245e2e88540094439bc440e50040600eb59251400e7632f1286f5003adceac2f16d401027c39d286f500499645e150854010273b4d20875003ad645e248054012c2f1247621500499d6d35197d401177597cb649500409cee64a0a94010875b4d1c5e500421d6d32f12540102739bc923e500409ce5b289254012675b998c925003ada65e248894012675b6d8c945003acde5e248214012675ab0bc5b50044daa943797d400e769b15245e50049a04f84a1bd4000073b192887400425d6d346979401024a1bc4417500499d6b02f0a9401022f96c9222500499285e2b0854012c75978b649500409cc94378894011c62a50de5e500439d65f248ed4012675b59282a500409ced34a0d14010062a50be5b500499d6d35697940094389784201500401288e411bd400eb2f96c922250049a049f4a1bd400eb4c9bcbc225003adced32f8f9401025e1bc922250044da6942f0854012675b19284b500471d6942f16d4010273a50de17500409ced346a1d400d347178b801500409ce5f2d9254010273aed285b5003ad285e1d889400e769a48bc5c500499a69a2f08564ceb4a21c540e600425d6d3491794010875978b64950049a04eb69a91400eb2f16c922250039cbc491d885400e7632510e6f50049a04943785d400d34a97842015004be04e72d9254010273b19288750039d8a6f2f1254012675b4d385e5003acbe5b2484140126759788c2a500499d6b12f0a9400eb73a50bc30500409ce943096d4010273978b6495003acde5e24835400f5759bcbe4950040a02e72d9254012d2f124762150039cde5e2483964ceb69af128316003ad286f2f051400eb73b192887500409a68e438054010273a50b63450040164942f88540102739bc9649500405f0eb4a1bd4010273b4d2487500499d4d347179400eb73978b649500499d4d32f1254012c699789221500260de5e10805400f3759bcbc49500405d6e72d925400e769a50bc1e500409ceca4a21d4010075a08de4950034d245e10805401134a178b6215003fdd6e769925400d34a1784400500329285e10805400eb55a50bc5b5003b5ced34a1794012680bacb64950049a048e438a94011c69a50bc21500499a6982f085400eb4a208de1050039da6942f0c940102439bc9222500439d6d32f9254011762a50de5f5004b0be5b24885401264a1785e215003ad645e1500540126491785421500409ce8736125400eb69a74bc0150045204e75917d401108139da69450039d8a942f8a94012c4a1787621500499a6942f081400ec75a50be2a5004be04944696d4010175a50de175004a1285e2d8854010175b4d1a87500409ce94378f940094379784215500409ce942d95d4010277b9d286f50034d285e108014010273ad5285b5003e9d6942f16d4012c2f16c922150040a02944696d4010273b2d288750039da65e2488564ceb69a510e31600499d6d34d979400e762a50bc2a500499d69d2f0a9400ff75b9cb649500250bc5b11001400ec75a50bc2a500409cebc4a0a94012c69a4cbc2150039d64942f83940126813bd286f500499d6d3551794012969a50bc21500451d6e7591794012669a390e0e500409cebc592514010e7597cb6495004218a94379794010175b4d2487500499d6d32f11d4012f81250b622500471d66f2f125400eb69a50bc03500499a65f1f0854010273b99a68e500409cee669925401268133d1c8750039cbe5b24885401268a3ad645e50040a02942d889401108139d285b500499a6c54e9794012669a70bc21500409ce943216d4010273a50c45b50049a04d669a39401024a1bc962250039d285e1d885400942f16c420050044dd6942f0a94010075b192887500499cec64a21d4010075978b64950039cbc5b24885400eb73b4d485f5
  | 6, 0 => 0x933acde5e2482da4c984a1bcbc216003adce942f0a964ced75a50be2a693409d6e669a419d6e74a1bcbe53698499a6942f085a32eb73b4d285f693409d6d34a209a4d0b75a50bc2a693409ce94439b18012665250bc215933acde5e24819a4ceb4a178b6466873ad286f2f925a4ceb58a50bc5b685bad286f2f089800e769b15285f500499d6d34e97d64c944517cb6216933ad286f3417da4d2275b4d1c5e6932510c5f2d885a4d0275a50f26f6931bcbc4920885a4d2275b4cbc4960039cde5f24885604e74a17cb655675b9d6e943797d801108139d286f5933ada6942f1559d6e63e1bcbe016933ad94942f0bda4ceb6531d285e693409d6e64a16da4c942f96c68216931bcbe4b24885a4cd34921cbe21675a510e6f2f829800eb73ac9285e575a75286f2f0059d6e74a21cbe2a6933ad146f2f9259d6e769a50d25e68ec4dd69437979a4ceb4a1bcbc2c6933acbe5b24839a4ceb4a1b8bc2a675b9d286f2f8a9a4cca4a21cbe21675b9da69435179a4ced75a50bc2a600499d6b22f0a95d6e75aa510e6f696499285e2d885a02eb4a2350e6f675b9d72943797d928803797c42016893acde5f24805a04eb439bc920168139d285f2d961a4ceb5ba50de5f6933ad286f2f165a4d0269a390e6f675a9144943797d800e769b15285e500499d6d34e979616eb4a178b6016933adc4943397da4ceb6d250de5f600409ced35e25164ceb59250bc2a68a3adced34a179800e73797892215963acde5e24885a4ceb4a1bcbe2569339da6942f085a4d0275af0b64969342da6c54a179a4d0b401bcbe4968139d78ba4a1bda4d0b37978922168b2d1286f2f805a02eb73a50de4b6933ada69d4a179a4c943a1bcbc216932f9286f2f885a1ceb439bcbe4968939d28803797d9ce9437978922168b3ada6942f005a04eb73ac9285f68139d2887401bda4cd3491bcbc216933ad786f24839a4ceb69a38bc01680bad28873f9bda4ceb4da50de5e6933ada65e24805a00943797cb621675b9d285f2d961a4ceb7317cb649675b9d286f2f0a99d6e769b09285e673b4d8a944397da4ceb69a750e5f693409288e4396da4ceb68a50d45e69334d28802f885a4d0275b4d1c87693449d6d32f9259d6e74a178b655693329286f2f085a4d0275b4d0e4968a409ce942f96da1ceb4a1f0de5f673a1cde5f24885a4ceb6a34d285e693451d6d34a179a4ceb4a17cb643673b4d8a943797da4ceb69a74de5f6933adceca4a179a04e75e250de6764a1bcca5e10805a2ebc4a1bcbe216931bcdc5e24885a04e769a50be5b675b9cde5e24889a4c944721cde0e68139d7894379a5a61264a178b62168cbadce942f96d8010273ad9286f569af1285f10805a4ceb4a1bcbc2e6759bcbe491f005a4ceb69a49005f693251245e2d885a4ceb69a48bc21675a510a6f2f8059d6e737978924068139d7894379a9a02eb4a2490e6f69321cfc6f2f885a4ceb69a50bc2d6933ada6c24a179a28eb73a50be5b6933ad287037979a4d16759bcbc41675b9dc0943797da02eb4a21cde22696250de5f25885a4ceb65250bc21693250de5f1f085a4c94451bcbe16693459d6942f0a9a4ceb4ea50be5b68a409cebc4a1bda4ceb2f92c923b6932fd286f2f871a4d08759bcbc4968b3ad286f2f0898011375b4d285e5933ad2e942f96da4ceb3797892226973acde5f248f9a26eb5e250be5b60039d285f2d83964ceb68250bc2a68dbacde5f24805a18eb4a21cde5f673b4d8a9437979a4ceb69a74de5e688409d6e74a1bda4d1975a50be5b693409d6dd4a1bda04e769af1286f6933ad286f2f0c9a4c9c4a1bcbc2168f421d69437979a4ceb379789240675b9d286f2f825a4c6f2f124421268cc4dd6943797da4ceb69a510a5f675b9dcc943397d9d6d34a17c6801693459d6b24a1799eeeb4a1bcbe4b6932f1285f15085a10bc4a1bcbe21600409cebc4a16d628eb73a50bc5b69339d285e2d885978943797c44216003adce5e248ed626eb69a510e5f6933adca6f2f925a4d0275b99a692675b15286f2f005a4d075a250de5f693409d6b437925a4d0b75978923b6933ad3a942f16d801198139d286f575b9da6942f16da4d0275b4d0e7c675b9da6c54a179a4ceb3797c9223684b9d286f2f085a4ceb6ba50de5f60039d789437839604eb73b4d789468b3ad285e2d805a4ceb379789244675b39286f2f0059d6e7379789221693409ce94378d1a4ceb2f16c9201675b9d48943797da4cd35e274be21675ad9689437805a4d1669b15285e6932f164942f885a26eb4a1bcd45e693458de5e248858010273b4d2887593251005f2d8858011375a50be5b593449d65f2d925a4d0275a1cb6496004b5d65e248ed64ceb4a1bccc5e693451d6942f16da20eb739bcbe49675b9d0e5f248eda4ceb6e9bcbe496813ad286f25805a4ceb4a218be2a693459286f2f8e5a4ceb5e208de49675a50de5f11075a4cdb4a1bcbe2160034d285e108056291375a50de5e69344d286f2f085a10eb4a1bcbe34693425286f2f085a4ceb4a1d4de5e65e250be5b10805a4ceb439bc920e600401d6b24a17d64d0275af0de43675b9d6c94439bda4d024a1bc68216
  | 6, 1 => 0x933ad949437179a4ceb6ea51046f675a50de5f11805a4d0273a1cde49680badcebc37925a4ce63e1bcbe216003acde5e2488964ceb69a50bc2268dbada6942f805a4cd14a21cbe216933ad46943797da4c942f16cb4216843ad288e379799ced34a1bcbc216843ad286f2f125a4cd34a178421268b250de5e108059d6943797892226931bcbc4910805a24eb4a17cb601696399286f2f885a04eb4a21cb601685badce6f2f125a26eb4a1bcbe34675b75286f2f8058012675ac8bc49575b4d1c6f2f005a4d0269b1528876003ad285e1d80564ceb37978b449675b4cde5e24805a4ceb4721cbe2a6933ad2890439b1a4ceb69b1978946933ad0e5f248a9a10eb439bcbe49675af1288237805800e74a178b6215963ad285e2d885a4d02439bc9221675b9da692379798012675b59a694593351286f2f085a4d144a1bcbc216813ad288737841a4d024a17cb622675a1cde5f248899d694439bc1c01693405d6bc37925a4d0b4a178b621693409d6d35a25180101803ad285b5933ada68e35179a4ce24a1bcbe2168139d789437889a02eb73af11e6f684bad288d37979a36b44a1bcbe016933ada66a2f125a4ceb721bcbe4968fbadced34a179a4d027597c922a6933ad726f2f9259d6e765250de5e6933ad78942d8399d6e769a50bc21600409ce94378d1400eb2f16c92015933ad287a37979a4ceb5d17cb649675b9cde6e2f1259d6b43797c9201675a50bc5b29005a4d0b75b4d225e693459a6942f085a58bc3797c9221693345286f2f085a4ceb2f96c9243693455d6942f16d8010175b9cde49575b4d0e7c2f8059d69447178b6016933ad2874379799d6942f16c9201673a510e5f2d885a4cd368250bc216883adced34a17d9d6e74a248bc5b675b9d28833797da4ceb56a50de5e6933ad286f2f935a4d0275b61286f6933ada6bc4a2099d6e74a178b622693449006f2f925a4d025e250de22693409d6b22f925a4d0243a00de4960044d286f2f08564ceb69a510e0e69347dd6d34a179a4ceb2f96cb0496933ad1c6f2f0a99d6872f96c92016803ad28902f96da4ceb37978922a675b9d286f2f8f9a4d007597cb6496933ad9294379799288a3797c4201677badce943797da6b2675978b6496933acbc5b2a925a4c6f2f9247c216932fcde5f24885a4ceb68a51005f6933ada2942f085a4c94429bcbe216813acbe5b24805a04eb73250de0168139d288d439bd9286f2f8d0420160049928712f08564d0269a38be5b6932f1306f2f885a652675978b6496933ad28833797da4d0875a50bc5b693269286f2f085a4ceb4a1bcbe36675a89286f2f92da4ceb4a178b622693409d6cf4a21da2694439bcbe2168dbad285f2d8058012675b4cbc465933adacd34a21da12eb4a248de5e684c21d694379799ce9437978b621675b9d78942f8a9a4ceb6b34d286f68139d2887431bda4d0275a00de49684bad286f2f089a4ce762a50de5e693409d6a44a1bda4ceb69a50bc026933adc06f2f925a030075a50de5b6933bdd6943797da451c75b4d285e6933adc87c3797da04e74a21cfe6f675b4d285f25805a4cd34a228be216933adb8943797da4c6f2f124421f69334d28862f885a0501803ad285b6932510e712f885a4ceb6c1bcbe496759bcbc5b24805a4ceb4e250de5e6813ad786f24805a02eb73a1cde496933ad7494411bda4d127597c923b69334d285f1a085a4d0275a1c923b673b99286f2f885a4d0a759bcbc4960040dd6943797964cd24a1bcbc21693409d6b44a16da16eb4a1a8bc016933ada6872f9199d6e75e2c9285f68b3adce6f2f125a5f2681250b6216932511c5f2d839a4cc54a1bcbc21675b9d285e2d885a4d0273a50de4b6933adcc672f925a28eb739bcca5e6933ad286f2f9159d6e63797c92016004b0de5e248856592669a50bc2169340928873f9bda4d164a178b6216812511c8737805a4cce4a1bcbc21691c4dd6943797d9d6e76da50de5f6933ada6c64a21da4ceb652510c5f6813adce94378d1a04e74a2490e6f693401d694411bda4c763797c9221685bada6942f005a20eb73a50be5b693405d687379258012675a50bc2c5933adba942f96da4ceb69a38bc5b673b4d8abc4a17da4ceb69b151c5e6933ada65e2d925800eb73a50be2a596250de5e24885a4ceb69b14bc4968139d2887378898010273ac9285f5933ada2c34a179a4d1b4a1bcbe39673af0de5f24885a04eb4a208de016933ad486f2f925a4ceb57250de5f6933ad28872d839a4c94389bcbc216933ad9c9237979a4d024a1bc96216773ad286f2f8d1a4d1b5a250be5b675a50de5f258899d6943797cb001693451d66f32979801268134d1c875933ada06f2f125a58873797c92216933acde5f248e5a4ceb699bcbc46689bad28803797d9d6d34a1785401693250bc5b1082d9d69437978aa01693459d66f2f8f9a4ceb5a17cb649600499306f2f08564d0273af1206f693409288737889a02eb5e250de22675a8928873797d8012669a48bc2159340978b437925a10eb5ca50de5f6931d8de5e248858010e759bcbe495933edd6942f16d801004a17cb6215933ad6894378dd9d6942f96ca6016
  | 6, 2 => 0x75a1cbe491d805a4ceb6a250de5e6004b1a6942f0855d6b44a17cb601673b5578943797da58bc4a17cb62169342dd6c54a1798010175b9d285b500498bc5b248855f0eb73a50de5f675a510e6f2f835a4cf475978923b600499d6d35217d64d0275b2d28876933ad989437979a00eb3797cb649600401d694411bd5d6b64a21cde0169334d28762f8859ce9437994bc21693405d6d34a21da04bc5a250de016932d0de5f24885a4c942f16ca42164a1d8de5e10805a4d0075ad9286f69342dd6ce4a1799d6e764250de5e68139d7894379b1a4d104a1bcbe2169334d0e7c2f8859d694379781601681401d65f2d925a4c9447178b62169342d286f2f941a4ceb69a00be49693250bc5b248859ced35e250be216933ada68e2f085a04e74a240be5b69340928874016da4ceb699789221693409ce5f2d9259d6e73797c923e693409cee64a1bda04eb5b250de01675b9d28853797d9d694379780c016933ad285e2d8a9a2eeb5e1bcbe496933ad8a942f0a9a4d0275af1282a675a50de5e2d889a58d34a21cbe216933ada6942f8e5a4ceb4a210de5f698499d65e2d925a4ceb59250be0e6913ada6942f005a04eb5e250de226932fd285f2d885a4ceb3797c944969321cbe5b24885a4ceb4a1bcbc2b693250de5e23085a4cf875a50de5f68139d285f2d9519286f2f92c4201680badce943783da4c94441bcbe21600409cebc481bd5d6943797cb61064a1bcbc210c005801024a21cde225759bcbc491d8059d6943797c4417675a51146f2f805a4d022f96c9221693409cc9437885a4d0269af1689469334d28762f0858010e75b4d285f5813ad285f2d8419d6942f96c1c01681401d6bc379259d6e64a1bcbe226933ad7e6f2f925a4ceb69a50bc0b693409d6bc59251a4cb44a1bcbe06681405ce943796da12eb739bcbe49693409cebc37925a4d0275a51005b68e3ad78943797d8010273a510e6c5933ada6942f0199d6e769a50be3469344528803797d800eb73b4d1a5e575b9da49437979a4c94399bcbc216933adce942f0eda4c942f16c421f693409d6e669a39a00eb4a1bcbe5560039da6942f88564d0275b99a6496813ad78942d805a4ceb2f96c9221680badce944396da05004a2390e6f685a51006f2f805a4cd34a17c962169634d286f2f08580117759bcbe495932f5286f2f885a1694379784201693409a6c55e251a4ceb4fa50de5f6931bcbc5b24885a4d2275a50bc2a6843ad786f2f925a4d1662a50de5e693409786f24885a2ceb73a50bc5b675b9d9c9437979a4ceb37978921f675a50f26f2f805a4d0275a50c85b6933acde5f24915a04eb5e250de106933adce5e2d9259d6bc3797c9222675af1286f07005a050175b9d285b675b9d286f2f8119d6e74a1bcbe176773ad78943797da0ceb5e250de5f675b99285f2d805a4ceb69a00f85f675b9da68d4397da4ceb4a17876216004b1285e2d885612eb739bcbc496933ada6922f92da4d0273a51046f69334d285f15085a4aeb73a50de5f6803ad286f2f961a24eb69a50be016813ada69443805a4ce63797c9221680bad78b34a1bd9d6e74a178b6546813adce943792da4ceb4a1785429693405d6944396da04e74a234be5b60039da6942f085658eb69a50bc216933ad005f2d9259cebc4a17cb6216933acbc5b248859d69437978441369342da6942f085a4d0275a50de5369334d285e10879a4ceb4a1bcbe176933acec6f2f925a4ceb68250bc5b6003ada68e2f005632e74a1bcbe216933ada6bc4a0399ced54a21cde5f6003ada65e24805658944397cb6216933ad285f2d8e5a4d13759bcbc49693425d66f2f1259d6bc2f96c92016003adced34917964c943797cb021693489a6c54a179a4ce34a1bcbe21600421d66f2f92564ceb4a178b65469342dd6d349179a4d025e250de3969334d285e15085800eb3797c9222599c99d6d3471799ced34a21cbe21699c99d6d32f1259d6e769a34de5e693250de5e2a885a4ceb5b2510e5b6003adceca4a179602eb73b99286f69340978b44a16da4c943b178b621600439d6942f96d64ceb5e240de6c69334d286e2f0859ced34a1bcbe216933ad285e2d82da4d0b75b29285e675b9da6942f089a1708759bcbc49693409d694438a99d6e7379789241600471d6943797964ceb2f16c9246689af1286f2f8858012668a50bc2154a1bcbc21090059d6d34721cbe016933adacd35e251a04eb4a21cde22675b4d0e5f24805a4d194a1bcbe21693409d6b64a16da4ceb4a178b6066933ada6922f0a99d6e74a17cb634693250be5b298859d6e73797c964969343528803797d9d6e769a490e5f69ac99d6d347179a6b2675b4cbc496933acec6f2f125800e74a17cb6215933ada6942f0a1a04944717cb6016933adbc943797da04e74a248be5b675b9d94944397da589437978b621675b9d288d2f16da04eb5a250de01600499d68e2f0a964d166aa50de5f681401d68737925a4d2175b45285e600499d65e248a940108759bcbc49593421d6d34a179a3eeb73b4d285f6933acde5f29925a04e74a2410e6f6759bcd45e24805a28e74a1bcbc21693250bc5b10861a04e74a17cb6226
  | 6, 3 => 0x75b9d286f2f81da4c6f2f1247621693409cebc4a16da4d0b75a50bc5568bbada6943797da26eb439bcbe49693489d6d349179a4ceb73978923b6933ad166f2f9259d6e769a50be4b684c09cebc4a1bd9d6e737978b6496933ada6943b179800eb59250bc01593475d69437979a4d0275aed285b69339d7894378398012675a84de5f5813adcebc379259d6944397c54016933ad74b24a17da0494439bc4201600499d6d32f10564c943e9bcbe2160045dd6942f96d6050075b4d2887600421d6d34a17964ceb69a390c5f6933ada6862f9259d6d34a1a8bc016843ad78942f96da4ceb4b250de5e6933ad42943797d8010273a1cde4959340978942d885a4d0273b4d2887680badced35e251800eb69a50bc22575b9da6942f8a9a4ceb4a178b61f675ae5286f2f8059d6bc4a17cb622675b9d286f2f831a4ceb4017c923b6933acbc491d885a4ceb69238de5e6933ad8694379799d6e7731bcbe496933ada46f2f125a4ceb632510e6f6003ad286f2f021604e74a1bcbe586872510e6f2f885a4ceb68a50bc2c675b9d286f2f01da04e74a2390e6f684badce942f16da04e74a21cde49693250f26f2f885a4d024a2390e6c697c9a04eb2d9258006f2f1244201593409d6c64a21da32eb4a1bcbe22673b1578943797da4cd34a17842016933ad8a6f2f125a4ceb4a1ecde5e693401d6b24a17da16eb73b4d285e6932e8de5f24885a4ce64a17cb6216933ada6872f905a04e74a17cb65a693409d6943096da4d154a200de5f6933ada6942f169a4d1675a38bc5b6933ad9c8e379799d6bc4a1bcbe0d6933ad5c942f96da4d1675978b64964a238de5e10805a4ceb671bcbc49693409a69443885a2494401bcbe0164a1bcbc4910805a04eb59250be016812510e8037805801024a17cb622575b4d28872f889a4d0175b4d7894673a51246f2f0859d6942f96cb001675b9d286f2f9619d69437978540168b44dd66f2f1259d6e771a50de5f675b4d286f2f8899d69449178b65a675a510e6f2f821a4ceb69ae5285f675b9da6942f0a99d6942f16caa0168c401d6942f96da2eeb5a250de5f6933ad286f2f01da4d1375a50bc5b696250de652f085a4d0975a50bc5b65fa50de5f108059d6e74a1bcbc0c6439bcbe4910805a4d0275a50b634693449d6d34917da4d02759bc9649693409d6d34921da4ceb4a1a8bc2a675b9da694371799d6d35a250be01675b9d9a94379798012669a38bc2159634d78942f885a6b26379789221600405d6e769a51401266997892215932f0be5b24885800eb4a17cb6225933ada6942f8c9a4ceb69a50bc1e6003adced14a17964d0275b292887681401288e2f96d9d6e74a17cb65369342dd6d14a179a4ceb3797ca049693471d6d34a179a6526379789221693421286f2f085801025e250de22585c21d6942f16da4ceb4a17cb63369346968943797da4d0269a510e806933ada66f2f105a28eb4a1bcbc226813ad288037805a2eeb4a1bcbe5b693489d66f2f1259d6e04a1bcbe01693251126f2f885a10eb69a50de5e6933ada6863e17d801007597cb6495933ad286f2f0319d6e75e251026f675b4d286f2f089a4ceb6c250ce5f698499d6d347179a4ceb4a1d8bc5b698499d6d32f125800eb73b21285e575b61286f2f805a4cd34721cbe2169334d7e942f885a4cd34397c92216803ad285f2d9499d6e7731f0de5f6933ada6b22f0a9a4ced75b4d285e675b9da2944397da00eb4a238be5b675b9d285e2d969a00eb4a17cb6496873ad28803797da04e74a21cf86f681401d6944396d8010875a50bc5b58139d78b34a1bda4ceb4317cb649685bad286f2f035a4ceb731bcbe3e693409ce944396da02eb73af1285b6003ad285e2d88962ceb4a1bcbc086933ada6942f0c9a4c9d379789221693395286f2f885a4ceb4a178b6416933ad68942f8a9a10eb5a250de5f6933ad0480379259d6e64a19cbe0160049a04e669a3964c6f351789221693250de5f11885a130273a510e6f693409d6d34a201a4ceb6a9bcbe49681250de5f2d889801262f96c922158cc05d6e74a1bda4ceb60250be5b60039d8a943797964ce74a21cde0e6813adce8737925a4ceb4a178b6596003ad285f2d84164c942f16c4201675b9d90944397da4d0275a1cd8496003acbc491d805604e75e250de6e69342d8a9437979a4ceb4a1e0de5f685badce942f16da26eb4a1bcbe4b69334d285e1087d800eb4a1bcbc0d575b4d285e2d8059d6d362a50bc016813ada6bc4a0058010280b9d285b59340928872d885a02eb73b4d2887675a00de5f248059d6e76ca50de5f69340978b34a1bd9d66f2f12442016933ad68b24a17d9d6a44a1bcbe01675a510e5f2d889a4d0a75b4d285e693405d6bc4a16da20e74a1bcbe21693375286f2f885a4cd3471bcbc216933ad8a942f8a9801264a1787621580badced34a1bda4cd33797892216932f1288237885a4ceb72250be5b68b3adced34a1799d6e768a50de5e6933adced347179a4ceb3d1bcbc496933adced32f125a4ceb5ca50be5b675a50de5f1c8059cec54a21cde5f600409ce943792d604eb4a17cb622675b9da6d04a179a4d0275a50de3e6
  | 6, 4 => 0x933ada65f259259d6e773250be5b681401d6b24a17da16eb37978920169334d286a2f085a4c9b4a1bcbc21682bad286f2f005a4ce44a1bcbe216933ad287d3797da00eb4a17cb6586933acf66f2f125a4d0273ac9285f6932e5286f2f885800e74a21cde0e5813adced34a21d800942f16c42015933ad8a942f16da4ceb4921cbe2a680badce94378d1a4cd34ea1cbe2169342dd66a2f125a4cba4a17cb621673a50de6e2f085968943797c4201693351a6942f085a26eb4a1bcbc5b69334d3a6f2f885a4ceb69a48d45e675b4d28802f8059d6ca4a1bcbc01675b4d285e10805a20eb4a234de5f6933ad6cb44a16da4d0275a50b65368b44dd6942f16da4ceb461bcbe496003adced34717964ceb4a17c542169340964942f885800eb73b4cbc495934898a9437979a4ceb65250d45e675b9d785f2d925a08eb73a50de5e693250be5b2c085a4d0b75b4d1c5e675a50de5f25005928872f96c420168e3ada69437979a4d0b75b4cbc49693250de5e15085a26eb73250de5f693401285f2d885a4ceb73a50bc2a69ac99285e2d885a4c942f16caa21698498de5e24885a32eb739bcbe49693409d68237925a4d2075b4d285e6803ada6942f96da4c9d4a17cb6216933ad288037939a4d0275b4528876883ad287f3797da04942f96c420169334d68942f8858010075ad9286f5933ad0e6f30125a4ceb3797cb049675b9d28873783d9d6943797c7c01675afd286f2f8059d6e76fa50de5f6933ad285f2d941a4ceb4a1bcbc2f699499285e2d885a4ceb491bcbc2a69334d3a6f2f085a4ceb69a38bc2a6933ada65e248a9a4ceb4317c923b675b9da68e4397d801027397cb649500409cee64a1bd5d6e769a1cbe49696250de5f1a085a4cf4759bcbc496933acde5e2a925a4d2275a50bc5b693489d6c54a179a4ceb4a1bcbc286933ada68e37179a4d0475a50de5e6933ada66e2f125a4ceb63250be5b68139d285f2d949a4ceb4a200be2a6843ad28803797da4ceb73ac9285e6933ad6c94431bda4ceb4a178542168139d288e2f96da02eb73a510e6b68139d285f2d925a4ce04a1bcbe21675b9cde692f125a3eeb73a50de5f675b9dca943797da4d19759bcbe496933acbe5b299258012675b4cbe3e5973ad286f2f8f9a4cd362a50be21675b9cde6a2f125a4ceb4a1dcde5f693361286f2f8859286f2f16c4201675b9d286f2f88da4d1875a50be5b693409d6bc4816d9d6bc4a17c54016933acbc5b24905800eb7397cb6495812f1286f10805a10eb4a244de5e6883ad28923797da02e74a21cde21693275285e2d885a4ceb69a74bc21692421d6943797da050075b4d78946883ad286f2f889a4ce769b15285e600409cebc37925612eb73b4d285f687c01d6942f96da4d0273b4d7894673b99aa943797da4ceb59250bc2168a3adce6f2f125a4ceb6aa50be5b69339cde5e24885a4d0262a510e6f6813adce944396da4ceb632f1286f69339928672f885a4ceb2f16cb449673250de5f108058012675b59286f575b9da68e37979800eb73a50bc3b5933ad3a6f2f1259d6e7699bcbc49693250de662f0859d6e75e251046f675af164942f805a2ceb471bcbc01693409d6d34821da2ceb3797892016933ad286f2f891801262f1247621575a51005f2d805a3eeb73a50de5e675a50bc5b108058011775b4d285f5933ad286f2f111a4d014a21cde21675a50de652f089a36e75a250de5f69334d285e2d885a4d0275b99282a6933f1d6942f16da4cd362a50bc216843ada6bc4a17da4c943a9bcbc21693409a6bc4a085a4c803797c92216933ada6942f07d800eb73978b649593409d66f248f99d6db4a1bcbe01675b4d78942f889a4ca44a1bcbe21693451d68e37979a4cf6759bcbc49693451d66f2f125a04eb4a1bc680169342dd65e2d925a4ceb711bcbe49675b9d285e2d9499d6bc4a1bcbe08697c9a04944716da4cd04a1bcbc21684badced34a179a04e73797cb649600409ce94411bd5d6e769a1cf85f675b9d288e2f16d9d6e74a178b6496933ada6922f16d9786f2f92442016933ada6c549179a4d0273ad9286f693425d69435179a4ceb56a50bc5b69321cbe491d885a4cb44a17cb62169347dd69437979a4ceb69a1cbe3e600499d6c64a21d5d6943797c66016933ad94942f16da4ceb65315285e6933acbc5b248a9a2eeb4a1bcce5f6932d9288737885a4ceb699bcbe3e675b9d0e5f2d925a4ceb5e250c65b6933ada6d047179a4ceb69b40bc4968bbad78942f96da130273a50be5b6931bcbc49230859d6943b1bcbc0160044dd66f2f12564d1375b4d285e693409288e3792da4d0975b4d285e693409d6d34a0d1a4ce74a17cb60e6813adce5f2d925a04eb73b99286f673a50de5f1a085a4d027334d8a94600421d6d34a17d626eb4a1bcda5e6933ad82942f96d800eb4a1785401593489a6942f0859d6943797ca6016003ada6942f88964d1b62a50de5f6933ad74942f8a9a4ceb429bcbe49675a50de5e20805a210175b9d286f681401d6bc4a16da4d124a1bcbe506933adacd362a51a4ceb4a17cb63e6933ad7e942f96da4d024a21cde50685c21d6d34a179a4ceb58a50de5e6
  | 6, 5 => 0x24d165a250be5b69334d74942f885a04e75e2d1286f675a50de5f1a089a4d1b5a1bcbe49600471d6d34a17d401264a17c5421589bada694379799d6943797ca0016933ada6ce4a1799ce943797cb60e6933ada2942f16da2d135a250de5f675b9cde5e24919a672669a50bc21675b9d78943783da44eb4a1bcbc0168b44dd6d34a179a4d1e75a50de5e693441d66f2f925a44eb73b4d285e6931bcbc4910819800eb4a1bc440f50044dd6942f16d4012669a74be21575a50de5e110659a6944397c42016934098a942f96da4c94379a0be21693409d6d34a12d800eb65250bc01573a50de5f25885a04e75e250de5b689bad68943797da4d024a239046f69ac99a6942f0859d6e737978923b6813ad7890378059d66f2f1248201675b9d286f2f875a4ceb2f96c923e64ea50de5e10805a4ceb4a214be5b6933adb0b64a1bd9d6942f96c6801675a51048037805a4ceb69a50be50600471d6d34a1795d66f2f92c9201693228de5f24885801264a1785421500421286f2f0856652669a50bc21693250de5f29885a4c863797c922164a1bcd45e108059eeeb4a21cde5f68a409ce94439bda02e75e250de21600250de5e110855d6d54a1bcbe01689bad28853797da4ceb3797c923d693250de5e20885a4d0275b98de49689bad28872f96da32eb59a50de5f6813ad2887360059d6bc4a1bcbe056803ad285f2d955a04e769a510e6f675b2928872f805a4cd469a50be216934098abc4a1bd8012675a50bc2f5813adcebc4a16d8012675a48bc2a59346dd65f2d9258012669a74bc215933adba7c3797d800eb73a50de0f5933ad70943797da4ceb4a17854286933ad286f2f8758012659250bc21593250de5e2d0859a694379784201696498de5e24885a330275b9d286f6932510e5f15085a1094439bcbe21675b9d28793797d8010273a510e5b593409d69443961a4ceb62250de5e6933ada6942f0a5a4d1675a90de5f69334d3a942f085928873797c4421693405789437885a4ceb69a38be4b6933ada69441201a4c943797c54216
  | 7, 0 => 0x49968943797c42c0081401d6942f96da4cd34a21cde5f10b8024ceb69a51005f600499d6ca4a1bcbcc00933ada6942f085a4ceb4a21d0c5f2db8024d0273a50be5b6003adce873797c92d2675af1285f2d885e4ceb73b4d28872fb801d69437994bc0160045dd6bc4a1bcbec00933acde6e2f125a4d0b75a1cde5f24bc99d69443a09006f7933ad0e6f2f92c92eeb73a511c873797dc00eb69af1285f00b499d6943797cb6347933adaa94439bcbee00933ad286f2f9299d6e74a21cde5f24b8024c944397cb62169344dd6bc4a1bcbef2684bad78943797de4ceb69a490e6f2fbc49d6e74a21cde5f700499d69449178b6d2675a511c6f37179e4ceb4a1bcdc5e24bc99d6e74a1bcd45e7933ad287c3797c96e0093409285f2d885a4ceb69a510e5f10bbad2887401bcbe0179339978943797c42e0081401d6bc4a1bd8012675a50de5f1f30024ceb5fa50de5f6933ada6943797c42e0084badce943797d801268139d789437b42e10eb5e250de5f793451d6e74a1bcbcf2675a75286f2f085e4ceb4a2490e5f2dbc99d6e769a50de5e7933ad286f3517842eeb5e250de672f805e4ceb5e250ec6f2fb8024ceb4a17cb6216000022eeb4a1bcbeb2675b4d78ba4a17de4d0275a51245f2db8024c9437978b62169346dd694379b8bee00933ad78942f8a98010875af1286f2fb0024d025e250de21675af1286f3517c02f26813ad2890439bdc012675a50de5e0fb0024ceb73a50bc5b6003ad78943797c44d2675b4d28874017de4ceb732510c6f2fbc0a00eb4a1bcbe5b7933ada694401bcbef2675b4d286f2f085c010975b9d286f2f349a04e74a1bcbe5b700499cc943797c42d0b75b9d78943797de4ceb69af128672fb8024ceb5e2c9285f60049a2ceb471bcbcd2675af1286f2f969dd6d35e250de5f00b8024d16759bcbc49675b9d28873e1bcbee00933ad28802f96da4ceb4a248de5e2dbbadcebc59a50de5f700499d6942f16c42d2675a510e6f2f87de4ceb73a510e5f2dbc9a2ceb4a1bcda5e7933ada6bc4a1a8bef2675a510e6f2f8f9c012675a50ec6f2fb499d6bc4a1bcbe53700499d6db4a1bcbed2681250de5f2d885c000075b4d285e00ac25d6e74a21cde5f70049a26eb4a1bcbcc0093425d69437979800eb5e250be5b00b0024d0275a50de34600499d6d35d250bed26813adce942f96dc0000933ad285f152800010875a50de5f575b9d7894379b8bee00932f0de5f24885a4d1675a390e6f2fb80000eb4a1bcbe22593459d6873797c92f2675a510e5f2d885e4ceb5e2cd286f2fb802170875a50de5e600499d6943797c66c0075b4d28872f805a4d1375a510e6f2fbc99d6bc4a1bcbe2a7003adce943797c96d268d3ad78943797de4ceb70af1286f2fb8024ceb4a1d8de5e6933adce9437978b6f2675af1285f2d955e4d0275b9d789437bc99d6bc5ca50de5f7933ad74943799cbef2675af174942f96de4ce64a21cde5f10b802050075a510e6f6000024ceb4a17854a0000421d694379795d6bc5a250de5f00b8024ceb4a1bcbe53600499d6863797c92c0075a50de6a2f005801268139d288737b00202eb73af1286f600001d6943797844b2675ae9286f3517dc012675a50de5e20b499d69443a00be5b7933adcee64a1bcbef2675a511c863797de4ceb4a218de5f24b80001263797c92215933ad286f2f16c42f26893ad28863797de4d0275a510e8637bc9a16eb5ca50de5f70042dd6e74a1bcbcc0000499d6b24a17964cbc4a1bcbe210fb8024ceb4a1bcbc5a6003ada6943797802c00933ad28872f8a99d6bc4a1bcbe5b00b80210eb4a21cde5f60049a0494439bc42d2675b4d74943797de4cf075a50de5f1a3c997ebc4a1bcbe217003ad28873797c44c0093405d6bc4a1bd8012675a50de5f15349a14eb5e250de5f7933ad28873797c82f2675b99286f2f885e4ceb69af168942fb8024ceb69a50d45e69345a26eb4a1bcbce00933adc8943797da4d1675a1cf86f2fbc59d6e75e250de5f700499d6b94a1bcbec00003ad285e2d80564ceb73af0de5f24b8024ceb5d250be5b6003adce94379b8bcd0b75b9d28873797dc00eb5a250de5f00b3adce94439bcbe4b7004b178943797c42c0000405d6e74a1bd40000931bcbc4910abada694439bcbe0179346d78943797c42f26893ad28923797de4d0275a51248737bc99d6d35e250be5b700499288e3797842d2675b4d8abc4a17dc012689251006f2fb0024c943797892216933adb0bc4a1bcbee0093409d6b24a17d80126812510e8037b49a04eb4a1bcbe5a7933ad0e863797c92f2675af0de5f24885c012675a50be5b2c3499d694439bcbe167003ad28872f96c02c00933ad286f2f0a9a4ceb73251006f2fb8024d0075a50be5b6933ada0bc4a1bcbee00933ad285e2d955801265fa50de5f10b0024c873797c9221600409d6942f96c02d2675a510c7c3797dc012675b4d68942fb3adccbc4a1bcbe017932511c873797c42f2675ae968943797de4c94439bcbe4910bc9a2494439bcbe21793459d6943797c96f265e250ec6f2f885e4ceb70a510e6f2fbc99d6bc4a1bcbe0b70049a04eb4a200ded2675b9128873797dc012675b81286f2fb49a04eb73a510e6f7933ad78943797c0ce0093250de5e1087d8012675b4d8a942fb0024ceb6c250de5f6003ad286f2f16c02c00813ad78943780580126759bcbe4910b00202eb73a510e6f6933ad78943797c72f2675ae9286f2f96de4d0275a50be5b2abc99d6b44a1bcce5f70049a14eb4a1bcbcd2675af168942f96dc011675b9d286f2f30024ceb739bcbc49600499d6e64a19cbed2675a91286f2f92dc00eb73250de5f00b000012c4a1bcbc215932510e6f2f8843ef2675b9d288e37979e4ceb73a50de5e24b800012675978923b593401d6943797cb6e0093250ec6f2f8859d6e75e250de5f1a3c9a04eb4a17cb65870049a02eb4a21cdec00933ada6942f16d8012675b4d8a942f30024d0275b4d78946
  | 7, 1 => 0x499d66f2f16c92d2685bad74943797de4d1675a51006f2fb8024d0275af0de4968a3adcebc4a1bcbef2675b99aa943797de4ce75e250de5f10b8024d0b75a50d45e6933ad78942f96cb4f2675a511c6f2f16de4ceb5e275286f2fbc99d69437978b649775b9da6bc4a1bcbef2688bad28873797dc012675b4d285f153459d6bc4a1bcbe01700499d6e63797c92d2675af1285f2d94de4d1b75ad1286f2fbc2dd694439bcbe0170049a04944721cdeceb4a21cde5f25805c000075b9da6942f2c99288a439bcbe217932510e863797c42e0075b9d78942f96d8012685bada6942f349a28eb5e250de5f7932f1286f2f88438f2685bad78942f96de4ceb4a21cf85f2db80232eb73a50de5f693409d66f2f96c92e0093409d694411bd801264a248de5e10b499d6e74a1bcbe34700499d6943797cb0c00933adc6943797da4d1b75a50de5f2db80228eb73a50de5f600499d6d34a17854c0000409ce942f96d400eb73b4d28872fb0024ceb4a1bcbc556933ada6d05e250bee00933ada694371798012675a75286f2fb001d6e769a50de5f6933ad28863797c42e0089bad78943797d80000933ada2942f2801d6e74a1bcd25e6933ad28873797c98e0093465d6943797d8012675a50be5b29b499d6943797c682179325124873797c42eeb73af168943797de4ceb712f1286f2fb801d6e74a1bcd45e600001d6e74a17cb6b268b2f168943797de4ceb7321cde5f24b800010273af1286f500451d6e74a1bcbcc009339d286f2f0858012675b98f86f2fb0024ceb68a510e5f600499d6942f16cb4d26813ad286f2f955c012675a75286f2f3001d6e769a50de5e693439d694439bcbeeeb73af1286f2f96de4ceb4a219006f2fbc9a1aeb4a21cde5f700459d6943797802d2683bad78943797de4d0b75b4d286f2f3c9a2ceb5d250de5f70049928803797c42c000044dd6943797d40126893acde5f24b00000eb73a50bc5b50049a04eb439bc92d1475b9d28873797de4ce74a21cde5f10b8024d1475a50de5e60049a16eb4a178b6d2675b4978943797ddd6bc4a1bcbe3400b8024ceb71250de5f6933ada6943797854e008139d286f2f96da4d0275a50de5f2c3c99d69d4a21cde5f775b9da694439bcbef26813ad288e439bde4d1275a50de5f24bc9a16eb5a250de5f793409d694439bc92e005e250de5f10805a2ceb4a21cde5f00bc99d6c55e250de5f70049a2cb44a1bcbed26813ad285f2d969c01268b3ada6942f30024ceb68a50de5e693459d6bc4a17cb6f2675b3978943797de4d1b75af0de5f24b801d6e74a21cbe5b600499d6d368250bcd2675a5124803797de4ceb4a248de5e10bc9a28eb4a21cde5f78b44dd6bc4a1bcbee000044dd6943797964ceb5a250de6e2fb80204eb73a50be5b600499286f3297842ceb73b9978943797dc012669af1285f10b49a2ceb69a510e5f700499d66f2f9247cc00933ad28853797da4cbc5d250de5f10b801d6943797c68016933ada6d04a21cbee00933ad8a943797da4c9443a00de5f10b80226eb4a21cde5f693449d6873797c92f2675af16cb44a1bde4d2275af1286f2fbc9a2ceb4a1bcd45e7003adce9437978b6c0093459d6942f96d8010275b9d789437b0024d1b759bcbe496933adce943797842f26893ad287c3797de4cbc4a1bcce5f10bc9a04eb4a21cf86f700499d6d34a218bec0000409ce94439bd64cbc4ea50de5f10b8024ceb69a50be346003adcee64a1bcbec00933ada49437979a4d1075b9d286f2fbc9a2ceb69a50de5e7932f1286f3517c42e0000499a6942f88564ceb5d250de5f1a380000943797842015933ada6d04a1bcbce00933ad8a9437979801265d250de5f10b49a04eb5e250de6e70049a2ceb4a178b6c00933ad9c9437979a04eb73a50de5f2dbc99d6d85a250de5f700499d6b65a250deceb5e250de5f10805e4ceb439bcbe491f3c9a2ceb5a250de5f7933adce9437994bcf2675b99c2943797dc011689bad286f2f3499d69443a14de5f79334d78943797c42e0075b9d786f2f925a4ceb73b4d78942fbc99d6943799cbe347933adba94401bcbee004a21cde5f10805a4ceb62a510e6f2fb8024d0275a50de4b69342dd6bc3797c92f2675af1285f2d8d1c00009334d285e10ac9a2ceb4a214de5f7933adaabc4a1bcbee00932f1285f2d885a4ceb4a1bcd45f1a3c9a2ceb4a21cbe5b7004993a943797c42d2675a50de652f085c012675a50de5f28345a26eb4a21cde5f793409d6bc4a1bcd8f2675b4d28874317de4ceb69af1285f10bc9a04eb4a240be5b7000024ceb69a48bca0093489d69437979a4ceb69a510c6f2fb800010075a50be5b5933ad786f3717c92eeb73b9928873797de4ceb69a50de5f1a38024cd34a21cbe216000024ceb65250bca009334d286f2f88580126813ad789037b0024ceb4a218be5b600499d66f2f12482c00003adce6f2f925401264ea50de5e10b499e0eb5e250de5f70049a16eb3797c92c00933ad285f2d8d18012675a51048037b0024ceb3797c9649600499d6d34921cbed265e2d1286f2f885e4d1675a50de5e2db8024c94379a8bc21600499d6d54a1bcbec0000499285f2d8854010275b9d288737b0024d0275a510e6c6933ad288e3797c96f2675a50de5f25925c012675b2928872fb0024ceb69a50be216003ad28803797c02d2675a1cde5f24905c00eb4a1bcbc2100b49a2ceb73250de5f79327528873797c42f2675ae9286f2f885c012669a50de5e10b49978943797cb6217933ad28873797ca0e00003adce6f2f1254012675b9da6942f3499d694491bcd45e7933ad78943797c3ef2675b9d78942f96de36eb73af1286f2fb8024d0b759bcbc4960049a0aeb4a1bcbcc0075b9d288e37979a12eb73af1286f2fb801d6e74a1bcbc496000024c942f16c42b2675ad1286f2f8d1c012675b4d246f2f349a32eb73a50de5f700401d6943797cb6d2685bad288e37979e4d0b75a50de5e24bbad28873797c42017
  | 7, 2 => 0x24d02803ad285f2db8024ceb401bcbe4960039d78943797c42d2c75af1286f2f885c0126759bcbc4910b459d6e74a21cde5f7813ad286f2f96c02e00933ad48943797da4ceb69ad1286f2fbc99d6e7439bcbe49793409d6bc5d250def2685af1286f2f885e4d1675a50de6e2f3c9a2eeb5e250de5f700499d6d04a1bcbcd264a21cf86f2f885c0126913ada6942fb499d694401bcbe497004b128873797c42d2675a511c6f2f085c012675a50de5f1cb49a24eb4a200de5f7933ad286f2f12442e0075af0de5f24805a4d0275a510e8037b8024ceb4397c923b600499d6b44a17cb6d2675b9974943797de4ceb69b1528872fb8024ceb5b2510e6f6933ad0e6f2f92442e009340978b44a1bd801264a1d8de5e10b000010e75a50de5f5933ada6c54a1bcbef2681401d6bc4a1bde4cbc4a1bcdc5f10bc9a04eb5e250de67700499d6943797816ceb73af1286f2f889e4d0275b4d285f2db8024ceb3797892466933ada094439bcbee0093409d6b64a1bda4d0b75a510c6f2fb8024ceb4a1bcbc066003adce943797c68d2675a510c6f2f92de4d0275af1286f353badcc94439bcbe0179342dd6943797c68e0093489d6d34a1798000073a50de5f10ac99d6bc4a1e4de5f700499286f2f92c42c0075b9d288d37979a4ceb5e2e8de5f24bc99d6e65e250be5b7932510e763797c42e0093250de5e10861a4d0875af1286f2fb8024ceb37978923b600499d694451bcbed2675af1286f2f889e4ceb439bcbe49233c99d687401bcbe49700499d6942f96c1cd2675a9128873797de4ceb69b15286f2f3c99d694439bcbe06793409d6d35e250def2684badce9437979e4ceb4a1bcdc5f1a3c9978943797c4212700449d6943797c02c00813ad288737805a4ceb4a200f86f2fbbadce9446a1cde5f7933ad786f3397c92f2675a51246f2f92dc000073a50de5e10a80258eb4a1bcbc2160049a04eb5e250b6d264a21cde5f10861c012685a51006f2fb499d6b44a1bcbe5b70049a16943797842c00873ad28873797da4ceb5e1bcd45f24b8024ceb4a1e4de5f600499d6bc4a1bc1cc00003acde5e248055d6e74a21d0c6f2fbbadcebc4a1bcbe2178dbad78943797c02e00933ad746f2f9258012675b99285f2db3adce94439fcde5f70049a2aeb4a1bcbcd264a21cde5f10859e4d165e250de5f10b8024d1275b4d285f6003ad288e3797802c0093409d6d34a21d800eb4a1bcbc4900b001ce94439bcbe216963ad28873797c42e0075b9d289237979801264a1bcdc5e10b49a1694439bcbe21793489d6d34a1bcbcf264a21cde5f25885e4d0b75a51246f2f3801d6e74a1bcbc2269342e10eb4a1bcbce0075a1cde5f24805a4d0275af1689437bc99d6e74a1bcbe4b7933ad28763797842e0000499d6d34717964ceb5e250de5f0e3800012675b4cbc49593455d694439bcbee00933ad785f2d925a4ceb4a1bcbe5b073c99d694439fcde5f775a511c873797c02eeb4a21cde5f24805e24eb4a21cde5f00bbadce944921cde5f79340a00eb4a21cdef268b3ad28863797dc0126843ad286f2f3499d6e65a250de5f775b9d28873797c44f2680badcebc4a1bdc012675a50de5e11300236eb4a1bcbe016933e5d6943797c96f268b3ad286f2f8d1e4ceb4a1bcbe4b10bc9a04eb5e250de5b700499286f2f08424c00933ada68e4397d8012675b4d0e5f24b49a16eb73a50de5e70049a04944717cb6d26843ad28873797dc012675b95286f2fb499d694439bcbe2270049a04eb5a250ded2675af1686f2f925c0126759bcd45e24b49a04eb69a510e6f700499d6943797c46c0000499d65f2d925401268dbada6942fb001d6e74a1bcbc2169342dd694401bcbef268dbad74943797de4ceb4a200de5f25bc99d694471bcd45e7933ad286f3517892e0093459286f2f08580126893ad285f2db0024d0275a510e5b600441d6e74a1bcbec00933adba943797d8012675b4d1c6f2f3000012675a50bc3b585bad78943797c02e00933ada66f2f125a4d0b75a51226f2f3c99d6bc3797cb649700499d6bc4a208deceb4a21cf86f2f805c012675a510e6f0733adce94439bcbe217932f1286f2f8d042f2685bad78943517dc01268dad1286f2fb499d694379b8bc2179346dd6943799cbee0000499d65e2d92564d164a21cde5f10bc9a36eb5e250be5b7003adce9437994bcc00933ad686f2f9258012675a50bc5b293499d6bc4a1bcbe357933ada68e439bcbee0093441d6943797d8012675b4d0e7c2fb499d6d3439bcbe49700499d69447178b6c00933ad285e2d925800eb73b4d78942fb499f2eb4a21cde5f79342dd6d35e250beeeb73af174943797de4d024a238de5f2db8024ceb4397cb649675b9d2887401bcbee00933ad286f2f119800eb4a1bcbe4b00b0024c94451bcbe2169346dd6d34a1bcbee00932510c6f2f885a4ceb4a2390e5f2dbc99d6944397cb649793405d6e74a21cdee0093409d65f2d92580126813adcc9437b0024c943797c68216933ad78943797caaf2675b99786f2f925e4ceb69af1286e2fbc41d6e74a21cde5f7933adba94439bcbeeeb73af1286f3397de4d0275a50be5b293c9a2ceb73a50de5e70049a36eb4a17cb6d26813ad288e2f96de4d0275a50be5b24bbadcebc4a1bcd25f7933ad28873797c8ceeb73af1286f3517dc000075b9da6942fac99d6943c9bcbe3478cbadcebc4a1bcbee009342dd6d34a17d8012675b4d285f25b00216eb4a1bcbc016
  | 8, 0 => 0x49a2ceb4a1bcbcd2675af1286f2f8d1c01265e250de5f10b49a2ceb4a21cde5f700499d694431bcbec00933ad286f2f8d18000093250de5f10ac99d6e75e250de5f7000024c943797842b2675a510e863797de4ceb5e250de5f10b8024c94439bcbe21600499d694491bcbcd2675a5124873797dc012675a50de5f10b0024ceb73a50de5e600499d694401bcbec00933ad286f2f085a4ceb73a510e6f2fb801d6bc4a1bcbe016933ad28873797c42e00933ad286f329798012675b4d78942fb499d6bc5d250de5f7933ad2887401bcbef2675af1286f3397de4ceb5e250de6a2fb800012675b4d285f500001d6943797802a00933ad74943797da4ceb69af1286f2fb801d694439bcbe016000024ceb69a50bca00933ad78942f96d8012675b4d28872fb0024ceb69a50de5f6933ad78b44a1bcbee00933ad286f3517980000933ad285f2da8024ceb69a50de5e6933ad78943797cb6e0000499d6942f16d4012675ad1286f2fb499d6d34a21cde5f700499d6944397cb6c0093409d6942f96da4ceb732f1286f2fb8024ceb4a1bcbc5b60049a04eb5e250dec00933adcc943797da4d0275a50de5f2db8024ceb5e1bcbe496933adcc94439bcbee0000499d66f2f92540126893ad286f2fb0024d0275a510e6f6000024ceb3797892b268dbad78943797dc012675a511c6f2f30024ceb4a1bcbc49600499d6873797c92d2675a511c873797de4ceb4a21cde5f24bc9a24eb4a21cde5f70049a36eb4a1bcbec0075b9d78943797da4d0b75af1286f2fbc99d694439f0de5f7933ad7894379b8bee00003adce943797d4012685bad286f2fb0024ceb4a1bcbe4b600001d6e74a1bcbca009342dd69437979a4d1675af1286f2fb801d6e74a21cde5f600499d694379b8bcd2685bad28873797de4ceb4a21cde5f25b8024d1675a50de5f6
  | 9, 0 => 0x933ad78943797d8012675a50de5f500499d6943797964ceb4a21cde5f6
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xee000000e0f0e0f0e0eee0eee0e0e0e0cfcfcccccfcccfcccdcdcdcdcdcd0505cd05cd05ccffccffccffccccccff00ffccff0000ccfcfcfcccfcccfccccfcccfcccccccccccc0000ccc0ccc0cc88cc88cc888888cc00cc00cc000000c8fac8fac8c8c8c8c0ffc0ffc0c0c0c0bbbbaaaabbaabbaabbaaaaaababababaafaaafaaaaaaaaaa555555555555000055005500333333333333000033303330332233223322222233033303330033003300000032323232303030302222222211ff11ff11ee11ee11551155111f111f1111ffff11111111110011000f0f0f0f0f0f0f000f0f0c0c0f0f00000f0e0f0e0f0c0f0c0f0a0f0a0f030f030f000f000f0000000e0f0e0f0e0e0e0e0e000e000c0cffff0c0c0c0c0a0a0a0a05ff05ff05fa05fa05550555053705370505ffff050505050500050003ff03ff035703570333333303330333030f030f0303ffff0303333303030f0f0303030303030000030003000246024601550155010f010f01010f0f0101010100ffffff00ff00ff00ff00fc00ff000000fc00fc00fafafa00fa00fa00f0ffff00f0fff000f0f0f000f000f000eeeeee00ee00ee00ccffff00ccffcc00cccccc00cc00cc00aaffaa0055ffff00555555005500550033ffff00333333003300330011ffff00111111000fffff000f0f0f000f000f0005ffff000505050003ffff000300030000ffff0000ff00
  | 1 => 0xff555555ff550055ff460246ff33ff00ff30ff30ff300000ff11ff11ff111111ff110000ff0fff00ff0e0e0eff0cff0cff0c0c0cff0c0000ff0a0a0aff05ff05ff050505ff050000ff03ff03ff030000ff00ff00ff00fc00ff00cc00ff000c00ff000000fefefefefefefafafefef0f0fefeeeeefefeccccfefe0000fefafefafefafafafefacc00fef0fef0fef0ee00feeefeeefeeef000feeeeeeefeccfeccfeccfa00feaafeaafe00fe00fcfffcfffcfcfcfcfcfcf0f0fcfcccccfcfc0000fcf8fcf8fcf0fcf0fcf0f0f0fcf0cc00fcecfcecfcccfcccfcccf000fcccccccfccc0000fca8fca8fc00fc00fc00f000fc00cc00fc000000fbfbfafafbfafbfafafffafffafffafafafefafefafafafafafaaaaafafa0000fac8fac8fac8fa00fac8c8c8faaafaaafaaaaaaafa00fa00fa000000f3f3f3f3f3f3f0f0f3f30303f3f30000f3f2f3f2f3f0f3f0f3f0f0f0f3f00000f303f303f3030303f3030000f300f300f3000000f2f6f2f6f1f1f1f1f1f11111f1f10000f1f0f1f0f1f00000f111f111f101f101f0fff0fff0fff0f0f0ff00fff0ff0000f0fcfcfcf0fcf0fcf0f5f0f5f0f3f0f3f0f0fffff0f0f0f0f0f000f0f0f00000f0c0f0c0f0a0f0a0f0a0a0a0f000f000f0000000efefeeeeefeeefeeeeffeeffeeffeeeeeefeeefeeeeeeeeeeeee0000eee0eee0eee0ee00eee0e0e0eeaaeeaaeeaaaaaaee00ee00
  | 2 => 0xffffff00fffffefefffffcfcfffff0f0ffffeeeeffffccccffffaaaaffff0e0effff0c0cffff00ffffff00fcffff00f0ffff00ccffff0033ffff000fffff0000fffefefefffefafafffeeeeefffcfffcfffcffccfffcff00fffcfcfcfffcf0f0fffcccccfffc0000fffafffafffaff00fffafafafffaf0f0fffa0000fff0fff0fff0ff00fff0f0f0fff00000ffeeffeeffeeff00ffeeeeeeffeeccccffee0000ffe0ffe0ffe00000ffccffccffccff00ffccccccffcc0000ffc8ffc8ffc80000ffc0ffc0ffc0c0c0ffc00000ffaaffaaffaaaaaaffaa0000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x207120a000004400800010202050047fda84c85b498e02500a186d419200747fde8cd85fc9be02d02a186dd5d200747fda84c85b498e02500a186d4192007a7d75ffb6e6dafbc584f09c31bee4d9717d75ffb3e6eafbcc81f11831bee8707bfd75ffb7e6fafbcd87f5feb1beedfdfb946479b5e432c1cd07b5e690a6adfdaba831f327a27a49cd07d5f6b02a2dfddeff77fffef7dbffc796f6fef9fff5ddfa7f77ffb6f6dbfbc784f29c71bff4d97ed7667dfcf591b64796a6eed9f5f5ddaa166679b4f411804704a28450a5b4d9247ffffffaffcffff6f8fa197ffff252747f77fffaf7cbffc690f21879fff0507afd75ffb6e6dafbc586f4feb1bee5ddf07d75ffb2e6cafbc480f01831bee05070146479b0e400804400a00010a4a050207d71f7a2e24acbc400d018312aa050707d75ffb2e6cafbc480f01831bee0507075757fb2e688b24480e00811bce050602831f322a24a49c400d010302a20505000207120a000004400800010202050047f77bffa57c9be4290621879ddd040707d75bfb246c8ba40806018319cc0407eff568cdc57d9be039626fee9d5d58df07d50848042488a00000018210080007e77ff3ffe5f99b643d46a8c5dddd6c96577ff3ffb5fadb67af96b095fddda626477ff3ffa5f89b642d06a085dddd2406477ff3ffa5f8db672f86a095fddd2426577ff7ffbffabf7ced1fb085dfffa706477ff3ffa5f89b642d06a085dddd2406b8800c005a07649bd2f95f7a2222dbf9a00004004a010000504808400202499010800c001a06649bc299111222228321f828a004d1935043b7f0fe7ce411faf8a02020004101100030402844001148905028a00491925043a790b014e411a2205028a00491925043a790b014e411a2204028a004819010402500a004c4112000b80880005083400396f0de786000faf81008800010824003869090106000a220000000000000000000000000000000004028a004819050432780a014e41120204028a004819050432780a014e41120204028a004819010402500a004c4112000fd7460cdd55b5b63bbf27efcbd5ddafa557460cd955a5b63ab923094bd5d8222b80000005003400392f05e782000daf8b8004081504b43039af25e782944daf8fe999864f0bfe7fb9ff5dffaf5a4fafdb80000005003400392f05e782000daf810000000100240038290101020008220b80257b37a4b271cd87f5e690be6dfd8b00257b37a43241cd05f18410ae2cf90a00257b36a49271c584f08410be64d90a00247934a410004504a08410a424d90100257b33a4a271cc81f10010be68700100257b33a4a271cc81f10010be68700100257b33a4a271cc81f10010be68700b80217327a03241cd07d5e6902a2dfd8100217323a02241cc01d100102a28700000207120a0000044008000102020500a80257b36a49271c586f4e690be65dd8000257b32a48271c480f00010be60500000217322a00241c400d000102a205005e9bdff7bafee7ffcfbfd7bbffe6b76d000257b32a48271c480f00010be60500000253b3204803040806000109c40400fd7464cddf5b3f78f97b7eec9f7fdbda557464cd9f5a3f78e91b30849f7f8302b80004005a032418d0795e680222dbd8f8202404db133458f1797e6c8633dbd8fe999c64fabfe7fbdffddffaf7a6fbfdb80004005a032418d0795e680222dbd8100004001a022418c019100002228300fd7460cdd55b1b60b9727eec9d5ddadab80000005003000090705e680000dad8f828a004d1935043b7f0fe7ce411faf8f8202004d1131040b1707e6c8411dad8b8004081504b030098725e680944dad8fe999864f0bfe7fb9ff5dffaf5a4fafdf8088004d093404397f0de78e400faf8b8001020700b271898755e6801a4dad8b80000005003000090705e680000dad8a00000004001000010400840000048901000000010020000801010000000820000000000000000000000000000000000b80000005003000090705e680000dad8b8004081504b030098725e680944dad8b8001020700b271898755e6801a4dad8b80000005003000090705e680000dad8fffdf8edf5fffffbbff7fffefdfdfaffed7460cdc5591b6039626eec9d5d58dae57460cdc5591b60394228c49d5d4892a1646089454118003042284408594892457460cd85581b60290220849d5d000247fdf8eda5fcdbe32f86a196fddd2027457460cd85581b60290220849d5d00025ffdb86cb5befffbafb5f7bef5bdb26f57fdb86cb5b6fcfba795b196f4b9a22747fda84c85b4d8e32780a196f41920274574204c85101860210020849419000247fdf8eda5fcbff82d07a186ddfd2007457460cd85581b60290220849d5d00025fddd8edb4feeffb8fb7d7bafdecb26f17ddd8e934eeefbb8e97919279eca22707d558e9246cafb80807018219ec0007055440c904480b2008020080194c000257fdf8edb5fefffbaf97b196fdfda227fe999864f0bfe7fb9ff5dffaf5a4fafdb88008005007649b92f15f7a2020daf9a80000004001000010604e68000058d8feb9b864f1bff7fbbff5fffef5b5fafdf828a004d1935043b7f0fe7ce411faf8e8202004c111104031606e6c841158d8fe999864f0bfe7fb9ff5dffaf5a4fafdb80000005003400392f05e782000daf8fe99d8e5f0ffe7fb9ff7dffafde4fafdb80050a1704b271898775e6809e4dad8a80040814049030018624e68094458d8fe999864f0bfe7fb9ff5dffaf5a4fafdb80000005003241890715e680020dad8fe999864f0bfe7fb9ff5dffaf5a4fafda80000004001000010604e68000058d85e999864b0bee7fb8fb5d7baf5a4b26d1289982030a6e49b8695911260a0a225
  | 1 => 0xb8820f125a07649fd2f95f7b2222dff9a80207124a01000450684e6902025dd8000207120a0000044008000102020500b2abbf327ba7f49ff6ddb95762b3efb552abbf36bbb6f4dfe79db117e6b3a725002227120b0010046008200502130500ba8b9f327aa7e49fd6fddf7b62a2fffdb80207125a034007d2f85e792202dff8a00207124a0100045048084102024d90b28bdfb37ae7e49fd6df99536ae2efb5000257b32a48271c480f00010be60500128bdfb33aeee79fce9f91136be6a725000257b32a48271c480f00010be60500000247930a400004400a00010a420500000257b32a480304480e00010bc60500ba8b9f327aa7e49fd6fddf7b62a2fffdb80207125a03241cd0795e690222dfd8a00207124a0100045048084102024d90ba8b9f327aa7e49fd6fddf7b62a2fffda00207124a0100045048084102024d90128b9f323aa6e49fc69d911362a2a725028b9f322aa4e49f468d811362a2252502831f322a24a49c400d010302a20505000217322a00241c400d000102a20500000207120a000004400800010202050047ffffffaffcffff6f8fa197ffff252747ffffffaffcdbe76f8ea197ffdf252747ffefdf8ff4d8e7678aa197fe5b252747ffffffaffcbffc6d0fa187dfff250707f77ffb2f6cbfbc680f21871bff05070166679b0f401804600a20050a5b050247ffffffaffcffff6f8fa197ffff252747ffffffaffcdbe76f8ea197ffdf252703e77fbb2f64bc9c600f21070afb050747ffbf7eafb4fcff678da197f6bb252703efbf3a2fa4bc9c640da10742bb250747ffffffaffcffff6f8fa197ffff252703efef9b0fe4d887668aa1176a5b252747ffffffaffcbffc6d0fa187dfff250707dfdffb2eecefbf4e8f81937bee252703cfdfbb2ee4c887468e81136aca252747ffffffaffcffff6f8fa197ffff2527028b9f322aa4e49f468d811362a22525efffffffeffdffff7fefefffffff7dff47ffffffaffcffff6f8fa197ffff252747ffefdf8ff4d8e7678aa197fe5b252707f77ffb2f6cbfbc680f21871bff05070166679b0f401804600a20050a5b050247ffffffaffcffff6f8fa197ffff252747ffbf7eafb4fcff678da197f6bb252747ffaf5e8fb4d8e76788a197f61b252703e73f3a2f24bc9c600d210702bb050747ffffffaffcffff6f8fa197ffff252707dfdffb2eecefbf4e8f81937bee252703cfcf9b0ee4c887468a81136a4a252707d75ffb2e6cafbc480f01831bee05070146479b0e400804400a00010a4a050247ffffffaffcffff6f8fa197ffff2527028b9f322aa4e49f468d811362a22525028b8f120aa4c087468881136202252502831f322a24a49c400d010302a20505000207120a0000044008000102020500e7fffbffe5fddbe73fc6a9d7fddd6cb757fffbffb5fedbe7af96b197fddda627effffbffe5fddbe73fe6effffddd7cffe7fffbffe5fddbe73fc6a9d7fddd6cb747fffbffa5fcdbe72f86a197fddd242747fffbffa5fcdbe72f86a197fddd2427477ff3ffa5f89b642d06a085dddd24060166639b05401804200220050859040207dfdbfb24eccba70e86819379cc242703cfdbbb24e4c8870686811368c8242707d75bfb246c8ba40806018319cc040747fffbffa5fcdbe72f86a197fddd2427477ff3ffa5f89b642d06a085dddd2406028b9b3220a4c087068481136080242500020312000000040000000100000400fffda84cd5b7d8e3b7f0fffef419faffe7fda84cc5b5d8e337c0a9d6f41968b7b964200855031800b0707e6c0019dadaa164200845011800304028440019489257fda84c95b6d8e3a790b196f419a22757fda84c95b6d8e3a790b196f419a22747fda84c85b4d8e32780a196f419202701642008050018002000200400190002ba89880050a7c08396f0df7a6000fafdb80000005003000090705e680000dad8a00000004001000010400840000048901289880010a6c083869091126000a2250000000000000000000000000000000047fda84c85b4d8e32780a196f4192027fffda84cd5b7d8e3b7f0fffef419faffb964200855035803b2f07e7c2019dafaa164200845011800304028440019489257fda84c95b6d8e3a790b196f419a22701642008050018002000200400190002ba89880050a7c08396f0df7a6000fafdba89880050a7c08396f0df7a6000fafdeffde8cdc5fddbe33fe2effefd5d78ffe7fde8cdc5f5d8e337c2a9d6fc5968b7ed7460cdc5591b6039626eec9d5d58daa164608945411800304228440859489247fdf8eda5fcfffb2f87a196fdfd202747fde8cd85fcdbe32f82a196fd5d2027effda84cc5b5d8e337e0effef41978ffeffda84cc5b5d8e337e0effef41978ff5ffdb86cb5befffbafb5f7bef5bdb26f47fda84c85b4d8e32780a196f41920274574204c8510186021002084941900020164200805001800200020040019000207dd884804a4c8a3068081927008202747fda84c85b4d8e32780a196f4192027477da04c85b098602500a084d41920060289880000a4c083068081126000202500000000000000000000000000000000e7ffffffeffdbffc7d4fa9c7dfff6d9757ffffffbffebffced1fb187dfffa707efffffffeffdbffc7d6fefefdfff7ddfe7ffffffeffdbffc7d4fa9c7dfff6d9747ffffffaffcbffc6d0fa187dfff250747ffffffaffcbffc6d0fa187dfff25070166679b0f401804600a20050a5b050247ffbf7eafb4bcfc650da187d6bb250703efbf3a2fa4bc9c640da10742bb250747ffaf5e8fb498e46508a187d61b250747ffffffaffcbffc6d0fa187dfff2507477ff7ffaff89b646d0ea085dfdf2506028b9f322aa4a49c440d810342a22505
  | 2 => 0xb3efffbb7fe7fc9ff6dfb9576afbefb7e7ffffffeffdffff7fcfa9d7ffff6db7e7ffffffeffdffff7fcfa9d7ffff6db7e7ffefdfcff5d8e777caa9d7fe5b6db7e7ffffffeffdbffc7d4fa9c7dfff6d97a7f77ffb6f6dbfbc784f29c71bff4d97e77ff7ffeff99b647d4ea8c5dfdf6d96a16677bb6f493f1c784f28450bff4d92a16677bb6f493f1c784f28450bff4d92ed7667dfcf591b64796a6eed9f5f5ddae57667dfcf591b64794a28c59f5f4d92e57667dfcf511864714a28c59e5b4d92a57667db4f491b24784a28c51b5f4d92e966679fcf511844716a6e6d8e5b5ddaa966679b4f491b04786a6e6d0b5f5ddaa166679b4f411804704a28450a5b4d9247ffffffaffcffff6f8fa197ffff252747ffffffaffcdbe76f8ea197ffdf252747ffffffaffcbffc6d0fa187dfff250757ffffffbffeffffef9fb197ffffa72717fffffb3feeffbfee9fb1977bffa72713efffbb3fe6fc9fe69fb1176afba72747ffffffaffcffff6f8fa197ffff252747ffefdf8ff4d8e7678aa197fe5b252707f77ffb2f6cbfbc680f21871bff05070166679b0f401804600a20050a5b050257ffffffbffeffffef9fb197ffffa72713efffbb3fe6fc9fe69fb1176afba72747ffffffaffcdbe76f8ea197ffdf252747ffefdf8ff4d8e7678aa197fe5b25270166679b0f401804600a20050a5b050257ffbf7ebfb6fcffe79db197f6bba72713efbf3a3fa6fc9fe69db11762bba72747ffaf5e8fb4d8e76788a197f61b25270166271a0f00180460082005021b050257ffffffbffeffffef9fb197ffffa72713efffbb3fe6fc9fe69fb1176afba72747ffffffaffcbffc6d0fa187dfff250707f77ffb2f6cbfbc680f21871bff05070166679b0f401804600a20050a5b050257ffbf7ebfb6fcffe79db197f6bba7270166271a0f00180460082005021b050217dfdffb3eeeefbfce9f91937beea72713cfdfbb3ee6ec9fc69f91136aeaa72707d75ffb2e6cafbc480f01831bee05070146479b0e400804400a00010a4a050217dfdffb3eeeefbfce9f91937beea7270146479b0e400804400a00010a4a050217df9f7a3ea6ecbfc69d919372aaa72707d70f5a0e2488a440080183120a05070146071a0e00080440080001020a050257ffffffbffeffffef9fb197ffffa727477ff7ffaff89b646d0ea085dfdf25060166679b0f401804600a20050a5b0502
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf000000326208804258fb99100012507f045a8468c609ca59b8fe3d634093587f5bf56aadc6b9eed09afa3f2997f655ff00500028c609ca5098fa3d210092507719706bbaa4bbeeb2cafbfe31a7e4f57739507b3aa53ffbb2c8fbfeb52eecf47719506b28843beab088fa7e2126e4f47719006b20843baaa008fa5e0026e4f47719006b20003aa0a008fa5a002664f4775fffeeed84b9ee99aafe3e6bd7e55df71d706ae884b9ee90aafe3e6187e45d775fffeeed84b9ee99aafe3e6bd7e55df7142020e08489ae802afe1e4085a459771d5aee688439ea99a8fe3e6346e55c771d5aee688439ea99a8fe3e6346e55c775bf56aad84b9ee908afa3e2997e455f719506a288439ea9088fa3e2106e45477100020208409aa8008fa1e0004a45077005000288409ca1088fa3c2100805077000000200008800008fa180000005077000000200008800008fa180000005077000000200008800008fa180000005077000000200008800008fa18000000507746ff84ed8489ce19aafe3c6bd18159f7005000288409ca1088fa3c21008050775fffeeed84b9ee99aafe3e6bd7e55df7005000288409ca1088fa3c210080507ce6a511d77bc6156677efd9dcb91aebece2a511977bc6156657ebd99cb91ae3ece2a511977bc6156657ebd99cb91ae3ece6af94d77bc4154f77ef99ded91b4bec62a511976386156252ebd99cb91ae1ec62a510976384154252eb999c991a41e39d5aef689c7beabdad14666366e5be13940021609c4baaa42d14464024a4ba1380000120184a80240d1040002000b218e6af95d77bc6156f7705c1def91bab88842001d27ac204667705c150a112ab08a40a95527b46116f7505c1d6681baa08e2a511977bc615665701c19cb91aa388e2a511977bc615665701c19cb91aa388e2a511977bc615665701c19cb91aa388a00011127b4611665501c194281aa208800001127a4200665501c1102012a208e6af94d77bc4154f770581ded91b0b88840a84405a40004d3504014240130a0862a51097638415425201819c991a0180dfffefcd9cf36ebda704666bf7e5af80dbf56b8d9cf36eb487006629b7e4a7809d5aef489c736abda504666366e5ae00dfafefc518f224ad2704424af765af80efdfdf4d1976513da50460ef7a49ae80840a85401842002d250440426001aa008000010018420024050040002000a2007ba57b9721b635a24201c29cbf6ca58030203192218635a24201c294ad2ca10019206b9220b224a24201c210a764a50010202192208224a24201c210a524a1007ba57b9721b635a24201c29cbf6ca58039007b12213631a24001c2942e6ca40062a51197218615224201c09cb908a18062a51197218615224201c09cb908a18020001112210611224001c0942808a00000000112200200224001c0102000a0007ba57a9721b435824201829c9f6c05807ba57a9721b435824201829c9f6c0580200010122104110240018094080800007bdffe0d01347199800022af5e6d048019006a0000302080000002000664040062a51097218415024201809c990801805fffefcd84b36eb9a204666bf7e5ad8046ff85cd84834e39a204646bf181a9801d5aef4884336ab9a004666366e5ac005fafefc500b224a92204424af765ad807bdfff0d013671b9800062af7e6da48019006b00003220a0000042002664a4000000010000020020000040002000a0007fffffdfa5b77fbbe205e6ffffedad807fffffdfa5b77fbbe205e6ffffedad8066af95d72186152b6205c0def909a98066af95d72186152b6205c0def909a9807ba57b9721b635a24201c29cbf6ca5806bffdf9f21b6553bc201e0bffb49a58062af95972186152b4201c09ef909a1806ba55b9721b615224201c09cbb48a58062a51197218615224201c09cb908a18000200192208204224201c010a100a10020001112210611224001c0942808a0007bf57a9fa5b57f92c201a6bd9fec05801d5aef4884336ab9a004666366e5ac005ba56b8500b224a002004208b764a5806b855b05013611200000408c3a48a4800000010000020020000040002000a0007ffffecd85b57f99a20426efdfed0d805fffeecd84b16e99a204266bd7e50d801d7aeec884b16e99a2042663c7e50d00142020c084812e802204064085a409001d5aee4884316a99a004266346e50c0066ff94cd85855f19a20424efd989098046ff84cd84814e19a204246bd18109806fdfde4d85355b19a00424ef5ac90c80245a944885055b19a00424e748890800045a844884014a19a004246340810800045a844884014a19a0042463408108007bf57a8d85b57f90820026ad9fec05805bf56a8d84b16e908200262997e405807bdffe0d85357b99800026af5eed048039507a0885357b90800026a50eec040019506a0884316a908000262106e4040019506a0884316a908000262106e4040062a51085018415000200008c990801807fdffe4d85357b99a00426ef5eed0c801d5aee4884316a99a004266346e50c001d5aee4884316a99a004266346e50c006fffdecd01b45519a20420efdb490d8066af94c501841509220400ced909098046af84c5008004092204004ad10109806fdfde4d01345119a00420ef5a490c80040a84400000000920040042400108007bfffe8d01b47599820022afdf6d05807ba57a8501b435800200028c9f6c05805ba56a8500b0248002000208976405807bdffe0d01347199800022af5e6d048019006a000030208000000200066404006bffde8d01b45519820020afdb49058042a500850080040002000008910001806bdfde0d01345119800020af5a4904802000100001041100000000840808000
  | 1 => 0xf9d5aef7afe7beafffdffff7366f7fe7f9d5aef7afe7beafffdffff7366f7fe7ffbf57bbffffffff6dffbffbdbffef7ffa42011f27bce95667fffd9d4a91afb7fa40a95727b4e916f7dffd9d6681bfa7f840001727a4a80667dffd9502012fa7fa40a95727b4e916f7dffd9d6681bfa7f840a85727a4a806f7dffd9526013fa7f840001727a4a80667dffd9502012fa7fb02031b27bceb5e65ffbdb94ad3ef37ffba57bb77bfeb5e65ffbdb9cbf7ef7ffb9007b327b7eb1e65dfbdb942e7ef67f99006b327a7aa0e65dfbdb102676f67f900021327a4aa0e65dfbdb102436f27fe2a511b77bce95665ffbd99cb91af3ffb9007b327b7eb1e65dfbdb942e7ef67f99006b327a7aa0e65dfbdb102676f67f900021327a4aa0e65dfbdb102436f27fe2a511b77bce95665ffbd99cb91af3ff802001b27aca84665ffbd910a112f37fa00011327b4e91665dfbd994281af27f800001327a4a80665dfbd9102012f27f800001327a4a80665dfbd9102012f27f800001327a4a80665dfbd9102012f27f800001327a4a80665dfbd9102012f27ffffffefffffdffdfffffbfffdfff5ffff6ffb4ffffcdffdfffffbfffddbf5bff947aa4fafec9eedfffffbf73c5b75b7ffff57afffffdffd6ffffbffd9ffe5fff9d706afafef9eed6ffffbf7187f65f7f942020f2fec9aec67fff9f5085b65b7fe6ff94ffffcddf5fffffbdffd99b5bffe6ff94ffffcddf5fffffbdffd99b5bff842000f2fec98e467fff9d5081925b7fa45a947aff4ddb5ffdffbdf7489b5a7fa4001072ff4d9b467dff9dd4089a5a7ffbf57abffffdffd6dffbbfbd9ffe57ff902020b2fec9aec65ffb9f1085b6537ffbf57abffffdffd6dffbbfbd9ffe57ffb9507a3aff7dfbd6ddfbbfb50efe567fb0003032ff4dbbc65dfb9f940cbe527fe2a510b77bcc95465ffb999c991a53ffa00010327b4c91465dfb9994081a527fdfffeeeddef9eeddbffe3f6bd7f75fff9d5aee68de79eaddbdfe3f6346f75e7f945aa468de49eaddbdfe3f6344b75a7f9d506a68de79ead4bdfe3f6106f65e7f94002060de49aac43dfe1f4004b65a7f845a8468de49ca5dbdfe3d6340935a7f845a8468de49ca5dbdfe3d6340935a7f845a8468de49ca5dbdfe3d6340935a7f84000060de498a443dfe1d4000925a7f99506a28de79ead49dfa3f2106f6567f99506a28de79ead49dfa3f2106f6567f90002020de49aac41dfa1f0004b6527f99506a28de79ead49dfa3f2106f6567f90002020de49aac41dfa1f0004b6527f800000205a4880441dfa19000012527f800000205a4880441dfa19000012527f800000205a4880441dfa19000012527f800000205a4880441dfa19000012527f800000205a4880441dfa19000012527fe6ff95ffffcfdf7ffffffdfff99bfbffe6ff95ffffcfdf7ffffffdfff99bfbfffffffefffffdffdfffffbfffdfff5ffff6ffb4ffffcdffdfffffbfffddbf5bfffffffefffffdffdfffffbfffdfff5fffe6ff94ffffcddf5fffffbdffd99b5bffe6a510f7ffcd9f467fff9ddc999a5bff842000f2fec98e467fff9d5081925b7fa050103aff4ddb56ddfbbdb5089a527fa0001032ff4d9b465dfb9d94089a527f8050003afe49ca56ddfbbd310092527fe2a510b77bcc95465ffb999c991a53ffe2a510b77bcc95465ffb999c991a53ffa00010327b4c91465dfb9994081a527f800000327a4880465dfb99100012527fe6ff95ffffcfdf7ffffffdfff99bfbff847a85fafecbce7ffffffd73e193fb7fe6a511f7ffcf9f667fffdddcb99afbff842001f2fecb8e667fffdd50a192fb7fe6ff95ffffcfdf7ffffffdfff99bfbffa45a957aff4fdb7ffdfffdf7689bfa7f845a857afe4bca7ffdfffd736093fa7f84000172fe4b8a667dffdd502092fa7fe2a511b77bce95665ffbd99cb91af3ffe2a511b77bce95665ffbd99cb91af3ff802001b27aca84665ffbd910a112f37fa00011327b4e91665dfbd994281af27f800001327a4a80665dfbd9102012f27ffffffefffffdffdfffffbfffdfff5fff845a8568de4bca7dbdfe7d636093fa7f840a8560de4b8a6d3dfe5d426093fa7f84000160de4b8a643dfe5d402092fa7f845a8568de4bca7dbdfe7d636093fa7f84000160de4b8a643dfe5d402092fa7f840a85605a4a806d3dfe59426013fa7f800001205a4a80641dfa59002012f27fdfffeeeddef9eeddbffe3f6bd7f75fff947aa4e8dec9eeddbffe3f63c5b75b7fdfffeeeddef9eeddbffe3f6bd7f75fff942020e0dec9aec43ffe1f4085b65b7f9d5aee68de79eaddbdfe3f6346f75e7f9d5aee68de79eaddbdfe3f6346f75e7f9d5aee68de79eaddbdfe3f6346f75e7fc6ff84eddec9ce5dbffe3d6bd1935bffefdfde6ddf7ddb5dbdfe3def5adb5eff845a8468de49ca5dbdfe3d6340935a7f845a8468de49ca5dbdfe3d6340935a7f84000060de498a443dfe1d4000925a7f80500028de49ca549dfa3d210092527f800000205a4880441dfa19000012527f800000205a4880441dfa19000012527f800000205a4880441dfa19000012527f800000205a4880441dfa19000012527f7bf57bbfe7bffff2dafbffbdbffef5ff7bf57bbfe7bffff2dafbffbdbffef5ff7ffffeffe7bdffdbfaffbfffdfff5dff7ff57affe7bdffd2faffbffd9ffe5dff7ffffeffe7bdffdbfaffbfffdfff5dff7bf57abfe7bdffd2dafbbfbd9ffe55ff102020b2e689aec25afb9f1085b6517f2050103ae70ddb52d8fbbdb5089a507f20001032e70d9b4258fb9d94089a507f0050003ae609ca52d8fbbd310092507f62a510b7638c95425afb999c991a51ff62a510b7638c95425afb999c991a51ff20001032630c914258fb9994081a507
  | 2 => 0xfb42031f2ffcfbfe67fffdfd4adbefb7fffffffffffffffffffffffffffffffff9d7aeffafefbeeffffffff73e7f7ff7f947aa5fafecbeeffffffff73e5b7fb7ffff57bfffffffff6fffffffdbffeffff9d706bfafefbeef6ffffff71a7f6ff7ff6a531f7ffcfbfe67fffdfdcbdbefbffffa57bf7ffffbfe67fffdfdcbffeffff9d206bf2fefbaee67fffdf50a7f6ff7fdfffeffffefbeeffffffff7bf7f7ffff9d7aeffafefbeeffffffff73e7f7ff7f947aa5fafecbeeffffffff73e5b7fb7f9d706bfafefbeef6ffffff71a7f6ff7fd6afa5f7fecbaeef7fffdf5af5b7fbffdfa56bf7fefbaee67fffdf58b7f6ffff942021f2fecbaee67fffdf50a5b6fb7ffffffffffffffffffffffffffffffffff6ffb5ffffcffffffffffffffdbffbfffff57bfffffffff6fffffffdbffeffffbd5aff7aff7ffbfffdfffff76efffe7fbd507b7aff7ffbf6fdfffff52efefe7fb4003172ff4fbbe67dffdfd42cbefa7f9d5aef7afe7beafffdffff7366f7fe7f945aa57afe4beafffdffff7364b7fa7f9d506b7afe7beaf6fdffff7126f6fe7f94002172fe4baae67dffdf5024b6fa7fe6ff95ffffcfdf7ffffffdfff99bfbffa42011f2ffcf9f667fffddd4a99afb7fe6ff95ffffcfdf7ffffffdfff99bfbff847a85fafecbce7ffffffd73e193fb7f842001f2fecb8e667fffdd50a192fb7fa45a957aff4fdb7ffdfffdf7689bfa7fa4001172ff4f9b667dffddd4289afa7f845a857afe4bca7ffdfffd736093fa7f84000172fe4b8a667dffdd502092fa7ffbf57bbffffffff6dffbffbdbffef7ffb02031b2ffcfbfe65ffbdf94adbef37ffbf57bbffffffff6dffbffbdbffef7ff99706bbafefbeef6dffbff31a7f6f77f902021b2fecbaee65ffbdf10a5b6f37fa050113aff4fdb76ddfbfdb5289af27f80000132fe4b8a665dfbdd102092f27fb9507b3aff7ffbf6ddfbffb52efef67fb0003132ff4fbbe65dfbdf942cbef27f99506b3afe7beaf6ddfbff3126f6f67f90002132fe4baae65dfbdf1024b6f27fa050113aff4fdb76ddfbfdb5289af27f80000132fe4b8a665dfbdd102092f27fa050113aff4fdb76ddfbfdb5289af27f8050013afe4bca76ddfbfd312092f27f80000132fe4b8a665dfbdd102092f27fe2a511b77bce95665ffbd99cb91af3ffe2a511b77bce95665ffbd99cb91af3ff802001b27aca84665ffbd910a112f37
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xc0110000005120800000281840000014082000000a031048000501080000011a241400008d020a000044890500002240828000111a414000088c20a0000446102000021408280001098414000084920a000042490400002124818000109041400008482000000409105000020388280001018400000080820000004031050000201480000001a0214000009110a000004808500000234428000011a212000008c10a0000046084800002304100000118204000008c10100000460800000014442800000a0214000004d10a0000026884800001304280000098212000004c1030000026080000001244280000092212000004910800000248838000012441800000922080000049102000002488000000120428000009020800000481020000024080000000484280000020214000000e10a000000708480000038420000001c20e000000e104000000708100000038400000001a214000000d10900000068840000003441c0000018214000000c1040000006081000000304000000014214000000a10900000050840000002841c000001420c000000a104000000508100000028400000001221400000091090000004883800000244100000012204000000910000000040850000002041000000102040000008100000000308500000018424000000c2100000006107000000308300000018410000000c2040000006100000000288500000014424000000a20e000000510400000028810000001440000000082140000004102000000208000000008428000000421200000021080000001083800000084180000004208000000210200000010800000000002800000000120000000008000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x222610000011124824000889040800044482020002224100000110388000008814408000440a2000002203100000102348000008118400000404d200000202490000010038800000801440000040062000001c481050000e23082800070a0414000384c20a0001c249048000e124800000709041400038482000001c081050000e0308280007014412000380a2040001c051000000e024828000701241200038092040001c049000000e020800000700c41200038062000001c029050000e014824000700a40000038042000001c011048000e008810000700440400038022000001a681050000d230828000691840000034492090001a091050000d038828000681c412000340a2090001a049050000d024824000680c41400034062090001a029050000d01482400051a0414000288d20a00014461020000a2308080005118400000285020a00014261050000a1308000005092414000284920000014241000000a0488280005020414000280e20a00014071010000a0348280005018414000280c20000014049050000a0248000005010400000280620a00014031048000a018800000500a414000280520900014029000000a0108000005004414000280220900014011020000a0088080005004400000248c20400012461010000923080000048144120002408200000120310480009018800000480a408000240520000012011020000900880000031a0414000189020a0000c46105000062308100003118404000188c2000000c26100000061248280003090400000181220a0000c0810500006038828000301c408000180e2020000c06105000060308000003014408000180a2020000c04905000060248100003010400000180520a0000c029000000600882400030044080001802202
  | 2 => 0x11a011048008c1308000046092412002304820400118241010008c120800004601a412002300c20000118041000008c0148000046008400002300220900118011010008c008800002a9a0414001549020a000aa4610500055038828002a814414001540920a000a86810500054244828002a11a414001500e20a000a805105000540248280028918412001448c204000a24610100051230800002881c412001440e200000a2069048005103080000288144000014408200000a20110500051008800002811a400001408c200000a007100000500348000028014412001400a200000a00490480050024800002800440000134d020a0009a461000004d130828002689241400134492090009a091050004d0388280026814414001340a2090009a031050004d0088280026804412001340220400098029000004c0088240026004400001249020a00092461050004923080000248a0414001244c20a000922410000049040828002481c414001240e20800092061050004902882400248124140012409209000920310000049014828002480a4120012405200000920210000049008824002480440000120022090002c6810500016234828000b09a414000584920a0002c0690500016024828000b00a41400054d020a0002a4610500015130828000a122414000508d20a000282890500014134828000a01c414000500a20a0002803105000122308280009118408000488c202000244610000012130828000909241400048492090002424900000121208280009090400000480e20a000240690480012030828000901241400048092090002404902000120248000009010400000480520a0002402904800120148000009008400000448c2090002246102000112308080008918400000444c209
  | 3 => 0xa9a024984854d0120c242a6809060015340063090a920269820548c124c242a4601c612152300a3090a918031848548c018c102a28118600151400a3000a898461800544c124c242a2601c612151300a3090a898051800544c018c242a2600c600151208c3040a8904618105448230c002a2401c600151200a3000a8900318005091018c002803118600140180e3000a00c0518000115038828008a814414004540920a0022a0310500115014828008a11a414004504d20a002282490500114038828008a01a414004500a20a002280490500114018828008a00a414003549020a001aa28105000d5124828006a890414003540a20a001aa04905000d5018828006a80a414003504920a001a809105000d4028828006a012414003500620a001a802905000d11248240068814408003440a202001a205100000d1024824006880c4000034405209001a201100000d02408280068118414003405020a001a026105000d012482800680924120034049204001a024901000d012480000680904140034048200001a007105000d002880000680124140034009209001a004902000d002480800680124000034008200001a003100000d0014828006800a4120034005200001a002100000d0008800004a9a0414002545020a0012a2610500095038828004a80c41400250d020a001282890500094134828004a01c414002500620a001280290500091130800004881c412002440e200001220690480091030800004880c412002440620000122029048009101480000488084000024402200001202690000090038800004801a40000240062000012002904800900148000048008400002400220400120011000008d3408280046918414002344920a0011a091050008d038828004680c4140023406209
  | 4 => 0x8a01c249804500e024c02280700461314018053008a00c0118036415340c29b0249a0614d80484930a6c0240518536012018c29b009004614d80284930a6a820031803540a018c01aa0500a600d5028023006a80a0498235091018c01a84880a600d4244043006a1220118035051008c01a824814600d4124063006a0920298035049008c01a82400a600d40240d3096a0120518035009018c01a80480a600d4024023004c8a80718526416124c29320709261499018d030a4c80c0918526406038c293203014614990180230a4c1a0249852604d124c292a09092612950448c3044a81c24984a5406034c252a0300461294344053004a09a011822500e018c01280700a60094038023004a00c0298025005230c00b24a1a0614592500e30a2c9206818516490038c28b24800461459230d030a2c918091851648c038c28b24600461458028d030a2c014091851600a038c28b00500461455240023002a9180118495412014c00aa0801460055038053002a8140298015402230c00aa0101c600550080a3002a8040298015091008c00a84680a60054230053002a022051801500a008c24348a11a6141a4504d30a0d22806985068d0124c28346801a6141a3400a30a0d1a003185068d0008c28342a9206141a1548c30a0d0926818506849240c2834249186141a1241230a0d0920718506849008c28340a9a06141a034d030a0c9a848985064d4144c28326a092614193400630a0c918681850648c124c2832261a0614191304930a0c02c68185058d0124c002c6801260016240053000b118031800588c014c002c4600460016130053000b0920718485849008c242c2400a600160448c3040b01a249848580d028c242c0680c612160148c3000b00a2618005805120c002c0281c600160140a300
  | 5 => 0x1590480e30aac804681855600a124c2ab00500c615191500a30a8c81c249854640e028c2a320700c615190380230a8c1aa24985460d5120c2a306a812615183540530a8c11a249854608d038c2a3046814615182340630a8c11a011854604d124c2a302681c615181340a30a8c09a031854604d008c2a300a9a0615180340e30a8c01a051854600d018c2a3005092615150380a300
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 32 (i % 128)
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
private theorem wireChecked_288 : ∀ i, 288 ≤ i → i < 310 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 22 288 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 310 → wireOK i = true := (range_split (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 (range_split wireChecked_96 wireChecked_128))) (range_split (range_split wireChecked_160 wireChecked_192) (range_split wireChecked_224 (range_split wireChecked_256 wireChecked_288))))
def wireS (i : Nat) := if i < 310 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 310 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 310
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
  | 4 => 8
  | 5 => 11
  | 6 => 13
  | 7 => 10
  | 8 => 6
  | 9 => 2
  | _ => 0
def CBM : Nat → Nat
  | 4 => 15
  | 5 => 511
  | 6 => 2047
  | 7 => 511
  | 8 => 31
  | 9 => 0
  | _ => 0
def CBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x0
  | 4, 0 => 0x8631250c000402021b06040201080206
  | 5, 0 => 0x8cb10e178040080000102a84a0500041f80e0682200c000010034010140780e03600406001002004ff5fb8080000200300c02403018004028018013e901cf7c0c002004f55e8bcf000009e2800786030073c1008078033bf010018050067760081200275a0101800a00ce8406000048001ceb97000008120060040080600a04403003018008001c6802008e1dc283a008029c0800014009bf8080000480100e6e60c0000080040200001e05c028010046e20080001c018051b3b4f00c0b1a2b23004c841d313018bfd7aaf1004010032ef000b9c0c00e020b54000000240e804024000008102d1030b2563ac356a0080500455e0094f80c0000c00329b51ea1c070044fe01007002034048080224ce0000100800098c0025d4b6078030004b20300500200802927a4546a0000703a00403814231004894100020080180201043e0410c81000884d0580640e804020003f20300e0020047dc0100400c02806002000038f885e004040000003d679c0202c00878cea9c5030070e19c1004020041bb028030021b7010008090020106bc00018004000001ad008040cf979000008030080000100c0180045bc0e0000240000000804c018020020040800a0020185a40015d2a2000000000040000113f0004dc000220044c402000004008040020080280a12900c0b8899070080107b80400c0087781400c0080500c0303ac0600a000048040dd0100080500200c354010d10280000100416a294030930040080101002c0084580e008008090060040001000a010000070000080100100000004800002000214010140040300207d0040083d8020481dc0000c018008010020080080106d0040882d85701c008040510300100601209e0000201a082010000060000081e8000040000203706206003002010088000080000100100200002001008008008010000040a00302d01806c0500202e0080200a00c0400700602000c01000
  | 6, 0 => 0xa005000002023f91cc034002002002000000e0030060008004003000801c00000100088ba4532278008008002226800800003a00b0008896443002003006843d007000800c437212800000000800b00100000020010030004004001002002c000003000800442300d0018024000002107c822012206801800840700200080043fd000004004000000500080343f51f180287ba0041ea80387960021e18018008006004000800400600200607620020050e6472e0061c38dfc0380020040010024006005001000c00600300080040021bd807800000200200200140061b38d9402c0060030d8402000a008000800c00600100100080081a7803000034d0020d1c00800c008004002033b19b8cc4004317005001060e00600500085e600800100180182ed16b80100040020030b4400400000100300302bd157801801400c0010aa4004299002000852e002001001000428f0030020004002144800802c2870020a040040020090048014002003000800800c00109e44ee26d12d801049600600600084920060010018000002001000000424700a0008028237002001800c000001003000821f006003043a00800000204360061088028004000000001001000210080083fe012004000800400200100280100000fc801000400a0fa800801400200107c40200060f7804801000c001002001800400107b43ce002003000839e0040020724020016002001000801a0010008000000003070c024002005000800c00400906f400401c001007800c00c00300080141b9005008835218b00005b400000c0b38018004151003002828e008007002800400209f802800800200300182761250080080020000001000823e006009042c1ee00400400180300260020048018000006039c1be030000001800800401000080040d900c035419a002005005000800a00200180040b704e803802c004013003812608f00100001160830020010102002005002002c00c00101ec010004002000800c06d001003001806901c8008004037001002000c0040020028000008000002801403500300080000000020018024002010000800c00400600280280330168018004002005005802801200100400040270000008004002001006c0140180098008022002001001000e002
  | 6, 1 => 0x4308040008010003002000400242ea16d09a002000007800883b003007905e002007208400c8170030008ffe006001001000c01e0051fe4000006002005803c00e3f28050fbe008002001800c7c73e280600080023dd8048f627ad00c001801801c00d0058f22026001001800078f004002000878b0021dc402c02e3b38000eaa7530031d3ce860040000058e3600a0020008e026f70060000dea018001005800000c0161b7403800200a00180180020070070000010003001805c01400e00480006db002000801c6d73639b14d7e0020031ae400c0040020020d620040100018d3200434a80000280000010000d2200c345801005868900400080500000011a1400400200219d400400c0020008ce20120010008000002334802800400a332995c01400c007000800400400a194c01c64f006002801001a00119340280063218048020006008001000c00631a80100080020130010018016314988c00401a006000800c0140010000008619304981c0280000070070bee5d52e7972401c0060050008b8e008001170400400e2dd804800c002003003001801200c012001c5b90060010020008001005802400400c0000008006006000805801c00500080085af0000008b4a00200000200080222ce8008010014003003000c002001000000400400300a0004010000006800000400200200080040020018050010002005000400601600300100000021654018000004001800400200300c802000200100100405932c48020b0e002005004800c00200f00880080000021604afa004004002801400a003004000000000400a000000a00100180040020080008008014001004800400a005002000400200315c401c5692b380000140020070028aa60262a794fc004004000000801853b29b94a4008004001148c004006006003000801c002143ca1650300600089ee00c279801800802600013ac00400a00900189ba004005001000400200700280044db26780000000000010000008010003005802c004006003098e008007130c0044c125e801000000000100380040160020010976004004002000401200100c800000000712d400c00801b004095600a005000000400a00400080204a700f000894a49f247801890e00200100300040040021214008006
  | 6, 2 => 0x1a00b00000120130008038c53001007006800002a003801000a6258070024c3d0020018018004617b0b5856c1f60d80180300020060009826c0f604b01402400600b008802801a01c0028008c010032fed7e600a013001801c00000a000800003e5f3805800cbe5005001001c002014000000cbd70202f4579e0105e4af1c01801800200a800c0000000050080bc50012f04004baf5d6aeac014008000003000002c0090010000000013000974200000a0018014038000002802400e005002173200e0022e5c03002000a00217120045c180f00340040020070014000006010800400a0012e056f604401300000280005bb804801400000200680040185b9ad840c80005ab8040034b550042d2568e00c59a800002c0180102cc5656002008003800002a0012c95646004008001000800c590ac7561e00400c2c2c00cb090032c1400c014007005800801e0012c0401400e009000004005c00a2be40040000052bad5caadf005004800400c006000802c00000000695b20040002b2558e00000100080000125608028008abf55880100080180000030000004003016800400800e003954e00c004000000c02600e003008000254f800804c0020002a4c010a8b005001000401e0012a24000004002000950600401200494fa00201f002000400000100000040020010010014002011295548a000521a8dc004a350000048018a330060088010a2d00a010803000000500000000025158041442a1f027000801ca0f506a82c014002004008800800250280080149f900100200209f100300d13ca0064eb80000400000030008008004002007802c0060010001396008000001000000400700093929b701400280049b100300080180244d3800934a9a100200380080044ce8000018999001264c004004000004801c0000012615302979008002000896f00400112da000009001000896b00800d92d295d49e8090010002003247d23a00e002000002c00248c808804891500200091ce05646ba34c00800200000300048cb00c00080088c9000230c01c00000100b8024008460a2f40040064578000008000009000115200044da26512e891005222400400e00001000040160020001106012009003800004e011000800400200321fc00400201d00010ca008
  | 6, 3 => 0x30000000008009004a18a062002003000000c000000217a04485ac26c0410950000028015085000006a10600201441c40200500000030095065001412e08e00800640fe07b033027003802d02f0340000000020002009804401e00d005a02a002014002201200c000000000001a004401400801e003005a0060060023fdc0000027fa805000cfcf005000000c064001007001c0040000028000fcb7e4bf15f7203801f006001400a00d3ea5f4e00c7ce80080300027cd8090094f9700000180080127c880200980047ba800001403c0020008008000004001800000a7b7bd8c02400a02100080400000040101eb2f557a4800800cf41798801801c000794801802801e01800f000c0127928010000000790bc640e8018027014001c0040010020028020000009800400201300200000000020009e2e002788bc140280060023c0c00cef77778048000ee176f80b9dae0000030150004ecb00000c803400201200480000067628011d7a00a000000003800275a8009d4e04000f011800400a747803800c00473f8010000e770030001cd2e4d004001801ce4b7238000008088720803805004000000b0038e1f06f0009c32012000000802402a02100500280227048010010006000381c04803a00437cdbe2004000009001c018002006802401000200280680466f28008068010000373400000400137240180226e3802803cdbb00f001801c01800800000200066dc804004cdb5003004001802600236bdb4e0060280001b2ed8d6c580500100180023614008d83000000802401200d0059b0201800a002801000000c002001800800835c401400204535bc0040026b2812803000e6b1800003cd590010028000d570023555aa6002007003800800c69c80e9a52d2502300200080006908140018008000004000800c68d800004cd1902b000001cd0500733cc008ce9011339c008ce566cb35401c00600a3335986002006008000401a0010028038008005019000c00400a003000000200400a000807065f80a800800800432dd96202a001328c000072001000002800e00b0040010000003327c03cc9100e017801401000232159060000120010010c6d001003800407200331a4000016000003000800e020000001c01600800098ce00000531640ecc57
  | 7, 0 => 0x984e0068280080845802249e22006e02830008521980006814048be0781c4900657804038400d02e14826370567005e1f018178020481605002018d212806180aa5c80a020021580a1b8dc028620383e0700c0081c2e002040500002c000280080a028d6008ee09012008040b80e0386a0101c0202e53a681686008124100000085493c0205158000d42381c0602a0001a0e04c14a3b0823713002874020101611a1b020082a85a07002038b002804050063c00a0b0d0008460f804020020d00a248001f01a1504001808028040c8440084e06002864680b0802b0441d008030181483e0402e7bc0202808048aa01018030084e0260282e0b01e7b062080e8008140680a04002020fc049e9774f60a0240505a0807a05102021cb0089414054050060681c0b00202991038160298f0680262410080041e8040080c011870d17b000580201c1e0040101a0381a010045bc0600862040020086a170100901c268020901e0002c158041e83c0215951c240a9330b0040003c01820018020a00c010761d00c484080382005806060640e91f01117051100488a0302e3bc02008020701e01858008063b4080400204828148040001801802058e9018020481c05806008080580e220060886606844050e30880438424030200800236c04030d30501004822008100582e0201c1600a008640c8bb030080000c29c44040a105806028a2254020202e0080201820234100108c0104204002010020c8041307d0181000810008020200400057050320380a03855090000200a0f01c00802008060004b2a002018100101201002008500d802030080184303806008000a8060602f0181d020200380c0501002018050120b8040c0060080204c42058000440a078050800a
  | 8, 0 => 0xc00961f8874864a00413099220478a08200280c34210008b
  | 9, 0 => 0x2
  | _, _ => 0
def CBAt (s i : Nat) := fld (CBD s (i / 512)) (CBW s) (i % 512)
def CVW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | 6 => 16
  | 7 => 15
  | 8 => 12
  | 9 => 6
  | _ => 0
def CVM : Nat → Nat
  | 4 => 47
  | 5 => 1302
  | 6 => 5646
  | 7 => 2251
  | 8 => 103
  | 9 => 3
  | _ => 0
def CVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x0
  | 4, 0 => 0x34104bab00009bdb173a7fd21bf11bf80000143592ae7edd840e7ada00009bc97b0c0000141d00008427000000007b2f1bb57b164e287b16141f150b5ee992bb7b2f7efe01c01736956413a3140e8227033f20217b1c138b93ef7d94952e9293
  | 5, 0 => 0x1b98293b43cc639a176d140b1cd67e3703d68d6e7b7640f91cd1306e4bbf011508788c3b088c292984e25f020cc8015a075a0beb033a04148388032201535f5f033e375d7dc5298c341041833f66a3972585002e6b4891ec1704078838d10f089a1d1bf214352a1228cc30ef042d5db3593d1cf792821bbe40f91e081cdd995e1cf716e7a2e2173801b617125f1b0c701cf81bdf13cea561108d5cfb28e20ae32ad40bf3403294fa92b701a681438e1d7fc938db45d3026b92ee8e8a9328040e257430d604441cd429e29f342bd75ca11bb21b9203af8b8a13f51cd48fe916ec14698b930c2303380cde990d836738ca8f2e20416dcb16f890379006295220a01733172746486bb19819811138de27800cd902d429cea6942bf72230a5010836142d654f83dd1bd579267e5b393013e3929f00c3026c9b9b35055f7c80ed1716179d0f1d94f1908f250b0660a30270e91ba013ad171f40f23ec629147bc028ff408b9e690cf73f0635773c2b1fb02bb4259029f517a88e869f360d14394c13f3364e770d9cf3016d0c492e0a79434bb1276e8cdc3ef52503120329c362b2006294259b5b8d8b20e4970e15375db7810201001bbc1b935c831713291817124907205e4acd7da10f3b142c5c823669367b4b9d1754298441b79f43985f250996bf45e95cd37c47836c276771b203a91be17cc501f48ce801a425259b116b6f9f9c8d87937a0f1a6e0828f979e879e529371ce001706be529e7299b8d8d4ba31bc22bc0173735c499bf307b6bbe350817282bcf20f7023b9a44928a84ad170101b0146b146908630afe1519810d8f726b823e5729223f11082159f578e522531cf429304a0d9e4c17688157179482c95dab83707f240331965a83f4462816d103ce204ba4dd30c14ba7396f88bf13d425ab0391a5e700d21b8b8ab09c1e50c783447e1b0444795e81287dab334d030ba6040bff83641bac1bef20bb7c23250a1ce329052aff5d9d023f044497dd5cdb80fc50da794f8fb740f5293f01a79fd20c8f251f5124945f8c2029aa7e8b43cc17a61fa416cf8d3c00952bfd1cc80f1b076a4e5e2b871cdd355f628a88cf99f12c3400431ff1926b3c3a7cb700b48bbb1bf21bc49de9320d20728aca01a7a7005c8301581cf67aec8dbe171c394f4106258014155ec625165c9b315913b39a20139a40fa29db62a55ca127752bbaa0cc92a58fa84d9f3ad029cda18b1f96a17a946b16df6cfd8dfc139d776599ae8c1c01e420b903ba29e901924bb5251100f3809917391bdb97d0254f266735ba29949b7e1cc78b6f9d576b9f82a229fca02810262a1334130bbe94525cf727593f697fda82a503b2893f295582b50aeb383b46340c200bc542f29282006807d7a5932033978d02ef0c198624991d359928cf83b27f662227878b45fe1221834504060760
  | 5, 1 => 0x333f000000002a2d4648173f83ad80b4145f945b0f0a252d986e0000000028f80000036d40c39c332918931e6bc71be0880000e2375b797400005c96226729d11bc00000143e7c3298f1019e00006de8000078f4000000005cc56b810000a21c00006394000082e55dac0345977f0000086d2adb5cce139900000f29a09a81890f0d92a245ed16d7000017122ac8940220a900000000933470f183d200005cad4ba200000000179f7c84373a000000000000342d0000087f8c490c2d9ab925497eaf17b145ca253500000000a65ca28003f500000000467f06732a20000020af82821b9400000000000013ab0000988a000010af8e5b9609000094e4274e3ae0a50f039f177b4ffa7d439828138b9899000000c007c833736bab5921000040ed809600008b84036100000f279c2b13c19f2f174e17285ca30bdd03b3000016f80859865729c77fe9931c511715311bd94dbc0000000043d28203038d58ed16d66d8f000063929bb31421a0562bd9796d065740e00000000001542240803e08890af816f99c9d13ac0850259e202e13b2974c00008e4e0f0388339c641fc08367141381055ca56bcb00000000a500a4940d3e0000461002320000141f6e350226a740030c29fd9a55000000005ca61fb77e7f791837264520090e4baf04108f2c70f501a10b94141a0000009b82038d8f41a61cea3f6645fe93a628ee5cbc14ab9cd98eeb45ff45e20000948d898a7d210000043d451629ac85a69ac26bc2067d207d07af0c7a94c73f431bdf00009ce78c8c03d00000042d0cc01ccd16c629ea00009ac52992275701b684e7000000008b970108851295e3376e07309a92023940f100002018070f0000000083420747145b5f1b000025a2372d0246375a000065671fea00001b892915000000005d89000016d0000000000000207700001748000000008dca00000080083400000f1f465140d5172928df0000000001ac4b810ce935b507fe357300001bfe07473fd500007d136e0f000094c80f86000000000000034126c6354d0000929a620617377ce29a31829c00000000000014529db700d117387a7f58830000172700000abd000000000000170f81dd7a7c00008a1c0000023700000000000084e4467f23989e890318000043e61bd800002a1b9c90251785c500006baa20203f536bc27c917c5602fe56828ce40000003530c0000016fd1bcd83580ccb2503000017390fa14b95929a7bdb00002a2b0000000083d9404c8f41000016d513920599259e8d83797b3af400df82501bcf98fe21b8084c6d951701796a4ba6086786e590c108a335813f4d7ffda4513f237b32877c322720f0a3735d9b5cee639b065713d413f3039b87284b9c919d6e0f40f12af79d317a9b5d8600fa172f84660d07015694896ba520d23fd129e2143d13b87d68
  | 5, 2 => 0x34e00000000000003dc00005cea7d618369205b01b58360224f170d0000042b6bcca43e359d170f89ea99c50000000000000c2d5d82306d00000000017430f8000000000000000020a129de138e00009597000000000ce030986e3f7bb1000007a217741cf97a0c1cd602880000138900cf8a4f1bb013e7343e4ba76e3f058b39608294a2b00000000000007de9294e0189000017428ee200000f3e1fa72bf6331985717ac9838a080e171d4ba7000003c41f8e000000005d9a022a13f002c13ac3000028e57fcc377d0857257983f57d42911e17111be3921692890000000096f11b85000000006ead0cc8000000000000000000009ac000008b285ca50000143300001084000000009e3d251a9f5414135d9750f5000003161bb3000082b53f7d8c1982f2173e92a700008c2401bd5cf4000017853af100000000000092a140f7885c396d9059000000000ae3000025170d02807079818952103d28c65cd103d800000bae0c921bf86bcc051c59c429c400000071089579791bd50000868699ab1ffe358d064f1bd27c86141d0c048ce10c219168a1308da61416039e00007d14a3c700004bb19ed9000001d2a1ea0000988d000002338fda1cd200001733224f000028ca9a9c7a94000007748f0b684c35849c71000000003ed200005ca910df330d1f927ab67f9e08b500003ae3038e0ba5171f0000016e000003ce831b07ad000083a629a6950a0000000016f635cf00000000138f5c910ac96bdb0f2701b58bca0395000001d10b871bbf
  | 6, 0 => 0x6b6429885468354a3fe8003c00dc02262e033ae24d332cda0f9b3ac15c8f05b22ade003c50ae25303dd0287f6da50a992af859a9185539292579040a004056a00181059f040e3c308b9e1ff06989418e0af66dad00763fee782f00cf28f4027c3c3c29b000280b3c6b7d501d455003c5004500e7010103dc2aff11c238ca340a14605e92015454650376034d359c17833c100af55d870177011a17b52b10059c45ca579c4fbb010b01d7571662911fca070d035403fc3ffc07bf5e2311c75dd4291b0f8310046d940a5c67e900e134f803090303082829cb486001875fd61faa29743c305cb95cce032a0c9a2adc501c100507130302058141b3006b00345cc03ed64b941cd970c51ff501e72a39637c1767134e0be2043f085d462e00df20eb07386b7f4ba20e3754482736080d2af216f6250800fd141f544b2bc00bba3c1a3ac23c313e99035a72da00681fd431590beb6b6a2a0a018902324f933e6710f66fbb1ff3281918581fe555fc00ca045c32b70ecf00dd568f563950c610d410001022032829df03325db1109d037220f328fe036b14546e7506416da2204e066c38e603570fe84b9d03c5350c35bc70fb6d920196044227960ae808200130322b0075277544e3005e462d20a31f945dab0c0d0bb5078206a841ae5a56058c292150d11d0068e00c0b29cb3531366c1fde0908285f00cf00d82b9f26e2004f00473df7649a277e5ce3639513ea35ff2ac42ec6430d01ba4b992a190436008d035f4a2b1397401d352001fd45e529511b0e059e50f34074306327390f2d022f0308001b253f5b8e16d83e3a3526034600f10d82776503115cc62a2b3538571d01f2043301cc018935cf2d2d38fc1fd752ef140b5fc52bbe066001e43c3420b6105b29f00ba401d345ce0f8864624e5e08650589545a4a0d2bfc71002b1c307b0cb4568441b4020a03d708e519b700e002c84b8a01553843306c01105daa00780a5602222959568c284d0779304e20e637632a0d2baa35f801a708313c1700cc15fb2ac14a410c281fb56a43082a4bab5c9f137b17a214520af60060060702646b6953f1059578bd3d09000e41926cab003d29592889395b001903c03f6917b85cad38590f122adb305f034e011a023471b13ce13cbb369440000b2216e001ea0ab50153023b007a5dab458d12296e4600420b9306734b8e4b6b0124032c2b8b35cc365545d20185174e27611a1002030adb0cd844411cfa13595cb962c022293acf17b100342dc12022025840f14ba265fa94844f821f8727cd0ad100c612f9319935d2374d03cd306e41916d99034b05885ccd0bb310ae092c030c0c855c9465e535ba424557ee3b0000775cf06d91323c36403d05042d664e2bb00b0737707678085203090be31cf802801b6f01f72804419220ba56b7451d039b0334065817a6
  | 6, 1 => 0x8151fce0ae1146516e00eb3001b5ce1031a007539810c02257954ba0c1277ed13ac036d396d0fc761511aeb0591507e375b3c173bec0b83036329cc020a296c385501c4425545e328e629a541a129ba032838d8076e0aa828dc5ca520b60f1e31903d600cca20220b950c09037f5c8e648528d203ef35dd0444083c3d2b59690ec52d5c2345350f70f54ac04b8e2ae3401662a20192030b068a0ffd5daf04000c305ca15d9e07054b8b024402cb4bc0328d024007756b733642005241a14d042b85013c0c84671632af042b046329d45fee3eda5c9208a763193b8905a9104a358716f631b001fd08311fdb635a3d5b4b9902091f3a0748041401db1852035e2ba4031f5b7c17b256876b731cca003c1cd82ec34131005525b56d9d45c81fcb175d01403c75407325a23662516802db5cb20278298f45e104190a0420650c3a06604c1f3641004c16da20306573086835b7276608323641044a53b00bfa16ea322282bc06400331007f397302d303f50b9b5d9e2289654510f92f75337417bf00390acc2a275d9320eb560202300784020a1ebf021833e8700c41ce4bba0a9116eb3fe8445f00726bbd0ba402326b6316fe25164048007e35ee01f0020b10f20a7a2514074c11dc00520fc4629d3ed40d1f0a470f9702c56db25c8d018d30a60351140d0a0708b65cad038d29fb05e507a3106e005a142e2ed2419400ce00e420f034c560b60fd52b8f394a019745e70f36295d10042c3300930a705745401115da41b4250c58a545c329c90f3229490fa8453a1eae1134030d1ce8402820010b915471070c6b4401f635cc50cb00e12ebb3059004d17b60060047e5c8d0a993e29047f37220449022301ea0bf846253ee7395301f20222415d034a29560a430c42569f547d040b370f0b3a06590cda13eb6b4e0ada306c4d3764a229770af401cc15cd3063394c418e6298266703c55daa5caa0246418b4b8420b85c89067401b1203120e803a8025302c40a890c1071a5606020d356b111f4419345f82ad956f7629b08a304236b52079e1f08091a41d25044589d2ad7000f41d3424a10121cca061d5fd310ae4b8d0f292ba401f140ce3eed02fa817a1fec0b1717b32d2c45300dff0bd500e0016f8b8e174d6b7c031e5c8e03dd146f2ba3307b01c803fe0271037245d20bde065f307e07714bbc35c32ee42bc5377b5de5368f47be356a13e701cd0c92006f01c900df3eca4f6b09c90bff4c5e0bd907335d5d4c5103192483218417a866ba0632296f6d9662814c4156a56dce3c19037a4b9b0ba200aa0bd2076b207e25080752018442555a0526620059004a5665775f142c5cad4ff52a0815f470c1064c591907900c8f2f9b3dfa38de370e322207802bd70bef50d62088012c22eb006203e170cd021b4103176d371d0b23708d10ca01c857300e90
  | 6, 2 => 0x208b07bc01002207064b0c390a6d0817025964da6b4e208820a7083c555117b15ce24c510c8337390ca1328a277303f703ab254150e23ec81fbd00104b900abc08063c3319af2a29047203f1179e1fd601a93c4354b112742a390036004456a335fa61ea00d3035246205e40044e61c6002d16d2033c035c217e216640141ff90cfb032520734ba9147e5d9c01f106740b9e0387147001d7000e4b9d37fb2d922a1f16fc0d1201665dae46d2023720bf625b0c0c297e5dbd2a1699222c4a064d305e104830582066297f320b35f20049732016e007b4730303c345ea0756353c307d076e01aa03661f8b4e571b3920bf1700084920a23c0170d80ae9034b6e4819aa2261291a01176b7763970734027c07161cf0009a00160454563d0aef35fa1fab058e3eda003c377f320c090929bf639d6b4b16ea0200042b11f20074013a00255bdc16e70ad040a710220f0408b70074003b3aa24ba8411000fe2b5204224ccb006e2a542bab11eb0d3b3afc64ee0065043f6afe6c8f017f071f0c9702142b881eeb41b96d916de00053147417450240357a5c99015008a007966b6829c33ad838e517335d1c02774d0935ad0237084a397e5dae6da2036135f4120062992b9d268101a16ea83ee632a008be0458006b009e5c820fcc201a0331683f03a107096b96376035db21422ada092c06674189207207540b0500b911fe70df134e1ce4552705bb47286b260bb74bb93f23016329d76bba005400ab51523dbb218b6da505aa615862bb57b227a50d8b2a1513290df15db26c831db700a7084a0b246b511efa35964b8b02383f244b8e013d01840314006d00fa253340ce4d1313eb70c531456a332c5361d41f926a2301db5fc466983f40019a0268010b5d830467019a5ca9219b078d20a7070f371e085820116b9329b708bc294c006a35ef07970be345e53c320c262bac184338d76b531e690fb330746e68376124ce410d03df7458177202ea66b937222f04095f1ff8147a2acd0c36070b5cbf322239681f06207c64ed3095046f0079204003ce21a95cd6076b022a2b8a37370e4e0701295b30cb0f0510ea5c9534cc5177250a02595ca5134501fb376928c9368d01d7073136442c585d9e207f2a2d64453508375a07ad003a58a62fb24af920965da301d329475a38034503ee27a2013d25b012ec569735f215a800785cbb2a37023d569035a61f5c6bb6022a30794b59085d0029569d20014ee1407750d903d4204716f0231d451a023c24f745cf61e70889011f5485045c4b9c28a63acc3ec229952183020109c00baf084b50ce5a88107b00420456137b6b461872060d16fd026503ed20e03c3f251e0056216103300cd7297301306e7810a00bd43c4a144f5ccb37150346022503f73749134505ea06352a391ce412f335d61059006f16ca067e20f5
  | 6, 3 => 0x2800176eea205401ca10ff16c61410031d674c25150bf5488f4ba5294e003d3fee2a8e147c61d73ef06402033741be08233dfa00df036c3c331f16021e11cc43fa08044bbd064603c7005d0ca800b7008828f73c1b35df405456896dbd02f4106c01df0201010835ed061c043854880ace03cc2c3453ae0bad0272003e03795ca901ff0a770c3029be041002c328985d810d0102402981179d668038be704c6dfd25391fa61f8e638351870bcd4bb86bba28ca005a1a346a3033b60020009e28ff018d022b061b0329179f0afc1cdf03e345ca349816c2170a059f1cd356be1fec1455104f054931980307036c40fc0073085b404a10b12011061816e770d561f13acb02da3ece3afe6daa031764350c260bdb01c516fc76691b2d00d10fa03c090049046f66d1770d2a12083622b0677f2517008127db0c2c01a813d71c295cc40677083035c1035401cb02d70c0e367f56b80062066c021516e20b9c5c834532058f323101554b8f042a415045e2104c0bba018603c90c995cc763d25cc002265ccd29790d57946b51e700fb0125032e364901db17b32ebc0b9735ff250f0c280c233ef645e8018b16f40063037627ed73563fd901a200eb6db532220ae56847002e352632b803c532a80b93251401af043508222af4226640d305c345f3102c08b9453e2b8729486e665ca616d003df0375625e202d5b8103e901120cbf32a101856b8016b961e9202601174c70037c6bd22e0a02f943dd08080cf92ae26da50a7d147d007a2a093fda1f9a0fd6001d5d9920d01ccb6b7f373955342a0a082601f93fe35d8832ae515c201f373503756d3b29516b6c6c3405cf27fa29ea000c70f2741903b5350310ca0f9e138764a60b993b1b40290ae6010126b00ad5287400b70a8f021803d28b924ba00c971fa904170c200827757c5c890d4029c5079819a513ef13fa3c2a0030297b201900143e0b69a60c305c9576403017039a6a8609186d9610a1574101c5309d03086a5d00b75882689b6b8d0ffd1ab229c700b70010352c44e540710a590137076e17ae451e203416fb35c8384e035617a16b5f50c97750298504006d940d92021902420bcb321217bc0f2e30ba2a151a570fc50e2603fe037f32131bcc0bbc5b1c14790226194a2ae35c90020b16eb00c15ce350c305822a1c35f61ce90226602d4bbe01a176c24bb6080200f71fef618535ca387100732adf6bbc1385003b013473a2022e2ba93cde07c003f96dc435fb08133c2e39d7034016dd0bd72b9b30c1207a5da901b81d80259c3546178f6dac02d60b02250a40d200d301870bac0c13179216c258d3018b0117021656852034272a01ea35a301d10a6a35ec43130ba1064c01e3624b38665e22092203fc4020030745e03863240a177701cc5d810cfb3fe21015359272626af80b095cf00062
  | 6, 4 => 0x34800000f1c323229573dfa0181067958ab000000001cee3c09373a02180ff125f300003648297303f516f302d3000065ee45111fb32b2c45c945d12b8f2a081cd6767d0000046d35020c7301a7012f000067b300d741414b9a5fd23ed300060b9c299900000821007311fd073770d76d8e036330f2003d0774176c00004ba84b9301155da335eb749d17b20c923688006601b220da03eb43c416cb0fa1012d00000000019b007b0c222c2f10f5046035315cac4b5d308004701cdf03465cb62bdd1ff50788000016ec0b0a0766037236b85c8b702842870f8f000000003cd42062000016eb27fe45e98bb28b83000028a4006301f9175a0ada0f033af6000000c81cc73ec1081a000007670000000070d43c24000001bc00000749553c6583000000cd002f035d008507af67330334065b00001fe105a656bd146a035800004b9435ec10e400000f3f696900001f5a29ed49bc1c2453120f9f17734bb100000ba50bac00003712000002e14bba5de0035b0000536d031608443690038000000000453e0c0a0000201a3c4b298713f26aef3ffe00006db80049252f4b820000000000006c0507bd10ee07ae023007a900005d9302e4365620e10000079b55a600805cc55f4701c3205203776b7f4b8b079f0000064d000000001cdb00000000023259f000000000000001a703cd03436db800b517771d0000005db3010c0000252a0815829b70c500002d2a20303ee2000000346b99000063391f94515e3c0e4bb55eb329c78efc141e209b251e00000069036720f6515c600566630000226600f5372c006d00001ccb000029940000991e3f8c07153158000029ee033613295c996bb00000406e57046b96629e0c28064e02c150c4036200040c95002170fa2ada16c5000000000000251900005d1a50d8000000003ed8516e000007be61c44186366600001035000000003ff125352ad252082a23082d003c00000c3d08234b8e5d9c03c900000000207f2a2c0000770f17b7753c0000000000003051033a006f000070c70748006000002a380000068511de6dc000001cd70ba9465b0000030b205836420000059d0fa16b9a000035ed000061e90aa100000445024f000027430bee04011ffb0332299220821b3d000000330a61483a000070fd70ed034e05bc3ac90ada50e0350a12ed027838d9069005a0045c16fc046d20e03181083f45e004435766000d32de11d9085f02e1036b04060646023164ea38d00325177603f716f8425c5c914fbe1fc53c3c50f0077e041875eb1f825ca64b90568716fb16eb16ca575900c76e115c87202e58634ee629b5380b454c13df2529034c82af5cff307312e010df646a64c90363171a1cf32c5f02dd192a365601d0018103715c8f03ab030e1cfc61d1032706495ca4531c2b24085a06780457208701af6db7
  | 6, 5 => 0x252301f50388000000b536512acf3fab000000006b8d0de34bbb024a1ffe07035d8905e000004b8801df56170232758c58a81cee20b00ccb5da601ae03ff04072bb000006cae0000218f5ca470cf2b9b02282121008f5d8e6e1600001e972ac52653184b03393579026c174c0e8910da6d8b000000003ecd013d14ab3ce0425864d83ed90afd20213503000000005509033101f600000021000021725db2176840a62aef1fcd19e3298a2ac51b011fbf5c8132272bc10b9c5c9e06670087018a0156059c000016c500000f1600f804520c2d1ef27125005500000ba702d9000017bd0227070901d120af0813452f000017b00bf6000000004b9c5db2091e50cb082537650c2600000053176e2b860ba7042d07ba00000bde61c600000238059f000000001ff90000449700000000207f13fb20970000040f081d00000000587025128ecb000013d50f0a0000274e3acf50d30350018e0c195ca05c980000000038d10000022f000040d5684c0a43176116fb102c5c965259069b35dd3570006d2950000016e000000000031f1fe71ea45cea0008000000000000003915d50000009e00001cc261f2033f035f0140000070f8000029ee000000002acf3f1b065f0c83350901bf331000000445629608a9218d05bc00002506000069f320240320073102010000019f00002af22bbb007032230ba50fa55ca935de083c034413f3020207ae0129130617a207aa02331cf00bb1005c000011dd01b7276e000000a5000030730b0020b4022c00462bf70b91047e179b1464252a45e93051019a000000003c1f26160f3a00000000034300004070063029e900000252000029da5cf466050a0c4636058e1fa1000002125c884520135e0c2a042f17af01863ed52957000029f03ec3295d005f374645e75c9a00003788000000e30000000008b40f8e306e2adf708108100bce0082032032895752140f0083077003d564fa03f701c6068a000053ea01d060e80c2d16fd00002011012e00006a1416d101a66b67722b00000afa0fbe353420ed16cf00006cfd0207295617926b423051036200b925142a1d4079666430c60957085816fd2a0700000b9c3ef2372f1cea6b5b6b6100000049574303d100000b1235f100005ccd769357d300006f58000b6c90200c0de951592c620000296c1cf38b950207000016c83c1200000000011600004f9d1ff00be3175a208a0aa910a000140baa00005eb000a3000000004d2170fa6dba3c0603180f8e072756b2299a0000253e372d3665080416cc036b6b9e000007455c9800000c3736f750d500000c303fe6000000005da61883304202db033006815dc20000070800de476b3b7b0000000000000000019f0090007200005fb116fe612617aa64f70000000000005d8f00005ca61f870922558d453f17860196
  | 6, 6 => 0x7b35c849df06764c4b1f5d000000210000448070a303030cf92ad20587178776860454000000005bd728e9077e10df517c03d2000000005ca80000571c01d800003ecb0e1c68a81ff035ef000000000d0b353a0bad0000297f000013ef00005cd2413a50e23c266b52000000001ab94b8302570f8300003f870000000041a94229251a2bed02c60bad370d29e929d23ecb000000000000447d00005cda019c000038f430670f1407bb5ca8000001850b830000004e000040462a25000010fd0000318200001ea1387a4b8100f30000025e453b00000bad3223023a4b8509bc35db3dbf0bcb6b762531036429a0000000000000070b002e059145d05fbc1d14044a16cb0fa1043c00fc080f5da15cc220e9000002fb10694d4028c81f3529a50bde0f3317650631225c037a6d9620a262b92aca007e323a41a95cdc0757442017a11fc50340204a088902ca0c3300003fc4000013ec70ea0400038f0f9f3ae958a704385c810000000010194ca7040241b401af465b00000961012f063c5c8900006e1b0fd050cf0000000000000bc306ab00008ed500005c8201755c96009f1443011a6d09000004205c960315010c008d2aca01e65042047c00000bfb09750fec00002b840baf00c60380060e5733109d396f2992008a000016c10311071c000029f3000025714ffa0617397b022f00004cdd00005ce7037720593e2c10bc295441a329ed019d0000047a005500005c9300ab00ff4bcd27c3023a2ef1000000002a3d203b004d099400006ff20ad956892ae3019a0216144f5ca300003c1d2d14295910f429d035dd945a000008ae74c04b01011c000001bc02d700005cab31ac373d5cf00000000013e70000032e000000000333000020f63fe9402320af000001f000001f680000177d0076000001d2425b005300000000000000003a166d995518008e5c88018a000008660079000001000ca707653a050000000062b935e0047c17bf000007715cb700006b7a02ed00003ff0000000003c03297803d816e8009257803ffc0000000050c8000000000f8c505c000035e8000016d7419703bc01d62b9d32200030000009780000004b295c05844e8700002c45589f000000000000146f3336041d0000000003622a1a03aa41bd39711fda074b6bc2147803e10cc10baf035f0000000000000ad20059000029fb6b4c00000000000064e5000045fe00006921000064bd03b60859010441a9000000002ba600002acd00170000000002fb20bc0ac500b5000028df2981022e018e034b2be116e110f5068313ed395420990bd241930000000076e5062620ab000000005c2a35fd30530000000029420000000000d95750177500003a0913f817072f9403ef295d081c7863944702790000000069e2001e1f8d5ce403fa000003495c8d3c1d03c53511019e
  | 6, 7 => 0x6a0bc7294146412c0000490cc96515201100001b095cae05ce3aeb1fe5631b146000bc0b8136982752321d071c3e296d96430400003568000000001063019c022414c60c9e353b1cdb00ee00004acd1100540c02472af91e8200000350008d174524720346418e16c3629c037600003ed54371083e16df0904042c0000000003fc6a4e1fcf37f9000040480aef0a22307e00006c4e00006d8c412700004ff94f0b022c3203000000a3174e07a0075429d5251e4bbf3060239350b76b6b077d000016e217650c2c25165dbe2ff700000000013c00006d960000206535fb12620000035450dc037d019a17b70337003302334ba10aa70000000000002ae30f1c0b8b2c9742ce0344630a253f000005ee665600000c3f01b221e81021000014215701020a4181703d02d9000008290070006503c800dd0000000001a755b300002bb1036816eb1fef000058733fe94d080000105a035006a30fe15c9600670afd08110d1b0040079c6b640249000000000f9a00002062000000000c4003e90000000000430000252c36be1a0c250e00000a8c000000000e9500001fae00006b3b041901ad203d091c00003057021537010000000001ff013e0000251620130000000000082afa00a60000368000000000350717450000002500002253010239770775000000000000203940d00000079f4ecc0bf9005641b1000029fb031f18165c9d070806300000000000000b9c4b9b0314451b0000329800ad27f1206808580b8612b117bb006c0c2000dd0d2f041c13d3031229105cbb03f11b35000000002a230801379902340044583a178c034f00000ccc2ad52b88020f29b2035e1f3f0000035871f2000064c42ad4304217bb01df3a642b9e00003e3e0847077d018920cd000000000000010231a6176a309e0000000016c402313ac36dbe01dd00005ccb3fdc00003ade2a2670c2373d6da027b374c528e500000000000027070604451e2e0917880357178b000070cf000000006daa4b8871ac0000432943b35c94046c297a5866173b005670c101b40ad000000bbf000003790af307860000076d00001252000050f63ab60000299820d70398000010bb235364ce52bd40ed07814534037600c06ba81ff100004baa000000000bc0000015ca0be6032700002b30069d22880000295b000002172806000003385f938efc352b0000297257013479000000002e736b7e11ee01d735ee000010b06da859f50000073a0000000001c8003c20eb17a222220000251d631808bd03320b9113fc39625fcc65ce3c3d000011d22b8a288216c902db73d10000070c13d947c3000000000bf6026517a316e7000000003ecb027e00f635e06b480000033a00001fa3549d00007208008c359f03c203af6a080ba917a00000000000001a54000001026b4b000000ec5ca970c9
  | 6, 8 => 0x21b828380f140425000017a935de2af20000007845ce3ad335af37c9100345cd321a01f32bd90000569301105db282ad17af3fc50a82000041280fa40000000045fc1cf15d813956174f036200005c52247a140d03a232043fe3000007ae5d9c0c0a0000294503340000306b5d9a20a4018e2bc007b65cac039b00881cdd0c8c16f9000042be03ec0000000000000000335a0c200be7031c000002df6b5338670000000070c728630066000007ba3d4100c30000000000005fa3089f48d129b505e10000000000006d9f044e3c1820dc20c0252c0f1438e14e5920ff0000000000006db6004619b901de5d9e0210207a20b60f362a39000058aa36760aef000034570000079000004bbe2bbd0c135db075a8545401860274042e3c31070816fd038c306a0000030d4d061f8e000000005c9b00003c210046009e006d000000005c9f007b1cd403d81e333fd003fb17610ad710f300005c50630c0ac1728d073610cd176603d5648335fa00005c9d24f403503655367a6f0a1f12364e0bd501c6008f06670070516d00003c0f0000307e003c1032027c00000000126f38c2295a5cbf253b29df02e501f70000000002080000144708ac5cab0463174803ff014f000000000b8700005ca25da00a95125201f6000029530000209600006cf600000000404e020100000ba50cb62ad7000000003ae7003957c32b860c0a4bbf304d02196bfa35e970da0000000013f60226000000003c3800000007000035ae00000000061317b0000000000e82307b251a00000615081c1ccb4b074d87007000004b8d00000000031c253a0000323d544b000061fa141e2adc4a08000056a700005c85023d0868000000002b85714d1fb76b6138de000000000d3b000029c001f3008929173f9705fc20495e8e2a1c000000e208a038e10000000005bf3f15286c352237b7030b0619026532040ccd0000176f3fcc58a4307600005e7c6e1b0048579e00002bb90b9910e50bc200004b882bb03e5d703913c2006d000000008b9500005d25022f6b6a007c35c8293425796da56ac705a113e43260000002c6000036c001ad000070b5065d00001fd40000022b17b70000041501fb0ae338d200004c440000296e41bf50ee000045e20b9c0000000028c865a2026c042d3a14063500003c40006e035e531e144445330795450d350314a62f98701601ca5c832b9406380000223200005c265453000000000f300e1c6dbd00004bab00004c5e3fbe0000275f00003854377d004a0dad359c4b386db15ff329550000020e70b82f2f4bad5cc51fb210d300005c81000050f635730d3b03270082006d2f7a0740034d306c1766073a010a5cc4033350da0a446ce9160a0000000016d26db8218313e0000000000000060905ee0018090600476b9758ab000041a70000123d
  | 6, 9 => 0xb9c07ba0000294f00dd13c82b1b145f00000000000017bc203d174d02f7077f013c019e829c00000000000000db063e1410447a030b00000b34019035673a3616e43e2520051013000045ce033b5fea13ec3dc813e40112019400001fb4089f0f1200003751000045d22bbb024a4c700000174a50453553000007030000000010d84bb00aa5000008243575020d175235440bdd38d429726b4c0000027e1ff2012100006b4e013e0000000041b5076902f0000035820a4029830242000050ff013345f117060000109f0000377a321c246e0bb9000040b00364372b0fa90000036d0000140a000007056d8c03d1000000005ca116ff0000320b03d2009c6bbe30710000000000006dc500000b98070c17b2000000000fad000036b4000003680875014b05d10c11373400002ec307ba20cb000045d335ce76321fda40a70c0f0a8f10d100000000000000004eef2a1d059f037c0000297f00590bc3318200a803555cd96d9e3ad000001e08000038c635b93c40471a0000452e6b6909b7082917563057041201be5635000003e40c2e00e45ca000000097205701be000003e14ef221af078a00000000005113e06b7158c045de0000073500000a5c0ab2584a088e032a0000000002885da829e40010207f0bfe000069a80000043820ac3a1135ce000038d60d260000198d629a0f2c20ae32116a3100001fb70008773900003c0b00005db20000079c0c370000177e1f6e4186006a176b28db011f012c70ea44193ee135713fe700002aff3f45321e01ac2acf000035fc000000004188039462850bb10000000002cf0e2561ee1fa0043b005e2b83045004510066106832895448004a00001a560c3e367c5da9172e0af10400034a0000000001ce00001f8d00004b9602420000018e6c9d047f065a000008300a9677950b874b880000379403c5000008a80455105600ec0301000044fe176420b9074d29f80000000009b21245578607d1174927430000147300000189077703cb3111000013d700000000010000004bc0000016e010be0000045e3fbf000037bd10700000176314d30000176445c6418b0feb0000000020d435343ab458b56da500000bd023c10f8e4c7e01ba00000bac03746dad000017605640004f4c3103c61fda00003e2f021a0b2300001ea98ba45ca913ca0000000020590f9e036c0000042331a81faf0a8c044c000020ee03af02cb6b492096013b036d56a100005fde01ec067200bf13ea17207884000056aa8eea000003da175e00e62a0d35fe0fab000028fe005d01ec11fa3c34178931b907b80378000002fd00000773000038f5036c05a135e301f600004bb858816c0d005c00e54bb94c7a38506da92ac503de20740000000001246d8b000000000000000002fb205735cb0f99000013c80000000001a23ae0035d
  | 6, 10 => 0x2e33ac5099e6291000038186e55000041a436008bad000056c0000031d600004bb602d64d6e00000207000045cf3c15000001c804504c786d733ede5d4c01263d68089300f1000029902ad40116514f0fb656be01b12398179f2a54064b031a0000000059ff00d706213fe309ab100305a0000013f83c260000031d000002c200001f9000000000351c35c5565400002ed02f9a00000354465601d4000004e70fe003cf083600cc00000d2f2ede2b3605ae16df03d703700209000000000037178f6bcb000000005173020705970d20000003b40000000029cc0000001300001420000030503e3c000002066d92000070c220851fed0c8b044c0c3e38f216c40000043100003c3f0000000000006dba031d1c8500ff00b4080d28c8253200000000228682ae00003d43066a024e46bb0a596a402025395700000000000021ab000000002406079b01e9494a630a00000f985c94372d20fe219c40b60fba0232088145e000004afb026f0d110000018200006b5b6e996b831fc70975413c024a012100003aef2bad16c7251a453e16d835cc6bdf5cd001e5000062ae70e501b90000031150f73537208746f628d145cb037e946c043535cc05aa083156845c92113b0000000013cf6316098663c8041a29ca01e6358d01fa03ea001f428408ad14e3000001932a1700001fd0000001241eea0d2616f55aea000000620000030b40d55fe40000141e59c435cf6b7f372550186bdf03f000183213000013a3009f6be702013424729b177100000000000000004b6e4bad00075684298a00cf6b4e0734030f03e402f10581123d000007c100004050000016f70000000041af000000000000000036473fcb033b0c9b00086d8e5cac00001fd6032d1785023e00000bff35105c98032300002ae1042b569d065250f16a1300001efe377600b170c9005e6ead17890a8c56a616fe00000000350b632e00000cfc5dad07576b7902380ae75d691fe325b545d20a822a40018b009e00000000406b089a35c61f4458b702281c65000c00000000446c5d942af820ce355305850aae07311de80aa7000040ce222a000001d500005ca864e90702320c4b86409f000057b441b61cfc45fc6985419f40a82c564df103a02934299d19de321d00bd000035fc01c41fb600dd35680141239102c90737000000000af20211367810f45cbd0463084702ca6221577450c05d85306550cc058c1b0b01fc57f70000000017b8364c027703633e183c2900000000030b02460000071b29690c03023100000000253f1777043d70df70f3523e65081cf80000000a2c8928e75fca13d5011005382bdb5cd703c31b32000008351782000005a20c27000000ab05da0040014f69673edf38f60a6500001ff3023c0232001a2057070d3af5000000f62779037b41db0000000000003cdf
  | 6, 11 => 0x23100005cf3178d035800000000004400b1099e0095450700000cb401d2
  | 7, 0 => 0xd2e5d7800000001773075c30d8aac1f821e6439b801c05ca088051f800017645195510091b0e4e2e753f814f2160e000219104569892167c00000d80b8107cc6dcb2192f7e29480001ef2000028485098a87000013101f981c000a013840004bba00004b1801494f70c180000589845217e80000014013c004e2874b7d809f0e1e2cf0b728039bf8407d85e0010325a417683498ba508ba0b988ea04480c6a286435e04c5170e0b28b6f07180b442ec400001d10b4e000105a0000068a00000000140000002484d8000023922ee8346870d00000748794007817600bb353f80002d8d930c000147850cf8b780c7000026ea04e4b720fa41f4e4b3099605f417ec02e831c033d05984c00c2809320000047c000026d000131d000006b70e100000000069d17aa0000015837b140a0b884990448a11059203960000002e02582f414d2009202901ab8593013a000023400901744436c07d82d60000362448b8717115a5b386df830702702f803bb85b00638000004405a621c40da05dc8177004a105353605a6004a2cfc38b81c21a2ec80cf74834e05ca290458994d117204bf817811e303ea36e4870147cc99c08b02358133016024c82ce8896174816341620111006a16a411485b4142e032852b185429be0b905d682db22c82aac518814397341a6353192c30b8e07bb81d025b01e853a0c3309131bca034c020187014b8a81685b6c0606080c9808311ae0e2407310600a0329a21c2089a073d25e80b34125023e0b4f076c7c2031e061e0c0402b92d8185e16c0a7f8f0b18185bc47d5806f176d2e5402881040bca24bc0e4803a26a62cfc5dc94e11b382c842f194f008b20d10b730207546eda646d1872d04765b4c8f196fa05be34f00878a91176447c45dcaa050e0e82bc1fc11e729f051602f605962d9e02f194b8ba109dc246006602270e1c2e6817e8db8144804101360587164ae18422f803b0d3c2e3808f892d0e7e13bc96192f71c70169c5cd94ea015816300030d280b3082184c5cb8d0b740d94a7585970b42368452981e40b54079c7d701f450fa001360494ee0c107bb82f305000e245b0c0eb846b0b222bd01aa0b311c9ca1ac3a020a601100d2097496d60e442cc02c28468062e067cb7827cb23d53160b640f8905f1312c0fc047e00ca3024872834901061ca82d20a98047a53888e980f4ba0a2c5039785b917020b8c16ea7cf0662131049f082e05c20d9c5069746058c57ec09685bfbfe217d1918b6a805cc0b945820b13177853ecbc98f8f17545bec55d0b30003c070726c00ee090c169017509242da228480d2061900d00478348b2110106c80805d802e
  | 7, 1 => 0xb2a1c80b7a0107166016c05c985ab175e183401a000025e81a7001e81c200000000031c1fb0d500000b8016c80b10c68c00007360ee4000000011c50000169c16f000000001c5400016eba2d40dac8ff8000631e0be60f6844b2d8c30242ce818200ae4d608f100001b02000031781c80e6c223151b04db14ec000059210ccc9d400007cb8fb2976a01948e80200023602a80000b95d4a816f032135e6063e57e41b88728005228c8027b6880000168cbb510ec2ecc2894508cd130b86071ee90801800fc00001280728143053f002801a30b52298000a91c5010e011c3568582027a29d8a3580860222000009a8a0f04c21714045800017365334167859528960000081006e11262e280003187142c00008eb830a000007bc000073c259e1a6c000003902302cfc000010b0b580000024000008c92c941220237034a3ed8b7d800017300588b658a3925f8094434b90c607de0001591800028cc5b046db80110000047105500000b8c00c87df92fc258608a8b730000017c0000174811b06fa1a8408d96c900004310383000025a8479c9658000d80853bc5d5060c05ee0000055837a00481adc53fc31f299e2e100cf08b6058e432000011db125830a069f0bbe26b00002844079b0e0a01180438c3f0c4a0d380000000098e00000fe8dae1f920bb800009380996004086c944901d016ac5cf16d0566a07140002b20116400000598a3c177ee19594080000f6e2a7c22bcd15218a0dc88f8092d0b4e1668000076f061836348fe859d08b651489918081989400006ab804201300d8051eaa3623d84b20000034800002d006da8a3b171e0bd07d8813421ae11d85930d2306421320b7618746d56019400f0000037c1ed826c01f600000d205f208a808f235582d2000009b7425c68414eb000024f00000134067a0000170ab35062807fc2ea00000ca0040817e0705651e61d0096090e2b9c5140869810e0c5400f000000860e281c8427a96c50000244853f96ef970e16e8b670000000011a02d60000041228a01bb16cb144c5ba42cd0d2300005efc40d00000666179db4d12d814fe2bac55480210d7e28a781c811f1492614081f800041025b78167859200cc163c52102c7059836f5aee0719289c0c9800004590d102a00000000008a622685da880c6ba84b380074c78126e2ed060603022d96a8d80001843000016e0214094a17583e7409d16e20656240c5eb040001ce000019a81eb03a80d6409c945c059002880000a5e0bb62e78312800001620000000703802225bdc31c92c809c8282daf54b12650a11b4051044f634e1c705fc00002d8e000000010ec062e00002c68041
  | 7, 2 => 0xc6a00001738fb1013e02c00000c3d000013b4af692d1000013482f18b1004ba5be403917652de600005cb945701d802880fb032901940b4000003610b6018bc34b00a9007418a808f91e506920c0004c00bf3d8604b5c27832c160200002de81fa0b380000b6e0000000000f834c847ce0465e0808d16e503e0e1c0b7a02d500000c88000073c3d8800003be00000c3200000e2077a00000b2800012fd000000001810bb8024c000038a80000000111059a05a230ca000018a954f000004f40860b8e172e16b000f000000002f500000583013a000016b01200b30000048297730986295851002e321bcc6e41211322110e16302e912d200600c782e504770d0c286c01b10e22d985b6c19e00000d4c00007c58000000001dc19fe4ff0e444c6c000068925ee0230000022c060e1c70187061a289808a8b64b2af18084b748e7800005c800fc000431e0e7b0cfe18680000b240d509760b9c00003e5c0ef824c010217d0000072f02de0000174b684163847902c08b9a09a2113813900e8059e00f896a0fb305cc47a02d3cb8812e401ac00002f01b6e02bc09d0620298c16883bf80550b2e0da458700a42f6e0bb001885a22d98000017d06061b30163050783390b2b42a0b678618161ae1cc30985b01114000380381cc105000f81ac92f208ac3008000000000ea2eec0006c050000071458c00aa000000008f40b0d10421c900d4020b000000201b100001a480b380920713308802880498000bfc60379512321e11ca1cd80000e14058e3eb104a011100720cf450784f70b900bf060110e90000d728507893306040d778598da1007816b06d714d1001206640000000058c5bc086085aa163c2e94a73dd3700001c0449182e108ac047c01903ec0b681cad047800008ca178c17f96ea03961a40000071029cc04e00000baf17800088bcc0b8e0e021ab450d85ae0000240a6888358059e3e510428000000600e801616ec06f000c02d7858300001a74bab92c303fa2c4816e90d6008801146c694771f06000096b0bbc00005b4808e8a0b0b2e00005e7871808944b785ed80000d8803106d180000bfa0f559600000000019b4385000017721cc000006ba00d81c1c265000000000b1800003212dee02987a18000140e11a83890324126a1d480000aca000051cc587000003b2082017207401f582c901a900000b920b1435f072a05ca0b280e985b10000375005400f6058e0cbc00070271604024081fd4d000005b185130bb700002e8800001dd00000df45d2010c08f61cc66900ba22bf65b20015176b125fa90c89d80000120243805201882d97749400000840d565bdc099832e
  | 7, 3 => 0x98b6e00000e542c3c0000b100c60000031006a900000c18355160a000024a405986ad0112534d512858209d8000035486a814dc0df400003800d3a361b84100000e78000000013111bb800025c30ba800bc00000fe800006c424040e7a8410ed600001ab0000141017707e727cb1b1e000013780000e2807601608bb706e400500000000289a0d25425b5c30000015c00012d60118138c6d112ed2dce169c08c8001140a029c964515806061684392071b08d42a3800000000b4019607e90bdc0b3824645db80002bae1c4ca748b4c1f5c2f74a660a302be2000056c0ae62fc611e80004b40061608f0043068e000017200000926256211e438d000003a00c341ac800814ba0b6385c01e804fa00002f981f117225b8eff10f9d000000a76098b1d18700b4800002600b0600025c596ce164657ec87a000812721ecc39f0000176a07d8000003505b800008e40dbe173a1e80000007006f6000044f0bf11798000000035d50b3e0000116ea5508b20b0c1bb02eb00780bf430194e600017f441bf02de03683c042c38000059c163800003000b760f08bb164ff177428280f2807f1720000049681e0064a2ee4000099317a745a400005c809d457b030b800023dc477844382db05825bec02b14dc000047bcaf78355643247e0ae500001f2a2ef0035145404764374ca516cf000000a45da82e91b3c000008802e223ee5b2c5de009400000bf0000068d0398478030d14eb28840480a7800002bb609c4171891128b8620c2d60837000040680ea81c42ed41c5022c82e601f604346828da9026a1c580360000171e3e0414411ec05ce0b8018f800000001ce40908d3a0e72c6e019a14ca0c543e3c9688db62f3616a60f600a20c380b980210348111018f84818022971802883030a1770c22efc5d88e392986518000010fd162204dc384800023f840dc2ce0ba56bda08bc00001b405d40de8098073900000c947d72b040b7e090c38b96e005c808f42c90085180408405908ab200723664234035529562e540100f9e172211706db80001f3e02bc9748000289a0b14386869f0e52256d9140da203bc4b7c00000000000531c6a001150000023006596ec059a0000bb7858616601a0409d85d200084b3018d000c00bbc2648e387771f0e1c541a2008000000b8097a04240b162cc050b0dba05f6517404d800023ba5e6c34487ae16621cdc8ff000025f051640000015ba6c1af4b638000038bc288a2b82d2171a3ea4cbb27da21fe02a80530000032000002ce8224309656a2196802914480ba023e12c1088ed78c31b11d9025e061050e8bb202300085aed80001b7807ec87d8000
  | 7, 4 => 0x48c0000b6e830111c002f8024000017104b582eecd112de60750b67002f00000b1816785ac06e217448780000154c0cf40000d9905c004a400000f5049a36cc3980a820d3247a438c02572de80bc80000a7600c453f8314813400000bf0bcc0a9f0bbc00001970036062008ac2dd0115125603a07d28b112d940bdb2768adf07ea1684c7c8b29563e0da80005178302c1c6035c07330b0608b42d280ac09fc16bc537000006061aa008f27f9013e0814000006a25ac246013685b8165c000259005ea1b7807f48f3859a059600005c4036c0c2a1ccca7d069521ca11ac00000000000000008e80001b08000048c17bea2981cf00000dbd21d20c9c00880360bf9b0cc5950b330000282c07e00000388000269ff0b4012c2e19510858d294c1c50b68000004762890a74144f0e3847c0000186a05bc000023987b30d343ea8a72890c0c340db25888000176a0ff00e1866428900000000000001ce01e0000000001c20b840000000172c000038915f80f6c02b832f832107b804f01b01868
  | 8, 0 => 0x11611900000f00cb2e6950a40ad457009006f0126a0000111110074680200000a8b3d27601a04000600026f00000c0000000090000a903f01e1350000320320046a601c02e279b1d01b47725902400128825500013c00002800e00403a6b56a700000309c00c26eb2e00046900600000000902200400926b27900802011900e00303808402f0a000d01f0240b111600402a009691b3202a24802a029
  | 9, 0 => 0xb80249
  | _, _ => 0
def CVAt (s i : Nat) := fld (CVD s (i / 512)) (CVW s) (i % 512)
def CAt (s h : Nat) := probeIndex (CBAt s) (CVAt s) (CBM s) (CVM s) h
def cutHintAt (i : Nat) := fld (HintB (i / 128)) 41 (i % 128)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_187 roots_187 8 s ws hint
  | 1 => checkCutEntry dom_336 roots_336 5 s ws hint
  | 2 => checkCutEntry dom_442 roots_442 7 s ws hint
  | 3 => checkCutEntry dom_536 roots_536 5 s ws hint
  | 4 => checkCutEntry dom_595 roots_595 7 s ws hint
  | 5 => checkCutEntry dom_624 roots_624 4 s ws hint
  | 6 => checkCutEntry dom_653 roots_653 5 s ws hint
  | 7 => checkCutEntry dom_673 roots_673 6 s ws hint
  | 8 => checkCutEntry dom_682 roots_682 6 s ws hint
  | 9 => checkCutEntry dom_689 roots_689 8 s ws hint
  | 10 => checkCutEntry dom_696 roots_696 9 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let q := CAt s h
  decide (q ≠ 0) && ((q - 1) % 64 == h >>> 26) &&
    checkCutByIdx s ws (cutHintAt ((q - 1) / 64))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_697 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_187 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_336 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_442 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_536 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_595 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_624 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_653 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_673 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_682 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_689 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_696 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_697 goalM u ys) : RunD dom_697 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_697 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 10 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 49 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 49 0 = true)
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
private theorem z5_448 : ∀ i, 448 ≤ i → i < 460 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 448 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 460 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_64) (range_split z5_128 z5_192)) (range_split (range_split z5_256 z5_320) (range_split z5_384 z5_448)))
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
private theorem z6_1280 : ∀ i, 1280 ≤ i → i < 1344 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1344 : ∀ i, 1344 ≤ i → i < 1383 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 39 1344 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1383 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_64) (range_split z6_128 (range_split z6_192 z6_256))) (range_split (range_split z6_320 (range_split z6_384 z6_448)) (range_split z6_512 (range_split z6_576 z6_640)))) (range_split (range_split (range_split z6_704 z6_768) (range_split z6_832 (range_split z6_896 z6_960))) (range_split (range_split z6_1024 (range_split z6_1088 z6_1152)) (range_split z6_1216 (range_split z6_1280 z6_1344)))))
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
private theorem z7_320 : ∀ i, 320 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_448 : ∀ i, 448 ≤ i → i < 512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_512 : ∀ i, 512 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_640 : ∀ i, 640 ≤ i → i < 704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_704 : ∀ i, 704 ≤ i → i < 746 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 42 704 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 746 → Z 7 i = true := (range_split (range_split (range_split z7_0 (range_split z7_64 z7_128)) (range_split z7_192 (range_split z7_256 z7_320))) (range_split (range_split z7_384 (range_split z7_448 z7_512)) (range_split z7_576 (range_split z7_640 z7_704))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 80 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 64 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 80 → Z 8 i = true := (range_split z8_0 z8_64)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 4 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 4 0 = true)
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
def RootG (s : Nat) := ((roots_697.map (· &&& dom_697)).sublists.all
  (rootCheck dom_697 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_697 roots_697 goal_697 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_697

theorem low_697 : Lower dom_697 roots_697 goal_697 10 := S_697.noCircuit

def dom_698 : Nat := 0xffffffffffffffff
def goal_698 : Nat := 0xf3570357f3560256
def roots_698 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_698 : Lower dom_698 roots_698 goal_698 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffffffff00000000, 0, 32)] (by decide +kernel) (by decide +kernel) low_697

def target (x : Fin 6 → Bool) : Bool := (17534487350469853782 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [3, 0]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [10, 8]⟩, ⟨.not, [12]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [13, 11]⟩, ⟨.or, [15, 14]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_698.testBit r.val = true →
    roots_698.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_698.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_698, Avail mask256 roots_698 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_698 hfan 0 roots_698 roots_698 rfl hsup0
  set out := (execN C.gates roots_698).getD C.output 0
  have hout : out &&& dom_698 = goal_698 &&& dom_698 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_698.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_698 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_698 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_698).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_698)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_698).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_698 &&& mask256 = dom_698 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_698 = goal_698 &&& dom_698 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_698, hd63, hout]
  have hncT : ¬ IsConst dom_698 goal_698 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_698 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_698 roots_698 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_698, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_698 roots_698 0 roots_698 from rfl) hwsD
  have hL := low_698 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_128245__k11

theorem PEqualNP.Outside.V_meta_128245__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17534487350469853782 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17534487350469853782 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128245__k11.upper, PEqualNP.Outside.V_meta_128245__k11.lower⟩
