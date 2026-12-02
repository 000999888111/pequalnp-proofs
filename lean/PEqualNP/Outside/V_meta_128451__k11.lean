import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128451__k11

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

def dom_167 : Nat := 0x220022
def goal_167 : Nat := 0x20020
def roots_167 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_167
def pairsG : List (Nat × Nat) := [(1, 5), (1, 17), (21, 17), (21, 5)]
def r1sG : List Nat := [0x1, 0x1, 0x15, 0x15]
def r2sG : List Nat := [0x5, 0x11, 0x11, 0x5]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x151515050505, 0x151515111111]
def goalM : Nat := goal_167 &&& dom_167
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HBW : Nat → Nat
  | 2 => 2
  | 3 => 4
  | _ => 0
def HBM : Nat → Nat
  | 2 => 0
  | 3 => 0
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x2
  | 3, 0 => 0xc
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
  | 2, 0 => 0x72
  | 3, 0 => 0x1e
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42e282
  | 3, 0 => 0xe2e4c82
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8800020002008000800022
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x6969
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_167 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f0, 12)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_167 == dom_167) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_167 goalM u ys) : RunD dom_167 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_167 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_167.map (· &&& dom_167)).sublists.all
  (rootCheck dom_167 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_167 roots_167 goal_167 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_167

theorem low_167 : Lower dom_167 roots_167 goal_167 4 := S_167.noCircuit

def dom_183 : Nat := 0x2222
def goal_183 : Nat := 0x220
def roots_183 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_183
def pairsG : List (Nat × Nat) := [(1, 5), (1, 9), (13, 5), (13, 9)]
def r1sG : List Nat := [0x1, 0x1, 0xd, 0xd]
def r2sG : List Nat := [0x5, 0x9, 0x5, 0x9]
def mpG : Nat := 0xf
def pool6G : List Nat := [0xd0d0d050505, 0xd0d0d090909]
def goalM : Nat := goal_183 &&& dom_183
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HBW : Nat → Nat
  | 2 => 3
  | 3 => 4
  | _ => 0
def HBM : Nat → Nat
  | 2 => 0
  | 3 => 0
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x6
  | 3, 0 => 0xe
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
  | 2, 0 => 0xd2
  | 3, 0 => 0xe4
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe2d242
  | 3, 0 => 0xe234b93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x88020200808022
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xa5a5
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 14 (i % 128)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_183 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f0, 4)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_183 == dom_183) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_183 goalM u ys) : RunD dom_183 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_183 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_183.map (· &&& dom_183)).sublists.all
  (rootCheck dom_183 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_183 roots_183 goal_183 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_183

theorem low_183 : Lower dom_183 roots_183 goal_183 4 := S_183.noCircuit

def dom_192 : Nat := 0x22222222
def goal_192 : Nat := 0x2020220
def roots_192 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_192 : Lower dom_192 roots_192 goal_192 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22002200, 1, 9)] (by decide +kernel) (by decide +kernel) low_167

def dom_234 : Nat := 0xa000a
def goal_234 : Nat := 0x20008
def roots_234 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000]
namespace S_234
def pairsG : List (Nat × Nat) := [(1, 3), (1, 17), (19, 17), (19, 3)]
def r1sG : List Nat := [0x1, 0x1, 0x13, 0x13]
def r2sG : List Nat := [0x3, 0x11, 0x11, 0x3]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x131313030303, 0x131313111111]
def goalM : Nat := goal_234 &&& dom_234
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HBW : Nat → Nat
  | 2 => 2
  | 3 => 5
  | _ => 0
def HBM : Nat → Nat
  | 2 => 0
  | 3 => 0
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x2
  | 3, 0 => 0x16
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
  | 3, 0 => 0xe1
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
  | 0 => 0xa000080008200020000a
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x6969
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 20 (i % 128)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_234 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc, 14)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_234 == dom_234) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_234 goalM u ys) : RunD dom_234 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_234 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_234.map (· &&& dom_234)).sublists.all
  (rootCheck dom_234 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_234 roots_234 goal_234 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_234

theorem low_234 : Lower dom_234 roots_234 goal_234 4 := S_234.noCircuit

def dom_246 : Nat := 0xa0a0a0a
def goal_246 : Nat := 0xa020a08
def roots_246 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_246 : Lower dom_246 roots_246 goal_246 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a00, 1, 9)] (by decide +kernel) (by decide +kernel) low_234

def dom_266 : Nat := 0xa0a0a0a0
def goal_266 : Nat := 0x800080a0
def roots_266 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_266
def pairsG : List (Nat × Nat) := [(23, 31), (29, 31), (13, 15), (23, 7), (13, 5), (21, 5), (21, 31), (13, 31), (21, 7), (13, 7), (23, 15), (29, 15), (29, 5), (23, 5), (21, 15), (29, 7)]
def r1sG : List Nat := [0x17, 0x1d, 0xd, 0x17, 0xd, 0x15, 0x15, 0xd, 0x15, 0xd, 0x17, 0x1d, 0x1d, 0x17, 0x15, 0x1d]
def r2sG : List Nat := [0x1f, 0x1f, 0xf, 0x7, 0x5, 0x5, 0x1f, 0x1f, 0x7, 0x7, 0xf, 0xf, 0x5, 0x5, 0xf, 0x7]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xd0d0d050505, 0x151515050505, 0x171717050505]
def goalM : Nat := goal_266 &&& dom_266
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
  | 3, 0 => 0x24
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
  | 0 => 0xa0a00000a000a0008080808020202020
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfd6b9a962409dbf6
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xc34cc7cfcf3030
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_266 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_266 goalM u ys) : RunD dom_266 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_266 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_266.map (· &&& dom_266)).sublists.all
  (rootCheck dom_266 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_266 roots_266 goal_266 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_266

theorem low_266 : Lower dom_266 roots_266 goal_266 4 := S_266.noCircuit

def dom_279 : Nat := 0xaa00aa
def goal_279 : Nat := 0x200a8
def roots_279 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_279 : Lower dom_279 roots_279 goal_279 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x880088, 1, 3)] (by decide +kernel) (by decide +kernel) low_167

def dom_296 : Nat := 0xaaaa
def goal_296 : Nat := 0x8aa8
def roots_296 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_296 : Lower dom_296 roots_296 goal_296 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8888, 1, 3)] (by decide +kernel) (by decide +kernel) low_183

def dom_302 : Nat := 0xaaaa0000
def goal_302 : Nat := 0x8a020000
def roots_302 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_302
def pairsG : List (Nat × Nat) := [(23, 31), (19, 27), (29, 31), (29, 25), (21, 17), (19, 17), (21, 31), (19, 31), (21, 25), (29, 27), (23, 27), (19, 25), (23, 17), (29, 17), (21, 27), (23, 25)]
def r1sG : List Nat := [0x17, 0x13, 0x1d, 0x1d, 0x15, 0x13, 0x15, 0x13, 0x15, 0x1d, 0x17, 0x13, 0x17, 0x1d, 0x15, 0x17]
def r2sG : List Nat := [0x1f, 0x1b, 0x1f, 0x19, 0x11, 0x11, 0x1f, 0x1f, 0x19, 0x1b, 0x1b, 0x19, 0x11, 0x11, 0x1b, 0x19]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x131313111111, 0x151515111111, 0x171717111111]
def goalM : Nat := goal_302 &&& dom_302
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
  | 0 => 0x220cf75d9ca3635c
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcfcf00c546c7b938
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_302 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_302 goalM u ys) : RunD dom_302 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_302 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_302.map (· &&& dom_302)).sublists.all
  (rootCheck dom_302 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_302 roots_302 goal_302 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_302

theorem low_302 : Lower dom_302 roots_302 goal_302 4 := S_302.noCircuit

def dom_304 : Nat := 0xaaaaaaaa
def goal_304 : Nat := 0x8a028aa8
def roots_304 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_304 : Lower dom_304 roots_304 goal_304 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88888888, 1, 3)] (by decide +kernel) (by decide +kernel) low_192

def dom_305 : Nat := 0xaaaaaaaa
def goal_305 : Nat := 0x8a028aa8
def roots_305 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_305
def pairsG : List (Nat × Nat) := [(1, 5), (1, 9), (23, 31), (19, 27), (29, 31), (1, 3), (13, 15), (1, 17), (29, 25), (21, 17), (23, 7), (19, 17), (13, 5), (13, 9), (21, 5), (19, 3), (1, 11), (21, 31), (13, 31), (1, 25), (1, 7), (19, 31), (13, 25), (21, 7), (21, 25), (13, 7), (19, 11), (29, 27), (23, 15), (19, 7), (23, 27), (29, 15), (19, 25), (13, 11), (23, 17), (29, 17), (23, 3), (29, 9), (29, 5), (23, 5), (1, 27), (1, 15), (19, 15), (21, 27), (13, 27), (21, 15), (29, 7), (21, 3), (13, 3), (19, 9), (19, 5), (23, 25), (13, 17), (21, 9), (23, 11), (29, 11), (1, 31), (21, 11), (29, 3), (23, 9)]
def r1sG : List Nat := [0x1, 0x1, 0x17, 0x13, 0x1d, 0x1, 0xd, 0x1, 0x1d, 0x15, 0x17, 0x13, 0xd, 0xd, 0x15, 0x13, 0x1, 0x15, 0xd, 0x1, 0x1, 0x13, 0xd, 0x15, 0x15, 0xd, 0x13, 0x1d, 0x17, 0x13, 0x17, 0x1d, 0x13, 0xd, 0x17, 0x1d, 0x17, 0x1d, 0x1d, 0x17, 0x1, 0x1, 0x13, 0x15, 0xd, 0x15, 0x1d, 0x15, 0xd, 0x13, 0x13, 0x17, 0xd, 0x15, 0x17, 0x1d, 0x1, 0x15, 0x1d, 0x17]
def r2sG : List Nat := [0x5, 0x9, 0x1f, 0x1b, 0x1f, 0x3, 0xf, 0x11, 0x19, 0x11, 0x7, 0x11, 0x5, 0x9, 0x5, 0x3, 0xb, 0x1f, 0x1f, 0x19, 0x7, 0x1f, 0x19, 0x7, 0x19, 0x7, 0xb, 0x1b, 0xf, 0x7, 0x1b, 0xf, 0x19, 0xb, 0x11, 0x11, 0x3, 0x9, 0x5, 0x5, 0x1b, 0xf, 0xf, 0x1b, 0x1b, 0xf, 0x7, 0x3, 0x3, 0x9, 0x5, 0x19, 0x11, 0x9, 0xb, 0xb, 0x1f, 0xb, 0x3, 0x9]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x131313030303, 0x171717030303, 0xd0d0d050505]
def goalM : Nat := goal_305 &&& dom_305
def NN : Nat → Nat
  | 2 => 2
  | 3 => 9
  | 4 => 84
  | 5 => 187
  | 6 => 49
  | 7 => 3
  | _ => 0
def HBW : Nat → Nat
  | 2 => 2
  | 3 => 4
  | 4 => 7
  | 5 => 8
  | 6 => 6
  | 7 => 3
  | _ => 0
def HBM : Nat → Nat
  | 2 => 0
  | 3 => 3
  | 4 => 31
  | 5 => 63
  | 6 => 15
  | 7 => 0
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x2
  | 3, 0 => 0x8422
  | 4, 0 => 0x3a78a880024506cc49f040e1830420086051881d10500080c1410314
  | 5, 0 => 0x387a0612124200169e0e0444200a22301802542f1a2910080c0c080400042723060e121021101f361b161306060202040211020206061004060212040d060804
  | 6, 0 => 0x8b07001861ca0828003960a8
  | 7, 0 => 0x6
  | _, _ => 0
def HBAt (s i : Nat) := fld (HBD s (i / 512)) (HBW s) (i % 512)
def HVW : Nat → Nat
  | 2 => 2
  | 3 => 4
  | 4 => 7
  | 5 => 8
  | 6 => 6
  | 7 => 2
  | _ => 0
def HVM : Nat → Nat
  | 2 => 2
  | 3 => 10
  | 4 => 98
  | 5 => 218
  | 6 => 57
  | 7 => 3
  | _ => 0
def HVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x9
  | 3, 0 => 0x10065978243
  | 4, 0 => 0x12e43e1c4042d005e8039a32738443e206767c04c013c005226df8aa2d8d1d414e4c782100348c5804200aa90d00021b700a13025e6522c38d588002543ba728c00000014c526c193c16baa123095e8981293ab3c84a33
  | 5, 0 => 0xea3450907265e823a9d8155001d00ad2338323399a74d3778899cbb0da40010546542069619ae475067486b70904f746eac7d008c6600218b000000af5b005c1200000097b5b0a6b800a87fa1005873290b7c91b7436c76a56a2488567e008e000046138f1504256100519539002a645357938300803d8aa99f28691f5a0000b20016850ab1b6003002791e9e2e756318004b019b87595f1a057b608d000094715d40176d7a520000033b98724c342d1c623f4400418635312b00a22208684e84002c9236ab3c4a0f49140cb4119ab93e2f20ba27b3aa1ba06f77
  | 6, 0 => 0x71700055864668022ea0051e36400558f02606b26045200aa8b0218edc621136c0a4741fbcc9673ac7700c2
  | 7, 0 => 0xc9
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 2 => 18
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 39
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x34388e002
  | 3, 0 => 0xa8e073323801807c709f1c1c6bd59235e4861be5070c90c126f9a9c3
  | 4, 0 => 0x7ca941746a6088d46ab951245464707474a94184304468746ab4c1147c6c90d4364868c46abc90d400d551c35484c02454a0d8047ca8c0e478a941845684c1345ead41b45e84c0c46a4868946a6c70d47c6088d4304468c456a941847ca12184426060945684c0d43048687400f8c8e36aa8e0e44260687470a8c1145484c044546c880456a8d9245ea0d8c45474c0746aa941447c6090d46abd4924304868c454a0c00454a0c0c47ca131944260680456a8c1146a6070d46a84c0a4506c6874546088747ca8e9845684c004546c9004546c90c46aa941646aa941c45ea890747cb0c1246aa890947ca8c11454608804546088c456a8c1247cb10984546c70747cf541947cbd51247ca0c8e436446874506068747ca8d8e47cd4c8e46aa9417454609004546090c46acd41946a74c0d45484c0047ca0c0d4426c6094506068c4364868745ead0984546070746ca8c114
  | 5, 0 => 0xf9caa4261592a42603abe6a84c0d500d55191c80109b1a1d1aa130446ab5426068c56a6cc111aa01a9822351521301c2ab96a84d8d56aa92a130ad5518221d5aaa30447ab55484c0357cbd52130ad552130215aaa426cb2be54a109b56a84c0d16aa90980e0d403e54a0da3a6aa9098576d551822aa9098261d5f35546c92b86aa909856aa942630af992a426157aa506c3ab55460a9156aa949b24ad551824355aaa507cc2b55484c1456aa941b12ad55284c655aaa4484c2be6aa8c11500a8d910e8d509f30355aa130486aaa426068756a84d8d12a01a9824351aaa52608ab55aa9098554a10980ead55284a6d402a50603a396aa8d9157cbd52836ad5518241d403542606a2a4278c075426cc0d0ea010981a1d1db5546092b55484d97500d56a1308a90980e1940355474c2007ca8d9146abd51b22ad562a30495cb542606abb6aa909856ab952130ad552130595daa42603abe54a109857ed552130a01f2a50611aac5484c2bd6aa941857cd551824a0151b241d1aaa506072b554a4c1257c84d981aa01f213035109b303462b55e84c0d50084c0d188d592a506160355484c2b55084d8d57cd552130ad552130015ab45484c2bd6aa9419500d541b1a801aaa30451f2a426cbab554a0c8e57ca90980eaa9098221d5ab242606aaa3660887500a8c110e8d50981a255aaa4e84c2be76a9098574a909b30a01d2a4261003e546c92355484c0157ca90982aa01c2a42611cb554608a806abd51247ef952130ad58aa42615fb554a0dabb6a84d8d56aa8c1120a0152136011aaa4684c2b55484c1756ed551824b01f2a42615f2a426002be5484c1155ea909b0eaf951b30455aaf506c6a806aa8d8e400f9518228d57aa30455f3554a0dab5546088e57ca90a030addaaa42615aaa426c4ab554a0c0d564a909b0eaad5213661552130483ab564a8c11500ad52130801518241d003536446a355ea509856aa941e30ad54213035402a42603a006aa0c0d47ca90982ead57aa36395aaa50603ab5546099157ca909f30ad551b24355f2a426092b95484c07500f9518248edaaa50615aa130343ab55484d94576d50981aaa909b3001403e5484c22a426cc0c500a9098008f9aaa36455ab2546092805484c0c47ad552130a01a9b24351aa130546ab55484c0e56aa8c111aabd521301d5aaf5090dab55ea541b500d55181c8d582a42615528426c3abe6aa9418500a941b0e8d592a42615ab454a0c2b554a0c1156aa8d920ead552848615aaa52a0c2b55484c095
  | 6, 0 => 0x3b6aa909b500d5521304d40355ea941b500f9aaa426d40006aa8d9146aa909b303580355484c0d500d5528426140006aa941846aa909e366180355484f18500d509b303540006a84c0d46aa909b301d80355484c07576d55213661803b6aa909850001aaa364900355484c1550001aaa426d1f355484d98600f9aaa42615aaa426cc1160001521361d00355484c11500d551b304540006aa8c1146aa94a13661803554a5098500e5aaa426d40007ca909b400d57aa426d403564a909b56aa909f366180355484f98500d5521304940006aa8c1240001aaa4261002a426cc0750001521301d00396aa9098500f9521366140007ca9098400d57aa4261403554a109b50001aaa506d1ab25484d98600d592a426140006a84d8d4
  | 7, 0 => 0x1aaa426d1aaa426cc2806aa90984
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaaaaaaa0aaaaaa88aaaaaa00aaaaa8a8aaaaa800aaaaa0a0aaaaa000aaaa8888aaaa2200aaaa2020aaaa0a00aaaa0000aaa8aaa8aaa8aa00aaa0aaa0aaa0aa00aaa0a0a0aa88aa88aa888888aa22aa00aa20aa20aa00aaaaaa00aa00aa000000a8a8a8a8a8a88888a8a80000a888a888a800a800a2a2a0a0a2a0a2a0a0a0a0a0a0a0a000a0a00000a000a0008a8a8a8a8a028a0288888888880088aa88008800222222222222220022222020222200002220222022002200202020200a0a0a0a0a0a00000a000a000202020200aa00aa00aa000000a000a0008800aa00220022000a000a0000aaaa0000aa000000a0a0000088aa0000222200000aaa00000a0a000000aa
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xefffcffffe6ff5cefffcffffe6ff5cefffcffffe6ff5cefffcffffe6ff5cefffcffffe6ff5cefffcffffe6ff5cefffcffffe6ff5ceeeecfdfda2cf1cefffcffffe6ff5cefffcffffe6ff5ceeeecfdfda2cf1ceeeecfdfda2cf1cefffcffffe6ff5cefffcffffe6ff5cef9f8fedbc67754ef9f8fedbc67754ef9f8fedbc67754cdf54fffe64bd5ccce44fdfc208d1c6b1f86a8bc673506b1f86a8bc67350591536a8a5d31f3491506a8a443150480406888000110efffcffffe6ff5ceeeecfdfda2cf1ceeeecfdfda2cf1ccdf54fffe64bd5c491506a8a443150ef9f8fedbc67754ef9f8fedbc67754ef9f8fedbc67754ef9f8fedbc67754ee8e8fcd9824714491506a8a44315094e079574398caf1000300001900a384e049574208c0c1000300001900a30000000000000007b1fb6a8bdf73f36b1f86a8bc673506b1f86a8bc673506a0e868898243106b1f86a8bc67350491506a8a4431506b1f86a8bc673501060701243988ab0060401242088080000000000000001000300001900a3b6eaf9575bbceafa6eac9575a2ce0ca68a8945182460494e079574398caf320ab00019b42a31060701243988ab1111302025d30e30111002024430400111002024430401000300001900a31111302025d30e31000300001900a31000300001900a31000300001900a3
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xbfe7fefffff7fdfffbff3fffffaffebfa3f2fdd6f2bde7ddffdfffffdffd3d83f0fdd6f0bdc11c7fcdfbfe5fdd1183f0dd96e0bdc7d9ff1fffff8ffc93a192d496e2b9e11c19cd496e5b9dbfa192f4d6f2b9e118190d496e0b9cfeffff3fffff57fbea3f23dd6f215ebee7fe3ffff755fbea3f23dd6f215e10c7fc1fbfe555dfebff33ffffa57e7c9ff13ffff857cbfa3f2fdd6f2bdebee3fe3dd6f715ffeffff3fffff57fbea3f23dd6f215e1081901496e011c7c5ffd2feb7d47d7c1ff12feb7847c10019004826001c7c1ff12feb7847c3c03f02dc27005c11c66cdb3fe5fd592e66e1b3fe755710466c0b2b65455100260090260054100000000260014100260090260054ffbff3fffffaffebfa3f2fdd6f2bde7c1ff12feb7847c7c5ffd2feb7d47d3c03f02dc27005c83e00ed01487b8383a002d01482b8201c00cd01485b81018000d01480b8082e00e10148710382a00210148210200400c000005001efb993f4d49abaa018190d49480b88aea19234d49210a83a002d01482b82415c0dc2290dea1010000c00000a8000440c022905401405c0d02290d42101400cc00005a81411801c00008aa0ee7e6f2b691f463ae226229401204200466c0b29054416c5e6d2b691d46182600e000007003ee7c0f22691f423ee380320401a022405c0d02290d421
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x3849200e01480d40a203212480008d1060124404049100003841800a106002841000a103002840400a1000024410006106001841000610300184040061000014418005104001440c0051010008418002104000840c00210100084000000060000014000004000000c0000020000004000000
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
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 65 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 1 64 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 65 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 65 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 65 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 65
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
  | 3 => 7
  | 4 => 8
  | 5 => 9
  | 6 => 6
  | _ => 0
def CBM : Nat → Nat
  | 2 => 0
  | 3 => 3
  | 4 => 63
  | 5 => 127
  | 6 => 15
  | _ => 0
def CBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x1
  | 3, 0 => 0xd58b0a
  | 4, 0 => 0xa5d041c00160286063a18104a554d4b18040c0814520e0447040804020e290a020402141e1d060219160e020c02160a170e020a0a11000a0702020204162602
  | 5, 0 => 0x56888082a781101c5c38294002c020100030100401c1c170a94614080120c0a509fca07708029240436018287534828be060202800570c0105822020882c0a2895080080c0c03c06011340c0e0e06820220c018040c010286441010402818100186e04050100c31010007c0206008101c0e8080c000b04018020300814020004000020104040140400c0410050084c14
  | 6, 0 => 0x100002a18a9231f0d8192082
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
  | 3 => 17
  | 4 => 189
  | 5 => 467
  | 6 => 42
  | _ => 0
def CVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x720
  | 3, 0 => 0x307d482a86e35d0007017ef88170271c7d27d789c857716
  | 4, 0 => 0x70b33700072206f00f0267cf38577c0007070008ab58e00042137801259071b3787987011ff3c321c00076924542e8a972276c7fa29171d40e00007471f1e435600000061805200071272671d0066e155527a0000262302630007060111e71a30007cd5342d00137fc0d848763f82b00063673902970506122d1fc00072a72b70f6810e300026345a4178bc73800007372e5827352850000fd42f0332705a50000000005c53563520008755f272e70900026a0000007405ab22029285d7392661e243159288040425846571c0000002a877237432b27903067134b1cf42f2893444f645129e70172b6250f60293627408be5fb73d3311d625021a70200871c73748602c5af71d40471f1c372d60a1e12630f60017327021d8028
  | 5, 0 => 0x8a43d9168b70d6000fe8740340e50e00003a7747181fbe6350f54313980340002101c3190f0002660c7808f555c040192a1e7d95c11a10254040000ffe560141a0008020abae83e00cab0e50000560039783d44a751228051308ec06aab39d6e6070260000440d40fe4cd50000720001a818000e0a9f86c059042000039e118c0ba4f34a1d7ca4000070dc93a1c8f307211c22b6d1840003741d0000c4002844d3c6806832000000001dd92e0001823b02490400073002030468f6e4883c1e22eb5e3480a0183d9030310000001609c80005a0000887252773c8e5ab014000000000009cc080030770f01d0f6000aa40001b00093395000c000000037e14fcbc022c00002d03f0300013386114e47f05c02aa5e320c80037de5600000067e056f8000000268a8000003be03a22a418580003e0000008624203a55a0305784e0000881003b27007122aac0000010305505a8bd39c0e1c21543d82d05808018845e0887c4a8000680000070200040f2ddb84281fc637044d002f058005600241d03938211fb39ca0d80a80002007c4f80a1740611300002118297cee82705a00111288464a5c0072619bcb8080f282ea7c2726022e20032b9e832000018000681f03180000086f83a5547c2d7bbb8ab7d63c690000643a537a1bb18048000722f2d50a9a6a06813217034ed56bec131c44210813018136db83c12f0004f92900e082338ffa64e0cac479e042800a52b09707007142db81b04941ea12007c451ff39347605559fbb35c89194ca3869800fc213e09cdcf026034d9ad77098564d0100261940e6c5c0a41c962170b524253398818eb88978b8b82dd648b52640181cd3d445c780fc3a170e6a87c9e01344162cb501e4d61239e0fc436d3ed5a600df794168f2
  | 6, 0 => 0xb07200133cc00001d4f8003b08000cec61d000063166800280d210c4182d0305076311702c1c3a338e836300dce4e83f
  | 7, 0 => 0x0
  | _, _ => 0
def CVAt (s i : Nat) := fld (CVD s (i / 512)) (CVW s) (i % 512)
def CAt (s h : Nat) := probeIndex (CBAt s) (CVAt s) (CBM s) (CVM s) h
def cutHintAt (i : Nat) := fld (HintB (i / 128)) 26 (i % 128)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_192 roots_192 5 s ws hint
  | 1 => checkCutEntry dom_246 roots_246 5 s ws hint
  | 2 => checkCutEntry dom_266 roots_266 4 s ws hint
  | 3 => checkCutEntry dom_279 roots_279 5 s ws hint
  | 4 => checkCutEntry dom_296 roots_296 5 s ws hint
  | 5 => checkCutEntry dom_302 roots_302 4 s ws hint
  | 6 => checkCutEntry dom_304 roots_304 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let q := CAt s h
  decide (q ≠ 0) && ((q - 1) % 64 == h >>> 26) &&
    checkCutByIdx s ws (cutHintAt ((q - 1) / 64))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_305 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_192 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_246 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_266 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_279 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_296 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_302 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_304 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_305 goalM u ys) : RunD dom_305 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_305 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_64 : ∀ i, 64 ≤ i → i < 84 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 20 64 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 84 → Z 4 i = true := (range_split z4_0 z4_64)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 64 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 187 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 59 128 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 187 → Z 5 i = true := (range_split z5_0 (range_split z5_64 z5_128))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 49 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 49 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 3 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 0 = true)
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
def RootG (s : Nat) := ((roots_305.map (· &&& dom_305)).sublists.all
  (rootCheck dom_305 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_305 roots_305 goal_305 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_305

theorem low_305 : Lower dom_305 roots_305 goal_305 8 := S_305.noCircuit

def dom_362 : Nat := 0x330033
def goal_362 : Nat := 0x20030
def roots_362 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_362 : Lower dom_362 roots_362 goal_362 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x220022, 16, 17)] (by decide +kernel) (by decide +kernel) low_167

def dom_381 : Nat := 0x3333
def goal_381 : Nat := 0x230
def roots_381 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_381 : Lower dom_381 roots_381 goal_381 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2222, 8, 9)] (by decide +kernel) (by decide +kernel) low_183

def dom_389 : Nat := 0x33333333
def goal_389 : Nat := 0x2020230
def roots_389 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_389 : Lower dom_389 roots_389 goal_389 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22222222, 8, 9)] (by decide +kernel) (by decide +kernel) low_192

def dom_430 : Nat := 0xc0c0c0c0
def goal_430 : Nat := 0x800080c0
def roots_430 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_430
def pairsG : List (Nat × Nat) := [(23, 31), (30, 31), (14, 15), (23, 7), (14, 6), (22, 6), (22, 31), (14, 31), (22, 7), (14, 7), (23, 15), (30, 15), (23, 6), (30, 6), (22, 15), (30, 7)]
def r1sG : List Nat := [0x17, 0x1e, 0xe, 0x17, 0xe, 0x16, 0x16, 0xe, 0x16, 0xe, 0x17, 0x1e, 0x17, 0x1e, 0x16, 0x1e]
def r2sG : List Nat := [0x1f, 0x1f, 0xf, 0x7, 0x6, 0x6, 0x1f, 0x1f, 0x7, 0x7, 0xf, 0xf, 0x6, 0x6, 0xf, 0x7]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xe0e0e060606, 0x161616060606, 0x171717060606]
def goalM : Nat := goal_430 &&& dom_430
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
  | 0 => 0xfd6baa961409ebf6
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xc34cc7cfcf3030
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_430 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_430 goalM u ys) : RunD dom_430 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_430 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_430.map (· &&& dom_430)).sublists.all
  (rootCheck dom_430 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_430 roots_430 goal_430 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_430

theorem low_430 : Lower dom_430 roots_430 goal_430 4 := S_430.noCircuit

def dom_453 : Nat := 0xcccccccc
def goal_453 : Nat := 0x880088c8
def roots_453 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_453 : Lower dom_453 roots_453 goal_453 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0, 2, 6)] (by decide +kernel) (by decide +kernel) low_430

def dom_454 : Nat := 0xcccccccc
def goal_454 : Nat := 0x880088c8
def roots_454 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_454
def pairsG : List (Nat × Nat) := [(26, 27), (23, 31), (10, 11), (30, 31), (19, 27), (2, 6), (2, 3), (14, 15), (23, 7), (14, 6), (19, 3), (22, 6), (18, 27), (10, 27), (2, 11), (22, 31), (14, 31), (10, 15), (19, 31), (2, 7), (26, 31), (22, 7), (14, 7), (19, 11), (26, 11), (10, 6), (18, 6), (18, 3), (10, 3), (23, 15), (30, 27), (14, 11), (19, 7), (23, 27), (30, 15), (23, 3), (23, 6), (30, 6), (2, 27), (2, 15), (18, 31), (10, 31), (19, 15), (18, 11), (26, 15), (18, 7), (22, 27), (14, 27), (10, 7), (22, 15), (22, 3), (14, 3), (19, 6), (30, 7), (26, 6), (26, 3), (23, 11), (30, 11), (2, 31), (18, 15), (26, 7), (22, 11), (30, 3)]
def r1sG : List Nat := [0x1a, 0x17, 0xa, 0x1e, 0x13, 0x2, 0x2, 0xe, 0x17, 0xe, 0x13, 0x16, 0x12, 0xa, 0x2, 0x16, 0xe, 0xa, 0x13, 0x2, 0x1a, 0x16, 0xe, 0x13, 0x1a, 0xa, 0x12, 0x12, 0xa, 0x17, 0x1e, 0xe, 0x13, 0x17, 0x1e, 0x17, 0x17, 0x1e, 0x2, 0x2, 0x12, 0xa, 0x13, 0x12, 0x1a, 0x12, 0x16, 0xe, 0xa, 0x16, 0x16, 0xe, 0x13, 0x1e, 0x1a, 0x1a, 0x17, 0x1e, 0x2, 0x12, 0x1a, 0x16, 0x1e]
def r2sG : List Nat := [0x1b, 0x1f, 0xb, 0x1f, 0x1b, 0x6, 0x3, 0xf, 0x7, 0x6, 0x3, 0x6, 0x1b, 0x1b, 0xb, 0x1f, 0x1f, 0xf, 0x1f, 0x7, 0x1f, 0x7, 0x7, 0xb, 0xb, 0x6, 0x6, 0x3, 0x3, 0xf, 0x1b, 0xb, 0x7, 0x1b, 0xf, 0x3, 0x6, 0x6, 0x1b, 0xf, 0x1f, 0x1f, 0xf, 0xb, 0xf, 0x7, 0x1b, 0x1b, 0x7, 0xf, 0x3, 0x3, 0x6, 0x7, 0x6, 0x3, 0xb, 0xb, 0x1f, 0xf, 0x7, 0xb, 0x3]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x131313030303, 0x171717030303, 0xe0e0e060606]
def goalM : Nat := goal_454 &&& dom_454
def NN : Nat → Nat
  | 3 => 1
  | 4 => 13
  | 5 => 3
  | _ => 0
def HBW : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 3
  | _ => 0
def HBM : Nat → Nat
  | 3 => 0
  | 4 => 3
  | 5 => 0
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x1
  | 4, 0 => 0xe621
  | 5, 0 => 0x6
  | _, _ => 0
def HBAt (s i : Nat) := fld (HBD s (i / 512)) (HBW s) (i % 512)
def HVW : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 2
  | _ => 0
def HVM : Nat → Nat
  | 3 => 1
  | 4 => 15
  | 5 => 3
  | _ => 0
def HVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x1
  | 4, 0 => 0x91230c6085b0ad47
  | 5, 0 => 0x4b
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 3 => 20
  | 4 => 20
  | 5 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x97604
  | 4, 0 => 0xd9764b9544ba954b9644b7524cb954b76249751497614b9754b9534b9854d9754
  | 5, 0 => 0xb976550b97540b9764
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcccccc00ccccc0c0cccc0000ccc0ccc0cc00cc00c8c8c8c8c0c0c0c08888888844444444404040400c0c0c0c00cc00cc0000cccc000000cc
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x3dffff9ffffbdfcffbfefd3fedf59f9bf7ecfa7edb693a37cfbf48fbcdceae3e974c91269a99146e33ec43fe0e58f9ac65d807dc0c317140440106c8210144bf77fdf26fbdfd76e22ec024c0618a8839a27f823f3ce8eab459b76cb2b375c8204c1604925b172040000c000084060
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x17816fe370cbf84f9c73f7f7667fbbbb08018684802b6036fdcfffdf9fffeefd7816fe370cbf84fffffffffffffffff38e66f6a4cff1755febfff3fe7ffd77c0280018030005100050003006000a20c7199095b300e8ab43f480e479a03d83dff9e5edff527f250fd20391e680f60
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
private theorem wireChecked : ∀ i, 0 ≤ i → i < 14 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 14 0 = true)
def wireS (i : Nat) := if i < 14 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 14 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 14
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
  | 4 => 3
  | _ => 0
def CBM : Nat → Nat
  | 4 => 1
  | _ => 0
def CBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x0
  | 4, 0 => 0xc
  | 5, 0 => 0x0
  | _, _ => 0
def CBAt (s i : Nat) := fld (CBD s (i / 512)) (CBW s) (i % 512)
def CVW : Nat → Nat
  | 4 => 7
  | _ => 0
def CVM : Nat → Nat
  | 4 => 5
  | _ => 0
def CVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x0
  | 4, 0 => 0x41f5c000c9
  | 5, 0 => 0x0
  | _, _ => 0
def CVAt (s i : Nat) := fld (CVD s (i / 512)) (CVW s) (i % 512)
def CAt (s h : Nat) := probeIndex (CBAt s) (CVAt s) (CBM s) (CVM s) h
def cutHintAt (i : Nat) := fld (HintB (i / 128)) 1 (i % 128)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_430 roots_430 4 s ws hint
  | 1 => checkCutEntry dom_453 roots_453 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let q := CAt s h
  decide (q ≠ 0) && ((q - 1) % 64 == h >>> 26) &&
    checkCutByIdx s ws (cutHintAt ((q - 1) / 64))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_454 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_430 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_453 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_454 goalM u ys) : RunD dom_454 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_454 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 13 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_454.map (· &&& dom_454)).sublists.all
  (rootCheck dom_454 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_454 roots_454 goal_454 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_454

theorem low_454 : Lower dom_454 roots_454 goal_454 6 := S_454.noCircuit

def dom_472 : Nat := 0xf000f
def goal_472 : Nat := 0x20008
def roots_472 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000]
theorem low_472 : Lower dom_472 roots_472 goal_472 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a, 2, 3)] (by decide +kernel) (by decide +kernel) low_234

def dom_489 : Nat := 0xf0f0f0f
def goal_489 : Nat := 0xa020a08
def roots_489 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_489 : Lower dom_489 roots_489 goal_489 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a, 2, 3)] (by decide +kernel) (by decide +kernel) low_246

def dom_520 : Nat := 0xf0f0f0f0
def goal_520 : Nat := 0x800080f0
def roots_520 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_520 : Lower dom_520 roots_520 goal_520 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0, 14, 15)] (by decide +kernel) (by decide +kernel) low_266

def dom_538 : Nat := 0xff00ff
def goal_538 : Nat := 0x200f8
def roots_538 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_538 : Lower dom_538 roots_538 goal_538 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa, 2, 3)] (by decide +kernel) (by decide +kernel) low_279

def dom_539 : Nat := 0xff00ff
def goal_539 : Nat := 0x200f8
def roots_539 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_539
def pairsG : List (Nat × Nat) := [(1, 5), (16, 17), (2, 6), (2, 3), (1, 3), (1, 17), (0, 4), (21, 17), (23, 7), (19, 17), (20, 4), (21, 5), (19, 3), (22, 6), (0, 5), (0, 6), (1, 7), (0, 3), (2, 7), (0, 17), (21, 7), (16, 4), (22, 7), (20, 6), (20, 5), (18, 6), (18, 3), (20, 17), (19, 7), (2, 4), (18, 17), (1, 4), (23, 17), (22, 4), (23, 3), (21, 4), (23, 6), (23, 5), (0, 7), (2, 5), (1, 6), (16, 3), (18, 7), (16, 6), (20, 7), (16, 5), (2, 17), (22, 3), (19, 6), (21, 3), (19, 5), (22, 17), (22, 5), (18, 4), (21, 6), (23, 4), (16, 7), (18, 5), (20, 3), (19, 4)]
def r1sG : List Nat := [0x1, 0x10, 0x2, 0x2, 0x1, 0x1, 0x0, 0x15, 0x17, 0x13, 0x14, 0x15, 0x13, 0x16, 0x0, 0x0, 0x1, 0x0, 0x2, 0x0, 0x15, 0x10, 0x16, 0x14, 0x14, 0x12, 0x12, 0x14, 0x13, 0x2, 0x12, 0x1, 0x17, 0x16, 0x17, 0x15, 0x17, 0x17, 0x0, 0x2, 0x1, 0x10, 0x12, 0x10, 0x14, 0x10, 0x2, 0x16, 0x13, 0x15, 0x13, 0x16, 0x16, 0x12, 0x15, 0x17, 0x10, 0x12, 0x14, 0x13]
def r2sG : List Nat := [0x5, 0x11, 0x6, 0x3, 0x3, 0x11, 0x4, 0x11, 0x7, 0x11, 0x4, 0x5, 0x3, 0x6, 0x5, 0x6, 0x7, 0x3, 0x7, 0x11, 0x7, 0x4, 0x7, 0x6, 0x5, 0x6, 0x3, 0x11, 0x7, 0x4, 0x11, 0x4, 0x11, 0x4, 0x3, 0x4, 0x6, 0x5, 0x7, 0x5, 0x6, 0x3, 0x7, 0x6, 0x7, 0x5, 0x11, 0x3, 0x6, 0x3, 0x5, 0x11, 0x5, 0x4, 0x6, 0x4, 0x7, 0x5, 0x3, 0x4]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x131313030303, 0x171717030303, 0x141414040404]
def goalM : Nat := goal_539 &&& dom_539
def NN : Nat → Nat
  | 3 => 1
  | 4 => 10
  | 5 => 11
  | 6 => 2
  | _ => 0
def HBW : Nat → Nat
  | 3 => 1
  | 4 => 5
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
  | 4, 0 => 0x83842
  | 5, 0 => 0x42208a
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
  | 4 => 11
  | 5 => 12
  | 6 => 2
  | _ => 0
def HVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x1
  | 4, 0 => 0x235a40890716
  | 5, 0 => 0x36502a78049b1
  | 6, 0 => 0x21
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xda53
  | 4, 0 => 0x7420498704fdb44dc984d4324fd974d8414d9834b840484304
  | 5, 0 => 0xfd87450db844db87450d8434d876050d7424087604d874050d9874ed8745087404
  | 6, 0 => 0xd8764d8744
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xff00f0ff00ccff0000fd00fdfc00fcf800f8f500f5f000f0cc00ccaa00aa5500ff5500553300330f000f0300030000ff
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfffbe3f5ff03f82ffffebf7ff43f8efffbe3f5ff03f82ffffeff7ffeffceeffd4bf7fd43f8ccdf903f19d03f807fafeff6ffeedce4da903f09d02d80abdc4b77644330c8c7013d90111bb1738ffc2efefe47f738fec26feee44e5423b4889bbccf3b256fc0f62fd27f1002b40802bc07300041c0a00fc07d
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xbfd7dfbfbfdefe754bdf555edfb3be0084001480802a2ff7bffeb7f7fd5dff7bffeb7f7fd5dff7bffeb7f7fd5dbf53dfab3f5ed45bf53dfab3f5ed455439f5416d7b11c71ef6e55d5f5bbbff7bffeb7f7fd5d8e1091aa2a0a444abc60abe9284ee340ac2054c0a12ba0084001480802a2ff7bffeb7f7fd5d
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x491031c2062840c50810a101142001840c30800510004206084081080821000000600008000080000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 24 (i % 128)
def p1At (i : Nat) := fld (W1 (i / 128)) 60 (i % 128)
def p2At (i : Nat) := fld (W2 (i / 128)) 60 (i % 128)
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
  | 4 => 8
  | 5 => 7
  | 6 => 2
  | _ => 0
def CBM : Nat → Nat
  | 4 => 7
  | 5 => 15
  | 6 => 0
  | _ => 0
def CBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x0
  | 4, 0 => 0x9c04060e08043c10
  | 5, 0 => 0x3f20c8f080830b141410c0c08204
  | 6, 0 => 0x2
  | _, _ => 0
def CBAt (s i : Nat) := fld (CBD s (i / 512)) (CBW s) (i % 512)
def CVW : Nat → Nat
  | 4 => 11
  | 5 => 9
  | 6 => 6
  | _ => 0
def CVM : Nat → Nat
  | 4 => 36
  | 5 => 42
  | 6 => 2
  | _ => 0
def CVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x0
  | 4, 0 => 0x2264a8f4508a0258ad14cd8002a8810d735602a6111da5d468001550001de00161000210e8cf100061a651172da5a90cd048b6
  | 5, 0 => 0x19461b77d9000000ea8c8c2000008646a1a0e4743700098e0005aacc000017902b6671f668aaa7111572e700a8c4b579
  | 6, 0 => 0x31006
  | _, _ => 0
def CVAt (s i : Nat) := fld (CVD s (i / 512)) (CVW s) (i % 512)
def CAt (s h : Nat) := probeIndex (CBAt s) (CVAt s) (CBM s) (CVM s) h
def cutHintAt (i : Nat) := fld (HintB (i / 128)) 19 (i % 128)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_279 roots_279 5 s ws hint
  | 1 => checkCutEntry dom_362 roots_362 5 s ws hint
  | 2 => checkCutEntry dom_472 roots_472 5 s ws hint
  | 3 => checkCutEntry dom_538 roots_538 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let q := CAt s h
  decide (q ≠ 0) && ((q - 1) % 64 == h >>> 26) &&
    checkCutByIdx s ws (cutHintAt ((q - 1) / 64))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_539 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_279 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_362 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_472 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_538 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_539 goalM u ys) : RunD dom_539 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_539 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 11 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 0 = true)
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
def RootG (s : Nat) := ((roots_539.map (· &&& dom_539)).sublists.all
  (rootCheck dom_539 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_539 roots_539 goal_539 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_539

theorem low_539 : Lower dom_539 roots_539 goal_539 7 := S_539.noCircuit

def dom_558 : Nat := 0xffff
def goal_558 : Nat := 0x8af8
def roots_558 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_558 : Lower dom_558 roots_558 goal_558 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa, 2, 3)] (by decide +kernel) (by decide +kernel) low_296

def dom_559 : Nat := 0xffff
def goal_559 : Nat := 0x8af8
def roots_559 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_559
def pairsG : List (Nat × Nat) := [(1, 5), (1, 9), (10, 11), (2, 6), (2, 3), (1, 3), (13, 15), (0, 4), (14, 15), (8, 9), (13, 5), (12, 4), (13, 9), (14, 6), (0, 9), (0, 5), (12, 15), (2, 11), (0, 6), (10, 15), (1, 11), (8, 11), (1, 7), (0, 3), (2, 7), (8, 4), (13, 7), (12, 6), (10, 9), (14, 7), (10, 6), (12, 5), (12, 9), (10, 3), (14, 11), (2, 4), (13, 11), (1, 4), (14, 4), (13, 4), (1, 15), (2, 15), (0, 11), (0, 7), (8, 15), (12, 11), (2, 5), (2, 9), (1, 6), (8, 3), (8, 6), (10, 7), (8, 5), (12, 7), (14, 3), (13, 3), (14, 5), (14, 9), (13, 6), (10, 4), (0, 15), (8, 7), (10, 5), (12, 3)]
def r1sG : List Nat := [0x1, 0x1, 0xa, 0x2, 0x2, 0x1, 0xd, 0x0, 0xe, 0x8, 0xd, 0xc, 0xd, 0xe, 0x0, 0x0, 0xc, 0x2, 0x0, 0xa, 0x1, 0x8, 0x1, 0x0, 0x2, 0x8, 0xd, 0xc, 0xa, 0xe, 0xa, 0xc, 0xc, 0xa, 0xe, 0x2, 0xd, 0x1, 0xe, 0xd, 0x1, 0x2, 0x0, 0x0, 0x8, 0xc, 0x2, 0x2, 0x1, 0x8, 0x8, 0xa, 0x8, 0xc, 0xe, 0xd, 0xe, 0xe, 0xd, 0xa, 0x0, 0x8, 0xa, 0xc]
def r2sG : List Nat := [0x5, 0x9, 0xb, 0x6, 0x3, 0x3, 0xf, 0x4, 0xf, 0x9, 0x5, 0x4, 0x9, 0x6, 0x9, 0x5, 0xf, 0xb, 0x6, 0xf, 0xb, 0xb, 0x7, 0x3, 0x7, 0x4, 0x7, 0x6, 0x9, 0x7, 0x6, 0x5, 0x9, 0x3, 0xb, 0x4, 0xb, 0x4, 0x4, 0x4, 0xf, 0xf, 0xb, 0x7, 0xf, 0xb, 0x5, 0x9, 0x6, 0x3, 0x6, 0x7, 0x5, 0x7, 0x3, 0x3, 0x5, 0x9, 0x6, 0x4, 0xf, 0x7, 0x5, 0x3]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0xc0c0c040404, 0xd0d0d040404, 0xe0e0e040404]
def goalM : Nat := goal_559 &&& dom_559
def NN : Nat → Nat
  | 4 => 6
  | 5 => 15
  | 6 => 2
  | _ => 0
def HBW : Nat → Nat
  | 4 => 4
  | 5 => 6
  | 6 => 2
  | _ => 0
def HBM : Nat → Nat
  | 4 => 1
  | 5 => 3
  | 6 => 0
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x0
  | 4, 0 => 0x6a
  | 5, 0 => 0x88a202
  | 6, 0 => 0x2
  | _, _ => 0
def HBAt (s i : Nat) := fld (HBD s (i / 512)) (HBW s) (i % 512)
def HVW : Nat → Nat
  | 4 => 3
  | 5 => 4
  | 6 => 2
  | _ => 0
def HVM : Nat → Nat
  | 4 => 7
  | 5 => 17
  | 6 => 2
  | _ => 0
def HVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x0
  | 4, 0 => 0x8e82b
  | 5, 0 => 0x6014c2308b9f07da5e
  | 6, 0 => 0x6
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 4 => 24
  | 5 => 24
  | 6 => 20
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0xc4314ca87250871040a43040ca654084104
  | 5, 0 => 0xdca8450c8714eca845ca9845ca87150a8404ca8405cba8450ca4340c8414eca875ca9875ca84150a8704ca8705
  | 6, 0 => 0xca844ca874
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xfff0ffccff00fcfcf0f0f000ccccaaaa888855ff555533330fff0f0f00ff
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xeffe30d7fe293f44effef2dfff2b3f5ceffe30d7fe293f44cfe8e2dffd0b3d5c87e020d5ac013d4087e020d5ac013d404b48c24e710a211c048101b0045014630000000000000000fb7fff6ffbffebbffb7efe4ffbafeb9cb4b73db18ef5dee3781fdf2a53fec2bf781fdf2a53fec2bf1001cf2801d6c0bb
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x7f3dfffdff7fffcfb6efbf177dff737e1200b715103b5346fdff7ffeefffadfd7d3d5be8ef4dadc91000130000090140b4ef3f166dff217cf3faff17b5fbd777b0ea3f1625fb0174edff48eaefc4acb90c0500e84a0428884b10c0e99200de83efffecfffff6febf82c2a41710b25236edff48eaefc4acb9
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xe102a102a101a1008101610261016100210221012100000200010000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 16 (i % 128)
def p1At (i : Nat) := fld (W1 (i / 128)) 64 (i % 128)
def p2At (i : Nat) := fld (W2 (i / 128)) 64 (i % 128)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 15 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 15 0 = true)
def wireS (i : Nat) := if i < 15 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 15 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 15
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
  | 4 => 5
  | 5 => 6
  | 6 => 3
  | _ => 0
def CBM : Nat → Nat
  | 4 => 7
  | 5 => 15
  | 6 => 0
  | _ => 0
def CBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x0
  | 4, 0 => 0x22924148e8
  | 5, 0 => 0x4c25002c070c1a0102306882
  | 6, 0 => 0x4
  | _, _ => 0
def CBAt (s i : Nat) := fld (CBD s (i / 512)) (CBW s) (i % 512)
def CVW : Nat → Nat
  | 4 => 10
  | 5 => 9
  | 6 => 5
  | _ => 0
def CVM : Nat → Nat
  | 4 => 22
  | 5 => 46
  | 6 => 2
  | _ => 0
def CVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x0
  | 4, 0 => 0x176a9a65002409d9e1312950027761008bc3376180000292d189665e7f
  | 5, 0 => 0x4f40a0412a008400020c482002c8602209190cc9e05000000033190f8f87e2e9dcce000c80028598e258f60a1204e5c640f8d89c23
  | 6, 0 => 0x2620
  | _, _ => 0
def CVAt (s i : Nat) := fld (CVD s (i / 512)) (CVW s) (i % 512)
def CAt (s h : Nat) := probeIndex (CBAt s) (CVAt s) (CBM s) (CVM s) h
def cutHintAt (i : Nat) := fld (HintB (i / 128)) 16 (i % 128)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_296 roots_296 5 s ws hint
  | 1 => checkCutEntry dom_381 roots_381 5 s ws hint
  | 2 => checkCutEntry dom_558 roots_558 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let q := CAt s h
  decide (q ≠ 0) && ((q - 1) % 64 == h >>> 26) &&
    checkCutByIdx s ws (cutHintAt ((q - 1) / 64))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_559 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_296 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_381 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_558 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_559 goalM u ys) : RunD dom_559 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_559 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 15 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 0 = true)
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
def RootG (s : Nat) := ((roots_559.map (· &&& dom_559)).sublists.all
  (rootCheck dom_559 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_559 roots_559 goal_559 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_559

theorem low_559 : Lower dom_559 roots_559 goal_559 7 := S_559.noCircuit

def dom_565 : Nat := 0xffff0000
def goal_565 : Nat := 0x8a020000
def roots_565 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_565 : Lower dom_565 roots_565 goal_565 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000, 16, 17)] (by decide +kernel) (by decide +kernel) low_302

def dom_569 : Nat := 0xffffffff
def goal_569 : Nat := 0x8a028af8
def roots_569 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_569 : Lower dom_569 roots_569 goal_569 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa, 2, 3)] (by decide +kernel) (by decide +kernel) low_305

def dom_570 : Nat := 0xffffffff
def goal_570 : Nat := 0x8a028af8
def roots_570 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_570
def pairsG : List (Nat × Nat) := [(1, 5), (1, 9), (26, 27), (23, 31), (16, 17), (10, 11), (30, 31), (19, 27), (29, 31), (2, 6), (24, 25), (2, 3), (1, 3), (13, 15), (1, 17), (0, 4), (14, 15), (8, 9), (29, 25), (21, 17), (23, 7), (19, 17), (20, 4), (13, 5), (12, 4), (13, 9), (21, 5), (14, 6), (19, 3), (22, 6), (0, 9), (0, 5), (12, 15), (18, 27), (10, 27), (2, 11), (22, 31), (14, 31), (0, 6), (10, 15), (16, 25), (8, 25), (1, 11), (21, 31), (13, 31), (28, 31), (8, 11), (1, 25), (1, 7), (19, 31), (0, 3), (2, 7), (26, 31), (0, 17), (24, 27), (13, 25), (21, 7), (16, 4), (21, 25), (8, 4), (13, 7), (24, 17), (12, 6), (22, 7), (10, 9), (20, 6), (14, 7), (19, 11), (26, 11), (10, 6), (12, 5), (20, 5), (12, 9), (18, 6), (29, 27), (18, 3), (10, 3), (23, 15), (30, 27), (20, 17), (26, 25), (14, 11), (19, 7), (23, 27), (29, 15), (2, 4), (19, 25), (13, 11), (18, 17), (24, 9), (28, 25), (30, 15), (1, 4), (23, 17), (29, 17), (22, 4), (14, 4), (23, 3), (21, 4), (13, 4), (28, 4), (29, 9), (29, 5), (23, 6), (23, 5), (30, 6), (24, 31), (1, 27), (2, 27), (1, 15), (2, 15), (0, 11), (20, 31), (0, 7), (0, 25), (12, 31), (8, 15), (18, 31), (10, 31), (16, 27), (8, 27), (12, 11), (19, 15), (2, 5), (8, 17), (28, 15), (2, 9), (1, 6)]
def r1sG : List Nat := [0x1, 0x1, 0x1a, 0x17, 0x10, 0xa, 0x1e, 0x13, 0x1d, 0x2, 0x18, 0x2, 0x1, 0xd, 0x1, 0x0, 0xe, 0x8, 0x1d, 0x15, 0x17, 0x13, 0x14, 0xd, 0xc, 0xd, 0x15, 0xe, 0x13, 0x16, 0x0, 0x0, 0xc, 0x12, 0xa, 0x2, 0x16, 0xe, 0x0, 0xa, 0x10, 0x8, 0x1, 0x15, 0xd, 0x1c, 0x8, 0x1, 0x1, 0x13, 0x0, 0x2, 0x1a, 0x0, 0x18, 0xd, 0x15, 0x10, 0x15, 0x8, 0xd, 0x18, 0xc, 0x16, 0xa, 0x14, 0xe, 0x13, 0x1a, 0xa, 0xc, 0x14, 0xc, 0x12, 0x1d, 0x12, 0xa, 0x17, 0x1e, 0x14, 0x1a, 0xe, 0x13, 0x17, 0x1d, 0x2, 0x13, 0xd, 0x12, 0x18, 0x1c, 0x1e, 0x1, 0x17, 0x1d, 0x16, 0xe, 0x17, 0x15, 0xd, 0x1c, 0x1d, 0x1d, 0x17, 0x17, 0x1e, 0x18, 0x1, 0x2, 0x1, 0x2, 0x0, 0x14, 0x0, 0x0, 0xc, 0x8, 0x12, 0xa, 0x10, 0x8, 0xc, 0x13, 0x2, 0x8, 0x1c, 0x2, 0x1]
def r2sG : List Nat := [0x5, 0x9, 0x1b, 0x1f, 0x11, 0xb, 0x1f, 0x1b, 0x1f, 0x6, 0x19, 0x3, 0x3, 0xf, 0x11, 0x4, 0xf, 0x9, 0x19, 0x11, 0x7, 0x11, 0x4, 0x5, 0x4, 0x9, 0x5, 0x6, 0x3, 0x6, 0x9, 0x5, 0xf, 0x1b, 0x1b, 0xb, 0x1f, 0x1f, 0x6, 0xf, 0x19, 0x19, 0xb, 0x1f, 0x1f, 0x1f, 0xb, 0x19, 0x7, 0x1f, 0x3, 0x7, 0x1f, 0x11, 0x1b, 0x19, 0x7, 0x4, 0x19, 0x4, 0x7, 0x11, 0x6, 0x7, 0x9, 0x6, 0x7, 0xb, 0xb, 0x6, 0x5, 0x5, 0x9, 0x6, 0x1b, 0x3, 0x3, 0xf, 0x1b, 0x11, 0x19, 0xb, 0x7, 0x1b, 0xf, 0x4, 0x19, 0xb, 0x11, 0x9, 0x19, 0xf, 0x4, 0x11, 0x11, 0x4, 0x4, 0x3, 0x4, 0x4, 0x4, 0x9, 0x5, 0x6, 0x5, 0x6, 0x1f, 0x1b, 0x1b, 0xf, 0xf, 0xb, 0x1f, 0x7, 0x19, 0x1f, 0xf, 0x1f, 0x1f, 0x1b, 0x1b, 0xb, 0xf, 0x5, 0x11, 0xf, 0x9, 0x6]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x131313030303, 0x171717030303, 0xc0c0c040404]
def goalM : Nat := goal_570 &&& dom_570
def NN : Nat → Nat
  | 2 => 2
  | 3 => 14
  | 4 => 44
  | 5 => 370
  | 6 => 1000
  | 7 => 357
  | 8 => 37
  | 9 => 2
  | _ => 0
def HBW : Nat → Nat
  | 2 => 4
  | 3 => 8
  | 4 => 9
  | 5 => 8
  | 6 => 9
  | 7 => 8
  | 8 => 6
  | 9 => 2
  | _ => 0
def HBM : Nat → Nat
  | 2 => 0
  | 3 => 3
  | 4 => 15
  | 5 => 127
  | 6 => 255
  | 7 => 127
  | 8 => 15
  | 9 => 0
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x8
  | 3, 0 => 0xce120208
  | 4, 0 => 0xfe600c06080483608020000002078800402
  | 5, 0 => 0x80a02bf227ebd5cb90240026634443202b23e6c1e12b410af040002161a1e1a5e009228000036023e060a08260004a3440493020c02840c16008b0a0c0e6f500e101402080c611e101c0051024b020202140a0404470a08370402400431341a0602302e04040a0a001f220c08300013040802120a000c050a1a0a0a04040e1e
  | 6, 0 => 0x10011f21a0202804287598050e70500a4c000b33c04cd31008b4302b0c0602c53070080a0c200a47cfa22848020f1203c020f13040523d038b006020100c22450a99744092b804300834982305a85824b4050d01c100d008241808031485c092ac1802091d0e08c1a038041611049800e0502844700119840029f098240001170140e05068746e02020a844151194a0a2e00a5816120d004201c2401ca25928c1802200700400170080c0401180200a260f820aa170214c1c24010080637008049703008b4894b1e40446010e020040e08804460700834762d130f40230820300e060283c56192581006170100804060082450000084c0e020080802238108a040310408040a0b0041a03048000a6b018802c010a4100e0106c2858160100414
  | 7, 0 => 0x2016101404bd0a0c06bb02044e1218b16a122402ad0c95060404910202020a4e8b1c100e588904580e7d6d0a04240610060e0a6b143032080008613414085b02340a021804120a572e001e380204060204361241020e1e060010391608020006000a1628080c0431021c0a295e00250621020219260808041e0d140420040970
  | 8, 0 => 0x240208022384a0027c2148
  | 9, 0 => 0x2
  | _, _ => 0
def HBAt (s i : Nat) := fld (HBD s (i / 512)) (HBW s) (i % 512)
def HVW : Nat → Nat
  | 2 => 2
  | 3 => 4
  | 4 => 6
  | 5 => 9
  | 6 => 10
  | 7 => 9
  | 8 => 6
  | 9 => 2
  | _ => 0
def HVM : Nat → Nat
  | 2 => 2
  | 3 => 16
  | 4 => 51
  | 5 => 431
  | 6 => 1166
  | 7 => 416
  | 8 => 43
  | 9 => 2
  | _ => 0
def HVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x24
  | 3, 0 => 0x860a4d1b3c075290e
  | 4, 0 => 0x26900db2495e00e19cac09a3128591002001a9a6106c31400220132129e051f5d564b28784c3dd
  | 5, 0 => 0x22d24cd4fa947ada1e00468363055975805900538ab19252b626005c2d9ae00000198f2900415727a822f8a8c38e14868000ba4d5c00000e801432180000ba80894b4009f80001367480062c94d3699d3c00512de84553316afa223b9fa82003a8ea61aa8bc013445451c823005a8c9670b038d8f17f4252318000012b630cab28ae8af32206786b23a3a692f44185657ca891e00110682200685408eed83a20015c028eee2004f5200056274e10c6595074df4c14b548c00002fde55b539aca0000034dc42e8ac1a5c003398a625b678b0812690badc6008b08000712638400534e8dc0000ac18cff6016d65826d59272155a001ec1a8090000296150d1c26a97bb9dbe00993706caf000e41827700027c4b00505bc4f003f24ee587315e885778620024005c000bc8608672a46c21d16006a07ce5250042e3edb014f4fa9f0497e56b1004e800000598118000045c01400555800701f9714a8d9a800000026a06a6cb000018cb77f800001caa3466098a1049683c0a9a8676c9d9d1bb6e15c89f09b9b8047c8386a9ac4943e1229b64b3105d828921ba5e03b444808b099ca0b15d87909460f5ea41f75f080a8d108a5d18ae993bc44e63891d4410ca50145e0b38101eae26692a18876b5bd65892248d52d726cb35e6971ebd8647e5da26374a3ccb5cd69
  | 6, 0 => 0x9cc400631150c000125d596bb2c0bc6ce0db7546440056000ad95478dfdc59f8f38004ea6be519d0019e31eca9186a0c0f2c2ef99efb701650c34000cf24ad73480c00651e12a27cb5c0e2afc40003b00319ecb4a689eb002dc630c557b0187bd87641cc8e4d11c008d7c300166f3730b4bcc001626c3173d0b20017c23822724005163212c00a22b8000164c851e651800000bd1ca6f248172923fbd2369cb4238d001e5d111135b95a362d14aa17d38618c00cfcbfe991eb34cb46c19d69e40030215c000328100378e43bf1bc008e242f42722be21320003a39b8f9d88bdf70003e768bbc183c71d9556609a2b43c729b953c61a555bcd84000ec21035003ab2178be4cc28dd30e0f4c53c9e7e57da1950f2519cc4980020cc5651000001a35853bb1e15215482a7b7e113afc41131f79706ecbc4a80023e990c630da40021b71002ce003d4544005e800205648a3135f804c29b46bc5ad9980000251f6a0cae9f9b732a60cd0007a2285928171a9d8aa982c8fcc6692363a800c517741b55003920025c3cc0053309afcf150d99ee3641cfc152328d5c00625d2003a100243861935822cda18e000aa000000025e000e92ba10dbdb1a57459655a5e14a4e10bef39a980a7f54000039d0003d9bc00f007700021003517763c034001220f73372002db9d173ee9ef2a50c51d3b4b75096e49859c110dba49b7dc6a4f534de576c8c47988e423acb6c45ea9f9d15cd6c50dbb381e232d014b4747c83885fe0b2b42f4ce3d1915b87cd70266ac3ee83936e97705341f091fe8284f91b55f2fb2f406330404642855b5176a7893aa14275186eecedf8d4628c0882062231b603e7fec06cbc60636d3f02a83203d727ee67edd514e3a33faf800030ddf1f77a2
  | 6, 1 => 0x7c89a3c341b8222b8ed8ca8002da140766580bb4816dd1804d00012d8400bbee100263a40001c51a6cb21003107b2c400391305d6949366dd2fa9400000a5eb52c7106ba89a16feb03fee200273001573be246ad8500192e12a421c653d439ac40076f8c0019b00000001c2cb00092a45436ece3e1a001fa299f6b42cf1ec0799f9e00190098001772dd97dbccc00828cc5e6c06994b39ebd6e1eeb7eac00312e7dc8e708365de273e9ab944c8833a8346ebe37623510aee932478e1e0dc8a400ea25fc10b19d52bcf99c001ce47c8bc7a91003746ab8719fac7d41ba3800877a3329fe1023400000409c3ae923b6611001ff3f5d3d3c000026858fe644a69e275300000baeaa9e000798000ff6a77ba900188403271f33c5bd137f377f1c0699a7e0000090685c9ac1459a8a32ad84aed0004a000c94df80b5bc82ccf6b9e6e7700000000e59c0ae56567c00377d3345273f2de5a0f8aad53505ae0011c384b70015cf5be22b000d80008542ebfcc3df1e7a2400bd8756b22e9db4be5f3b74000896dad26c700000f4470008e2813dcf7c7296000d4bc5ad00016c00d18004fa2aabe614764c84e3b25418002d3ca4ee4d0b8114003de2b62d7400000002402f740deca41420ea1c0004e5685e6c36183f3e0105d0517ce3349a3c31b9a5342503e548b002c181a8eea0698f43b82112c3e94fb0b67066149c0e71c7d44ef45e4a5824f400000baedac6451cd000e692c002535c000001580033b5e9dc200021cee507bba55b5400002e99e7793669dde80000000cb8009119600058001be69f254f0342e7e0424006f78ace0dfbc1c500169be975f64005581e9e8e5cdef2003e4482fba73cb5aaf70e8387cde0dfc88f2a8413e82d34a20aeb3003a719800
  | 6, 2 => 0x1a53519a27219106e4002fecf70e000000a664af83240c00127be4d68ff0b5b4900000296264eb43d87c201134efded6c994c89dc16d681a9d7400000283e81f1d800001724e7631f9c6d64929f58dcdb674b8d5a5c00001ada01ea7a0247a7aae924e1d21b6cef50016c00348a2db577f7e1e4005ee5726eaeb0ba07476200262b316e00000d7c6158490c63ae96842899670034edaf73000b5c1dd7f6815002bc0007f25882e05282771d89f39adf75c8897
  | 7, 0 => 0x7b800590727bf42826408000d0b988027ed71b84dd70689972873e6e000082b95b1c2cb152994008d2982400fe42494872c68000011f788392519918a926f857b4d7ce65b27de15f000009717a2328f0cf0019cc48e003ce943bb12457b032aa0800000001400004d3891947b092ac09e2d424eb570ab2e9ef61cd453a00a28014023634bdac5200540013c09001dec10022545002dc2aab0c3d9a4e83a5c800674b0000000303740800bc00200f264453610d59750f156a10000cec00280b401161b2a8bb4d939090b2272d2599538a25e112e71802bc5f00001cec03ebb86b18668004a9664b20c6b82cad0001e3d114e6904787400bab2d68d724724d8000043919ea0006b826e008a80000e91a26e8c1711000004c001f88963ae500002e70886840000100200067374000076802a4195fba030718822c71016a002086f144ec16942b0014e2f3e558e4c33019a4cb25dcc98af98d871b40024444011a7d800bc6da0d6de93a6d80a1e7706552612199a9ab09812161f4b31fb6538958f3c96ead58069fe27a64701057519041468a406d52ec2891ebb129cbf26a1f694a1060124cf47a32b21b0c22968a91ab0d3fd381f0e572d4d5386f138631d08a21512a902665a206f8f95807621c0a90526cd18529
  | 8, 0 => 0x21b4a30d800081601001111d1804c050069c15f78b5c12873cc26238d964095661
  | 9, 0 => 0x6
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 2 => 22
  | 3 => 31
  | 4 => 40
  | 5 => 58
  | 6 => 58
  | 7 => 67
  | 8 => 58
  | 9 => 49
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x5a19096c652
  | 3, 0 => 0x220b4309ae1685f388194c26702f8c0e206d329c418e5e3882e0ca6b42f930e20611819c0ca0435b178607105a18ce2065261ad0bc2f3
  | 4, 0 => 0x5c2d9685e46f9c0a824479330b0314002d9685e3881b4bc30479330ca614662d8ba3946fb44e0544883c8e0654661c0ca154662d9685d4882e0bc30438150481c4882d0bc4b4882d12070479331706545b2d0e05e4881c0ca304882d1204c45c2d0bc044883191e4c4882d9685e48817860284882d0d03c43817860044882d0bc4f45b280ba274883316855479330c2304792d0aa27488281104c488365405648817898304882d0e0654882d5685e400440e065379330ca4c4882d0bc284662d0aa15488321685e4882d0bc2e4662d0da5c45a178980447933168614
  | 5, 0 => 0x4412275260e5401103817472275004414075260a5400cc2e8f07215500441984c220e5400f276b30ac445004419870331754011066280fe4c5004419aa040931400f2661b4ba39500441aca02e8f1400d1501c0ba57500441b8a038181400d95013088045003c998a0351754011066204982a50041d98702e951400f25a1749827500330f04c1c855400fa79330ba3150034598a0300f14011062ae9024c50033168701e055401104820498395003c940782609d40110661b4ba54500331404c220214011066280ac44500280e05d13811400cc501c0ba065003c9984c220b5400f22611072275003c8e0662e89d4011066314984450037da2b43818140110662a9405d500280c03c13891400cc38174a824500330e0602a011400f26622c98445003c99870328c140091260e44e1550042998b438175400b8501744e155003c9986631175400f266280e84c500331409940931400f266280e64c5003c90c4c1c89d4011366280da5d5003c998b438165400f266280c45d5003c998702c0e5400cc2e93072155003c940812809d400cc501b4ba5c50044168702f13140107661c0ba39500331848126011400f2661307e3950044168702e89d400cc5f93088155003c940562209d400cc50204a2155003c954a02e89d400f2662d0da5d500440ea4c1c8c940110661b4ba39500441b8702e951400f2662d0ba31500441405d1e09d4011066174723150044198b438151400a0409dc9804500331409836975400cc3817472245003c9985e180a1400f266280dc5d5001c0ba5413855400d140930720450044190a03a931400f26ab30ba3150044168703397940110261107227500345024c1c89d400f2772d0e05e500331406d2e8114011066204982c5003c8ba391889d400f25a1c0a8275003c998662e8c5400f266280de5d50034598702e951400cc5a1749815500441988d4093140107662d0e05d50044198601e0e540110501749827500331407826055400f266280a2445003c9985d180a1400a0261104e04500331404c22019400702e8e44e155001c0ba5413891400cc40930720850041d98a02e8f1400cc261107215500330e0662e85540110662d0da5d500280e06012071400f26613082395003c9024c1609d401105a1c0bc305003c9986b2e8e540000882e1685e4004418c75260e5400cc5a1c0ba2450044198a037175400f2661a4ba395003414081260114011062280ea4c5003c9404c2309d400f26628124515003c9dacc2e8c54011050204ee4c5003318a8138011400f2662b54056500331405d1e091400f2300f0722750033140601e01140110612e5024c500441b2a0260f5401076613088395003c998a038161400d1661c0ba39500281025113855400a0380f04e15500331405622055400cc50130880e5003c998b43816d400f266281104c50033154a02e855400f26f330e0545003c9b2cc5015940110501c0ba1e5003318a8126011400f2662a5406050040998a036975400c6501d4980450044198a03797540110662e0ba395001c0ba3913891400cc502049c0450000220702f0c1000cc261107224500425e4cc2b111400f266280984750044216b4381794011066280ba31500281027626011400f266280ba4f500441024c1c881400cc451307215500440ea4c220e5401106ca0498395003c998a850175401106fb30e0545002d0e05d13855400f2662d0e0655003c9b6702e951400cc50278da5d500280ba3c13855400cc2e8e4621550033168702a0554011038180a8275003c9404c22085400f25c1747227500331024c1c8414011067281024c5003c9bec93815140070220e44e155003c9406d2e89d400f276b3102565003c9405d1889d401106ca80984350037d40702e891400f9661c0ba395003c9986d30151401106ba809844500281024c10011400f277b30e054500280ea4c22011400d95020498045003c9be702a09d400f250144882750034598b4381754011068281024c500441b8a038175400f266174722850044140812609940101661c0ba39500130883913855401106120498275003c9b04c220e54011788318ea4c50034598a02e8f140081260e44e04500331024c1c8194000079330e0654003c940862889d401046613088395003c9ba702e8e540110662e1685d500331128126055400b4381744e245003c998b42f0a1401106d13088395004418c7526129401106628102565003fd98702e951400f250248a2275003c998a035975400f2662d0e05c50044198a02e93d4011066280ba3b500280ba3c138914011066281024e500330e05d2a011400cc502189815500330c03c1c855400f266280d25d50044182a03a931400a02e9304e15500345984c220e5401105a2c8e05e50044140812608d400fd6613088395003c998702a071400f25c2d0ba27500441a4a040931400f250204ac2750044198702e8c140110501b4ba27500130883913891400f262a049827500441986d3015140110381a0ba3950044198a040935400cf5020498045003c998b42e8a140110662a94060500330e0602a0914010766309024c5003c998b437181400df68a80e05d5
  | 5, 1 => 0x44198701e0e5400cc502089804500330e05d1c811400f266130882c5003c9988926111400f2662dd405d5003c8e05d1809d400cc5c1747215500331406d2e855400cc501b4c05c500331405d18855401105c2d0e05e50044198b438171400f9661308839500441988b409315e4cc50204e02b6003c954a03009d400f2661c0a83050037d98702a055400813a9307204500441b8703015140110501807827500441e4702f0c1400f24094472275003c8e03c1c89d400f2661588839500425e4cc2e8c54011066204dc395003c998aa2e8e5400a0261104e15500441985d1e0e540070301504e155003c9bedc38151400f25013082275004418a812609d4010166280d85d50033140702e82d401105a1c0d05d5004418ca048131400f245a0498275002810c4c13855400a038174481c50034540702e81140110661e0983950000220b42f13100110662d0e03c5004419ea040931400cc3817860155003c8e05413871400cc5a1c0ba04500441987f260e5400d1501c0ba275003c998a02e8cd40110662dd405d500345987030151400f266188ba545003c9409440931400f22e8f0722750044198a041131400cc50174780450033170b42e855400cc50204ac155003c940702e875400cc381107204500441224c1c89d400cc62a04981550044170a02e89d620cc50204e02b6003c9985d188c140070300e44e155001c0c054138914010766280c03c50045220b438179400f23c13072275003c998a95017540110502409844500441985d260e5400f25a1c0782750044198c2261114010979331025650044168b038175400f266130903950033098441c811401106c28098445004419881260f9400cc38174601550033140601e091400f26ea80d45d5003c998622e8e5400cc501b4ba5a5003c9984c230e5400f266204982a50033154a030055400f266280d85d5003c8ba4c1c89d400f2611308827500440e05d2a09d400df5a1c0c024500441408126095400cc380f07215500441aea040931400f2661b4ba545003c9985d2a0c5400cc409305a15500204983913855400f2662a14060500441b24c220e540110662d0ba4c500345404c22011400a0300f04e15500345404c2209d4011066280f04c50044212c63a9314011066204e02a5
  | 6, 0 => 0x7933168702e8c19e4cc38174a852679330ea4c220e59e4d96620498396882810275260119e4cc5026ce05d688331406d30175800f266281025650044198a03697562af266281024c6793b5404c2209da2d106620498396003c998c5409315e4cc649c0c05468bc419881380e59dacc501c0ba15679331404c220119fccc501308815679330e05d1c8559e4cc50278e05d679281024c1387da20a04f2049827688331407e261119e4cc631308839687b31408126055998a038180ba246793b59881260f59e4cc62a81024c6833c998bf40931a0ca0409304e1560033140702e8915e4e76623898396792810c812609d9e4cc5020498006793317e98409319e4ea66280e05d666280e0600a8299e4df5a2c0e060679330e0602a09d9e4a0261104e1967933998a040931a20c6502049827666281027226091a0d0466281024c600345408126011620d566204983965020498270a83da20cc502049805679331409726111a08cc50261024c68bc419881260e5a20e76620498396793c540812609da20e166281024c682331409c409319e4d7662809844679331024c1c8659e4a6502049827600441404c2209d5f2f266204983960034540812609d5e4cc499c0ba396793b598a0300f1a2ecc50261024c67933140703016d9e4cc40930721667933158a026111a0af266281024c67934198a0409319e4cc40930720767933140702e8299e4dc66280e05d6003c998702e8c15e4a0409c04e05679331408126099a251066280984468b3314081260119e4e766280fa4c6662813a8126055a16f2662d0e05d688331027a260e59f4f2661c0ba396883314081260359e4cc6120498276883314081260f59e4cc501c0ba3068833140813c931a210666280984468840998a0381759e481260e44e2265020498270a811a12f266318fa4c66fb3140702e8559e4cc502549844688331409826111a08cc5020498086662813c812605599881260e42a05681bc99881260e5800f2662a94060584b314098261119e4cc409f8983967a3c998a040931a130766281024c60044198c5409c154081391c04e156883e998a0409319cecc5013088156883314070220119e4d540930722768842598a0381759e4a0409304e0560044198a0300f1612f266275024c68841994a040931a20cc63280e44c67939d024c1c89da20cc62a8102706883c9b2a026111a2ecc50204980467938540812609d9cecc502049804683281024c1389194070301744e15689bc998b4381819e4f166280e44c684bc9989e409319e4cc502049813600280e05d1385560ce566281024c600331408126021620a040930882766620498390a8359e4cc5a2c4e0606793ad9881260e59e4cc60a80ea4c683b3140812601999893409307215600330e0602a055400f266204982d58ac4198a0409319e4ec66281024c6883314081261258011066315024c57933168702e8559e4cc5a2c8e05e650204e44c138559e4813d130722767933140812608da20cc501308804676b318c81380559a2cc502049804666281027a260119e4a0409304e0d688331409e381759e4a0409307a276793554081260599e4a0409e498276833c9404c2209da04f2501c0ba27666280e0602a055800f26622d024c5793314081260b5998ad5013088156004418ca03a9315e4a04c13088276883318aa0409319f4cc4093072156883b59881260e5a20cc5020498006883c940702e89d9e4cc50204983767e3c998a040931a0ecc63281024c68842540813a9319e4cc501747815679280e05d13871a16f266280e05d66628098440a8499f4f250204982767934998a040931998a0381742a0f6883c99870301519e4cc38198ba546883318c8139131a12f2501c0ba276662810681380119dacc501c088156003c940601e09d620fe66281024c67931940722609da231066281024c60041d98a02611162cf266280fc4c67929d40812609d9a2cc501c0c05d676b318c8126055a12f2661c0c05466cb31404c220559e481260e44e2060034598a0381755e4e7661c8983967933102701c8119e4cc5a24ce05d67933168702e8e5a20cc409f8e039679331409a26111a20cc50204984367939998a040931800f26617478395793a998c6409319e4cc3817472346003317e8126055620a04f204ea4c679331409d26111a20cc501c89844668b314081391319f0f266204e03966628d4081260559e4cc50260c03c679281024c2489d998c650204982467933140932e8f19e4cc5017478396662810681260119dacc501308815679331024c1c8d5998bf50204981567933098441c8559e4cc5027898446501c0c05d138919e4cc51281024c600280e05d138915e4ed40930722767939d98a03f1319e4cc57280e05d676b31408126011a20c650204ea4c600331404c220915e4cc409307204679330e05d2d0e59e4ea6628098446793b59881260a5998a0381744e15688331027e260e59e4cc501c0c05c6003c99878260e55e4d5661c0ba3967abc998a040931a20a0409304e1560044140812608154081391304e24666281024c0200d9e4cc501c0ba0567931902722609d9e4cc5a2c8e05d6
  | 6, 1 => 0x3c99889409315f8f26628098446803c998a038175998a0409302a07666281024c0a8519e4cc40930720d6793311c81260c99e4cc409e498396833c9984c220e5a04f2661c0ba3967933192a02e8f19e4cc50204982c679331304c220e59e4cc5a1c0ba27683bc99881260e59faf2662809844679204e0441c89da20ed66280e05d666281027022011a20fe662809844650204982711055a20f2661c0ba39666204983919055a210f66281024c68841940812609d800f9662049839581b314081260559e4cc3a9307232684bc998702e8e59e4e766309024c6003c998a0431315e4cc61a81024c67937198702e951800f266180783958828130812609d9e4cc5017478276793b5989e409319e4e466281024c679281024c1909d998a0409f89815688331404c2210d9e4a0261104e2467cb314081260e59e4de66280e05d68bc4198c6409c19e4cc5024cc03c67933140702e83da12a04c204982767933140601e0e59e4eb50204ea4c67939598a0261119cea0409304e1567920498441c89d998a04093088046662811c8126055a2f1066279024c679331924c220e59e4ef662d0e05d6883314081380e19e4df661c0c030667b314081260559e4cc5fa04982d68b44198a0261119e4cc63280fc4c6793317ebd40931a2f1066280e0446883c90275260e59e4cc51a81024c68bc4198c6409319e4ed501c0ba27688331409d409319fcf25013088276793315ea0381759e4cc261107227673b31407238055a20cc50130884267933140702e811801106ca809844579331407022059a1ef2502049827688281024c13811a20df66280e05d684bc9988e409319e4ed661c0c054688331024c1c8559e4cc6320498166793a598a0409c19e4e3662049839679330e05d2a14da20cc50204983867f3c99881260e5a271066280e05d684b31024c1c8559e4cc501c0c05968bc4198a026111998a04c204980568839d98a0261119ced166281024c60033168702e8555e4c6409304e22679330e05d2b8e59e4cc26110723668833140702e971940812609c401568bbc996a0409319cecc501c898156662d140702e855a20cc61a810270679331404c220599e4cc391308839681bc998c640931a20a038180ba2768833182a0409319e4e766280f24c66631902701c8559e4df64a80e05d60044140702e89d5e4cc55280ba3c600331405d1e0555e4cc53281024c6883314081401319e4e966281024c679330e05d1c8c19e4ed66309024c688331407a26111a0ccc409e8983967928102752601180110661c0c054566204ea4c1c8559e4cc501b4c05d6792809844138899e4cc261107232600330e0441c8555e4a04ea0498276883c998b438175a20a0409c898276003c998a0369755e4cc50180ba316793bd98a0381759e4a026110842768b3c99881260e5a0f0666281024c6003c998a02e8c5620cc501c0c054681bc998a0261119e4df501c0ba276883315aa0261119daa0409304e1560033102701c811598a0381107215684bc998b4381759e481260e44e156883e99881260e59e4a04f2049827666281024c0a811a20cc50260e05d68833186a040931a20cc63280fc7067933140812605da20ed66279024c666319024c1c855a20f266280ba3c67933168702f0c1998a0409c072046003c9becc381515e4a0431304e22684b314098381759e4cc56a80983d67939d404c2209da08f26620498396793318c75260e5a12f266280ba3c666281024c0a845a20f2661c0883967937d98a038151800cc26110721557939d98a0261258011066309024c5883b598c6409319eef266281024c68836598a026111998a0261102a0d68bbc99881260e5998a0261107a156662812e8126055a12f2661c0883967930540812609d9e4eb662809844679330e05d2a055998a0499308815600331024c1c811598a026110721568833184a040931a20cc50204983a6883318ca03f1319e4a03d130882767933184b940931800f238180a82757936598a0260f5a12cc63301024c666281024c1c811a00f2661c0c05468841940813a9319e4cc409307229679331024c1c8dd9e4cc63204980f68828130813a931a20ed66280984467933176a040931a20cc501c0ba04676b4598a04093199881381107215679280e0602a09da20f26613088396793309844200e59e4ad50130882768b33140813f1319f4f240930722767928130702e89da12f266130883d6793314081260259e4cc409ec98396003c940862609d5e4cc409f49839684bc9984c220e5a2310662049839673a81027526055a20cc5020498016793315a81260e5998a04093064156843c998a0409319e4cc501c0ba1c67933126702e951998a0381742a12679330e05d2a0e5a2d1066204e039679331404c2203d9e4a049a04981665021d024c138919e4a0261104e20679331407022011800f2661c0bc30583b31407030175800f26120498275793c198c2409319e4ed63204982768842540812609d8010766280e05d5792049839138919e4d9501308827685bc998b438179998812611072156883c598a0409319e4cc4093072206793959881260e59e4c25020498276
  | 6, 2 => 0x793b598c63c9319e4ed5024c9844668b314081261119e47030174722767c3c998a040931998a0409302a0c666280e05d2b855a2ef266280e05d679204e0391909d998a038180ba046793318281260e5800f2381747227579331408126045a2f1050204982767933098441c8a5800cc501c0ba045882810275260e59a0cc502049815666281024c020099f4f266319024c666280e05d0a829a0cf266280fc4c6003c99870331755e4a0409444e22666280e44c220559e4a0409304e19679330f44c220e5a20cc50239024c681bc940813809d9e4cc38174a82767920498391b09da20d1502049804679280e05d1c89d9e4ed662d0e05d679281024c138599e4813913072276793314081260959e4cc501c0cc5d666281027226011a210966204e039679281024c1381da0ef26628098446883ad98a0409319e6f266281024c67935d98a0409319e4cc569308839650204984413891a20a0409e8982767933130702e8e5a2ccc502049815684bad98a0409319f4f26628098446793b598a02e8f19e481260e4642767933140702e96d80081380e44e155793317e8126055998a040930441568944198a040931a06f25020498276793b59870220e59becc5a1c0c015650204e03913855a1ef266280fa4c679281027e2609da2109662049839600281027526011608cc502049815666239024c1c8559e4d96613088396663194075260559e4a0381744e2468833102701c8e19e4cc52a81024c666281024c0a84d800f250204a22750044198b4381755e4f166280f24c66ab31408126055800f266280ac445793318493409319e4cc61204983968833140812603d8011066281026e5003c998aa5017562ecc50204981567933598a0409c19e4a047204982768839d98a03913180081260e44e1558833168a038175a20f250204982067933192702e8e59e4cc501c898196883318c81380e5a20f2501d498446793b5984c220f5940812609c2a0d6793b5989740931a18cc63281024c6793315aa026101a12cc6320498156883c9b2a040931a12f2409c0722768833142a0409c18011066280ba3c5793ad40812609d9e4ed6613088396793317e81260e594081260e44e156004119881260e5612f266318ea4c666281024c148559ecf25020498276883313c81260e59e4cc50204e01b6004419870220e5620cc409307238688331404c22055998a0261108015683331024c1c8559e4cc502049818679330e05d1c89da08cc5020498396793314075260a5998a0409f498156883314070220e5a20f240930722767933598a040931800cc38174a815584b31404c22055a20cc501c0ba5a6003c9988a260e5620cc6320498396662810a8126055998ad50204981568833140813893199881260e42a0f684bc9024c1c89da20cc50a81024c67935998a02e8f19e4dc66280e060666280e05d2a055a12cc5020498046662813c81380119e4cc5022898396003c968702e89d62f1066280e05d684bc99881260a59e4f166204983968833188a0409319e4d366281024c67933140812606d80110661308839579281024c1383d800d166204983958841998a03f1319e4cc63204982267939d40722609d9e4cc3817472366792d140702e89da20cc50130883d68b44140813a9319e4cc501c0ba166883314097409319e4cc63280fa4c666281024c100559e4c6409c0722768bbc9989e40931a20f2661c0ba54666319408138011a20cc501308839668b314081260e59e4cc301747231666280ea4c22055800f2501747827583b3140813d1319b2cc5020498156003c9985d1c8c5400f2662d0e054588331408126009a12f2661c0ba54679331689838175a2ef266280e04467935598c640931800f23811072275662813c81260119e4a0381744e226873c998a040931800cc501c08804580bc998a0381759e4cc5017472316792809844138559e4cc50130882268bbc998c640931a20cc409c08839600204983913891598c6501308815679280e0441c89d9e4a0409304e04679280e05d2d09d9e4cc5020498066662049839138559e4cc50260ba3c66628102700b05594081260e44e246823c998a026111a20a0409f898276793311c4c220e59e4c640930722768bc4140813a931998c65020498046793314081260e1a0ecc50204f84c6793314096381759e4cc4093072056793311481260e5a26f266280e05d666281088126055a20cc50204983267935598a0261119f6f266280ba3c6793859881260e5a2ef266280984467933162a038175998703017472156003c898441c89d59881380e46415600331404c220116311066281024c6793317ca040931800cc38174721557933192b438175a2ee866281024c688331024c220e59e4a0261107a27684bc998c6261119e4a04ba049827686c1d98a0409319e4cc501c0ba5c679280e44c13881998a0409303215653a81024c138919e4a026110722767933186a0409c19e4eb66280e05d679281024c138959e4cc5e204983966628126702e8559e4e4662810270666280e05d1c8559e4cc5018078156003c99881260b15e4a0381804e1c666281024c0b055998813913072156
  | 6, 3 => 0x88331408126115a21096631902706004414075261115fcf250204982767c3c99881260e5a20df662d0e060600441b2a040931612f2662fd024c6803c998a038181a12a0409304e1567933192a0300f19e4cc50204981a683b31408126111a20cc47204983966628098440a81d9e2cc502049815688425989e409319e4cc261107a396793b54093381759e4ed661c0ba546884199881380e5998a0409f8e004679331264c220e5a20d566281024c6792049839138599e4cc38198ba39684c1198a040931a1cf2662fd024c679280e44c2209da210966280e04466328102701385580110409307227579281024c138999e4cc501c0ba5966620498391a0559e4dc661c0c0546793b58cba409319e4cc50180782768842598c6409319f4f2661308839683281027a2609d9cecc409c07215670b31408138055a20a0409307227683bc998a0381759e4df64ad0e06068741198a0409319e4cc502049814600280e044138555e4cc63309024c6883314081260a5a2cf2502049827666281024c22091a210666204983967d3c998a038175998a0409f898046883318a813f1319e4e7409d498396883313081260e5a20cc50204fa4c684bc98c813809d9e4cc59a80e05d6003c998c22611140110661c0ba545793310278260e59e4ed6631898446793318cbf40931a2109662809844688331409e38111a20f266280da5d663281024c138559e4df5a1c0c02766ab31024c1c8559e4e366280e44c68b44198a03f131998a0409302a056793318481260b1a20cc56a81024c6793309849220e59e48e40930722768bb31409e409319cecc40930721567933184a026111a20cc409c0720468833140702e9519c2cc5020498156793311881260e5a0cf266280fa4c6833c902701c89d800f2662fc984450040598a0381755e4d5502049827600280984413855608cc63281024c6003c998a040945400f26c2809844576a81268126055a2ef2502049827684bc940702209d9e4cc5fa809844600281024c13811400cc50204980658831974a040931998bc502049815679281024c1388d9e4d366204e03968839598a040931998c6409302a0f684a81024c1389180104662809844584bc98c812609d800f26ea80e05d57933d98a040931a20cc50278984468836598a0409319e4ed661c0ba39666281024c1e8559fcf2661308839666281027926055a0ccc50130881568133140702e855a20e766280fc4c679281024c1489da1ef2662049839688331024c1c8119e4f066281024c683b3140812605594081381104e156883c9404c2209da0cf24093072276883314083409319ecf266281024c683331408126011a20cc501c0ba156883314070301719e498409307227666281308126011a20cc632809844679281027d2609d9a2cc63281024c66628098440a83d800f238174a827584bc9404c2209d9f4cc5020498156803c998702e951a12cc501c0ba1567934d9881260e5800cc50180781557d3314081260159e4ad50204982767938198a040931998c6501c89815679330e0601c8c199881260e42a12679280e05d2a09da12f266204983d688331409f40931800d16628098445793318ca03c9319dacc409c0721568833140812600d80107662049839579331687030071a20cc38180ba396003f598a026111598a150204e00468833102701c8c994081261104e1560044198702e8e55e4cc501c0880567933098441c8d19e4cc4c1c0ba54663281024c138919e4e5502049827688331408126065a20f26631502706793318c8126015998a0409309215688331024c1c8d99e4ed66239024c68833140702e8e5a20f266280c03c67936540812609da20cc5020498166883310272260e59e4cc5a2c0e05d67938598c6409319e4cc26110843968833140812601da20a0409d4981560028098441389162d1050204982767937d98702e8e5a12f266280c03c676b31024c1c8559e4cc501c89829679280e05d13855998a0261104e1567933140702e8899e4cc4093072386793314081260d59eaf2502049827679331408126021998a4502049815679319404c2209d9e4d8662809844666285408126011a20cc4093072326792810e812609d9e4d5661308839600331024c1c8915e4cc501308805679330e0602a0559e4d46620498396663190272260559e4ea66204983967939d984c220e5998a0409c8e0046883c998c5409319fccc50204981568840d98a0409319e4e166280984467937598a0381759e4cc649c0ba54666281024c1c891a210965a81024c6003c998a03c1315e4d566280e05d6004410275260e5620f263280ea4c67933142a0409319e4cc55a8098446
  | 7, 0 => 0x39d98a0409302ac0088331408138011800f26620498441cb0020cf250204e027684bc9cecc50204e0ef266281268126111de4cc5020498441cbbc9dacc501c0c05d7003c9dacc501c0bac007f3c998a026111a2f10793314081263c41e4e766281024c70043de4cc5020498c00883314081260118010679281024c13b425e4cc50204fa7078bc25e4cc5020498f097939d98a040931c00f250261024c13b3c9dacc50204e44c70044198a0409c8e0c0066281024c0a849800ed6628102700ab000010766281024c50044198a038180bac000044198a038175612f266281027d263801e4cc50275024c60044198a0409c898c0079331404c22109800f26fb3140702eb001dacc5020498156003c99881260e42ac0079331409e40931a06f266281027226380000cc5020498245793314093409302aef266281024c1c855c00f2753314081263001e4a0409c8e0276003c9cecc5013088cf26631940813d131c0000882810275262801e4a038180ba276883c9dacc5020498e007933182a0409318000079280e05d13ac19e4cc5020498277793314098409304ee0079331407a26111a12f276b314081263801e4cc49a049839600001e4cc38180a8a007928102722609d800f276b318c8138300221096628102706003c998a038180a8c00793315aa0261119e4cc50260e0602eb801f4f26620498396003c998a04c1c0bad107933140813f1c1c000050204e0270aac19e4cc50204e44c7003c9dacc501c088c00003c998c240931400f276b318c81263002210966281024c60044198a04f204e0c007936598a026111800f26630940812633c9dacc63281024c7883c998a0409f898ef266325407030175c0000793317e8126280000a0409304e155793318cc05020498e007933192a0381758011066319408138300212f250204e0276003c9dacc5013088c00793317ea04093180000823314081262bc998c950204e44c70044198a04f20498c000044198a0381115e4cc501c0c05d13b8020ccc5020498156003c998a0381744ec00883c940812609d801106631940812633c998a0409c898277793b598a0409c088e0066281024c0a83d8010979281024c13b001e4f166281024c60000220cc5013088b10833c998a040931c000068b314081262801e4c650204e027684c19e4cc5020498e0079331408138015800f26620498391a3001e4e766204e0396003c9c2cc50204e0cf273b31408126055de4ed66281024c223bc998a0409307234700001e4a0381104eaf273b314081380e5c011066281027022300000a0409304e245833c998a04ea0498e0066281024c13855800cc50204e4700ab001e4c65020498276833c998a0409d498e00793559881260e5800f266281024c02b3c998a04c204ea4c7003c9cecc4093072c007938598a040931a20f266281024c02380198a038180ba15600001e4a0261104ea000033140702e8555e4e766281024c1cb80220cc5020498446003c9daa049a0498cf278bb598a040931c00f2662f140812633c998c650261024c7883c998a0409c8e0e0066281027226055800f266204f44c1cb001e4cc50204980d6003c998a0409307ad097933140812609dc00f26628102792630020cf2662809844600409e4cc501c0bac00793314098261119e4cc5024d027a2638020ef266281024c67933140813d13072f1079331407030175c00f250204e04413b00220f266280e05d684bc998a038180bae007d3c998a040931801097933140702eb00000f266280c03c5883c998a0409c898e00793318ca0391319e4cc64b194081263801e4ed66204e0396793b598a0409302af0979331408139131de4ed662810279383801e4a04093088276003c998c95013088c00793314081261259e4cc63281024c13b80220f250204ea4c6003c9dacc4093072cf266281308126111c00f266280984413b3c9dacc50204f24c70000220cc409c072af276b314081260e5c011066281024c0ab001e4cc63204e44c6003c9c6cc5020498c007f3c998a040931801106628102701cb00212cc5020498156793318ca0409c898e007933140702e95da1f09793314081263801e4cc501c898446003318ca0409c02ac00004419881260e55e4cc64a81024c223c19e4cc65281024c70041998a0409e898d1084bc998a040931e20f2662813c8138380220cc50204983960033140813a9302ac0000331407022055401167933140812630022ef2662810270600001e481380e44eaf266281024c2209dc0000662810270022801e4a0409304e156003c998a04093044c0084bc998c6409c1a20f266319408138380198c65020498156003c9becc5a1c0c0c007928102701c89d80104793314081263001e4cc4720498396003c998c6501d498cf276ba198a040931e20f2662813c8126380220f266280e044600419e4cc409c072c007935598a040931800006628098440aac25e4cc50204ea4c70045de4cc5020498c0084bc998a0381118000079204983913ac19e4cc50204e03977939d98a0409e898e000033140812601140109793318c81263441e4cc63281024c7003c94081260e44ec00793314081260a5a12f266319408126380198a0409c08815600441e4cc5013088c0079331404c221018010679331024c1cb001e4cc4c20498396003c998a0409f498c00003c998702e9514010979331404c223419e4cc5024d024c7833c998a04093072e00793315aa040931800f266280e05d2a30022d106628102706793318ca0409d498f1079331408138111c00f250204982712300198a040930881567933140812609c2ae0079331408126081800f272b314081263425e4cc50204e0447003c998a03a93088c007936598a040931800f266325024c1cb45de4ed66281024c7793b5cecc5020498e008b44198a0409319e4cc501c0c05d0abbc998c950204983970045e20cc50204e0c007933140702e855a20f266281024c223801e4cc6328098446
  | 7, 1 => 0x1e4cc4093072276003c998a0409c02ccf276b3140813d131e12f266281024c223bc998a0409c898157793314081260e44eef270b31408139131c00f2661c0c05d1cb001e4cc409c07232600001e4cc3817472a008bc4198a0409318011073b3140812633c998a0499c0c05d7003c998a04093032cf266280e0602e8e5c0103793314081383001e4cc5024ce05d6003c99881260e46cc007933140702e8e5800f266281024c0b3001e4cc409c898396003c998a0409300ecf266281024c1c8d9c011066281027a263001e4a0409304e226003c99881260e464c000033102701c8555e4cc632e9408126380206f266281024c6793314081260e464e006628102701c855800f266281027e263001e4e7502049827600441e4cc409c072c0079331408e40931800006620498390aa80198a0409302a0d600425e4cc409c072d10793314081380e5c00f275b31408126300198a049a0498156003314081260e42ad0979331408126015c00f250204f44c13b3c9cecc50261024c7793b598a0409302cef273b8998a040931c00f273b31407238300220ed66281024c600441e4cc4093072c0084bc99881260e5a20f266281024c1cbbc998a0409d49815700001e4cc5a1c0bab0979331409340931e12f266281024c1cb801e4cc50204980f6003c940812609c40c007939d98a039131800f2662810270023001e4cc5a280e05d60044198a0409f8e0c00793318c81380e59e4cc63281024c0ab80000f266280ba3c584bc998cb5020498e00793310275260e5a0cf276b31408138380000f2661c088395003c998a0261102acf2662810275260e5c00f276a81024c13b001e4cc501c088396003c998a04093008c007933140702e9698011066281027e263001e4cc63204983967939d98a04ba0498ef266319409340931de4cc63281024c1cbbc998a0409e898277833c9dacc5020498e00003c9984c220e55e4ed662813081263801e4cc50130883d6003c998a04ba0498c008841998a0409c19e4e7662810272263801e4cc5024c98446003c998a02611072c000044140812609d400e76628102700ab001e4cc409c088396793314081261102aef2662810270220e5c0110833314081263001e4e750204ea4c60044198a04c20498c00793314081260c9a2d1079331408126380212cc50261024c6
  | 8, 0 => 0x1e4ed66281024c60044198a0409c14011066281024c5003c940813809d60cf26628102706003c940812609d60cf266281024c6793314098409319e4cc64a81024c67933140812609d9e4cc50204e470679331407030175800f266280e05d579331408139131800cc50204e0155883c998a0409c1800cc502049815584bc998a0409c1a20f266281024c684bc998a0409319e4cc63281027067933140813a931800f266280e0445793318ca040931800f26628098445793314081381119e4cc5020498446003c99881380e55e4cc5020498156793314081380e5800f26620498395793314093409319e4cc50204983967939d98a0409c19e4e766281024c67933140813d1319e4ed6628102706
  | 9, 0 => 0x1e4cc50204e0af266281024c5
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcccccc0ccccccc00ccccc0c0ccccc000cccc0c0ccccc0000ccc0ccc0cc0ccc0ccc00ccffcc00cccccc00cc00c3c3c3c3c0f3c0f3c0c0c0c0c0c0c000aaaaaaaaaaaaaaa0aaaaaa88aaaaaa00aaaa2200aaaa0a0aaa22aa00aa0aaa0aaa00aa00a8a8a8a88f8f8f8f8f078f078d058dff8d058d058a8a8a8a8a028a0288888888880088ff8800880077777777777777007777707077770000777077707707770777007700757575757272727270707070707000007000700055f555f555d555d5555555ff555555f5555555775555555555555500505050503f3f3f3f3f333f333f0c3f0c33f333f3333333ff333333333333330033330000330333033300330030333033303030f03030303022222222222222000f0f0fff0f0f0f0f0f0f0f000f0f0c0c0f0f00000f0c0f0c0f000f000d0d0d0d0c0c0c0c0a0a0a0a07070707050505ff05050505030f030f03030f0f030303ff0303030f030303030202020200ff00ff00ff00f000ff00cc00ff000000fc00fc00f000f000cc00ff00cc00cc00c000c000aa00aa008800ff00770077003f003f003300ff00330033000f0f0f000f00ff000f000f0000ffff0000fff00000ffcc0000ff000000fcfc0000f0ff0000f0f00000ccff0000cccc0000c0c0000088ff0000777700003f3f000033ff0000333300000fff00000f0f000000ff000000f0000000cc000000330000000f
  | 1 => 0xffff7000ffff3333ffff3300ffff3030ffff2222ffff0f0fffff0f00ffff0c0cffff0303ffff00f0ffff00ccffff0033ffff000fffff0000fffcfffcfffcfff0fff8fff8fff8ff00fff0fff0fff0ffc0fff0ff00fff0f0f0fff0ccc0fff00000ffccffccffccffc0ffccff00ffccf0c0ffccccccffcc0000ffc0ffc0ffc0c0c0ff88ff88ff888888ff77ff00ff70ff70ff70ff00ff55ff55ff33ff33ff33ff00ff30ff30ff22ff22ff0fff0fff0fff00ff0cff0cff03ff03ff00ffffff00fff0ff00ffccff00ff33ff00ff0fff00ff00ff00f000ff00cc00ff000000fdfdfdfdfdfdfdf8fcfcfcfcfcfcfcf0fcfcfcccfcfcfc00fcfcf0f0fcfcccccfcfc0000fcf0fcf0fcf0cc00fcf00000fcccfcccfcccf000fc00fc00fc00f000fafafafafafafaf0fafafa00fafaaaaaf8f8f8f8f8f88888f8f80000f888f888f800f800f7f7f0f0f7f0f7f0f3f3f3f3f3f3f0f0f3f0f3f0f2f2f2f2f2f22222f222f222f0fff0f0f0fcf0fcf0f3f0f3f0f0fff0f0f0fcfcf0f0f3f3f0f0f0fff0f0f0f0f0f0f0c0f0f0f000f0f0c0c0f0f0c000f0f08080f0f03030f0f00f0ff0f00000f0c0f0c0f080f080f030f030f00ff00ff000f000ddfdddfddddddddddd55dd55dc50dc50cfcfcfcfcfcfcf0fcfcfcccccfcf0f0fcfcccfcccf0fcf0fcf03cf03ccffccccccfcccfcccccffccccccfcfcccccccffccccccfcccccccccccccccc0
  | 2 => 0xfffffffcfffffff0ffffffccffffffc0ffffffaaffffff88ffffff33ffffff0fffffff00fffffcfcfffffcf0fffffcccfffffc00fffff8f8fffff800fffff0f0fffff0c0fffff000ffffccccffffccc0ffffcc00ffffc0c0ffff8888ffff7700ffff7070
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x4c605383a96f7a3d801a00be38310aec04600383a94f7a3d801200b6383100ec04200383a94f6a1c80120032383100cc04200383a94f6a1c80120032383100cc4c605382a96d7a39801a009e30300aec04200382a94d6a1880120012303000cc00400383a80b7035801000b42811006c4c60520109675a3d001a00ae18210ae4c846fa0118235035003d84ecc801da674840520108235035001800ac08010a640040020108035035001000a4080100649196af83ba0a6004aa65c770e813d45b8087ab87b80ae08687258d70ec59d05b00000383a80a6004800000302811004800000383a80a60048000003028110048840029ee70dc240815839c0016bc718b040001ee60dc24081582180016bc2188040001ee60dc24081582180016bc2188040001ee60dc24081582180016bc2188040001ee60dc24081582180016bc2188840029e6705c240805038c00143c518b0000006c4090040015801800068c21008400286850d404081083940012a4718300000068409004001080100002842100040001ee60dc24081582180016bc2188ddf6fd82336d3a392a7fc7ced032debfd9f6fc0013211a312a7dc7cec002de37d9f6fc0013211a312a7dc7cec002de3759f6d40003211a312a7c43cec0028e3484002982304c2008000384001030508b8000280010000000000184000000500304000182204c20080002000010300088c806f80010200000002d8448c000da0300000000000000000000000000000000fbfffe7ddfb3dff7fffdffffefcfff7733f9067dcf93dff7ffd07bb72fcf257422a9067dcf93cfd6f7d039332fcd255420a10674cf11ce92a7502912244c05543359067dce93d5f7fdd07ab52fcf2564fbfefe795fb35f757afdf7efcb87ff77335806794e93557578d072a50b8725647bffd67dcfb3dff7fffc7bffefcfaf74a2092a7ddc92c5c6d581bc312fcd71432209027dcc92c5c6d58038312fcd214020010274cc10c48285002810244c0140220802794c924544508030210b8521407bffd797af2bfbf7ef7c6bffed5b8e7c7bffd793af2bfbf7ea7c63ffe9538e7cfbfffe119f23dbf7ea7de7ffe943de777bffd6118f23dbf7ea7c63ffe9438e74fbfffe119f23dbf7ea7de7ffe943de777bffd6118f23dbf7ea7c63ffe9438e7433f906118f03dbf7ea5063b729430474220902118c02c1c6c000203129410040fffffc7c57f59ffb7fffffcfd7eeffb7b3dfac7c569195f37ff5ffc5c7cef5377f78547847f51f7978da728f13a62fa4b39fadfef698a5c2ffe5ff51e7def51bfb9ffc7c56b085c27fedff49c7ceff13b39fac7c569085c27fe5ff41c7cef5133399047c469085c27fc07b0107ce2510208104744610848227402900044c0510b39eac78569005407ae5f741c386f513331804784690054078c0720103862500a28fa87c549085c257a5bd41c7ccf1132209007c449085c25580380107cc21002209007c449085c25580380107cc21008000286c5090040015819c00068c71030000006c4090040015801800068c2100ddf6fc0013651a392a7fc7ced022deb7ddf6fc0013651a392a7fc7ced022deb715f0040003451a392a524386102204b44ce0540003651a39225a018e10200eb404a0040003450a1822520102102004945d70540003651a39285a428e10220ea4115004000201103128504284000204245df6d40003651a392a7e43ced0228eb44c60500001651a39001a008e10200aa484002800104400080003840010205083d9f6fc0013211a312a7dc7cec002de37d9f6fc0013211a312a7dc7cec002de3759f6d40003211a312a7c43cec0028e34ddb6fc0013640a082a6fc74ad022de93d9d6fc00122010212a6dc7ccc002de33d996fc00122000002a6dc748c002de13d996fc00122000002a6dc748c002de139196ac00120000002a65c740c002d41380002800100000000001840000005003cca7f986b16caa8a872f8d5af478da9b04a10186a14caa8a87020912347800984ca15186a16caa8a870a091a34780a9804a10186a14caa8a87020912347800984c215186a16caa8a850a081a34780a8800010186a008a0828500081024580008cc26f982b16c2a08802f845af030da8b4c205182a16c2a08800a001a30300a8800000182a0082000800000102010000884002986304c200805038c001438508bcc06f982306c2008002f8448d030da8bc8a7f80491208a82872d8d5ae448da13cca7f80411648a8a072f8d4ad468da93c887f80410208082072d8d48c448da138087a8041000808207258d40c448d013ddf6f80011641a290a2fc7ced022dab3cca6f80011640a08022f854ad020da93cca6f80011640a08022f854ad020da93db5ef80910a2116558add6edcb83fa231358000900821165588052a50b8320205b58500900a21165588852ad0b832a201358000900821165588052a50b8320204a48500900a21165508810ad0b812a20ca0ef80910a2014450ad9469cb81fa030208000900820144508010210b812000c846f80110221025002d84ecc801da234840500100221025000800ac08010a2000000001000200040000002008010000c806f80010200000002d8448c000da03db5ef80910a2116558add6edcb83fa23db5ef80810a0116158add6cdc382fa23db1ef80810a0014058add649c382fa03931ea8081080014058a5d641c382f003d956f80010201021082dc6ccc002da23d956f80010201021082dc6ccc002da23c806f80010200000002d8448c000da030000000000000000000000000000000048005000002000000008000800000a008006a8001000000000258440c000d003c806f80010200000002d8448c000da03
  | 1 => 0x26a907ffefdfefdef7d239333ffd25dcb7bfaffeffddefdafff7ff53f7fef5df37b907feefddefdaffd27b1337fe25dc26a907feefddefdaf7d2391337fc25dca4a12ffeffddee9ab7d3bd1236fc75dffdf7fff6ff7dfebbaf7fefdef47edfff35f107f6ef5dfebbaf526b96347e05fc6ce157f6ef7dfebba75a299e347c0ffcb5b7aff6ff5dee9aaf77ef52f47ed5df24a107f6ef5dee9aa7522912347c05dc6ca157f6ef7dee9aa75a291a347c0fdca4a7aff6ff5dee9aa777ad52f47cd5dfeca7fff6ff7dee9aa77fad5af47cdfdf24a107f6ef5dee9aa7522912347c05dc7f7957ffeffffffffdda7abf3fff2fec377907ffefdffffffdd27ab73fff25ec375907ffeedff5fffdd27ab53fff25ec375907ffeedff5fffdd27ab53fff25ec335907ffee9bf5f7fdd07ab52fdf256c335907ffee9bf5f7fdd07ab52fdf256c335907ffee9bf5f7fdd07ab52fdf256c220907ffee9be5d6f5d038312fdd254c204107f7ee1bf4b7a55028b42c5d056c200107f6ee19e492a5502810245c054c7f7857fbefff7f7df8da72bf3bb72fec377807fbefdf7f7df8d272b73bb725ec377807fbefdf7f7df8d272b73bb725ec262807fbefdf6f5cf0d230333bb525cc6c6057f3ef7f7e3da05a20be38350fec242007f2ef5d6e18a0522012303405cc335807fbee9b7575f8d072b52b97256c200007f3ee1b6414a05020302815054c375807fb6edf757d78d272a51bb725ec240007f26e5d641820522000103405cc33f9067dcf93dff7ffd07bb72fcf25743359067dce93d5f7fdd07ab52fcf25643359067dce93d5f7fdd07ab52fcf25647bffd679cfb3dff7fafc73ffebc7af74b3dfae7d5e93d5f77ff5ffe5cfcff57733d9067d4e93d5f77fd07ba50fcf25743359067d4e93d5f77dd07aa50fcf2564b3582e7d5e9355757dd1fea50f8f7567fffefe795ff75f7d7afff7efdba7fff737f806794fd75f7d7ad273a71ba725f47f7856794ff75f7d78da72af1ba72fe4b3deae795e9355757af5f7e5cb87f577fb5efe795eb3557578fdf6edcb87ff67335806794e93557578d072a50b8725647b5856794eb3557578d872ad0b872f64b35eae795e93557578f5f6e5cb87f567fb5efe795eb3557578fdf6edcb87ff67335806794e93557578d072a50b872564220806794e93455470d030210b852544204006714e135435205020a408050564200006704e11441020502000000405447fffd7ffeffffffffffe7bffffffaffc37f907ffefdfffffffd27bb73fff25fc6e6953ffedffffffd59a38bf3ffd2bec266903ffeddfffffd59238b73ffd21ec6e6953ffedffffffd59a38bf3ffd2bec266903ffeddfffffd59238b73ffd21ec262903ffeddfefded59238333ffd21cc6c6153f7ed7ffebf851a28be3c7d0bec242103f6ed5dee9a85122812347c01cc224903ffec9bf5f7d59038b52fdd216c204103f7ec1bf4b7851028b42c5d016c200103f6ec19e49285102810245c014c6e6853fbedff7f7dd09a30bf3bb52bec262803fbeddf6f5cd09230333bb521cc224802794c935575509030a50b852164220802794c934554509030210b852144a6092bfffcdee5ced583bc313ffd71cb260903ffecdee5ced58238313ffd21c8260903ffecdee5ced58238313ffd21c8a4012bfefcdce48a9583bc1036fc71cb260903ffecdee5ced58238313ffd21c8240103f6ec5ce48a85022810347c01c8240103f6ec5ce48a85022810347c01c8260803fb6cde654c508230211bb521c8220802794c924544508030210b85214022a907ffef9befd6f7d039332fdd255c335907ffee9bf5f7fdd07ab52fdf256cb39faffffe9ae5c6ffe5ff71efdff55b228907ffee9ae5c6f7c039312fdd2558331907ffee9ae5c6fdc07a312fdf2548a2092bfffc9ae5c6d581bc312fdd714ba0012bfefc98e4829581bc1026dc714ba2082a7d5c9245445581bc210f8d714326a903ffeddeefced78239333ffd21d86e2953ffedfeefced58a383b3ffd2bc8a28fabfffc9ae5c6d7a5bd71efddf15b335903ffec9af5e7dd807ab52fdf21686a4953ffecbaf5e7d58838bd2fdd2b68b31fabfffc9ae5c6dda5fe71efdff14bea0ffbfffcbae5c6d5adbc79efddfb4b220903ffec9ae5c6d58038312fdd2148220903ffec9ae5c6d58038312fdd2148220903ffec9ae5c6d58038312fdd2148200103f7ec1ae486850028302c5d0148200103f7ec1ae486850028302c5d0148200103f6ec18e48285002810245c0148220903feec98e5c2d580381127dc2148f957fbf6fc38f4a38d2deedce45edb6b200103f6ec18e48285002810245c0148220803fbec9a6544d08030312b952148220803fb6c9a6544508030210b9521482209027d4c92c5c6558038210fcd2140eeaefa795df64f4c52afb56bdba5fbd3220802794c924544508030210b8521407fffd797af6ffbffef7e6bfffd7b8efc7fffd793af6ffbffea7e63fff9738efc7bffd6118f23dbf7ea7c63ffe9438e74224902118c03d1f7c01020b529410064ddf6ff83bb6f7a3daa7fc7fef833deffddf6ff83bb6f7a3daa7fc7fef833deff4ce05783ab6f7a3da25a01be38310efcddf6ff82bb6d7a39aa7fc7def032deff5d705783ab6f7a3da85a42be38330eecddf6fe011b675a3d2a7fc7eed823def791d6ae011a0350352a75c7e4c803d4774ce15387a96ffabf871a09be3c790afc4c615387a96ffabf851a08be3c790aec5f78538ba9ef7b7dd89a52bf3bb32aec4e68538ba9ef7b7dd09a10bf3bb12aeccc66fb83b96f7a3d803f84fef831daef4c605383a96f7a3d801a00be38310aec4c605383a96f7a3d801a00be38310aec04600383a94f7a3d801200b6383100ec
  | 2 => 0x7ff957ffefffffffffda7bbf3fff2ffc37f907ffefdfffffffd27bb73fff25fc7ff957ffefffffffffda7bbf3fff2ffc37f907ffefdfffffffd27bb73fff25fcb7f92fffffdfffffffd3ffb73fff75ff37f907ffefdfffffffd27bb73fff25fcb7ffafffffdffffffff7fff7fffff5ffffffffffffffffffffffffffffffffff37f907ffefdfffffffd27bb73fff25fc6ee957ffeffffffff7da39bf3ffd2ffc26e907ffefdffffff7d239b73ffd25fc6ee957ffeffffffff7da39bf3ffd2ffc26e907ffefdffffff7d239b73ffd25fc26a907ffefdfefdef7d239333ffd25dc26a907ffefdfefdef7d239333ffd25dc26a907ffefdfefdef7d239333ffd25dc26a907ffefdfefdef7d239333ffd25dc26a907ffefdfefdef7d239333ffd25dc6ce157f7ef7ffebfa75a29be3c7d0ffc24e107f7ef5ffebfa75229b63c7d05fc24e107f7ef5ffebfa75229b63c7d05fc24a107f7ef5fee9ea75229323c7d05dc24a107f6ef5dee9aa7522912347c05dc37f907ffefdfffffffd27bb73fff25fc26a907ffefdfefdef7d239333ffd25dc
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x27f9fc02089a7c1800567cbf100139ec27f9fc00089a641800527cbf000121eca5fb7e80081c6626d15b38f7281123cc25f97c0008186400005238b7000121cc03e99c02008a5c1800567c3e100019ec01e91c000008440000523836000001cca7fbfe80089e663ed15b7cff281123ec27f9fc02089a7c1800567cbf100139ecaffbffdf98be7efedb5f7cffbdd1bbeda7fbfe82089e7e3ed15f7cff38113bec27f9fc00089a641800527cbf000121ecf47f66a06f55a327f5bbbbf16a3f675abc7b67ddf934a2e6fb3b38f1adf9e359a47b668008142226d11b38f1281123482479640008102000001238b1000121487ffffd626fdffdddb5ffffbfd6bf7dff7ffffd606fdfe5ddb5fbffbfc6bf65ff77fffc226fdffd1db5ffffbf523f7dfe77fdfc206fdbe51924f2ffbf422f65fe51ed1c206749c50124f2bb36422e45de53ed9c2267cbdd1924f6ff3e522e5dfe77fdfc206fdbe51924f2ffbf422f65fe77fdfc226fdbfd1924f6ffbf522f7dfe67fdfc200edb651904d2ffbf420725ee2ffbfd42089e7cdc915f7cbf949139ed77fffc226fdffd1db5ffffbf523f7dfe77fdfc206fdbe51924f2ffbf422f65feaffbffdf98be7efedb5f7cffbdd1bbed27f9fc00089a641800527cbf000121ec77fffc226fdffd1db5ffffbf523f7dfe77fdfc206fdbe51924f2ffbf422f65fe27fbfc02089e7c1c915f7cbf101139ecaffbffdf98be7efedb5f7cffbdd1bbed27f9fc00089a641800527cbf000121ecd80403fdf76183e36ea08340efeec613500400206741810124a08300422e4412980403ddf56182e26ea08340adecc611100400006541800024a08300002c4410c80403fd966103e34e808340efc68603500400206741810124a08300422e441240040020064101010480830042060402880003dd902002e24a000040adc08201d80403fdf76183e36ea08340efeec613880003dd902002e24a000040adc082010000000000000000000000000000000000000000000000000000000000000000880203dd902402e6db090040add082018002029d90240226db09004029508200880203df90241ae6db0d0040bdd09a01880203dd902402e6db090040add08201880003dd902002e24a000040adc082018000029d902002224a00004029408200000000000000000000000000000000008000029d902002224a000040294082005b84997ff7ebddd92ee4c70ed7eedcb75b84997df7ebc5d92ee0c70ec7eec4b74384982206cb5d1904c4c70e52061ca6d80603fdf76583e7ffa98340effec613d80603fff7659be7ffad8340fffede135804017df76181c12ea08300c7eec413500400206741810124a08300422e4412100400006541800024a08300002c4410500400206741810124a08300422e4412400400200641010104808300420604021800015df12080c02a20000085e8c011880203dd902402e6db090040add082010800015d902000c00a00000085c0800158040160674181c124a08300c6ae4413500400206741810124a08300422e4412db869bfff7efdfffffedc74efffedeb75384982267cbdd1924e4c70e522e5cb65384982067cbc51924e0c70e422e44b61384980265cbdc1824e4c70e102c5cb4118418006549c40024e08306002c44944384982206cb5d1904c4c70e52061ca64384982006cb451904c0c70e420604a603809802008a5c180044440e100018a403809802008a5c180044440e100018a45384982267cbdd1924e4c70e522e5cb6500400206741810124a08300422e4412880203df90241ae6db0d0040bdd09a0100000000000000000000000000000000500400226741990124a48300522e5c125204802267c3991924a4c708522e5c32d80603fff7659be7ffad8340fffede13500400226741990124a48300522e5c12500400206741810124a08300422e4412500400206741810124a08300422e4412980203dff1249ae6fb2d0040bdf8da11980203ddf12482e6fb290040adf8c2119002028261049a26f12d004038385a1010000000610080002020000000284010880203df90241ae6db0d0040bdd09a01880203dd902402e6db090040add08201880203df90241ae6db0d0040bdd09a018002028200041a26d10d004038101a008002028000040226d10900402810020018020142610498c4b12d000094b85811880203df90241ae6db0d0040bdd09a01980003ddf12082e26a200040ade8c2111800015ff12098c02a24000095e8d811980203dff1249ae6fb2d0040bdf8da111800015df12080c02a20000085e8c011520080226382991920244408522a5832980203dff1249ae6fb2d0040bdf8da1110000002610098002024000010285810ee12e3ff9ab63bffdb0d44c9ffd3ba23ee12e3fd9ab623ffdb0944c9efd3a223e612e2a20a963b3fd10d44c97a133a226610e0200a9221190000448942032022ae12e3df98b63afedb0d44c9bdd1ba21ac1263df98343ae6db0d00c1bdd1ba01ac1263dd983422e6db0900c1add1a201ae12e3df98b63afedb0d44c9bdd1ba21a612e28208963a3ed10d44c938113a20a412628008142226d10900c128112200ae12e3df98b63afedb0d44c9bdd1ba21c80003fd922003e34a000040efc282034a00817f92a219d90a044408d7c29823c80203ff92241be7db0d0040ffd29a034800017d922001c10a000000c7c28003ca0283ff92a61bffdb0d4448ffd29a2342008022028219190004440852021822880203df90241ae6db0d0040bdd09a01880203dd902402e6db090040add082018002028200041a26d10d004038101a000800015d902000c00a00000085c0800100000002000018000004000010001800
  | 1 => 0x11ed1c006549c40024f2bb36002c45dc59ed1d7df769c5c12ef2bb36c7eec5df51ed1c206749c50124f2bb36422e45de19ed1d5df569c4c02ef2bb3685ecc5dd59ed1d606749c5c124f2bb36c6ae45df53ed9c2267cbdd1924f6ff3e522e5dfe53ed9c2067cbc51924f2ff3e422e45fe13ed9c0265cbdc1824f6ff3e102c5dfc51ed1c206749c50124f2bb36422e45de99ef1fddf56dc6e6fffbbb76adfcc7dd91ef1e82654dde26f5ffbb76383c5fdc19ed1d5df569c4c02ef2bb3685ecc5dd11ed1c026549dc0024f6bb36102c5ddc11ed1c006549c40024f2bb36002c45dcefffffff9eff7fffdfdfffffffd7bfefeffffffd9eff67ffdfdbffffefd7a7efefffffff9eff7fffdfdfffffffd7bfef67fdfc200edb651904d2ffbf420725eeeffffffd9eff67ffdfdbffffefd7a7efe7fffea00edf673fd5dbffff6a1727ee67fdfc200edb651904d2ffbf420725eeadff7fdd9c7d66e6dfdbbbf7add5a7cda7fffe800cdf663ed5dbffff281527ec01ed1c000449440004d2bb36000405cce7fffea20edf7f3fd5dfffff7a173feee7fffea00edf673fd5dbffff6a1727ee67fdfc200edb651904d2ffbf420725eea5ff7e800c5d6626d5dbbbf7281527cca7fffe820cdf7e3ed5dfffff38153fec01ed1c000449440004d2bb36000405cce7fffea00edf673fd5dbffff6a1727eea5ff7e800c5d6626d5dbbbf7281527cc67fffc220edf7d1d95dfffbf52173dee27fffc020cdf7c1c95dfffbf10153dec77fdfc206fdbe51924f2ffbf422f65feeffdfffd9efb67fb4ed2ffffefc7a7ef67fdfc200edb651904d2ffbf420725eee7fdfebd9efb673b4ed2ffff6b47a7ee7ffdfd7dfffbe5d92ef2ffbfc7efe5ff77fdfc206fdbe51924f2ffbf422f65fe6ffdfd7d9efb65d90ed2ffbfc7c7a5ef7ffdfd606fdbe5d924f2ffbfc6af65ff77fdfc226fdbfd1924f6ffbf522f7dfe77fdfc206fdbe51924f2ffbf422f65fe67fdfc220edb7d1904d6ffbf52073dee77fdfc206fdbe51924f2ffbf422f65feefffffff9eff7fffdfdfffffffd7bfefeffffffd9eff67ffdfdbffffefd7a7efe7fffea20edf7f3fd5dfffff7a173fee6ffdfd7d9efb65d90ed2ffbfc7c7a5ef67fdfc220edb7d1904d6ffbf52073dee67fdfc200edb651904d2ffbf420725ee25fd7c000c59640004d2bbb7000525cc27fdfc000cdb641804d2ffbf000525ec01ed1c000449440004d2bb36000405ccaffbffdf98be7efedb5f7cffbdd1bbedaffbffdf98be7efedb5f7cffbdd1bbedaffbffdf98be7efedb5f7cffbdd1bbedaffbffdd98be66fedb5b7cffadd1a3eda7fbfe82089e7e3ed15f7cff38113bec27f9fc00089a641800527cbf000121ecadfb7fdd983c66e6db5b38f7add1a3cda7fbfe82089e7e3ed15f7cff38113bec01e91c000008440000523836000001ccaffbffdd98be66fedb5b7cffadd1a3ed27f9fc00089a641800527cbf000121ec01e91c000008440000523836000001cca7fbfe82089e7e3ed15f7cff38113bec25f97c0008186400005238b7000121cc27f9fc00089a641800527cbf000121ec25f97c0008186400005238b7000121ccfffffffffffffffffffffffffffffffffffffffdffffe7fffffbffffefffe7ff77fdfc206fdbe51924f2ffbf422f65fe7ffffd626fdffdddb5ffffbfd6bf7dffaffbffdf98be7efedb5f7cffbdd1bbed27fbfc02089e7c1c915f7cbf101139ec01e91c000008440000523836000001cc27fbfc02089e7c1c915f7cbf101139ec27f9fc00089a641800527cbf000121ecbc7f67ddfd75a2e6ffbbbbf1adfde759ec7f67fd9e7523e7df9bbbf1efd7a74bfc7f67fdff75a3e7ffbbbbf1efffe75bbc7f67ddfd75a2e6ffbbbbf1adfde759ec7f67fd9e7523e7df9bbbf1efd7a74bfc7f67fdff75a3e7ffbbbbf1efffe75b586d0560674181c124b2bb30c6ae455b7c7d65606f51a1c124b2bbb1c6af655bbc7b67ddf934a2e6fb3b38f1adf9e359ac7b67df98343ae6db1f38f1bdd1bb49bc7b67ddf934a2e6fb3b38f1adf9e359ee7be7fd9ab623ffdb1b7cf9efd3a36bae7be7df98b63afedb1f7cf9bdd1bb69ec7b67fd9a3423e7db1b38f1efd3a34bac7b67df98343ae6db1f38f1bdd1bb49ac7b67dd983422e6db1b38f1add1a349a47b668008142226d11b38f1281123482479640008102000001238b100012148a47b668008142226d11b38f1281123482479640008102000001238b100012148247b640008142004911b38b1001121480869055d902000c00a12383085c08149426984220282191900167c385202196a00690400000000000012383000000148a47b668008142226d11b38f128112348247b640008142004911b38b1001121482c79655d983020c00a1238b185c1a149347964026910b800203638b1102979582479640008102000001238b100012148affbffdf98be7efedb5f7cffbdd1bbeda7fbfe9f98be7e3edb5f7cff3951bbeca7f9fe9d98ba663a4a527cff2941a3eca7f9fe9d98ba663a4a527cff2941a3ecf7fffea26fdfff3ff5ffffff7a3f7ffe77fdfc226fdbfd1924f6ffbf522f7dfeb7fffe826ddffe3ef5ffffff383d7ffc53ed9c2267cbdd1924f6ff3e522e5dfee7fffea20edf7f3fd5dfffff7a173fee77fdfc226fdbfd1924f6ffbf522f7dfe77fdfc206fdbe51924f2ffbf422f65feb7fbfe82699efe3ef17f7cff38397bfcaffbffdf98be7efedb5f7cffbdd1bbede7fbfea20a9e7f3fd15f7cff7a133beeaffbffdf98be7efedb5f7cffbdd1bbedaffbffdf98be7efedb5f7cffbdd1bbedaffbffdf98be7efedb5f7cffbdd1bbeda7fbfe82089e7e3ed15f7cff38113beca7fbfe80089e663ed15b7cff281123ec
  | 2 => 0xfffffffffffffffffffffffffffffffffffffffdffffe7fffffbffffefffe7fff7fffea26fdfff3ff5ffffff7a3f7ffef7fffea06fdfe73ff5fbffff6a3f67fe7ffffd626fdffdddb5ffffbfd6bf7dff77fffc226fdffd1db5ffffbf523f7dfe7ffdfd7dfffbe5d92ef2ffbfc7efe5ff77fdfc226fdbfd1924f6ffbf522f7dfe77fdfc206fdbe51924f2ffbf422f65febfffffdffdfffefeffffffffbdfdfffdbfffffddfdffe6fefffbffffadfde7fdb7fffe826ddffe3ef5ffffff383d7ffc37fdfc006ddbe41824f2ffbf002d65fcbfffffdffdfffefeffffffffbdfdfffd37fdfc006ddbe41824f2ffbf002d65fcbdff7fddfd7de6e6fffbbbf7adfde7ddb5ff7e806d5de626f5fbbbf7283d67dc35fd7c006d59e40024f2bbb7002d65dcb7fffe826ddffe3ef5ffffff383d7ffcb7fffe806ddfe63ef5fbffff283d67fc37fdfc006ddbe41824f2ffbf002d65fcb5ff7e806d5de626f5fbbbf7283d67dc37fffc026ddffc1cb5ffffbf103d7dfc51ed1c206749c50124f2bb36422e45de99ed1fddf569c6e26ef2bb76adecc7dd
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xc0710300006038814000301a400000180c2000000c0490000006020800000300a40000018042000000c0110000005134800000289240000014082000000a0210000004230820000201840c000100920800004689040000234082000011224100000890208000044690400002230820000111840000008502080000426900000021308200001098400000084920800004249028000212480000010904100000848200000040910400002038820000101c40c000080e20500004061000000202480000010104000000806208000040310300002018814000100a400000080420000000688840000034042000001222100000090108000004688400000234418000011a20a000008d103000004688100000234404000011a200000008c10800000460828000023040000000a22100000050108000002688400000134418000009a20a000004d102000002688000000130420000009820a000004c100000002488400000124418000009220a0000049103000002488100000124400000009021000000481060000024082800001204000000024210000000e108000000708300000038414000001c206000000e102000000708080000038400000001a200000000c100000000508400000028418000001420a000000a10300000050810000002840400000142000000009100000000408000000018420000000c20c0000006105000000308180000018408000000c20200000061000000002880800000144000000008210000000410600000020828000001041000000082060000004100000000108400000008418000000420a000000210300000010810000000840400000042000000000008000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x9a031040004d00882000248984100012448208000922410000049038820002481c40a00058d12080002c4890400016234820000b0a2410000584d2080002c2490400016120820000b00841000050062080002446900800122348000009118410000488c200000242690000012130820000909840000048492080002424900000121208200009090400000480e20800024069000001203080000090124000004808200000240290000012010820000900840c00048042050002402100000112348000008918400000444d2000002226100000111248000008890400000440e200000220510000011018800000811a402000408d2000002026902800101348000008092400000400e200000200510280010028800000800c40a00040062000001c481040000e23480000070a0410000384d2000001c249000000e1208200007090400000380d2000001c051000000e024800000701040000038062000001c029000000e010820000700840c00038042050001c021000000e008800000680440000028d120800014681040000a2448200005120410000288d20800014469000000a23082000050a0410000284d20000014261040000a1308000005092410000284920500014249000000a1208200005024410000280e20800014071030000a038814000501a400000280c20000014049000000a018820000500c40c000280620500014031000000a0148000005008410000280420600014021028000a0108000005004410000280220600014011028000a008800000480a40000024042000000c6810400006240820000311a402000188d2000000c461040000623080000030a0410000184d2000000c2610400006130800000309241000018492000000c24104000061208000003024410000180e208
  | 2 => 0x1aa03104000d5010820006a024410003500a208001a803104000d12448200068920410003448d208001a246104000d114082000688984100034449208001a224900000d112082000688904000034412208001a207104000d102880000688124000034408200001a203104000d101880000688084100034404200001a201100000d012480000680144000034009200001a003100000d0014800006800841000340022000012a6890400095340820004a8a0410002544c2080012a0910400095038820004a80c4100025404208001286890400094144820004a09a41000250122080012807104000940188200048920410002444c2050012226100000911248200048824410002440e208001220710000091030800004880c4100024406200001220290000091010820004880840c00244042050012202100000910088140048804400002404d200001200710000090034800004800c40000240052000012002104000900088000046918410002344d2000011a261000008d124820004689240a00234492000011a241000008d048820004681c410002340d2000011a061000008d024800004681040000234062080011a029000008d010820004680840000234022010011a0110000055344820002a9a04100015490208000aa4610400055028820002a1a24100015091208000a84690400054048820002a01c410001500a208000a2689040005123480000289184000014450208000a20910400051038820002881c400001440c200000a2051040005102880000288104000014406208000a20110400051008800002811a400001400e200000a0069000005002881400280144000014009200000a0011000004d3448200026898410001344c2000009a241040004d048820002681c410001340a208
  | 3 => 0x6a8900518035448018c01aa24004600d50200a3006a8100318035408008c01a828814600d40440a3006a014031803500a008c01322a1a261099140d13084c8a00718426450018c21322800461099130123084c898031842644c008c2132021a261099010123084c8080718426016010c212a68004600950488d3004a81c469802540e028c012a0700c60095038023004a80807182a5404030c152a0201260a95010023054a80446980250d1008c01280881c600940148d3002c9a80518416494038c20b06a81461058038d13082a9a00418015410234c00aa0611a600550300e3002a818051801540c008c00aa0411a600550200e3002a8100518015408008c00a86880460054244023002a0240618015012020c00a80111a600540080e3002a0040518015002024c00348a9186101a4544c3080d1a226184068d1028c20346880c6101a344043080d1a20118406895140c20344a8986101a254043080d0086898406804048c20340201c6101a0100a3080d00804984060d5028c203068808610181540a3080c02c021840600a010c2030031a261018018123080c00c0718406006028c20300300861016344483000b1a20418005891010c142c4681060016234063000b11a0118005851030c002c28810600160208d3000b0100298005805234c002c0281c600160140a3000b00a0418005490018c002a2801460015048053000a8140298005406234c002a0301c600150180a3000a80c0498005406014c002a0300460014244063000a0a2051800500a234c00008a91a410004548c2080022a2610400115124820008a890410004540e2080022a0510400115018820008a808410004500e208002280510400114018820006a9204100035450208001aa24904000d5120820006a824410003540a208
  | 4 => 0x15902850308ac814261845640a010c22b00901c61119350493088c9a805184464d4018c22324601461119230063088c918021844648c008c22322601461119130063088c898011844600e028c22300700c61118038043088c01c0118445406030c022a03010601140380a3008a00c0118045005234c06280100a600d9450063086c82c6898436412038c21b209014610d9048063086c8240218436412008c21b2031a2610d8124d13086a9200318035490014c01aa48008600d524002300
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
private theorem wireChecked_256 : ∀ i, 256 ≤ i → i < 281 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 25 256 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 281 → wireOK i = true := (range_split (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 wireChecked_96)) (range_split (range_split wireChecked_128 wireChecked_160) (range_split wireChecked_192 (range_split wireChecked_224 wireChecked_256))))
def wireS (i : Nat) := if i < 281 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 281 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 281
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
  | 4 => 7
  | 5 => 9
  | 6 => 11
  | 7 => 9
  | 8 => 7
  | 9 => 3
  | _ => 0
def CBM : Nat → Nat
  | 3 => 0
  | 4 => 7
  | 5 => 255
  | 6 => 1023
  | 7 => 255
  | 8 => 7
  | 9 => 0
  | _ => 0
def CBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x4
  | 4, 0 => 0xd4284181468d00
  | 5, 0 => 0x66e44c0424120841012050040806138000e000b01402490e0005c016ac500ccfe746583000101581bf8280856000300408140080058b081840080005040102a06abb5b044d4544c050b854020100a632d0403805270e008000e0b0080014000c825232a028103009000042e0807824140601a3e0a010381016000d23b1b0600a1e027ebd40810003bc001203001be0e07009ba040f0183c060132c0c14120201800010518a06020103cbf000281400040e810120103008580608824023b0003002022dc1802020615200010302404488584c3203184be08151742002131540824010100c02190189a06218e4662f030100c022900856021508c040c02040840a0507448040401808240a00036020c808040207818040c008200800010180804
  | 6, 0 => 0x6860618eb150041580200a0040082200801802001030010c3c0130901c029788085d60a8020045cab8c070085be058072dd02c03001000020b340100a008000100040180081204200401810004004049628080200100d006020a95478000200200228d00c00945a8303c0313f80200c0180c0000300180002407c050070060049d4040040080100226d024060040060089a41000a00c0680525f0100300900807c010010200140680225500c0a8000144a20080e00c0040400100849a0b00300a0101211b80a0600d80200401c0480100205c0780100603c030130360200180222f01085c0d0280800990a82201c028030200240280200c0040380501c426834122090180501401e0240780520703003009002014088020020040801a1fb0040100b0083ee060011f10e0010f78060100f00e014030038281eb0180d80203e018040061d53a20080300c08000808004366060d8806038000d680e0040c01401c08c010010100080a8020040200300d00200c018010420600100600200c0800600a332008020060180480d193018038c38020300180f000014010010420080180801e306000020060180700b00600c008040020080080317100000003006004020ae802008070010060040500200a014028010040400100100c020010080020100300300a2ae038050040080100101e004030a680c25e0080500800c4ac0a0020040b80600e034018021271fe020060120080b00000e1ee0287680402001801008044008090000380180500a014018020e9088000080020080505e8b90480304f80a0002440108f00c0104580805403004004008008438120080600500800420c1202400c0083980a0da010010060d200801002096020238020000d809002004008010060080200201000c0180a00401c008010040860102083d00804801037042040000160000100600403e0d00803c00404c010020180200102001a03802004
  | 6, 1 => 0x2003b0d810044130000140441f00400201002aff80c0040183a0920000285001a0197ec025e502c1000e0240fc0980901c03c1b0010040880000604abaa1c00800000004823008034062df818b5e0080100c0101880605ab5600818038025694040300040c81e014b3e0080000c0340380a59b000130010541040800402c018060000160f0002cc80801800800018b2e0000b004035654130060341a8330080540280000600c05806002b1e0e007018004192c382e0080381500201c0204900202809023000b020981201a00c0483a0c80142100c02207c09810002ad6010025690000180c03aaca0481a018aba1900100000400802024014232ac80a00955c000080380501101000c0000100aaa20880400401c00023541a760480101c0081d00000603802291d1b001444020080040d82d01e008110050369f20280003e00c088364e90f4048104db9b207803008010010190080212d4010020440882b01a0d801258c9d0200580100a91721c030348fa0080701003c0101b0040100180c0020800000e00802c0000204c0540103a0880811cc14002024038030040400300446f0380004100201000001004028058000440b0028000160300680500000c04001002030138090340180182800200d1b40602c034058010028ca0f00b00408426028463028010270100280a82000802116c1101a0b007802014044000010060040c00145384e0f8040060140501441d0140020d8020100280e00807402026012004010120000000100100e0080b00400c154098034150210242005400c0000105a00cffc0b00c0100e0160040280c9fa804044020110360100080104405c0001e004008070083d50541180a004004160013cf028eec083a10380400002e004de40300601c049ba81a0240a0040140200102000e02000803369068139b380c01c0100f0060080200b01003c0700501e004088250166ba05003002038d5da2818
  | 7, 0 => 0x3138cb400010a82c0208039becd0c030182805388bc1ec7080f8e865808545a04229382a05001280052128081e0c1304c4810030041205040140030031761c0e0b06802091000414194a808b9050a8ac120d12858041a010101201008143a598100c260411848343800088460f1d03400021689c221603814020b0593e7206228300c170100c321e1d84412342451685030a82c12000200c825300834022a01820103680810060311810023480810085713878ca091a810582a1a0c65b220088006050c8442c0201090300e038101e28800800e0a0a00808040b004060511c280804030040c050800404060f00408040e40c12030101014040788c28010b8041003048d81801008084617860a424010c00402030945804210d84602200a01812
  | 8, 0 => 0x8388001941c04
  | 9, 0 => 0x4
  | _, _ => 0
def CBAt (s i : Nat) := fld (CBD s (i / 512)) (CBW s) (i % 512)
def CVW : Nat → Nat
  | 3 => 16
  | 4 => 15
  | 5 => 16
  | 6 => 15
  | 7 => 13
  | 8 => 10
  | 9 => 6
  | _ => 0
def CVM : Nat → Nat
  | 3 => 2
  | 4 => 30
  | 5 => 768
  | 6 => 3596
  | 7 => 1115
  | 8 => 32
  | 9 => 2
  | _ => 0
def CVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x512c8387
  | 4, 0 => 0x1e32e89d80000001ab01a3a9291d53be2c355deab0ce354455a3b80000001441e4f992a0f04a8df5a32800038a9286289749e768f2ef6fc02f862
  | 5, 0 => 0x649136b9097537101d0b675f253a15b57eeb089574bc172d18f349ec15e6722871f085dd6d9e800524f249f00000064d41e55107000024e11df183c9000026dc0000000000007a452512000071d587e32fe617266cf5171d252c1de7657b81600000847b5a4512b90676039912a351221dc8427a69e400006d6e24d669c300006b1912be24de6fc77aa237d924fa321466c1857712b21dc3288b000000000000731e6b310000764315b2000008600492737e128a70670000691368c97d82000071956a357274800142003e0a128a7a0e204a000071d215c02bf702770969000000004a0b000024da7c5f0062126412bf84bd4a3d69f16fa6888e0000085b24de34807e3500002f3a24be795f00002500000001e702ad6f4a543075870000438a33d300007205722200000000819a000000007d9c27487b9e801584877a6a04d07d8c69cc2e052d0e0379790e201879830000236e7b4b031f000024c915b04d6c00006729777d67aa85b666010000000080380000511f00007d8c00007f9567a4124572574a2e26ef272b7a572f21000015ac2a187bfd000000007f4475be06a724e26a8515e16a1686a869cf273741d032646a6e000000000456771c12b23e530000000018c668a07ee2000012b17f647f5e00007a441290710a290a3bc601f70000000086ef64b7024e000000001736000000000000027d0000251d808e81e10000543d843a032167d003060000725900005131000083cc7a776a0c83e780d875a615e01fbd41d3000000000000000004441722000077f7005215cf03097246000008807d82024d271283424a3b7dea12a751272fde43ad15ae828f27b4026b065323662db03bea83d67daa7d4a026815e124e9676170986c726f29372f1dc688e571a42351684e070349c20625759049f6679b7d1972344d4b7455508c648180e1372174c924dd6cb6234b69f384e56a1d272775048343811e05d012b37db45135725702c877dd80366aff06501ddd05b96d3a038541f80aef03be28df700f654c12ae1dca1732370572076e9576a3265c6d76780089091252297c33e0866e6a61084a027e7eba0097852c2d9a69fe2759131b7f4f12c57a8539202706814380d2088b76962db27cbf34486c8574c069ef4a1671d2863c05c16a85061c04991d3c71978463758f7d99675466866a646901084d12961257833d249585a949c549c932d167ed050e6535039f17594a3b791f058e7266803b49fc6bed231315cc727976ec128e887d2bf70a8d15b717112d903be902c771f824857e6808ae79c41fed02cf0244826b6501699a6503738684310342542902d787796ab2754d1571870771f57f6d0afd6532372d28af1c287a5e7a7a271e80072f0e49e1076341c275e94a2f70f0005a3bcd372e2508740324d4124e65c4236d7603154502fb7d52
  | 5, 1 => 0x376e4b64807900007dbf02a17fad7f5c000087b900004a271f996aa94b6b83573b8f0000067f513012e4096d4a1e1dcd7cd573bb3704000084d871c26b527fb60050030f000015a577d10e49000024fe6a89796824a85124845949da0208881050b277f4000028bf00000000733b72e67c0675870a9272b4070f375f044b15eb659371b212916752129018c27f10759649dc717c4a3918df2db724ac85446e63000000001281177718f6697e08bc66747de6253e088537690000790479377e84851f0995801869fc64c40000030f3773046e2326426d0ae07fda02911dd915992f017a5412af82d02d9f00001dd90395377924d1000034651c4d249b000003a826cf230c7ac60000000049ca23206a256dcb37320ac024b11df900000000743a1de12d886a9f7b397205007074870ba964d212a5125f1f8d02f36b89722a7ddd0abc37b312bc15972bf0656f000000006ee7036b00006c2008a30af80000000015a97a7a7248836541ed77bb09410000513c24e918d801eb7df300000000790224ea00ad2ec00ab37675681c26c7173b4a2e7d8f4a10000000007e87039f15a624e774d2000073917f521576370636b27360000000005adc0000000012ca128f49d0000015b90000170625183be275760000823977e8755623130000027b1dd9032f00000000000042a173d17a1780190000177137246e3f233378d5727c7a048404
  | 6, 0 => 0x77b4b381b482b006440d965abe21a2faec81083bc5152640263ecbd447651f60bc5bb812bf5b205c8059e01a506a01db40ac43848a273d2926cd0de05660c701db15f601ec0eba0f402de815e92a403908c9250765bb00ca4fc5b960cd6d380b9e83ba0d42c3db710938437481d1435c49a6d0edf66230f49c2012599ca4382ba43904adc2ff200e22122bb100144e8a0e401679be905450eed4f431ad2b0d14cd8728b9b4fb2ccc1dd92d9615d8a2701aa808c6506ae941c59e4824ccdd60926ad8eb7741e801ac8084176e937c93b9252b898672126b8723777728f012ec9e22b4a19941ba4b7a772439092524b693e8a0d88adbc7bc64484af0ec3827968740d2c041837c076ebc5926210635b160135d3c097f06a2b439dc3a4955e78dcec9a0bb92b7bc072c3b000039d2007ec5561dc406aa0ab24e815d2a2608119bbd932e9c4e0acae37bb9d2bf211e998a036e3f542aed3b2804b1dcc0d28121030706a08c3a5bcb69088a07b5a5fe8269838b08c44d44e1630761c004228bfc88aa948e83c896e06e60ebc4a38f7b056e57f8ae62124a5e400941be4a5c5fc200b41a42bc55f8d6c741570366465c1d703570350c85449f40a2230606260a4a4f102f75e0e56a975c832a06b96639c3a83480cb6b6816cb124961b88ca24f04e8a19960d152cc1734133e94b2cac0e6412a13a5e95ca88106280e042d8030007021cfc02f03410710c8152574e582b1200dd943097c873a2584ef282b217a96a2e70a41fe03e819c5195ca0d07056ae41bb003105b4763093c275d056b0c48035232006fe0cd03181d3b45e6dc949d2afd44626929a5bb48bc0044002ecfa95a606be55417e8250b04eadded949af1a068a7044ef603203f92929a327dc4abf0619305e7a6c85d9367383bc98ee24ce056d1943b8796408cbaa4b12a40c560ac494f80242b00012572197114628252d36d88b806d856d85ce00de070e4ab16c406a1b6302e6eda90692128967104b803c05b6365ee83b0c002b240d62d120aa86e782150efa07153f31006519e929275969bf45e80195063c0dd16d804f6a410ee85264955c4622dd1dce10be2152a6019190a30c0a4a2aac4aa83698b5819bddc137df766c4af001108f62e2b547428512542ebc9b310671f52261842c297133bb2e230d71a58447e50380340ee103874dba0dc8aeb02d082e094b432e805177372be833288815fea0e16570017a695c01201dfad93646677224f2d962029927a0ab1c9cd5b940ab578e00afb2820e90e73829c05834b98ada92e110940e64332807370060a3104081ce02709190938583025400cd661d4d2e0612748c8265538
  | 6, 1 => 0x83905de02cdaaba00004a0c029800006fc0ddd8bd82901c9314d40001df7a0a6bc4b19e83b8001abf852770000073a0d6044b885800b951c0d3c035b49320001e385cda3bec0d8c95a83900ef439e310002825e0411c08e9171206cd2b8c152087306b609bc31200000034927586f835b6e189335d6a032200000e34000019f000039100000000447903e080f8000077e939e50cc1eb051e4a60384062a001a9b1893e005005280001c38000000013e6b1388000b1fc1e9400060dd068a26c00001a6817f44a2800006681504e482c9b00009d325cea1900653057c8c4d5fd00000000017800000005b3727680002fde109c000118d07130000d22012a062500000c38941b70100002b24029233500006a0017b899c9c4418f04be8be503260e9179f80da11580222b2380004df200001a883803be2000097583b32b745c2c0002da02aa2000017d894f00004b18ee71b68176d489c63700005ff44b38000028b06e56562c11c27100000d50cea31b1a7c2772013c24bf0000ee35b97800000007d341c202cb93ba0000000039a0000e7f9aed2b132e6e00004c502532ee221e04a1433604945d482c718a895d40000b8babd800000ded81692b200000a80ee215a82ed0eea8fd69ecd1d32941497b826e5b276cbc1de89aab554696c1a204df075e2de81c85c7206a809386fc210649bc0e9a29a95f41ed09bb41972506c3500c9c18050d7771f0df803c8af446557dac93f01c2b56c2e92d22dc7c2ef42ef61dd007706920d5122aaf2d75b45d485c8073808c40b1c1a62777009e94e45d525995214922579fd104a5b40c201be83114d3c197c1738afc8382942058c836e5b480d120fed5735b16ac89a5649d63bc70cb179d012926e95991b9698975e7a0978042136805002ec81cb15bdc0b80dec001249c068c2e2c03a929b3cf476f65da806855401910efc80df93ec1b1413a24c284011a3431e0067054425ea0f1bb7b630b27f4146b7196e8cb544ae4576149920d7cb98d0eb03076a4895303b7598ab5b894b5b055b680d325b22fd887ee4a11b108682063001e038502e74dfcb679af1803a133c1cb894e594e497c6040ac9c27e46145ca038e49edb8b2562004b372a46453a9c39a250406be0c1837b02bf875857d81a603952e7c01e895386200682ee3cafd2d904d2e01b920a035407012021be383af00b2c04c02682ab075e1862ca8031806668c097d1a099171a163814c00104b490d101ae83b49ea11a45f4c809912a92862e2835552e24004a22a157b93d2dfa0174a10903fc0df41ae834f94ba192525da96803748cfd57bd3f907200cc01a30656257c1a3c75e41f6
  | 6, 2 => 0x3b8a0e41087b2130001332e23d248713340000abc8630069201e8154000007140000efa0000055304c16b20b2200006905b910000c40c576c045800005cb2a22c1995d746486284013000003a171e81dd95d48cb727084d649e03ef8000136d96c00000f24a124c9e200009b28000594d6daef1c000000004de000000610bbe00000000eed3ecf000074e9a50d2e2bacc5d3055e071e29fe000000c17274a4e14d29160000bb7e0d11baa814800012774943180873e4348c00049eeb820014402bd1638426c8ba77f001c2ae60bc812200006e870745ba8000024b00a041c1522b0cf91a781af5b4a137c0000723233f2e0693d02d2bacdb01a2bfd0d82909771d44a1ba20b262e360d5c1a580000000c16002d800000e71f5800003742b2e04440c3434eb8b60da9ce59d6700005c82c035b3c4c3ecae40002f7e000025a066e2d9c5fc27901dd303505da02b1c00008a36ec05cf25ee4e17000000004dc129794cd07500e480576e3c0000000000031dc57f00000bbf7b0018f8086b70300ca0002892adb84d1a4ab817b9551072440ac1bf49f9000021fc16e00009fbe000014e8aaa5fa2bce818bb8f45b020c3537b829a738a181a1400b9d152c0d180aa098d5b0a0e900000000b07abcb41c5c66400000af291fa30c110a166003a898e054f2e7a4ea8000076a9b280001de549f20bc8315a4e60e5e94a829a80000000004c000031f251a0a1c00046a6a6a00a464f280002e601c3db8d2f0120cc67e48e30070b62093e813d00003cd24a62cabacb900f60c0c04558dc12120002923afca03d60d5e3bc3580338ab6a4b9cc37f6e6a000002000e707400ef64f4000024a821880002f0d055eb6816c5d980058c9ecc303d06a06d20e70aab838725360c7c0a50043109e55585b2dcc731f127524efe37e66965db83b680000d680d00e8104da20a0000000019dc00014838000011906f20a8096a804db0200c01f05029eb888c44124f2ffa3b92ee98ad600000000557546d808726faa1d8ece49ceb8d0bce40005132000000020f2926325c69284ee38def05460cf20eaaf2c0000bf380003b8d2e66eecc44bcf5ba9982de803618ff49ee9a6126622b9000033be0e78000015e2f349ba8000987f27840000359057859355f8006300000dfcefc8000000000020e58e5502be074c1680000000025b41b9000000560170000368900000d9c35a82de4928a2a1a1937170000637ddd5000083bea7001a1000030727726ee68e7c00000ac16c82d9ba5a0000019e800062051cfe0e28000b2bf27e618d8000b04c0ab413f0000ae416a857c612fb00000000ec7000093ba0b6c825b778
  | 6, 3 => 0x5f5a94280003c3a899000001a5072a75ac095c38515a81238005c9582fd54b5221e856d037b49f60b78142807a32bc949c00013004d3a0dcf1e5845357d22ecc1b93e70b2b00d41dc7800013ac09fc00025545da2d048e14373c0c8000581a938bd053a0000141bb9fc5c6010404549d70c94000000015fcb2f20040000000005ce21b128702df3a32d0f96a20259a2645df05ca30701594bc3818ea14306f74c74c7fce9a4a3cdd265a7b40c0001650dccb80005b66262ed92028b5e44215c05b827e57c8000223900003bf003e0a8b824d000000027acce2e2d4aa5f288a004c5b7c2ad816e08dfc7be186c0000bc3248d27d136580008394ddfc1dd0b707774000229dcadb06020000943975e86a61a94ba78000257e936815e80006e2b487001a8000008911d20f5896332de8c44ac1c9843a2eaa5125f80000e949dd0000447a3bfe5628975b5b926a800024f782b19c7d272934e026b13ae0e72d1bc6f14de0925caa90396838a0000000159bb512943499f49e82d64000094fc9f2069800004a10273075c34496cc800093dc01e6f1d41ce2b40f76418badbb00000e59b50a3d300000adc597572000000e640005ac840300b1c18815992538000000024f54d8e0df002783825b1c21be711818483e4228c00049f215d400000ac15a82bc409221a803733bd805884b5815c4b44bd041ad035e1310000000008a8c82c02b09222311c5aadce4011add7019b3aa4ea016231152579013f4c25000033ac000032b9b44da540001039000025a4030974a5f884ce5025034907158a42e3f007f0538000222f510949a001dc8f9839d6e6b81205f9b59100013aa82a6961e6558000228f83b33bf856c9bb2000000006815bb103aa06de0e96ca74a6e0e68239800026fe9bc8d2396c108ba00fa77405cf80005a74f32230682cc0000757e56e00000000067c00000008d0cd894ad1d5e86f3c55da03e8bd000de000000004de35280d500000000578e2b18000000000000000193596e000127b64fc804a07740d715fc0eba2e1c9b34581000006ae35c524e4b551cf82ef40004ad206e28c7c0548ba240220e64b8642618cb3680c00003954994000003d800026305d3000031b044cb276ae8f1724be374a8a897bb8a06bacef143889ae83c281d8fab0b8604ae74757d1a6cf0e6e65ae0c0c9c60c8e0ea29200324000109f000030df1cea000128a0000498201d6da0a3342b845dc0052ab1d0001235caa1039b84d28830f662115000092a0000025600000dd8000060305de0c2635996af25082a78000014269740000000000006e425259aa24ee49460ea126900da00001aad8000000
  | 6, 4 => 0x16af02e4271e012979588c96e405c2c000223e0ebad9740005949260455c64a8000017e20edc163000000480038ee2ca693a1000001b5000000000ec019b24910d50ac7c195861000d890accba265c0000bfd0000338564620d0400009534dc8dff4000096a3bc2bc02d4380002a1c00151953b966e41714cc07db1d000000b4185800706f877680000061068400000000000000007b0122800005840071b888a89721800016af9dfc053222b8000391924f80000000036d4dcc00003993ade08cce8300004e8c112693b8035d13f1ca800027e79dc600001df867faf1006d6491c00058310000dfa5b898000b8eb270e25359eb19cc00003261dfeb67e2b556ca8359126692f80610000098e30ed7ffa3167f0e0bc80000ab726f8000124b513b06442602cb700f700cee1b402924990000000013da1bc0d760dd81b395993be04cdc176800000002ac41a2806e83844bd01cb58f507509392f6403588bbe5d5e5f049f05b073fa28d7d2da04f000020f082bf0026577486500003e1640581b8800000001810c0c8000a58000005ac0b9100000b015fb00000d2e00015f3d94e647800012fc02b9000019c80004bf32e58d0112498175b57a9bed159ac11499a2e601c7e0989a581970e8f249b0c1c0e66187813549140001acd000097000001b220000416f0490eff0ade00000644000000017a479e25ab83be0000c1388bcdb0f88ba072a4f906157713732c00028ca15d400cdb5c02a36e90000000024ebb47807cc1d1ad6bb8bc00020f32f300000d0a6288c51f070e1cf00000000000127d073fbb9a0c52625da5d92a81c0e04c61be47302b4e2e2525702934e045d3002303772516340d25a3b913a464b9e19d02824634016c1d3175798ecb6f0000348eb2b60ec017cda9862080c2c0004dd16e9006b5281cb5a496f79c119fd7c105e00d1caa62da505d60c9832c82cb00000002ad4a4cc2bec0134ae98000924c0cd57f300643be69bec03e806512a000017f3176283a60000978800000080ba5282c1fc04d624f8183a30b9a62a2e8667a8f33bca0000000172300801c343a6000677604a2800015892be0ac3c00026df017800000004a45432c000000009770000845c1bba4359f900000ee85b3988a419c03ba005d310aa9d40749ef503d40001874970e6e222ffa78f0b96000107895ff3f140d220bfc0001de5000078d1b63850793860cfc00007425fd692b04cf00000000924136280004e00dce093a37253bf60001276000003140e7819f04703fd28cdc1260bef49702ca000024985e021934164a9ea02b732a0381973f88a400000005c6a334a4d3136e01e2
  | 6, 5 => 0x31960aa41d88000770618c928c02c1000004a05d454b3bf8a0070000024b172e00000000616490a0dd8ac1affb00000a7dddc800006980b925a0815d0000000000037b30e4ef4044bd0960000001a72252fe42fd6a18002282b10690e3f6aef872a12dc0ac4007800020d419581ce037a9698d52d76015d52487757ddcdcead8a6e000000012fa862a936a4e600769bdc18a45e4837a774694f4aff8a8210c455dc00063ad000165940000048030207d5273d0cd6ea2330c4a749e400007f6c1b52d9c4988d2c039da4ac1b881d3c16c80002e900002b09a554249c00020f92fd76ed83abe1d0902600000a2003349d4000061bc02f8378770a5da40545bf242103a6098b094f5b76000018e49d883920cceb5412b1000009e5797b71a85a40cd057c00000c4c567129c958000fe0d7925900006eb14fc01db04e105ae0db1b98bacdb2fa0002d9981c3000022c4000066677376c4d24616c6075d4b081339ea7000056b01a4d9654e260000145814b000000011168ac0b1de0000eed9def3be40dfc95f02e5020a00d401b03708a100d54f55b319134e1de45444521011ec3b528e3726bd440000339814d472c334938bad8800460e1a35fc683000000000002fde06ac0000aed287a1cb200001ce8000b5b92d90ad447454a4b27d00d2a318000000021b28b0c5dbc5ec80188384656a0a79dc2000006b8b60c120a50c02600000441c1e0251c804d79a00004d9f0d901c302dd01264c31852000005f0df18000008283be923d50ccb5d0001711d24e39f473e65da80a28000460ee0541d0ab57000001d4fec3704b9f948f24c6b6b800016c201b0457ab5b10dacd9b80aa055a1b9c2d8958393ee000092c071e067d1479417cc0d2edad2fc00002e304ac2e98c5138e90cfc2b0045d3dc00eca0c604b7815a07220000c703b8a33da572c93592ceb9fc4b90319b49e338e0e9047d800006062bc814182b432480d8c4bf000004d60a2400000004a3f841668b800000000000444d96c00000d856d8874d57cd089c1b2039906c785f000000ba987b37349a4249904c61a94bdc89bc986c9ab17fb19d0073206a4955504200000e49b8ba320438a0d2c00001363b95117800007420000e5b0036816249e800ec1da0adc7c5aff9ee6789abb9de0b164f7087900f493e002e8289050a569cb87833f0000000136f146a0708912492d8395a9fe4768e6a13c312a0000017c03466e2e92f9b88a5063bde25d40001dd45e6e0ac01c2038a128255d0d800000848e77fc00001bf176e56bcdfe80006996bb387ae49e50000a1a80182f2506880a4818212ae95e090b22938000b3d52d180001767
  | 6, 6 => 0xd204a1af0ea7b04a869664447869c5cf9dc7d0d694466ecc00002d1b6742ea578e971700002280eba000096d60001295860f000000000e38973071234181d73f4b00000d45293013500007b78922000024911198c6241c98d6a0d4e8fe095c049c4a217a0521700001cc80001270b6832d091178bf5000026441b236d00000db401e0005800004915707c88b32a25d6457b00002e8200016c30cd05636627539080002bf51e5857d80002ed95e9c0000387000148d92502dd4000000000000000062293a2b09e2ad5b560ef013aad0d2e41404ae34066116fc7424eec00583acaee724e100002e6009e4ee080000001071000000004e4088d800000005fb809c0151170f00000002284580b4f6972000aa4ae26d02566a7e1ac4804a6726ccbe0000002e0a2e129898d02bd0cf4035000d00000000b8300253ce49b50a75ce1f0000d005243387e83be0e881b4105785bb27800004a7500000e1498dd9ce90ea5dcc5f9c1f15e70b639bad0341000109cc48388f3023eeee56c4a7f1076c2e4c145a4bd00009421dc29339000092a0e9bdb3586540ad842500005e2e0120676800083f927080003f100000bb28eed0e5000000001b151f374dc80bc4162899f2bd6000000003b157c544bc000046e00015bf0c56197e0b7434d0ce48aec6eea26b4000297b0528b6e81a698922b462dc13d7884e00000b2dc6f80009d0c263845f99647c6a397a1ba80004cb600000002bcc0d360000000000085cc92c814d0ab930140a70bbc804ea50600001432db0000025d0acd084f0582094918d00a10c17276d58883a70000932eca5ba8d014e93541b3a44600000cb13750b842b900d1c02696b07148eef9b9f80009bfe2ec19a91598a41ad0c803d831f0000b7716c5873d460200015e31d5690fd072220b03609adc0de81c880000000ddf0000288a6bb4000118fcc2e0000099d262800005f25cd402e88ba83e97f883ace00a004637fc95601d63bee000032aa4893bb2af49189451fb1811458cfe8916a5dc1c5c311026e0e32ccf809b15ae000165441ca23090000b6c03b680006d120104c70d05f93d760241b68af200010a8c104330b00000a541651dd42b76c7b17da00003bf24ebc31f2738000062d6cba000011ded4669c488830000a7b45e02fd201e80ed41a926ce000127800bb8ec061b41c415f3171b022e0000fdb000052060a6c19200581ef80002962c46f0d6a0d5ad191f88973c215000002da12100002ea922390560b6f00003bb00e781a3c983838e154e5a0c0000000008c2a88b3ac9ce000000001bd800015c692b4b7680002bda000026e80520e7c00017836227
  | 6, 7 => 0x5b310de4000000018fba7c60421dc80000000026fcb51dca9
  | 7, 0 => 0x1e3ce06c80005d5982c6ea0004d428e40be0002170d89ce8cf75510e1481c00065620164e00753860198c5080831eba9952e00000021f0ff13560000d7e32058d1dec96c000ff0681808c72925c42d0e2de1062a937000000026a30da5104f60f404449545f8bcc1ad494400000054898145c20821a881d9b6a38963729d1cfc33d0398d54000f2a04bb6f40c22f80002ab88060006c1cddcc14feb065c9147549d7432185817c10f556800069095b128064062c40779690bc00039f41f01d837800000018b63483000240001fd04051332a20364e5200021e65008723b8ae6400000003103292b614e54198f403604e93589adb280656dd00001c627a1b40e5c00000000aaaa143800065fa13c59816b53d01140001720568c806e661c0c806740a325100032c00dc00013886fa4fc87c129098c0000053148df0b480000c8169c02c24c036bf4145225b017c964534d713d2bc3c0005a11cbb2dcb740b300034084e800010409a46971a50000e902e0631403800069e0006c349fdd2ef3793c3ca03760001ce8da50e45bc84d800072019c40789986d6b8d3ec80018b200003121184f21412c389c8194aaf4e00db04e0c8742a8001b2c352a350da14be3c09c5cde0000a750121d000d024b06003fc49884e07600014c0117000091c00084f0de01744821b91ccbfac76d24b30d01364a600000102f00000d978f96b0c666301d4000014e8280002959f8400002913a80000008d536d10f28620002aac3720002d2855c732a9e43f251484204012f1f70c0e1a1440215c6f436e12e81683540000000d504960005240e9849d4ff55fb62000019c00000004fe7fc0004000faf2670741c44c4086f02b1f62768aa96da000013b27b15e8000c10000132858800083092faac476608b6db86b46eb26f7f001645727c2546804a0ce34b92e0db0710394041a06c5dc19f1cb05984aa17041228a5b0680565498d8b5825f0ac290c2a23990ae06ac4b8c8a003003145c3884d3a0fc3142567f80e1db52628310b3442de18d1c129e803870850f0ee42dc16a50698a8b8127443c86350723af53a4e0d7f60bb30d8bb04c234a5239fe41021788c53700e5ccbc0ac05ac1c604c5dda9fd53e61713201f24b42cf2cb9631b74021435189c2ccdbe0ad9848242435
  | 7, 1 => 0x40011c0472c725910d062c1dd106cc2ea8a0bd34c42f243140c09dcc34ab30000be128439e2cc00019505964c421edf505a921305d84ec59a21928f248237d7ff469425904e1bd86fc0f24181ac8001e2454d21685d8000aab0004948502aae00021954d30bb031811c0010bb21180c000019c93849e80002c18bc80000f62c8000095a4cc3807f280017d92690004e512ca19c0d800000000001b0bb986ee2af1a71d800e6fdc07c2a1d4a6a8c38989040c2000921800104000009290be4f239f92e02c40ad2511b3969c682a4d938a1793803081322a28176000000367400080d7ed21bc77aa770d50de8c0c8311ab1f390c2fc404b419453c40e1bbc92067a0d40aca9fd090000555c69d0aa14d1c73f1c6d600012605e00002681bd8d540002610000d494ee61b13598502fa039022800048c3211af265c0f600000003a590ad8830c0002368f0a55980019ba86c0003f7dfa20701bf29e04c60006d9095c6d8000413066c0f2146143bfbc732fe81372758756c9b0254164338abf31f0984f40a6b67faacc000000932490e4a47680688ea0ffc3693b236a40003ab000013544400054489f648f2667e6800002280a42429b81aa27392289d9016000a5b060800000093e89806da000125a8641b042c04681f8eec34b1a30000b56050033a0f86cc37518209ec8310472193f442b45830b6866874a36614780000fc7ed16a895c0002a506a000072c40b38700006ba13b0bfb37dfb8a4709d811cc243bb000000086ea7f1c43c35b6e18c00d9441c8c3997898001fd000000b8ad00000a8a1ca93c4d61ed0a6a09800127d13abf9953a0001e342284a4fec182001cb44f3e19032a909a2fb00e00000001608c646484e82db01085c1528733000203c6c0d844401c0c74a15f7fe18504d26191ba98c808484a93eb2cdd4042554f2ae648b24c51089d84bc09a9373605fd4d880000511c960b52dd0b9103b2691a30a980003b71bb0d2630e0442d5099154a1553ab0df014e8511aa891a4d83514342a0552e25e13d0544c103a80000000fcca0602a0000c389430000b706de3ab1dc00003b00313038ee800016d136825886e61c61d8504b483969ac28dc0000000c0800233863c1df0e100008771db00000007c31ac18dc000e547f70d4d4fa987
  | 7, 2 => 0x4f20ec296d9f0000e70000d98790800080800061a49c4eca0009a50000c2a373a7581f901e15e88400002a409e0f8209a5010ca9330a7000026630904212ee2df31380015660fe4cb014242c3a8000362c0002711a18d986b23521bf1d45a445b96da46ec86e7059e186c06cc5aa12b49f59289760821850000611525c915d6e0000b00b94b700370000ea80000000798190000050
  | 8, 0 => 0x407a080000600c380183c0240d5d01c0380e559b90901a000005a1996202e0bc0c000220243a00176
  | 9, 0 => 0x2e004
  | _, _ => 0
def CVAt (s i : Nat) := fld (CVD s (i / 512)) (CVW s) (i % 512)
def CAt (s h : Nat) := probeIndex (CBAt s) (CVAt s) (CBM s) (CVM s) h
def cutHintAt (i : Nat) := fld (HintB (i / 128)) 41 (i % 128)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_305 roots_305 8 s ws hint
  | 1 => checkCutEntry dom_389 roots_389 6 s ws hint
  | 2 => checkCutEntry dom_454 roots_454 6 s ws hint
  | 3 => checkCutEntry dom_489 roots_489 6 s ws hint
  | 4 => checkCutEntry dom_520 roots_520 5 s ws hint
  | 5 => checkCutEntry dom_539 roots_539 7 s ws hint
  | 6 => checkCutEntry dom_559 roots_559 7 s ws hint
  | 7 => checkCutEntry dom_565 roots_565 5 s ws hint
  | 8 => checkCutEntry dom_569 roots_569 9 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let q := CAt s h
  decide (q ≠ 0) && ((q - 1) % 64 == h >>> 26) &&
    checkCutByIdx s ws (cutHintAt ((q - 1) / 64))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_570 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_305 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_389 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_454 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_489 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_520 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_539 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_559 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_565 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_569 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_570 goalM u ys) : RunD dom_570 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_570 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 14 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 14 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 44 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 44 0 = true)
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
private theorem z5_320 : ∀ i, 320 ≤ i → i < 370 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 50 320 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 370 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_64 z5_128)) (range_split z5_192 (range_split z5_256 z5_320)))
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
private theorem z6_960 : ∀ i, 960 ≤ i → i < 1000 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 40 960 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1000 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_64) (range_split z6_128 z6_192)) (range_split (range_split z6_256 z6_320) (range_split z6_384 z6_448))) (range_split (range_split (range_split z6_512 z6_576) (range_split z6_640 z6_704)) (range_split (range_split z6_768 z6_832) (range_split z6_896 z6_960))))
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
private theorem z7_320 : ∀ i, 320 ≤ i → i < 357 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 37 320 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 357 → Z 7 i = true := (range_split (range_split z7_0 (range_split z7_64 z7_128)) (range_split z7_192 (range_split z7_256 z7_320)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 37 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 37 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 2 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 2 0 = true)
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
def RootG (s : Nat) := ((roots_570.map (· &&& dom_570)).sublists.all
  (rootCheck dom_570 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_570 roots_570 goal_570 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_570

theorem low_570 : Lower dom_570 roots_570 goal_570 10 := S_570.noCircuit

def dom_571 : Nat := 0xffffffffffffffff
def goal_571 : Nat := 0xff00ffff8a028af8
def roots_571 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_571 : Lower dom_571 roots_571 goal_571 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffffffff00000000, 0, 32)] (by decide +kernel) (by decide +kernel) low_570

def target (x : Fin 6 → Bool) : Bool := (18374967952668789496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [9, 8]⟩, ⟨.not, [11]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [14, 12]⟩, ⟨.or, [15, 13]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_571.testBit r.val = true →
    roots_571.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_571.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_571, Avail mask256 roots_571 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_571 hfan 0 roots_571 roots_571 rfl hsup0
  set out := (execN C.gates roots_571).getD C.output 0
  have hout : out &&& dom_571 = goal_571 &&& dom_571 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_571.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_571 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_571 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_571).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_571)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_571).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_571 &&& mask256 = dom_571 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_571 = goal_571 &&& dom_571 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_571, hd63, hout]
  have hncT : ¬ IsConst dom_571 goal_571 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_571 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_571 roots_571 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_571, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_571 roots_571 0 roots_571 from rfl) hwsD
  have hL := low_571 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_128451__k11

theorem PEqualNP.Outside.V_meta_128451__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967952668789496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967952668789496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128451__k11.upper, PEqualNP.Outside.V_meta_128451__k11.lower⟩
