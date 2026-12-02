import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128387__k10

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

def dom_12 : Nat := 0x400040004000400
def goal_12 : Nat := 0x400000000000400
def roots_12 : List Nat := [0xffff0000ffff0000, 0xffffffff00000000]
namespace S_12
def pairsG : List (Nat × Nat) := [(26, 58), (42, 58), (26, 10), (42, 10)]
def r1sG : List Nat := [0x1a, 0x2a, 0x1a, 0x2a]
def r2sG : List Nat := [0x3a, 0x3a, 0xa, 0xa]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x1a1a1a0a0a0a, 0x2a2a2a0a0a0a]
def goalM : Nat := goal_12 &&& dom_12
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
  | 2, 0 => 0xe4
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
  | 3, 0 => 0x393348e2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x80008000000000100000001000000000020000000200000000004000400
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xa5a5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 59 (i % 128)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_12 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_12 == dom_12) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_12 goalM u ys) : RunD dom_12 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_12 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_12.map (· &&& dom_12)).sublists.all
  (rootCheck dom_12 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_12 roots_12 goal_12 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_12

theorem low_12 : Lower dom_12 roots_12 goal_12 4 := S_12.noCircuit

def dom_13 : Nat := 0x404040404040404
def goal_13 : Nat := 0x400000000040404
def roots_13 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_13 : Lower dom_13 roots_13 goal_13 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x400040004000400, 18, 26)] (by decide +kernel) (by decide +kernel) low_12

def dom_18 : Nat := 0x404000004040000
def goal_18 : Nat := 0x400000000040000
def roots_18 : List Nat := [0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_18
def pairsG : List (Nat × Nat) := [(26, 58), (50, 58), (50, 18), (26, 18)]
def r1sG : List Nat := [0x1a, 0x32, 0x32, 0x1a]
def r2sG : List Nat := [0x3a, 0x3a, 0x12, 0x12]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x1a1a1a121212, 0x323232121212]
def goalM : Nat := goal_18 &&& dom_18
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
  | 2, 0 => 0xe4
  | 3, 0 => 0xd8
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe2d242
  | 3, 0 => 0xe2e4cd2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x80800000000000100000001000000002000000020000000000004040000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x6969
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 59 (i % 128)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_18 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xff00ff00, 24)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_18 == dom_18) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_18 goalM u ys) : RunD dom_18 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_18 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_18.map (· &&& dom_18)).sublists.all
  (rootCheck dom_18 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_18 roots_18 goal_18 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_18

theorem low_18 : Lower dom_18 roots_18 goal_18 4 := S_18.noCircuit

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0x501010101050505
def roots_58 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_58 : Lower dom_58 roots_58 goal_58 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x404040404040404, 24, 26)] (by decide +kernel) (by decide +kernel) low_13

def dom_69 : Nat := 0x500050005000500
def goal_69 : Nat := 0x500010001000500
def roots_69 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_69 : Lower dom_69 roots_69 goal_69 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x400040004000400, 24, 26)] (by decide +kernel) (by decide +kernel) low_12

def dom_84 : Nat := 0x505000005050000
def goal_84 : Nat := 0x501000001050000
def roots_84 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_84 : Lower dom_84 roots_84 goal_84 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x404000004040000, 24, 26)] (by decide +kernel) (by decide +kernel) low_18

def dom_225 : Nat := 0x808000008080000
def goal_225 : Nat := 0x800000000080000
def roots_225 : List Nat := [0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_225
def pairsG : List (Nat × Nat) := [(51, 59), (27, 59), (51, 19), (27, 19)]
def r1sG : List Nat := [0x33, 0x1b, 0x33, 0x1b]
def r2sG : List Nat := [0x3b, 0x3b, 0x13, 0x13]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x1b1b1b131313, 0x333333131313]
def goalM : Nat := goal_225 &&& dom_225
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
  | 3, 0 => 0x8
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
  | 2, 0 => 0xc6
  | 3, 0 => 0xb1
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x8242e2
  | 3, 0 => 0x82e4ce2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x808000000000000800000008000000008000000080000000000008080000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x5a5a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 60 (i % 128)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_225 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xff00ff00, 24)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_225 == dom_225) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_225 goalM u ys) : RunD dom_225 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_225 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_225.map (· &&& dom_225)).sublists.all
  (rootCheck dom_225 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_225 roots_225 goal_225 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_225

theorem low_225 : Lower dom_225 roots_225 goal_225 4 := S_225.noCircuit

def dom_226 : Nat := 0x808080808080808
def goal_226 : Nat := 0x800080000080808
def roots_226 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_226 : Lower dom_226 roots_226 goal_226 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x808000008080000, 11, 27)] (by decide +kernel) (by decide +kernel) low_225

def dom_259 : Nat := 0xa0a0a0a0a0a0a0a
def goal_259 : Nat := 0xa000a00020a0a0a
def roots_259 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_259 : Lower dom_259 roots_259 goal_259 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x808080808080808, 25, 27)] (by decide +kernel) (by decide +kernel) low_226

def dom_274 : Nat := 0xa0a00000a0a0000
def goal_274 : Nat := 0xa000000020a0000
def roots_274 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_274 : Lower dom_274 roots_274 goal_274 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x808000008080000, 25, 27)] (by decide +kernel) (by decide +kernel) low_225

def dom_394 : Nat := 0xc0c0c0c0c0c0c0c
def goal_394 : Nat := 0xc000800000c0c0c
def roots_394 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_394 : Lower dom_394 roots_394 goal_394 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x808080808080808, 42, 43)] (by decide +kernel) (by decide +kernel) low_13

def dom_399 : Nat := 0xc000c000c000c00
def goal_399 : Nat := 0xc00080000000c00
def roots_399 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_399 : Lower dom_399 roots_399 goal_399 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x800080008000800, 42, 43)] (by decide +kernel) (by decide +kernel) low_12

def dom_411 : Nat := 0xc0c00000c0c0000
def goal_411 : Nat := 0xc000000000c0000
def roots_411 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_411
def pairsG : List (Nat × Nat) := [(51, 59), (27, 59), (26, 58), (50, 58), (50, 18), (51, 19), (26, 18), (27, 19), (26, 59), (50, 59), (26, 19), (50, 19), (27, 58), (51, 58), (51, 18), (27, 18)]
def r1sG : List Nat := [0x33, 0x1b, 0x1a, 0x32, 0x32, 0x33, 0x1a, 0x1b, 0x1a, 0x32, 0x1a, 0x32, 0x1b, 0x33, 0x33, 0x1b]
def r2sG : List Nat := [0x3b, 0x3b, 0x3a, 0x3a, 0x12, 0x13, 0x12, 0x13, 0x3b, 0x3b, 0x13, 0x13, 0x3a, 0x3a, 0x12, 0x12]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x1a1a1a121212, 0x1b1b1b121212, 0x323232121212]
def goalM : Nat := goal_411 &&& dom_411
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
  | 3, 0 => 0x6
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42
  | 3, 0 => 0x34b93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c000000000000c0000000c00000000c0000000c000000000000c0c0000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x6a3995c66a3995c6
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x330f330fccf0ccf0
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 60 (i % 128)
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
  | 2 => 3
  | 3 => 6
  | _ => 0
def CVM : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def CVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x6
  | 3, 0 => 0x1a0
  | _, _ => 0
def CVAt (s i : Nat) := fld (CVD s (i / 512)) (CVW s) (i % 512)
def CAt (s h : Nat) := probeIndex (CBAt s) (CVAt s) (CBM s) (CVM s) h
def cutHintAt (i : Nat) := fld (HintB (i / 128)) 1 (i % 128)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_18 roots_18 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let q := CAt s h
  decide (q ≠ 0) && ((q - 1) % 64 == h >>> 26) &&
    checkCutByIdx s ws (cutHintAt ((q - 1) / 64))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_411 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_18 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xff00ff00, 24)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_411 == dom_411) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_411 goalM u ys) : RunD dom_411 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_411 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_411.map (· &&& dom_411)).sublists.all
  (rootCheck dom_411 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_411 roots_411 goal_411 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_411

theorem low_411 : Lower dom_411 roots_411 goal_411 4 := S_411.noCircuit

def dom_416 : Nat := 0xc0c0c0c0c0c0c0c
def goal_416 : Nat := 0xc000800000c0c0c
def roots_416 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_416
def pairsG : List (Nat × Nat) := [(51, 59), (27, 59), (42, 43), (35, 43), (26, 58), (50, 58), (42, 58), (50, 18), (51, 19), (26, 10), (26, 18), (42, 10), (27, 11), (34, 2), (27, 19), (35, 3), (26, 59), (35, 59), (50, 59), (42, 59), (34, 43), (34, 58), (35, 19), (34, 18), (26, 19), (34, 10), (50, 19), (35, 11), (26, 11), (42, 11), (27, 58), (34, 3), (51, 43), (51, 58), (27, 43), (51, 18), (27, 18), (35, 2), (26, 2), (42, 2), (50, 2), (27, 10), (51, 3), (27, 3), (34, 59), (34, 19), (34, 11), (50, 43), (26, 43), (35, 58), (35, 10), (42, 18), (50, 10), (35, 18), (51, 11), (26, 3), (50, 3), (42, 3), (27, 2), (51, 2), (42, 19), (50, 11), (51, 10)]
def r1sG : List Nat := [0x33, 0x1b, 0x2a, 0x23, 0x1a, 0x32, 0x2a, 0x32, 0x33, 0x1a, 0x1a, 0x2a, 0x1b, 0x22, 0x1b, 0x23, 0x1a, 0x23, 0x32, 0x2a, 0x22, 0x22, 0x23, 0x22, 0x1a, 0x22, 0x32, 0x23, 0x1a, 0x2a, 0x1b, 0x22, 0x33, 0x33, 0x1b, 0x33, 0x1b, 0x23, 0x1a, 0x2a, 0x32, 0x1b, 0x33, 0x1b, 0x22, 0x22, 0x22, 0x32, 0x1a, 0x23, 0x23, 0x2a, 0x32, 0x23, 0x33, 0x1a, 0x32, 0x2a, 0x1b, 0x33, 0x2a, 0x32, 0x33]
def r2sG : List Nat := [0x3b, 0x3b, 0x2b, 0x2b, 0x3a, 0x3a, 0x3a, 0x12, 0x13, 0xa, 0x12, 0xa, 0xb, 0x2, 0x13, 0x3, 0x3b, 0x3b, 0x3b, 0x3b, 0x2b, 0x3a, 0x13, 0x12, 0x13, 0xa, 0x13, 0xb, 0xb, 0xb, 0x3a, 0x3, 0x2b, 0x3a, 0x2b, 0x12, 0x12, 0x2, 0x2, 0x2, 0x2, 0xa, 0x3, 0x3, 0x3b, 0x13, 0xb, 0x2b, 0x2b, 0x3a, 0xa, 0x12, 0xa, 0x12, 0xb, 0x3, 0x3, 0x3, 0x2, 0x2, 0x13, 0xb, 0xa]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x1a1a1a020202, 0x1b1b1b020202, 0x222222020202]
def goalM : Nat := goal_416 &&& dom_416
def NN : Nat → Nat
  | 3 => 1
  | 4 => 9
  | 5 => 14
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
  | 4, 0 => 0xc0909
  | 5, 0 => 0x124786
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
  | 4 => 10
  | 5 => 16
  | 6 => 2
  | _ => 0
def HVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x1
  | 4, 0 => 0x7021564893
  | 5, 0 => 0x80c1d9042e67503ba
  | 6, 0 => 0x12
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
  | 3, 0 => 0xe843
  | 4, 0 => 0xb5204eda54b6204eb544e5324d5304b7504e9754eb514
  | 5, 0 => 0xedb955edb505edb755edcb55edb605edcb650eb5240db504fedb550eb6240db6040ed534edb5250eb754
  | 6, 0 => 0xedb54edb64
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c0c0c0c0c0000c0c0c0c00000000c0c00000c0c0000c0c000000000000c000c000c000c00c000c000c000000c000c0000000000c0008000c000800c0000000c00000080808080808080840404040404040400c0c0c000c0c0c00c000c000c000c0000c0c00000c0c0000c0000000c0000000000c0c0c0c
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffffffffffffffedfbd6aebbfaa7b76e8c7afaa82abd9e950850b040401a12d1215a8e212bcac5a242b51c425795890400401004042204810a5451015612090214a8a202ac25319838fd210b442d9ccf8e05bde977a7b7ef5abaefea9edd2edea571ded435248b9c282abeaa13090400401004042204810a5451015612
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x2057603e8bfe8bfe000e401d00fc01fc815180d22f7a2f980021002402f0073c0afa40ef47e34fe000e401d00fc01fc001c803a01f803fa043d007783f107f00042004805e00e6cf07f016f57f443e61f01fd215017787ffdeffdbfd0ff8c3f505bf10b81cb01bf573f96e842e83302ae1029d080d067ffc6ff8bfc0ff80
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x481021c2042840c50810a101142001840c3081061010c2001040420800210304204084041080000040000600008000080000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 60 (i % 128)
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
  | 4 => 7
  | 5 => 6
  | 6 => 2
  | _ => 0
def CBM : Nat → Nat
  | 4 => 15
  | 5 => 15
  | 6 => 0
  | _ => 0
def CBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x0
  | 4, 0 => 0xc723028649f0c205ad021208300
  | 5, 0 => 0x12000a01509110201082e380
  | 6, 0 => 0x2
  | _, _ => 0
def CBAt (s i : Nat) := fld (CBD s (i / 512)) (CBW s) (i % 512)
def CVW : Nat → Nat
  | 4 => 11
  | 5 => 10
  | 6 => 7
  | _ => 0
def CVM : Nat → Nat
  | 4 => 54
  | 5 => 51
  | 6 => 2
  | _ => 0
def CVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x0
  | 4, 0 => 0x136800000062b44acabe000168000870000003b4164d6f9c004947b000032401a02e65483094f2f798b145016b2973bca500ca0ea2e04eeb61073bc82c1e00984345ad1ccaa4d851169f0499
  | 5, 0 => 0x440023000055000160600c1b814334c70dcf233427038200900008c00064c138c87100228bc05000273a21a000ea3b0390642e4d40e0f8080fd13414e10f008
  | 6, 0 => 0xfc048
  | _, _ => 0
def CVAt (s i : Nat) := fld (CVD s (i / 512)) (CVW s) (i % 512)
def CAt (s h : Nat) := probeIndex (CBAt s) (CVAt s) (CBM s) (CVM s) h
def cutHintAt (i : Nat) := fld (HintB (i / 128)) 19 (i % 128)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_13 roots_13 5 s ws hint
  | 1 => checkCutEntry dom_226 roots_226 5 s ws hint
  | 2 => checkCutEntry dom_394 roots_394 6 s ws hint
  | 3 => checkCutEntry dom_399 roots_399 5 s ws hint
  | 4 => checkCutEntry dom_411 roots_411 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let q := CAt s h
  decide (q ≠ 0) && ((q - 1) % 64 == h >>> 26) &&
    checkCutByIdx s ws (cutHintAt ((q - 1) / 64))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_416 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_226 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_394 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_399 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_411 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_416 goalM u ys) : RunD dom_416 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_416 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 14 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 0 = true)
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
def RootG (s : Nat) := ((roots_416.map (· &&& dom_416)).sublists.all
  (rootCheck dom_416 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_416 roots_416 goal_416 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_416

theorem low_416 : Lower dom_416 roots_416 goal_416 7 := S_416.noCircuit

def dom_469 : Nat := 0xf0f0f0f0f0f0f0f
def goal_469 : Nat := 0xf010b01030f0f0f
def roots_469 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_469 : Lower dom_469 roots_469 goal_469 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0c0c0c0c, 24, 26)] (by decide +kernel) (by decide +kernel) low_416

def dom_483 : Nat := 0xf000f000f000f00
def goal_483 : Nat := 0xf000b0003000f00
def roots_483 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_483 : Lower dom_483 roots_483 goal_483 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a00, 42, 43)] (by decide +kernel) (by decide +kernel) low_69

def dom_501 : Nat := 0xf0f00000000
def goal_501 : Nat := 0xb0100000000
def roots_501 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00]
namespace S_501
def pairsG : List (Nat × Nat) := [(42, 43), (35, 43), (33, 41), (34, 32), (33, 32), (42, 40), (33, 43), (34, 43), (33, 40), (35, 41), (42, 41), (34, 40), (35, 32), (42, 32), (34, 41), (35, 40)]
def r1sG : List Nat := [0x2a, 0x23, 0x21, 0x22, 0x21, 0x2a, 0x21, 0x22, 0x21, 0x23, 0x2a, 0x22, 0x23, 0x2a, 0x22, 0x23]
def r2sG : List Nat := [0x2b, 0x2b, 0x29, 0x20, 0x20, 0x28, 0x2b, 0x2b, 0x28, 0x29, 0x29, 0x28, 0x20, 0x20, 0x29, 0x28]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x212121202020, 0x222222202020, 0x232323202020]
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
  | 0 => 0xf0000000000c0c00000000a0a0000000050500000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x2421feab93566ca9
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcfe700c346c7b938
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 44 (i % 128)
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

def dom_502 : Nat := 0xf0f00000f0f
def goal_502 : Nat := 0xb0100000f0f
def roots_502 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_502 : Lower dom_502 roots_502 goal_502 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000000, 1, 33)] (by decide +kernel) (by decide +kernel) low_501

def dom_504 : Nat := 0xf0f00000f0f0000
def goal_504 : Nat := 0xf010000030f0000
def roots_504 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_504 : Lower dom_504 roots_504 goal_504 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a00000a0a0000, 48, 49)] (by decide +kernel) (by decide +kernel) low_84

def dom_509 : Nat := 0xf0f00000f0f0000
def goal_509 : Nat := 0xf010000030f0000
def roots_509 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_509
def pairsG : List (Nat × Nat) := [(51, 59), (49, 57), (27, 59), (26, 58), (50, 58), (50, 18), (51, 19), (26, 18), (49, 17), (49, 48), (26, 24), (27, 19), (50, 48), (27, 25), (26, 59), (50, 59), (49, 59), (26, 19), (50, 19), (26, 56), (50, 56), (49, 25), (49, 56), (51, 57), (27, 58), (26, 25), (51, 58), (49, 19), (27, 57), (27, 24), (51, 18), (27, 18), (49, 16), (27, 17), (51, 48), (50, 16), (26, 16), (51, 17), (49, 58), (26, 57), (50, 57), (27, 56), (51, 56), (50, 24), (26, 48), (49, 24), (51, 25), (50, 17), (49, 18), (26, 17), (51, 16), (27, 16), (50, 25), (51, 24), (27, 48)]
def r1sG : List Nat := [0x33, 0x31, 0x1b, 0x1a, 0x32, 0x32, 0x33, 0x1a, 0x31, 0x31, 0x1a, 0x1b, 0x32, 0x1b, 0x1a, 0x32, 0x31, 0x1a, 0x32, 0x1a, 0x32, 0x31, 0x31, 0x33, 0x1b, 0x1a, 0x33, 0x31, 0x1b, 0x1b, 0x33, 0x1b, 0x31, 0x1b, 0x33, 0x32, 0x1a, 0x33, 0x31, 0x1a, 0x32, 0x1b, 0x33, 0x32, 0x1a, 0x31, 0x33, 0x32, 0x31, 0x1a, 0x33, 0x1b, 0x32, 0x33, 0x1b]
def r2sG : List Nat := [0x3b, 0x39, 0x3b, 0x3a, 0x3a, 0x12, 0x13, 0x12, 0x11, 0x30, 0x18, 0x13, 0x30, 0x19, 0x3b, 0x3b, 0x3b, 0x13, 0x13, 0x38, 0x38, 0x19, 0x38, 0x39, 0x3a, 0x19, 0x3a, 0x13, 0x39, 0x18, 0x12, 0x12, 0x10, 0x11, 0x30, 0x10, 0x10, 0x11, 0x3a, 0x39, 0x39, 0x38, 0x38, 0x18, 0x30, 0x18, 0x19, 0x11, 0x12, 0x11, 0x10, 0x10, 0x19, 0x18, 0x30]
def mpG : Nat := 0x7fffffffffffff
def pool6G : List Nat := [0x1a1a1a101010, 0x1b1b1b101010, 0x313131101010]
def goalM : Nat := goal_509 &&& dom_509
def NN : Nat → Nat
  | 3 => 1
  | 4 => 11
  | 5 => 21
  | 6 => 2
  | _ => 0
def HBW : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 6
  | 6 => 3
  | _ => 0
def HBM : Nat → Nat
  | 3 => 0
  | 4 => 3
  | 5 => 7
  | 6 => 0
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x1
  | 4, 0 => 0xf454
  | 5, 0 => 0x82a86180501
  | 6, 0 => 0x6
  | _, _ => 0
def HBAt (s i : Nat) := fld (HBD s (i / 512)) (HBW s) (i % 512)
def HVW : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 5
  | 6 => 2
  | _ => 0
def HVM : Nat → Nat
  | 3 => 1
  | 4 => 12
  | 5 => 24
  | 6 => 2
  | _ => 0
def HVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x1
  | 4, 0 => 0xa4080b6123975
  | 5, 0 => 0x102d68d700c0910005a928988ef18591
  | 6, 0 => 0x6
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
  | 3, 0 => 0x39433
  | 4, 0 => 0x8b96347104048b52448944144902048b90447144048904144942048bdc448b9054
  | 5, 0 => 0x7248048b92502ca2e4916307248a08a4a148b9262ac5c93956717248b17312458b9240a822e20900e4940917248059c5c92a822920522e624ab1724c458b9250ac5c920962e49c8a08b8a24
  | 6, 0 => 0x8b92448b9254
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0f00000f000000f0f00000c0c0000f0f000000000000f0c00000f0c0000f0c00000c0c0000f0000000f000000f0000000c000000f00000000000000e0e00000e0e0000e0e000000000000c0c00000c0c0000c0c00000c000000c0c000000000000c0000000c000000a0a00000a0a000050500000505000030f0000030f000030300000303000000f0000000f000000000000f0f0000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfffffffffffffffffffffffffffdaf6b6a67ac9b9fedfbef79efcfdfdbf7def3df9fb284a4acc29b232509495985364600000000000000fffffffffffffed7b5b533d64dcff6fdf7bcf7e7efedfbef79efcfd699a58892920e3284a4acc29b2336b333fef095a3929998021ed4b86bdada99eb26e604810421840c09af6b6a67ac9b9ca1292b30a6c8c
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xe0ff886ff3ec3f045f13777f6bfe00be20aece90fb16fc0ffffecff020f81bbbf91fec1bf00dfe7907c003e00aece00f8007c015d9c01f2783c5bf4fd3fe0007005607007c080206683e47e8000400501c01d0000800a03803a00010014070074960d10d53f4a3ed3e5de55816b8ffff7ff5fc7fc5fbfefccbe0dc0a7c81fe4030df03fe83bea262de0
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xe103a103a101a1008100610361016100410141002103210121000003000200010000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 60 (i % 128)
def p1At (i : Nat) := fld (W1 (i / 128)) 55 (i % 128)
def p2At (i : Nat) := fld (W2 (i / 128)) 55 (i % 128)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 20 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 20 0 = true)
def wireS (i : Nat) := if i < 20 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 20 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 20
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
  | 4 => 7
  | 5 => 6
  | 6 => 1
  | _ => 0
def CBM : Nat → Nat
  | 4 => 15
  | 5 => 7
  | 6 => 0
  | _ => 0
def CBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x0
  | 4, 0 => 0x3118498061040008289020819602
  | 5, 0 => 0x26491208e044
  | 6, 0 => 0x1
  | _, _ => 0
def CBAt (s i : Nat) := fld (CBD s (i / 512)) (CBW s) (i % 512)
def CVW : Nat → Nat
  | 4 => 11
  | 5 => 8
  | 6 => 6
  | _ => 0
def CVM : Nat → Nat
  | 4 => 58
  | 5 => 31
  | 6 => 1
  | _ => 0
def CVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x0
  | 4, 0 => 0x93c043777044a0000690ec6c090b4f528ded33bb33a80000038c59800137b57778500000250eccb94d07d0905ac92a8b8460f5fd0004c8124000002cc0b0ae2270e6000568d40584e12b8016fea741306e
  | 5, 0 => 0xd43034002200080f18271b64321c2813a590736d9f10402d000023b721b8a1
  | 6, 0 => 0x23
  | _, _ => 0
def CVAt (s i : Nat) := fld (CVD s (i / 512)) (CVW s) (i % 512)
def CAt (s h : Nat) := probeIndex (CBAt s) (CVAt s) (CBM s) (CVM s) h
def cutHintAt (i : Nat) := fld (HintB (i / 128)) 16 (i % 128)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_84 roots_84 5 s ws hint
  | 1 => checkCutEntry dom_274 roots_274 5 s ws hint
  | 2 => checkCutEntry dom_411 roots_411 4 s ws hint
  | 3 => checkCutEntry dom_504 roots_504 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let q := CAt s h
  decide (q ≠ 0) && ((q - 1) % 64 == h >>> 26) &&
    checkCutByIdx s ws (cutHintAt ((q - 1) / 64))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_509 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_84 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_274 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_411 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_504 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_509 goalM u ys) : RunD dom_509 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_509 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5 : ∀ i, 0 ≤ i → i < 21 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 21 0 = true)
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
def RootG (s : Nat) := ((roots_509.map (· &&& dom_509)).sublists.all
  (rootCheck dom_509 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_509 roots_509 goal_509 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_509

theorem low_509 : Lower dom_509 roots_509 goal_509 7 := S_509.noCircuit

def dom_514 : Nat := 0xf0f0f0f00000000
def goal_514 : Nat := 0xf010b0100000000
def roots_514 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_514 : Lower dom_514 roots_514 goal_514 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f000000000000, 42, 58)] (by decide +kernel) (by decide +kernel) low_501

def dom_515 : Nat := 0xf0f0f0f0f0f0f0f
def goal_515 : Nat := 0xf010b01030f0f0f
def roots_515 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_515
def pairsG : List (Nat × Nat) := [(51, 59), (49, 57), (27, 59), (42, 43), (35, 43), (26, 58), (33, 41), (50, 58), (42, 58), (50, 18), (51, 19), (26, 10), (26, 18), (49, 17), (42, 10), (27, 11), (34, 32), (49, 48), (34, 2), (26, 24), (27, 19), (35, 3), (50, 48), (33, 1), (27, 25), (33, 32), (42, 40), (26, 59), (35, 59), (50, 59), (42, 59), (33, 57), (33, 43), (34, 43), (49, 59), (34, 58), (35, 19), (33, 40), (34, 18), (35, 41), (26, 19), (34, 10), (50, 19), (33, 17), (42, 41), (35, 11), (33, 48), (33, 3), (26, 11), (26, 56), (42, 11), (42, 56), (50, 56), (49, 25), (49, 56), (51, 57), (34, 48), (27, 58), (34, 3), (26, 25), (51, 43), (51, 58), (49, 41), (49, 19), (27, 43), (27, 57), (34, 40), (33, 9), (35, 1), (27, 24), (35, 32), (34, 0), (50, 32), (51, 18), (42, 32), (27, 9), (27, 18), (35, 2), (26, 2), (42, 2), (50, 2), (27, 10), (49, 16), (51, 3), (27, 17), (51, 48), (50, 16), (26, 16), (49, 32), (49, 1), (42, 8), (51, 17), (26, 8), (27, 3), (33, 0), (34, 59), (33, 59), (49, 58), (34, 19), (34, 41), (34, 56), (34, 11), (33, 25), (49, 43), (33, 56), (33, 11), (35, 57), (26, 57), (50, 43), (42, 57), (26, 43), (50, 57), (33, 19), (35, 58), (35, 10), (49, 40), (51, 41), (42, 18), (42, 9), (26, 9), (34, 1), (50, 10), (33, 8), (35, 9), (27, 56), (35, 18), (49, 3), (42, 24)]
def r1sG : List Nat := [0x33, 0x31, 0x1b, 0x2a, 0x23, 0x1a, 0x21, 0x32, 0x2a, 0x32, 0x33, 0x1a, 0x1a, 0x31, 0x2a, 0x1b, 0x22, 0x31, 0x22, 0x1a, 0x1b, 0x23, 0x32, 0x21, 0x1b, 0x21, 0x2a, 0x1a, 0x23, 0x32, 0x2a, 0x21, 0x21, 0x22, 0x31, 0x22, 0x23, 0x21, 0x22, 0x23, 0x1a, 0x22, 0x32, 0x21, 0x2a, 0x23, 0x21, 0x21, 0x1a, 0x1a, 0x2a, 0x2a, 0x32, 0x31, 0x31, 0x33, 0x22, 0x1b, 0x22, 0x1a, 0x33, 0x33, 0x31, 0x31, 0x1b, 0x1b, 0x22, 0x21, 0x23, 0x1b, 0x23, 0x22, 0x32, 0x33, 0x2a, 0x1b, 0x1b, 0x23, 0x1a, 0x2a, 0x32, 0x1b, 0x31, 0x33, 0x1b, 0x33, 0x32, 0x1a, 0x31, 0x31, 0x2a, 0x33, 0x1a, 0x1b, 0x21, 0x22, 0x21, 0x31, 0x22, 0x22, 0x22, 0x22, 0x21, 0x31, 0x21, 0x21, 0x23, 0x1a, 0x32, 0x2a, 0x1a, 0x32, 0x21, 0x23, 0x23, 0x31, 0x33, 0x2a, 0x2a, 0x1a, 0x22, 0x32, 0x21, 0x23, 0x1b, 0x23, 0x31, 0x2a]
def r2sG : List Nat := [0x3b, 0x39, 0x3b, 0x2b, 0x2b, 0x3a, 0x29, 0x3a, 0x3a, 0x12, 0x13, 0xa, 0x12, 0x11, 0xa, 0xb, 0x20, 0x30, 0x2, 0x18, 0x13, 0x3, 0x30, 0x1, 0x19, 0x20, 0x28, 0x3b, 0x3b, 0x3b, 0x3b, 0x39, 0x2b, 0x2b, 0x3b, 0x3a, 0x13, 0x28, 0x12, 0x29, 0x13, 0xa, 0x13, 0x11, 0x29, 0xb, 0x30, 0x3, 0xb, 0x38, 0xb, 0x38, 0x38, 0x19, 0x38, 0x39, 0x30, 0x3a, 0x3, 0x19, 0x2b, 0x3a, 0x29, 0x13, 0x2b, 0x39, 0x28, 0x9, 0x1, 0x18, 0x20, 0x0, 0x20, 0x12, 0x20, 0x9, 0x12, 0x2, 0x2, 0x2, 0x2, 0xa, 0x10, 0x3, 0x11, 0x30, 0x10, 0x10, 0x20, 0x1, 0x8, 0x11, 0x8, 0x3, 0x0, 0x3b, 0x3b, 0x3a, 0x13, 0x29, 0x38, 0xb, 0x19, 0x2b, 0x38, 0xb, 0x39, 0x39, 0x2b, 0x39, 0x2b, 0x39, 0x13, 0x3a, 0xa, 0x28, 0x29, 0x12, 0x9, 0x9, 0x1, 0xa, 0x8, 0x9, 0x38, 0x12, 0x3, 0x18]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x1a1a1a000000, 0x1b1b1b000000, 0x212121000000]
def goalM : Nat := goal_515 &&& dom_515
def NN : Nat → Nat
  | 3 => 5
  | 4 => 18
  | 5 => 206
  | 6 => 366
  | 7 => 110
  | 8 => 8
  | _ => 0
def HBW : Nat → Nat
  | 3 => 3
  | 4 => 4
  | 5 => 8
  | 6 => 8
  | 7 => 8
  | 8 => 4
  | _ => 0
def HBM : Nat → Nat
  | 3 => 1
  | 4 => 7
  | 5 => 63
  | 6 => 127
  | 7 => 31
  | 8 => 3
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x23
  | 4, 0 => 0x7225126a
  | 5, 0 => 0x200069d92890a7b0a047720027326260404240054690a0e020218025b550e1c105a4934331c4e02022e06020e1e1000191a38183c0412082e3c0034021a0802
  | 6, 0 => 0x14567814c50054261808b3a1429b95142a04b8141442023a081e44020487021802104a7f6c08670004140632064f083e0c02001802522a1a490802180210600400043600060c181a0400261a180c04000c0202001200450c020e022841000414242804040208023d0630100a060202211d1310020211041418000602000a0e05
  | 7, 0 => 0x8f00c020a1c023402021c1518100f04050a220e201004022402080402100304
  | 8, 0 => 0x1840
  | _, _ => 0
def HBAt (s i : Nat) := fld (HBD s (i / 512)) (HBW s) (i % 512)
def HVW : Nat → Nat
  | 3 => 3
  | 4 => 5
  | 5 => 8
  | 6 => 9
  | 7 => 7
  | 8 => 4
  | _ => 0
def HVM : Nat → Nat
  | 3 => 5
  | 4 => 21
  | 5 => 240
  | 6 => 427
  | 7 => 128
  | 8 => 9
  | _ => 0
def HVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x29614
  | 4, 0 => 0x13132880141cb0350700e402858f
  | 5, 0 => 0xc6007a60c7713cbf89006b8877063100980054c9003b4c004009b62aaa004acc5820b8ce689587055f84158e7c3000390000b96900133300550e00004635446a0d231b2975007b902891009a96a26eb451008a839c860c182f5aa40819003d4861b7003e00730016490bc10067008c001c0000240317706d783600a97466005e4eac620065b102c4af80b5c3007e1f0000b2b02b7f0025641a002d049bbe0076b38fad815c4b726314cba3c0531e01ae570a4fc5cd9479ca3485aba65b56bc1142a52e6cc83a6f970f4712997d829e37ba5221928d5d503f07bb9da7a8a0a127c2433832414593591d229f2c264d108bbd
  | 6, 0 => 0x83251a200380007eb9001ee4715003d4aa007e131055347511e36a00001200000546794a005a156154a97ed6007a0023f0a9314a3600403ac00c39f36a355aa60016345002d6540600000007833022ce009b9aa6cbc622a8cb6d0000292ef0007e1cc563474e4002c8351412003757ab716ceaac00a9309f1411396e4f5b3b5b89e35004f5fd3b4b42d132c6c916c5309a00106910d0006e00999f0d8bf51a9942ff00001cc283b9ea2c4d3f1d2435f0015c0165340410ead6fb5dd00f00291fab87d01e07040021533540018800d0803a9316329ac1b8b40007000b6694bc842ca426e310d00395c6691f32400501c9e400305105e9e3c0043dc10745d80161100379d800a580001287123e210200205674e2a0f44c001700248f76a2ec0060003a4400086124b92515282c20394801dc0098864b1016a9c426ba668ec00be0a0ca80564f4fd5c3a11da5ec319aaa5992d21a48534637000562437bc1ce88a8026242f8f0011a0e7680066af2500000218c8d1b05d36939268684b3d8e4670cada7142245de6e489d79f202424e5ad55321cd960a9159a65089c5365c1e56121515c00d5e38410da693aa7aed0ac8f26017938611b100a25a1119c2c4702d64c625a18e2227f3ec159ca5ac321180c3ab2ad89f0c4809697593ec3ac10236cd747
  | 7, 0 => 0x277211e67a090c0342b2b0b00f8b800f1c81170cc780874dbe2c3b6f941a9b18001b173b4b90d325a1b59300ab2808908d9f0b05fd73c000000020ca31914e6e0120068014af5860024a9800075a6ae8901d25b51dcd6d4311482a808d3805d680a7abb945b220024acc7abea60b3365ca
  | 8, 0 => 0x46871532
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 46
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x1d49913eb4869e5baf8e9110674a8913
  | 4, 0 => 0xeb7608a4eb7673d4fb96ec1401d69113eb9eebe474e110e4eb9ac414eb764414bae911b4e9487034bae111a4bae99aa4eb5e9114cd760834eb5e90e4bae97a24eb9adc14a6bd3034
  | 5, 0 => 0x3ed8ab0502f5df760a25f975d3840bd609f1c1178202e381add82e11035eb6e0af56bd6c5582a97ae7829892febae9c205ebc609f1cbd78587e81785d74c912d55698b835eb760ab0eb760ab160d7ac15e8072f082e910e5bb5501706bd6141403960ab4c481af574bd5a65bb0501206bd73d8ab057af0bafcfaf5bae97a05eb75fa008b7609f080d7ad5828872f5baacb8b5eb05c1f1cbaaeba70a96ed582e912f582ad30c5eaad31724bd6d5582ad7acf82bd32f5df620a0582bd5a606bd6ec140317add7abd5af5ba80b925e10510e06b62ac1560d7add74e0fadd82bd0035eb74f9708b76b41400d4075cd760a75ab055905ebaaece82bc20ac1c0d7add827cdaf5bb55f2b5eb7609212bd78222e396ed582881af5df7609f5eb75fb840b760b83e0d7aeebb0502f0bb051005ab4e0a606bc20a01c0d7ad882ac92f5c35608e5bb560ac06bd634170397addaa88baf5e97690e5eb760a224b76ac1400d6ac1569c1af5bb059aa5e17511706bd6ec674e17add82802af5ab04f8e5eb7634136bd6ebf6e8170ddab041ad8ab050035e104f8e06bd6ec136517add82bd12c140382035eb96ed582bd785d40616ec682e01af5ab0558f5eb55f2b4cbd6ac140417add828092f5bae99ab5eb76abe40bc20aa1c0d78c140381af0bb0511a5eb82ed582bd70ddaa5d7ad8aa80baf5ab056ab5eae9c201cbd781f2e397aa02e3822ddab04f835eb2e0af4cbd6ebd70a96ac158981af5c3760925eb620a024beaeba70a96ec166ac1af5e1762c15ebc50171cb92ec174a97ac1406c72ddab055035eb75e3856bd60b940397abd70ac72f5bb0a0a05eb7683856bc2ebf400d7af0d57572c170807035eb76a9f2ebd785c82817add7480daf5b7560aa5eb86ec15ebd6c415e817add827c92faeb767415eb760b740b75d38400d785d3e5c1add405c2035eb760aa24bd63c15ead73ddab041ae4bb055035eb75eab36bd72d582997ad8ab0512dd8280d835f5d735d82b75eb8560d7c5d74e15af582887045eb75db856bbeec1400d7add82bcfadd82e91045fb62ac156bd725d80ad7af1828872f0bae9aaa5eb560ab4ebd725d545d405d74e11200ebd290e4e175d3844bd785d82857ad9ab055afdeb9eec15ebbeea02ebd64c15e996dd582ac1af5b1560a05eb9aed582bd6ecd70ad7ac15698f2f5bb050155ebc2ebf44b760a2080d7add8280f2dd82ac9035eb05c221cb560a01c0d7adfbb560af5bb160b85eb760aa16bd70d8ab057adbaaacbae7ab053035eb760ab2cbd6dc156497af0baf902f5b905c205eb75d3844bd6ea22e117af0c1760af5bb1a0af5c97559706bd6aa02e3974dd74e15af5bae15995eb75c2034bd6ec1446d7add87057af5828090e5eb62ac13ebd6ec482e16f5582801af5cf553175
  | 6, 0 => 0x1d73d582997addab055836ebc1d325699be75e1760a0601c20a01c0d7af0cf560a66ebc2c414039bcf5e10558e6eb560b25699baf0bae9920601d725d565d7aecab055a66f5d6ec1566dbaf056a0b8e6eb560ab4639bad582ad00e6e1aaeab2e0daed582ad4036f1d6ec170adbaddab059206ebc325d565dbaf0d1760ab6ebb2ed58281baf082e900e6f5760b8560dbaddb7055846f5d78415439baf0bb05eaa601560ab4c0d7ad8ab055a66e10592b4c0dbaf0bb05aaa6ebc2ebd64adbd70bb05d2a6e1055a31c0d8075e080b8e5e1055a01c0d8075bb05c225efd6ec15611b85582ad30360176ac1400d785d82ad3836eb055a61c11bae7bb560a36fdd78588281baddb1560a06e1760b2400dbcf5bb560ab6e1b2ec1400dbaf0bb05e2b6ebc2ec17089bae4bb055836ebc20bd5639b85dab050036eb560ba5699baddaaad4176ebc2ed082adbaf0bb04f8e6eb760a01c11baeabb051846eb760b8406dbae9bb055846eb76ac174818075aaad317501d6ec1562d7d75bb560aa6e176c41400dbaf2e1760ab6ebc15a02e39bc70d9760ab6ebc2aab4c5db85d56a0b836bb560ab460d8075bb550175bb560ab400dbaf08280703601d60ab4c497af082ad31d6ebc365d405dbaf0bb0558f6ebc2eba6aadbaf0bb550176e1760ba400dbaf0bb050106fdd785d827dbd75ab0558e6eb76ac17aadbaf082ad3126fdd6ec140118075bb050125ebc2ec14075baddb705c2b6ebc2ec156a5bc70bb620ab6ebc34dd828d8075bb04f845ebc2ec140498070ba80b835ebc2ec16081bef5e1760a06eb560ab4c0dbc75e10558e6ebc2ed8405daec156982036f3d785d565dbaf0bb056ab6eb05c2b4c39baddaaad0176ebc2ec14009bd7082ac7036e1760bd560dbc70bb05d2b6eb76ac1400dbaf0bb05dab6e1760ac4c0dbaf3e1760ab6e1760b5560dbadd82e100e601d60af56997af0bb050006eba6ec170adbadd82ad1926eb760ab4049badd9905c2b601d784144397d75e175517601d6c5582ad7af082bd5a6601d6ec15e814070bb05d225e1755a02e0dbadd74e15a66eb755a62e11bc75bb560ab6ebc2ec15e81be75bb05c206ebaaec15411baf082ad28e6f5d782b2e39bd5dab055836fdd6ec17081badd82ad31b6ebc2edb82a9baf0bb0559c6ebc2ecd82ad8075bb560a2501d6ec1707d7af0bb059226eb767c17099badd82bd5a06ebc365d8289aec170ad3036ebc2ed58289baf0ba80b836ebc2ec1707d8075e10500e5ebc315d82adbaf0bb05b206ebc2dc15639bd75bb55597601c2ec1440d7af0d3760aa6eb56a415699baf0bb620a26efd78415639baf0bb055886edd785d8281bd75bb055926eb76ad48281bc75e1755976ebc25c16499b85d82801816ebc2ec17489bd70baacb836ebaaec170a98070bb05603501d6ed582817af0bb055a76eb76dd582adb869bb05d2b6eb62ac156a18075e1751175ebc2ec15665baf0bb0501a6d5760ab080dbbf5bb560ab6ebc2ed982ad8070bb050035f5d6ec15eadb85db7055836ebc2ed882818075c376ac1501d6c5582817af0b1059206fdc2ec174818075e104f8e501d60a01c117ef5bb560ab6ebc30ddab05baf0b1560a06e1055a61c0d8075bb1a0b85e1760ab480dbaf0bb051036ebaaeba70adbae7bb560a66ebaaeab2e11baf0bb1a0b86e1760a01c0db86abb05183601d784154394075e30500e5e1a6ec1560dbac170bd5a66ebc2edb565dbad8ab055a36eb62ac15681baeabb0559b6ebc36dd82a9badd82e17a06eb0592b4c11bac1568c7046eb055a01c11baf0bafd5a8601d6ed5827d7af05698b8e6ebc2ec1647daed582ad3036eb05c2b5039badd82c90046ebc365d827db55d82e15836eb760b566adbaf0bb5609f6ebc2ea02e39b85d82b1403601d6ec166ad7af0db0558e6fdc2ec1400dbaf182ad18e6ebc60ab40398075bb560aa5ebc34dd565db86abb05d2a6ebc31dd82adbaf0bb05003601d785d7e814070bb04f83501760a0080d7af0bb6209f6e17aec1400dbaddb105004601d60b840397ff5c9760ab6eb760b86c81badd74e15a86
  | 6, 1 => 0xeb76aab4c5dbaf082e100e601c2ec1540d7af0bb05d1f6ebc20ad5639baf0bb620aa6eb760ba4011bf75e1750176f5d6ec15411badd82ad312601d6eba70817af0bafd5a36ebc2ebf56818075e174f975bb055a3080d8075ba80b845bb055a0080d807082ac7035e1755a62e0dbd75b1560ab6eb05c2b4039bad582ad3126eb560b85699baf0bae9c206bb05c2b500d8075cf76ac1501d725d82a97af0bb050066fbd6ac15699b86abb055036e1760ac460dbd7582ac7046eb760bd5611bdf5e1760a06ebb2ec17081baddab050126e1b6ec1560dbaddab05c206ebc325d82a98075bb0501b5ebc2ec17e81badd82d55846fbd6ed582818075baf5c2b5ebc2ec1406dbaf0bb058ab6f5d78c156398075df760a05ebc2ec14005805d82e10035eb75d385681baf0bb055a56ebc2ebd70adbadd5680b846eb760af5699baddb105c206e1760ab520dbaf0bb04f836f3d6ec170adbaf0bb0510e6ebc37dd8281badd828020360176ac1560d7ac164bd5a66e1760b8400dbaf0d5755176eb560af5699baf0bb520a06ebc36dd565dbaebbb05c206eb760b25e81badd82ad01b6e1760a00609baf0bb05a2b6ebc2eda82adbd75bb05c2a6eb76ac15e81baefbb055a36ebbeec15681b85d82801806f1d6ec15611aec170ad003601d6dd582ad7ad582ad40e6e176c41560dbb75e10500e6ebc2dc164adbd5d82ac2036fdd785d8289baf082ac7036ebc2dd582adbaf0bb2a0ab6f5d60b85639baf0bb055a46ebc2ec156418075bb05104501d6ec156494064bb055835e1055a81c0d8075ab0500e5eb8aed582adbaf0bb320ab6ebc20b24039baf0d90500e6e192ec1560dbaf0ab0500e6eb760b8400dbd75bae9c2b6f5d6eab2e11bae4bb05d2b6
  | 7, 0 => 0x3d75e1760b256febaf0d9760ab7f5d785dab055b80f1d785d82ad8075bb05c2b4cdd785d82ad1837ebc2ec156801b80f5c2ec1560dbd75e176c4156fd785d82e15a670003af0bb0512faebc2ec174adc07aebc2eab2ec03aeabb0558460003af0bb050280ebc2edb82adbaf0bb055a81ce03bf5e1760ab601d784156987300ebc2ec140398075e1aaec146c03af0d3760ab6fdd785d82ad4380eb76ac156998075d5760b856dd785d82c95a67ebc365d82ad33f5e1760ab4639faf0bb055a01ce03f75e1760a06ebc2ed582ad33f5e1aaec170adc000ebc2ec13ea00075bb05004501c2ec156981b75e176c415699c000ebc2ec154bfbaf0bb055a37fdd785d82ad03f5e1760ba5699c075bb055a308c03add82ad00460003af082ac7280ebc2eab4c5d8075bb05c2b50c03af0d5760aa601d786dbb055b7aebc2ec15639c000eb760b840a00075bb560ab501d785d82e10375e1760ab4c0dc000e1760ab06a03add82e15a0601d785db1055b00f5d6ec15611baf0d9aaec156fd785d82e15a070003ae4bb055a80ebc20ab50398070d5760ab06c03af0c9760ab6ebc355d82e95b8001d784140394075e1aaeab2ec03addab055a86ebc2ec164ad4380ebc2ec1560d807aeb760b856c00075ab055a6501d784164ad337aebc2ec170adc075e1055a31cc03af082ad00e601d785582ad3300e1760ab500d8000eb76ac140bd785db1055a8701d785d82c90300ebc365d82818075e176ac140dd786abb055837ebc2ec174ad438001c2ec1400d4075e176c4140c03cf5e1760ab601d785d56a0bb00eb76ac1568d8075bb560ab40dd785d82c95a07ebc365d82ad1bf5e1b2ec15681faf0bb560ab46fd785dab055a0701d785d82e90300f5d785d82a98070bb055a306c00075e175017501c2ec156801b75e176c41568dfaf0bb620ab40e03add82ad304601ebaf082ac7300ebc2ec17aadbaf0bb055a806e03af0bb05aab6ebc2ec174ad0380ebc2eab405d8075e1760a006c03d75bb560ab6
  | 8, 0 => 0xebc355d82adbaf0bb055a8601d785d82817af0bb055a36ebc2ec15681bd75e1760ab6ebc2ec156998075e1760ab5
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0f0f0f0f0a0000f0f0f0f0f000f00f0f0f0f0f000000f0f0f0f0c0c0000f0f0f0f0c000c00f0f0f0f0a0a0a0af0f0f0f0a0a0000f0f0f0f0a000a00f0f0f0f08080808f0f0f0f000f000ff0f0f0f00000000f0f0a0a0f0f0000f0f0a000a000a00f0f080808080808f0f000f0f0f000ff0f00000f0f0000f0f00000f000000f0f00000c000000f0f00000a0a0000f0f000000000000f0c0f000f0c0f00f0a0f0a0f0a0f0af0a0f0a00000000f0a0f000a0a0000f0a0a0a0f0a0a0af0a0a0a0f000000f0a0a0a00000000f0a00000f0a0000f080f0808080808f0808080f080808f0505050f050505f0505050f000000f05050500000000f000f000f0f0f0ff000f000f000f00f000f000c000000f000f000a000a00f000f000a000000f000f0008000800f000f0000000000f000a000f000000f0000000f0f0000f0000000f000000f00000000000000e0e0e0e0e0e0e0ee0e0e0e0c0c0c0ce0e0e0e00000000e0e0c0c0a0a0000e0e0a0a0e0e0a0ae0e0a0a0c0c0000e0c0e0c0a000a00e0c0a000e0c0a00e0a0e0a0e0a0e0ae0a0c000e0a0c00e0a0a0a0e0a0a0ae0a0a0a0c080000e000a000e000a00d0d05050d0d0505d0d05050c0c0000d0d050500000000d0505050d050505c0f000f0c0f000fc0c0c0c0c0c0c0cc0c0c0c0c080000c0c0c0c0c000c00c0c0c0c0c000000c0c0c0c08080808c0c0c0c08080000c0c0c0c08000800c0c0c0c00000000c0c000c0c0c000cc0c00000c0c0000c0c00000c000000c0c000000000000c080c080c080c08c080c0800000000c0800000c080000c000c000c000c00c000c0008000800c000c0000000000c0000000c000000b0b0b0b03030303a0f000f0a0f000fa0a0a0a0f0f0f0fa0a0a0a0a0a0a0aa0a0a0a00000000a0a00000f0f0f0fa0a00000a0a0000a000a000f0f0f0fa000a000a000a0080f080f080f080f80808080f0f0f0f80808080808080850505050f0f0f0f50505050f000f0050505050505050550505050000000030f0f0f030f0f0f30f030f030f030f3070307030703073030f0f03030f0f30303030f0f0f0f3030303070707073030303030f030f3030303030303033020f0a03020f0a3000f0003000f0010105050101050510101010303030300f0f0f000f0f0f00f050f000f0f0f00f000f0f0f0f0f00f000f050f050f00f000f000f000f00e040e000c0c0c00c0c0c000c0c0c0050f0f00050f0f0050505000f0f0f00505050005050500500050f0f0f0f0040c0c00040c0c0000f0f0f0f0f0f0000f0f000f0f0f0000f0f00000f0f00000000f0f0f0f00000000f0f000000000000f000f0000000000c0c0c0c
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fb7ffef7fbffff7fcfefff7f7e7dfff7fb7ffef7fbffff7fcfefff7f7e7dfff7fb7ffef7fbffff7fcfefff7f7e7dfff7fb7ffef7fbffff7fcfefff7f7e7dfef7fb7ffcf6da7dcf5fcfefff6e767dbef7fb7ffcf6da7dcf5fcfefff6e767db7e9fdfc37bff7b7bfaf3edb5bbfabef7521890822b7f1b23f2f004042152a6877a1e94822b7f3b73f2f024943172a6977f9fdffffbff7bfffff3efffbbffbef75298d8823bff5b23faf30504295abea75298d8823bff5b23faf30504295abea75298d8823bff5b23faf30504295abea7521890822b7f1b23f2f004042152a687421890820b6d0300f0f004042042268392f0f8003cfbdf233a9f15006d58dfadfcff6fc37fbefe7bfaeff9b5dfbafd7fec7f27c34f2ca658f0ecf8b5d6a2655bd07820822f3e9e23f2ec10044512e50f7c9f4fc37bbe7a7bfae3e9b59bbabc777c9f4fc37bbe7a7bfae3e9b59bbabc776c1f07c34b2c2258f0e0e8b592a22453509848823bbe5a23fae30104091abc27b87624002c3abe73328c30905530c51d38964c0038ba7a733a83219019389c3593e0f83cb4d3dda70f1f174a6d5ddbac93e0f83cb4d3dda70f1f174a6d5ddbac8360b03c84418584051c164a6445438890e068003492dc230a0f11004d18d92c90e068003492dc230a0f11004d18d92c90e068003492dc230a0f11004d18d92c9060200024129c23020c10004510c10c9060200024129c23020c10004510c10c9060200024129c23020c10004510c10c8060200004008400000c10004400410810804800309258230a0301000918982410804800309258230a0301000918982410804800309258230a0301000918982400000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffef7fb7ffcf6da7dcf5fcfefff6e767dbfb7eb4beaf7fbff7f7fc36de7577e79f7e9fdfc37bff7b7bfaf3edb5bbfabef77e9fdfc37bff7b7bfaf3edb5bbfabef7bb76b43cac7bbff7379c36da7575c79d1290d80038fb5b233a93050029589ea5fcff6fc37fbefe7bfaeff9b5dfbafd7fd0f868823fbede23faef11044d1afd2f7c9f4fc37bbe7a7bfae3e9b59bbabc777c9f4fc37bbe7a7bfae3e9b59bbabc7710804800309258230a0301000918982493f0f83cbcfbdfa73f9f174a6d5ddfad93f0f83cbcfbdfa73f9f174a6d5ddfad8370b03c8c698784359c164a6445478993e0f83cb4d3dda70f1f174a6d5ddbac7f9fdffffbff7bfffff3efffbbffbef7bbf6fc3cbcfbfff73f9f37da7d7ddfbdbbf6fc3cbcfbfff73f9f37da7d7ddfbdbbf6fc3cbcfbfff73f9f37da7d7ddfbdbbf6fc3cbcfbfff73f9f37da7d7ddfbdbb76b43cac7bbff7379c36da7575c79dbb76b43cac7bbff7379c36da7575c79dbb76b43cac7bbff7379c36da7575c79dab76b43c8c69a7d4359c36da746547993b96dc3cb8fb7bf73f9327da397d9eb51290d80038fb5b233a93050029589ea51290d80038fb5b233a93050029589ea502109000086903003090040020400681b8f66c003cbafe733a8f31905d38dd3da87624000c28a650308c3090542045191090480038ba5a233a83010009189c2590e068003492dc230a0f11004d18d92c9060200024129c23020c10004510c10c8060200004008400000c10004400410810804800309258230a030100091898246c1f07c34b2c2258f0e0e8b592a224537f1f97ffeb7f3bfff7f0eeffb3f7a6d77c9f4fc37bbe7a7bfae3e9b59bbabc777c1f07c36b3e3a7bf2e0e8b593b2a4576c1f07c34b2c2258f0e0e8b592a22453509848823bbe5a23fae30104091abc27501800822b3e1a23f2e000040112a40710804800309258230a03010009189824100000002012182302000000011080047f1f97ffeb7f3bfff7f0eeffb3f7a6d738964c0038ba7a733a83219019389c3538160400283a3a73328020901130841593e0f83cb4d3dda70f1f174a6d5ddbac93e0f83cb4d3dda70f1f174a6d5ddbac83e0f83c94c1c5840d1f174a6c4d5ba88360b03c84418584051c164a64454388ef7fb7ffcf6da7dcf5fcfefff6e767db6f1f97ffcb6d23dcf5f0eeffb2e726d3470993ffc345018cc570ce6fa2c722c2ed6f27ffc704a4dcc56cfaffd6a7615a54894bc37396582bca63c9258b9ab86644894bc353844008c863c9258a8a3862440903c343040008c060c82582822042440903c343040008c060c82582822042ec6f27c34704a458c06cf8b5d6a2615a8060200004008400000c1000440041088160203c84008484050c124a4405410800000000000000000000000000000000ef7fb7ffcf6da7dcf5fcfefff6e767dbef7fb7ffcf6da7dcf5fcfefff6e767db7f9fdffffbff7bfffff3efffbbffbef76f9fdfffdbed63dcfdf3efffbaef3ef36f1f97ffcb6d23dcf5f0eeffb2e726d3ef7fb7ffcf6da7dcf5fcfefff6e767dbab76b43c8c69a7d4359c36da74654799af67b77dc441a5dc051cfefbf6e543d88360b03c84418584051c164a644543888360b03c84418584051c164a644543881380d83cb0d359a70f13074a295d9aa4ab66b43c8441a5d4051c36da74654398bde76f7df492fcff0f0ffbfbdfbdd97cad67277dc400a4dc050cfafbd6a54158ad67277dc400a4dc050cfafbd6a5415810804800309258230a0301000918982410804800309258230a0301000918982410804800309258230a0301000918982410804800309258230a03010009189824
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x901bfddf89300567fbfa5dbfff5b25ff9edefffb95220d6f7bff72afff4bc9ff901afddb812005677bfa50afff4b01ff303bfd9f81201747f3da55fffe5317ff121effbb8122054773df72affe43c9ff59dbffffab380d5ffffffdbffff3a5ff101bfddf89300547fbfa5dbfff5325ff18dafffb81200d4f7bff70afff4381ff501bffbfa1280547f7dff5bffe7385ff713bfd9febfdf7d7f7daddfffef737ff101afd9b8120054773da50affe4301ffb033fddf88f41223fbfa5ddff95a37ff18d2fffb8020080b7bff708ff94281ff5003ffb7a0280003b7dfe51ff87285bff123ad57ebfdf7f2affacd5cfbff37a7b023ad5788f41222abfa4d5cf95a37a79002ad53802000222bfa400cf94a01a71002ad138020000223da400cf84201a71003ad5788300002abfa4d1cf95225a71002ad138020000223da400cf84201a7beffffff94021a2ffaff37fffd18dfffdfdfffffbe1a083ffeffbfbffdb8edff101afd9b8000000772da10affc0001ff101bfddf88100007fafa1dbffd1025ffd9d3ffffaa18083bfeffbd9ff9b8a5ff9012fddb800000237afa108ff90801ff1012fd9b8000000372da108ff80001ff9003ad5788100022aafa0d1cf91825a7501bffbfa0080007f6dfb5bffc3085ffd003fff7a0080023beffa51ff93885bfb62ead53d5e7f7e62bfa426cff4f5ba7900aad53812005662bfa402cff4b01a7100aad138120054623da402cfe4301a7fffffffffedffabffeffbffffdbcffff9edefffb9402082f7aff32affd08c9ff101afd9b8000000772da10affc0001ff18dafffb8000080f7aff30affd0081ff101afddb800000077afa10affd0001ff101affbb8000000772df30affc0081ff101afd9b8000000772da10affc0001ff9012fddb800000237afa108ff90801ffb023ad5788d41222aafa0d5cf91837a79002ad53800000222afa000cf90801a71002ad138000000222da000cf80001a76bf7feefaa1bfa1bfea5bfdff9b4ffff6237feafa00bf203f685b7dff834dfff0012fc8b800000037280108ff80001ff0003fcc788100003baa00d1ff91025bf69f3feefaa181a1bfea5bddff9b0b7ff2033fc8f80001203f28015dff81017ff08d2feeb8000080b7aa5308ff90081ff28f3feef80001a0bfaa535dff91097ff4bd7feefaa1a081bfea5bf9ff9b0edff0207fee788120003baa52f1ff910edbf49d3feefaa18081bfea5bd9ff9b0a5ff0013fc8f80000003f280159ff81005ff08d2feeb8000080b7aa5308ff90081ffb62f0117d5e7f7e4a35a477c7e5f5fa5302b011781201744a35a457c7e5317a5100a011381200544235a402c7e4301a5b62e0113d5e7f7e4235a426c7e4f5ba561230007ebfdf7d0a700cd5c7af737a5622752a7a00bf201b605a75f7834dfbd0003508780000001b200051f781005bd020652a3800200013205220f7800c9bd00025083800000013200000f780001bd400352a7a0080001b605a51f783085bd0003508780000001b200051f781005bd000252a3800000013205200f780081bd00025083800000013200000f780001bd60230007a009f200a600855c783417a52023000780001200a200055c781017a500020003800000002200000c780001a500020003800000002200000c780001a5420752a7a00a0001b605a71f7830cdbd00025083800000013200000f780001bd0003000780000000a200051c781005a5020652a3800200013205220f7800c9bd000252a3800000013205200f780081bd00025083800000013200000f780001bd00020003800000002200000c780001a59dd8fdd9dff40dff59fa58a7ffcb205f6121ac45ebfdf7d28da0cd54fbf73607eff5feedfedffabbdca5bfd7f9bcfe5f49d1feedaa18081bdca5bd97f9b0a45f0010fc898000000350801087f800005fefe5ae65fedffaba8ca5af54f9bcfe070001ac458810000288a00d14f9102407eff5feedfedffabbdca5bfd7f9bcfe5f08d0fee98000080b58a53087f900805f612152a5ebfdf7d19505ed577af7b61defe552e5fedffab99c25af5779bcfe1d400152a5a00800019405a5177830841dffef03767ffffffcaf7fef7807ffffa09ece037215220d6c2b7f6228074bc9a0b62e011255e7f7e4235a4268064f5ba0100a011201200544235a4028064301a0fffdfffc7fffffffddfffff387fffe5afdf9ad5c7ffdfffecdfaddf087ff3642bdf8ad585ff5fffe49fa58e087cf3242dfdcfff87fffedff5dfffaa387efe85afffdaf7c7ffffffecdfffff087fffe42bffcad585ff7fffe49fa5ae087cf7a42fdf9ad5c7ffdfffecdfaddf087ff36429dd8ad585ff40dfe49fa58a087cb2042dfdcfff83e1a083f5cffbaa385a8e85a9edcfff81402082f58ff32a38508c85a960c011055e7e5e4015a4220064f48009dc801505ff40dfc097a482007cb20006ffd52ac7fffffddd505fff306f7fe586fed02247fffffdc8505ef7006f7fe00efe502647ffffff88d25ef5003fffe00e72500047ffff7f08500cf5002ff7e00612100046bfdf7d08500cd5002f7360062250224200bf2008405a7500034de00622552a4200bf2019405a7530034de186ffc52a877efffdd5505f2e306e7da586fed02247fffffdc8505ef7006f7fe00262c000055e7f7c40100426006475a00efe502647ffffff88d25ef5003fffe00622452a0200bf2011405a2430024da18effd52ec7fdffffddc25bff307bdfe586ffd52ac7fdfffddd405bff306b5fe584fdc52a8770beddd5405b2a306a5c858efe502647edffab88c25af5001bcfe00a021004408d4122088200d50011836008ec4026014020828082522000108c80062250224200bf2008405a7500034de00
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2046901000102348040008118406000404d20200020261018001004880c000801440400038482020001c241000000e04880c0007020406000380c2020001c051030000e02880c000701240c00038082010001c031010000e010808000700440c00038022030001c011010000c1208080006090400000300e20600018051030000c0208000006008400000288c20300014261018000a04880c0005020406000280420200014011030000a00880c000500440400024062060000c461018000604880c0003020406000180e2030000c061010000602880c000301040200018042020000c011030000600880c0003004404000088c2030000426101800021208080001090400000081220300000688818000034040c00001222060000090103000004688300000234404000011820c000008c10300000288818000014040c0000098206000004c1020000024083000001204100000090206000004810200000240808000012040000000242060000011103000000808180000038418000001c208000000e103000000708100000038404000001c200000000d1060000006881000000304180000018208000000c103000000608100000030400000001420c000000a1040000005081800000284080000014202000000a1000000004883000000244100000012206000000910200000040830000002040c00000102040000008101000000408000000018418000000c2080000006103000000308100000018404000000c200000000510200000020830000001041000000082060000004102000000208080000010400000000420c000000210400000010818000000840800000042020000002100000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x56410230c0e2a2400860515030483024a8180318125004030c00aa0601460c542440c3020b1220618105848010c08008a004406003540a203001a848901800d412080c006a0124060034009206001a001103000d0008808004a01c406002440c206001220610200091030808004880840400244022020012046101800900148080048008402002400420000118041018005424480c002881840c001408d206000a0261018005004080c0028012404001304820200090021010001623080c000b09840600058102030002a461018001513080c000a824406000488c2030002426101800121208080009090400000480c20600024061010001202481800090124040004808201000222410100011038818000881c404000408d206
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 60 (i % 128)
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
private theorem wireChecked : ∀ i, 0 ≤ i → i < 128 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 wireChecked_96))
def wireS (i : Nat) := if i < 128 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 128 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 128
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
  | 3 => 1
  | 4 => 6
  | 5 => 9
  | 6 => 11
  | 7 => 8
  | 8 => 2
  | _ => 0
def CBM : Nat → Nat
  | 3 => 0
  | 4 => 15
  | 5 => 127
  | 6 => 511
  | 7 => 63
  | 8 => 0
  | _ => 0
def CBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x1
  | 4, 0 => 0x50c1005a4180102f0a88209a
  | 5, 0 => 0x10c0842a3482054d22b878183c04028fc0208040085a02078480a09021340207088140405388201002120a05000011e4081c0303ca2d10300c4101100108c00008040401020b804030197418070a00c06021b00c061901076821c8b008310e0e88c061393074020603832020404c0406010088446020101852020580c020601844160d014140203040005003018280c
  | 6, 0 => 0x83a0280001801104c0d01e0200380104681e02000002000009fc8027e6f94040027be008293d3048f240e3c301c0101b00a0d0eec080020000780100200405800002034edc0b3b3044011d780a01401012038752079d3834000160040080000380039d00c0080a39972ee35c58046e60500036d0600200102601cdac09008004d840b0020440200435d024009a580c004d0c0100a0000499f80866accc03004004cc40100000c00000002000041968000080b19481200801005006040c8d86b07606c05758045ca0100b01800c028032e1004018070280080780701a03807807082004038050020040180a012010040032d5010b4d6581800cafc01018010000080040042000600400c0095c80456a04158802000a8c0a0040040180a29d536a640600452e03002291004a2d43a834fa070020000049a52fa570080092381e0689040800e0040500b01e4560080001a008020090060280300000202c01110a1d06000022000008000020040080100202a0080910a80202883c000020308240000c008008040080087ec01000000030060023f2048010023ee1400f00000000002006030008010143de028011d703c73405000000000e29b50186940b012000038000080286840200202c0180319b01065c020020006540e0103260000100a0040080418930e018b98022de020000022c6010a782229a52ca38120080000500800850c03135070000060082664647c810008008000060300080400e1e60180700001039c040cb0100480000e0040380200a0080380100600430c0000600c0080100217a048030bb0040085c8080140185680800428c4f80802801001008004000010020040480300401c0084e80012e0100300e004028478890001f40100003c0583980a00c008388040de1440400209e000010060040180000200c008010020000000304b00c02807002024008208020040181380000404c0680600803000802
  | 7, 0 => 0x7c022447880c0802081616284c041a6c3522280a1e043329403c4220161e6212343a2628020428220900222604020206020072160a1a040304281c0a240c0202
  | 8, 0 => 0x2
  | _, _ => 0
def CBAt (s i : Nat) := fld (CBD s (i / 512)) (CBW s) (i % 512)
def CVW : Nat → Nat
  | 3 => 14
  | 4 => 14
  | 5 => 14
  | 6 => 14
  | 7 => 12
  | 8 => 9
  | _ => 0
def CVM : Nat → Nat
  | 3 => 1
  | 4 => 47
  | 5 => 553
  | 6 => 1319
  | 7 => 270
  | 8 => 2
  | _ => 0
def CVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x2c0d
  | 4, 0 => 0xb379c41b35660eb416c0ab052c150002bf366880000000000a34ab96873df9ab18692c7c0973cb37ac469e02db12376cd193a59b32beec310001dfdb29e66bb04c000b0768aeb132d11b0a64fbb04c00066a6d60
  | 5, 0 => 0x880ce489d0a8d6af0000ed033aa797000244b003dd5d1c897ca0df45d454ba1cf00021fb7648000180276b0000c610669d138092692000000035440000a2e868000059988ad3a288be8934482b6a17be6499f6d95b949ccbb9c6239d29a68af7d0e7180a0dde9a261c393cfc5e73acea593122569000275b01280000d28e8ba2d800081f0000857031d247008b0aa88f41690a5d87b936a6e899a3a7a434593115b867f0edf932c34a1cda0632a483686872aab90f00000001f0188edaf9312d812000019e3bf1d2c937480c3a20ca40001de432864d473c0cb192c4a5166bd5001b764ef6fa554106cc000097256d00001971c497356c000b316e57744d822623a427b38d4000027947ea3ac1462897a3890001e413ae40003ada9970000e976a38cde8b264c3000214877365cd69505693b24e8c1b4c00094be7353b4e4e9a2f8010256498474224f3363009e9b443f4162e04b662213b31d4c5f872e2045834ef4961dfc400006fb0000732576e246154400009229aa000000000014fb04e40005d09ad90df29b70cc00006a88ef6876ce9c00000003a90000a5342813a4138a102930c3a1ca6977508e8000057e0000a057b000006a31d1a894c2f487a0547006e1e60091b55ace2a1100003755f500003b000008ce0000000023a0d5a3e14d82064000018c6ca8c5589a08d30ca546800019e5000225e00000000000eb86a5898d0001f1b4d507183bb4c5423f00009400c4e1ca8eb3669a1c7612000093c0000ab267ac0001de43a140002d9281d88c4000a6f46fc53400007b5289a82b8c8267f91e83b1414d77ba28471e62845e541782e5c000650167b062e4c36ed618224a4ea51074ec0155000000024df016c0002b01c795f361ea6b819bc6e0000000000003a528b3782ce979384ebd9390c4366b000001b86ab000004387206fc821803d1cd01199568ec56d0a2563a393a39e3cfa41c840003234d943560b5d3ace10b9c88ec1a2d5cf2462e9f33af29e0332c3031ccc99a8938ed206f86879c3637823b08e90c8c0541cfc9540510000ac6152a554400089d4eea3a28eb923640003a20f0b0001a354d4278b1571b4b3ab18d15744c7e860c6df0a228bd0000c611c4031a0870349066436f01480a04e6caa835454887788ed07fac1a04d20e5c36c18bd88ac5f30c08f2a4eb9c9a080de03009d5f59c203661b08e820310f2e9ea9454939cec133f064c6f4255077654415f20a787026ba701320cf
  | 5, 1 => 0x50420f47c3801e00024f86b7d3e13a50e8c4d742760d995e700023fc5d38000a7753be37a1acc60928a75f78ed35bcc54f3b900000001448a24a7402f3c0003aa64c83f8e0c71b1cc7d
  | 6, 0 => 0xa041243ccc09488547ed3318e8302cc3b43aec304077c06824781b3003425b233cc253a102990004d850cd4f5f055ce8588c02f40a2028229d42a71de874023d054b07585622d103bc00c00402f6cae80af4c800c9044015c05a517550990dd4e8b040c6c501901303a3102f10740a2008cccf0ab42f00ab455d30786d50a44016532072015d426916d8f2c04dc0142f9456d23c00930648e8d1c0817a015c41317c092c2b346c500569ea010011d11c0cad4e6c362406c0620a58ea404957c93adcb822ce14fc044005f267ca5a3af24d10d3436f26ac6170d640070c3c2952f643690a6c1b441bc03c168115a2f64db63150028099c36a04dcef1056c57310089721ae401a05842790074d583cb829d05b401d33b05c83a28574324040a0de05860680af33b029910088eb002f801d2f34348332037c017c17e0d10eb412305e30dec9373aa014401acaaf51501eb9efc54902fcc98150402c065ce841cc004f2410f1f0d9807004c022b02f8c4a31ac03315e06a800dc1722fc8133012d7ee008837a31e02059374e9d172c6c302849161c844240138de302f803602fc18d00e4f0f05f4006019c6ff88f0b9d01b01a60114cf704cc1170468e92053804e877cbc625604151cd43063c1435a1fa8c190cc10e83aa09323a1418d138c6f5322c15f018c6c03c6c72a25f458624a87ca9e9018b1430070030056d006814f0d3c02704200592e041bd15001395d6cc6b3a601ed1cb000e2408a79015058000380103b4e99808a809d012870514e436b0628f123b041021d0000931ad76917414600a8809732c42693c142be1728e915d345d700742b7005036125882a8330c74a4480137058834333a01ab08b01770a0c2a83a100500ad64fb2bec068451803d1520abb9e90c952e2443131200421aac06d3ab42a3003496d066102f00200073b0017e332456f018c30715e412b3b60a7f00183654e3c8f400f14e301d4c762350b823a4406001d043610206de016438c08561c73bdc11004e88e10454c6f3ad4d3a16d005901f88e004400b2108c01a00100520798c4019d002b32f4c69282003e0c35ad81b513b6a6d8cf42f7cdb54b146f9935801e3a042b6243004100ccd620660bf225d42c00d2035600e007936c01c605907d10a84ee332000633b064dd30606b10aa406a33f0244143429f0228d6a23c828c0df0cdc069e22d367576500bc198454473a005803c1d1002e05442ac31ec263000c5674a7c371256c712
  | 6, 1 => 0x1790da50000368000057400006dc00000005f54066150096614d800032e8a593af0f2b0c30f16000079100000000000db800000000d44c760a48ab21078d922b1c29b00000003a0c00023e01e100006fa26a4c5500000783a2c0001b847d23640c3001a800001d8ef300000003a380006bb008726b028e000000912454e101e0b9c0500ecc878800005f05ff3674000000001a01a100805ccea63a0cbfa5dd5af602f0c7800000001be4000015805202f400000003306e007342e0c8cd161804832202c00000078000029c0434af03a24a3f0ca946b0abc2a33108b812f4807a01b814b71e42a006ed4782454583000035500c03b2094cd863acc01f2d917f000005a800000000000ad10b00f2b00000000f7c0340c3012a01f420800840000000f0b0130b7f04e0f100d100002974cd7018c1b331780005cd03242ff4598000000000002a50cc00001cf0008487073116345773094a941f288ff2998375308cc705f1c0002f1800000001a91c9088000000420000c5a0788120a77805202c0f3500004186bc05fa29309af23241310d18cc41b448ce0000e9e14d0000242580b330011c016e4cc511801613e000000ac71054d800031fc0000000000000043851ec0003b20ea8005c5d10a2c2200da000008ec2c0155c000095c9b805bc0b00a7029a00dcafd064c31a0d30cf1000050a06600380000d950000edc4e705d0072405b5f58038000006c02380000000eae00000006bcc9ba2794e5c04e41d006a030a3b7400009d42ad0a64a4e000000002cd11e00000ac00dc0472ec000000000001a40000291c00030b8d0032ec363159ceb7295c6981f2805500f45b00000000a7a80490e04ca813ccedb3aeccef0de4000000051801c00003a808d96d343690670ba8003400000aca58000000000013b900024d40290edf93e071c0a1c5b600008cd000001b0508cac000000000000003b0c05c0000226364003d30c0acb00001a916fc2bc3a94cad01e0b84042e7bc1cbe7820290351000057e2b380531f683cf240802a155890e04f0eb351fc34e0c58db66d345443a2cda300000000cb0cc132f40000000a80000029d0000c6537a0fbc0648d516d4c0000000000011c22100000480000025007006c000034e242470c000028a3ae40272d7cc95065800000000002a208dc000070231d8ebd3ce82b46eb80003138000017ceb201186fb3214c4f0d205f331bcccd1ba45d6062ce97326094b04dcc9c008476500a0777
  | 6, 2 => 0x10cc0001bb800024800000000ce504546cd000012415b4d67104c00033709273aa8eef0000e520df45fb00980a4000094b16441810784bf20000350092ca0015d4dae2fc400001300400044130018040501f80206da000016741633af422e327c000000071b4e0400019bc01000008e10000e9001cca6615401701f140003adcc653a540930001acc3ab808f0728cfe6bf4000000000031340c40000db731b4ccc000002201b800001f0ad30000000000026800000000d101fe00000291f4c00000000000000e255d50ad4237c1251994ebe1c743960001b660cbc00002181d20000ee700601e32858f090000ef100021dc1b1033900006ff0a7aa100000eb20000cad01e0cc70a3c43f300438c3e9c1b11410a65088012602d4596532006e3a2cdbe00029c31f04ac21044197000000001d02980000f8d307e98e9e600753a30000000002f1d18eeb04b8c0c15f054101f89b530a00001780027000000035d0eb8000002529b8c731b20662336c6f91554c8c0000e9a3ab8ea90a2800016cc94500000003c7a99436221e50af0ac4019022602d076b06f043d0aac5360a100000cb00454ecc000354cbfd00000000edc02d3b74c653b540190518dad17f5071025927b150c23b0000025000037d00b02b32ae0cea93d4210002000035e4fbf05cc22004d0000000051d14c41f51c3c0000000f032ba4e8c17e0000296035d0dd000093c4e87
  | 7, 0 => 0x336443b0440ae00009b01a2980000000114cb085034c070800000001921f313b0201984380b70173758da06d41d2930147eb078369000350030bf100001e02205500003f00d011c1a0690110040280002990001ac2a5bca00e1a300052404001a02c0000990160650000443750111bd7430620320701a605306100052718500d34e09040c7ed0003701400832af093c0152a19229601300e00c0bf0020000330b50173491b802a19e00029b0000000b42b402311b0a906702350c09f1ddbcc1934f010ebcf54000006501f0bb54010f0b08c100019101501100006c01b08a11a18e41113700005e00909c1090000000b175b1ba00000d03f00011c03d7460000350552a00474e403b0001b810a0130000000180057ca0002bb0abc3f02300001305575e00b0247774c9bc90430978e10000358f40040840001a019f4350991ad02c05002003d0001950598da2c0c2607d02801b11200d0c400034b0af00000000c11829e03804119e0964f90361b801913c0207d203d7c603001e0280af08419e080be57620551213704160060920540a800e8dc185
  | 8, 0 => 0x109a0
  | _, _ => 0
def CVAt (s i : Nat) := fld (CVD s (i / 512)) (CVW s) (i % 512)
def CAt (s h : Nat) := probeIndex (CBAt s) (CVAt s) (CBM s) (CVM s) h
def cutHintAt (i : Nat) := fld (HintB (i / 128)) 41 (i % 128)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_58 roots_58 6 s ws hint
  | 1 => checkCutEntry dom_259 roots_259 6 s ws hint
  | 2 => checkCutEntry dom_416 roots_416 7 s ws hint
  | 3 => checkCutEntry dom_469 roots_469 8 s ws hint
  | 4 => checkCutEntry dom_483 roots_483 6 s ws hint
  | 5 => checkCutEntry dom_502 roots_502 5 s ws hint
  | 6 => checkCutEntry dom_509 roots_509 7 s ws hint
  | 7 => checkCutEntry dom_514 roots_514 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let q := CAt s h
  decide (q ≠ 0) && ((q - 1) % 64 == h >>> 26) &&
    checkCutByIdx s ws (cutHintAt ((q - 1) / 64))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_515 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_259 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_416 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_469 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_483 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_502 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_509 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_514 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_515 goalM u ys) : RunD dom_515 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_515 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 18 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 18 0 = true)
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
private theorem z5_192 : ∀ i, 192 ≤ i → i < 206 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 192 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 206 → Z 5 i = true := (range_split (range_split z5_0 z5_64) (range_split z5_128 z5_192))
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
private theorem z6_320 : ∀ i, 320 ≤ i → i < 366 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 46 320 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 366 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_64 z6_128)) (range_split z6_192 (range_split z6_256 z6_320)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 110 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 46 64 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 110 → Z 7 i = true := (range_split z7_0 z7_64)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 8 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) := ((roots_515.map (· &&& dom_515)).sublists.all
  (rootCheck dom_515 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 9 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_515 roots_515 goal_515 9 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_515

theorem low_515 : Lower dom_515 roots_515 goal_515 9 := S_515.noCircuit

def dom_516 : Nat := 0xffffffffffffffff
def goal_516 : Nat := 0xff11bb11f31fbf1f
def roots_516 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_516 : Lower dom_516 roots_516 goal_516 10 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0f0f0f0f0, 1, 5)] (by decide +kernel) (by decide +kernel) low_515

def target (x : Fin 6 → Bool) : Bool := (18379677240043487007 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.or, [5, 2]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [10, 1]⟩, ⟨.and, [11, 9]⟩, ⟨.and, [10, 3]⟩, ⟨.not, [12]⟩, ⟨.or, [14, 13]⟩], 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 10 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_516.testBit r.val = true →
    roots_516.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_516.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 10 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_516, Avail mask256 roots_516 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_516 hfan 0 roots_516 roots_516 rfl hsup0
  set out := (execN C.gates roots_516).getD C.output 0
  have hout : out &&& dom_516 = goal_516 &&& dom_516 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_516.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_516 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_516 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_516).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_516)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_516).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_516 &&& mask256 = dom_516 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_516 = goal_516 &&& dom_516 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_516, hd63, hout]
  have hncT : ¬ IsConst dom_516 goal_516 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_516 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_516 roots_516 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_516, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_516 roots_516 0 roots_516 from rfl) hwsD
  have hL := low_516 q next hq (avail_of_eq houtm hav_q)
  show 10 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_128387__k10

theorem PEqualNP.Outside.V_meta_128387__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18379677240043487007 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18379677240043487007 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128387__k10.upper, PEqualNP.Outside.V_meta_128387__k10.lower⟩
