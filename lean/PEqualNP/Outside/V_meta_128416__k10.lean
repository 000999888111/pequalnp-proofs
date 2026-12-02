import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128416__k10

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

def dom_143 : Nat := 0x8800000088
def goal_143 : Nat := 0x800000080
def roots_143 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_143
def pairsG : List (Nat × Nat) := [(3, 35), (3, 7), (39, 7), (39, 35)]
def r1sG : List Nat := [0x3, 0x3, 0x27, 0x27]
def r2sG : List Nat := [0x23, 0x7, 0x7, 0x23]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x272727070707, 0x272727232323]
def goalM : Nat := goal_143 &&& dom_143
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HBW : Nat → Nat
  | 2 => 3
  | 3 => 2
  | _ => 0
def HBM : Nat → Nat
  | 2 => 0
  | 3 => 0
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x6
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
  | 2, 0 => 0x4b
  | 3, 0 => 0x63
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe28242
  | 3, 0 => 0xe2e0c82
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8800000000800000008008000000080000000088
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x9696
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 40 (i % 128)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_143 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0, 28)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_143 == dom_143) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_143 goalM u ys) : RunD dom_143 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_143 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_143.map (· &&& dom_143)).sublists.all
  (rootCheck dom_143 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_143 roots_143 goal_143 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_143

theorem low_143 : Lower dom_143 roots_143 goal_143 4 := S_143.noCircuit

def dom_144 : Nat := 0x88008800880088
def goal_144 : Nat := 0x800000080
def roots_144 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_144 : Lower dom_144 roots_144 goal_144 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88000000880000, 7, 23)] (by decide +kernel) (by decide +kernel) low_143

def dom_230 : Nat := 0xaa00aa00aa00aa
def goal_230 : Nat := 0x8002000a0
def roots_230 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_230 : Lower dom_230 roots_230 goal_230 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88008800880088, 21, 23)] (by decide +kernel) (by decide +kernel) low_144

def dom_233 : Nat := 0xaa000000aa
def goal_233 : Nat := 0x8000000a0
def roots_233 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_233 : Lower dom_233 roots_233 goal_233 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8800000088, 33, 35)] (by decide +kernel) (by decide +kernel) low_143

def dom_244 : Nat := 0xaa00aa00aa00aa
def goal_244 : Nat := 0x8002000a0
def roots_244 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_244
def pairsG : List (Nat × Nat) := [(1, 5), (33, 35), (3, 35), (17, 21), (3, 7), (39, 7), (23, 7), (23, 21), (37, 5), (39, 35), (53, 21), (51, 35), (1, 7), (1, 21), (1, 35), (17, 5), (49, 35), (3, 5), (49, 21), (19, 35), (37, 35), (19, 7), (37, 21), (19, 21), (33, 5), (37, 7), (55, 21), (55, 7), (55, 35), (53, 5), (39, 5), (23, 5), (33, 21), (33, 7), (17, 7), (17, 35), (3, 21), (23, 35), (39, 21), (19, 5), (51, 21), (53, 35), (51, 7), (53, 7), (49, 5), (55, 5), (49, 7), (51, 5)]
def r1sG : List Nat := [0x1, 0x21, 0x3, 0x11, 0x3, 0x27, 0x17, 0x17, 0x25, 0x27, 0x35, 0x33, 0x1, 0x1, 0x1, 0x11, 0x31, 0x3, 0x31, 0x13, 0x25, 0x13, 0x25, 0x13, 0x21, 0x25, 0x37, 0x37, 0x37, 0x35, 0x27, 0x17, 0x21, 0x21, 0x11, 0x11, 0x3, 0x17, 0x27, 0x13, 0x33, 0x35, 0x33, 0x35, 0x31, 0x37, 0x31, 0x33]
def r2sG : List Nat := [0x5, 0x23, 0x23, 0x15, 0x7, 0x7, 0x7, 0x15, 0x5, 0x23, 0x15, 0x23, 0x7, 0x15, 0x23, 0x5, 0x23, 0x5, 0x15, 0x23, 0x23, 0x7, 0x15, 0x15, 0x5, 0x7, 0x15, 0x7, 0x23, 0x5, 0x5, 0x5, 0x15, 0x7, 0x7, 0x23, 0x15, 0x23, 0x15, 0x5, 0x15, 0x23, 0x7, 0x7, 0x5, 0x5, 0x7, 0x5]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [0x171717050505, 0x252525050505, 0x272727050505]
def goalM : Nat := goal_244 &&& dom_244
def NN : Nat → Nat
  | 4 => 11
  | 5 => 24
  | 6 => 3
  | _ => 0
def HBW : Nat → Nat
  | 4 => 4
  | 5 => 5
  | 6 => 3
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
  | 4, 0 => 0x8026
  | 5, 0 => 0x46159f3844
  | 6, 0 => 0x4
  | _, _ => 0
def HBAt (s i : Nat) := fld (HBD s (i / 512)) (HBW s) (i % 512)
def HVW : Nat → Nat
  | 4 => 4
  | 5 => 5
  | 6 => 2
  | _ => 0
def HVM : Nat → Nat
  | 4 => 12
  | 5 => 28
  | 6 => 3
  | _ => 0
def HVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x0
  | 4, 0 => 0xb273186590a04
  | 5, 0 => 0xc2a49a11c062c05000c8b36678bea11c057
  | 6, 0 => 0xd2
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0xacdc44ac5cc4810604ac1cb4acdcc4ac1ee4ab9254a90624830604ab9014710404
  | 5, 0 => 0xbd60e22dab07316b28398b5839ac5ac1881ad6907116b07290a0ac0834bd60c42d60e61d6b07300b58398358398802d60e6196f58398a0838804ac1cd2282b060d3158388b5731025ac1c40282ae2092b07106a0839804
  | 6, 0 => 0x560e621415838880ac1cc4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa00aa00aa0000aa00aa00a000a0aa00aa00800080aa00aa00000000aa00a000aa00a0aa00a000aa0000aa008000aa0080aa008000aa0000aa000000aa0000a200a200220022a000a000a000a0a000a0000000008800880088008888008800800080880088000000008800000088000080008000800080800080000000002a002a002a002a22002200aa00aa220022002200220a000a000a000a0000aa000000aa0000880000008800000000aa00aa
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffeffffd8feaff63ff550fe2ff63ff550fe2ff437f550f22ffecfefd8fe8ffecfefd8fe8ffecfcad8ee8ffecfcad8ee8ffacbcad8cc87a4f7f55f72b2a60fe5007e02a407e500720a5f0dcaa0af4a560dc000ae0a5405c000a20a5a09ca808c02060dc0002e020405c000220df9f23fffd1f5abfa3fff5df5a0f2355f50bd59f01aff81f00534352733700504002023400bc80aaf0dd
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x37914dd6e8effffffffffff4e2e1a395a76022810194a06fdd7efe6b5f9015104c424884d570ee434f8015104c42488015104c42488b1d1e5c6a589fdd7efe6b5f90000000000004e2e1a395a764e2e1a395a76022810194a060000000000004c060a201070000000000000b3f9f5dfef8ffdd7efe6b5f9b1d1e5c6a589022810194a06feaefb3bdb774e2e1a395a76fdd7efe6b5f9
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xe101a102a101a1008102610261016100210221012100000200010000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 56 (i % 128)
def p1At (i : Nat) := fld (W1 (i / 128)) 48 (i % 128)
def p2At (i : Nat) := fld (W2 (i / 128)) 48 (i % 128)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 25 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 25 0 = true)
def wireS (i : Nat) := if i < 25 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 25 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 25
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
  | 4 => 5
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
  | 4, 0 => 0xf648ea3846
  | 5, 0 => 0x6c781040928f1608205000404204
  | 6, 0 => 0x2
  | _, _ => 0
def CBAt (s i : Nat) := fld (CBD s (i / 512)) (CBW s) (i % 512)
def CVW : Nat → Nat
  | 4 => 10
  | 5 => 9
  | 6 => 5
  | _ => 0
def CVM : Nat → Nat
  | 4 => 28
  | 5 => 52
  | 6 => 3
  | _ => 0
def CVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x0
  | 4, 0 => 0x2300000116a1990000023428e72ac4004925623c1bd0a52b9dd3a314237584308f204724
  | 5, 0 => 0x450204536000dd801e210d80000255e8044000428b8720b07301628a410a54c0e028003c00b00c052000aaac009540d8412810b091120953ad86826
  | 6, 0 => 0x7ad1
  | _, _ => 0
def CVAt (s i : Nat) := fld (CVD s (i / 512)) (CVW s) (i % 512)
def CAt (s h : Nat) := probeIndex (CBAt s) (CVAt s) (CBM s) (CVM s) h
def cutHintAt (i : Nat) := fld (HintB (i / 128)) 16 (i % 128)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_144 roots_144 5 s ws hint
  | 1 => checkCutEntry dom_230 roots_230 6 s ws hint
  | 2 => checkCutEntry dom_233 roots_233 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let q := CAt s h
  decide (q ≠ 0) && ((q - 1) % 64 == h >>> 26) &&
    checkCutByIdx s ws (cutHintAt ((q - 1) / 64))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_244 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_144 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_230 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_233 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_244 goalM u ys) : RunD dom_244 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_244 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 11 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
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
def RootG (s : Nat) := ((roots_244.map (· &&& dom_244)).sublists.all
  (rootCheck dom_244 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_244 roots_244 goal_244 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_244

theorem low_244 : Lower dom_244 roots_244 goal_244 7 := S_244.noCircuit

def dom_373 : Nat := 0xc000c00000000
def goal_373 : Nat := 0x4000800000000
def roots_373 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000]
namespace S_373
def pairsG : List (Nat × Nat) := [(34, 50), (34, 35), (51, 50), (51, 35)]
def r1sG : List Nat := [0x22, 0x22, 0x33, 0x33]
def r2sG : List Nat := [0x32, 0x23, 0x32, 0x23]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x333333232323, 0x333333323232]
def goalM : Nat := goal_373 &&& dom_373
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
  | 2, 0 => 0x9c
  | 3, 0 => 0x9c
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe242d2
  | 3, 0 => 0xe2e0cd2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc000000000000800080000000040004000000000000c00000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x5a5a
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 52 (i % 128)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_373 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa, 15)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_373 == dom_373) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_373 goalM u ys) : RunD dom_373 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_373 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_373.map (· &&& dom_373)).sublists.all
  (rootCheck dom_373 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_373 roots_373 goal_373 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_373

theorem low_373 : Lower dom_373 roots_373 goal_373 4 := S_373.noCircuit

def dom_374 : Nat := 0xc000c000c000c
def goal_374 : Nat := 0x4000800040000
def roots_374 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_374 : Lower dom_374 roots_374 goal_374 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc000c00000000, 3, 35)] (by decide +kernel) (by decide +kernel) low_373

def dom_433 : Nat := 0xcc00cc00cc00cc
def goal_433 : Nat := 0x440048004400c0
def roots_433 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_433 : Lower dom_433 roots_433 goal_433 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88008800880088, 18, 19)] (by decide +kernel) (by decide +kernel) low_144

def dom_435 : Nat := 0xcc000000cc
def goal_435 : Nat := 0x48000000c0
def roots_435 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_435 : Lower dom_435 roots_435 goal_435 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8800000088, 34, 35)] (by decide +kernel) (by decide +kernel) low_143

def dom_438 : Nat := 0xcc00000000
def goal_438 : Nat := 0x4800000000
def roots_438 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0]
namespace S_438
def pairsG : List (Nat × Nat) := [(34, 38), (34, 35), (39, 35), (39, 38)]
def r1sG : List Nat := [0x22, 0x22, 0x27, 0x27]
def r2sG : List Nat := [0x26, 0x23, 0x23, 0x26]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x272727232323, 0x272727262626]
def goalM : Nat := goal_438 &&& dom_438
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
  | 2, 0 => 0x4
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
  | 2, 0 => 0xd8
  | 3, 0 => 0x78
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe242d2
  | 3, 0 => 0xe2e4cd2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc000000000880000000044000000000c00000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x9696
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 40 (i % 128)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_438 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a, 3)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_438 == dom_438) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_438 goalM u ys) : RunD dom_438 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_438 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_438.map (· &&& dom_438)).sublists.all
  (rootCheck dom_438 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_438 roots_438 goal_438 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_438

theorem low_438 : Lower dom_438 roots_438 goal_438 4 := S_438.noCircuit

def dom_445 : Nat := 0xcc00cc
def goal_445 : Nat := 0x4400c0
def roots_445 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_445
def pairsG : List (Nat × Nat) := [(2, 18), (2, 6), (3, 7), (23, 22), (23, 7), (19, 18), (2, 7), (2, 22), (3, 6), (3, 18), (19, 22), (19, 7), (23, 6), (23, 18), (3, 22), (19, 6)]
def r1sG : List Nat := [0x2, 0x2, 0x3, 0x17, 0x17, 0x13, 0x2, 0x2, 0x3, 0x3, 0x13, 0x13, 0x17, 0x17, 0x3, 0x13]
def r2sG : List Nat := [0x12, 0x6, 0x7, 0x16, 0x7, 0x12, 0x7, 0x16, 0x6, 0x12, 0x16, 0x7, 0x6, 0x12, 0x16, 0x6]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x171717060606, 0x171717070707, 0x131313121212]
def goalM : Nat := goal_445 &&& dom_445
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
  | 0 => 0xcc0000c000c0880088440044
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xbc383018ff3c00c3
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x66a9ddde0854f7ab
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 24 (i % 128)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_445 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_445 goalM u ys) : RunD dom_445 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_445 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_445.map (· &&& dom_445)).sublists.all
  (rootCheck dom_445 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_445 roots_445 goal_445 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_445

theorem low_445 : Lower dom_445 roots_445 goal_445 4 := S_445.noCircuit

def dom_449 : Nat := 0xcc00cc00000000
def goal_449 : Nat := 0x44004800000000
def roots_449 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_449 : Lower dom_449 roots_449 goal_449 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc000c000000000, 34, 38)] (by decide +kernel) (by decide +kernel) low_373

def dom_450 : Nat := 0xcc00cc00cc00cc
def goal_450 : Nat := 0x440048004400c0
def roots_450 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_450
def pairsG : List (Nat × Nat) := [(2, 18), (34, 50), (2, 6), (34, 38), (3, 35), (3, 7), (34, 35), (51, 50), (23, 22), (39, 7), (23, 7), (19, 18), (39, 35), (55, 54), (39, 38), (51, 35), (34, 54), (2, 50), (2, 38), (2, 7), (2, 22), (2, 35), (3, 6), (34, 18), (51, 54), (34, 6), (3, 18), (19, 50), (19, 35), (19, 22), (39, 54), (19, 7), (23, 54), (55, 7), (51, 18), (55, 22), (55, 35), (55, 50), (23, 6), (23, 18), (55, 38), (39, 6), (2, 54), (3, 38), (19, 54), (3, 50), (34, 7), (3, 22), (34, 22), (23, 35), (19, 6), (51, 38), (39, 22), (39, 50), (51, 7), (23, 38), (51, 22), (23, 50), (55, 18), (55, 6), (3, 54), (19, 38), (51, 6), (39, 18)]
def r1sG : List Nat := [0x2, 0x22, 0x2, 0x22, 0x3, 0x3, 0x22, 0x33, 0x17, 0x27, 0x17, 0x13, 0x27, 0x37, 0x27, 0x33, 0x22, 0x2, 0x2, 0x2, 0x2, 0x2, 0x3, 0x22, 0x33, 0x22, 0x3, 0x13, 0x13, 0x13, 0x27, 0x13, 0x17, 0x37, 0x33, 0x37, 0x37, 0x37, 0x17, 0x17, 0x37, 0x27, 0x2, 0x3, 0x13, 0x3, 0x22, 0x3, 0x22, 0x17, 0x13, 0x33, 0x27, 0x27, 0x33, 0x17, 0x33, 0x17, 0x37, 0x37, 0x3, 0x13, 0x33, 0x27]
def r2sG : List Nat := [0x12, 0x32, 0x6, 0x26, 0x23, 0x7, 0x23, 0x32, 0x16, 0x7, 0x7, 0x12, 0x23, 0x36, 0x26, 0x23, 0x36, 0x32, 0x26, 0x7, 0x16, 0x23, 0x6, 0x12, 0x36, 0x6, 0x12, 0x32, 0x23, 0x16, 0x36, 0x7, 0x36, 0x7, 0x12, 0x16, 0x23, 0x32, 0x6, 0x12, 0x26, 0x6, 0x36, 0x26, 0x36, 0x32, 0x7, 0x16, 0x16, 0x23, 0x6, 0x26, 0x16, 0x32, 0x7, 0x26, 0x16, 0x32, 0x12, 0x6, 0x36, 0x26, 0x6, 0x12]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x171717060606, 0x272727060606, 0x373737060606]
def goalM : Nat := goal_450 &&& dom_450
def NN : Nat → Nat
  | 2 => 1
  | 3 => 9
  | 4 => 27
  | 5 => 23
  | 6 => 5
  | _ => 0
def HBW : Nat → Nat
  | 2 => 1
  | 3 => 5
  | 4 => 7
  | 5 => 5
  | 6 => 5
  | _ => 0
def HBM : Nat → Nat
  | 2 => 0
  | 3 => 3
  | 4 => 7
  | 5 => 7
  | 6 => 1
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x1
  | 3, 0 => 0x11283
  | 4, 0 => 0xcc683824040103
  | 5, 0 => 0xd410361042
  | 6, 0 => 0x50
  | _, _ => 0
def HBAt (s i : Nat) := fld (HBD s (i / 512)) (HBW s) (i % 512)
def HVW : Nat → Nat
  | 2 => 1
  | 3 => 4
  | 4 => 5
  | 5 => 5
  | 6 => 3
  | _ => 0
def HVM : Nat → Nat
  | 2 => 1
  | 3 => 10
  | 4 => 31
  | 5 => 26
  | 6 => 5
  | _ => 0
def HVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x1
  | 3, 0 => 0x71069452038
  | 4, 0 => 0x4c4a6d37205d48abee120028c039e3b20070e053
  | 5, 0 => 0x1815b4d77444ee6940023e891804c92a01
  | 6, 0 => 0x1a868
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 2 => 14
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xc12
  | 3, 0 => 0x45463831060898a2a41c56238c1073284e0b09b8c43
  | 4, 0 => 0x5a483459060404e2530460b30394438c16948b92848b967472d21491483462ce3472d444714804938a149460b49b8a448396449c58548c18b47316247b98548b8a047312849c568472ce446146047b9644
  | 5, 0 => 0x25171525172d2a0930a348b98b4ac98b48d40e61408092c83404dcc2a020e62d1cd62d2b0731695039692201cb201251730aa09b9644945cb42824e29100e62ce808b9694939ac5aca0e62d64e5a48a062d234
  | 6, 0 => 0x731694049cc2a024e62d24e62d2a0939644
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc00cc00cc0000cc00cc00000000cc00c000cc00c0cc008800cc0000cc000000cc00cccc000000cc0000c800c800c000c0c000c000c000c08800880088008888008800880000880088000000008800800088008044004400cc00cc440044004400cc440044004400440c000c000c000c0000cc000000cc000044000000cc00000c0000000c00000000cc00cc
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xefff53fffb81ffcacd79433e4381f2caeffe13fff900ff80effe13fff900ff807fcebdffbd7eadb56fce11ffb900ad80cffa03ff4100f7808eb203fb40007700fffebbfffd40ffb0effe13fff900ff80cd78033e4100f280effe13fff900ff803287fcc1beff0d7f1001ec0006ff007f0001440002bf004f714dfc04bfff88ff9031ee0046ff527f1001ec0006ff007f1001ec0006ff007f3286bcc1bc7e0d35
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xb7bbbdbd7db7f9db32aa3d315927f0dafffdffefefdf6faf9733b4bd7db3b9d3df75f6efefdb2fa79731b4ad6d93298379dfdf5bf37df77c79dddf4be35d672c0042401290289670000200101020905000020010102090500040400280080620fffdffefefdf6faffffdffefefdf6fafffbdbfed6fd7698f862220b41ca298d368ce4b52926cd67c68cc4b42824c462c0002001010209050cd55c2cea6d80f25
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xa11a24981008d12480802480a400012402205002046901000e02080c0060924020018082030000468810000124414000092204000049101000024880000003840800001820400000a1020000050808000028400000010206000008101000003082800001840c00000c2040000061000000028800000008414000004206000002102000001080800000840000000000a0000000040000000018000000008000000002000000000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 56 (i % 128)
def p1At (i : Nat) := fld (W1 (i / 128)) 64 (i % 128)
def p2At (i : Nat) := fld (W2 (i / 128)) 64 (i % 128)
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
  | 2 => 2
  | 3 => 4
  | 4 => 6
  | 5 => 7
  | 6 => 3
  | _ => 0
def CBM : Nat → Nat
  | 2 => 0
  | 3 => 7
  | 4 => 31
  | 5 => 31
  | 6 => 1
  | _ => 0
def CBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x2
  | 3, 0 => 0x87881222
  | 4, 0 => 0xf82fc428e982094012128082082ccc9c010219b08f282084
  | 5, 0 => 0x4600b0a043010c6818302045908a1f8811204681040e48a010c98104
  | 6, 0 => 0x26
  | _, _ => 0
def CBAt (s i : Nat) := fld (CBD s (i / 512)) (CBW s) (i % 512)
def CVW : Nat → Nat
  | 2 => 12
  | 3 => 12
  | 4 => 12
  | 5 => 11
  | 6 => 8
  | _ => 0
def CVM : Nat → Nat
  | 2 => 2
  | 3 => 22
  | 4 => 81
  | 5 => 101
  | 6 => 8
  | _ => 0
def CVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x8cf000735
  | 3, 0 => 0x79174b85884100044e7fb0002ea71176f76b8b082a44f87d44b47677571287c
  | 4, 0 => 0x2f000048081e52a0004285c42d429611771126449247a5e83b73b40008512491e300047741a3064343268680210000000132790000004f247b0006743ca6af4620004542c52d100027f0003ec3484525ed47f5e96dc25708d44644962c7bd3ad44a5645f360c30747d2991a54755a24a54681833e02dc21385d46a
  | 5, 0 => 0x3280005c1cc000270263617a86800070062c5209e0747503601c5886e0650ba70046800058ff83107278b11c782760003ec200000130f0298001a21e148243036000f5c3f8126b81f031000000fc0fd294a28002950007b8b08130a0eac2a0001c8ede2a2ec062015d6000010014000482140941540a8ac0917615b5c204812933018598031888fc3d00e0c4
  | 6, 0 => 0xe6827050005f16e
  | _, _ => 0
def CVAt (s i : Nat) := fld (CVD s (i / 512)) (CVW s) (i % 512)
def CAt (s h : Nat) := probeIndex (CBAt s) (CVAt s) (CBM s) (CVM s) h
def cutHintAt (i : Nat) := fld (HintB (i / 128)) 37 (i % 128)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_144 roots_144 5 s ws hint
  | 1 => checkCutEntry dom_374 roots_374 5 s ws hint
  | 2 => checkCutEntry dom_433 roots_433 6 s ws hint
  | 3 => checkCutEntry dom_435 roots_435 5 s ws hint
  | 4 => checkCutEntry dom_445 roots_445 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_144 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_374 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_433 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_435 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_445 _ hc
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
private theorem z3 : ∀ i, 0 ≤ i → i < 9 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 27 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 27 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 23 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 23 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 5 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_450.map (· &&& dom_450)).sublists.all
  (rootCheck dom_450 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_450 roots_450 goal_450 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_450

theorem low_450 : Lower dom_450 roots_450 goal_450 7 := S_450.noCircuit

def dom_489 : Nat := 0xf000f000f000f
def goal_489 : Nat := 0x4000800040000
def roots_489 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_489 : Lower dom_489 roots_489 goal_489 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc000c000c000c, 16, 18)] (by decide +kernel) (by decide +kernel) low_374

def dom_505 : Nat := 0xf000f00000000
def goal_505 : Nat := 0x4000800000000
def roots_505 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000]
theorem low_505 : Lower dom_505 roots_505 goal_505 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc000c00000000, 33, 35)] (by decide +kernel) (by decide +kernel) low_373

def dom_585 : Nat := 0xff00ff00ff00ff
def goal_585 : Nat := 0x540058007400f0
def roots_585 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_585 : Lower dom_585 roots_585 goal_585 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa, 18, 19)] (by decide +kernel) (by decide +kernel) low_244

def dom_587 : Nat := 0xff000000ff
def goal_587 : Nat := 0x58000000f0
def roots_587 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_587 : Lower dom_587 roots_587 goal_587 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa000000aa, 34, 35)] (by decide +kernel) (by decide +kernel) low_233

def dom_590 : Nat := 0xff00000000
def goal_590 : Nat := 0x5800000000
def roots_590 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
theorem low_590 : Lower dom_590 roots_590 goal_590 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00000000, 33, 35)] (by decide +kernel) (by decide +kernel) low_438

def dom_597 : Nat := 0xff0000
def goal_597 : Nat := 0x740000
def roots_597 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
namespace S_597
def pairsG : List (Nat × Nat) := [(16, 20), (17, 21), (16, 18), (23, 22), (19, 18), (23, 21), (16, 22), (16, 21), (17, 18), (17, 20), (19, 22), (19, 21), (23, 20), (23, 18), (17, 22), (19, 20)]
def r1sG : List Nat := [0x10, 0x11, 0x10, 0x17, 0x13, 0x17, 0x10, 0x10, 0x11, 0x11, 0x13, 0x13, 0x17, 0x17, 0x11, 0x13]
def r2sG : List Nat := [0x14, 0x15, 0x12, 0x16, 0x12, 0x15, 0x16, 0x15, 0x12, 0x14, 0x16, 0x15, 0x14, 0x12, 0x16, 0x14]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x131313121212, 0x171717121212, 0x171717141414]
def goalM : Nat := goal_597 &&& dom_597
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
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf00000cc0000aa0000550000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x3028bc38ff3a00c5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xdeeb655c08a2f75d
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 24 (i % 128)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_597 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_597 goalM u ys) : RunD dom_597 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_597 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_597.map (· &&& dom_597)).sublists.all
  (rootCheck dom_597 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_597 roots_597 goal_597 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_597

theorem low_597 : Lower dom_597 roots_597 goal_597 4 := S_597.noCircuit

def dom_598 : Nat := 0xff000000ff0000
def goal_598 : Nat := 0x54000000740000
def roots_598 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_598 : Lower dom_598 roots_598 goal_598 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000000000, 21, 53)] (by decide +kernel) (by decide +kernel) low_597

def dom_605 : Nat := 0xff00ff
def goal_605 : Nat := 0x7400f0
def roots_605 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_605 : Lower dom_605 roots_605 goal_605 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc, 16, 18)] (by decide +kernel) (by decide +kernel) low_445

def dom_609 : Nat := 0xff00ff00000000
def goal_609 : Nat := 0x54005800000000
def roots_609 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_609 : Lower dom_609 roots_609 goal_609 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc00000000, 33, 35)] (by decide +kernel) (by decide +kernel) low_449

def dom_610 : Nat := 0xff00ff00000000
def goal_610 : Nat := 0x54005800000000
def roots_610 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_610
def pairsG : List (Nat × Nat) := [(33, 35), (34, 50), (48, 52), (34, 38), (34, 35), (32, 36), (48, 50), (51, 50), (39, 35), (37, 36), (55, 54), (39, 38), (51, 35), (53, 52), (34, 54), (32, 35), (32, 52), (32, 38), (32, 50), (48, 54), (37, 38), (34, 36), (49, 35), (51, 54), (53, 54), (49, 52), (37, 35), (39, 54), (49, 50), (48, 36), (37, 52), (33, 36), (55, 52), (55, 35), (53, 36), (55, 50), (39, 36), (55, 38), (32, 54), (48, 35), (33, 52), (37, 54), (33, 38), (34, 52), (48, 38), (33, 50), (49, 54), (53, 38), (39, 52), (53, 50), (51, 38), (39, 50), (53, 35), (51, 52), (49, 36), (55, 36), (33, 54), (37, 50), (49, 38), (51, 36)]
def r1sG : List Nat := [0x21, 0x22, 0x30, 0x22, 0x22, 0x20, 0x30, 0x33, 0x27, 0x25, 0x37, 0x27, 0x33, 0x35, 0x22, 0x20, 0x20, 0x20, 0x20, 0x30, 0x25, 0x22, 0x31, 0x33, 0x35, 0x31, 0x25, 0x27, 0x31, 0x30, 0x25, 0x21, 0x37, 0x37, 0x35, 0x37, 0x27, 0x37, 0x20, 0x30, 0x21, 0x25, 0x21, 0x22, 0x30, 0x21, 0x31, 0x35, 0x27, 0x35, 0x33, 0x27, 0x35, 0x33, 0x31, 0x37, 0x21, 0x25, 0x31, 0x33]
def r2sG : List Nat := [0x23, 0x32, 0x34, 0x26, 0x23, 0x24, 0x32, 0x32, 0x23, 0x24, 0x36, 0x26, 0x23, 0x34, 0x36, 0x23, 0x34, 0x26, 0x32, 0x36, 0x26, 0x24, 0x23, 0x36, 0x36, 0x34, 0x23, 0x36, 0x32, 0x24, 0x34, 0x24, 0x34, 0x23, 0x24, 0x32, 0x24, 0x26, 0x36, 0x23, 0x34, 0x36, 0x26, 0x34, 0x26, 0x32, 0x36, 0x26, 0x34, 0x32, 0x26, 0x32, 0x23, 0x34, 0x24, 0x24, 0x36, 0x32, 0x26, 0x24]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x272727232323, 0x333333232323, 0x373737232323]
def goalM : Nat := goal_610 &&& dom_610
def NN : Nat → Nat
  | 3 => 5
  | 4 => 22
  | 5 => 27
  | 6 => 3
  | _ => 0
def HBW : Nat → Nat
  | 3 => 3
  | 4 => 5
  | 5 => 6
  | 6 => 4
  | _ => 0
def HBM : Nat → Nat
  | 3 => 1
  | 4 => 7
  | 5 => 7
  | 6 => 0
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x26
  | 4, 0 => 0x20892410c2
  | 5, 0 => 0x3a4082a22412
  | 6, 0 => 0xc
  | _, _ => 0
def HBAt (s i : Nat) := fld (HBD s (i / 512)) (HBW s) (i % 512)
def HVW : Nat → Nat
  | 3 => 3
  | 4 => 5
  | 5 => 5
  | 6 => 2
  | _ => 0
def HVM : Nat → Nat
  | 3 => 5
  | 4 => 25
  | 5 => 31
  | 6 => 3
  | _ => 0
def HVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x1886a
  | 4, 0 => 0x8b00432d1206c180255cb7ccd13a832
  | 5, 0 => 0x4830306aa201d978a9c02425bcbd650da8d30268
  | 6, 0 => 0x1e
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x524a3a2907449cea701b8e33
  | 4, 0 => 0x7b8e04d55474d4dc747b9a74a3947493d6a471c82479ca24abce24b3d874d49ca47ad484d5aa7406aa73b41e7472ce447ad274d3ce54051c737b8e14b1ca44a3dc74
  | 5, 0 => 0x5ecf7297567b8eb67b9475b3dc732da2f71d41a7b8e807b96747b94712da4f72941671c8967b9465b45ee5282cf395016abce967b9485c59ee52e9ee51d5ee5a8ea0b3dc74b3dc93ad9ca3916cf51cab6abd47503dc7125a6f71d6f67b8eb9b3dc75
  | 6, 0 => 0x59ee51d4167b8e80b3dca4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xff00f000000000ff00aa00000000ff008800000000ff005500000000ff000000000000fc00fc00000000fc00f000000000fa00fa00000000f800f800000000f500f500000000f300f300000000f000f000000000cc00cc00000000cc00c000000000cc008800000000cc000000000000aa00aa0000000088008800000000770077000000005500550000000044004400000000330033000000000f000f0000000003000f000000000000ff000000000000cc0000000000000f00000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xeffd2bf7fd83fc4ffff7bfffd83fc5cffd0bf3bc83dc4cf6d8ef33eff4fecf6d0af33c834c4abf8a3f4db07f9aabf823f4d903f80fffe73fdfd03f81abf823f4d903f8029b9aff6d3fef7e7dbf7ffff5faf6529b823f4d102f008ad083b08a05d9a8ad003b08801d808ad003b08801d808a4002b00801480fffe73fdfd03f818ad003b08801d80752ffc4f77fe27f00018c0202fc07e00008000020401a752f7c4f75fa265d647dc0b2efd0ff5407dc0b26fc07f3092f50cc37cb3b00908100820491a1002d408027c03b
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xfefff7dfbbf6eee33b6bcb5fcdf5d733b6bcb5fcdf5d7fefff7dfbbf6eee32b6b495b8d64c6ffffffffffffffffefff7dfbbf6eeedf5dff7effbff3ddf5dff7effbff3dfefff7dfbbf6eeede5df75ebbb6e2cde5df75ebbb6e2c71ef6ea1ddedddb70ef668199e4cca31a62ca1dccd5d330a6248198c44c2010008204409111010008204409111fefff7dfbbf6eeefefff7dfbbf6eee70ef668199e4cca8e10915e221222421a208a144491d3010008204409111cd494b6a4729b3941494a204529919010008204409111
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2444c2038d12480d240220048010804008d1030013040c004910300124400000e1030002840c00061030001040800041010000840c00021020000840400021000000000c0000002000000040000000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 56 (i % 128)
def p1At (i : Nat) := fld (W1 (i / 128)) 60 (i % 128)
def p2At (i : Nat) := fld (W2 (i / 128)) 60 (i % 128)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 27 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 27 0 = true)
def wireS (i : Nat) := if i < 27 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 27 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 27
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
  | 2 => 1
  | 3 => 4
  | 4 => 6
  | 5 => 6
  | 6 => 1
  | _ => 0
def CBM : Nat → Nat
  | 2 => 0
  | 3 => 3
  | 4 => 15
  | 5 => 15
  | 6 => 0
  | _ => 0
def CBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x1
  | 3, 0 => 0x2494
  | 4, 0 => 0xa7cf22206086090282821000
  | 5, 0 => 0x94454208f288586b0e204102
  | 6, 0 => 0x1
  | _, _ => 0
def CBAt (s i : Nat) := fld (CBD s (i / 512)) (CBW s) (i % 512)
def CVW : Nat → Nat
  | 2 => 10
  | 3 => 11
  | 4 => 11
  | 5 => 10
  | 6 => 4
  | _ => 0
def CVM : Nat → Nat
  | 2 => 1
  | 3 => 11
  | 4 => 45
  | 5 => 53
  | 6 => 1
  | _ => 0
def CVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x347
  | 3, 0 => 0x91a00245800a7927419b6497f27663cb3
  | 4, 0 => 0x2ce9b80011f2864dc001808585488487407a0014e90c0006b4da17a7d00006512c022e74a618f8932f48a923256c04a1a502e2b8ccca722447653e909
  | 5, 0 => 0x44c00014002181c000000800d46c70001135252f0746c329940109100026169962007118c090b47721c4a1ed9f06c242e9bc5141a84d685641d5c0222e5290a081
  | 6, 0 => 0xd
  | _, _ => 0
def CVAt (s i : Nat) := fld (CVD s (i / 512)) (CVW s) (i % 512)
def CAt (s h : Nat) := probeIndex (CBAt s) (CVAt s) (CBM s) (CVM s) h
def cutHintAt (i : Nat) := fld (HintB (i / 128)) 30 (i % 128)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_449 roots_449 5 s ws hint
  | 1 => checkCutEntry dom_505 roots_505 5 s ws hint
  | 2 => checkCutEntry dom_590 roots_590 5 s ws hint
  | 3 => checkCutEntry dom_609 roots_609 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let q := CAt s h
  decide (q ≠ 0) && ((q - 1) % 64 == h >>> 26) &&
    checkCutByIdx s ws (cutHintAt ((q - 1) / 64))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_610 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_449 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_505 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_590 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_609 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_610 goalM u ys) : RunD dom_610 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_610 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 22 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 22 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 27 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 27 0 = true)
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
def RootG (s : Nat) := ((roots_610.map (· &&& dom_610)).sublists.all
  (rootCheck dom_610 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_610 roots_610 goal_610 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_610

theorem low_610 : Lower dom_610 roots_610 goal_610 7 := S_610.noCircuit

def dom_611 : Nat := 0xff00ff00ff00ff
def goal_611 : Nat := 0x540058007400f0
def roots_611 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_611
def pairsG : List (Nat × Nat) := [(1, 5), (33, 35), (2, 18), (34, 50), (48, 52), (2, 6), (34, 38), (16, 20), (3, 35), (17, 21), (3, 7), (34, 35), (0, 4), (32, 36), (16, 18), (48, 50), (51, 50), (23, 22), (39, 7), (23, 7), (19, 18), (23, 21), (37, 5), (39, 35), (37, 36), (55, 54), (53, 21), (39, 38), (51, 35), (53, 52), (0, 18), (0, 36), (16, 22), (34, 54), (2, 50), (0, 5), (32, 35), (2, 38), (0, 6), (16, 21), (16, 52), (0, 20), (32, 52), (1, 7), (32, 38), (2, 7), (1, 21), (32, 50), (16, 50), (1, 35), (48, 54), (2, 22), (2, 35), (32, 4), (3, 6), (17, 18), (37, 38), (17, 5), (16, 4), (34, 36), (34, 18), (49, 35), (51, 54), (3, 5), (49, 21), (34, 6), (3, 18), (53, 54), (19, 50), (17, 20), (49, 52), (19, 35), (48, 20), (19, 22), (37, 35), (39, 54), (19, 7), (49, 50), (23, 54), (48, 18), (48, 36), (37, 21), (2, 4), (19, 21), (33, 5), (37, 52), (37, 7), (1, 4), (33, 36), (55, 21), (53, 20), (55, 7), (51, 18), (55, 52), (55, 22), (55, 35), (53, 36), (53, 5), (55, 50), (23, 6), (37, 4), (39, 5), (23, 20), (39, 36), (23, 18), (23, 5), (55, 38), (39, 6), (0, 50), (2, 54), (0, 38), (0, 7), (0, 52), (0, 21), (0, 35), (0, 22), (32, 54), (16, 54), (1, 36), (48, 35), (1, 18), (2, 5), (3, 38), (17, 50), (48, 22), (2, 36), (1, 6), (2, 20)]
def r1sG : List Nat := [0x1, 0x21, 0x2, 0x22, 0x30, 0x2, 0x22, 0x10, 0x3, 0x11, 0x3, 0x22, 0x0, 0x20, 0x10, 0x30, 0x33, 0x17, 0x27, 0x17, 0x13, 0x17, 0x25, 0x27, 0x25, 0x37, 0x35, 0x27, 0x33, 0x35, 0x0, 0x0, 0x10, 0x22, 0x2, 0x0, 0x20, 0x2, 0x0, 0x10, 0x10, 0x0, 0x20, 0x1, 0x20, 0x2, 0x1, 0x20, 0x10, 0x1, 0x30, 0x2, 0x2, 0x20, 0x3, 0x11, 0x25, 0x11, 0x10, 0x22, 0x22, 0x31, 0x33, 0x3, 0x31, 0x22, 0x3, 0x35, 0x13, 0x11, 0x31, 0x13, 0x30, 0x13, 0x25, 0x27, 0x13, 0x31, 0x17, 0x30, 0x30, 0x25, 0x2, 0x13, 0x21, 0x25, 0x25, 0x1, 0x21, 0x37, 0x35, 0x37, 0x33, 0x37, 0x37, 0x37, 0x35, 0x35, 0x37, 0x17, 0x25, 0x27, 0x17, 0x27, 0x17, 0x17, 0x37, 0x27, 0x0, 0x2, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x20, 0x10, 0x1, 0x30, 0x1, 0x2, 0x3, 0x11, 0x30, 0x2, 0x1, 0x2]
def r2sG : List Nat := [0x5, 0x23, 0x12, 0x32, 0x34, 0x6, 0x26, 0x14, 0x23, 0x15, 0x7, 0x23, 0x4, 0x24, 0x12, 0x32, 0x32, 0x16, 0x7, 0x7, 0x12, 0x15, 0x5, 0x23, 0x24, 0x36, 0x15, 0x26, 0x23, 0x34, 0x12, 0x24, 0x16, 0x36, 0x32, 0x5, 0x23, 0x26, 0x6, 0x15, 0x34, 0x14, 0x34, 0x7, 0x26, 0x7, 0x15, 0x32, 0x32, 0x23, 0x36, 0x16, 0x23, 0x4, 0x6, 0x12, 0x26, 0x5, 0x4, 0x24, 0x12, 0x23, 0x36, 0x5, 0x15, 0x6, 0x12, 0x36, 0x32, 0x14, 0x34, 0x23, 0x14, 0x16, 0x23, 0x36, 0x7, 0x32, 0x36, 0x12, 0x24, 0x15, 0x4, 0x15, 0x5, 0x34, 0x7, 0x4, 0x24, 0x15, 0x14, 0x7, 0x12, 0x34, 0x16, 0x23, 0x24, 0x5, 0x32, 0x6, 0x4, 0x5, 0x14, 0x24, 0x12, 0x5, 0x26, 0x6, 0x32, 0x36, 0x26, 0x7, 0x34, 0x15, 0x23, 0x16, 0x36, 0x36, 0x24, 0x23, 0x12, 0x5, 0x26, 0x32, 0x16, 0x24, 0x6, 0x14]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x171717040404, 0x252525040404, 0x272727040404]
def goalM : Nat := goal_611 &&& dom_611
def NN : Nat → Nat
  | 3 => 15
  | 4 => 76
  | 5 => 268
  | 6 => 396
  | 7 => 111
  | 8 => 9
  | _ => 0
def HBW : Nat → Nat
  | 3 => 7
  | 4 => 6
  | 5 => 8
  | 6 => 8
  | 7 => 8
  | 8 => 3
  | _ => 0
def HBM : Nat → Nat
  | 3 => 3
  | 4 => 31
  | 5 => 127
  | 6 => 127
  | 7 => 31
  | 8 => 3
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0xe018562
  | 4, 0 => 0x4334b1ae100af8040a09f64608b204102304087282488044
  | 5, 0 => 0x182802c9040a080e02bb0c36042e1eb1af1c0604ab9b000e890e027b1824060204790061080e08105f550e061008020c51020600024b02473b04040414003902020c1000020c02370e120c00060204020404310804081002060c2f02290c0002001b1702040202060608040c0002020211040006000a0904070a010202000404
  | 6, 0 => 0x4e90208b506109f8108020277de3aa20273166d084404126a080422e08c650000080a32a2922e1c0416040614060e0834305f045808530216020014100600060c0a511e0a007c4000020202080a082808044d4902080234063b1800020c122a061a02000802042212022e30224022103a040002021000021c0e180204183933
  | 7, 0 => 0x4101e02020e9402360a10001c02020b001e121e0203042c2010040632240406
  | 8, 0 => 0x552
  | _, _ => 0
def HBAt (s i : Nat) := fld (HBD s (i / 512)) (HBW s) (i % 512)
def HVW : Nat → Nat
  | 3 => 4
  | 4 => 7
  | 5 => 9
  | 6 => 9
  | 7 => 7
  | 8 => 4
  | _ => 0
def HVM : Nat → Nat
  | 3 => 17
  | 4 => 88
  | 5 => 312
  | 6 => 462
  | 7 => 129
  | 8 => 10
  | _ => 0
def HVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x960b4d82f7e0c35a10
  | 4, 0 => 0x377b05f2e58494a53200006762802788057985a7800000684b200222a166d41c8507400d3ea9fcc3672324280060026002236801e00051e14a4458ac01ee589720e02914099d4b61255871d0c5b6
  | 5, 0 => 0xa50022c7c024a079a8006b81852000018d14cf5800198ea0007c0028073c88a652a36cf6bf381c9e2ac3521c000070a45dc580000c007a13801bea942ad0be8655000f200860bc2cb2002849e1844001daef06b0600333e800ece44f80000d8479017af92f2e56c4253800ee0080a418e0049111a07584800007f03928647e0009090c44d0a8e8a20021118d539aed1a6e76000a65181c2d463121c2856d1003d800004e3f14c0000301840b82a39924610be89c0065021f0360808000690d889eefd00174003d000b52c007a27878e24ca7400e97400000493e394181d0000140197f000a0e679bd400045a9552a644c0247e0f6b0e4a405632c42e5a4d804c44d5f3395a116292c4aae2b0ec467161b6a10f037c0a0e143c0dc682c719656e6109aa1c03a130699630334188edc0e29126bc35a0cd8d91ab7470ba300b8146d8213100d34bb9c82eb7d97166af6f049a4894095d04cd55b202a5b7f9a17067
  | 6, 0 => 0x33916c222b7850f8529c0174cad00000000049202d3b442ad400268000a80465a4d8c40eab554d600002400050138001f641fd86006c590013677001df70003e4c4405f00000688dddc000057300bed945012fb7b88d85db41873cc96000034800ec6848c4c7c00484000673a6860f238800dd1e85d20000096ab0c10d0023ca8791e37c00bb00000de00000014e006a95434395cbd0765aa68f9f46b000cc00ba042a0017100508a4904e919f60060cfc922c062ac2c750f5d1f83f4f802681966002747300000d345003840e98638c6da004c9d1d43d5fe0087320032c26170136ca13cbf002c00000000420a8f958ce0fc0ce1456f0025c22b230d9c13122cd3a66419ec89d65eae00024f58c9e16a009452b0f840028e970f93001ef4742205a8238117000380033524101d039e0911392aa088634690693b632568826e4c69264acc41622e4694d3c00861304a329add50ae373001c51652146293915cac005d4b196f3030035e60009bde837585c002bedd57a51cb720a00001081bd48f5291b0000188c5d8a5c89123feb6577258e4f3bb9a1a5907c4c12fee93951994a98bcaaa31d438052a440c238b6344d8aa394006a9967050e551d0d16d0b58b6b8308160a1a22f704765e1099eb736e32ad832c1eedc9c9f18c6b65928a5c003a9bc6aef6bb61890fe27c4cfd15be4be3109331dcfab6aad770b6623c02f14fc50bebd430abf4446a
  | 7, 0 => 0x315ac6e81c0c005800123006eb0bc057be087ecaba80662234051b8f1de9660225d3a011007a01ba8485876b8f90a1300fc03e722c0619cb425332680485c8444f013194b2e0052cb718005ad95029df780268a7001e4e62a670c566b447298b5a47e19bb21d538929405025055c2dba0836
  | 8, 0 => 0x50607841293
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 52
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x6736253672b213674d2136747363676036349210b36721183362b0b36b672036d67213675e383672a2136a6736367362436967383
  | 4, 0 => 0x5735301a483382b0b4573f2b2146753492045744352b40067362b36738362b46657352b4572b221c46753352b44335301643f352b0b483674c20457463530460573f3645c3f3816483672b204826743384533f2b164836a673846753492e43f352416483672d2b4574b3f2b483672e2b46749362148367382443f2b221647169573848349200b4675c3f384575349344674936204673f352448367201845743302c45753492e46749362d457533f24467533829471352b0b4665748204574330224675343384673f2b2243f362b1646749362e48367473846757362b4573f242248367603844a3f352b4674938174352b1c1646e67493845e573f3846753382b46743383547867352b45750352b4006749213574335344836d672045751493647167352445741352b46f6749364573f3624467534838471672b224573f2b1745349380b468673f3845c57381c469573f3845735241c4
  | 5, 0 => 0x575648381c557382b1c0057e5738351857e57493530582382b1c16582573f2e2b5715749353158257381c19567493f352e58271672d2b57157493533582573818025573f352c2b582573f3e38557493835025715745352b58257433f385785749302c58267603f3850057352b1c4827e572018567573f352b549352b160a583573f2d2b574573f352b57157534838571493534165574935340a5714938350b53f3835291658271672e2b582675349385573f352b2258271673824582574920025823f352b16560573f352b5825f573f38578574930225835751493857153493816567493f38225828058573857157494020571674920005715b49352b5573f38351358248381c165836f6749385715735341857157493523549381c16005827149200b57f57493022583573f38245715743352b582572d2b1c53f382b160054a493f3835557493f35345574838351c582573f2013583493f2016571352b1613557493530015574945353057657383518576574935305573f352b2654938351c16582573f380f557493f352e5825738291c500675349384825857380a5003f352b164714938350e571574337355825738241c5824a493f20583675749205825748201c5823f381610582574335305673f3835295715753352b5715c49381655c5749380a55749201c00582673f352b557493f362d5785743353058249201c16578674938355575049383553818160a0055756483f2058259573f38578574935345713f352b1657158573835582381c1613557533f3829571493524165574935240a571573b38355716749352e5825744382b58257533f2b582573f2019557494138355735749353058257381b0a5826657382b5008367382b45753433f385715738351a557494335305573f2d2b00582573f352457f6549353057157493528557403f382b5716757352b581574935305673f382b0054920160a00582715857205383518160a5716349352b57f575349385483f3835165823f382b0b571572b221d5826c57381c571492b2216557492b220a58360573f38565573f352b57167493822571433835165574338350a557493f3817500574335304712018160055720180a005715749342257a574935305573f38240057135301816500673f352b4823f3829165822018160a582573f2b225823f3824165715746383557f6d49353054938351607582483f20165005c573f3847157352b1d5493f20160050057533f2b47e57493533500573f35244826057381c557492007005826a673f3857e5749352b5715c573f385573f3e383558249201607557433f3835578573f352b5715749352e55749443835582673f2d2b571573f352453f383516135827f603f38566574938355574938221c567483f38355715749353257f573f352b567534938355827167352b55f573f3835582603f2d2b5825d573f38500573f2b22478493530165715756433857157352b1358257494420582573f2d245715753382955753483f385493f38350b582673f2e2b582673f3829571654935345823f201613582673f38245826657492050083674920483674938205715753433858267483f205827867493855c573f382b553493f381657f49353016571573f2b2255749403f20578573530185493822160a5715749242256c573f3835567493f20005714939381657167382b00582573f38105836749382d5573f352b24560573f3800582493f200b57f57433835571633835185827157381a5574b493f3858271382b0b582603f38165715743382c557493530035675753493857f573530185573f352b1657657493533571382218165573822180a58257381c1357149302216571574938175826c573f205715743352a5573835291c5007167352b4605c573f385574938350458257352b1c5765749352b5833f382b165836749382e58257523f38571574338225
  | 5, 1 => 0x493f38221658271433816557563f352b57157302218500573f362b457493822075824a3f382b582573f342b5836757382b58257513f2b571573a3835557533f352b5
  | 6, 0 => 0x7f5749353057157493c3822671615749383567871573835186827f57383018682573f382b16682717038181667170493835166007149382216500574938220a500824938160a5008267493f205715749352c2b600827167382b5827157493e386827157494338682575649381c67f71574920006827f716549386008260573f38571574938350367857493f38356827c7157492067f71573835186827f714920166827f5749200a68271381816146714938351614671574938220a671705738351860071573822185827157381812600715749302258257563f382b68267493f382d68271704920166827971574938674715749352b6714938352916657493835290a60083573f382b5715749352b2267157554938226716457493800682757157493867f57493f38356827149352b16671605749352b6825749352b0a682715f5749386827160573f386715738181600682716749383568271644938166714938352f16600827e57381850057493f38225827f7157201860082715743385007e574938355827157493534682573818160a6827e57493830657493835160a6825738180a0667149383516116827149201614678715756493868271705720186825738180a0967157493835136574938350a09682715749383168267493f382e671574938350c682715753493867157493530296574938350a05682715745382b6827f57493f2068271645738186827e7157381867157493f38226715738352f1867e7157493835671655749382267157492016006827165493816682655749380a67149382b160065749382b0a0067157383518166777157493800600827e57492057157493530166008257382b1c57f7157493534682575638180a6715749352b276825738180a0868267573f382b657564938350a682574920160a6574938350a0868249382b160a67165493c383568271574920136825749200a0968274573f382b682716049382667f78574938356827157494238678715749382c6715749352b2668260573f382b657493f383516682715749380f68271655738186827e71574920671575638351868271572018166007149352b165005749352b0a57157564935306827771573818682575649200a6825749200a086827d71573818682715b49382b600716749383557d7157493835682574938351c600715749353458271573834186827149381610600573f38352958271573818156574938352c0a678715749382260082573f352b5574938350a076826557493f38682787149381668271574f493865756493f383568257493f20166007157534938571575649482068271595749386715749352b0a6827757493f386827157562018600825748381c50082716749205827d71574920671573f3835296825751493f3865753493f383568271382b1613682715749201967f7157493822682715749381d671575549352b6005749381c005715738352c1868271573f352b6007657493835571574935302c682574938300168257494538306714938352216657493835220a68271615749386827871573818682493835160a67157492d2b00682715749352468271574920156825749200a076008249381c16582573f382b2668257492d2b0a6825756493f20600573f382b00582716749382d600823f382b165008357493f20557493f38352c68271573818016714948383516657494838350a6715749383501671574945383567671574938356827857493f38671573835221867157493530226827138351816682573835180a682715a5749386827149353016600574938351c557493c380a00671655749352b66757493f3835671573f382b006827157493d386008271585738571574938240060000573f352b48357493f382d682713f382b166827149382916682574938290a6827157492b2267163574938356827149382416682574938240a657493f38352268271574338356715749483530682493f3835166827149482016682574948200a68271574920016827157494520600715c5749385715749382216682715735301867871574338356827149381611600825749201c50071381816005005738180a005826757493f2068271574938286825749383507657493c38350a60071573f352b5714938301600682716757382b6827138181612682715749380c600823818160a500493835160a5007157493524573715749383567157493e38356827271574938682715749380d6715749433835678715749352b6825749382d1c67a715749380067f716549383568271573818066
  | 6, 1 => 0x715738180a0067157493c2000681715749383568271573818096827165493c3860082573f2d2b571573830180067157493c353060071492016005005749200a00582713818160a671493835160a68257493c200a6007138351816500573835180a5827a57493830600714935301657149383516136827457493827682713830181660082673f382b5827f71604938600824920160a571575538180060057483f383557f715749352b6715f574938356827160492d2b682715d574938671705749352b6007157492b2255749382d0a00600715743383558271573f2d2b600493f38351657a71574938356715749200a00678715749373560071572018005827157492009671573835180a6827157492d2468271574e49386007157353018582714920160a60082573f38295008271201816500825720180a582714920161360082573f382457157483f38356827857493530682715751493867157534938356715755492000600574938350758267493f38356008257483f2057157553835186715c5749382b6827e5749382b67157382d180060057493f20005716c57493835671493f38351667165493835166747157493800665574938350a682715754493868257382d180a671574938221f60082493f20165827a7157492068271573f3829682715720180a682747149381668271574938106715749352b246825753493f386827f57493530671605749380068271573f382468257483f382d6827149382216682574938220a67157493835076827160493816682605749380a6827157483f206715749352f2b6008257492007557493f382d0068271381816156827f573f382b67149383516156715749352b166827157552018671574938221e67157493f200067b715749383567167574938356716557383518682716c574920671655749353068271493f2016671605c5749386827157382b1368271573822186825749382d076827157493022671574938221d6827157524938682715749200767f574938300066557493f383567871493835166827149201615671575649352b678574938350a6827f49383016671574f49383560078574935305827b71574920682716757492060067493f3835582715749342b68257493f3822682573f382b29682716257493867f7157381800682573f382b246825749381c166827c715738186007163493835571574938351d6827f713818166827f5738180a67f714938351667f574938350a6005753493f385
  | 7, 0 => 0x82715749383016782715749382b27782715749382b26700827165574938600715749382b00600827157563818600715756493835600827157492016600827149382b16600825749382b0a68271575649383070082777157493860000715749352b582715749382b0a70082715756492060071574938352c68271575549382b7008278715749386827157493c3835700827f7157493860071574938352260082714938351660082574938350a60000825749381c500827157492d2b6000082573f382b50071574948383568271574948383078271574938350a7008271573835186008271574935306007157493c38006008257493c380a6008271573f382b6827157554938357008271574938296008271574938246008257493f38356008271574948206000071573818005827157493c380a7007157493c38356007157493830006827157493c383070000827138181650000825738180a50000714938351650000574938350a58271574948382d7008271493830166827157493f38357827165574938357827f715749382b78271705749382b700827a7157493860000715749200050082715738180a60071574938350a600827157493c2060000715738351850000715749353050082715738301860000827149201650000825749200a500827157553818600715755493835600715749382d006000057493f3835500825749382d0a682715749382b2970082715749200a600008271572018582787157493835782715749382b24700827157554920682715749382b167007157493f3835600716557493835682715749382d0a700827157382d18600008257493f205827f71574938357008274715749386008271574938226008271605749386008257493f382d68271575649382b700827157493f20682717057493c387007871574938356827157493f382d700827f57493830682715749383516700827f715738186007f715749383560082717057381860071705749383560000715749382250000827149381650000825749380a58274715749382b78271605749382b700827f7157492060082717057492060071574938352960082715749352b60082716457493860071574938352f68271705749382d7008271573818166007157493835166
  | 8, 0 => 0x8271574920582715749382d6008271574938582715749382b68271574938356827157493c386008271573818500715749383558271574938306
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xff00f000ff00f0ff00f000ff0000ff00f000f000f0ff00f000000000ff00cc00ff0000ff00c000ff00c0ff00c000c000c0ff00aa00ff0000ff00a000ff00a0ff00a000ff0000ff00a000a000a0ff008800ff0088ff008800ff0000ff008800880088ff000000ff0000ff000000000000fe00fa00fe00fafe00fa00cc0000fc00fc00fc00fcfc00fc00f000f0fc00fc00cc0000fc00f800fc00f8fc00f800cc0000fc00f800000000fc00f000fc00f0fc00f000cc0000fa00fa00f000f0fa00f000fa00f0fa00f000f000f0fa00f000aa0000fa00aa00f00000f800f800f800f8f800f800f000f0f800f800c80000f800f800880088f800f800000000f800f000f800f0f8008800f80088f700f700f700f7f300f300330033f000f000f000f0f000f000000000f0000000f00000ee00cc00aa0000ee00aa00cc0000ec00ec00a000a0ec00a000ec00a0ec00a000cc0000ea00ea00c000c0ea00c000ea00c0dd00dd00ff00ffdd00dd00dd00dddd005500ff00ffcf000f00cf000fcc00cc00cc00cccc00cc00000000cc00c800cc00c8cc00c800cc00c0cc00c000cc00c0cc00c000cc0000cc008800cc0000cc008000cc0080cc008000cc0000cc000000ff00ffcc000000cc0000c800c800c000c0c800c000c800c0c000c000c000c0bb003300330033b300b300330033af00aa000f0000aa00aa00aa00aaaa00aa00aa0000aa00aa00880000aa00aa00000000aa00a000aa00a0aa00a000aa0000aa008800aa0000aa008000aa0080aa000000aa0000aa000000000000a800a000a800a0a000a000a000a0a000a000000000880088008800888800880088000088008800000000880080008800808800000088000080008000800080770077007700ff7700770077007755005f0055005f55005500ff00ff550055007700ff5500550055005555000000ff000050005000f000f044004400cc00cc3300ff003300ff3300f3003300f3330077003300ff33003300ff00ff33003300330033110055003300ff0f000f000f000f0f000f000000000f0000000f00000c000c000c000c0a000a000a000a0a000a00000000080008000800080700070007000705000f000f000f05000f0005000f050005000f000f03000f0003000f0000ff000000ff0000ff000000000000f0000000f00000cc000000cc0000aa000000aa0000aa0000000000005f000000ff000055000000ff00000f000000ff00000f0000000f00000000ff00ff
  | 1 => 0xff00ff00cc0000ff00ff00000000ff00fa00ff00f0ff00f300ff0033
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x18a00ffffe6bfff9678501813fffc29018a00ffffe6bfff9678501813fffc29010800ffffe63ed49610400003fef801010800cb7fe63ad49610400003fc5801018a00feffe09fbfb7e8501833ebfcad818a00feffe09fbf9668501813ebfc29010800feffe01e949600400003eaf801018a00fffff7bfff9678501813fffc29218a00ffffe6bfff9678501813fffc29018a00ffffe6bfff9678501813fffc29010800ffffe63ed49610400003fef80101ca00feffe09fbfde6c501813ebfc79018a00feffe09fbf9668501813ebfc29014800feffe09fbdde04400003ebf851018a0074ffe09f3f966850181363bc29010800407fe01a14960040000360180104d400ffffffa7efde3c248003fff070300000fffff7a7ed9610000003fff0002a6002ffffe6e5e9ed95820263fff0d6c00000ffffe624c0a590000023fef084800000ffffe6a5e9a590000023fff084804000ffffe6a5e9cc14000003fff050000000ffffe6a5e98410000003fff000000000cb7fe620c08410000003fc5000000000ffffe6a5e98410000003fff000000000ffffe6a5e98410000003fff000000000fffff726c49610000003fef000208000ffffe6a7ef9638000003fff020000000ffffe626c49610000003fef000008000ffffe6a7ef9638000003fff020000000fffff726c49610000003fef000204000ffffe6a5e9cc14000003fff050000000ffffe624c08410000003fef000000000ffffe6a5e98410000003fff000004000ffffe6a5e9cc14000003fff050000000cb7fe620c08410000003fc5000000000ffffe6a5e98410000003fff000004000feffe085a9cc04000003ebf0500fbffffffeff7ed6b3fbfffffefeefaff59ffdcb7eff3ad6927a7dfd9efc4f29300000fffee624c08010000002fee000000000cb7ee620c08010000002fc400000000074fee00400800000000262a000008000feffe087afb7a8000023ebf0a4800000fffff7a7ed9610000003fff000200000ffffe624c0a590000023fef084800000ffffe6a5e98410000003fff000000000ffffe6a5e98410000003fff000000000fffff726c49610000003fef000208000feffe087af9628000003ebf0200ffffffecfa8ddbb6deffffffdabffffdb6bfffecfa0ddb96dc7db7ffdabffdfcfffff74cfa8dd3b6deffffffd23bfffdfffff74cfb9df3f7feffffffd23bffffa6002fecfa0c5a96d85820261abf0d6c00000ca4fa000802580000021a85084804000fecfa085a94c04000001abf050000000fecfa085a90400000001abf000000000fecfa085a90400000001abf000000000fecfa085a90400000001abf000000000fecfa085a90400000001abf000000000fecfa085a90400000001abf000000000fecfa085a90400000001abf0000ef6ff74cfa8c52b4c6db6bedd23b57a50000074cfa08529040000000123b000000000fecfa004800400000001aaf000000000fecfa085a90400000001abf000000000fecea004800000000000aae000059ffd417fff3a56967a7dfd9f741f29359ffdcb7eff3ad6927a7dfd9efc4f29318a00cb7ff7bbff9678501813fd5c2924d400ffffffa7efde3c248003fff070308000fffff7a7ef9638000003fff020200000fffff7a7ed9610000003fff000200000cb7ff722c49610000003fc5000208000ffffe6a7ef9638000003fff020008000ffffe6a7ef9638000003fff020008000feffe087af9628000003ebf020008000feffe087af9628000003ebf02000800074ffe0872f962800000363b020000000407fe002049600000003601000000000ffffe6a5e98410000003fff000000000fffee624c08010000002fee000000000cb7ee620c08010000002fc4000004000fecfa085a94c04000001abf050000000fecfa085a90400000001abf000000000ca4fa000800400000001a85000000000fecfa085a90400000001abf00000000074cfa08529040000000123b000000000fecea004800000000000aae0000fffff01305f7a56fbfffffffe540fffffbfff01305f7a56b3fbfffffe540fafff7fff000019581069c7fffffc000fdfffffff348008dd3b69effffffc03afffdfffff000008581269effffffc000fffdb2bff000000581021c3db7ffc000f8fc18a003480009d3b006850181003ac290000003480000400000000000002a0000a6002348000c529698582026003a0d6cfffff8b305f7ad6fbfffffffedc4ffff59ffd8b305f3ad6927a7dfd9edc4f293fffff01305f7a56fbfffffffe540fffffffff35b05fff7fda7fffffde57af7b759ffd01305f3a56927a7dfd9e540f293fffff000008581269effffffc000fffdfffff000119db3f7feffffffd011ffff109000001111a143782494121001a85a18a000001009b3f1668501811011c290a6002000100c1296d858202610110d6c4d400000119832f5e2c2480010110703000000001110204160000000100100020400000010081294c040000010110500fbfff0000195a1633ebfffffc000fafffffff000019d93b69effffffc010fffff7fff000019581069c7fffffc000fdfffffff000008d93b69effffffc010fffdfffff0000195a167beffffffc000ffffe75ff8b001f60c06997afe7ec9c43d6f001008b001720c021920941209c4284a000008b000620c000100000009c40000a60028a0000408069858202608840d6c454008b001f20c048142480009c40503000008b001720c000100000009c40002e75ff00001940006987afe7ec0003d6fe75ff00000840006987afe7ec0003d6de75ff00001940006987afe7ec0003d6fe75ff00001940006987afe7ec0003d6fef6ff348008c52b486db6bedc03a57a5
  | 1 => 0x10900fffff7bffdb792494123fffa85a10900cb7ff73ad4b792494123fc5a85a18a00fffff7bfff9678501813fffc29259ffdffffffbfff967a7dfd9fffff293
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xff7bffff7ffffb7fdfedffefef7ff6fdbd7b75c5772beb7d598dd7a7ef33e2dcfe7bfeff6fff7b7bcf6dffefaf6fb6f92c7174852121685849059526ab01a0589dbf7544f62aeffd719fd7b77eb3cbdedd3bfd4c7e6afb7f51cdffe76e3fc6fc5c39fc0c68607a5a414dbd672a0f847899bf3144f62aeffd709fc79776b3cb9e9b3bb3667e7afb7dd28def8f667fc69d993b3144762aeb7d508dc7876633c29c0a33b2262a7a7859c205ed8e266d861999bfb144fe6afffd709fef9776bfcf9e99bf3144f62aeffd709fc79776b3cb9e08b5b004a8607cd86017ad16328d8d1a993b3144762aeb7d508dc7876633c29c08313004202068584005850622018018ffffffffffffffffffffffffffffffff3dfd7585f121eedc799f9537fb93e95efffffffffffffffffffffffffffffffffefffeffefff7ffbef7fffffbfefbffb3dfd7585f121eedc799f9537fb93e95effffffffffffffffffffffffffffffff3dfd7585f121eedc799f9537fb93e95e2cf57485a1216cd869179536bb81a95aff7bffff7ffffb7fdfedffefef7ff6fd3d7975857121ea5c598d9527eb13e05cf6ffeefbefff5febef7e7ffbbfee3ff3f67beefb6fff5b6bcf6c7febaf6e36f1f67beefb6fff5b6bcf6c7febaf6e36f124736481232b4849490455a2af20225090bf2040e62a4fe9601e479336a20b92f6ffeefbefff5febef7e7ffbbfee3ff3f6ffeefbefff5febef7e7ffbbfee3ff334fd6481e1214ec8691e1533bb82295224f5e481a9615cc869163d32bb8c2d5224f56481a1214cc869161532bb802952f67beefb6fff5b6bcf6c7febaf6e36f190bfa040ee6a5fe9601e6f9336ae0f92ff7bffff7ffffb7fdfedffefef7ff6fda67366f327bf4969cf2457aaaf6032d1f67beefb6fff5b6bcf6c7febaf6e36f1247164812121484849041522ab002050903b2040662a4b69400c4783262202900cb67404820a6c996117d0b61ea18b4a19bc3104d000ee9c709f80175293c90e0eb6f6268a5a7c99e317f8be1eed8f4b1b3ab3265a5afa1dd28de88f467fc60d193831045000ea1c508d80074213c00c54bcec08c8405e8a615e38731a8e0d62543aec084a4a5a0b414c78e30e2e0660fffffffffffffffffffffffffffffffffdfdfdddfde5fffe7dffbf77fb9ffdfeff7bffff7ffffb7fdfedffefef7ff6fd19bc3104d000ee9c709f80175293c90e5dbcfd0cd840fe9e71dfb8775a9fcd6e0cb4740480006c98611790361a81894a5dbcfd0cd840fe9e71dfb8775a9fcd6e5dbcfd0cd840fe9e71dfb8775a9fcd6e5d38fd0c5840fa1e51cdb8674a1fc46c1d3875045000ea1c518d90274a13c04c19bc3104d000ee9c709f80175293c90e1938b1045840fa1c508da807421fc40c193831045000ea1c508d80074213c00cdb3abb7e5edefb3fd6edeacf467fd6ad193831045000ea1c508d80074213c00c54bcec08c8405e8a615e38731a8e0d625438ec0848405a0a414c38630a0e04605438ec0848405a0a414c38630a0e0460a24302f327bf01618e204788a5603291a24302f327bf01618e204788a5603291098411049000a494309380145091c90e028682228a5a1481a212689814ec0f0300860000820a04812012409014a00b020084000080000480201200101080090200840000800004802012001010800902020282220a5a100182006888046c060100020000020a0001000040800420020000860000820a04812012409014a00b02000280000a4a100100006880042c060000020000020a0001000040800420020000000000000000000000000000000000020282220a5a100182006888046c0601020282220a5a100182006888046c060100000000000000000000000000000000008480008840148020122810108c0d020084000080000480201200101080090200840000800004802012001010800902000080000840100000002800000c040000000000000000000000000000000000000080000840100000002800000c0400ff7bffff7ffffb7fdfedffefef7ff6fdff7b7fff77bfeb7fdfedd7efef73f2fdfdfd7dddf5a5effe7dff9777fb93f9feff7bffff7ffffb7fdfedffefef7ff6fdff7bffff7ffffb7fdfedffefef7ff6fdfd797ddd75a5eb7e5ded9767eb13f0fc993b3144762aeb7d508dc7876633c29cf67beefb6fff5b6bcf6c7febaf6e36f15d38fd0c5840fa1e51cdb8674a1fc46ce6c7cefbafff15e3af727ff8bdec3ff3e643cefb2fff11638f607fe8ad6c36f1e643cefb2fff11638f607fe8ad6c36f1f34b8bfb7fff93679ee86fc9e57e76b5a24302f327bf01618e204788a5603291e643cefb2fff11638f607fe8ad6c36f1098411049000a494309380145091c90e0884100480002490201380141081890a090011041000a014108180044011c00c098411049000a494309380145091c90e008400008000048020120010108009020084000080000480201200101080090200840000800004802012001010800902090011041000a014108180044011c00c098411049000a494309380145091c90e098411049000a494309380145091c90e090011041000a014108180044011c00c0084000080000480201200101080090266c4cebb89d51482af72387899cc3d6324c444818101048029121030998029426640cebb09d510028f603868894c34614484cc088840148221523870188c0d620284822288501480a212281810cc0d030084000080000480201200101080090266c4cebb89d51482af72387899cc3d636640cebb09d510028f603868894c346142848a3a88d41482a672285810cc1d2300840000800004802012001010800902d30a8b7a5ede932796e86ac9447e56a5
  | 1 => 0x3dfd7585f121eedc799f9537fb93e95e2cf57485a1216cd869179536bb81a95affffffffffffffffffffffffffffffffbf7b77f777bfeb7ddfadd7afef73f2dd
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x38022010003802200000304920100030082010003008200000284c20300028122030002810203000280e203000280c204000280c2010002806207000280620300028062010002806200000280220700028022030002802201000280220000018122030001810203000180e203000180c204000180c20100018082000001802207000180220100018022000001408200000104c20300010482020001010203000100c204000088d201000084c20300008492010000812203000080e203000080c2010000808200000080620300000d110300000d010300000911030000090103000008d107000008d103000008d101000008d100000008c103000008c101000008c1000000050103000004d103000004d100000004c107000004c106000004c104000004c103000004c102000004c101000004c1000000049103000004910100000491000000048107000004810300000481020000048101000004810000000121030000010103000000e107000000e104000000e103000000e102000000e101000000e100000000d107000000d103000000c107000000c104000000c103000000c102000000c101000000c100000000a107000000a104000000a103000000a102000000a101000000a100000000910700000091030000009101000000910000000081070000008103000000810100000081000000006107000000610400000061030000006102000000610100000061000000005101000000510000000041070000004104000000410300000041020000004101000000410000000021070000002104000000210300000021020000002101000000210000000000070000000006000000000500000000040000000003000000000200000000010000000000
  | 1 => 0xd401408300951300430795130023079503049301181244c303162444c30714234493011423406301004544c203003549020300344482070034408207003440820000340052010034005200002544c203002444c207002444c201002444c200002440c207002440c20100244062070024402200002400d20000240052000023449201002340620700234022070015490203001500e203001448c20000144082010014408200001404c203001400d207001400c204001400a2070013048202001300c20400130042070013002207001240c2040012408201000584c2030005810203000484c207000484c203000480e203000480c204000480c2010004808200000408d201000408d200000404c203000400c203000400a2000003810203000380a207000380a201000380a20000038082000003806207000380620100038062000003802207
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 56 (i % 128)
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
private theorem wireChecked_128 : ∀ i, 128 ≤ i → i < 132 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 4 128 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 132 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 (range_split wireChecked_96 wireChecked_128)))
def wireS (i : Nat) := if i < 132 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 132 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 132
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 256)) (SW s) (j % 256)
def SS (s j : Nat) := stateWires wireS 8 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 8 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (_ _ : Nat) : Nat := 0
def idxH (s h : Nat) := let p := HAt s h; if p = 0 then NN s else p - 1
def CBW : Nat → Nat
  | 2 => 1
  | 3 => 5
  | 4 => 8
  | 5 => 9
  | 6 => 10
  | 7 => 8
  | 8 => 7
  | _ => 0
def CBM : Nat → Nat
  | 2 => 0
  | 3 => 3
  | 4 => 31
  | 5 => 255
  | 6 => 511
  | 7 => 63
  | 8 => 3
  | _ => 0
def CBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x1
  | 3, 0 => 0x10704
  | 4, 0 => 0x342b252c102e0a280e3a04060a08020202581f181e061c0219c81602280b091a
  | 5, 0 => 0x906825df070501dd7e08000802deee40c100a0005802181581c0002010cc0e0302800c8076df5a38d092b12280e060200602003021c01082fe0abe808080a040a80c260502080060e5ec7014025cc0410080080c02025c6cf650200020020601ab606aad2c0000010280c161700a873798cb6520a0049400001406844029083005190102008060000a2a000200804088180824eb01001ce240001804046db1c002c042d40802030115ea90000804020c0780099100101c044b8101400000101004081091a040022d1202020210a00050301402050e8fe063b820d6550012c043d00020080007010080a05080000e030c40008000bc461a0307c44190304c14020c0281e00038100805000100c0401018080803010040201000200e0b0180802
  | 6, 0 => 0x13c1023bd0400203ba50d068e8c1e08884e844c0283ee7c100000e06800e2cc80000c01026de4040a80800812d940c000180b81c01812d7c0e1100a0a808d574f0881002012070000100408b410005c0080201024000040f000080020433b00b3702b35cb4060c004c8f1bc64040681e0180ac24040082009b030180c0280a0281802010002fd0504404004032df1901403016010080d00e002c70701a01ac50102e040020380802ac300828048020201c0001c08002010060080203abd00aa90900e0c00ca9c0605006060020a020a8695002939ee6f01024008009b4000201002802010000682a0100497c049765b0280c010780325701a550081a02002000229364300014008000523f010028e4060180e01a37008008cc220000487c0405006010020101484404008000101200000012071200a00a030580a031ff0000200802010060100c010047edf90a00002016009f70800a008020180e001f10481e06802021eb0001001014029d50100e090040081801010011cd0100408800020000000401002000020101601002019bf1000802006008060b0080000405014029b901010031ab019a9008000181a0000a011910081860c04010020301200171008205bd65001630000e021550200254c0052545039394cd230600647c04000084640245c220300241c043d416038eb0002a008e900004088e5000df000dd36400010d705000020140580634cd1010000281432cc90100401802000000000200002010002ecb3010000080a00806060a90080200016008a5018060200223c1a010000181221402008830000e01004018811f4020187703802028731840200802154181340604002008020f412008180c4080b40201025044050280c0000400006
  | 7, 0 => 0x686c9181102646123a53084f180c080610020a2c020684320202330426401602060a6e042f1c0c1426045a2e084412042516164e040a1110301a0c02000a340b
  | 8, 0 => 0x538200
  | _, _ => 0
def CBAt (s i : Nat) := fld (CBD s (i / 512)) (CBW s) (i % 512)
def CVW : Nat → Nat
  | 2 => 14
  | 3 => 14
  | 4 => 14
  | 5 => 14
  | 6 => 14
  | 7 => 12
  | 8 => 7
  | _ => 0
def CVM : Nat → Nat
  | 2 => 1
  | 3 => 15
  | 4 => 113
  | 5 => 665
  | 6 => 1398
  | 7 => 281
  | 8 => 9
  | _ => 0
def CVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x2ea2
  | 3, 0 => 0xbbbe7480002eb9ba44000baf69fb8d92ebeba48000bf2afdcbacee82
  | 4, 0 => 0xbaba6a0ba1a802000000050f6354470a7781c22e9cc0b665ebdb473bbfb8000a7d68029ec91f9c05d1fb0002343406407aa0ac5e72beef86b02e5dc9d92f46000095800000000002fdaa93efc70000000ba22ffe8dd0000c011d9d25d8000beee8358c6b0099d16c06be7a76c00017efbab00005f217d0bd0c00000017c5b45a404beb2a0e90e9f5fbe0d1f7b96c000b392f8bb9c97e85f2ef08b41703f478af5ba79aff62eea9e2bfdee91b0dec08764cad45fa97e22e1664c9daeb0aa0fee9033a1da79d257ed
  | 5, 0 => 0x4740a5006deb1600000a3aa88b402eea195000000032f4000400cb8612c0b9c79a80006eee8348585d5d5fc81e500000000001b8f0002cb3b4800002e099276304d490002b05a05a3fcb4fc000000000037200440c59f72893923f00000680000a76acfdf485fb40009e05a402e6ecb8705000009cea9d162800000021250c68000a870ae5470c000a0b613c8dec0009925ed56e280001b0d98861e0000250012d00000002e61d9e1c1c0002eb51a698ba3c28cda60770341e2b2b920c06159e4000031d9982ce14011d5171f800047981ca7d28bbf77a401a2f01d80b06cbbb687064006028150aedf3b28e611999d000061785c05285fc983f0000b02e1450001b67942a3ed2cd217f5b826790000bb02b7c000a0689605cb6c055e9ded0ae2433a253c91a72aa1050001edd0000000478c0000000000000032f000000065ecad3acb822f75ac000af85757b87dc6c60dc0009a88ba2124a83e000003d7e740005831d7b76a622408a41a60002779617c0000002b310001d7c0040b908d1d1e62e44000b4e0a1fb4340008186a217d9a3212be2756679da4075511da00027e3000034a000241506c29811d00956b218000a920ac9717c000b4a57e32b0dd8412702900cc1a1c1fee33552edea06b8000068ba63d08ee31172f612395bd1df065523984362dc36e8da407891eb6788bb5bf70ba5685a393631d8fca8cc35b0198b8a05ae31a15cd7d5710d7f6583ded390f283ea064b91828831932963e02efa3b25921b982ec246a72511e28cfebee2e4c1c5a0f41af89b85aa84d803aa09e6198cee8ab7ba8376a2422547211141b45872599e2bb64668038b3885c086f81977ff2e3624656142ee18ad8edaf962e6e6422e399e4b4c56745c0e733a01a68012b406a5cb5d808d785e09a6004406a0b860759ee6ac602368eca1a1ae96b9c84506cc06a9d25655c72c674c69c901697f75c6a6324d0b9812d23b1b5d53ee0120b9e649ed3a93c4b0f5f25a31a379f719dbc1ce2b1280489d0932a0aed2a90b8a4889e5f728726ae9125d791334824b2c5681d5f480ea18a2d3b2ec99150c59951a04404a3fa9f5f4759c202cbdf1fb376353a30015f6386814931edc6a7d297c9814ac768ee40f2e24bb4674c21e1cacae56309ba05fae3c914f2fecb4a01c200a41b1252d69fb4a5d3c762680363c85d6ac71b67845014986ac3da46949c9acbd1c5a804bb5a0544b07c6290616d282481feb139e58ad8ac162618e80ad9
  | 5, 1 => 0x2ee00000001d48b4fa3d72b7c0008a7c0002b4e827679870f5f15f480001a650080000b44ab052e28a2300000006969d5c59698dc00000009379fd8a79e8052e52c52981164016b4487a08dd65739007a2ed1e24000001db44c0000001d960c040007e352085f863d32e6d8db576e83e7ee80006f7c000ae427aa0001c592e6265a16f1da0b5023c1b1ec07f0001f0d509e3302b3c0000000000a0a00001330000000236e8034dd00001b5b335d72c2ba9b552eea81067464040001aa40001ee0000280700444910000b879b1da089971d6a8f9a8025c16f850001d4f5f340297f48919928acd36c94000b4ededa258000099bc704002a36d8dc40000000ae1000186507b665f00001b947f6c9c
  | 6, 0 => 0xdcca8f2e1c27f2421d452bf0ad24c5df79000009b7e4c5e42c582404ac0c8b66006362ea4fe132f09117f981964078ae725e4cc54f3c2870105ba52b7418f402cd8f1cd892407a83ba36b8c9e01f48713a18a551a1dfbc170cabea0609ab1cb81d6250cb3c0f1a0d01248f3d3a04af018f10282ec8ca318a0ae2002cace241011f0638b194f2802c2f152612bb010505090ea1a8009b09e036d0fb873c01b414e008a00f40100bc0c1498016ec93e2b0dfc10464cd724d4cf00c00bbd40b4b3815b058125a8bb718341ff04fc1190074fc62f402bf2414dbc1b2cadf3ac00b24fc0020020c0202e18d2f25e5d5b003871b64f43df2c7008409c4b9e00501900dc873f27005b680d806c00b093f1b20cbe08e897428909b9079c19809d1a0534800361af4a6a07f0adb2ea8ae64fd41e50d68e000852b20245c2031aa4ad72f241071c4463c0508aea24c02a41b2ccbe08f8c9c5240ba87c58cc3072c175255831c04485b52614640b5c0fd12bc8af81c9403a08c8c8d2e980121bb84900418279097429728ec0ba24445f926b9fbb0908afe06cc62d256090532c823a261831b0de40ab04f859408da6030d2149e09b4ad82bf071e2c0014b1ca493b2e28cfc01cc40d32803400d8413605fcd450464b374c4cb8b5404021242ceb31c085bb20205fb99781d632801101a082531b2d96855bcae64f61986250121d070091b384019706c8b2d49700ac5cd05e025103752448bb104a82b32bf47293fcc7334c085df061cba908d873104bc3c41c6123305947334cc8ca808f810414c02372b7838d177096032f05b82bd459f0458f4a7094bcb169074412c85bd37a920c1c1073d643063d01a025c33d8a8251c021370d89200a8c0012b9cb8f2efc6f82518af701cc5914fb4adeb654af383f05982efcac21654227167ca6a00e097e028c1a600706f733d874032480aca7004f40d14bba186c9240a4c1902b523c12c8827b2a24b1832c297b059c7040424ac72c125bd13240442e841712e300901704909082007d32a900732d89c900381130d083f4077da2d7ca82692c6810408fcf31247d08b09e81ab105020d255caee0f24b8a2bfc5be1b2059174f0b0c00d077c056cae216e5b8e13c68272eb874001c82082480cba01e03790adc3d83304b831339b7b04742283f549010018371375493b327c235016df4000886380c60de400840b5981c3241ca493606ecb8209950752b2021a007e6182e85d71088070b17ec989
  | 6, 1 => 0xc400042a400035241ba2cb8fcf4820046148419509dc00024f4000259418900000000000a500000ae9000196a486000001dc18d0000b8606ac0002bd0cfe01440002ba8bad4f58aec257c0ea175cb1406fc600077050a054c0001b8425d00001c76d80164158896f04d82582ef0354098cc892e9000012ba644524426d34f0bb60f24a7b165c2552298b296f000001c409bb00045852b8468a1748ae81ef06dc18d4af6000000000010910000cbc005017601a40b1000000009345c21d8000000023841cc029304f8a29003a4c7000000000785b7000093b25503326eb000018040008e1108a2939b7f012c000084c0000e0028b07dc0002a1033b1c4c0780000000000093147823d7067924d16581532b6800068c45840da93832e547040080aee24600002c6c488060093832ac7290000bb424e425b000000001d894210380002c840001c21b792540a9574400002b6100f083420f1c580001611f2640ec83500009143e14af715c0734000019a40e06ff3fe895f0000ae72529d2a33c40000c906860000c983e8a4db2444b3d02e4dd008d409825ec09c2b6892424901922b1c08d07a8c9307c416b296400044d827e25ed00b45f40000000093007a3ab01b863132f000024602610db9baa29e81b100000042b4dc0f4d685bb2e281ce000061000001812e288312c606ea174026f08b4924000012300949043780ac40000000a03800000000003ff00001a0418517706f700000001170cd1127896125d43a607c00007e8409b3300000000021d34b0000125cfda09381182bf412016588030000c8233600057e34b3108045d0000098000801ed0a58cad29d406212e85f10000000156000017d46ef25402ac064496499b80003610000662cfdd26007330650b9c16f90310aa0c94016800080445bd0000078041932c371097a2580cde3cc8000128c5de2e8000000005d649c90b639280000001ff70f880bd00002310000ba607a23f8000000008c40002415feb06d8b8107840000000000088a3b8248000002180002d100000700a99280c3f43fdd9b21c24ad32434acd0000add0000000adf46e92b8473008680002b840002f0059e248400025780003350000000000009c80000301a1b0000ba90000c9300023eb2c40c9c16800a400010a432d09e62b081bf32f00572bd005348266450ce80002c602030001257012ca8c00003088f400001b76b3533082084b4818425c433800012460dac7f13180c7d3290cab
  | 6, 2 => 0x131f23763af7cb04ce64ec00000009c01c88b99168021c175821a530008a0898ba60c09b4c0cbd96c268403f065412221b40bd0000b9d16880003f2c00000007400864000000000000010051b3072d000026e00000003f9cee1000000008800003bec72f29ccceb0064a2d2edc117000007908ec34624ec6f013e835c08d812d010421e00020d50000000000000016ec0002b39d6a2fc03e107cc01b00005960c04c862e709562bf8357014c37a0d9014e2e901390000c9f75bc1fa3308427802c26a0000000000000024ee6590000de11cc45bc0000fe42c0070909a099e0000bb82ca0dfc2b48a0e341cbb52ecc5a41af8140000000033100004f4c97d68bc00013a023500000002be4e050d7662e0cec19400000538f5402600000001c28935702c10f2bc8b2a000070e1cfc91e499cd0a2ef4dfb176826217f400004c4707006482c1c1c5911cc86f71c085a407290d90a540000e040002b281210000c9217a85e42b905b000000000d180001c0cb8c246c24909c8dd66595367000005216a4a0600009573f60c92253c5d332b01270000bc030052522ea048606407192fdc0005668de004e093a64e4f3246f4a4f06d60d607140001914ac800028700000c86289800000019391691a2b016000016e9d1518000004f90b402b1000005a8618007002424ee4c416ed92000010b502f4b2816e411200014e15294000000097c00fd0c8050c53600000ad1b7000700007f325946d0000099d29800002ec4fd6000281200000000000c553408000072859200000007c993320000cb600885891684b3605c9141265070414a800008d00002bdc00049b45a91cc8c99247c8d76de4cd90d942780240cb73fa400016343221c400000ae00180000000245a827088496937d46f41c3dd542b6c4e31a28f38
  | 7, 0 => 0x311011d30000110410711f80453577011270617d309d76501607700001001c0260106f10401e10000001281c10730bf7510b300408124b0000a200074f07d0a61c12461d5fb612fbed0720860004f304401a00006101c01200022d10e09a03208202e00004f01f01c0001ef01f0381dc14000001d1c00002607d3af10000004f30b3acb07801900000018f0810afac709008174b07001b0b81f509f05d00003f00110907c21900003805c05e06f3c903e00004a6dc00038a0000000190004c801a000addae63c200000001b07f00001b7e821b03336c1fc1250260000000671c70380770040560000277161c10ab02d01909c061033000051000370fa16f51e80950690620624cd00021afa510507708303b0000320250303bdbdc1bb07d0570000250ea0003a11173c700005c00006b0020001c5ad111f00008d3f306573d2010a300401c7ec04b0a9052715adb12408b11c39efbb3dd01bbf50acafc1f170710203905538611d00c01a1d61ca24c0750b801700204039f001bf011b01309b03c032018034025022ad018d1da02a0100370a60160291c108e061ad70050a103606310974b10a
  | 8, 0 => 0x25807ea5300eafb801
  | _, _ => 0
def CVAt (s i : Nat) := fld (CVD s (i / 512)) (CVW s) (i % 512)
def CAt (s h : Nat) := probeIndex (CBAt s) (CVAt s) (CBM s) (CVM s) h
def cutHintAt (i : Nat) := fld (HintB (i / 128)) 40 (i % 128)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_244 roots_244 7 s ws hint
  | 1 => checkCutEntry dom_450 roots_450 7 s ws hint
  | 2 => checkCutEntry dom_489 roots_489 6 s ws hint
  | 3 => checkCutEntry dom_585 roots_585 8 s ws hint
  | 4 => checkCutEntry dom_587 roots_587 6 s ws hint
  | 5 => checkCutEntry dom_598 roots_598 5 s ws hint
  | 6 => checkCutEntry dom_605 roots_605 5 s ws hint
  | 7 => checkCutEntry dom_610 roots_610 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let q := CAt s h
  decide (q ≠ 0) && ((q - 1) % 64 == h >>> 26) &&
    checkCutByIdx s ws (cutHintAt ((q - 1) / 64))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_611 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_244 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_450 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_489 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_585 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_587 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_598 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_605 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_610 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_611 goalM u ys) : RunD dom_611 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_611 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 15 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 15 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 76 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 64 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 76 → Z 4 i = true := (range_split z4_0 z4_64)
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
private theorem z5_256 : ∀ i, 256 ≤ i → i < 268 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 256 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 268 → Z 5 i = true := (range_split (range_split z5_0 z5_64) (range_split z5_128 (range_split z5_192 z5_256)))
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
private theorem z6_384 : ∀ i, 384 ≤ i → i < 396 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 384 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 396 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_64 z6_128)) (range_split (range_split z6_192 z6_256) (range_split z6_320 z6_384)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 111 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 47 64 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 111 → Z 7 i = true := (range_split z7_0 z7_64)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 9 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 9 0 = true)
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
def RootG (s : Nat) := ((roots_611.map (· &&& dom_611)).sublists.all
  (rootCheck dom_611 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 9 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_611 roots_611 goal_611 9 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_611

theorem low_611 : Lower dom_611 roots_611 goal_611 9 := S_611.noCircuit

def dom_612 : Nat := 0xffffffffffffffff
def goal_612 : Nat := 0x57545f587774fff0
def roots_612 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_612 : Lower dom_612 roots_612 goal_612 10 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00ff00ff00, 0, 8)] (by decide +kernel) (by decide +kernel) low_611

def target (x : Fin 6 → Bool) : Bool := (6292759412909342704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [9, 7]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [12, 11]⟩, ⟨.not, [10]⟩, ⟨.and, [14, 13]⟩], 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 10 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_612.testBit r.val = true →
    roots_612.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_612.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 10 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_612, Avail mask256 roots_612 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_612 hfan 0 roots_612 roots_612 rfl hsup0
  set out := (execN C.gates roots_612).getD C.output 0
  have hout : out &&& dom_612 = goal_612 &&& dom_612 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_612.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_612 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_612 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_612).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_612)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_612).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_612 &&& mask256 = dom_612 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_612 = goal_612 &&& dom_612 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_612, hd63, hout]
  have hncT : ¬ IsConst dom_612 goal_612 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_612 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_612 roots_612 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_612, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_612 roots_612 0 roots_612 from rfl) hwsD
  have hL := low_612 q next hq (avail_of_eq houtm hav_q)
  show 10 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_128416__k10

theorem PEqualNP.Outside.V_meta_128416__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6292759412909342704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6292759412909342704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128416__k10.upper, PEqualNP.Outside.V_meta_128416__k10.lower⟩
