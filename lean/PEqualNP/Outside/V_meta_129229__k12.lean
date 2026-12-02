import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129229__k12_aux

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
    intro w hm
    rcases List.mem_cons.1 hm with rfl | hr
    · cases conj <;> simp [andD, orD, ha, hb, hi, hj]
    · rcases (mem_kept ka _ w _).1 hr with ⟨_, rfl⟩ | hr1
      · exact ha
      · rcases (mem_kept kb _ w _).1 hr1 with ⟨_, rfl⟩ | hr2
        · exact hb
        · exact hw _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr2))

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

theorem bAndL {a b : Bool} (h : (a && b) = true) : a = true := (Eq.mp (Bool.and_eq_true a b) h).1
theorem bAndR {a b : Bool} (h : (a && b) = true) : b = true := (Eq.mp (Bool.and_eq_true a b) h).2
theorem bOr {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := Eq.mp (Bool.or_eq_true a b) h

def runChoices8 (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 255
    let op := code &&& 3
    let ia := (code >>> 2) &&& 7
    let ib := (code >>> 5) &&& 7
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices8 d (pool ++ [w]) p (bits >>> 8)
    else none

theorem runChoices8_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices8 d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices8, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices8] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 255
      set op := code &&& 3
      set ia := (code >>> 2) &&& 7
      set ib := (code >>> 5) &&& 7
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
      obtain ⟨bank', hrb', hsb'⟩ := runChoices8_sound p (bits >>> 8) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def cutValidB (d dSub T TSub : Nat) : Bool :=
  (dSub &&& mask256 == dSub) && (dSub &&& d == dSub) &&
  (T &&& dSub == TSub &&& dSub) && !(isConstB dSub TSub)

theorem cutValid_parts {d dSub T TSub : Nat} (hval : cutValidB d dSub T TSub = true) :
    dSub &&& mask256 = dSub ∧ dSub &&& d = dSub ∧ T &&& dSub = TSub &&& dSub ∧ ¬ IsConst dSub (T &&& d) := by
  simp only [cutValidB, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hval
  obtain ⟨⟨⟨hdSub, hsub⟩, hT⟩, hncSub⟩ := hval
  refine ⟨hdSub, hsub, hT, ?_⟩
  intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
  rcases h with h0 | h1
  · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
  · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])

def checkCutK (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) : Nat → Nat → Bool
  | 0, _ => ws.all (availB dSub rootsSub) && decide (s < LSub + ws.countP (isConstB dSub))
  | 1, bits =>
    let code := bits &&& 255
    let op := code &&& 3
    let ia := (code >>> 2) &&& 7
    let ib := (code >>> 5) &&& 7
    if ia < rootsSub.length && (op == 2 || ib < rootsSub.length) then
      let a := rootsSub.getD ia 0
      let b := rootsSub.getD ib 0
      let w := if op == 2 then negD dSub a else binD dSub (op == 1) a b
      ws.all (availB dSub (w :: rootsSub)) && decide (s + 1 < LSub + ws.countP (isConstB dSub))
    else false
  | p + 2, bits =>
    match runChoices8 dSub rootsSub (p + 2) bits with
    | none => false
    | some pool => ws.all (availB dSub pool) && decide (s + (p + 2) < LSub + ws.countP (isConstB dSub))

theorem checkCutK_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat} :
    ∀ {p bits : Nat},
    cutValidB d dSub T TSub = true →
    Lower dSub rootsSub TSub LSub →
    checkCutK dSub rootsSub LSub s ws p bits = true →
    ¬ RunD d (T &&& d) s ws
  | 0, _, hval, hprior, hchk => by
    intro hrun
    obtain ⟨hdSub, hsub, hT, hnc'⟩ := cutValid_parts hval
    simp only [checkCutK, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hmatch, hineq⟩ := hchk
    have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := fun w hw =>
      (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun (p := 0) (bank := rootsSub) rfl hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega
  | 1, bits, hval, hprior, hchk => by
    intro hrun
    obtain ⟨hdSub, hsub, hT, hnc'⟩ := cutValid_parts hval
    simp only [checkCutK] at hchk
    split at hchk
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨hia, hopb⟩ := hcond
      obtain ⟨hmatch, hineq⟩ := hchk
      set code := bits &&& 255
      set op := code &&& 3
      set ia := (code >>> 2) &&& 7
      set ib := (code >>> 5) &&& 7
      set a := rootsSub.getD ia 0
      set b := rootsSub.getD ib 0
      set w := if op == 2 then negD dSub a else binD dSub (op == 1) a b
      have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
      have ha : Avail dSub rootsSub a := hsup0 a (getD_mem hia)
      have hr1 : NatReach dSub rootsSub 1 (w :: rootsSub) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨rootsSub, a, rfl, rfl, ha⟩
        · have hib : ib < rootsSub.length := hopb.resolve_left h2
          have hb : Avail dSub rootsSub b := hsup0 b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨rootsSub, a, b, (op == 1), rfl, rfl, ha, hb⟩
      have hws_av : ∀ v ∈ ws, Avail dSub (w :: rootsSub) v := fun v hv =>
        (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch v hv)
      obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hr1 hws_av
      have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
      omega
    · contradiction
  | p + 2, bits, hval, hprior, hchk => by
    intro hrun
    obtain ⟨hdSub, hsub, hT, hnc'⟩ := cutValid_parts hval
    simp only [checkCutK] at hchk
    cases hrc : runChoices8 dSub rootsSub (p + 2) bits with
    | none => rw [hrc] at hchk; contradiction
    | some pool =>
      rw [hrc] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨hmatch, hineq⟩ := hchk
      have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
      obtain ⟨bank, hrb, hsb⟩ := runChoices8_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
      simp only [Nat.zero_add] at hrb
      have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
        intro w hw
        have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
        rcases hav with hc | ⟨v, hv, he⟩
        · exact Or.inl hc
        · exact avail_of_eq he (hsb v hv)
      obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
      have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
      omega

def cuckooHash2 (h M : Nat) : Nat := ((h * 2654435761) >>> 16) % M
def cuckooHash3 (h M : Nat) : Nat := ((h * 2246822519) >>> 13) % M

def probe01 (chk : Nat → List Nat → Nat → Nat → Nat → Bool)
    (CV1 : Nat → Nat) (M1 s h : Nat) (ws : List Nat) : Bool :=
  let tag := (h >>> 26) &&& 63
  let i1 := h % M1
  let v1 := (CV1 (i1 / 64) >>> (20 * (i1 % 64))) &&& 1048575
  (v1 != 0 && (v1 >>> 14) == tag && chk s ws (v1 &&& 31) ((v1 >>> 5) &&& 1) (v1 >>> 6)) ||
  ((let i2 := cuckooHash2 h M1
    let v2 := (CV1 (i2 / 64) >>> (20 * (i2 % 64))) &&& 1048575
    v2 != 0 && (v2 >>> 14) == tag && chk s ws (v2 &&& 31) ((v2 >>> 5) &&& 1) (v2 >>> 6)) ||
   (let i3 := cuckooHash3 h M1
    let v3 := (CV1 (i3 / 64) >>> (20 * (i3 % 64))) &&& 1048575
    v3 != 0 && (v3 >>> 14) == tag && chk s ws (v3 &&& 31) ((v3 >>> 5) &&& 1) (v3 >>> 6)))

theorem probe01_sound {chk CV1 M1 s h ws} {P : Prop}
    (hchk : ∀ ci p bits, chk s ws ci p bits = true → P)
    (hp : probe01 chk CV1 M1 s h ws = true) : P := by
  unfold probe01 at hp; dsimp only at hp
  rcases bOr hp with h1 | h23
  · exact hchk _ _ _ (bAndR h1)
  · rcases bOr h23 with h2 | h3
    · exact hchk _ _ _ (bAndR h2)
    · exact hchk _ _ _ (bAndR h3)

def probe23 (chk : Nat → List Nat → Nat → Nat → Nat → Bool)
    (CV2 : Nat → Nat) (M2 s h : Nat) (ws : List Nat) : Bool :=
  let tag := (h >>> 26) &&& 63
  let i1 := h % M2
  let v1 := (CV2 (i1 / 32) >>> (36 * (i1 % 32))) &&& 68719476735
  (v1 != 0 && (v1 >>> 30) == tag && chk s ws (v1 &&& 31) (2 + ((v1 >>> 5) &&& 1)) (v1 >>> 6)) ||
  ((let i2 := cuckooHash2 h M2
    let v2 := (CV2 (i2 / 32) >>> (36 * (i2 % 32))) &&& 68719476735
    v2 != 0 && (v2 >>> 30) == tag && chk s ws (v2 &&& 31) (2 + ((v2 >>> 5) &&& 1)) (v2 >>> 6)) ||
   (let i3 := cuckooHash3 h M2
    let v3 := (CV2 (i3 / 32) >>> (36 * (i3 % 32))) &&& 68719476735
    v3 != 0 && (v3 >>> 30) == tag && chk s ws (v3 &&& 31) (2 + ((v3 >>> 5) &&& 1)) (v3 >>> 6)))

theorem probe23_sound {chk CV2 M2 s h ws} {P : Prop}
    (hchk : ∀ ci p bits, chk s ws ci p bits = true → P)
    (hp : probe23 chk CV2 M2 s h ws = true) : P := by
  unfold probe23 at hp; dsimp only at hp
  rcases bOr hp with h1 | h23
  · exact hchk _ _ _ (bAndR h1)
  · rcases bOr h23 with h2 | h3
    · exact hchk _ _ _ (bAndR h2)
    · exact hchk _ _ _ (bAndR h3)

def probe0123 (chk : Nat → List Nat → Nat → Nat → Nat → Bool)
    (CV1 : Nat → Nat) (M1 : Nat) (CV2 : Nat → Nat) (M2 : Nat)
    (s h : Nat) (ws : List Nat) : Bool :=
  probe01 chk CV1 M1 s h ws || probe23 chk CV2 M2 s h ws

theorem probe0123_sound {chk CV1 M1 CV2 M2 s h ws} {P : Prop}
    (hchk : ∀ ci p bits, chk s ws ci p bits = true → P)
    (hp : probe0123 chk CV1 M1 CV2 M2 s h ws = true) : P := by
  unfold probe0123 at hp
  rcases bOr hp with h1 | h2
  · exact probe01_sound hchk h1
  · exact probe23_sound hchk h2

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
    apply Classical.byContradiction
    intro hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      cases hu : w.testBit u <;> cases hv : w.testBit v
      · decide
      · exact False.elim (hall ⟨w, hw, by simp [hu, hv]⟩)
      · decide
      · decide)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    apply Classical.byContradiction
    intro hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 (fun w hw =>
      Classical.byContradiction (fun hne => hall ⟨w, hw, hne⟩))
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
  apply Classical.byContradiction
  intro hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 (fun w hw =>
    Classical.byContradiction (fun hne => hall ⟨w, hw, hne⟩))
  rw [hp.1.2, hp.2] at heq; contradiction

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
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 64 then 18446744073709551615 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let a := (((w &&& 4294967295) ^^^ seed) * 2654435761 + 1013904223) &&& 4294967295
  let b := ((((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 + (a >>> 13)) &&& 4294967295
  let x := (a ^^^ b) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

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
    (seed : Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        let h := hk seed zs
        !(cutHitH s h zs) && !(foundH S N htAt idxH s h zs))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH seed cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH seed cutHitH s i = true) :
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
      let F (zs : List Nat) :=
        coversP pairs s zs &&
        (let h := hk seed zs
         !(cutHitH s h zs) && !(foundH S N htAt idxH s h zs))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcutf : cutHitH s (hk seed zs) zs = false := by
          cases h : cutHitH s (hk seed zs) zs with
          | false => rfl
          | true => exact absurd hz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        cases hp : zs.isPerm (S s (idxH s (hk seed zs))) with
        | false => rfl
        | true => exact absurd (Run.perm (List.isPerm_iff.1 hp) hz) (ih s (by omega) (by omega) _ hj)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           let h := hk seed zs'
           !(cutHitH s h zs') && !(foundH S N htAt idxH s h zs'))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
      rw [hFeq, hN] at hb
      contradiction

theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl

def properFailB (xsM : List Nat) (pairs : List (Nat × Nat)) : Bool :=
  xsM.sublists.all (fun zs => (zs == xsM) || !(unorientedCov pairs zs))

theorem properFailB_ok {xsM : List Nat} {pairs : List (Nat × Nat)}
    (h : properFailB xsM pairs = true) :
    ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairs zs = false := by
  intro zs hzs hne
  have ha := List.all_eq_true.1 h zs hzs
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at ha
  exact ha.resolve_left hne

theorem span_all_ok {Z : Nat → Nat → Bool} {N : Nat → Nat} {cap : Nat}
    (h : span (fun s => span (Z s) (N s) 0) (cap + 1) 0 = true) :
    ∀ s ≤ cap, ∀ i < N s, Z s i = true := by
  intro s hs i hi
  have hs' := span_ok h s (Nat.zero_le s) (by omega)
  exact span_ok hs' i (Nat.zero_le i) (by omega)

theorem lower_from_bar {dom goal L : Nat} {roots : List Nat}
    {pairs : List (Nat × Nat)} {SS : Nat → Nat → List Nat} {NN : Nat → Nat}
    {idx : Nat → List Nat → Nat} {cutHit : Nat → List Nat → Bool}
    (hd : dom &&& mask256 = dom)
    (hncB : isConstB dom goal = false)
    (hnd_xs : (roots.map (· &&& dom)).Nodup)
    (hpairs : pairs.all (fun p => dom.testBit p.1 && dom.testBit p.2 && !(goal &&& dom).testBit p.1 && (goal &&& dom).testBit p.2) = true)
    (hpf : ∀ zs ∈ (roots.map (· &&& dom)).sublists, zs ≠ roots.map (· &&& dom) → unorientedCov pairs zs = false)
    (hroot : ∀ s, (roots.map (· &&& dom)).length - 1 ≤ s → s < (roots.map (· &&& dom)).length - 1 + (L - ((roots.map (· &&& dom)).length - 1)) →
      (!(coversP pairs s (roots.map (· &&& dom))) || cutHit s (roots.map (· &&& dom)) || found SS NN idx s (roots.map (· &&& dom))) = true)
    (hcut : ∀ {u ys}, cutHit u ys = true → ¬ RunD dom (goal &&& dom) u ys)
    (hbar : ∀ s ≤ L - 1, ∀ i < NN s, ¬ RunD dom (goal &&& dom) s (SS s i)) :
    Lower dom roots goal L := by
  set xsM := roots.map (· &&& dom)
  intro p bank hr ha
  by_cases hsmall : p < L
  · exfalso
    have hnc : ¬ IsConst dom goal := by
      intro h; rw [(isConstB_iff _ _).2 h] at hncB; contradiction
    obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc hr ha
    have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
      refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
      refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ hnd_xs)).2 ?_
      intro x; simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
    obtain ⟨zs, hsub, hpz⟩ := hperm_sub
    have hrun' := Run.perm hpz hrun
    by_cases heq : zs = xsM
    · subst heq
      have hmin : xsM.length - 1 ≤ s := by
        have hl := run_len hrun'; omega
      have hsr := hroot s hmin (by omega)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hsr
      rcases hsr with (hcov | hc) | hf
      · have hok := coversP_ok hd pairs hpairs hrun'
        rw [hcov] at hok; contradiction
      · exact hcut hc hrun'
      · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
        exact hbar s (by omega) _ hf.1 (Run.perm hf.2 hrun')
    · have hcov := unorientedCov_ok hd pairs hpairs hrun'
      have hbad := hpf zs (List.mem_sublists.2 hsub) heq
      rw [hcov] at hbad; contradiction
  · exact Nat.le_of_not_lt hsmall

def mkWireAt (WT : Nat → Nat) (i : Nat) : Nat := (WT (i / 32) >>> (64 * (i % 32))) &&& 18446744073709551615
def mkWireSAt (WT : Nat → Nat) (nw i : Nat) : Nat := if i < nw then mkWireAt WT i else 0
def mkWireDAt (WT WP1 WP2 : Nat → Nat) (nw wpPer wpW i : Nat) : Nat × Nat × Nat :=
  if i < nw then (mkWireAt WT i, fld (WP1 (i / wpPer)) wpW (i % wpPer), fld (WP2 (i / wpPer)) wpW (i % wpPer)) else (0, 0, 0)
def mkWireDOK (WT WP1 WP2 : Nat → Nat) (r1s r2s : List Nat) (wpPer wpW i : Nat) : Bool :=
  let w := mkWireAt WT i
  (fld (WP1 (i / wpPer)) wpW (i % wpPer) == projBit r1s w) && (fld (WP2 (i / wpPer)) wpW (i % wpPer) == projBit r2s w)

def mkStateWiresD (wD : Nat → Nat × Nat × Nat) : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wD (ids &&& 1023) :: mkStateWiresD wD n (ids >>> 10)

def mkStateWiresS (wS : Nat → Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wS (ids &&& 1023) :: mkStateWiresS wS n (ids >>> 10)

def mkSD (WT WP1 WP2 : Nat → Nat) (stateB : Nat → Nat → Nat) (nw wpPer wpW stateW s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 16)) stateW (j % 16)
  mkStateWiresD (mkWireDAt WT WP1 WP2 nw wpPer wpW) (packed &&& 15) (packed >>> 4)

def mkSS (WT : Nat → Nat) (stateB : Nat → Nat → Nat) (nw stateW s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 16)) stateW (j % 16)
  mkStateWiresS (mkWireSAt WT nw) (packed &&& 15) (packed >>> 4)

def mkHtAt (HT : Nat → Nat → Nat) (s i : Nat) : Nat := (HT s (i / 64) >>> (32 * (i % 64))) &&& 4294967295
def mkIdxH (HT : Nat → Nat → Nat) (NN : Nat → Nat) (bsrS s h : Nat) : Nat := bsr (mkHtAt HT s) h bsrS 0 (NN s)
def mkIdx (HT : Nat → Nat → Nat) (NN : Nat → Nat) (bsrS seed s : Nat) (zs : List Nat) : Nat := mkIdxH HT NN bsrS s (hk seed zs)

theorem mkSD_eq (WT WP1 WP2 : Nat → Nat) (stateB : Nat → Nat → Nat) (r1s r2s : List Nat) (nw wpPer wpW stateW : Nat)
    (hwd : ∀ i < nw, mkWireDOK WT WP1 WP2 r1s r2s wpPer wpW i = true) :
    ∀ s j, mkSD WT WP1 WP2 stateB nw wpPer wpW stateW s j =
      (mkSS WT stateB nw stateW s j).map (fun w => (w, projBit r1s w, projBit r2s w)) := by
  intro s j; unfold mkSD mkSS
  have hw : ∀ i, mkWireDAt WT WP1 WP2 nw wpPer wpW i =
      (mkWireSAt WT nw i, projBit r1s (mkWireSAt WT nw i), projBit r2s (mkWireSAt WT nw i)) := by
    intro i; unfold mkWireDAt mkWireSAt; by_cases hi : i < nw
    · have h := hwd i hi; simp only [mkWireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [hi, h.1, h.2]
    · simp [hi, projBit_zero]
  have hrec : ∀ n ids, mkStateWiresD (mkWireDAt WT WP1 WP2 nw wpPer wpW) n ids =
      (mkStateWiresS (mkWireSAt WT nw) n ids).map (fun w => (w, projBit r1s w, projBit r2s w)) := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih => intro ids; simp [mkStateWiresD, mkStateWiresS, hw, ih]
  exact hrec _ _

def mkAuxOK (dom goal : Nat) (roots : List Nat) (pairsG : List (Nat × Nat)) (mpG : Nat)
    (WT WP1 WP2 : Nat → Nat) (stateB HT : Nat → Nat → Nat) (NN : Nat → Nat)
    (nw wpPer wpW stateW bsrS seed minS rootCnt : Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Bool :=
  span (mkWireDOK WT WP1 WP2 (pairsG.map Prod.fst) (pairsG.map Prod.snd) wpPer wpW) nw 0 &&
  (mpG == maskP pairsG.length) &&
  pairsG.all (fun p => dom.testBit p.1 && dom.testBit p.2 && !(goal &&& dom).testBit p.1 && (goal &&& dom).testBit p.2) &&
  properFailB (roots.map (· &&& dom)) pairsG &&
  span (fun s => !(coversP pairsG s (roots.map (· &&& dom))) || cutHitH s (hk seed (roots.map (· &&& dom))) (roots.map (· &&& dom)) || found (mkSS WT stateB nw stateW) NN (mkIdx HT NN bsrS seed) s (roots.map (· &&& dom))) rootCnt minS

def mkZ (dom goal : Nat) (pairsG : List (Nat × Nat)) (mpG : Nat)
    (WT WP1 WP2 : Nat → Nat) (stateB HT : Nat → Nat → Nat) (NN : Nat → Nat)
    (nw wpPer wpW stateW bsrS seed : Nat) (cutHitH : Nat → Nat → List Nat → Bool) (s : Nat) : Nat → Bool :=
  bar dom (goal &&& dom) pairsG (pairsG.map Prod.fst) (pairsG.map Prod.snd) mpG
    (mkSD WT WP1 WP2 stateB nw wpPer wpW stateW) (mkSS WT stateB nw stateW) NN
    (mkHtAt HT) (mkIdxH HT NN bsrS) seed cutHitH s

def noCut (_ _ : Nat) (_ : List Nat) : Bool := false

theorem noCut_sound {dm goalM seed : Nat} : ∀ {u ys}, noCut u (hk seed ys) ys = true → ¬ RunD dm goalM u ys := by
  intro _ _ h; unfold noCut at h; contradiction

theorem lower_from_mk {dom goal L : Nat} {roots : List Nat} {pairsG : List (Nat × Nat)} {mpG : Nat}
    {WT WP1 WP2 : Nat → Nat} {stateB HT : Nat → Nat → Nat} {NN : Nat → Nat}
    {nw wpPer wpW stateW bsrS seed : Nat} {cutHitH : Nat → Nat → List Nat → Bool}
    (hd : dom &&& mask256 = dom) (hncB : isConstB dom goal = false) (hnd : (roots.map (· &&& dom)).Nodup)
    (haux : mkAuxOK dom goal roots pairsG mpG WT WP1 WP2 stateB HT NN nw wpPer wpW stateW bsrS seed
      ((roots.map (· &&& dom)).length - 1) (L - ((roots.map (· &&& dom)).length - 1)) cutHitH = true)
    (hchk : ∀ s ≤ L - 1, ∀ i < NN s, mkZ dom goal pairsG mpG WT WP1 WP2 stateB HT NN nw wpPer wpW stateW bsrS seed cutHitH s i = true)
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dom (goal &&& dom) u ys) :
    Lower dom roots goal L := by
  simp only [mkAuxOK, Bool.and_eq_true, beq_iff_eq] at haux
  unfold mkZ at hchk
  have hwd : ∀ i < nw, mkWireDOK WT WP1 WP2 (pairsG.map Prod.fst) (pairsG.map Prod.snd) wpPer wpW i = true :=
    fun i hi => span_ok haux.1.1.1.1 i (Nat.zero_le i) (by omega)
  have hSD := mkSD_eq WT WP1 WP2 stateB (pairsG.map Prod.fst) (pairsG.map Prod.snd) nw wpPer wpW stateW hwd
  have hbar := bar_all hd rfl rfl haux.1.1.1.2 hSD haux.1.1.2 hcut hchk
  exact lower_from_bar (cutHit := fun s ws => cutHitH s (hk seed ws) ws)
    hd hncB hnd haux.1.1.2 (properFailB_ok haux.1.2) (span_ok haux.2) hcut hbar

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

def dom_m0 : Nat := 0x55
def goal_m0 : Nat := 0x41
def roots_m0 : List Nat := [0x44,0x50]
namespace S_m0
def pairsG : List (Nat × Nat) := [(2,0),(2,6),(4,0),(4,6)]
def mpG : Nat := 0xf
def NN : Nat → Nat
  | 2 => 3
  | 3 => 1
  | _ => 0
def WT : Nat → Nat
  | 0 => 0x5000000000000001100000000000000500000000000000044
  | _ => 0
def WP1 : Nat → Nat
  | 0 => 0x3000000000000000c000000000000000c0000000000000003
  | _ => 0
def WP2 : Nat → Nat
  | 0 => 0x50000000000000005000000000000000a000000000000000a
  | _ => 0
def stateB : Nat → Nat → Nat
  | 2, 0 => 0x4022000032004002
  | 3, 0 => 0x4002
  | _, _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x6761e2e724543ac90d5cf3d7
  | 3, 0 => 0xd5cf3d7
  | _, _ => 0
def auxOK : Bool := mkAuxOK dom_m0 goal_m0 roots_m0 pairsG mpG WT WP1 WP2 stateB HT NN 4 32 64 24 2 0 1 3 noCut
def Z (s : Nat) := mkZ dom_m0 goal_m0 pairsG mpG WT WP1 WP2 stateB HT NN 4 32 64 24 2 0 noCut s
def okAll : Bool := auxOK && span (fun s => span (Z s) (NN s) 0) 4 0
theorem noCircuit (hAll : okAll = true) : Lower dom_m0 roots_m0 goal_m0 4 :=
  lower_from_mk (by decide) (by decide) (by decide) (bAndL (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 4 0) hAll) (span_all_ok (bAndR (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 4 0) hAll)) noCut_sound
end S_m0
def dom_m1 : Nat := 0x5500000000
def goal_m1 : Nat := 0x4100000000
def roots_m1 : List Nat := [0x4400000000,0x5000000000]
namespace S_m1
def pairsG : List (Nat × Nat) := [(34,32),(34,38),(36,32),(36,38)]
def mpG : Nat := 0xf
def NN : Nat → Nat
  | 2 => 3
  | 3 => 1
  | _ => 0
def WT : Nat → Nat
  | 0 => 0x500000000000000110000000000000050000000000000004400000000
  | _ => 0
def WP1 : Nat → Nat
  | 0 => 0x3000000000000000c000000000000000c0000000000000003
  | _ => 0
def WP2 : Nat → Nat
  | 0 => 0x50000000000000005000000000000000a000000000000000a
  | _ => 0
def stateB : Nat → Nat → Nat
  | 2, 0 => 0x4002004022000032
  | 3, 0 => 0x4002
  | _, _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x4f2f25ed3e5ab831332cc488
  | 3, 0 => 0x4f2f25ed
  | _, _ => 0
def auxOK : Bool := mkAuxOK dom_m1 goal_m1 roots_m1 pairsG mpG WT WP1 WP2 stateB HT NN 4 32 64 24 2 0 1 3 noCut
def Z (s : Nat) := mkZ dom_m1 goal_m1 pairsG mpG WT WP1 WP2 stateB HT NN 4 32 64 24 2 0 noCut s
def okAll : Bool := auxOK && span (fun s => span (Z s) (NN s) 0) 4 0
theorem noCircuit (hAll : okAll = true) : Lower dom_m1 roots_m1 goal_m1 4 :=
  lower_from_mk (by decide) (by decide) (by decide) (bAndL (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 4 0) hAll) (span_all_ok (bAndR (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 4 0) hAll)) noCut_sound
end S_m1
def dom_m2 : Nat := 0x550000
def goal_m2 : Nat := 0x410000
def roots_m2 : List Nat := [0x440000,0x500000]
namespace S_m2
def pairsG : List (Nat × Nat) := [(18,16),(18,22),(20,16),(20,22)]
def mpG : Nat := 0xf
def NN : Nat → Nat
  | 2 => 3
  | 3 => 1
  | _ => 0
def WT : Nat → Nat
  | 0 => 0x50000000000000011000000000000005000000000000000440000
  | _ => 0
def WP1 : Nat → Nat
  | 0 => 0x3000000000000000c000000000000000c0000000000000003
  | _ => 0
def WP2 : Nat → Nat
  | 0 => 0x50000000000000005000000000000000a000000000000000a
  | _ => 0
def stateB : Nat → Nat → Nat
  | 2, 0 => 0x32004022004002
  | 3, 0 => 0x4002
  | _, _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xf2eab055c3a11ebe79e4cdbf
  | 3, 0 => 0x79e4cdbf
  | _, _ => 0
def auxOK : Bool := mkAuxOK dom_m2 goal_m2 roots_m2 pairsG mpG WT WP1 WP2 stateB HT NN 4 32 64 24 2 0 1 3 noCut
def Z (s : Nat) := mkZ dom_m2 goal_m2 pairsG mpG WT WP1 WP2 stateB HT NN 4 32 64 24 2 0 noCut s
def okAll : Bool := auxOK && span (fun s => span (Z s) (NN s) 0) 4 0
theorem noCircuit (hAll : okAll = true) : Lower dom_m2 roots_m2 goal_m2 4 :=
  lower_from_mk (by decide) (by decide) (by decide) (bAndL (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 4 0) hAll) (span_all_ok (bAndR (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 4 0) hAll)) noCut_sound
end S_m2
def dom_m3 : Nat := 0x44444444
def goal_m3 : Nat := 0x404440
def roots_m3 : List Nat := [0x40404040,0x44004400,0x44440000]
namespace S_m3
def pairsG : List (Nat × Nat) := [(2,6),(2,10),(18,22),(26,10),(30,14),(30,22),(2,14),(2,22),(18,6),(18,10),(26,14),(26,22),(30,6),(30,10),(18,14),(26,6)]
def mpG : Nat := 0xffff
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def WT : Nat → Nat
  | 0 => 0x4444000000000000440044000000000040404040
  | _ => 0
def WP1 : Nat → Nat
  | 0 => 0xff3c000000000000bc380000000000003030
  | _ => 0
def WP2 : Nat → Nat
  | 0 => 0x8a4000000000000665a000000000000ddf5
  | _ => 0
def stateB : Nat → Nat → Nat
  | 3, 0 => 0x2004003
  | _, _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7b9ecdf5
  | _, _ => 0
def auxOK : Bool := mkAuxOK dom_m3 goal_m3 roots_m3 pairsG mpG WT WP1 WP2 stateB HT NN 3 32 64 34 1 0 2 2 noCut
def Z (s : Nat) := mkZ dom_m3 goal_m3 pairsG mpG WT WP1 WP2 stateB HT NN 3 32 64 34 1 0 noCut s
def okAll : Bool := auxOK && span (fun s => span (Z s) (NN s) 0) 4 0
theorem noCircuit (hAll : okAll = true) : Lower dom_m3 roots_m3 goal_m3 4 :=
  lower_from_mk (by decide) (by decide) (by decide) (bAndL (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 4 0) hAll) (span_all_ok (bAndR (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 4 0) hAll)) noCut_sound
end S_m3
def dom_m4 : Nat := 0x4444444400000000
def goal_m4 : Nat := 0x40444000000000
def roots_m4 : List Nat := [0x4040404000000000,0x4400440000000000,0x4444000000000000]
namespace S_m4
def pairsG : List (Nat × Nat) := [(34,38),(34,42),(50,54),(58,42),(62,46),(62,54),(34,46),(34,54),(50,38),(50,42),(58,46),(58,54),(62,38),(62,42),(50,46),(58,38)]
def mpG : Nat := 0xffff
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def WT : Nat → Nat
  | 0 => 0x444400000000000044004400000000004040404000000000
  | _ => 0
def WP1 : Nat → Nat
  | 0 => 0xff3c000000000000bc380000000000003030
  | _ => 0
def WP2 : Nat → Nat
  | 0 => 0x8a4000000000000665a000000000000ddf5
  | _ => 0
def stateB : Nat → Nat → Nat
  | 3, 0 => 0x2004003
  | _, _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x52c7e8de
  | _, _ => 0
def auxOK : Bool := mkAuxOK dom_m4 goal_m4 roots_m4 pairsG mpG WT WP1 WP2 stateB HT NN 3 32 64 34 1 0 2 2 noCut
def Z (s : Nat) := mkZ dom_m4 goal_m4 pairsG mpG WT WP1 WP2 stateB HT NN 3 32 64 34 1 0 noCut s
def okAll : Bool := auxOK && span (fun s => span (Z s) (NN s) 0) 4 0
theorem noCircuit (hAll : okAll = true) : Lower dom_m4 roots_m4 goal_m4 4 :=
  lower_from_mk (by decide) (by decide) (by decide) (bAndL (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 4 0) hAll) (span_all_ok (bAndR (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 4 0) hAll)) noCut_sound
end S_m4
def dom_m5 : Nat := 0x5050505
def goal_m5 : Nat := 0x1010501
def roots_m5 : List Nat := [0x4040404,0x5000500,0x5050000]
namespace S_m5
def pairsG : List (Nat × Nat) := [(2,0),(2,10),(18,16),(26,10),(26,24),(2,8),(2,16),(18,0),(18,10),(18,24),(26,8),(26,16),(2,24),(18,8),(26,0)]
def mpG : Nat := 0x7fff
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def WT : Nat → Nat
  | 0 => 0x505000000000000050005000000000004040404
  | _ => 0
def WP1 : Nat → Nat
  | 0 => 0x6f9c0000000000004c180000000000007fff
  | _ => 0
def WP2 : Nat → Nat
  | 0 => 0x1a54000000000000373a000000000000010a
  | _ => 0
def stateB : Nat → Nat → Nat
  | 3, 0 => 0x2004003
  | _, _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa0272835
  | _, _ => 0
def auxOK : Bool := mkAuxOK dom_m5 goal_m5 roots_m5 pairsG mpG WT WP1 WP2 stateB HT NN 3 32 64 34 1 0 2 2 noCut
def Z (s : Nat) := mkZ dom_m5 goal_m5 pairsG mpG WT WP1 WP2 stateB HT NN 3 32 64 34 1 0 noCut s
def okAll : Bool := auxOK && span (fun s => span (Z s) (NN s) 0) 4 0
theorem noCircuit (hAll : okAll = true) : Lower dom_m5 roots_m5 goal_m5 4 :=
  lower_from_mk (by decide) (by decide) (by decide) (bAndL (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 4 0) hAll) (span_all_ok (bAndR (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 4 0) hAll)) noCut_sound
end S_m5
def dom_m6 : Nat := 0x505050500000000
def goal_m6 : Nat := 0x50100000000
def roots_m6 : List Nat := [0x404040400000000,0x500050000000000,0x505000000000000]
namespace S_m6
def pairsG : List (Nat × Nat) := [(34,32),(34,42),(48,32),(56,40),(58,42),(34,40),(48,40),(50,32),(50,42),(56,32),(56,42),(58,40),(48,42),(50,40),(58,32)]
def mpG : Nat := 0x7fff
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def WT : Nat → Nat
  | 0 => 0x50500000000000005000500000000000404040400000000
  | _ => 0
def WP1 : Nat → Nat
  | 0 => 0x7fdc0000000000004e1800000000000069b3
  | _ => 0
def WP2 : Nat → Nat
  | 0 => 0x3d7a0000000000001512
  | _ => 0
def stateB : Nat → Nat → Nat
  | 3, 0 => 0x2004003
  | _, _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd3f0c9e7
  | _, _ => 0
def auxOK : Bool := mkAuxOK dom_m6 goal_m6 roots_m6 pairsG mpG WT WP1 WP2 stateB HT NN 3 32 64 34 1 0 2 2 noCut
def Z (s : Nat) := mkZ dom_m6 goal_m6 pairsG mpG WT WP1 WP2 stateB HT NN 3 32 64 34 1 0 noCut s
def okAll : Bool := auxOK && span (fun s => span (Z s) (NN s) 0) 4 0
theorem noCircuit (hAll : okAll = true) : Lower dom_m6 roots_m6 goal_m6 4 :=
  lower_from_mk (by decide) (by decide) (by decide) (bAndL (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 4 0) hAll) (span_all_ok (bAndR (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 4 0) hAll)) noCut_sound
end S_m6
def dom_m7 : Nat := 0x55005500
def goal_m7 : Nat := 0x1004500
def roots_m7 : List Nat := [0x44004400,0x50005000,0x55000000]
namespace S_m7
def pairsG : List (Nat × Nat) := [(12,8),(12,14),(26,10),(26,24),(28,24),(30,14),(12,10),(12,24),(26,8),(26,14),(28,8),(28,14),(30,10),(30,24),(28,10),(30,8)]
def mpG : Nat := 0xffff
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def WT : Nat → Nat
  | 0 => 0x440000000000000054005400000000000000550000000000050005000000000011001100000000005500000000000000500050000000000044004400
  | _ => 0
def WP1 : Nat → Nat
  | 0 => 0xb32c000000000000ffff00000000000000c3000000000000030c0000000000004cd3000000000000ff3c000000000000fcf3000000000000b32c
  | _ => 0
def WP2 : Nat → Nat
  | 0 => 0x5a66000000000000df67000000000000f5dd000000000000a59900000000000020980000000000000a220000000000005a66
  | _ => 0
def stateB : Nat → Nat → Nat
  | 3, 0 => 0x40001cc0100005300806000c0200004300801000c02004033
  | 4, 0 => 0x2004003
  | _, _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xea17add8d6bd3594d33356e03db418f533b159f2107c941b
  | 4, 0 => 0x33b159f2
  | _, _ => 0
def auxOK : Bool := mkAuxOK dom_m7 goal_m7 roots_m7 pairsG mpG WT WP1 WP2 stateB HT NN 8 32 64 34 3 0 2 3 noCut
def Z (s : Nat) := mkZ dom_m7 goal_m7 pairsG mpG WT WP1 WP2 stateB HT NN 8 32 64 34 3 0 noCut s
def okAll : Bool := auxOK && span (fun s => span (Z s) (NN s) 0) 5 0
theorem noCircuit (hAll : okAll = true) : Lower dom_m7 roots_m7 goal_m7 5 :=
  lower_from_mk (by decide) (by decide) (by decide) (bAndL (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 5 0) hAll) (span_all_ok (bAndR (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 5 0) hAll)) noCut_sound
end S_m7
def dom_m8 : Nat := 0x5500550000000000
def goal_m8 : Nat := 0x450000000000
def roots_m8 : List Nat := [0x4400440000000000,0x5000500000000000,0x5500000000000000]
namespace S_m8
def pairsG : List (Nat × Nat) := [(44,40),(44,46),(56,40),(58,42),(62,46),(44,42),(56,42),(58,40),(58,46),(60,40),(60,46),(62,42),(56,46),(60,42),(62,40)]
def mpG : Nat := 0x7fff
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def WT : Nat → Nat
  | 0 => 0x550000000000000050005000000000004400440000000000
  | _ => 0
def WP1 : Nat → Nat
  | 0 => 0x7fdc0000000000006e330000000000004998
  | _ => 0
def WP2 : Nat → Nat
  | 0 => 0x15120000000000003d7a
  | _ => 0
def stateB : Nat → Nat → Nat
  | 3, 0 => 0x2004003
  | _, _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x20dc9e43
  | _, _ => 0
def auxOK : Bool := mkAuxOK dom_m8 goal_m8 roots_m8 pairsG mpG WT WP1 WP2 stateB HT NN 3 32 64 34 1 0 2 2 noCut
def Z (s : Nat) := mkZ dom_m8 goal_m8 pairsG mpG WT WP1 WP2 stateB HT NN 3 32 64 34 1 0 noCut s
def okAll : Bool := auxOK && span (fun s => span (Z s) (NN s) 0) 4 0
theorem noCircuit (hAll : okAll = true) : Lower dom_m8 roots_m8 goal_m8 4 :=
  lower_from_mk (by decide) (by decide) (by decide) (bAndL (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 4 0) hAll) (span_all_ok (bAndR (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 4 0) hAll)) noCut_sound
end S_m8
def dom_m9 : Nat := 0x55550000
def goal_m9 : Nat := 0x1410000
def roots_m9 : List Nat := [0x44440000,0x50500000,0x55000000]
namespace S_m9
def pairsG : List (Nat × Nat) := [(18,16),(18,22),(20,16),(20,22),(26,24),(28,24),(30,22),(18,24),(20,24),(26,16),(26,22),(28,16),(28,22),(30,24),(30,16)]
def mpG : Nat := 0x7fff
def NN : Nat → Nat
  | 2 => 4
  | 3 => 28
  | 4 => 15
  | 5 => 1
  | _ => 0
def WT : Nat → Nat
  | 0 => 0x555000000000000055440000000000005444000000000000055500000000000054500000000000001155000000000000540000000000000054540000000000004040000000000000400000000000000000500000000000000044000000000000550500000000000055110000000000005000000000000000440000000000000000550000000000000505000000000000111100000000000055000000000000000444000000000000105000000000000045050000000000004444000000000000511100000000000050500000
  | _ => 0
def WP1 : Nat → Nat
  | 0 => 0x7f7c0000000000007ef30000000000007ef3000000000000079f0000000000007f7c00000000000019af0000000000007e700000000000007fff00000000000060400000000000006040000000000000010c00000000000000830000000000007ef30000000000007f7c00000000000078600000000000006650000000000000018f0000000000000693000000000000192c0000000000007e700000000000000693000000000000192c00000000000066d300000000000066d3000000000000796c000000000000796c
  | _ => 0
def WP2 : Nat → Nat
  | 0 => 0x35fa00000000000035fa000000000000144a0000000000007fff000000000000144a0000000000007fff0000000000000000000000000000144a000000000000144a0000000000000000000000000000144a000000000000144a0000000000006bb50000000000006bb5000000000000000000000000000000000000000000005e4f0000000000006bb50000000000006bb500000000000021b0000000000000144a000000000000144a0000000000006bb5000000000000144a0000000000006bb5000000000000144a
  | _ => 0
def stateB : Nat → Nat → Nat
  | 2, 0 => 0x52000000040020000000c02200000008042
  | 3, 0 => 0xc000023000000080f300006008083000000080a30000b008083000000081430000d008083000130000230000605c003000060000730000202808300000008093000170000b300006054023000000081030000002c073
  | 3, 1 => 0x81630000c0000730000601c0830000202009300000028073000150080a3000000080e3000060000230000002c0230000001c0930000d00002300006048113
  | 4, 0 => 0x180000811401800008094018120000240180000808400006000023018000080740000002c0230180002c02400006008083000000080a306406000024018000080a4000060000730600600002400000008093
  | 5, 0 => 0x6000023
  | _, _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xe7848973c6a32e33ae76755f568ac8aa
  | 3, 0 => 0xea0443afdf10a614d94cf56dd393c763cf3f146ebd82be4ca5b2cdc7a1245e6b8ce9dfdc8ad3f49b85404bad6bfab5cd675c43f76506225a61989350578ab2514d5e14c145c6425545b48092317eb94622afacd818d8c08817fee736131f927e0e752e49071c6a6606517f62049e41f9
  | 4, 0 => 0xf379a60debd9dfb8e20f7f5ca695ec60a1245e6b9c4578a98ce9dfdc65a42d1661989350578ab251529311463044ff8b18d8c0881530a0f2131f927e
  | 5, 0 => 0xa1245e6b
  | _, _ => 0
def auxOK : Bool := mkAuxOK dom_m9 goal_m9 roots_m9 pairsG mpG WT WP1 WP2 stateB HT NN 26 32 64 44 5 0 2 4 noCut
def Z (s : Nat) := mkZ dom_m9 goal_m9 pairsG mpG WT WP1 WP2 stateB HT NN 26 32 64 44 5 0 noCut s
def okAll : Bool := auxOK && span (fun s => span (Z s) (NN s) 0) 6 0
theorem noCircuit (hAll : okAll = true) : Lower dom_m9 roots_m9 goal_m9 6 :=
  lower_from_mk (by decide) (by decide) (by decide) (bAndL (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 6 0) hAll) (span_all_ok (bAndR (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 6 0) hAll)) noCut_sound
end S_m9
def dom_m10 : Nat := 0x808080808080808
def goal_m10 : Nat := 0x808080000000800
def roots_m10 : List Nat := [0x800080008000800,0x808000008080000,0x808080800000000]
namespace S_m10
def pairsG : List (Nat × Nat) := [(3,11),(19,51),(27,11),(27,59),(35,43),(35,51),(3,43),(3,51),(19,11),(19,59),(27,43),(27,51),(35,11),(35,59),(3,59),(19,43)]
def mpG : Nat := 0xffff
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def WT : Nat → Nat
  | 0 => 0x80808080000000008080000080800000800080008000800
  | _ => 0
def WP1 : Nat → Nat
  | 0 => 0x30300000000000008f0e0000000000000c0c
  | _ => 0
def WP2 : Nat → Nat
  | 0 => 0xeefa0000000000006aaa000000000000f75d
  | _ => 0
def stateB : Nat → Nat → Nat
  | 3, 0 => 0x2004003
  | _, _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x23953f3e
  | _, _ => 0
def auxOK : Bool := mkAuxOK dom_m10 goal_m10 roots_m10 pairsG mpG WT WP1 WP2 stateB HT NN 3 32 64 34 1 0 2 2 noCut
def Z (s : Nat) := mkZ dom_m10 goal_m10 pairsG mpG WT WP1 WP2 stateB HT NN 3 32 64 34 1 0 noCut s
def okAll : Bool := auxOK && span (fun s => span (Z s) (NN s) 0) 4 0
theorem noCircuit (hAll : okAll = true) : Lower dom_m10 roots_m10 goal_m10 4 :=
  lower_from_mk (by decide) (by decide) (by decide) (bAndL (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 4 0) hAll) (span_all_ok (bAndR (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 4 0) hAll)) noCut_sound
end S_m10
def dom_m11 : Nat := 0xc0c0c0c00000000
def goal_m11 : Nat := 0x8080c0000000000
def roots_m11 : List Nat := [0x808080800000000,0xc000c0000000000,0xc0c000000000000]
namespace S_m11
def pairsG : List (Nat × Nat) := [(34,42),(35,43),(35,51),(50,51),(58,42),(58,59),(34,43),(34,51),(35,42),(35,59),(50,42),(50,59),(58,43),(58,51),(34,59),(50,43)]
def mpG : Nat := 0xffff
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def WT : Nat → Nat
  | 0 => 0xc0c0000000000000c000c00000000000808080800000000
  | _ => 0
def WP1 : Nat → Nat
  | 0 => 0xbc3800000000000030300000000000000306
  | _ => 0
def WP2 : Nat → Nat
  | 0 => 0x6aac000000000000df73000000000000faee
  | _ => 0
def stateB : Nat → Nat → Nat
  | 3, 0 => 0x2004003
  | _, _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xab2506c9
  | _, _ => 0
def auxOK : Bool := mkAuxOK dom_m11 goal_m11 roots_m11 pairsG mpG WT WP1 WP2 stateB HT NN 3 32 64 34 1 0 2 2 noCut
def Z (s : Nat) := mkZ dom_m11 goal_m11 pairsG mpG WT WP1 WP2 stateB HT NN 3 32 64 34 1 0 noCut s
def okAll : Bool := auxOK && span (fun s => span (Z s) (NN s) 0) 4 0
theorem noCircuit (hAll : okAll = true) : Lower dom_m11 roots_m11 goal_m11 4 :=
  lower_from_mk (by decide) (by decide) (by decide) (bAndL (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 4 0) hAll) (span_all_ok (bAndR (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 4 0) hAll)) noCut_sound
end S_m11
def dom_m12 : Nat := 0xf0000000f0000
def goal_m12 : Nat := 0xa000000030000
def roots_m12 : List Nat := [0xa0000000a0000,0xc0000000c0000,0xf000000000000]
namespace S_m12
def pairsG : List (Nat × Nat) := [(18,16),(19,17),(19,51),(48,16),(48,49),(50,51),(18,17),(18,51),(19,16),(19,49),(48,17),(48,51),(50,16),(50,49),(18,49),(50,17)]
def mpG : Nat := 0xffff
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def WT : Nat → Nat
  | 0 => 0xf000000000000000c0000000c0000000a0000000a0000
  | _ => 0
def WP1 : Nat → Nat
  | 0 => 0xbc38000000000000f3e70000000000000306
  | _ => 0
def WP2 : Nat → Nat
  | 0 => 0x6ab400000000000008a4000000000000eef6
  | _ => 0
def stateB : Nat → Nat → Nat
  | 3, 0 => 0x2004003
  | _, _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x1da84f8b
  | _, _ => 0
def auxOK : Bool := mkAuxOK dom_m12 goal_m12 roots_m12 pairsG mpG WT WP1 WP2 stateB HT NN 3 32 64 34 1 0 2 2 noCut
def Z (s : Nat) := mkZ dom_m12 goal_m12 pairsG mpG WT WP1 WP2 stateB HT NN 3 32 64 34 1 0 noCut s
def okAll : Bool := auxOK && span (fun s => span (Z s) (NN s) 0) 4 0
theorem noCircuit (hAll : okAll = true) : Lower dom_m12 roots_m12 goal_m12 4 :=
  lower_from_mk (by decide) (by decide) (by decide) (bAndL (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 4 0) hAll) (span_all_ok (bAndR (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 4 0) hAll)) noCut_sound
end S_m12
def dom_m13 : Nat := 0xf000f00000000
def goal_m13 : Nat := 0xa000300000000
def roots_m13 : List Nat := [0xa000a00000000,0xc000c00000000,0xf000000000000]
namespace S_m13
def pairsG : List (Nat × Nat) := [(34,32),(35,33),(35,51),(48,32),(48,49),(50,51),(34,33),(34,51),(35,32),(35,49),(48,33),(48,51),(50,32),(50,49),(34,49),(50,33)]
def mpG : Nat := 0xffff
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def WT : Nat → Nat
  | 0 => 0xf000000000000000c000c00000000000a000a00000000
  | _ => 0
def WP1 : Nat → Nat
  | 0 => 0xbc38000000000000f3e70000000000000306
  | _ => 0
def WP2 : Nat → Nat
  | 0 => 0x6ab400000000000008a4000000000000eef6
  | _ => 0
def stateB : Nat → Nat → Nat
  | 3, 0 => 0x2004003
  | _, _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x55805f76
  | _, _ => 0
def auxOK : Bool := mkAuxOK dom_m13 goal_m13 roots_m13 pairsG mpG WT WP1 WP2 stateB HT NN 3 32 64 34 1 0 2 2 noCut
def Z (s : Nat) := mkZ dom_m13 goal_m13 pairsG mpG WT WP1 WP2 stateB HT NN 3 32 64 34 1 0 noCut s
def okAll : Bool := auxOK && span (fun s => span (Z s) (NN s) 0) 4 0
theorem noCircuit (hAll : okAll = true) : Lower dom_m13 roots_m13 goal_m13 4 :=
  lower_from_mk (by decide) (by decide) (by decide) (bAndL (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 4 0) hAll) (span_all_ok (bAndR (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 4 0) hAll)) noCut_sound
end S_m13
def dom_m14 : Nat := 0xf0000000f000000
def goal_m14 : Nat := 0xa00000003000000
def roots_m14 : List Nat := [0xa0000000a000000,0xc0000000c000000,0xf00000000000000]
namespace S_m14
def pairsG : List (Nat × Nat) := [(26,24),(27,25),(27,59),(56,24),(56,57),(58,59),(26,25),(26,59),(27,24),(27,57),(56,25),(56,59),(58,24),(58,57),(26,57),(58,25)]
def mpG : Nat := 0xffff
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def WT : Nat → Nat
  | 0 => 0xf000000000000000c0000000c0000000a0000000a000000
  | _ => 0
def WP1 : Nat → Nat
  | 0 => 0xbc38000000000000f3e70000000000000306
  | _ => 0
def WP2 : Nat → Nat
  | 0 => 0x6ab400000000000008a4000000000000eef6
  | _ => 0
def stateB : Nat → Nat → Nat
  | 3, 0 => 0x2004003
  | _, _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb92b2391
  | _, _ => 0
def auxOK : Bool := mkAuxOK dom_m14 goal_m14 roots_m14 pairsG mpG WT WP1 WP2 stateB HT NN 3 32 64 34 1 0 2 2 noCut
def Z (s : Nat) := mkZ dom_m14 goal_m14 pairsG mpG WT WP1 WP2 stateB HT NN 3 32 64 34 1 0 noCut s
def okAll : Bool := auxOK && span (fun s => span (Z s) (NN s) 0) 4 0
theorem noCircuit (hAll : okAll = true) : Lower dom_m14 roots_m14 goal_m14 4 :=
  lower_from_mk (by decide) (by decide) (by decide) (bAndL (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 4 0) hAll) (span_all_ok (bAndR (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 4 0) hAll)) noCut_sound
end S_m14
def dom_m15 : Nat := 0xff000000
def goal_m15 : Nat := 0xa3000000
def roots_m15 : List Nat := [0xaa000000,0xcc000000,0xf0000000]
namespace S_m15
def pairsG : List (Nat × Nat) := [(26,24),(27,25),(27,31),(28,24),(28,29),(30,31),(26,25),(26,31),(27,24),(27,29),(28,25),(28,31),(30,24),(30,29),(26,29),(30,25)]
def mpG : Nat := 0xffff
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def WT : Nat → Nat
  | 0 => 0xf000000000000000cc00000000000000aa000000
  | _ => 0
def WP1 : Nat → Nat
  | 0 => 0xbc38000000000000f3e70000000000000306
  | _ => 0
def WP2 : Nat → Nat
  | 0 => 0x6ab400000000000008a4000000000000eef6
  | _ => 0
def stateB : Nat → Nat → Nat
  | 3, 0 => 0x2004003
  | _, _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xac72701c
  | _, _ => 0
def auxOK : Bool := mkAuxOK dom_m15 goal_m15 roots_m15 pairsG mpG WT WP1 WP2 stateB HT NN 3 32 64 34 1 0 2 2 noCut
def Z (s : Nat) := mkZ dom_m15 goal_m15 pairsG mpG WT WP1 WP2 stateB HT NN 3 32 64 34 1 0 noCut s
def okAll : Bool := auxOK && span (fun s => span (Z s) (NN s) 0) 4 0
theorem noCircuit (hAll : okAll = true) : Lower dom_m15 roots_m15 goal_m15 4 :=
  lower_from_mk (by decide) (by decide) (by decide) (bAndL (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 4 0) hAll) (span_all_ok (bAndR (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 4 0) hAll)) noCut_sound
end S_m15
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem base23_ok_all : S_m0.okAll && S_m1.okAll && S_m2.okAll && S_m3.okAll && S_m4.okAll && S_m5.okAll && S_m6.okAll && S_m7.okAll && S_m8.okAll && S_m9.okAll && S_m10.okAll && S_m11.okAll && S_m12.okAll && S_m13.okAll && S_m14.okAll && S_m15.okAll = true := by decide +kernel
theorem low_m0 : Lower dom_m0 roots_m0 goal_m0 4 := S_m0.noCircuit (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL base23_ok_all)))))))))))))))
theorem low_m1 : Lower dom_m1 roots_m1 goal_m1 4 := S_m1.noCircuit (bAndR (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL base23_ok_all)))))))))))))))
theorem low_m2 : Lower dom_m2 roots_m2 goal_m2 4 := S_m2.noCircuit (bAndR (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL base23_ok_all))))))))))))))
theorem low_m3 : Lower dom_m3 roots_m3 goal_m3 4 := S_m3.noCircuit (bAndR (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL base23_ok_all)))))))))))))
theorem low_m4 : Lower dom_m4 roots_m4 goal_m4 4 := S_m4.noCircuit (bAndR (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL base23_ok_all))))))))))))
theorem low_m5 : Lower dom_m5 roots_m5 goal_m5 4 := S_m5.noCircuit (bAndR (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL base23_ok_all)))))))))))
theorem low_m6 : Lower dom_m6 roots_m6 goal_m6 4 := S_m6.noCircuit (bAndR (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL base23_ok_all))))))))))
theorem low_m7 : Lower dom_m7 roots_m7 goal_m7 5 := S_m7.noCircuit (bAndR (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL base23_ok_all)))))))))
theorem low_m8 : Lower dom_m8 roots_m8 goal_m8 4 := S_m8.noCircuit (bAndR (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL base23_ok_all))))))))
theorem low_m9 : Lower dom_m9 roots_m9 goal_m9 6 := S_m9.noCircuit (bAndR (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL base23_ok_all)))))))
theorem low_m10 : Lower dom_m10 roots_m10 goal_m10 4 := S_m10.noCircuit (bAndR (bAndL (bAndL (bAndL (bAndL (bAndL base23_ok_all))))))
theorem low_m11 : Lower dom_m11 roots_m11 goal_m11 4 := S_m11.noCircuit (bAndR (bAndL (bAndL (bAndL (bAndL base23_ok_all)))))
theorem low_m12 : Lower dom_m12 roots_m12 goal_m12 4 := S_m12.noCircuit (bAndR (bAndL (bAndL (bAndL base23_ok_all))))
theorem low_m13 : Lower dom_m13 roots_m13 goal_m13 4 := S_m13.noCircuit (bAndR (bAndL (bAndL base23_ok_all)))
theorem low_m14 : Lower dom_m14 roots_m14 goal_m14 4 := S_m14.noCircuit (bAndR (bAndL base23_ok_all))
theorem low_m15 : Lower dom_m15 roots_m15 goal_m15 4 := S_m15.noCircuit (bAndR base23_ok_all)
def dom_m16 : Nat := 0x55000000550000
def goal_m16 : Nat := 0x40000000410000
def roots_m16 : List Nat := [0x44000000440000,0x50000000500000,0x55000000000000]
theorem low_m16 : Lower dom_m16 roots_m16 goal_m16 5 :=
  lower_slice (dSub := dom_m2) (TSub := goal_m2) (rootsSub := roots_m2) (L := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [(0x55000000000000,48,16)] (by decide) (by decide) low_m2
def dom_m17 : Nat := 0x55005500000000
def goal_m17 : Nat := 0x40004100000000
def roots_m17 : List Nat := [0x44004400000000,0x50005000000000,0x55000000000000]
theorem low_m17 : Lower dom_m17 roots_m17 goal_m17 5 :=
  lower_slice (dSub := dom_m1) (TSub := goal_m1) (rootsSub := roots_m1) (L := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [(0x55000000000000,48,32)] (by decide) (by decide) low_m1
def dom_m18 : Nat := 0x5555
def goal_m18 : Nat := 0x4541
def roots_m18 : List Nat := [0x4444,0x5050,0x5500]
theorem low_m18 : Lower dom_m18 roots_m18 goal_m18 5 :=
  lower_slice (dSub := dom_m0) (TSub := goal_m0) (rootsSub := roots_m0) (L := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [(0x5500,10,2)] (by decide) (by decide) low_m0
def dom_m19 : Nat := 0x555500000000
def goal_m19 : Nat := 0x454100000000
def roots_m19 : List Nat := [0x444400000000,0x505000000000,0x550000000000]
theorem low_m19 : Lower dom_m19 roots_m19 goal_m19 5 :=
  lower_slice (dSub := dom_m1) (TSub := goal_m1) (rootsSub := roots_m1) (L := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [(0x550000000000,42,34)] (by decide) (by decide) low_m1
def dom_m20 : Nat := 0xff00000000
def goal_m20 : Nat := 0xe300000000
def roots_m20 : List Nat := [0xaa00000000,0xcc00000000,0xf000000000]
theorem low_m20 : Lower dom_m20 roots_m20 goal_m20 5 :=
  lower_slice (dSub := dom_m1) (TSub := goal_m1) (rootsSub := roots_m1) (L := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [(0xaa00000000,37,36)] (by decide) (by decide) low_m1
def dom_m21 : Nat := 0xff0000
def goal_m21 : Nat := 0xe30000
def roots_m21 : List Nat := [0xaa0000,0xcc0000,0xf00000]
theorem low_m21 : Lower dom_m21 roots_m21 goal_m21 5 :=
  lower_slice (dSub := dom_m2) (TSub := goal_m2) (rootsSub := roots_m2) (L := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [(0xaa0000,21,20)] (by decide) (by decide) low_m2
def dom_m22 : Nat := 0x5500550055005500
def goal_m22 : Nat := 0x450001004500
def roots_m22 : List Nat := [0x4400440044004400,0x5000500050005000,0x5500000055000000,0x5500550000000000]
theorem low_m22 : Lower dom_m22 roots_m22 goal_m22 6 :=
  lower_slice (dSub := dom_m7) (TSub := goal_m7) (rootsSub := roots_m7) (L := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [(0x5500550000000000,56,24)] (by decide) (by decide) low_m7
def dom_m23 : Nat := 0x5555000055550000
def goal_m23 : Nat := 0x40000001410000
def roots_m23 : List Nat := [0x4444000044440000,0x5050000050500000,0x5500000055000000,0x5555000000000000]
theorem low_m23 : Lower dom_m23 roots_m23 goal_m23 7 :=
  lower_slice (dSub := dom_m9) (TSub := goal_m9) (rootsSub := roots_m9) (L := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [(0x5555000000000000,48,16)] (by decide) (by decide) low_m9
def dom_m24 : Nat := 0x8888888888888888
def goal_m24 : Nat := 0x8888888080808880
def roots_m24 : List Nat := [0x8080808080808080,0x8800880088008800,0x8888000088880000,0x8888888800000000]
theorem low_m24 : Lower dom_m24 roots_m24 goal_m24 5 :=
  lower_slice (dSub := dom_m10) (TSub := goal_m10) (rootsSub := roots_m10) (L := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [(0x8080808080808080,7,3)] (by decide) (by decide) low_m10
def dom_m25 : Nat := 0xc0c0c0c0c0c0c0c
def goal_m25 : Nat := 0x8080c0000000c00
def roots_m25 : List Nat := [0x808080808080808,0xc000c000c000c00,0xc0c00000c0c0000,0xc0c0c0c00000000]
theorem low_m25 : Lower dom_m25 roots_m25 goal_m25 5 :=
  lower_slice (dSub := dom_m10) (TSub := goal_m10) (rootsSub := roots_m10) (L := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [(0x808080808080808,50,51)] (by decide) (by decide) low_m10
def dom_m26 : Nat := 0xf000f000f000f
def goal_m26 : Nat := 0xa000300030003
def roots_m26 : List Nat := [0xa000a000a000a,0xc000c000c000c,0xf0000000f0000,0xf000f00000000]
theorem low_m26 : Lower dom_m26 roots_m26 goal_m26 5 :=
  lower_slice (dSub := dom_m12) (TSub := goal_m12) (rootsSub := roots_m12) (L := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [(0xf0000000f0000,32,48)] (by decide) (by decide) low_m12
def dom_m27 : Nat := 0xf000f000f000f00
def goal_m27 : Nat := 0xa000f0003000f00
def roots_m27 : List Nat := [0xa000a000a000a00,0xc000c000c000c00,0xf0000000f000000,0xf000f0000000000]
theorem low_m27 : Lower dom_m27 roots_m27 goal_m27 5 :=
  lower_slice (dSub := dom_m14) (TSub := goal_m14) (rootsSub := roots_m14) (L := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [(0xf0000000f000000,10,26)] (by decide) (by decide) low_m14
def dom_m28 : Nat := 0xff000000ff000000
def goal_m28 : Nat := 0xaa000000a3000000
def roots_m28 : List Nat := [0xaa000000aa000000,0xcc000000cc000000,0xf0000000f0000000,0xff00000000000000]
theorem low_m28 : Lower dom_m28 roots_m28 goal_m28 5 :=
  lower_slice (dSub := dom_m14) (TSub := goal_m14) (rootsSub := roots_m14) (L := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [(0xf0000000f0000000,28,24)] (by decide) (by decide) low_m14
def dom_m29 : Nat := 0xff00ff0000000000
def goal_m29 : Nat := 0xaa00ef0000000000
def roots_m29 : List Nat := [0xaa00aa0000000000,0xcc00cc0000000000,0xf000f00000000000,0xff00000000000000]
theorem low_m29 : Lower dom_m29 roots_m29 goal_m29 5 :=
  lower_slice (dSub := dom_m8) (TSub := goal_m8) (rootsSub := roots_m8) (L := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [(0xaa00aa0000000000,45,44)] (by decide) (by decide) low_m8
def dom_m30 : Nat := 0xffff
def goal_m30 : Nat := 0xefe3
def roots_m30 : List Nat := [0xaaaa,0xcccc,0xf0f0,0xff00]
theorem low_m30 : Lower dom_m30 roots_m30 goal_m30 6 :=
  lower_slice (dSub := dom_m18) (TSub := goal_m18) (rootsSub := roots_m18) (L := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [(0xaaaa,5,4)] (by decide) (by decide) low_m18
def dom_m31 : Nat := 0xffff00000000
def goal_m31 : Nat := 0xefe300000000
def roots_m31 : List Nat := [0xaaaa00000000,0xcccc00000000,0xf0f000000000,0xff0000000000]
theorem low_m31 : Lower dom_m31 roots_m31 goal_m31 6 :=
  lower_slice (dSub := dom_m19) (TSub := goal_m19) (rootsSub := roots_m19) (L := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [(0xaaaa00000000,37,36)] (by decide) (by decide) low_m19
def dom_m32 : Nat := 0xffff0000
def goal_m32 : Nat := 0xa3e30000
def roots_m32 : List Nat := [0xaaaa0000,0xcccc0000,0xf0f00000,0xff000000]
theorem low_m32 : Lower dom_m32 roots_m32 goal_m32 7 :=
  lower_slice (dSub := dom_m9) (TSub := goal_m9) (rootsSub := roots_m9) (L := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [(0xaaaa0000,21,20)] (by decide) (by decide) low_m9
def dom_L0 : Nat := 0x1000005050505
def goal_L0 : Nat := 0x1010501
def roots_L0 : List Nat := [0x4040404,0x5000500,0x1000005050000,0x1000000000000]
theorem low_L0 : Lower dom_L0 roots_L0 goal_L0 5 :=
  lower_slice (dSub := dom_m5) (TSub := goal_m5) (rootsSub := roots_m5) (L := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [(0x1000000000000,48,16)] (by decide) (by decide) low_m5
def dom_m33 : Nat := 0x505050505050505
def goal_m33 : Nat := 0x50101010501
def roots_m33 : List Nat := [0x404040404040404,0x500050005000500,0x505000005050000,0x505050500000000]
namespace S_m33
def pairsG : List (Nat × Nat) := [(2,0),(2,10),(18,16),(26,10),(26,24),(34,32),(34,42),(48,16),(48,32),(56,24),(56,40),(58,42),(2,8),(2,16),(2,32),(2,42),(18,0),(18,10),(18,24),(26,8),(26,16),(26,42),(34,0),(34,10),(34,40),(48,0),(48,24),(48,40),(50,16),(50,32),(50,42),(56,8),(56,16),(56,32),(56,42),(58,10),(58,24),(58,40),(2,24),(2,40),(18,8),(18,32),(18,42),(26,0),(26,40),(34,8),(34,16),(48,8),(48,42),(50,0),(50,10),(50,24),(50,40),(56,0),(56,10),(58,8),(58,16),(58,32),(18,40),(26,32),(34,24),(48,10),(50,8),(58,0)]
def mpG : Nat := 0xffffffffffffffff
def NN : Nat → Nat
  | 3 => 1
  | 4 => 7
  | 5 => 1
  | _ => 0
def WT : Nat → Nat
  | 0 => 0x50505000505050005050505040404040400040004000400000000000505050500000505000005050005000500050005050505050000000005050000050500000101010101010101050500000404000005000500050005000404040404040404
  | _ => 0
def WP1 : Nat → Nat
  | 0 => 0xefff9f3ffe3f0f9cffffffffffffffff8b801838003808180c001fc0003ff01f100060c001c0f063741fe7c07fc7f1e7f3ffe03fffc00fe0efff9f3ffe3f0f9c206180078e000780efff9f3ffe3f0f9c8be0183f80380e18df9e7ff871fff87f
  | _ => 0
def WP2 : Nat → Nat
  | 0 => 0x75ddf5fdddbebede2e5516ae69a2cd6a2045040c40a2884af1eee95996df329feef7bfaeebebdd6b8b224a03325161a50e1116a66920cd601108405114142294dfbafbf3bf5d77b5000000000000000074ddb5fccdae9e5a2045040c40a2884a
  | _ => 0
def stateB : Nat → Nat → Nat
  | 3, 0 => 0x2004003
  | 4, 0 => 0x140400006401401000074010010000840140400009402804004004014040040340140b010004
  | 5, 0 => 0x1404004004
  | _, _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd0cffe53
  | 4, 0 => 0xde96bb7bc7ed5920b264b8f5a182f8c97d5e22cc5500707b1eb19532
  | 5, 0 => 0xc17c1fec
  | _, _ => 0
def cutHitH (s _ : Nat) (ws : List Nat) : Bool := checkCutK dom_L0 roots_L0 5 s ws 0 0
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_m33 (goal_m33 &&& dom_m33) u ys := by
  unfold cutHitH at h; exact checkCutK_sound (by decide) low_L0 h
def auxOK : Bool := mkAuxOK dom_m33 goal_m33 roots_m33 pairsG mpG WT WP1 WP2 stateB HT NN 12 32 64 44 3 0 3 3 cutHitH
def Z (s : Nat) := mkZ dom_m33 goal_m33 pairsG mpG WT WP1 WP2 stateB HT NN 12 32 64 44 3 0 cutHitH s
def okAll : Bool := auxOK && span (fun s => span (Z s) (NN s) 0) 6 0
theorem noCircuit (hAll : okAll = true) : Lower dom_m33 roots_m33 goal_m33 6 :=
  lower_from_mk (by decide) (by decide) (by decide) (bAndL (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 6 0) hAll) (span_all_ok (bAndR (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 6 0) hAll)) cutHitH_sound
end S_m33
def dom_L1 : Nat := 0x80808080808080a
def goal_L1 : Nat := 0x808080000000802
def roots_L1 : List Nat := [0x808080808080808,0x800080008000800,0x808000008080000,0x808080800000000]
theorem low_L1 : Lower dom_L1 roots_L1 goal_L1 5 :=
  lower_slice (dSub := dom_m10) (TSub := goal_m10) (rootsSub := roots_m10) (L := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [(0x808080808080808,1,3)] (by decide) (by decide) low_m10
def dom_m34 : Nat := 0xa0a0a0a0a0a0a0a
def goal_m34 : Nat := 0xa0a0a0202020a02
def roots_m34 : List Nat := [0x808080808080808,0xa000a000a000a00,0xa0a00000a0a0000,0xa0a0a0a00000000]
namespace S_m34
def pairsG : List (Nat × Nat) := [(3,1),(3,11),(19,17),(19,51),(27,11),(27,25),(27,59),(35,33),(35,43),(35,51),(3,9),(3,17),(3,33),(3,43),(3,51),(19,1),(19,11),(19,25),(19,49),(19,59),(27,9),(27,17),(27,43),(27,51),(27,57),(35,1),(35,11),(35,41),(35,49),(35,59),(3,25),(3,41),(3,49),(3,59),(19,9),(19,33),(19,43),(19,57),(27,1),(27,41),(27,49),(35,9),(35,17),(35,57),(3,57),(19,41),(27,33),(35,25)]
def mpG : Nat := 0xffffffffffff
def NN : Nat → Nat
  | 4 => 6
  | 5 => 1
  | _ => 0
def WT : Nat → Nat
  | 0 => 0xa0a0000000000000a0a0a000a0a0a00000000000a0a0a0a00000a0a00000a0a0808080808080808000a000a000a000a0a0a0a0a000000000a0a00000a0a00000a000a000a000a000202020202020202
  | _ => 0
def WP1 : Nat → Nat
  | 0 => 0x61fc01ff807c000071ffc1fffc7f00009e03fe007f830000ffffffffffff0000be3ffe0fff8f00008e003e000380000061fc01ff807c000041c001f000700000000000000000
  | _ => 0
def WP2 : Nat → Nat
  | 0 => 0x1923318c42480000bfb7fdff6f7e0000864446338c37000062dc8e51b5930000001224c9635a0000454912a4da8d000079bbb9cc73c800009d2371ae4a6c0000bab6ed5b25720000ffeddb369ca5
  | _ => 0
def stateB : Nat → Nat → Nat
  | 4, 0 => 0x80101407400c020140440080900405400c0200400400c0101406400c08008054
  | 5, 0 => 0xc02004054
  | _, _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc6819943bcb1ec1aa9d531117211f65061d08f0b054d0279
  | 5, 0 => 0xa56a5817
  | _, _ => 0
def cutHitH (s _ : Nat) (ws : List Nat) : Bool := checkCutK dom_L1 roots_L1 5 s ws 0 0
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_m34 (goal_m34 &&& dom_m34) u ys := by
  unfold cutHitH at h; exact checkCutK_sound (by decide) low_L1 h
def auxOK : Bool := mkAuxOK dom_m34 goal_m34 roots_m34 pairsG mpG WT WP1 WP2 stateB HT NN 10 32 64 44 3 0 3 3 cutHitH
def Z (s : Nat) := mkZ dom_m34 goal_m34 pairsG mpG WT WP1 WP2 stateB HT NN 10 32 64 44 3 0 cutHitH s
def okAll : Bool := auxOK && span (fun s => span (Z s) (NN s) 0) 6 0
theorem noCircuit (hAll : okAll = true) : Lower dom_m34 roots_m34 goal_m34 6 :=
  lower_from_mk (by decide) (by decide) (by decide) (bAndL (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 6 0) hAll) (span_all_ok (bAndR (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 6 0) hAll)) cutHitH_sound
end S_m34
def dom_m35 : Nat := 0xcccc0000cccc0000
def goal_m35 : Nat := 0x88c8000080c00000
def roots_m35 : List Nat := [0x8888000088880000,0xc0c00000c0c00000,0xcc000000cc000000,0xcccc000000000000]
namespace S_m35
def pairsG : List (Nat × Nat) := [(18,22),(19,23),(19,51),(27,31),(27,59),(30,22),(30,31),(50,51),(50,54),(58,59),(62,54),(62,63),(18,23),(18,51),(18,54),(19,22),(19,31),(19,55),(19,59),(26,22),(26,31),(26,59),(27,23),(27,51),(27,63),(30,23),(30,54),(30,63),(50,22),(50,55),(50,59),(58,51),(58,54),(58,63),(62,22),(62,31),(62,55),(62,59),(18,31),(18,55),(18,59),(19,54),(19,63),(26,23),(26,51),(26,54),(26,63),(27,22),(27,55),(30,55),(30,59),(50,23),(50,63),(58,22),(58,31),(58,55),(62,23),(62,51),(18,63),(26,55),(27,54),(30,51),(50,31),(58,23)]
def mpG : Nat := 0xffffffffffffffff
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def WT : Nat → Nat
  | 0 => 0xcc000000cc000000cccc000000000000c0c00000c0c00000888800008888000000cc000000cc0000
  | _ => 0
def WP1 : Nat → Nat
  | 0 => 0xbbe7f83f8ff80e78c3f8003ff0000f802306003c0e000c601001860001c7801e441807c07007f187
  | _ => 0
def WP2 : Nat → Nat
  | 0 => 0x4454456a49350a583e9777b3eda66f94ddfbeedf3f5bdd6befdf5dfaebf73adebbabba95b6caf5a7
  | _ => 0
def stateB : Nat → Nat → Nat
  | 3, 0 => 0xc02004004
  | 4, 0 => 0xc04008014
  | _, _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x2579e881
  | 4, 0 => 0x22718653
  | _, _ => 0
def auxOK : Bool := mkAuxOK dom_m35 goal_m35 roots_m35 pairsG mpG WT WP1 WP2 stateB HT NN 5 32 64 44 1 0 3 2 noCut
def Z (s : Nat) := mkZ dom_m35 goal_m35 pairsG mpG WT WP1 WP2 stateB HT NN 5 32 64 44 1 0 noCut s
def okAll : Bool := auxOK && span (fun s => span (Z s) (NN s) 0) 5 0
theorem noCircuit (hAll : okAll = true) : Lower dom_m35 roots_m35 goal_m35 5 :=
  lower_from_mk (by decide) (by decide) (by decide) (bAndL (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 5 0) hAll) (span_all_ok (bAndR (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 5 0) hAll)) noCut_sound
end S_m35
def dom_L2 : Nat := 0xc4444444
def goal_L2 : Nat := 0x80404440
def roots_L2 : List Nat := [0x80000000,0xc0404040,0xc4004400,0xc4440000]
theorem low_L2 : Lower dom_L2 roots_L2 goal_L2 5 :=
  lower_slice (dSub := dom_m3) (TSub := goal_m3) (rootsSub := roots_m3) (L := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [(0x80000000,31,30)] (by decide) (by decide) low_m3
def dom_m36 : Nat := 0xcccccccc
def goal_m36 : Nat := 0x80c0ccc0
def roots_m36 : List Nat := [0x88888888,0xc0c0c0c0,0xcc00cc00,0xcccc0000]
namespace S_m36
def pairsG : List (Nat × Nat) := [(2,6),(2,10),(3,7),(3,11),(18,22),(19,23),(26,10),(27,11),(27,31),(30,14),(30,22),(30,31),(2,7),(2,11),(2,14),(2,22),(3,6),(3,10),(3,15),(3,23),(18,6),(18,10),(18,23),(19,7),(19,11),(19,22),(19,31),(26,11),(26,14),(26,22),(26,31),(27,10),(27,15),(27,23),(30,6),(30,10),(30,15),(30,23),(2,15),(2,23),(3,14),(3,22),(3,31),(18,7),(18,11),(18,14),(18,31),(19,6),(19,10),(19,15),(26,6),(26,15),(26,23),(27,7),(27,14),(27,22),(30,7),(30,11),(2,31),(18,15),(19,14),(26,7),(27,6)]
def mpG : Nat := 0x7fffffffffffffff
def NN : Nat → Nat
  | 3 => 1
  | 4 => 5
  | 5 => 1
  | _ => 0
def WT : Nat → Nat
  | 0 => 0xcc000000000000000000cccc0000000000cc00cc000000000c0c0c0c00000000cccc0000000000004444444400000000cc00cc0000000000c0c0c0c000000000888888880000000000cccccc
  | _ => 0
def WP1 : Nat → Nat
  | 0 => 0x63fc003ff8000fc0040007c0000ff00f1c03ffc007fff03f7cffffc3fffff1ff7bfff83ffff00ff02f1c78fc7870fe5363fc003ff8000fc00300003c00000e0050e38703878f01ac1c03ffc007fff03f
  | _ => 0
def WP2 : Nat → Nat
  | 0 => 0x4004400440009007b6fb95d99b772cf61b48aa622d9943502011008892220ca049046a266488d3050c5a30cb233c6531e4b7559dd266bca7dfeeff776dddf352f3a5cf34dcc39ac7bffbbffbbfff6ff
  | _ => 0
def stateB : Nat → Nat → Nat
  | 3, 0 => 0xc02004004
  | 4, 0 => 0x14020040740140300804400c0200408400c0900801401403004064
  | 5, 0 => 0x1403008014
  | _, _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe7da82d5
  | 4, 0 => 0xe71845daafc7b93f9b5b0510884f85590ee1e4e3
  | 5, 0 => 0x1a77ad9b
  | _, _ => 0
def cutHitH (s _ : Nat) (ws : List Nat) : Bool := checkCutK dom_L2 roots_L2 5 s ws 0 0
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_m36 (goal_m36 &&& dom_m36) u ys := by
  unfold cutHitH at h; exact checkCutK_sound (by decide) low_L2 h
def auxOK : Bool := mkAuxOK dom_m36 goal_m36 roots_m36 pairsG mpG WT WP1 WP2 stateB HT NN 10 32 64 44 3 0 3 3 cutHitH
def Z (s : Nat) := mkZ dom_m36 goal_m36 pairsG mpG WT WP1 WP2 stateB HT NN 10 32 64 44 3 0 cutHitH s
def okAll : Bool := auxOK && span (fun s => span (Z s) (NN s) 0) 6 0
theorem noCircuit (hAll : okAll = true) : Lower dom_m36 roots_m36 goal_m36 6 :=
  lower_from_mk (by decide) (by decide) (by decide) (bAndL (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 6 0) hAll) (span_all_ok (bAndR (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 6 0) hAll)) cutHitH_sound
end S_m36
def dom_L3 : Nat := 0x444c444400000000
def goal_L3 : Nat := 0x48444000000000
def roots_L3 : List Nat := [0x8000000000000,0x4040404000000000,0x4400440000000000,0x444c000000000000]
theorem low_L3 : Lower dom_L3 roots_L3 goal_L3 5 :=
  lower_slice (dSub := dom_m4) (TSub := goal_m4) (rootsSub := roots_m4) (L := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [(0x8000000000000,51,50)] (by decide) (by decide) low_m4
def dom_m37 : Nat := 0xcccccccc00000000
def goal_m37 : Nat := 0x88c8ccc000000000
def roots_m37 : List Nat := [0x8888888800000000,0xc0c0c0c000000000,0xcc00cc0000000000,0xcccc000000000000]
namespace S_m37
def pairsG : List (Nat × Nat) := [(34,38),(34,42),(35,39),(35,43),(35,51),(50,51),(50,54),(58,42),(58,59),(62,46),(62,54),(62,63),(34,39),(34,43),(34,46),(34,51),(34,54),(35,38),(35,42),(35,47),(35,55),(35,59),(50,38),(50,42),(50,55),(50,59),(58,43),(58,46),(58,51),(58,54),(58,63),(62,38),(62,42),(62,47),(62,55),(62,59),(34,47),(34,55),(34,59),(35,46),(35,54),(35,63),(50,39),(50,43),(50,46),(50,63),(58,38),(58,47),(58,55),(62,39),(62,43),(62,51),(34,63),(50,47),(58,39)]
def mpG : Nat := 0x7fffffffffffff
def NN : Nat → Nat
  | 4 => 5
  | 5 => 1
  | _ => 0
def WT : Nat → Nat
  | 0 => 0xccc0ccc0000000000000cccc0000000000cc00cc0000000088888888000000000c0c0c0c00000000cccc000000000000cc00cc0000000000c0c0c0c0000000004444444400000000
  | _ => 0
def WP1 : Nat → Nat
  | 0 => 0x4fc00ffc000f80001003f0003ff01f00303ff003fff07f00000380003e001c0071fff07ffff1ff006ffc0fffc00fe0004fc00ffc000f80000e000f80000e00007ffc7fffc1ffe3
  | _ => 0
def WP2 : Nat → Nat
  | 0 => 0x77ffffefff7fcf0066dc938cce728f004b4524b1539475007fae7e5738b93c000c084916a4a1ba0019236c73318d700034badb4eac6b8a0073f7b6e95b5e4500005181a8c746c3
  | _ => 0
def stateB : Nat → Nat → Nat
  | 4, 0 => 0xc010140640080101407400c0200400400c0800805400c02014044
  | 5, 0 => 0xc02004054
  | _, _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf5f34a61e76d69eca8c7c5d68d2136535a117a7f
  | 5, 0 => 0x17ca383d
  | _, _ => 0
def cutHitH (s _ : Nat) (ws : List Nat) : Bool := checkCutK dom_L3 roots_L3 5 s ws 0 0
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_m37 (goal_m37 &&& dom_m37) u ys := by
  unfold cutHitH at h; exact checkCutK_sound (by decide) low_L3 h
def auxOK : Bool := mkAuxOK dom_m37 goal_m37 roots_m37 pairsG mpG WT WP1 WP2 stateB HT NN 9 32 64 44 3 0 3 3 cutHitH
def Z (s : Nat) := mkZ dom_m37 goal_m37 pairsG mpG WT WP1 WP2 stateB HT NN 9 32 64 44 3 0 cutHitH s
def okAll : Bool := auxOK && span (fun s => span (Z s) (NN s) 0) 6 0
theorem noCircuit (hAll : okAll = true) : Lower dom_m37 roots_m37 goal_m37 6 :=
  lower_from_mk (by decide) (by decide) (by decide) (bAndL (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 6 0) hAll) (span_all_ok (bAndR (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 6 0) hAll)) cutHitH_sound
end S_m37
def dom_L4 : Nat := 0x507050500000000
def goal_L4 : Nat := 0x2050100000000
def roots_L4 : List Nat := [0x2000000000000,0x404040400000000,0x500050000000000,0x507000000000000]
theorem low_L4 : Lower dom_L4 roots_L4 goal_L4 5 :=
  lower_slice (dSub := dom_m6) (TSub := goal_m6) (rootsSub := roots_m6) (L := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [(0x2000000000000,49,48)] (by decide) (by decide) low_m6
def dom_m38 : Nat := 0xf0f0f0f00000000
def goal_m38 : Nat := 0xa0a0f0300000000
def roots_m38 : List Nat := [0xa0a0a0a00000000,0xc0c0c0c00000000,0xf000f0000000000,0xf0f000000000000]
namespace S_m38
def pairsG : List (Nat × Nat) := [(34,32),(34,42),(35,33),(35,43),(35,51),(48,32),(48,49),(50,51),(56,40),(56,57),(58,42),(58,59),(34,33),(34,40),(34,43),(34,51),(35,32),(35,41),(35,42),(35,49),(35,59),(48,33),(48,40),(48,51),(48,57),(50,32),(50,42),(50,49),(50,59),(56,32),(56,41),(56,42),(56,49),(56,59),(58,40),(58,43),(58,51),(58,57),(34,41),(34,49),(34,59),(35,40),(35,57),(48,41),(48,42),(48,59),(50,33),(50,40),(50,43),(50,57),(56,33),(56,43),(56,51),(58,32),(58,41),(58,49),(34,57),(48,43),(50,41),(58,33)]
def mpG : Nat := 0xfffffffffffffff
def NN : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 1
  | _ => 0
def WT : Nat → Nat
  | 0 => 0xf0f0f000000000000000f0f00000000000f000f000000000f000f00000000000c0c0c0c0000000005050505000000000f0f0000000000000a0a0a0a00000000000c000c00000000
  | _ => 0
def WP1 : Nat → Nat
  | 0 => 0xefff83fffe00fe0010007c0001ff01f0703ffc01ffff0ff08fc003fe0000f000de3c7fc1e1ffc9f0ffff9ffffe0ffe30efff83fffe00fe000000600001f001c0503c7c01e1ff09f
  | _ => 0
def WP2 : Nat → Nat
  | 0 => 0x7dbbfffdddeefda0e6dda4ce667752f08b440912aa990f5074bbf6ed5566f0a0219311a9494cc9a00209204a6452523019225b319988ad00fdf6dfb59badadc0010001000808090
  | _ => 0
def stateB : Nat → Nat → Nat
  | 3, 0 => 0x2004003
  | 4, 0 => 0x805010034008040040640200201001401404004074
  | 5, 0 => 0x805010014
  | _, _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xcd1e1e03
  | 4, 0 => 0x910ed1b85263139051c7e7a32100a210
  | 5, 0 => 0x10ae600a
  | _, _ => 0
def CV1 : Nat → Nat
  | 0 => 0x140010000010001000000000200000a8002000008800200000f4002
  | _ => 0
def checkCutByIdx (s : Nat) (ws : List Nat) (ci p bits : Nat) : Bool :=
  match ci with
  | 0 => false
  | 1 => checkCutK dom_L4 roots_L4 5 s ws p bits
  | 2 => checkCutK dom_m11 roots_m11 4 s ws p bits
  | _ => false
theorem checkCutByIdx_sound {u ys ci p bits} (hc : checkCutByIdx u ys ci p bits = true) : ¬ RunD dom_m38 (goal_m38 &&& dom_m38) u ys := by
  unfold checkCutByIdx at hc; split at hc
  · contradiction
  · exact checkCutK_sound (by decide) low_L4 hc
  · exact checkCutK_sound (by decide) low_m11 hc
  · contradiction
def cutHitH : Nat → Nat → List Nat → Bool := probe01 checkCutByIdx CV1 11
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_m38 (goal_m38 &&& dom_m38) u ys :=
  probe01_sound (fun _ _ _ hc => checkCutByIdx_sound hc) h
def auxOK : Bool := mkAuxOK dom_m38 goal_m38 roots_m38 pairsG mpG WT WP1 WP2 stateB HT NN 9 32 64 44 2 0 3 3 cutHitH
def Z (s : Nat) := mkZ dom_m38 goal_m38 pairsG mpG WT WP1 WP2 stateB HT NN 9 32 64 44 2 0 cutHitH s
def okAll : Bool := auxOK && span (fun s => span (Z s) (NN s) 0) 6 0
theorem noCircuit (hAll : okAll = true) : Lower dom_m38 roots_m38 goal_m38 6 :=
  lower_from_mk (by decide) (by decide) (by decide) (bAndL (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 6 0) hAll) (span_all_ok (bAndR (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 6 0) hAll)) cutHitH_sound
end S_m38
def dom_m39 : Nat := 0xff000000ff0000
def goal_m39 : Nat := 0xea000000e30000
def roots_m39 : List Nat := [0xaa000000aa0000,0xcc000000cc0000,0xf0000000f00000,0xff000000000000]
namespace S_m39
def pairsG : List (Nat × Nat) := [(18,16),(18,22),(19,17),(19,23),(19,51),(20,16),(20,21),(20,22),(48,16),(48,49),(50,51),(50,54),(52,53),(52,54),(18,17),(18,23),(18,51),(18,54),(19,16),(19,21),(19,22),(19,49),(19,55),(20,17),(20,23),(20,53),(20,54),(48,17),(48,51),(48,53),(48,54),(50,16),(50,22),(50,49),(50,55),(52,16),(52,21),(52,22),(52,49),(52,55),(18,21),(18,49),(18,55),(19,53),(19,54),(20,49),(20,55),(48,21),(48,22),(48,55),(50,17),(50,23),(50,53),(52,17),(52,23),(52,51),(18,53),(20,51),(48,23),(50,21)]
def mpG : Nat := 0xfffffffffffffff
def NN : Nat → Nat
  | 4 => 3
  | 5 => 5
  | 6 => 1
  | _ => 0
def WT : Nat → Nat
  | 0 => 0xfc000000fc000000cc000000cc000000000000000f000000ff000000f0000000f0000000f0000000ff00000000000000aa000000aa00000033000000330000000f0000000f0000
  | _ => 0
def WP1 : Nat → Nat
  | 0 => 0xbfc7fff87fffcff091c1f07807fcc1f01001f00007fc01f0effe0ffff803fe002e060f8078030e00cff80fff8003f0000001800007c001c06e3e0f87f8033e00d1f9f07f87fcf1f
  | _ => 0
def WP2 : Nat → Nat
  | 0 => 0xfdbddb5775bbcda06cb54a55553ac9a00240008888441250fdbfff7777bbeda0d5bddb5675ab8ca03927ec676633e100ffeefd63be9d65c0934ab5aaaac536502a4224a98a54735
  | _ => 0
def stateB : Nat → Nat → Nat
  | 4, 0 => 0xc02004004000050100200500001007008064
  | 5, 0 => 0xc0700800400c080100700940301007008015000050100700900000c04008014
  | 6, 0 => 0xc0401c024
  | _, _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfc47d6ee778982367438ebd1
  | 5, 0 => 0x8b22c5f8859575cf631ac15e0664714005f8f997
  | 6, 0 => 0x94d3e8a1
  | _, _ => 0
def CV1 : Nat → Nat
  | 0 => 0xd4001e02a2fc00294001e0002900010000000000440a10000010001c81a1f0002451618d161e4002000000c0030800100000d8003f91610000000000200039800100000ec002fc00304002c80033c0012c00100000140015c1a2
  | _ => 0
def checkCutByIdx (s : Nat) (ws : List Nat) (ci p bits : Nat) : Bool :=
  match ci with
  | 0 => false
  | 1 => checkCutK dom_m16 roots_m16 5 s ws p bits
  | 2 => checkCutK dom_m21 roots_m21 5 s ws p bits
  | 3 => checkCutK dom_m12 roots_m12 4 s ws p bits
  | _ => false
theorem checkCutByIdx_sound {u ys ci p bits} (hc : checkCutByIdx u ys ci p bits = true) : ¬ RunD dom_m39 (goal_m39 &&& dom_m39) u ys := by
  unfold checkCutByIdx at hc; split at hc
  · contradiction
  · exact checkCutK_sound (by decide) low_m16 hc
  · exact checkCutK_sound (by decide) low_m21 hc
  · exact checkCutK_sound (by decide) low_m12 hc
  · contradiction
def cutHitH : Nat → Nat → List Nat → Bool := probe01 checkCutByIdx CV1 37
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_m39 (goal_m39 &&& dom_m39) u ys :=
  probe01_sound (fun _ _ _ hc => checkCutByIdx_sound hc) h
def auxOK : Bool := mkAuxOK dom_m39 goal_m39 roots_m39 pairsG mpG WT WP1 WP2 stateB HT NN 9 32 64 54 3 0 3 4 cutHitH
def Z (s : Nat) := mkZ dom_m39 goal_m39 pairsG mpG WT WP1 WP2 stateB HT NN 9 32 64 54 3 0 cutHitH s
def okAll : Bool := auxOK && span (fun s => span (Z s) (NN s) 0) 7 0
theorem noCircuit (hAll : okAll = true) : Lower dom_m39 roots_m39 goal_m39 7 :=
  lower_from_mk (by decide) (by decide) (by decide) (bAndL (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 7 0) hAll) (span_all_ok (bAndR (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 7 0) hAll)) cutHitH_sound
end S_m39
def dom_m40 : Nat := 0xff00ff00000000
def goal_m40 : Nat := 0xea00e300000000
def roots_m40 : List Nat := [0xaa00aa00000000,0xcc00cc00000000,0xf000f000000000,0xff000000000000]
namespace S_m40
def pairsG : List (Nat × Nat) := [(34,32),(34,38),(35,33),(35,39),(35,51),(36,32),(36,37),(36,38),(48,32),(48,49),(50,51),(50,54),(52,53),(52,54),(34,33),(34,39),(34,51),(34,54),(35,32),(35,37),(35,38),(35,49),(35,55),(36,33),(36,39),(36,53),(36,54),(48,33),(48,51),(48,53),(48,54),(50,32),(50,38),(50,49),(50,55),(52,32),(52,37),(52,38),(52,49),(52,55),(34,37),(34,49),(34,55),(35,53),(35,54),(36,49),(36,55),(48,37),(48,38),(48,55),(50,33),(50,39),(50,53),(52,33),(52,39),(52,51),(34,53),(36,51),(48,39),(50,37)]
def mpG : Nat := 0xfffffffffffffff
def NN : Nat → Nat
  | 4 => 3
  | 5 => 5
  | 6 => 1
  | _ => 0
def WT : Nat → Nat
  | 0 => 0xfc00fc0000000000cc00cc000000000000000f0000000000ff00f00000000000f000f00000000000ff00000000000000aa00aa000000000033003300000000000f000f00000000
  | _ => 0
def WP1 : Nat → Nat
  | 0 => 0xbfc7fff87fffcff091c1f07807fcc1f01001f00007fc01f0effe0ffff803fe002e060f8078030e00cff80fff8003f0000001800007c001c06e3e0f87f8033e00d1f9f07f87fcf1f
  | _ => 0
def WP2 : Nat → Nat
  | 0 => 0xfdbddb5775bbcda06cb54a55553ac9a00240008888441250fdbfff7777bbeda0d5bddb5675ab8ca03927ec676633e100ffeefd63be9d65c0934ab5aaaac536502a4224a98a54735
  | _ => 0
def stateB : Nat → Nat → Nat
  | 4, 0 => 0x1007008064000050100200500000c02004004
  | 5, 0 => 0x30200401c02500c0401c020054000140401c0240000301c0200100000c04008014
  | 6, 0 => 0xc0401c024
  | _, _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x3dd8085a3c8c88c60e8db2d8
  | 5, 0 => 0xf2c94899a4a1c5167a0574a14c069eb34367e0cd
  | 6, 0 => 0x80e0cca8
  | _, _ => 0
def CV1 : Nat → Nat
  | 0 => 0x5c2a20000044003fc002dc0020000000000ec001840014116155161280035800178001241a1300019000300000541a200000e000300000e00031c0a100000dc0010000100000880026516128001000008000170002f000290002
  | _ => 0
def checkCutByIdx (s : Nat) (ws : List Nat) (ci p bits : Nat) : Bool :=
  match ci with
  | 0 => false
  | 1 => checkCutK dom_m17 roots_m17 5 s ws p bits
  | 2 => checkCutK dom_m20 roots_m20 5 s ws p bits
  | 3 => checkCutK dom_m13 roots_m13 4 s ws p bits
  | _ => false
theorem checkCutByIdx_sound {u ys ci p bits} (hc : checkCutByIdx u ys ci p bits = true) : ¬ RunD dom_m40 (goal_m40 &&& dom_m40) u ys := by
  unfold checkCutByIdx at hc; split at hc
  · contradiction
  · exact checkCutK_sound (by decide) low_m17 hc
  · exact checkCutK_sound (by decide) low_m20 hc
  · exact checkCutK_sound (by decide) low_m13 hc
  · contradiction
def cutHitH : Nat → Nat → List Nat → Bool := probe01 checkCutByIdx CV1 37
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_m40 (goal_m40 &&& dom_m40) u ys :=
  probe01_sound (fun _ _ _ hc => checkCutByIdx_sound hc) h
def auxOK : Bool := mkAuxOK dom_m40 goal_m40 roots_m40 pairsG mpG WT WP1 WP2 stateB HT NN 9 32 64 54 3 0 3 4 cutHitH
def Z (s : Nat) := mkZ dom_m40 goal_m40 pairsG mpG WT WP1 WP2 stateB HT NN 9 32 64 54 3 0 cutHitH s
def okAll : Bool := auxOK && span (fun s => span (Z s) (NN s) 0) 7 0
theorem noCircuit (hAll : okAll = true) : Lower dom_m40 roots_m40 goal_m40 7 :=
  lower_from_mk (by decide) (by decide) (by decide) (bAndL (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 7 0) hAll) (span_all_ok (bAndR (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 7 0) hAll)) cutHitH_sound
end S_m40
def dom_m41 : Nat := 0xff00ff00
def goal_m41 : Nat := 0xa300ef00
def roots_m41 : List Nat := [0xaa00aa00,0xcc00cc00,0xf000f000,0xff000000]
namespace S_m41
def pairsG : List (Nat × Nat) := [(12,8),(12,13),(12,14),(26,10),(26,24),(27,11),(27,25),(27,31),(28,24),(28,29),(30,14),(30,31),(12,9),(12,10),(12,15),(12,24),(12,29),(26,8),(26,11),(26,14),(26,25),(26,31),(27,9),(27,10),(27,15),(27,24),(27,29),(28,8),(28,13),(28,14),(28,25),(28,31),(30,10),(30,15),(30,24),(30,29),(12,11),(12,25),(12,31),(26,9),(26,15),(26,29),(27,8),(27,13),(27,14),(28,9),(28,10),(28,15),(30,8),(30,11),(30,13),(30,25),(26,13),(28,11),(30,9)]
def mpG : Nat := 0x7fffffffffffff
def NN : Nat → Nat
  | 4 => 12
  | 5 => 10
  | 6 => 1
  | _ => 0
def WT : Nat → Nat
  | 0 => 0xf000000000000000fc00fc0000000000fc00cc00000000003300ff0000000000fc00000000000000c000c00000000000af00af0000000000cc00cc0000000000cc00000000000000ff00330000000000f000f000000000000000ff0000000000ff00000000000000aa00aa000000000033003300000000000f000f00
  | _ => 0
def WP1 : Nat → Nat
  | 0 => 0x6fe00ff8000f00007fffffffffffff007fff8ffffe0ff80020e070f801f307007fff8ffffe0ff8004f000f00000c0000101f8007fe00f8005f1f8f07fe0cf8005f1f8f07fe0cf8007fffffffffffff006fe07ff801ff07000000700001f007007fff8ffffe0ff800001c0007c000e00020e070f801f30700101f8007fe00f8
  | _ => 0
def WP2 : Nat → Nat
  | 0 => 0x24884210a800036db5bb5ad6eae0022d35ba5ad6eac007fffbf7fdff77f0000024884210a8000009142a1284c84007fefffdff7fbfb0022d153a1ac6cac0000004080200880005d2eecde739bd300149b4ab5294e860077fd9339ce742f0008026cc6318bd0007eabfad5755ae2005d2eac5e539353006b64b54ad6b179
  | _ => 0
def stateB : Nat → Nat → Nat
  | 4, 0 => 0x80080001100001805008014000050200203100002c05020024000030140802500000c080240040000501c02005000014020040440000501c0a00900000c02004004000030340500900002007008004
  | 5, 0 => 0xc0e014080094000140800804400003020020010030140800800500c0503c080094030140801c02500003014020050030140800801500c050200a0094000140801c024
  | 6, 0 => 0xc05020024
  | _, _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe4c8fc76d6e2916fbd03c91ca5e583a993558b228e0d4cda71eaf699562e42a147d69e6537d5e27624d1593a0085b06e
  | 5, 0 => 0xfd0f1699ea113abecbb8da93b028e7f292732ed4899a2cdf3d1e20be30faa32506e64af105cdeeb6
  | 6, 0 => 0xd10118db
  | _, _ => 0
def CV1 : Nat → Nat
  | 0 => 0x6c00200000880012102198002490214c0011400200000940017d021042a1580a100000ec0016800200001e81a1600012c2a1800a11400158861d0001000003c001d8001a4002280010c1a1
  | _ => 0
def checkCutByIdx (s : Nat) (ws : List Nat) (ci p bits : Nat) : Bool :=
  match ci with
  | 0 => false
  | 1 => checkCutK dom_m7 roots_m7 5 s ws p bits
  | 2 => checkCutK dom_m15 roots_m15 4 s ws p bits
  | _ => false
theorem checkCutByIdx_sound {u ys ci p bits} (hc : checkCutByIdx u ys ci p bits = true) : ¬ RunD dom_m41 (goal_m41 &&& dom_m41) u ys := by
  unfold checkCutByIdx at hc; split at hc
  · contradiction
  · exact checkCutK_sound (by decide) low_m7 hc
  · exact checkCutK_sound (by decide) low_m15 hc
  · contradiction
def cutHitH : Nat → Nat → List Nat → Bool := probe01 checkCutByIdx CV1 31
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_m41 (goal_m41 &&& dom_m41) u ys :=
  probe01_sound (fun _ _ _ hc => checkCutByIdx_sound hc) h
def auxOK : Bool := mkAuxOK dom_m41 goal_m41 roots_m41 pairsG mpG WT WP1 WP2 stateB HT NN 16 32 64 54 4 0 3 4 cutHitH
def Z (s : Nat) := mkZ dom_m41 goal_m41 pairsG mpG WT WP1 WP2 stateB HT NN 16 32 64 54 4 0 cutHitH s
def okAll : Bool := auxOK && span (fun s => span (Z s) (NN s) 0) 7 0
theorem noCircuit (hAll : okAll = true) : Lower dom_m41 roots_m41 goal_m41 7 :=
  lower_from_mk (by decide) (by decide) (by decide) (bAndL (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 7 0) hAll) (span_all_ok (bAndR (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 7 0) hAll)) cutHitH_sound
end S_m41
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem m4_small_ok_all : S_m33.okAll && S_m34.okAll && S_m35.okAll && S_m36.okAll && S_m37.okAll && S_m38.okAll && S_m39.okAll && S_m40.okAll && S_m41.okAll = true := by decide +kernel
theorem low_m33 : Lower dom_m33 roots_m33 goal_m33 6 := S_m33.noCircuit (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL m4_small_ok_all))))))))
theorem low_m34 : Lower dom_m34 roots_m34 goal_m34 6 := S_m34.noCircuit (bAndR (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL m4_small_ok_all))))))))
theorem low_m35 : Lower dom_m35 roots_m35 goal_m35 5 := S_m35.noCircuit (bAndR (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL m4_small_ok_all)))))))
theorem low_m36 : Lower dom_m36 roots_m36 goal_m36 6 := S_m36.noCircuit (bAndR (bAndL (bAndL (bAndL (bAndL (bAndL m4_small_ok_all))))))
theorem low_m37 : Lower dom_m37 roots_m37 goal_m37 6 := S_m37.noCircuit (bAndR (bAndL (bAndL (bAndL (bAndL m4_small_ok_all)))))
theorem low_m38 : Lower dom_m38 roots_m38 goal_m38 6 := S_m38.noCircuit (bAndR (bAndL (bAndL (bAndL m4_small_ok_all))))
theorem low_m39 : Lower dom_m39 roots_m39 goal_m39 7 := S_m39.noCircuit (bAndR (bAndL (bAndL m4_small_ok_all)))
theorem low_m40 : Lower dom_m40 roots_m40 goal_m40 7 := S_m40.noCircuit (bAndR (bAndL m4_small_ok_all))
theorem low_m41 : Lower dom_m41 roots_m41 goal_m41 7 := S_m41.noCircuit (bAndR m4_small_ok_all)
def dom_m42 : Nat := 0x55555555
def goal_m42 : Nat := 0x1414541
def roots_m42 : List Nat := [0x44444444,0x50505050,0x55005500,0x55550000]
namespace S_m42
def pairsG : List (Nat × Nat) := [(2,0),(2,6),(2,10),(4,0),(4,6),(12,8),(12,14),(18,16),(18,22),(20,16),(20,22),(26,10),(26,24),(28,24),(30,14),(30,22),(2,8),(2,14),(2,16),(2,22),(4,8),(4,14),(4,16),(4,22),(12,0),(12,6),(12,10),(12,24),(18,0),(18,6),(18,10),(18,24),(20,0),(20,6),(20,24),(26,8),(26,14),(26,16),(26,22),(28,8),(28,14),(28,16),(28,22),(30,6),(30,10),(30,24),(2,24),(4,10),(4,24),(12,16),(12,22),(18,8),(18,14),(20,8),(20,14),(26,0),(26,6),(28,0),(28,6),(28,10),(30,8),(30,16),(20,10),(30,0)]
def mpG : Nat := 0xffffffffffffffff
def NN : Nat → Nat
  | 2 => 1
  | 3 => 5
  | 4 => 45
  | 5 => 54
  | 6 => 12
  | 7 => 1
  | _ => 0
def WT : Nat → Nat
  | 0 => 0x400040000000000054545454000000000404040400000000404040400000000050005000000000005151515100000000545000000000000010501050000000005400000000000000015501550000000054005400000000004505450500000000050005000000000044440000000000001155115500000000550055000000000055115511000000005555000000000000050505050000000000550055000000004444444400000000010501050000000055000000000000005050505000000000440044000000000044000000000000001111111100000000551111110000000054505450
  | _ => 0
def WP1 : Nat → Nat
  | 0 => 0xb00038000000c000ffffffffffffffff01984078f00f1987b00038000000c000be063f800f00e060fe67bf870ff0e678ffe03fff0000fe004e6787870ff02678bf803ff80000f8004079c007f0ff079fbf863ff80f00f860b1987878f00fd9870180007800001800b1983878f000d9804e7fc787ffff27ffbf863ff80f00f860ffe7bfff0ff0fe78fff83ffff000ff8001984078f00f19874079c007f0ff079fb1987878f00fd98700184000f00f0187bf803ff80000f800fe67bf870ff0e678b18038780000d800b18038780000d8004e6787870ff02678ffe7bfff0ff0fe78ffe7bfff0ff0fe78
  | _ => 0
def WP2 : Nat → Nat
  | 0 => 0x500110002240404d549d5266aacd56480090004400080405540d5222aac5520050011000224040b7ff6fffbbfff7fb000404400088850005040c42228885120000000000000000b7af6eefbbddb7bb4850911044224844fafbf3bddd777aed5829f08ccc1138240004044000888500b7af6eefbbddb7bb5879f19ccc337864fafbf3bddd777aed2007666488ccb780faabf2addd553aada7860e6333cc879b4d549d5266aacd56b2ab62ad995532a9000160048800300005540d5222aac55248509110442248440000000000000000b2ab62ad995532a9b2ab62ad995532a94d549d5266aacd56
  | _ => 0
def stateB : Nat → Nat → Nat
  | 2, 0 => 0x4002
  | 3, 0 => 0x10140430000000003008c0000006020073000000200301cc0000006000023
  | 4, 0 => 0x1800020c0002c0d00002400006048050210000200f028094000000200400d00002c0c0080a4000000200f01100002c080380a40000b010020290000040d01408400005020030390000140400c0240000b020040550000140803c0e4000000000800cc0002c120200a4
  | 4, 1 => 0xb04408011000018080100a4000060200a041000000050200340000d00016021000018050201040000b0200401d000034000200340000d0000803d000018000200440000d03c020290000200400c0a40000601408039000018050100240000803c0402900000016020044
  | 4, 2 => 0x18000140840000b0080a02500002c0d0200740000b0000803900002c000100240000503c020250000040d014024000120500502100002c080381540000b0140804d00002c050380240000d0180202900002c00048084
  | 5, 0 => 0x2c050200403940002c0802809402c0d0000502140b0340506402502c0d0200a06940002c00020044000050200f02500b034050080a502c0d0140806940002c0c01402402c050200406540b014080100a50000b01408039000034060200a40000b0140400900b06c05020095
  | 5, 1 => 0x2c0d0140400940b0341701408502c0d0141800940002c0d00008402c050600801140b0341201408502c050200407140002c0d0080a4034050200f06540b034080080a5034050200f0294000340503c0240000b0200402900001408010034000050200f01100b03417014025
  | 5, 2 => 0x2c050200a02540002c050080940340606c0502140d0140803c04502c000140801140b01408008095034050600803d40d01805020195034060140802940b034000200450000d018050090000340803c0a403406014080094000180502004402c0d0140803940b0341b0200a5
  | 5, 3 => 0x2c0d0200402940b0340802810502c050201902540d014080100350000b0480502100b03405020105
  | 6, 0 => 0x2c0d0140801140b034050600850000b03408029000034050200f402c0d06c0502140b0340502019502c0d0140802940002c0d01402402c0d0140800940002c050200440000b0140802500003406014084
  | 7, 0 => 0x2c0d014084
  | _, _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x6a011cfe
  | 3, 0 => 0xcc63a872b95d523fb3349913699aecf902f6fe59
  | 4, 0 => 0xfcc2d5d6f72e237ef6e8def5ea51732ae89fe85ee4ef1aa7d4becc05d473aaf2d0eec13bcfe460edcecc5006cde3155fc75faea8bee76591ba89c21eb91841e1b32929bcb125209fae9a122c98dd831895505cb4899c73b580deacf17895804670f01604670b1499655989cd653c2d055319c4c24da906f546ab443b441950173a1f52f8374500d7339eb4852b9117d823fc8857224afd8b1f70d4a11d71687f1bbfddb319ef3f0b11bd7f80040f5adb010ac3d5
  | 5, 0 => 0xfe3e0800fccc87c3fc5e6c3df7b2e828f68c9420f24e580ef0f9fafbecaff3c9ec8bd785ebfeff29e26bbfdbe1b1c41be08abfe9d3135e1ec7aeecdcc492f2d3c364e5aac34788e2b866b5fcb00b9269aabf5a7ba97d4b43a90dcfaf9f62e6cd9d99906f915d4cd78a403d2e87cd95f9828e2b20805659687dc5c905755829ba726157c36e1750916cfd06276671e64f5abdfd5054b0de314cb3fe9e41e02c1a40771bb83ad4998b33f9d6853351f0fa2fa123432f702849297ba6d0292084d0277b464a1c16d508197e58a218951dfb17cccdd615d6e5a4
  | 6, 0 => 0xf3bfd84be84b990bcb086204b8c9592d9eff1b8e8586a2277a2230e575d829b36ad9fa05627ed6723761fc650e16ee46
  | 7, 0 => 0xc08a324f
  | _, _ => 0
def CV1 : Nat → Nat
  | 0 => 0xd0003500a154003d01a2b80032800304003cc1a4b80a248002b80a1402a4c400400000c000115024780a4d0004a82a1f80a13c0a2a80034c1a1940031c00390005f40a26400350003f400100000d9021300048c00200000380a20000024002800a100000680020c003b0005000003c1a1600029c1a2d0002dc00520002c400200000c8002c10211000384861a40017400540002e40a1780050c001e80011c005
  | 1 => 0x4002cd1216102460003940027800270004180a134002e000590862ec003000004c00400000000003902100000b400348002c0002740a20000070002d5021f0001501a25c0a139022d01a16c00500000701a17c2a18c0a20000040002bc00314002d1022dc002fc0a2800029d02181024f4002000001c2a10000074003242a1b0002d0003000005c003d8002e8002840034c86210005b82a1e40026d02498001
  | 2 => 0xe902104001840027c001f0005702a1b01a2000004800200000c8004a8001780047c0a24400150003b81a174004881a14c0a170003dc862340a1340a28c1a26400100000d41a40886210003bc004041a1480a20000000000000007c1a234002b800184004ac0010000040001400030000000000d40030000000000940047800514002c4004100046800300000b00a1a80021c00100000a40018000100000
  | 3 => 0xc90220c005540034c1a2ec2a4e01a2a50219c004f1021088628000200004650216c002a40a1b01a1e0004fc001000009c00449021000000000020003b0005c81a4e00023000100000c4862801a4500026d024e5021c8005601a144004f40030000200000dc2a164004cc003540035c002c1022a40026c821700a4a0003a01a1c90240000060003100036000138002080044c004
  | _ => 0
def CV2 : Nat → Nat
  | 0 => 0x500100181000039001680195004b001950040000000002800281814610390210401950018c0195001fc0100081000000000180195001780195001240018081900028081000000000640018081d000280811001a4081fc0195004180039001300195001000000000d80195001dc01950047800390015a35001a1000000000dc01a0841
  | _ => 0
def checkCutByIdx (s : Nat) (ws : List Nat) (ci p bits : Nat) : Bool :=
  match ci with
  | 0 => false
  | 1 => checkCutK dom_m9 roots_m9 6 s ws p bits
  | 2 => checkCutK dom_m7 roots_m7 5 s ws p bits
  | 3 => checkCutK dom_m3 roots_m3 4 s ws p bits
  | 4 => checkCutK dom_m18 roots_m18 5 s ws p bits
  | 5 => checkCutK dom_m5 roots_m5 4 s ws p bits
  | _ => false
theorem checkCutByIdx_sound {u ys ci p bits} (hc : checkCutByIdx u ys ci p bits = true) : ¬ RunD dom_m42 (goal_m42 &&& dom_m42) u ys := by
  unfold checkCutByIdx at hc; split at hc
  · contradiction
  · exact checkCutK_sound (by decide) low_m9 hc
  · exact checkCutK_sound (by decide) low_m7 hc
  · exact checkCutK_sound (by decide) low_m3 hc
  · exact checkCutK_sound (by decide) low_m18 hc
  · exact checkCutK_sound (by decide) low_m5 hc
  · contradiction
def cutHitH : Nat → Nat → List Nat → Bool := probe0123 checkCutByIdx CV1 251 CV2 29
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_m42 (goal_m42 &&& dom_m42) u ys :=
  probe0123_sound (fun _ _ _ hc => checkCutByIdx_sound hc) h
def auxOK : Bool := mkAuxOK dom_m42 goal_m42 roots_m42 pairsG mpG WT WP1 WP2 stateB HT NN 29 32 64 54 6 0 3 5 cutHitH
def Z (s : Nat) := mkZ dom_m42 goal_m42 pairsG mpG WT WP1 WP2 stateB HT NN 29 32 64 54 6 0 cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem chk_0 : auxOK && span (Z 2) 1 0 && span (Z 3) 5 0 && span (Z 4) 45 0 && span (Z 5) 54 0 && span (Z 6) 12 0 && span (Z 7) 1 0 = true := by decide +kernel
theorem aux_ok : auxOK = true := (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL chk_0))))))
theorem z_2_0 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (bAndR (bAndL (bAndL (bAndL (bAndL (bAndL chk_0))))))
theorem z_3_0 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (bAndR (bAndL (bAndL (bAndL (bAndL chk_0)))))
theorem z_4_0 : ∀ i, 0 ≤ i → i < 45 → Z 4 i = true := span_ok (bAndR (bAndL (bAndL (bAndL chk_0))))
theorem z_5_0 : ∀ i, 0 ≤ i → i < 54 → Z 5 i = true := span_ok (bAndR (bAndL (bAndL chk_0)))
theorem z_6_0 : ∀ i, 0 ≤ i → i < 12 → Z 6 i = true := span_ok (bAndR (bAndL chk_0))
theorem z_7_0 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (bAndR chk_0)
theorem zs_0 : ∀ i < NN 0, Z 0 i = true :=
  fun i hi => absurd hi (Nat.not_lt_zero i)
theorem zs_1 : ∀ i < NN 1, Z 1 i = true :=
  fun i hi => absurd hi (Nat.not_lt_zero i)
theorem zs_2 : ∀ i < NN 2, Z 2 i = true :=
  fun i hi => z_2_0 i (Nat.zero_le i) hi
theorem zs_3 : ∀ i < NN 3, Z 3 i = true :=
  fun i hi => z_3_0 i (Nat.zero_le i) hi
theorem zs_4 : ∀ i < NN 4, Z 4 i = true :=
  fun i hi => z_4_0 i (Nat.zero_le i) hi
theorem zs_5 : ∀ i < NN 5, Z 5 i = true :=
  fun i hi => z_5_0 i (Nat.zero_le i) hi
theorem zs_6 : ∀ i < NN 6, Z 6 i = true :=
  fun i hi => z_6_0 i (Nat.zero_le i) hi
theorem zs_7 : ∀ i < NN 7, Z 7 i = true :=
  fun i hi => z_7_0 i (Nat.zero_le i) hi
theorem checked : ∀ s ≤ 7, ∀ i < NN s, Z s i = true
  | 0, _ => zs_0
  | 1, _ => zs_1
  | 2, _ => zs_2
  | 3, _ => zs_3
  | 4, _ => zs_4
  | 5, _ => zs_5
  | 6, _ => zs_6
  | 7, _ => zs_7
  | _ + 8, hs => by omega
theorem noCircuit : Lower dom_m42 roots_m42 goal_m42 8 :=
  lower_from_mk (by decide) (by decide) (by decide) aux_ok checked cutHitH_sound
end S_m42
theorem low_m42 : Lower dom_m42 roots_m42 goal_m42 8 := S_m42.noCircuit
def dom_m43 : Nat := 0x5555555500000000
def goal_m43 : Nat := 0x40454100000000
def roots_m43 : List Nat := [0x4444444400000000,0x5050505000000000,0x5500550000000000,0x5555000000000000]
namespace S_m43
def pairsG : List (Nat × Nat) := [(34,32),(34,38),(34,42),(36,32),(36,38),(44,40),(44,46),(48,32),(50,54),(52,54),(56,40),(58,42),(62,46),(62,54),(34,40),(34,46),(34,54),(36,40),(36,46),(36,54),(44,32),(44,38),(44,42),(48,40),(48,54),(50,32),(50,38),(50,42),(52,32),(52,38),(56,32),(56,42),(58,40),(58,46),(58,54),(60,40),(60,46),(60,54),(62,38),(62,42),(36,42),(44,54),(48,38),(48,42),(50,40),(50,46),(52,40),(52,46),(56,46),(56,54),(58,32),(58,38),(60,32),(60,38),(60,42),(62,40),(48,46),(52,42),(56,38),(62,32)]
def mpG : Nat := 0xfffffffffffffff
def NN : Nat → Nat
  | 4 => 21
  | 5 => 58
  | 6 => 15
  | 7 => 1
  | _ => 0
def WT : Nat → Nat
  | 0 => 0x444444000000000044444040000000000000050500000000555540400000000055445544000000000404040400000000555555000000000055555050000000005550555000000000515151510000000054545454000000004440444000000000555544440000000040404040000000004400440000000000444444440000000055110000000000005555111100000000004400440000000050505050000000005511551100000000000055550000000000550055000000005555000000000000550055000000000011111111000000000505050500000000
  | _ => 0
def WP1 : Nat → Nat
  | 0 => 0x88c30c70e003900088c30c70e003900000000000001c0070ffffcffff803f800cff32ffce71fd67000c30070e01c9070ffffefffff03fe00ffffffffffe3ff80effc3fff07e3e780ff3cff8f1fe36f80afcf3ff3e7ffb7f088c00c7000038000ffffcffff81ff87088000c000003000088c00c700003800088c30c70e01f9070fffccfff1803e800ffffffffffe3ff8000030000e01c1070af0c3f8307e32780fffcffff1fe3ef800000300007fc07f0300fd003f8fc39f0ffffcffff803f800cff02ffc0703c600773cf38f1fe06f8050f3c07cf81cd87
  | _ => 0
def WP2 : Nat → Nat
  | 0 => 0x343abb6894dbb44052ba676252db3520ad45989dad24cad052ba676252db35207ebffffadefff76024009808840080403c3fbbf89cfff64052ba676252db35207ebffffadefff760dbff67f77bff7fb076baff6ad6dbb56076baff6ad6dbb56076baff6ad6dbb56052ba676252db3520341a99288449844076baff6ad6dbb5600000000000000000896522d539b67a9042a066425292312052ba676252db3520bd5f99bdad6dced0ffdfddbfef6dcff0c3e06647739239b000202240109230003c1f99b88c6dc6408945009529244a90ad45989dad24cad
  | _ => 0
def stateB : Nat → Nat → Nat
  | 4, 0 => 0x302c0002100002c000100540000601c0101500001c0c004054000020040001500002c0c00005400003004000110000180a01c014000030180703500000c060040040000900c0601d00000c0703408400003030010010000180702c054000030081003d00001c0b020054
  | 4, 1 => 0x380301c084000030180b00100000c07004084000070040401500000c02004004
  | 5, 0 => 0x301c0b02100001c0b010054000030080b00100e00c0702c04500c160080b00140201c0b00405500c0202c000554030080700400500c0702c010114000080700405400c0702c0c0014030081101c0b500c0201c0b06140001c0b0300540000202c0001500000c07004044
  | 5, 1 => 0xc120080700541300c0201c01500c020400b00141400c0202c00504c0301c0b03140000c0601c0b400c120080b00140201c0b00005500c0201c0b03d4030080703401504c030080b00140301c0b0300d500003008070050030080702c19500c0702c0001140900c0201c015
  | 5, 2 => 0xc16008070354120080702c05504c030480202d40000c0200400400c1001c0b01140000c0b0300040080702c0d0154030180201c01504c030080b03541300c0702c04500c0702c0d0114030081101c01505c030080702d4160080702c055038030080703541400c0201c015
  | 5, 3 => 0x38030080b0014030080702c1a50000302c0001100000c0601c01400c0202c0100140900c0201c0b500c120081002d4020400702c0550000301c0c0050030080702c155
  | 6, 0 => 0x1300c0201c0b500c0201c0b03540000c0201c0b400c160080702d4030080702c0050000201c0b01500e00c0201c0b50000301c0b0110030080702c015000030080700500000c0702c0c4000030080b0010030081001c0b5050030080702d4030480201c0b5
  | 7, 0 => 0xc0201c0b4
  | _, _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe7850ce9cc54cc3dc23fc5bec0673a24bea1b067abf30558aa1a79bea1519cf188f3bbc77d51c0b572a6fb6165c57bc35ee1b1115cd3a70a46afde90409f92c43c71e0252e51fd6626f68a9e1c23fd820694c3b9
  | 5, 0 => 0xfbd34ee0f1e8d4b6eb6a6970e2a18ca3d68e07b5d07dbbe9d07b3d47d035afe6ca43ab79c3e0699ac355a64ac27f0dc4beda6bc2bea1b067b8a96af4b3f6eb13ab61e07da9ea39a0a7bd3e7ba708996f93d59b8b91a13d469022284a8d7889de8c5229ad89caa4417e2a0fc97a3fe0667593f185737de3db6f951b1268467a5067dd4f636797c202676414ff670ce28263f320005c621d2e5a935e7a568322a5500b7d104ad8ce3c47e4b36b460c27d144469e143ee8c84f32d6cb7d312fc61627eebb872342c40719a3812419436ec81897feb317462af31402cf190e98a97402f6ae6201b729d6
  | 6, 0 => 0xffe4ce13ecb1d02fe0384c27cec87990a8e7b1b49ee85c7597c4fcf3875c1783727fb5c85a935e7a4fe8992644469e1411859f980f6f91ee03cefd76
  | 7, 0 => 0xe0384c27
  | _, _ => 0
def CV1 : Nat → Nat
  | 0 => 0xe4005042a210003b400148003e0003a40020000000000000006c0a1dc2a14c0010000070001a800500000001a264002b8001b01a1541a100000840018c002b4001e8002e00019400308002a41a1e0002980a10000004004680030c00110003181a1e0003fc00200000580049c00270002040a1ec004dc003000007c0012c0050000000000a8004000004000110003942a2c40010c0022000100000e02a2f8001
  | 1 => 0xf400498001d0002740010c0021800240004cc001dc002e4003ec002000008000168003a400400000d80a280003f8001a9022ac0038800210003440053c001000005c002840050c2a1e8002f000124003d40a2a8004c0004040036c003e000314001e81a110003b400178001000004800200000d01a23c005880014c001f42a184001e4003000006c002a0003781a1b01a1ec0011800200000c80a1
  | 2 => 0x8c00300000ec00444004d41a1a000404004b80030000084001b40a2ec1a1dc0010000088003000000000080001bc005680a2000009c1a250004000009800134001cd022b02a17000300000501a2e400100000b00a10000000000bc1a17c001742a15d022380020000080004a8005bc0022800104003f0001b4001440014400178002f8003d800300001580015800305161ac001000001c00194002c000510001
  | 3 => 0xf0004cc002d42a1180a2900a1d40052800110003000000000054002a80016400200000000001c00100000000a1
  | _ => 0
def checkCutByIdx (s : Nat) (ws : List Nat) (ci p bits : Nat) : Bool :=
  match ci with
  | 0 => false
  | 1 => checkCutK dom_m17 roots_m17 5 s ws p bits
  | 2 => checkCutK dom_m19 roots_m19 5 s ws p bits
  | 3 => checkCutK dom_m4 roots_m4 4 s ws p bits
  | 4 => checkCutK dom_m6 roots_m6 4 s ws p bits
  | 5 => checkCutK dom_m8 roots_m8 4 s ws p bits
  | _ => false
theorem checkCutByIdx_sound {u ys ci p bits} (hc : checkCutByIdx u ys ci p bits = true) : ¬ RunD dom_m43 (goal_m43 &&& dom_m43) u ys := by
  unfold checkCutByIdx at hc; split at hc
  · contradiction
  · exact checkCutK_sound (by decide) low_m17 hc
  · exact checkCutK_sound (by decide) low_m19 hc
  · exact checkCutK_sound (by decide) low_m4 hc
  · exact checkCutK_sound (by decide) low_m6 hc
  · exact checkCutK_sound (by decide) low_m8 hc
  · contradiction
def cutHitH : Nat → Nat → List Nat → Bool := probe01 checkCutByIdx CV1 211
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_m43 (goal_m43 &&& dom_m43) u ys :=
  probe01_sound (fun _ _ _ hc => checkCutByIdx_sound hc) h
def auxOK : Bool := mkAuxOK dom_m43 goal_m43 roots_m43 pairsG mpG WT WP1 WP2 stateB HT NN 27 32 64 54 6 0 3 5 cutHitH
def Z (s : Nat) := mkZ dom_m43 goal_m43 pairsG mpG WT WP1 WP2 stateB HT NN 27 32 64 54 6 0 cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem chk_0 : auxOK && span (Z 4) 21 0 && span (Z 5) 58 0 && span (Z 6) 15 0 && span (Z 7) 1 0 = true := by decide +kernel
theorem aux_ok : auxOK = true := (bAndL (bAndL (bAndL (bAndL chk_0))))
theorem z_4_0 : ∀ i, 0 ≤ i → i < 21 → Z 4 i = true := span_ok (bAndR (bAndL (bAndL (bAndL chk_0))))
theorem z_5_0 : ∀ i, 0 ≤ i → i < 58 → Z 5 i = true := span_ok (bAndR (bAndL (bAndL chk_0)))
theorem z_6_0 : ∀ i, 0 ≤ i → i < 15 → Z 6 i = true := span_ok (bAndR (bAndL chk_0))
theorem z_7_0 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (bAndR chk_0)
theorem zs_0 : ∀ i < NN 0, Z 0 i = true :=
  fun i hi => absurd hi (Nat.not_lt_zero i)
theorem zs_1 : ∀ i < NN 1, Z 1 i = true :=
  fun i hi => absurd hi (Nat.not_lt_zero i)
theorem zs_2 : ∀ i < NN 2, Z 2 i = true :=
  fun i hi => absurd hi (Nat.not_lt_zero i)
theorem zs_3 : ∀ i < NN 3, Z 3 i = true :=
  fun i hi => absurd hi (Nat.not_lt_zero i)
theorem zs_4 : ∀ i < NN 4, Z 4 i = true :=
  fun i hi => z_4_0 i (Nat.zero_le i) hi
theorem zs_5 : ∀ i < NN 5, Z 5 i = true :=
  fun i hi => z_5_0 i (Nat.zero_le i) hi
theorem zs_6 : ∀ i < NN 6, Z 6 i = true :=
  fun i hi => z_6_0 i (Nat.zero_le i) hi
theorem zs_7 : ∀ i < NN 7, Z 7 i = true :=
  fun i hi => z_7_0 i (Nat.zero_le i) hi
theorem checked : ∀ s ≤ 7, ∀ i < NN s, Z s i = true
  | 0, _ => zs_0
  | 1, _ => zs_1
  | 2, _ => zs_2
  | 3, _ => zs_3
  | 4, _ => zs_4
  | 5, _ => zs_5
  | 6, _ => zs_6
  | 7, _ => zs_7
  | _ + 8, hs => by omega
theorem noCircuit : Lower dom_m43 roots_m43 goal_m43 8 :=
  lower_from_mk (by decide) (by decide) (by decide) aux_ok checked cutHitH_sound
end S_m43
theorem low_m43 : Lower dom_m43 roots_m43 goal_m43 8 := S_m43.noCircuit
def dom_L5 : Nat := 0xcccccccc00080000
def goal_L5 : Nat := 0x88c8ccc000000000
def roots_L5 : List Nat := [0x8888888800080000,0xc0c0c0c000000000,0xcc00cc0000000000,0xcccc000000080000,0xcccccccc00000000]
theorem low_L5 : Lower dom_L5 roots_L5 goal_L5 7 :=
  lower_slice (dSub := dom_m37) (TSub := goal_m37) (rootsSub := roots_m37) (L := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [(0xcccccccc00000000,19,51)] (by decide) (by decide) low_m37
def dom_L6 : Nat := 0x88888888c8888888
def goal_L6 : Nat := 0x8888888080808880
def roots_L6 : List Nat := [0x8888888888888888,0x80808080c0808080,0x88008800c8008800,0x88880000c8880000,0x8888888800000000]
theorem low_L6 : Lower dom_L6 roots_L6 goal_L6 6 :=
  lower_slice (dSub := dom_m24) (TSub := goal_m24) (rootsSub := roots_m24) (L := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [(0x8888888888888888,30,31)] (by decide) (by decide) low_m24
def dom_L7 : Nat := 0xc0c0c0c0c0c0c4c
def goal_L7 : Nat := 0x8080c0000000c40
def roots_L7 : List Nat := [0x808080808080808,0x40,0xc000c000c000c00,0xc0c00000c0c0000,0xc0c0c0c00000000]
theorem low_L7 : Lower dom_L7 roots_L7 goal_L7 6 :=
  lower_slice (dSub := dom_m25) (TSub := goal_m25) (rootsSub := roots_m25) (L := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [(0x40,6,2)] (by decide) (by decide) low_m25
def dom_m44 : Nat := 0xcccccccccccccccc
def goal_m44 : Nat := 0x88c8ccc080c0ccc0
def roots_m44 : List Nat := [0x8888888888888888,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xcccc0000cccc0000,0xcccccccc00000000]
namespace S_m44
def pairsG : List (Nat × Nat) := [(2,6),(2,10),(3,7),(3,11),(18,22),(19,23),(19,51),(26,10),(27,11),(27,31),(27,59),(30,14),(30,22),(30,31),(34,38),(34,42),(35,39),(35,43),(35,51),(50,51),(50,54),(58,42),(58,59),(62,46),(62,54),(62,63),(2,7),(2,11),(2,14),(2,22),(2,38),(2,42),(3,6),(3,10),(3,15),(3,23),(3,39),(3,43),(3,51),(18,6),(18,10),(18,23),(18,51),(18,54),(19,7),(19,11),(19,22),(19,31),(19,55),(19,59),(26,11),(26,14),(26,22),(26,31),(26,42),(26,59),(27,10),(27,15),(27,23),(27,43),(27,51),(27,63),(30,6),(30,10),(30,15),(30,23),(30,46),(30,54),(30,63),(34,6),(34,10),(34,39),(34,43),(34,46),(34,51),(34,54),(35,7),(35,11),(35,38),(35,42),(35,47),(35,55),(35,59),(50,22),(50,38),(50,42),(50,55),(50,59),(58,10),(58,43),(58,46),(58,51),(58,54),(58,63),(62,14),(62,22),(62,31),(62,38),(62,42),(62,47),(62,55),(62,59),(2,15),(2,23),(2,39),(2,43),(2,46),(2,51),(2,54),(3,14),(3,22),(3,31),(3,38),(3,42),(3,47),(3,55),(3,59),(18,7),(18,11),(18,14),(18,31),(18,38),(18,42),(18,55),(18,59),(19,6),(19,10),(19,15),(19,39),(19,43),(19,54),(19,63),(26,6),(26,15),(26,23),(26,43),(26,46),(26,51),(26,54),(26,63),(27,7),(27,14),(27,22),(27,42),(27,47),(27,55),(30,7),(30,11),(30,38),(30,42),(30,47),(30,55),(30,59),(34,7),(34,11),(34,14),(34,22),(34,47),(34,55),(34,59),(35,6),(35,10),(35,15),(35,23),(35,46),(35,54),(35,63),(50,6),(50,10),(50,23),(50,39),(50,43),(50,46),(50,63),(58,11),(58,14),(58,22),(58,31),(58,38),(58,47),(58,55),(62,6),(62,10),(62,15),(62,23),(62,39),(62,43),(62,51),(2,31),(2,47),(2,55),(2,59),(3,46),(3,54),(3,63),(18,15),(18,39),(18,43),(18,46),(18,63),(19,14),(19,38),(19,42),(19,47),(26,7),(26,38),(26,47),(26,55),(27,6),(27,39),(27,46),(27,54),(30,39),(30,43),(30,51),(34,15),(34,23),(34,63),(35,14),(35,22),(35,31),(50,7),(50,11),(50,14),(50,31),(50,47),(58,6),(58,15),(58,23),(58,39),(62,7),(62,11),(2,63),(18,47),(19,46),(26,39),(27,38),(34,31),(50,15),(58,7)]
def mpG : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def NN : Nat → Nat
  | 4 => 1
  | 5 => 14
  | 6 => 12
  | 7 => 1
  | _ => 0
def WT : Nat → Nat
  | 0 => 0xccc0ccc0ccc0ccc08800880088008800cc000000cc000000cc88cc00cc88cc004444cccc4444cccc888888888888888844440000444400000000cccc0000cccc00cc00cc00cc00cccccc0000cccc000044444444444444440c0c0c0c0c0c0c0ccccccccc00000000cc00cc00cc00cc00c0c0c0c0c0c0c0c0888800008888000000cccccc00cccccc
  | _ => 0
def WP1 : Nat → Nat
  | 0 => 0xdeffe07ffff80fffff8001ffffffffe0003ffff8001fffffff8003f83ff00000ebffe3f0f0f8ffffff80fffc0ff01fe01ffffff80fffc0fc0f80fff8f8930000ff3fff8ffffff01ffffffe03ffffffffffc03fffffe03ffffffffc7fc7ff0000e0ffff8000000ffffffffe0000000000003fffffffe00000000003ffc000000098fc007ff0000fffc00001fffff00000003fff00001ffffc000003e03f80000000c0007000000fe0000001fc00000000003fc000001fc00000000380380000001400000f0f00000000000003f00fe0000000000000003f03f0000000076000006703ff800ffff0003ffffe00000fffffffc000ffffe00003fffffc1fc07f
  | 1 => 0x1000000f0000000000000003f00000000000000000003f00000000000700000098fc007ff0000fffc00001fffff00000003fff00001ffffc000003e03f8000009cfc007fff000fffc00001ffffffe000003fff00001ffffff00003e03fe00000ebfffff0f0fffffffffffffc0ff01fffffffffffffffc0fc0ffffffff89f000014001c0f0f070000007f0003f00fe01fe0000007f0003f03f07f0007076c0000caffe070f0f80fffff8001fc0ff01fe0003ffff8001fc0fc0f8003f83890000021001f800007f000007ffe000000001fffc00007ffe00000007ffc07c00f00006703ff800ffff0003ffffe00000fffffffc000ffffe00003fffffc1fc07f
  | 2 => 0x98fc007ff0000fffc00001fffff00000003fff00001ffffc000003e03f80
  | _ => 0
def WP2 : Nat → Nat
  | 0 => 0x21111b488086d9132268d1824e4c1918d8b1b8ce0c1a34b3ce48235c3670000014048c0d2743006591b31830e51466837406d538ca6cc1584983f1b0d89300000080406004208c4049028528828254520a240ba4a54099c62562886e85ca00001f22027eeef7ee1c3c70e1f38f8f1e1f1f3e3ef7cf9c38c30c70c3ffc4400000678bd6a44dedb4caf956ad69a9aad5d6a66d67a5a355abeea1269ae2af8a0000ff7fbf9ffbdf73bfb6fd7ad77d7dabadf5dbf45b5abf6639da9d77917a350000211113408084d9122248c1820a48191888b128c6041234a38648024c26600000defeedffff7b6ffddfbf7efff7f7eeef7fdedf7bffefdf5d7ffffdbfd9ff
  | 1 => 0x638b52a048acb48a6844a54908aa91548269228521112aa6a0240a42270800002101120000849002204081000808111080212084001020a28000024026000000679bd7e4cdedfddafb5eedebabeadddeaefd6fe7a757bfefa76e9aeeafea0000deeeecbf7f7b26edddb73e7df5b7e6e7774ed739fbedcb5c79b7fdb3d99f0000ebfb73f2d8bcff9a6e4ce7cf1aeb997c8bf92ac735933ea7b67c0e4f276c00000000080800020001002010004404000050009008080800104800211010100000deeee4b77f7926ecdd972e7db1b3e6e7274e4731f3e5cb4c31b7dca3c98f00009874295bb2124b3506a9529656552a295992985a5caa54115ed9651d5075
  | 2 => 0xffffffbffffff7fffffffffffdfffffff7fff7fffbffeffffbbffff3ffbf
  | _ => 0
def stateB : Nat → Nat → Nat
  | 4, 0 => 0x400c02004005
  | 5, 0 => 0x400c0e0080150000401c030040550000400c0b0140950000401c0d0080b50000401c030180550000401c0b0140850000401c0d0080150000401c030080a50000401c030080c50000401c020040850000400c020180950100700c0202c006000040080b0200950000401c02018085
  | 6, 0 => 0x100700c0202c0f60100700c0202c0860000401c0302c0550000401c030080150000400c0202c0950000401c030080650000401c0202c0850100700c0202c01601007040030080b60100700c0202c0660100700c0202c0560100700c0e0080b6
  | 7, 0 => 0x401c030080b5
  | _, _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x4c0aa840
  | 5, 0 => 0xf6596986d0600634b775125ab70df173b6f049c9b0287aa2a85943db906b4c158780c5f66e9e43655c7b1eb25c09ce7a55b34f8b552e86fa
  | 6, 0 => 0xf1271bc5df871089df14b3cc9d8a7c8f849f88b5841ac0247d52f0fd711d85d468fbbf8357adc969078c8d7106588fc0
  | 7, 0 => 0xac3f2a27
  | _, _ => 0
def CV1 : Nat → Nat
  | 0 => 0x401a248004540a28800300000e400284003fc0030000084005d58220c002a02a1900029000500000ac1a2041a100000300021c0012c0013400374003000005800158002181a2e43a200000d5a22e40a265161b000200000b42a2ac00178005a1822c1821c8002b80047c0025502200000a83a11c0016c003a80a1e0001fd822dc2a2000009c00144003bc3a2f40a1c41a2980034c2a2bc0a200000d0001
  | 1 => 0x8c0010000000000
  | _ => 0
def CV2 : Nat → Nat
  | 0 => 0x280049a02000000000
  | _ => 0
def checkCutByIdx (s : Nat) (ws : List Nat) (ci p bits : Nat) : Bool :=
  match ci with
  | 0 => false
  | 1 => checkCutK dom_L5 roots_L5 7 s ws p bits
  | 2 => checkCutK dom_m36 roots_m36 6 s ws p bits
  | 3 => checkCutK dom_m35 roots_m35 5 s ws p bits
  | 4 => checkCutK dom_L6 roots_L6 6 s ws p bits
  | 5 => checkCutK dom_L7 roots_L7 6 s ws p bits
  | _ => false
theorem checkCutByIdx_sound {u ys ci p bits} (hc : checkCutByIdx u ys ci p bits = true) : ¬ RunD dom_m44 (goal_m44 &&& dom_m44) u ys := by
  unfold checkCutByIdx at hc; split at hc
  · contradiction
  · exact checkCutK_sound (by decide) low_L5 hc
  · exact checkCutK_sound (by decide) low_m36 hc
  · exact checkCutK_sound (by decide) low_m35 hc
  · exact checkCutK_sound (by decide) low_L6 hc
  · exact checkCutK_sound (by decide) low_L7 hc
  · contradiction
def cutHitH : Nat → Nat → List Nat → Bool := probe0123 checkCutByIdx CV1 67 CV2 3
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_m44 (goal_m44 &&& dom_m44) u ys :=
  probe0123_sound (fun _ _ _ hc => checkCutByIdx_sound hc) h
def auxOK : Bool := mkAuxOK dom_m44 goal_m44 roots_m44 pairsG mpG WT WP1 WP2 stateB HT NN 17 8 256 64 4 0 4 4 cutHitH
def Z (s : Nat) := mkZ dom_m44 goal_m44 pairsG mpG WT WP1 WP2 stateB HT NN 17 8 256 64 4 0 cutHitH s
def okAll : Bool := auxOK && span (fun s => span (Z s) (NN s) 0) 8 0
theorem noCircuit (hAll : okAll = true) : Lower dom_m44 roots_m44 goal_m44 8 :=
  lower_from_mk (by decide) (by decide) (by decide) (bAndL (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 8 0) hAll) (span_all_ok (bAndR (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 8 0) hAll)) cutHitH_sound
end S_m44
def dom_L8 : Nat := 0xf000f000f000f04
def goal_L8 : Nat := 0xa000f0003000f00
def roots_L8 : List Nat := [0xa000a000a000a00,0xc000c000c000c04,0xf000f000f000f00,0xf0000000f000000,0xf000f0000000000]
theorem low_L8 : Lower dom_L8 roots_L8 goal_L8 6 :=
  lower_slice (dSub := dom_m27) (TSub := goal_m27) (rootsSub := roots_m27) (L := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [(0xf000f000f000f00,2,10)] (by decide) (by decide) low_m27
def dom_m45 : Nat := 0xf0f0f0f0f0f0f0f
def goal_m45 : Nat := 0xa0a0f0303030f03
def roots_m45 : List Nat := [0xa0a0a0a0a0a0a0a,0xc0c0c0c0c0c0c0c,0xf000f000f000f00,0xf0f00000f0f0000,0xf0f0f0f00000000]
namespace S_m45
def pairsG : List (Nat × Nat) := [(2,0),(2,10),(3,1),(3,11),(18,16),(19,17),(19,51),(26,10),(26,24),(27,11),(27,25),(27,59),(34,32),(34,42),(35,33),(35,43),(35,51),(48,16),(48,32),(48,49),(50,51),(56,24),(56,40),(56,57),(58,42),(58,59),(2,1),(2,8),(2,11),(2,16),(2,32),(2,42),(3,0),(3,9),(3,10),(3,17),(3,33),(3,43),(3,51),(18,0),(18,10),(18,17),(18,24),(18,51),(19,1),(19,11),(19,16),(19,25),(19,49),(19,59),(26,8),(26,11),(26,16),(26,25),(26,42),(26,59),(27,9),(27,10),(27,17),(27,24),(27,43),(27,51),(27,57),(34,0),(34,10),(34,33),(34,40),(34,43),(34,51),(35,1),(35,11),(35,32),(35,41),(35,42),(35,49),(35,59),(48,0),(48,17),(48,24),(48,33),(48,40),(48,51),(48,57),(50,16),(50,32),(50,42),(50,49),(50,59),(56,8),(56,16),(56,25),(56,32),(56,41),(56,42),(56,49),(56,59),(58,10),(58,24),(58,40),(58,43),(58,51),(58,57),(2,9),(2,17),(2,24),(2,33),(2,40),(2,43),(2,51),(3,8),(3,16),(3,25),(3,32),(3,41),(3,42),(3,49),(3,59),(18,1),(18,8),(18,11),(18,25),(18,32),(18,42),(18,49),(18,59),(19,0),(19,9),(19,10),(19,24),(19,33),(19,43),(19,57),(26,0),(26,9),(26,17),(26,40),(26,43),(26,51),(26,57),(27,1),(27,8),(27,16),(27,41),(27,42),(27,49),(34,1),(34,8),(34,11),(34,16),(34,41),(34,49),(34,59),(35,0),(35,9),(35,10),(35,17),(35,40),(35,57),(48,1),(48,8),(48,25),(48,41),(48,42),(48,59),(50,0),(50,10),(50,17),(50,24),(50,33),(50,40),(50,43),(50,57),(56,0),(56,9),(56,10),(56,17),(56,33),(56,43),(56,51),(58,8),(58,11),(58,16),(58,25),(58,32),(58,41),(58,49),(2,25),(2,41),(2,49),(2,59),(3,24),(3,40),(3,57),(18,9),(18,33),(18,40),(18,43),(18,57),(19,8),(19,32),(19,41),(19,42),(26,1),(26,32),(26,41),(26,49),(27,0),(27,33),(27,40),(34,9),(34,17),(34,24),(34,57),(35,8),(35,16),(35,25),(48,9),(48,10),(48,43),(50,1),(50,8),(50,11),(50,25),(50,41),(56,1),(56,11),(58,0),(58,9),(58,17),(58,33),(2,57),(18,41),(19,40),(26,33),(27,32),(34,25),(35,24),(48,11),(50,9),(58,1)]
def mpG : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def NN : Nat → Nat
  | 5 => 22
  | 6 => 9
  | 7 => 1
  | _ => 0
def WT : Nat → Nat
  | 0 => 0xf0f0f000f000f000f0f0c0c0c0c0c0c00000f0f0f0f0f0f0c0c0c000c0c0c000000000f0000000f0c0c00000c0c00000f0f0c000f0f0c000c000c000c000c0000000f0000000f000a0a0f0f0a0a0f0f000c000c000c000c0c0c0c0c0c0c0c0c0f0f0000000000000f0f0f000f0f0f000f000f000f000f0000000f0f00000f0f0f0f0f0f000000000f0f00000f0f00000a0a0a0a0a0a0a0a0303030303030303000f000f000f000f
  | _ => 0
def WP1 : Nat → Nat
  | 0 => 0xe7bfff01fffe03ffffffc001ffffffe0003ffffff0007fffff8003fe0ff00000863f0001fc0003fff0000001fff00000003fff0000007ffc000003e00f800000184000fe0001fc0000003ffe0000001fffc000000fff8000007ffc01f00f0000f83ffffe000003fffffffffe00000000003fffffffff8000000003fff0000000e7bfff01fffe03ffffffc001ffffffe0003ffffff0007fffff8003fe0ff00000150000e1c3c1c00000003f01f80fe01fe00000000fe07f03f07f0001ce6c00002003070000000007f00fc000000000000000ff07f0000000000000ee0000000079c0fffe03fffc000ffffffe000fffffffc000ffffff8003fffffc1ff07f
  | 1 => 0xc7bcf801fffe03f80ff00001ffffffe0003f00f800007fffff8003100ff00000e7bfff01fffe03ffffffc001ffffffe0003ffffff0007fffff8003fe0ff00000863c0001fc0003f800000001fff00000003f000000007ffc000003000f80000000000000000000000000000000000000000000000000000000000000000000001d4000ffc3c1fc0000003ffff80fe01fffc000000fffff03f07ffc01fe6f000059c0f8fe03fffc000ff03ffe000fffffffc000f80fff8003fffffc11f07f0000dffcf8fffffffff80ff03fffffffffffffff00f80fffffffffffff11ffff0000e03fff00000003ffffffc00000000000003ffffff0000000000003fe0000
  | 2 => 0xe63fff01fc0003ffffffc001fff00000003ffffff0007ffc000003fe0f800000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00001fc000fffffffc0000003fffffffffffffc000000ffffffffffffc01ffff0000c7bcf801fffe03f80ff00001ffffffe0003f00f800007fffff8003100ff00000184000fe0001fc0000003ffe0000001fffc000000fff8000007ffc01f00f
  | _ => 0
def WP2 : Nat → Nat
  | 0 => 0x79daf7ff337bff7eeeefbefdf7eddddefdfff7ef6f5d7fffef6ebbfbaffa000079caf7bb137bed5a6eafb6acd5add5d6ad6fb5a54b4d5beea5269be0af8a0000e7afbf23dfde899b7736d72ed9b6e6e72e4d393193ef934c31b7dd44f28f000007e08411bbbdbb870f0e30e1c78e1e1f1e3cf8f78f9e70c30870c3ddf8400000185040dc2021766488c928d126491918d1b2c6ce6c106cb3ce4822bb0d700000eafbed96b5373f57ad4b6aeb4f6e59ba9af8d4c6ad7a75abba7a1699ce6c0000dffdd9fffdefdfe9bbd3fb777cfb6b6be7e65f5df5a6cd35d69b6cee5535000086350844ec8412a5915049532a522a2952904a5ab4b2a4115ad9641f5075
  | 1 => 0x2004000800800200101010108082081020820840021108400000385266dc22317676cced2cd9a74d9d9cd9bbe6ee6e597efbef6cb3bbaffa00002002260002102012442c0488810494940809a0a00a4912ca21249300aa8a0000618ab723135a891a6626962cd1a4c4c62c4d3121034d134c21269940a28a0000efffffb7ffffbfdfff7fffefdffeffffbefdfdf7bffff7efbbffdfddfeef000000000000000000040000000002000000101000020010200008400011004000002002260002102016442c0488830494941819a0a20a5932ca29649311aaca00000040001020213204080820c1060818181030c0c60c106083084002990840
  | 2 => 0x79caf7bb337bff5e6eafb6edd7addddebd7ff5e74f5d7befad669bf9afca000020422610223132164c2c24c9870c9c9c1839e0e60e5972cb29649399aaca0000ffbfffefdfdecdfbf7f7df3ef9f7e7e7efcf3f39f3ef9f7cf7bffd66f7bf00002002260002102016442c0488830494941819a0a20a5932ca29649311aaca000086250800cc84008111104102081222210200081090a28000109144045005
  | _ => 0
def stateB : Nat → Nat → Nat
  | 5, 0 => 0x3020060080150001300c08018025000030200903402500004038030240250000401c03008015000040180902c0550000400c090440250000400c090080a50000700c0802402500004024020000550000400c060240b500004024020140c50001400c080240250000400c020040050000400c09008105000080180903c025
  | 5, 1 => 0x40180200405500003020090080050000801809008055000040240d00805500003018090081250000401c09008055
  | 6, 0 => 0x400c0900800500004018090080550100700c060240260000400c0600801500003020060240250000400c090340250000401c03024025010030180903c0260100301809008056
  | 7, 0 => 0x400c06024025
  | _, _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfdaf153efc14171ee8ac6561e70c54f0ce6d4d04b5461533b517b911a58bda479e74f8c393f27c9f81b168e37b9cb4627abe25eb6cfa2b6d6caeb90644ab734b3523b7de22925a0d1aff2fb91116c6fb0c6f462901b641c5
  | 6, 0 => 0xfe3276c7eacac50acc8594dbb73618baa23368dda093586c6ecd18af6a863f0f517c62ab
  | 7, 0 => 0xa451c886
  | _, _ => 0
def CV1 : Nat → Nat
  | 0 => 0x340059d161d4001800a10000090004e40a1e000100000c8001b42a288004ac0056c821fc003c81a1d4002c8004c1a2399a23000042c0036c00100000a03a200000d4002e000158003e1a2100000dc82110005d082184001dc00328002c00030000055122000000000058002a40026da21381a100000e000100003e0002c000234001f83a22c1a1000000000071a2318002d1a2154004ec001000007800125a62
  | 1 => 0x3916118001242a1f40a1b000500000b0002a916100000a4001182a16c1a204001b42a1ec001
  | _ => 0
def CV2 : Nat → Nat
  | 0 => 0x6c0205a01000000000
  | _ => 0
def checkCutByIdx (s : Nat) (ws : List Nat) (ci p bits : Nat) : Bool :=
  match ci with
  | 0 => false
  | 1 => checkCutK dom_m33 roots_m33 6 s ws p bits
  | 2 => checkCutK dom_m38 roots_m38 6 s ws p bits
  | 3 => checkCutK dom_m26 roots_m26 5 s ws p bits
  | 4 => checkCutK dom_L8 roots_L8 6 s ws p bits
  | 5 => checkCutK dom_m25 roots_m25 5 s ws p bits
  | _ => false
theorem checkCutByIdx_sound {u ys ci p bits} (hc : checkCutByIdx u ys ci p bits = true) : ¬ RunD dom_m45 (goal_m45 &&& dom_m45) u ys := by
  unfold checkCutByIdx at hc; split at hc
  · contradiction
  · exact checkCutK_sound (by decide) low_m33 hc
  · exact checkCutK_sound (by decide) low_m38 hc
  · exact checkCutK_sound (by decide) low_m26 hc
  · exact checkCutK_sound (by decide) low_L8 hc
  · exact checkCutK_sound (by decide) low_m25 hc
  · contradiction
def cutHitH : Nat → Nat → List Nat → Bool := probe0123 checkCutByIdx CV1 79 CV2 3
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_m45 (goal_m45 &&& dom_m45) u ys :=
  probe0123_sound (fun _ _ _ hc => checkCutByIdx_sound hc) h
def auxOK : Bool := mkAuxOK dom_m45 goal_m45 roots_m45 pairsG mpG WT WP1 WP2 stateB HT NN 21 8 256 64 5 0 4 4 cutHitH
def Z (s : Nat) := mkZ dom_m45 goal_m45 pairsG mpG WT WP1 WP2 stateB HT NN 21 8 256 64 5 0 cutHitH s
def okAll : Bool := auxOK && span (fun s => span (Z s) (NN s) 0) 8 0
theorem noCircuit (hAll : okAll = true) : Lower dom_m45 roots_m45 goal_m45 8 :=
  lower_from_mk (by decide) (by decide) (by decide) (bAndL (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 8 0) hAll) (span_all_ok (bAndR (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 8 0) hAll)) cutHitH_sound
end S_m45
def dom_m46 : Nat := 0xffff0000ffff0000
def goal_m46 : Nat := 0xaaea0000a3e30000
def roots_m46 : List Nat := [0xaaaa0000aaaa0000,0xcccc0000cccc0000,0xf0f00000f0f00000,0xff000000ff000000,0xffff000000000000]
namespace S_m46
def pairsG : List (Nat × Nat) := [(18,16),(18,22),(19,17),(19,23),(19,51),(20,16),(20,21),(20,22),(26,24),(27,25),(27,31),(27,59),(28,24),(28,29),(30,22),(30,31),(48,16),(48,49),(50,51),(50,54),(52,53),(52,54),(56,24),(56,57),(58,59),(60,61),(62,54),(62,63),(18,17),(18,23),(18,24),(18,51),(18,54),(19,16),(19,21),(19,22),(19,25),(19,31),(19,49),(19,55),(19,59),(20,17),(20,23),(20,24),(20,29),(20,53),(20,54),(26,16),(26,22),(26,25),(26,31),(26,59),(27,17),(27,23),(27,24),(27,29),(27,51),(27,57),(27,63),(28,16),(28,21),(28,22),(28,25),(28,31),(28,61),(30,23),(30,24),(30,29),(30,54),(30,63),(48,17),(48,24),(48,51),(48,53),(48,54),(48,57),(50,16),(50,22),(50,49),(50,55),(50,59),(52,16),(52,21),(52,22),(52,49),(52,55),(52,61),(56,16),(56,25),(56,49),(56,59),(56,61),(58,24),(58,51),(58,54),(58,57),(58,63),(60,24),(60,29),(60,53),(60,54),(60,57),(60,63),(62,22),(62,31),(62,55),(62,59),(62,61),(18,21),(18,25),(18,31),(18,49),(18,55),(18,59),(19,24),(19,29),(19,53),(19,54),(19,57),(19,63),(20,25),(20,31),(20,49),(20,55),(20,61),(26,17),(26,23),(26,29),(26,51),(26,54),(26,57),(26,63),(27,16),(27,21),(27,22),(27,49),(27,55),(27,61),(28,17),(28,23),(28,53),(28,54),(28,57),(28,63),(30,16),(30,21),(30,25),(30,55),(30,59),(30,61),(48,21),(48,22),(48,25),(48,55),(48,59),(48,61),(50,17),(50,23),(50,24),(50,53),(50,57),(50,63),(52,17),(52,23),(52,24),(52,29),(52,51),(52,57),(52,63),(56,17),(56,29),(56,51),(56,53),(56,54),(56,63),(58,16),(58,22),(58,25),(58,31),(58,49),(58,55),(58,61),(60,16),(60,21),(60,22),(60,25),(60,31),(60,49),(60,55),(60,59),(62,23),(62,24),(62,29),(62,51),(62,53),(62,57),(18,29),(18,53),(18,57),(18,63),(19,61),(20,51),(20,57),(20,63),(26,21),(26,49),(26,55),(26,61),(27,53),(27,54),(28,49),(28,55),(28,59),(30,17),(30,51),(30,53),(30,57),(48,23),(48,29),(48,63),(50,21),(50,25),(50,31),(50,61),(52,25),(52,31),(52,59),(56,21),(56,22),(56,31),(56,55),(58,17),(58,23),(58,29),(58,53),(60,17),(60,23),(60,51),(62,16),(62,21),(62,25),(62,49),(18,61),(20,59),(26,53),(28,51),(30,49),(48,31),(50,29),(56,23),(58,21),(62,17)]
def mpG : Nat := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def NN : Nat → Nat
  | 4 => 5
  | 5 => 34
  | 6 => 31
  | 7 => 7
  | 8 => 1
  | _ => 0
def WT : Nat → Nat
  | 0 => 0xcccc0000c0c00000cfcf0000cfcf0000ff000000ff0f0000aaaa0000afaf0000ffff0000fcfc0000fcfc0000fcfc0000000000003f3f00003f3f00003f3f00000c0c00000c0c0000c0c00000c0c00000ffff0000c0c00000000000000f0f0000f0300000f0300000ff000000ff000000f0f00000f0f00000ffff0000000000000f0f00000f0f0000ff3f0000ff3f0000cc0c0000cc0c0000ff0c0000ff0c0000cccc0000cccc0000ff330000ff330000f3f30000f3f30000ffff0000f0f00000ff0f0000ff0f0000aaaa0000aaaa00003333000033330000
  | _ => 0
def WP1 : Nat → Nat
  | 0 => 0xf77fff8f1fff1fffffffe03f03fffffe0ffffffff81f03fffff81ffffccff1f0d57c780f1e3f1ffc03f8003f03f03ffe0ffff81f001f03e07ff81fffd0ccf1f0efbffff0ffffe0ffffffffc0fffffffff000ffffffe0ffffffffe000ff3ffe00aebf87f0ffc0e0fffc07ffc0ffffc001f000ffe0ffe0ffff8007e000ef3f0e00febfffffffc0e0ffffffffffffffc001f000ffffffffffff8007e000ffff0e00ff7fff8fffff1fffffffe03ffffffffe0ffffffff81ffffffff81ffffcfff1f000000000003010000000000000003f000fc00000000000007f001fe00000e1c02a8387f0e1c0e003fc07ffc0fc0fc001f00007e0ffe0fc1f8007e0002f330e0
  | 1 => 0x1400000003f1f000000000000003ffe0fff0000000000007ff81fff0000f1f086bf80701fc0e0fffc001fc003ffc001f000ffe007e003ff8007e000e30f0e00e73fff801fff00ffffffe00003fffffe0000fffff80003fffff80000fc0ff00086bf80701fc0e0fffc001fc003ffc001f000ffe007e003ff8007e000e30f0e00f83fffffe00000fffffffffffc0000000000fffffffffc0000000000fff0000079407f8fe03f1f0003ffe03ffc003ffe0fff001ff81ffc007ff81fff1cf0f1f0fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0d57c780f1e3f1ffc03f8003f03f03ffe0ffff81f001f03e07ff81fffd0ccf1f
  | 2 => 0x1400000003f1f000000000000003ffe0fff0000000000007ff81fff0000f1f0fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0d7fff87f1ffffffffff81fff03ffffffffffffff07ff03fffffffffff3cffff003c0000001ffff0000000000000fffffffff00000000001fffffffff0003fff07bc3ffffe1ffff03fffffffffc0fffffffff07fffffffc1fffffffff3ff3fff05140780f003f1f0003f8003f00003ffe0fff001f001f00007ff81fff10c0f1f0843c00001e0000fc0000000003f000000000f800000003e000000000c00c0000fc3ffffffe0000fffffffffffff000000000ffffffffffe000000000fffc000
  | 3 => 0xd43c780f1e0000fc03f8003f03f000000000f81f001f03e000000000d0cc0000fd7c7f8ffe3f1ffc03ffe03ffff03ffe0ffff81ff81fffe07ff81fffdcfcf1f0e77fff801fff1fffffffe00003fffffe0ffffffff80003fffff81ffffc0ff1f
  | _ => 0
def WP2 : Nat → Nat
  | 0 => 0x1ad2227ed508fdba6264df34d34c20d93ce6d67bd4109adc7ce1930cbc4bf1002a831764a5a4a827515694a2698a94b4aa347d16429a532a52d45a9ad2ccc9a0ddfceaffdb5bdfdaeeed7b7dd77d6bcb7defd6f9fd75aeddedebb765bd3bf650fd7dffbffaffdfddffff7bffbeffffefffdfbffdbfefefffef7feff7efbf7ef07feb77edfdfffff7dbd7debaefafbefdefbdffdee7def3bb7ad75edafbeecda09ef6aa7ed74afdbae6ecff75d35c69db7ceed67bfd359edcfde9b72dbc7bf350fffbfeffffdffff7ebe5fefbf7edfadffdbff6daf75cb6bd7be37f4bb96ae5c0d57ce89b5a5b57d8aea96b5d96756b4b55cb82e9bd65acd5ad2ba5652d33365
  | 1 => 0x801488120200000824282145105041021042002118210c448528a12504113250594862adc8199b504a45522886292289298594d08440229948430240a10a440018d0227ed108dd9a62645b34d34c20c93ce6d679d4108adc6ce19304bc0bf000794977ade8bd9b555b5752aaaeabb6adab95bdd486ca63bb4a574ad2e38e4ca007e244489dfefee383879c38e38f38f1cf38e79ee71cf31070861c18fbe0810086b68852174264aaa4a8ad5551544952546a422b79359c44b5a8b52d1c71b350dffeeaffdf5bfffaeeedff7dd77d6bdb7defd6fbfd75beddfdebb76dbd7bf7500a8202648500a8224044942041080090282454124010120850c012089048c10
  | 2 => 0xfffffeffffdfffffefedfffff7fdfbdffdfff6fbff7dbefdffebff6fbd7bf7d07feb77edfdfffff7dbd7debaefafbefdefbdffdee7def3bb7ad75edafbeecda07bcb77ededbdbb775b57d6aaefabb6bdabb5fdd6c6da73bb5ad75adaf3cecda0d01ca893420101182c2863451470430a10c3006118610cc58d29a16504133650d7fee8db5f5b77faaea9ef5dd7756b5b55ebc2ebfd75bcd5bdabb56d3d73b750028200400500202200008400410000100020400240101000108010081040810028011724a0a48805515610a2288a94a4aa143d14028a432a42544a92c28c48a02fe3576cbdfefee7d3d79cbaeb8fbcf5ef3cff9ee79ef33a72d65e9afbecc9a
  | 3 => 0x2a831764a5a4a827515694a2698a94b4aa347d16429a532a52d45a9ad2ccc9a0aeb79f76b7e6ecaff5febdf779deddf6fe7e7f3f7bbfdf6ef7fcffbfdefdfbf098d4aa7ed308dd9a666c7b75d35c61cb3ce6d679dc318edcede9b325bc1bf25
  | _ => 0
def stateB : Nat → Nat → Nat
  | 4, 0 => 0xc060200140000000c050100140000000c020040040000000c070180140000000c09018014
  | 5, 0 => 0x30340600413500018030060040f5000030600c018015000100340c004005000030140c00400500010034060040a5000030080c0180150000b014010000a50000b0080c0040050000b01c0c0180150000b0240c01801500003034010000a50000d0300605c0f5000030340c0181750000b0300e0180150000d03006004145
  | 5, 1 => 0xb008010000a50000b01c060040a500003034040180150000b030060200150000b0300e0040050000303406004125000030341504401500003034110040050000b01404030015000030140c01801500003034040040050001600c0d0440150000d030010000f50000000c020180140000b018080040a50000b014060040a5
  | 5, 2 => 0xd018110040f500003008060040a5
  | 6, 0 => 0xc0d0540c01801600c0d03006004006000030340c00400500c0d030060040f60000b0080c01801500c0d0300606801600003034060040a502c0d03006004136058030340c01801602c0d0180102812602c0d054060040a602c0d018010000a60000b034010000a500c0d030060040a60000b008060040a502c0d030010000a6
  | 6, 1 => 0x30340604401502c02030060040a60000b0140c01801502c0d0100c0180160000d030060040f502c0d0300600412600c0d0300604401602c0d064060040a602c0d0540c044016000100340c01801502c0d030110040060000b0140c00400502c0d018110040a602c0d0100c0040060400d03006044016
  | 7, 0 => 0x2c0d03006044016000030340c01801502c0d0540c01801602c0d030060040060000b0340c0040050000b034060040a502c0d030060040a6
  | 8, 0 => 0xb0340c018015
  | _, _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xdd03d7f3ac49d46e410404e5381bf470355ab1ba
  | 5, 0 => 0xf29568b9e94967a1dee10d6ad5f8fcf5d56f761ecee96540ccafd4ecc8312358aa86d02ca71f86189e2f61bb94dba62a93dbb10390cb263e850527a38297ca007ae0e07877fe8c46752423f37398cf2e69b6b1a859501a455347e10f46db5a983d51ec69366ac72b32e992322a0181bd27403f07271a85552043cc1e1661ae980e439a0704fa6e43
  | 6, 0 => 0xe8b34b33db2ef4eecc07110ec755036bc698ecbeba16b0a5a36d6d9c9e8c4fd19c6c5d799ae3df60990513658a734bf3869053b885c13e50819a7dc47fd4ccd37c6d82bf7b230a1d761ae9f1747d574d7396fcfb68ae4a706709b140661922e5660e2bdd62f7b2ef5f9068db5e45f03923686cd92074d285190012a2
  | 7, 0 => 0xda98d880bcb6cf38b70037b7b398eda3b24e75019fd9b5545a93d7bd
  | 8, 0 => 0xf3e23a1c
  | _, _ => 0
def CV1 : Nat → Nat
  | 0 => 0x800100000701a2142a100003401a1e9121742a2202a2d82a100000702a20000085a62241a2b42a10000000000c4863b80a358003e81a1d81a38c004a9a62dd96300000f02a1ad963fc00499a62b40012800400000851213c2a2682a1cc82300000101a3c0003cc2a110001f82a2b42a128001602a1e5161ac1a3641a300000c81a1d40a37800200000941a2900040000000000780014c2a1c41a1342a21c2a2
  | 1 => 0x35a62cd96300000a0001f9a62a01a27c1a348002a8863000009516200000400019da62c5a21d42a1b196399a626da625112200000882a1b8003041a2bc001a000105963140a3681a3101a2e01a195a620000074004811210800105a62c00a3901a3101a27c2a2000002c00300000782a200000cd1219c2a1601a154001c9963f42a26800119a62a82a2e82a20996315a626c00400000a81a2200013912288004
  | 2 => 0x4c2a121963b0004242a250004c5a6234004000004c001c5a6209121e400300000d00020000425963fc2a2cc0024c1a300000f0001a9963302a1802a24082335a62e01a17c2a2502a28c1a2e0002600046400414004ec0042d122982a28196388004841a200000b512200000f00040c1a1281a2a00a3e88230000000004e0004b0001b000399963b000414003cc0043000240003242a2c81a2502a1f82a100000
  | 3 => 0xd0002a400268002e82a100000f80a39c004000003c002bc2a1bc1a311a62c01a304823cc1a1702a1901a2600041000438002941a21c0018c2a2842a100000680010c1a1ec1a33da6200000bd122b82a278002582a1a4001c00a350002a40a300000182a2fc00400000701a1a9a62041a300000c800454002b5a6200000601a184001900030000000000b9a210c1a299162d81a2901a24c00200000000005c001
  | 4 => 0xb0002900a3881a20000078004740a36c002982a2ec002d4002cc1a1d000300000
  | _ => 0
def CV2 : Nat → Nat
  | 0 => 0xdc0194803b80049943d400499430000000009225941a30000000009802240833c01a5102a80234803880194083e40234181240049a428401a4182b80234181340234281540235102f80234181f801948038c0028181b00234281d00049a429c0234281000000000bc00281820000000004c02342816c0194083a80234843b80049943000000000f80235102000000000
  | 1 => 0x8c0234803000000000000000000d801948035801a41824401a5102d6b4848238402302827001a42820000000000000000004801a4282a00049a42b801a41825c01a41820000000005c01941834401a42824000281820000000000000000002c00499430402342817625941a3a80049a426c0194083ec00281814c00180838402241837801941837c01a4282000000000
  | 2 => 0x234803e001940836c00180833800281820000000000802240835002241835801941834802240836225941a3fc0224183680234281d80224083000000000c401a4282000000000c401a5102040049a42000000000100235102880234281300224183d801a41827c02351026001a5102200194183780235102140194803c801a51028c0234281f001a5102a00234281
  | 3 => 0x7001a0281
  | _ => 0
def checkCutByIdx (s : Nat) (ws : List Nat) (ci p bits : Nat) : Bool :=
  match ci with
  | 0 => false
  | 1 => checkCutK dom_m32 roots_m32 7 s ws p bits
  | 2 => checkCutK dom_m39 roots_m39 7 s ws p bits
  | 3 => checkCutK dom_m23 roots_m23 7 s ws p bits
  | 4 => checkCutK dom_m35 roots_m35 5 s ws p bits
  | _ => false
theorem checkCutByIdx_sound {u ys ci p bits} (hc : checkCutByIdx u ys ci p bits = true) : ¬ RunD dom_m46 (goal_m46 &&& dom_m46) u ys := by
  unfold checkCutByIdx at hc; split at hc
  · contradiction
  · exact checkCutK_sound (by decide) low_m32 hc
  · exact checkCutK_sound (by decide) low_m39 hc
  · exact checkCutK_sound (by decide) low_m23 hc
  · exact checkCutK_sound (by decide) low_m35 hc
  · contradiction
def cutHitH : Nat → Nat → List Nat → Bool := probe0123 checkCutByIdx CV1 269 CV2 97
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_m46 (goal_m46 &&& dom_m46) u ys :=
  probe0123_sound (fun _ _ _ hc => checkCutByIdx_sound hc) h
def auxOK : Bool := mkAuxOK dom_m46 goal_m46 roots_m46 pairsG mpG WT WP1 WP2 stateB HT NN 27 8 256 64 6 0 4 5 cutHitH
def Z (s : Nat) := mkZ dom_m46 goal_m46 pairsG mpG WT WP1 WP2 stateB HT NN 27 8 256 64 6 0 cutHitH s
def okAll : Bool := auxOK && span (fun s => span (Z s) (NN s) 0) 9 0
theorem noCircuit (hAll : okAll = true) : Lower dom_m46 roots_m46 goal_m46 9 :=
  lower_from_mk (by decide) (by decide) (by decide) (bAndL (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 9 0) hAll) (span_all_ok (bAndR (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 9 0) hAll)) cutHitH_sound
end S_m46
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem m5_small_ok_all : S_m44.okAll && S_m45.okAll && S_m46.okAll = true := by decide +kernel
theorem low_m44 : Lower dom_m44 roots_m44 goal_m44 8 := S_m44.noCircuit (bAndL (bAndL m5_small_ok_all))
theorem low_m45 : Lower dom_m45 roots_m45 goal_m45 8 := S_m45.noCircuit (bAndR (bAndL m5_small_ok_all))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_m46 : Lower dom_m46 roots_m46 goal_m46 9 := S_m46.noCircuit (bAndR m5_small_ok_all)
def dom_L9 : Nat := 0x5555555500010000
def goal_L9 : Nat := 0x40454100010000
def roots_L9 : List Nat := [0x4444444400000000,0x5050505000000000,0x5500550000000000,0x5555000000010000,0x5555555500000000]
theorem low_L9 : Lower dom_L9 roots_L9 goal_L9 9 :=
  lower_slice (dSub := dom_m43) (TSub := goal_m43) (rootsSub := roots_m43) (L := 8) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [(0x5555555500000000,16,48)] (by decide) (by decide) low_m43
def dom_L10 : Nat := 0x1000055555555
def goal_L10 : Nat := 0x1414541
def roots_L10 : List Nat := [0x44444444,0x50505050,0x55005500,0x1000055550000,0x1000000000000]
theorem low_L10 : Lower dom_L10 roots_L10 goal_L10 9 :=
  lower_slice (dSub := dom_m42) (TSub := goal_m42) (rootsSub := roots_m42) (L := 8) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [(0x1000000000000,48,16)] (by decide) (by decide) low_m42
def dom_m47 : Nat := 0x5555555555555555
def goal_m47 : Nat := 0x40454101414541
def roots_m47 : List Nat := [0x4444444444444444,0x5050505050505050,0x5500550055005500,0x5555000055550000,0x5555555500000000]
namespace S_m47
def pairsG : List (Nat × Nat) := [(2,0),(2,6),(2,10),(4,0),(4,6),(12,8),(12,14),(18,16),(18,22),(20,16),(20,22),(26,10),(26,24),(28,24),(30,14),(30,22),(34,32),(34,38),(34,42),(36,32),(36,38),(44,40),(44,46),(48,16),(48,32),(50,54),(52,54),(56,24),(56,40),(58,42),(62,46),(62,54),(2,8),(2,14),(2,16),(2,22),(2,32),(2,38),(2,42),(4,8),(4,14),(4,16),(4,22),(4,32),(4,38),(12,0),(12,6),(12,10),(12,24),(12,40),(12,46),(18,0),(18,6),(18,10),(18,24),(18,54),(20,0),(20,6),(20,24),(20,54),(26,8),(26,14),(26,16),(26,22),(26,42),(28,8),(28,14),(28,16),(28,22),(30,6),(30,10),(30,24),(30,46),(30,54),(34,0),(34,6),(34,10),(34,40),(34,46),(34,54),(36,0),(36,6),(36,40),(36,46),(36,54),(44,8),(44,14),(44,32),(44,38),(44,42),(48,0),(48,24),(48,40),(48,54),(50,16),(50,22),(50,32),(50,38),(50,42),(52,16),(52,22),(52,32),(52,38),(56,8),(56,16),(56,32),(56,42),(58,10),(58,24),(58,40),(58,46),(58,54),(60,24),(60,40),(60,46),(60,54),(62,14),(62,22),(62,38),(62,42),(2,24),(2,40),(2,46),(2,54),(4,10),(4,24),(4,40),(4,46),(4,54),(12,16),(12,22),(12,32),(12,38),(12,42),(18,8),(18,14),(18,32),(18,38),(18,42),(20,8),(20,14),(20,32),(20,38),(26,0),(26,6),(26,40),(26,46),(26,54),(28,0),(28,6),(28,10),(28,40),(28,46),(28,54),(30,8),(30,16),(30,38),(30,42),(34,8),(34,14),(34,16),(34,22),(36,8),(36,14),(36,16),(36,22),(36,42),(44,0),(44,6),(44,10),(44,24),(44,54),(48,8),(48,22),(48,38),(48,42),(50,0),(50,6),(50,10),(50,24),(50,40),(50,46),(52,0),(52,6),(52,24),(52,40),(52,46),(56,0),(56,10),(56,46),(56,54),(58,8),(58,14),(58,16),(58,22),(58,32),(58,38),(60,8),(60,14),(60,16),(60,22),(60,32),(60,38),(60,42),(62,6),(62,10),(62,24),(62,40),(4,42),(12,54),(18,40),(18,46),(20,10),(20,40),(20,46),(26,32),(26,38),(28,32),(28,38),(28,42),(30,0),(30,40),(34,24),(36,10),(36,24),(44,16),(44,22),(48,6),(48,10),(48,46),(50,8),(50,14),(52,8),(52,14),(52,42),(56,14),(56,22),(56,38),(58,0),(58,6),(60,0),(60,6),(60,10),(62,8),(62,16),(62,32),(20,42),(30,32),(48,14),(52,10),(56,6),(62,0)]
def mpG : Nat := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def NN : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 41
  | 6 => 246
  | 7 => 118
  | 8 => 17
  | 9 => 1
  | _ => 0
def WT : Nat → Nat
  | 0 => 0x54105410541054105400540054005400450545054505450544004400440044000044555500445555515111115151111155105510551055105050505050505050551155005511550055005500550055000044004400440044550555005505550055015501550155015511551155115511555500005555000011551155115511550505050505050505005500550055005500005555000055555505000055050000450500004505000044444444444444440105010501050105555500000000000054545454545454545555555500000000551100005511000054505450545054501111111111111111555554545454545455000000550000004440444044404440
  | 1 => 0x55444444554444445444544454445444545450505454505044440000444400005544554455445544555050505550505055111111551111111110111011101110511151115111511151515050515150505000500050005000501050105010501051505150515051500404040404040404505000005050000010101010101010105550555055505550515151515151515111110000111100001100110011001100050500000505000005000500050005005505550555055505111511151115111510541054105410544501450145014501010101010101010141414141414141414040404040404040450544004505440044044400440444005454444454544444
  | 2 => 0x4440404044404040000505050005050500111111001111115400440054004400010111110101111101110111011101110101050501010505555454545554545455545554555455545454000054540000015501550155015555404040554040400054005400540054050405040504050445454444454544444544454445444544
  | _ => 0
def WP1 : Nat → Nat
  | 0 => 0xaffc7c7ffffffff87ff0ffffffffffffffff87fc3ffffffffffffffe67fffff0f3fffffc000ffffffffffffc000000000fffffffffffc0000000000ffff00000fffff383ff0ffffffc0f0003ffff80000fffff83c0003ffff000000fd80fe000affc707bff3ffff87c00ffc3ffff83ff0fff87803ff03ffff07ff80e478fe7807473f3f8e730fe07fc0fffc03f0783ff00f07f83fff001e0f07ff801df826780fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0cbff8003f80fffff80000003fff800000ffff80000003fff0000000f800f80008b8c0003180f01f800000003c0f800000f0f800000003e1f0000000e000d800
  | 1 => 0x500f8f8418c001ff83ff003c00f87c00f00ff87fc00fc01f0f8007f3b871987034007f9c07d000007fff07fc0007fc1ff00007ffc1ffc000ff81fff079f079f00000007c003000000000fffc000003fff00000003fffc000007ffff007f007f0dbff8f83f8cfffff83ff0003fff87c000ffff87fc0003fff0f80000fb80f9800db8f8f8318cf01ff83ff0003c0f87c000f0ff87fc0003e1f0f80000fb80d98008b8c0c0718cf01f803f0003fc0f87c00ff0f807c000ffe1f0f8007fe207d987050038f8400c0000783ff003c00007c00f000787fc00fc0000f8007f1b8701870f3ffff80000fffffffff0000000000000fffffffc00000000000000ff800000
  | 2 => 0xfffff3e3ff2ffffffc0ff803ffff83e00fffff83fe003ffff07e000fde0fe600cbff8063f82fffff8000f803fff803e00ffff8003e003fff007e000f860f860000000c0400c0000003f0003c00007c00f000007c000fc0000f8007f020701870dbff8fe3f8efffff83fff803fff87fe00ffff87ffe003fff0ffe000fbe0f9e00dbff83e3f82fffff800ff803fff803e00ffff803fe003fff007e000f9e0f8600fffff3fbff3ffffffc0fffc3ffff83ff0fffff83fff03ffff07ff80fdf8fe780ffffff83ffcfffffffff0003fffffc000fffffffc0003fffff80000ff80ff8007473fffce7f0fe07fffffffc3f07fffff0f07fffffffc1e0fffffff1fff27ff
  | 3 => 0xaffc707bff3ffff87c00ffc3ffff83ff0fff87803ff03ffff07ff80e478fe7808bfc0063f82ffff80000f803fff803e00fff80003e003fff007e000e060f8600db8f8f8718cf01ff83ff003fc0f87c00ff0ff87fc00ffe1f0f8007ffb87d98708b8c0003180f01f800000003c0f800000f0f800000003e1f0000000e000d800000000c7c00f0000003f0fffc00007ffff000007c3fffc0000ffffff027f01ff0fff3f3fbe73ffe07fc0fffc3ff0783ff0ff07f83fff03fe0f07ff80ddf8e6780effff07bff3ffffffc00ffc3ffff83ff0fffff803ff03ffff07ff80fc78fe780aff0707be73ffe007c00ffc3ff0783ff0ff007803ff03fe0f07ff80c478e678
  | 4 => 0x24707c7ce7f0fe007ff0fffc3f07fffff0f007fc3fffc1e0fffffff067f27ff0db8f8383180f01ff800f0003c0f800000f0ff803c0003e1f0000000f980d80005003838000000007800f00000000000000007803c00000000000000198000000db838383000f0007800f0003c00000000f007803c0003e000000000d980c00008b800003000f000000000003c00000000f00000000003e000000000c000c0000db8f8f8318cf01ff83ff0003c0f87c000f0ff87fc0003e1f0f80000fb80d98008b8c0c0318cf01f803f00003c0f87c000f0f807c00003e1f0f80000e200d9800affc7c07ffcffff87ff0003ffffffc00ffff87fc000fffffff8007fe607ff87
  | 5 => 0xeffff07bff3ffffffc00ffc3ffff83ff0fffff803ff03ffff07ff80fc78fe780fff3f3fbe73ffe07fc0fffc3ff0783ff0ff07f83fff03fe0f07ff80ddf8e67807473f380e700fe07fc0f00003f07800000f07f83c00001e0f0000001d802600040738060e020fe078000f8003f0003e000f078003e0001e0007e000186020600500f8f8018c001ff83ff000000f87c00000ff87fc000001f0f800003b8019800400f8000180001ff8000000000f80000000ff8000000001f0000000380018000dbff8fe7f8efffff83fff83ffff87fe0fffff87ffe0fffff0ffe07ffbe7f9e707473fffce7f0fe07fffffffc3f07fffff0f07fffffffc1e0fffffff1fff27ff
  | 6 => 0xfff3f3fbe73ffe07fc0fffc3ff0783ff0ff07f83fff03fe0f07ff80ddf8e6780fff3f3fbe73ffe07fc0fffc3ff0783ff0ff07f83fff03fe0f07ff80ddf8e67808bf00063e02ffe000000f803ff0003e00ff000003e003fe0007e000c060e0600aff0707be73ffe007c00ffc3ff0783ff0ff007803ff03fe0f07ff80c478e6780eff3f07be73ffe07fc00ffc3ff0783ff0ff07f803ff03fe0f07ff80dc78e6780000c0c0418c001f803f0003c00f87c00f00f807c000fc01f0f8007f220719870aff07003e70ffe007c000003ff0780000ff0078000003fe0f000000c400e600024707078e730fe007c00ffc03f0783ff00f007803ff001e0f07ff8004782678
  | 7 => 0xcbff8c07f8cfffff83f0003ffff87c00fffff87c000fffff0f8007ffa07f98708bfc0c67f8effff803f0f83ffff87fe0ffff807c3e0fffff0ffe07fe267f9e70affc7c7bfffffff87ff0ffc3ffffffff0fff87fc3ff03ffffffff80e678fff808b8c0c0318cf01f803f00003c0f87c000f0f807c00003e1f0f80000e200d9800cbff8c67f8efffff83f0f83ffff87fe0fffff87c3e0fffff0ffe07ffa67f9e70effff07bff3ffffffc00ffc3ffff83ff0fffff803ff03ffff07ff80fc78fe780fffff3fbff3ffffffc0fffc3ffff83ff0fffff83fff03ffff07ff80fdf8fe7806473f078e730fe07fc00ffc03f0783ff00f07f803ff001e0f07ff801c782678
  | 8 => 0xeffffc7ffffffffffff0fffffffffffffffffffc3fffffffffffffffe7fffff0affc7c03ffcffff87ff00003fffffc000fff87fc00003fffff80000e600ff8007403ff9c07d00007ffff07fc0007fc1ff0007fffc1ffc000ff81fff1f9f079f0cbff8003f80fffff80000003fff800000ffff80000003fff0000000f800f800024007c1c07d000007ff007fc0007fc1ff00007fc01ffc000ff81fff061f079f0400f8c0418c001ff83f0003c00f87c00f00ff87c000fc01f0f8007f3a0719870db8f8f8718cf01ff83ff003fc0f87c00ff0ff87fc00ffe1f0f8007ffb87d9870cb8f8c0718cf01ff83f0003fc0f87c00ff0ff87c000ffe1f0f8007ffa07d987
  | 9 => 0x8b8c0003180f01f800000003c0f800000f0f800000003e1f0000000e000d800010000f8400c0000003ff003c00007c00f000007fc00fc0000f8007f038701870340073f8073000007c0fffc0000783ff00000783fff00000f07ff8005f8067808bfc0003f80ffff800000003fff800000fff800000003fff0000000e000f8000500383f800300007800fffc0000003ff00007803fff00000007ff8019f8007807403f39807100007fc0f07c00007801f00007f83c1f00000f001f801d98061805003838400000007800f003c00000000f0007803c00fc000000007f198700070effffc7ffffffffffff0fffffffffffffffffffc3fffffffffffffffe7fffff
  | _ => 0
def WP2 : Nat → Nat
  | 0 => 0x746bebc8d5b3d5574a6eb6ab36d56b59cfccc56a35adb75aab4d56ae656cd5600e024202fef8e186630c840338e6739cecee667339ce30108861870f77f000000100003400040820108041108000002210111084800008844410204088032800746bebc8d5b3d5574a6eb6ab36d56b59cfccc56a35adb75aab4d56ae656cd5608b9414372a4c2aa8b5914954c92a94a630333a95ca5248a554b2a9519a932a90746bebc8d5b3d5574a6eb6ab36d56b59cfccc56a35adb75aab4d56ae656cd5600000001400040000108040000000000210110000800008004410000080030000746bebc8d5b3d5574a6eb6ab36d56b59cfccc56a35adb75aab4d56ae656cd56
  | 1 => 0xafd4553fab5eaaa9b5d96d56cd2ad6a73833fad5ea534cb556baad539ad3aad0cb3f00e1782179e48c369b31a39e31f0868837be5938e38cb987e3c879b879b0fefeff8bffdbe79bef7d3ccf5f7fff8d6d66ee717ef7d67333ef9f3717f487f001000034000408201080411080000022101110848000088444102040880328000100003400040820108041108000002210111084800008844410204088032800746bebc8d5b3d5574a6eb6ab36d56b59cfccc56a35adb75aab4d56ae656cd5608b9414372a4c2aa8b5914954c92a94a630333a95ca5248a554b2a9519a932a90000000000020000400008000208000108088000201082000880000086000000
  | 2 => 0x35c0ff3e87de8e3b73c965dedc61ce2f7977d8c5a6c71cf746783c778e47ae4034c0ff1e87de861b73c964ce5c61ce0f7977c841a6c71c7346781c3786478640402b00c05021514408269221229421508688052a1128a308a90542886128512035c0ff3e87de8e3b73c965dedc61ce2f7977d8c5a6c71cf746783c778e47ae40bfd4ff3fafdeaebbf7d96ddedd6bdeaf7977fad5eed75cf756fabd779ed7aed0bfd4ff3fafdeaebbf7d96ddedd6bdeaf7977fad5eed75cf756fabd779ed7aed001010074002418641082c330a08000729299118e8108298ccc1060c8e80b7800cbbf14f77a6d7becbdb7db75ebbeb5f6b6bb3fbfdb7aebadfdb7ebd9fbbb7bb
  | 3 => 0x3440eb08859284134248248a14414a094944c0402485145202481426044484403440eb08859284134248248a14414a094944c040248514520248142604448440bfd4ff3fafdeaebbf7d96ddedd6bdeaf7977fad5eed75cf756fabd779ed7aed03440eb08859284134248248a14414a094944c040248514520248142604448440feffffcbfffbf7dfef7fbeef7fffffddefeeef7b7ffff77bbbefdfbf77fcd7f08b9514772a6c3aecb593cb74e9aa94f6b2bb3b9fcb5a69addcb2e9d9fa9b7a9034c0ff1e87de861b73c964ce5c61ce0f7977c841a6c71c7346781c3786478640502baac054a155564a2692a932d52958c7cc052a15acb34aa94552ac652c552
  | 4 => 0x402b00c05021514408269221229421508688052a1128a308a905428861285120bfd4ff3fafdeaebbf7d96ddedd6bdeaf7977fad5eed75cf756fabd779ed7aed08b9414372a4c2aa8b5914954c92a94a630333a95ca5248a554b2a9519a932a90dbbfbef77eed7ffeffb7dbfdfbffbdfef7ff3fbfdffefbeffdf7fbfdffbf7fb0502baac054a155564a2692a932d52958c7cc052a15acb34aa94552ac652c55203540eb3c85968c3352c8659a94414a2b5955d0c4a4851cd6465834668c47ac403440eb08859284134248248a14414a094944c040248514520248142604448440746bebc8d5b3d5574a6eb6ab36d56b59cfccc56a35adb75aab4d56ae656cd56
  | 5 => 0x74ebffded7ffd75f7beff6ef7ef5ef5fffffcd6bb7efbf7bef7d5ebfe76fd760dbbfbef77eed7ffeffb7dbfdfbffbdfef7ff3fbfdffefbeffdf7fbfdffbf7fb0010000340004082010804110800000221011108480000884441020408803280000801416024c0208318140444820840630330801824208214430081182030200010000340004082010804110800000221011108480000884441020408803280024c0551e835e820931c964464c20c6073833c841a2430c3146380c1382438240bfd4ff3fafdeaebbf7d96ddedd6bdeaf7977fad5eed75cf756fabd779ed7aed08b9414372a4c2aa8b5914954c92a94a630333a95ca5248a554b2a9519a932a9
  | 6 => 0x9b94be372ecc2ebaf79149dcd96b9cae71773a95ced658e754f2b9759e972e90512baaf454a55d765aa6d3b9b2d5297ad7dd15ae95acbbceed5572eced2f7d201000aa00048004124200008810410808414400000484104200401024040404001000aa000480041242000088104108084144000004841042004010240404040050abbed656ed575e7ba7d2ed7af5ad5ef7ff0d2b97eebb6bed755abde72f5720244041088112800100482402040042010800c040200104100208040200408040000100400020104400028220208000508288010a010821088800408860085000000000000000000000000000000000000000000000000000000000000000000
  | 7 => 0x746bebdcd5b7d5575aeef6ab36d56b5bdfddc56ab5adbf5aef5d56aee56fd560746bebc8d5b3d5574a6eb6ab36d56b59cfccc56a35adb75aab4d56ae656cd560502baac054a155564a2692a932d52958c7cc052a15acb34aa94552ac652c5520000100400020104400028220208000508288010a01082108880040886008500074ebffded7ffd75f7beff6ef7ef5ef5fffffcd6bb7efbf7bef7d5ebfe76fd760502baad454a555565aa6d2a932d5295ad7dd052a95acbb4aed5552ace52f55208b9414372a4c2aa8b5914954c92a94a630333a95ca5248a554b2a9519a932a9000801416024c020831814044482084063033080182420821443008118203020
  | 8 => 0x74ebffded7ffd75f7beff6ef7ef5ef5fffffcd6bb7efbf7bef7d5ebfe76fd760000100400020104400028220208000508288010a010821088800408860085000cbbf14f77a6d7becbdb7db75ebbeb5f6b6bb3fbfdb7aebadfdb7ebd9fbbb7bb0502baad454a555565aa6d2a932d5295ad7dd052a95acbb4aed5552ace52f5520402b00c05021514408269221229421508688052a1128a308a90542886128512024c0551e835e820931c964464c20c6073833c841a2430c3146380c1382438240756bebfcd5b7dd775aeef7bbb6d56b7bdfddd5eeb5adbfdeef5d76eeed6ffd6074ebffded7ffd75f7beff6ef7ef5ef5fffffcd6bb7efbf7bef7d5ebfe76fd76
  | 9 => 0x502baac054a155564a2692a932d52958c7cc052a15acb34aa94552ac652c5520afd4552bab5aaaa9a5592d56cd2ad6a52822fad56a5344b512aaad531ad0aad08b9414232a482aa8a5110954c92a94a420223a954a5240a510a2a9511a902a903440eb08859284134248248a14414a094944c0402485145202481426044484408b9414372a4c2aa8b5914954c92a94a630333a95ca5248a554b2a9519a932a908b9414372a4c2aa8b5914954c92a94a630333a95ca5248a554b2a9519a932a90afd4553fab5eaaa9b5d96d56cd2ad6a73833fad5ea534cb556baad539ad3aad0746bebdcd5b7d5575aeef6ab36d56b5bdfddc56ab5adbf5aef5d56aee56fd56
  | _ => 0
def stateB : Nat → Nat → Nat
  | 3, 0 => 0x2004003
  | 4, 0 => 0x60140400d000000000180c028094000000000602c0a025000000000200101c004
  | 5, 0 => 0x181105c0303d400000060441400c0f5000000181105803025400000060141600c0f5000000181101c0007140000006044180980a5000000181104c0303d400000060480303c0d5000000180303c0e03540000006044220280f500000018050601c00d400000060480a03c0d5000000180a03c15035400000060441802827500000018110740a025400000060440a0840f5
  | 5, 1 => 0x181107c1800d400000060480500c0f500000018120600306d400000060440708c105000000181105800095400000060440303c15500000018110741c00d4000000601c1c08c0d50000001811004070014000000604429028095000000181601c00035400000060441e00c0f5000000181101c1e001400000060441c00c09500000018110480400d400000060641800c0d5
  | 5, 2 => 0x60441601c285000000181800c15035400000060441000c0f5000000181107023095400000060441208018500000018110481a0614000000604416028245000000181108018055400000060700303c0d5
  | 6, 0 => 0x60444607818029800018110bc0106003600000018110641800d400018110bc1602825600006044160f00303d8000181101c1802815600006044390581800d800018110600a070096000060580706003035800018110781802803600006044160600a13d8000181101c0a07023600006044180700303d800018110bc0101c0a600006044161000a03d800018110600a0001c6
  | 6, 1 => 0x6044070600303980001811048180700360000601c180281c035800018110281c00c0f600006044160801800d800018110581a06003600006044070600a10d800018110601c00c306000060443b0580303d8000181104c1802825600000018110101c00d40001811048070600a600000018050581800d400018110581a0600a6000060441802832039800018110601c08c036
  | 6, 2 => 0x6044200600a071800000060280f0380d500006044180283c055800018110581800c25600006044070600a041800018110600a00c156000060443b0281c03d800018110ec16080186000060442f0583d0298000182f0580a03c0d600006044160600a139800018110580a0000f600006044070780a03d8000000604417060035000060440a0f01c03d8000181104807060036
  | 6, 3 => 0x6044180c40a055800018110600a070256000060444405818029800018110481600c0f600006058070280f035800018110580303c0e6000060600a07003035800018160280f0c80d600006048050600a00d80001811048180283c6000060ec160600303580001811058180284d6000060441600c0f0a9800000060441601c005000060443a0580a03d8000181101c1e028236
  | 6, 4 => 0x60440a03c32039800018110600a040036000060441206031029800018110581802838600006044180280f0558000181601c0a08c0d600006044160f41800d800018160600303c0d6000060440a03c2b039800018110580100c0f600006058180280003580001807078180280d6000060442f0040a03d8000181101c1802845600006044120603c00d800018110603c00c0e6
  | 6, 5 => 0x60440702823039800018110600303c0e6000060443d0600a071800018180281c03c0d6000060581800c30035800018110600a08c15600006044120600a03d800018160602300c0d600006044120603100d800000060441e0600350000604416060030e1800018110603100c0e6000000181101c1c08d4000181101c0a03c0e600000018110500a03d4000000604416028095
  | 6, 6 => 0x6044180281003d800018110580303c256000060441e0600a09580001811058070b803600006044120602300d800000060441c00c0f5000060441808c03039800018180281c08c0d600006044010600a001800018110481802830600006044160280f095800018120581800c0d6000060441601c2e0298000181104818028236000060580a00c0f035800018110481800c0f6
  | 6, 7 => 0x604418070030b58000181104c070600a6000060442f0580700d8000181105833060036000000181106003055400018110600a08c106000060440a0f00f03980001811058070100a600006044120280303d800018070600a0380d6000060440a00c0f039800018110481800c306000060441800c30039800018110580a08c256000060ec160280f035800000060440a070095
  | 6, 8 => 0x60442f01c0a071800000060601c00c0d500006044160f40a08d800000060441e0280f500006044160dc1800d8000000604805060035000060442e0601c00d80001811080180280e6000060441601c0a0c9800018160600a0940d600006044160dc18029800018110580406003600006044160600a109800018110480106003600006044160f40a03d800018110b8180281c6
  | 6, 9 => 0x6044180281c0c980001811048180d003600006044160b80a03d80001811058030b40f600006044040601c00d800000060441804003500006044180282503980001811120160600a6000060442f0601c00d800018120600a00c0d600006044160100a00d80001818028030380d600006044160600a0a18000181101c040281c60000604416060030c9800018110fc1601c186
  | 6, 10 => 0x6044160d81800d80001811058040280f6000060600a03c0e03580001811058030b00f600006044160b80a0c1800018110100a07003600006014160600a00d800018110804c0600a6000060443f0581800d8000181101c1807003600000018110280f055400000060580303c0d500006044160600a129800000060441d0281c500006044160b80303d8000181106418028036
  | 6, 11 => 0x6044160100a025800000060440303c0e5000000180a0700f0354000181105804028236000060600a08c0e0358000181105c1802803600006044160280f109800018110580402800600006044160b8030c1800018110580707023600006044070101e029800018110bc1600c0f6000060441601c1800180000006044120280f5000060442f01c1e029800018110f4180280e6
  | 6, 12 => 0x60bc1601c0a035800000060600a0540d500000018110281003d400018110581c00c0f6000060441601c0a001800018110580303c32600006044120600a0b5800018110bc0a0700f6000060582e06003035800018110bc1600c30600006044120603500d800018110580303c2b600006044160600a12d8000181111c1e0600a6000060582e0600a035800000060441200c0f5
  | 6, 13 => 0x60bc160600303580000006048180280d500006044160600000d800018110281c03c2b6000060443a05807029800018110100a0001c600006044070781800d800018110482e0600a600006044160600a025800018110b8180280e60000604412060030b580001811060030b40e600006044180f01c00d80001811058410280f6000060441601c0303d800018110100a0700f6
  | 6, 14 => 0x6044160b80a095800018110fc160280f600006044070281c03d800000060481800c0d500000018110580400d40000006060030380d500006044160f81800d800018110281c03c32600006044120600a0b1800018110482e060036000060442e060030398000181105818028496000060443b0601c00d800018110100a070096000060441601c2300d800018110100a070236
  | 6, 15 => 0x60443905818029800018110481800c2c60000605818028320358000181106031070036000060443a0581800d8000181104805060036
  | 7, 0 => 0x181105818028030b1c00018110581802825601811058070600a071c00018160600a00c0d6018110582e0600a00dc0604447058070600a700006044070600a039806044160600a00c2d7000060441608018029800018110ec160280f6018110bc1601c18029c0000006044040281c500006044160041800d800018110600a070236000060442f004180298060441606035028037
  | 7, 1 => 0x6044180c40a0398060441601c180283c701811058070600a00dc06044160600a07003700006044160f418029800018160600a03c0d600006044160040a03d800018110600a0f00e600006044120600a00d800018110600a00c0e600006044160280f0398060442f058180283c7000060ec160600a0358060442f0581802803700006044160280f0a98000000604418070035
  | 7, 2 => 0x1811058180281c08dc00018110582e06003601811058180283c00dc06044160600a0700f700006044160b818029800018110581800c2d600000018110281c03d400018110600a08c0e600006044180280f03980001811058180d4036018110ec1601c18029c060441601c460600a700000018110580303d4060441601c1e0600a7000060581802823035800000060441e0600a5
  | 7, 3 => 0x1811058180280303dc0604416004070600a700000018110481800d400000060441800c0e500000018180281c0354060441606031028037000060442f0581800d8060441601c180280e70000001811048180294060443b058180283c7000060441601018029800018110581800c2c6018110ec160600a00dc00018110bc1601c0a600000018110600a055400000060581800c0d5
  | 7, 4 => 0x18160280f0354060443b0581802823701811048160600a00dc06044160600a00c0e70181105818028030c1c06044160600a0f0237018110ec160600a03dc00018110580706003600006044040600a071800000060441802810500006044160601c00d806044160600a08c037000060442f0600a0718060443b058180c40a701811058180283c03dc000181105818028326
  | 7, 5 => 0x60441601c0a03d800018110600a07003600006044160281c03d806044160600a08c0e701811058010600a03dc00018110580a03c326000060443b0581800d800018110580a03c2b601811058180280f039c00000060440a03c0e500006044160603c00d800018110bc160280f601811058070600a095c060441600418028037000060443f058180298000181101c180281c6
  | 7, 6 => 0x604416060030c1800018110581808c03600006044180c40a071800018110e8160600a6000000181105804029400000060600a0380d500006044160f818029800018110ec180281c6000060441601c0a08d800018110581800c0f6000060bc160600a035800018110581802800601811058010600a08dc000181101c1e0600a600006044180283c07180001811058180c4036
  | 7, 7 => 0x6044160283c03d800018110481606003600006058070600a035800018110581800c0e600006044160280303d800018110600a0700f6
  | 8, 0 => 0x6044160600a039800018110581802823600006044160600a03d80001811058180c40a6000060443b0581802980001811058180283c600006044160600a00d80001811058070600a600006044160600a07180000006044180280e5000060442f0581802980000006058180280d500006044160603502980000006044160280f500000018110600a0714000000604416060035
  | 8, 1 => 0x1811058010600a6
  | 9, 0 => 0x6044160600a5
  | _, _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x3956127d
  | 4, 0 => 0x8960dee67dbdab865cce4d1d07192113
  | 5, 0 => 0xeea4957de8eecc42e8d4c3d4e73a097ee44a128ee41bb460dbfcdefad8593589d7c1e842d60ef806d58b8ac6d13e2863d0ac1c6cc46cb05ac3b6c11dc1686c17bf9940dabde5f83eb801c0f79ccbe7b69ba39bf97f5f628b7c5716a373fb765a7323715a647b90cc5f5c1b2f5da54f8555ba63aa524404b6408055a93f3e618d38e148403813437133ecc795306a8bcf2f48886c2357ab6717628c010d32103508bf16b0
  | 6, 0 => 0x428bb9d6424f4cda418c66554054fb1e3ffe5c113f86f64f3f2ee88b3d547e443cf88b0f39cc6a88390e7c4236413da434c1999f33923d9830df00bd2ee993d32e9951d22e7a839d2ddb8d832d3645902bc15fc82b23c16628ef78672878e58926a5f91a266a3d492650a2d9256c91a62291d6e62079f1d31caea9831c2cf9ea1b5ef51b1b0523431aae843619f6dd6619804a881951ec5a1643b0b014337d1413d6711d1305704312dc165c12943a1611b8c4b10fb92c860f1c577a0dd10ba50d6709d90d1b6eac09e9c73c079f51210795a23906a35d11065d408f05af676305957cec03109c4201f4204d01ce35fe01794eb80118990501107789001cb9cb
  | 6, 1 => 0x84b07c93822afd81805d9e33800fb3f57fb522247e84d1817d0004b27b188a2b7b163d647affdf657a4838957552dd127484d84373f6e1a273775b6772be56cf722d14947137e4896f6aaaaf6ef2394e6ef06ba36e883e246e2266d46d71f5ef6bbead536bba1d3e679f24b5658d06436559797a6557abcf647ec0666298aeb6621f912d61caa9e76155f4d3611a39025ebb60145966ceca58ffeee25858eea5581556af57a1fd00578aa971574751e0565f96bc55c7d44055c35b5b540c8fb1531df6735041c41d4e7c96db4df1e99d4d0f11dd4c5618fe4c3ced894c0131b84b4554514ad78ea84aa49ccb47c9e20b47844dd14546757a43652a5c4297258d
  | 6, 2 => 0xcf531776ced99953ce29286ecddbfbe4cdc3511ecbe89115cac9eb7fc9c069dec8181c76c70cf3b8c6e5af1ec6c952ffc6834e2cc60ede4ec2920352c1a75002c186a092c1843ef7c16b9431bfbac0d5be7f5ca2be4ab59ebd2763f3bc64ab0cbb223ec8bb0d99ecba1e0149b9102124b8aff099b7cfac43b55dee1ab558667eaecafc4bad3a9934abc52e46aa00546ea5cd26f0a4d324dba2a0a809a1c7be7da1797b24a04e48899f98ee809f8043ba9c7d4a9299ca514999b1f50196a1da739576a57d93c0494992fd899b920adc2591c3e47c9189ebcd900e163f8eeaad018daf1f5a8cd72fda882b24a8871b5fd286c84c8686a716cb86a5ccae8675566b
  | 6, 3 => 0xfcc480bbfb8a48f8f952df4bf6f5f6b1f6762198f63de1a7f633ec3cf58b1dedf5767911f4dfa947f42a4f3ef411a478f357360df2cc9b44f1f18924f12d763df05f716ef0136cdfee869942ee04de94ecb52eb4ec8dc302ec015e24eb46e973eb03b281eaf3f922ea734bf1e87230fce828f7c1e794b669e6fda045e6c6b19ae5cfdc91e501d7c2e245ca5ee1e2ba63e05d71c7e0360615dffe887ddf560c6edf3c0400df359b20df00dcdaddb393fadc371cbddbe25a49da95f93fd983815bd6e4762bd5daf1d8d5ac3848d39ee31cd0fd396bcfa79e22
  | 7, 0 => 0x8e3626dc8dc42a9c8ba5ff298ad7fa5a8a27897583b2ced582c7b40682739243820d3f557dfb3d837d829ffe7bb921dc7b43716676c4de5f761c6250750e822b74e5a8cd715c4f216f02a282688debe067c38f4d65feb57564ef7e506489a7005831ea1357134f0f56c30d115220dfa74fd677064f3d94e94ec02ed14e093d2c4dae920c4a823e2d47ca721046a29b6942a42db5426871e4413eced438fe65b937149e6b3646999c35ee367b30ee1f652f75bc6e2e3653482b28d9cb2a869f2b2727c11e239d85bc22223714207d216d1ccaee631858b8ea11c63547116d54b70fe78ab40a3db14909b5eef30943568806d5efaf04384bd10382aed80281ee51
  | 7, 1 => 0xfdfce265fc535c25fbfcbd18fb855756fb451648f7e08ee4f581b5f6ef1f4487ed5d36ddecdd61c4ea918f6aea78e4a4e9be7639e4edd96ee31c6ee0e2c7879ae2689e50e16af2ade0879c55de9037edd8ad0a8ad8442f93d6c4b1f3d5f53e6dd59cdb4cd53703fcd42fdf68d41ad426cfd4d224cc423204c8df470fc540d97fc3940340bd30932bb424807db2448ef1b1897ef4b174da18af776150a9867ecaa7c1fb67a6f3f698a0f055389d45afe69d2ec1dd9c5bd2ce9c34671c9b3a65079b33fc279a8de3c997e0bb5092ab69d690edf2f99019352d
  | 8, 0 => 0xfd3d2fdbf1ec9782e58684b3d92ec7c6ceab6fbfc63c1250b9fb436cb743774f92c312fa919b3c53813f3a86792ef4326b75c2574d7a8f3b463db73220eddf570bd4d80d
  | 9, 0 => 0x23c1839
  | _, _ => 0
def CV1 : Nat → Nat
  | 0 => 0x35161ac008281a6dc1a3cc0a4bc0067c2a4281a300000000002c003e800674006540a6081a8980069400681028581a6b000300000901a6a40030000000000000004c0a3e80a55c0064c006a00035c00654006b82a16d02244006600a32c0a5a81a60c0033c00300000740042c2a1982a1641a5f000854003681a82c2a20000085021a00a6600040000000000a4004300a8141a13c006f00046c006e400614861
  | 1 => 0xc40068c00300000942a3e800300000280030000000000f80a8400a2ac0a3e40a204004e01a400000ac0a3281a1dd021b40067800691021541a6580a30c0a6f81a4dc827300a300000c82a1ac00245022441a65c0a6b0003d9028d4002200038000894005c8823fc0a5240a454823f0005d90217c0a6780a3680035c003d400280822ec0a14c0a6f4006d8004481a300000482a2340a8181a1d400600000
  | 2 => 0xf4823441a4b41a630003cc1a3440a8ec1a5bd067d81a66c8235c86400000782a85c1a6640a6cc2a2fd02800000000000000071021000009c1a6f8006000007c0060000098006b80a600000c400600000180a6740a60000000000d40033c3a2002a100000842a3b08230000000000ac006c81a65c006d400339061a40a3c00a62c001fc006400a1880060000064004f4004a80a6e4006000007c1a120003e4008
  | 3 => 0x15021140065c003f000400000d400400000841a40000030823701a1bc003ec1a6fc0a1000002400800000701a64c1a6140a41800668004d000300000b40a478006e102800000b4003c4001081a6ac00300000bc00600000a88640c008b40062000860006a80a4c0006d000100000bc00600000301a3ac0a8e800344003040a6500a6c8006280a651021e41a8b0003080a410008280a1c4005641a695822b41a6
  | 4 => 0x78006d82a82c001b02a240006680a4d4006000008400618005d41a8c02a1900081d162d80a28400530823200082c008080063c1a684001980a1a1062680047000300000e41a68c1a100000140a6d0008341a4f80a458003681a1b80a8040a840008540a500000ac1a6f4005782a4b8008c0001000008c2a300000e40a6f80a6ac821dc0a671922681a8080060000078003f4004d00a161021801a8000004c0a4
  | 5 => 0x19028d8008641a87800800000900a4f41a2500a800000941a564862000002c00500000301a400000ac00800000800030c0a42000300000480a670006080a1900a4100a4481a4f80063c004340038c004580043c00100000c800864006740a8980053c0032400588008840a4400a3e4003f8008102a2700060c0a444006700a68c0a108006181a4cc0040000514006580a6680064c00300000b40060000024008
  | 6 => 0x9c006cc0030000008006480a1240a4d01a7bc0a3701a4800a4680a3c80a1dc0a4b400600000381a500000580a6740a5dc002280a8f41a5e4004a4003b40046c006ac2a304006a8003a81a2000060000600000100a528003f80a4841a1ec2a13c0a3e00a30000000000cc00600000c41a4bc001fc1a1181a5300040000050006200a1c81a47c00500000ac0a615061881a1300045c006882a3800a6b80a2480a1
  | 7 => 0x7000620005380a1000002d0226c00334006f4003500a500000500a63c0088c0062000520006780a4881a5e00a88c1a6f082758006700a500000000005000378003f81a1d4005902a3a81a500000f000600000f80a6900030000048002cc006500066c006582a4890270000084006500a8000003c00400000380a6780044506180006803a1082a1f80a660008bc006b80040d168501a70000040006480061c1a3
  | 8 => 0xd40a2cc0a3d41a5b4005fc004cc0a58000614006a00a32102800000580a36800600000b4004f00a40000044004040a5f4864001a838002640a2a486100000cc0a66c0085c003d8003d80a6c0003782a738006140061c0a62c86294006440067c1a5d0823e01a3980068c001900a8000004c0039c004cc00534006e4004200063400391161240a614004181a588003dc0a500000ac0a8402a81c003b400100004
  | 9 => 0x201a6400a5c8006681a3b40a30800400000582a4000007c0085c0a670002000000000000000f800424005340a1cc00600000e8823a80a1181a6b4006cc1a8e02a8700a10c3a2040068516838005481a6840052400100000b800808006441a1000a4b00a5580031c006000003c0069c3a2480053c1a4e81a5d42a334862c000459021811671c006981a3d8006ec00698004c81a1e42a1540045400600000d1067
  | 10 => 0x81a5a10215000678006b0002a81a480006a000888006bd0213c0a288867380a3dc005201a8341a6d4004500034c0a13c006b000668006c40066c00300000f00045400400000000001800100001a5021701a5741a500000c82a2300032800500000ac006a01a3000a65400574006f0003ac0065d021ac1a5380a3b0006f000400000a400600000040041800300000bc1a610006b0864041a4502a1e80a8ac2a4
  | 11 => 0x38006c40030000000000f00061800458006400029c00540004540052c0a1c4002b0003fc1a878004700055c0a1c902110864b40a5b10227c0068400868005d81a624821cc0a1300a170008881a1f40a5a00a3b4006101a60000000000e80a8a1a22f02a1c4006780060000035022ec004500011000388006540a28000484004fd16100000341a400000a01a18c1a2341a20c0a60000008823c5022a400600000
  | 12 => 0x302a300000bc1a6000002c0a39000405061a40042400110004c42a3a0823000000000044005f4005480065c0087c2a3201a68c004e4006240069c004c40a8200a6180a26400564003940a290005d80080000071028f800800000f8005480a2340a17c1a5b01a4f80060000008823e00a1941a60000000000f4004680061400858003781a8100034000370004d81a80c00700000d80a149061301a6b0003641a6
  | 13 => 0x88861b80a6680a650003f400198003c80024c0a4dc0a2f800800000041a8e4006180014c0a2341a5040064c003541a688006182a3c01a41c0a4a40a5901a3b8006fc0061c008f40060000028006c400638005b00063c1a87c82300000201a3582a28000614006400a2e80a25d82200000000007c004742a1408628c82300000743a7c0004000a4341a4000000000088005480a21800600000000000000000000
  | 14 => 0x7c0a44800600000880a864002b0008900a4202a8b81a4ac006f40a10000090006a01a8c81a48c0a164008000006800378006e8006e01a29c006c81a1f80a34d02100000a81a6281a610004980a69d027600a300000780a2ac0a2200a3040a74400600000d00a6b41a31c006500a3800053c1a700000101a6d80061c0049400400000280a508006fc0a5801a6dc006488237c0a6900065c0a34800630006
  | 15 => 0xf000345a223000364004542a15c003a8006c00a10800660865f80a8e8006141a124006f00a6541a2a9021000002c003000000c0a8b02a1bc0023c8614000100000bc823900a600000f400530005300056c0a8f8007d02a88c1a678006c0003600068c2a214006fc0a2f000300000f41a6681a600000d4006002a2701a1ec3a130002000001c0a1fc0a410004000004c0a1741a274008180a4900032c00800000
  | 16 => 0xa00041c0a4440a1c01a68d0213c004fc00400000280060c006801a18400400000e08234c008300a5402a318008100a6380a100000e10289c867681a5a00a5f800638823d00043c003380a50000000000d81a545028b40a8c02a198006711673c006a81a4cc0065c00300000b81a1b00062c0a294003a80a27800840003b00044c006a4003cc861b40a34c2a4300a6f01a8c80050c1a23c00674003
  | 17 => 0x780068c0a4bc0a69c003fc821f00a4140030000000000c81a4f40036400629061741a17c0a6902a2181a1802a81800400000f00a368006880a83c0a6e4006a40064c008601a8cc0a40000080006e40a8380014d0216482500000ac2a1bc006ec0a1602a18c004000007c0a6500060000054003740a800000b43a2583a2ac0a8580a24c0a8a8003b81a8a8006980a3a8008bc1a86c0a454823840a6b43a100000
  | 18 => 0xa0003382a8dc003300060000050004000001000570003b40a2a0001702a800000c0008b00a7780a8f9022f01a2d800100000000004c1a844003d00a1f10210000070003b4006e8006601a8880080c1a1301a35800600000c8004a4005980a6e9161d0004d4004cc0a8500060000000000f41a4d40a50000000002f000860004041a18d021f8006381a59c002bc003c8001b08231102800000f40a648006040a6
  | 19 => 0x48006dc1a80000058003b482384006380a174004bc86150003c4008d4003340a6e8003e40056c0017c0063c0a610006000006c1a60000084001900a200000ec005d81a854821f112224006a40021c0a300000d8006c4005c0006c41a43800210006581a530001781a5582a8a80a5f80a6a80a100000481a420004340065c1a1dc003f0008201a27c006882a7281a4e81a2000007800500000c80a60000000000
  | 20 => 0x680a424821d03a1741a66c2a4c00a435021f02a4a01a380004f1163042a14c0a6b80016902104006ec008101a5d00a544006881a6a81a500000a81a840004640066c002cc003000005c006e400200000100064800604006b800600000000006400800000340061c0069c003900a6000006c006580a8c4861180a65000668005942a2cc2a400000100044c002b8008f00047400514001190276c003c086544001
  | 21 => 0x8c003a800500000e82a4000008800200000100a110006540a6542a314865bc1a6a4006e000418006c400690823281a4101a3b8005d40a61c0a3500058c0a6fc0a8301a661062a80a4281a3f00040000094005f01a64c00328003900a5ec1a40000064004901a3801a1e01a6e8006380a8b0823180a20000064003180a6000009d0224c86424002cc006bc00300000bc008281a20c00614823280a6ac003801a6
  | 22 => 0x780a8f81a6c00a68882500000240a3e8006000000000034006f81a62c0069800300000000007c0a1d8005d0823f80a2700060000000000610219400388008b40a6ac1a30000034006fc0057800884005800a6141a5c00a10000001822000008c003341a5f4006000009c006e4001ec2a1e01a68c3a2740068c1a60400300000000001c00800000ac006d4006300034400869062cc0060086490003b4006
  | 23 => 0x7c0a1ec2a4e80036c006680057c0082c00330002641a54c0a3081a6e4003d50210000000000ac0020000070001b116100000b0003b40a1d81a248001a000684003b08651c00874001e800610003ec005441a8540a600000c10288c823402a3900a20000000000380020000090006808650000058003c400834008741a2000000000090004581a3b80a304005f82a35d028340084800408008e4006710288c003
  | 24 => 0x100041c1a83c0039c0a52d163c00a780006381a204003bc0061c2a2000008400600000380a584003400a5bc0a428006bc00820006d00a6e10213000600000e0006341a8680060000000003d4861e0004780a3382a1a8861bc001580a2180067c1a2f4003300066c8239c0a3840a50000034008ec0a310006d4008000000000000000d40063400690006c40038c8656c0a68400494006c8006040a5f400834006
  | 25 => 0xbc0a1740049c0a4000002c004c40045c004f502140005981a648006380042000600000d0006880a2880a1100a56882145021700a8841a2340084400364001d01a29800400000700a60c0068c00225162dc006542a2681a2840a5cc0a400000000000000000000000000000000000082a3443a2080a10000000000042a800000740a1fc0a1ac00300000c4006f40055c1a1a4003241a415162380065c0066c004
  | 26 => 0xc4006f400800000c4008000a1881a888006dc008000000000024003382a8bd121541a52c0064c006941a30800800000b8004240a15800300000f00053c001380a4000009c1a6b41a6a4823c800300000dd061481a6340a4a80049c0a2481a19082239021d4006042a1a000614008d8006b40040000000000d40a5180a1cd022180a50c00214008700a1041a40000058006282a1380050000000000180a200000
  | 27 => 0xb4004d9028000005000644006f80a400000000004c006b40062800600000d800600000680040000000000308234c0a400000b000420003d40046512100000980a4881a450001000000000000000000004882300000f800600006442a1a00017c0042902724008b400100000d80039c006402a1743a2880a4580a85c0a6400010000008004f8006fc0a5f8004a00a2941a600000d80a52c006701a6840a288006
  | 28 => 0xbc0a1cc1a5b8002700a5700a5d5a2200000e40a51c006040a66902204861a81a5d0005f00a6780a4200063c1a67c1a245127940a60000081061900a400000840a5001a6ac00110002d000800008a0006343a260004b82a4d01a6e40a5ec0043000848006a00a6880a444006200a5a8008d40a3ac0a3ec004b40a554004280a31400658006c88613c003d81a6ec1a500000640033c2a158861580a33000364823
  | 29 => 0xe400680823402a8a800504004540a184006500085c0a38c0a510006d80064d168600a6f40a3b082508004c41a500000f80a15c1a1001a6c41a3b000400000800a8780a6c40063086400000e81a114001d8006a0006000005c0a450006100a8a502100000a0006c8003c08239000800000481a8c41a490004bc0067c00624001a4006e9022a42a8f40a1000005c2a8640a3000a17800870006d80a60482564006
  | 30 => 0x5c0a57902800000d4005dd0222082139168480064400300000380a5700068c0065000600000680a8dc00354006d0004000000000080002b000500000a81a3ac0066c0a57c00500000c00a6000a448004000004000668006000008c8239c004900041c2a300000a40a3fc006fc0a8c80051c006401a37000810821a01a4a4004fc2a74c823bc0069400644006c8823cc82300000cc004cc0066c0a2b4006bc004
  | 31 => 0xbc008bc2a8310229c0057c002cc0a8c1161000000000024823dc003340a5b8823040063c0a8f80047c006a41a5440045000300000f0006080a334003480a64c8617000650005d02a100000b40043000400000000a4e41a2a0004690220d022dc00610004c40a53c2a494002240a3c41a82c0054082318003181a2a40a8000008c003fc0a6f8008cc002c00033082330004d40a868864e41a1a00085102200000
  | 32 => 0x8c003780a1d11218c0063400598006340036102100000e82a704006700a5c00040d061a80027c004f80062c00300000100031800600000a40a698006480034c00600000000009c0061c0a8dc1a63c1a698006f0008fc3a2840046c2a334006780a464005f502800000300040000000000c9021a80a5dc003b9161f000638865700a424003d4006480062c006e40012000300000e80a3a80a4dc1a6
  | 33 => 0xe00a5100a418006cc00664005cc006140a77c006301a6c0008001a1e00a32c0a52c1a600000380a2040a600000ac00600000e40066c004f01a1d800614004b40a1f0002000000000000000280080000059127d086100000c8006142a3bd02200000dc0a1d4003501a8440a31400880006f502294006dc00800000bc006800015c0063482350006a80059c2a32000318006640053c0067400424006f01a108004
  | 34 => 0xbc1a58882200000200a5201a86400600000500a2340a10c0a8000005c1a514004e502100000240065400680004280a3e01a7701a80000000000cc00600000a4001081a6940a8181a684003fd061e400400000901a65c0a400000c80a8e8006540044c8230400880004d886100000a0003a50285000375062f8004d4008401a501021242a2e80084c006e40a510006342a1bc003b41a26c0a2
  | _ => 0
def CV2 : Nat → Nat
  | 0 => 0x2002a40827c0084381a400840871e95000a7fc0028081a0029500191a1141a27c00180811001001820000000000c01800824800840820000000002000180822b32a40a27802240878c01000813c02801824402a408132a4180a20000000001c01001813402201879000180810c00281810000000006402811410000000009aa4380a2700294081c802a40810c0018081
  | 1 => 0x40018087780028181ef01148611500381a12002a08423280802a1000000000a000280811c01a0182580220847f802802817c01001811400180811c0059001640114381000000000780100181e002150077ea4180a23838281a71428180a1d00018081000000000880280181b0001808255a1140a20c0100381b402a40827001000815c38180a2680114182
  | 2 => 0x1402a4082000000000aaa4180a24c01a1142b80180082ac010018262a0840a77c02a40819c00281828002240859c00848011c00180859802a08411500380a19c0100081640018081d00058842a401001828ea5800a20000000002802811416581001a23b15000a10c01008078400841824c0224085f002a40810000000000000000009002a4081380028082
  | 3 => 0x7681802a2380295001780018081e80201147a40295002b80028081a00290082340100087680105001040084387000000000ab32a40a2c002a4081c402950012801143810000000000000000000402a40810000000000000000005180180a2ec0018082e00115001db32a40a17438281a1000000000db20840a16ea4380a1b800281816c0100187ac0100081
  | 4 => 0x500104081d800281817c02811414002240870000000000000000001100848217c0028081100080282ec0028081f802a08410000000006400280820000000000c02a4081000038281c40038082700100082700028182e301148629ea0841a79715000a2e401000810800280815c0295001840100801880100181bc0100082b80084805300038181000100182
  | 5 => 0x600028182af2458861c001000822c0028082d00059001b86a950219c6a95021e401808021732a40a13500380a2f316a0861000000000000000000200295001c402950010002950016280382a18000280874c0295001940224087e401000810802a08412c6a950229802b0842106a950224001141819402a08413c38180a150010008154010008156a4380a24755a00a2
  | 6 => 0x280100081d224180a70000000007802140879802a4081b5a281162b726900a2db06a01a1600028182900028081800200287a40058841c002a40810802b00829402a4082b732a40a2000100187500295001000000000fc38280a78002a4081f4021500726a4380a1a80018082000000000b00224085000000000c002a0841786a950214c0038187dc0058841000000000
  | 7 => 0x400380821002950010000000007900180a78a80280a70000000003c0059002b80294082a002a4082a40100181780295001ec0114387c801140812f00280a26402a0841fe95000a732a4380a1200181002040028087c802a4082fc02a0081000000000f40294081000000000f8008008756b2a0862ac0280281d80104087bc0028187
  | 8 => 0xd40038082c00295001040100082400028187840224085980018081680038081bb32a40a20000000000000000000000000008802a4081c2c5001a7a40295001b70114861e400180824400280810000000009438280a20838281a2300100081540295001d40100181ec00590013732a40a2ef54280a14402a48412401140823402a40817c0224085da24180a7300038281
  | 9 => 0x740224085c00018081c40038181100280181fc02a4081bc0114841e00100087d802a4082000000000cc00842810ea4180a10400180810002240859c00800829000800828001000825c02a4082ac01000810000000000000000002801a0802d800380810002150070000000006d00180a16aa4180a2dc02a40810000000003c38280a1f80038081780104381400018085
  | 10 => 0xc680281a7000000000200028082040224087400084082400295001d000180851aa4180a18c01041810c02240851c02950010000000000000000006402a40820000000005001a0082c400382827aa4380a1440280181ec0100841b00059001000295001000000000f40205107e400840815b15000a19100848213f15000a1dc02a08411c0100081800028181d80180182
  | 11 => 0x2401148429000180811402a0082500280282ac02a4081000000000f002a0842d00018081c000280810000000005801001811801001814900180a24800281812800180823802a40821801a01820000000000000000007320843a1140104187cea4180a1000000000f801008411801150011c0084287e8028028100000000082a5800a2d80180182d00080381
  | 12 => 0x1402940826402940813e81148678c0290082d90084821d80110081050084822000000000400100801a400490070000000005028180a15800803872c0048847e402a4081a801a00820401140818c02802816c0100841e00084187c402a00814401801827c0190082c401810428001148478c0028182bc0084282e8029408164001808142a6900a13c01001828f26900a1
  | 13 => 0x7c02a08419802900823401008418c02240875c01008420c0059001aec4280a7000100182000210087100100081000000000440220847c802a40812800380870000000001c02a4082000000000580084081ec01050071802802820000000008c0295001a402150077002140874b54280a272a4180a2000000000000000000000000000940100387d40100081000000000
  | 14 => 0xd402a4082580224085f438180a1840224087900084802ec01003815c01001872802a4082f624380a7d402a4081d00028082b40280281ac0100181000000000780100081480018087f400382871c02a0082ac02a0181b001008026c00180852400280822b54280a1000000000640180082ac02a40819d00380a7d828180a77c0038087100028182a40100087f80110082
  | 15 => 0xbc02802816b00281a29800180821002802820002a4081fe24380a7180104081a2a4180a2d900381a71c02a4082b80038187f800180816c0058841840018082f46a95021000000000000000000000000000bc01008471c0028082e859001a72c02a40821320840a1d802802818c003828249a114862c400381810000000000002b0082e800802813f32a40a2900084181
  | 16 => 0x3401001810802a4081000000000a900180a14f20841a18c0018081000000000780038182000000000400100081fc00180824400280812c01050010000000007028180a25800841810000000003c0100082000000000ec00848071c0100081ac02950022402a40828c0295002000000000f801148416c0200287000000000c038180a77c0104082d402a08410300281a1
  | 17 => 0x72a4180a2a320840a14802a40816100848273c02a4081200100181dc02001877000800810000000002300280a2000000000b801041821802a4081d40018082cea5a00a2800180282fc002818136a4380a1c40295002a400380819eb2240a70000000004f55a00a29038180a21c0084081fc0295001d80028081e40295001ea00382a7cb00280a1000000000af26900a2
  | 18 => 0xb80224085000000000b00100841040028181a001003810000000007c0224085000000000a402950010000000000000000000000000008980280a2f100180a13ea4380a19700281a2b869001a26401000816002a0841ec02a40821720841a10402a40810000000006401003821100180a27c00281810000000000000000009c00840812869001a16c0295001800104801
  | 19 => 0x2c01001820000000006001100878c0038081d001003812a80382a12c02950017801158024000180855002a40815100381a1b500180a19c0028082000000000c401000826002a08410038180a10000000000c02a40817f0114861000000000f400588424c0038082640084801c724588623002802819c0100181f402a4081380104387f6a4380a116a6100a76c0295001
  | 20 => 0x4aa4180a1680100081a900381a2bb26b00a2880038182ec0018087dc0028181d401a08420c00280810000000001c02940821b15000a12402a08410000000008801a0182dc02851018402a0841a002a40817438280a10000000001002150070000000002c02a4082cc0100082080100182300295001c580281a22981000a26c00802876069001a10000000008ea4380a2
  | 21 => 0xb038281a1940084281340295001a801000810000000000000000000300280a1f00018082900018082d30114861e801001810000000001c02950015001041815800180879715000a10000000007715000a18c0281142d802a4082000000000440084381440018081d800280829400280870000000002001000878802a40814c0038281400028087340028181580295001
  | 22 => 0x7c0028081780100082000000000200295001b00294082a00115007b80084381706aa08618802950019402a40820000000003b55001a1700224085b002940816001000810000000009001808420000000000000000007802a08416c02851019c00180827802900810000000001d00180a29400490077c5a150278402200875c5a1502752a4180a1000000000e40059001
  | 23 => 0x7c28180a2e00295002c800280816800281828c0114087580100081540280181c40295002b802a4081bc0038082b80294081a726900a2d46a95021300114082986a950211800180826c0100081000000000bc00380810aa5000a23f00281a1000000000d002a0841e00100187880100082080294082cc0028187a828180a2e40104182a802a40822402802822c0100382
  | 24 => 0xf80038181e00018082980200187b715000a2140294082f40280281c402802813001148410000000003ea4800a1cc02a4081b00104381b402a4081e80220847fb20840a2000000000f801a00820000000000c0028081ec00180826000281873400280818c02a0842d80100082800280182a00100181fc0059001000000000580084281040028182180038082c726b00a2
  | 25 => 0x4350842a15000381827400590021802a4082d002a4081b802a4081e402a4082c40114187dd00380a1880215007000000000900100181e4002808254005900195a0180a22000588418400180816c0038281d00028081a40100181700104082
  | _ => 0
def checkCutByIdx (s : Nat) (ws : List Nat) (ci p bits : Nat) : Bool :=
  match ci with
  | 0 => false
  | 1 => checkCutK dom_L9 roots_L9 9 s ws p bits
  | 2 => checkCutK dom_L10 roots_L10 9 s ws p bits
  | 3 => checkCutK dom_m33 roots_m33 6 s ws p bits
  | 4 => checkCutK dom_m22 roots_m22 6 s ws p bits
  | 5 => checkCutK dom_m23 roots_m23 7 s ws p bits
  | 6 => checkCutK dom_m16 roots_m16 5 s ws p bits
  | 7 => checkCutK dom_m42 roots_m42 8 s ws p bits
  | 8 => checkCutK dom_m19 roots_m19 5 s ws p bits
  | _ => false
theorem checkCutByIdx_sound {u ys ci p bits} (hc : checkCutByIdx u ys ci p bits = true) : ¬ RunD dom_m47 (goal_m47 &&& dom_m47) u ys := by
  unfold checkCutByIdx at hc; split at hc
  · contradiction
  · exact checkCutK_sound (by decide) low_L9 hc
  · exact checkCutK_sound (by decide) low_L10 hc
  · exact checkCutK_sound (by decide) low_m33 hc
  · exact checkCutK_sound (by decide) low_m22 hc
  · exact checkCutK_sound (by decide) low_m23 hc
  · exact checkCutK_sound (by decide) low_m16 hc
  · exact checkCutK_sound (by decide) low_m42 hc
  · exact checkCutK_sound (by decide) low_m19 hc
  · contradiction
def cutHitH : Nat → Nat → List Nat → Bool := probe0123 checkCutByIdx CV1 2237 CV2 821
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_m47 (goal_m47 &&& dom_m47) u ys :=
  probe0123_sound (fun _ _ _ hc => checkCutByIdx_sound hc) h
def auxOK : Bool := mkAuxOK dom_m47 goal_m47 roots_m47 pairsG mpG WT WP1 WP2 stateB HT NN 80 8 256 74 8 0 4 6 cutHitH
def Z (s : Nat) := mkZ dom_m47 goal_m47 pairsG mpG WT WP1 WP2 stateB HT NN 80 8 256 74 8 0 cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem chk_0 : auxOK && span (Z 3) 1 0 && span (Z 4) 4 0 && span (Z 5) 41 0 && span (Z 6) 148 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem chk_1 : span (Z 6) 98 148 && span (Z 7) 66 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem chk_2 : span (Z 7) 52 66 && span (Z 8) 17 0 && span (Z 9) 1 0 = true := by decide +kernel
theorem aux_ok : auxOK = true := (bAndL (bAndL (bAndL (bAndL chk_0))))
theorem z_3_0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (bAndR (bAndL (bAndL (bAndL chk_0))))
theorem z_4_0 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (bAndR (bAndL (bAndL chk_0)))
theorem z_5_0 : ∀ i, 0 ≤ i → i < 41 → Z 5 i = true := span_ok (bAndR (bAndL chk_0))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z_6_0 : ∀ i, 0 ≤ i → i < 148 → Z 6 i = true := span_ok (bAndR chk_0)
theorem z_6_148 : ∀ i, 148 ≤ i → i < 246 → Z 6 i = true := span_ok (bAndL chk_1)
theorem z_7_0 : ∀ i, 0 ≤ i → i < 66 → Z 7 i = true := span_ok (bAndR chk_1)
theorem z_7_66 : ∀ i, 66 ≤ i → i < 118 → Z 7 i = true := span_ok (bAndL (bAndL chk_2))
theorem z_8_0 : ∀ i, 0 ≤ i → i < 17 → Z 8 i = true := span_ok (bAndR (bAndL chk_2))
theorem z_9_0 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (bAndR chk_2)
theorem zs_0 : ∀ i < NN 0, Z 0 i = true :=
  fun i hi => absurd hi (Nat.not_lt_zero i)
theorem zs_1 : ∀ i < NN 1, Z 1 i = true :=
  fun i hi => absurd hi (Nat.not_lt_zero i)
theorem zs_2 : ∀ i < NN 2, Z 2 i = true :=
  fun i hi => absurd hi (Nat.not_lt_zero i)
theorem zs_3 : ∀ i < NN 3, Z 3 i = true :=
  fun i hi => z_3_0 i (Nat.zero_le i) hi
theorem zs_4 : ∀ i < NN 4, Z 4 i = true :=
  fun i hi => z_4_0 i (Nat.zero_le i) hi
theorem zs_5 : ∀ i < NN 5, Z 5 i = true :=
  fun i hi => z_5_0 i (Nat.zero_le i) hi
theorem zs_6 : ∀ i < NN 6, Z 6 i = true :=
  fun i hi => (range_split z_6_0 z_6_148) i (Nat.zero_le i) hi
theorem zs_7 : ∀ i < NN 7, Z 7 i = true :=
  fun i hi => (range_split z_7_0 z_7_66) i (Nat.zero_le i) hi
theorem zs_8 : ∀ i < NN 8, Z 8 i = true :=
  fun i hi => z_8_0 i (Nat.zero_le i) hi
theorem zs_9 : ∀ i < NN 9, Z 9 i = true :=
  fun i hi => z_9_0 i (Nat.zero_le i) hi
theorem checked : ∀ s ≤ 9, ∀ i < NN s, Z s i = true
  | 0, _ => zs_0
  | 1, _ => zs_1
  | 2, _ => zs_2
  | 3, _ => zs_3
  | 4, _ => zs_4
  | 5, _ => zs_5
  | 6, _ => zs_6
  | 7, _ => zs_7
  | 8, _ => zs_8
  | 9, _ => zs_9
  | _ + 10, hs => by omega
theorem noCircuit : Lower dom_m47 roots_m47 goal_m47 10 :=
  lower_from_mk (by decide) (by decide) (by decide) aux_ok checked cutHitH_sound
end S_m47
theorem low_m47 : Lower dom_m47 roots_m47 goal_m47 10 := S_m47.noCircuit
def dom_m48 : Nat := 0xff00ff00ff00ff00
def goal_m48 : Nat := 0xaa00ef00a300ef00
def roots_m48 : List Nat := [0xaa00aa00aa00aa00,0xcc00cc00cc00cc00,0xf000f000f000f000,0xff000000ff000000,0xff00ff0000000000]
namespace S_m48
def pairsG : List (Nat × Nat) := [(12,8),(12,13),(12,14),(26,10),(26,24),(27,11),(27,25),(27,31),(27,59),(28,24),(28,29),(30,14),(30,31),(44,40),(44,45),(44,46),(56,24),(56,40),(56,57),(58,42),(58,59),(60,61),(62,46),(62,63),(12,9),(12,10),(12,15),(12,24),(12,29),(12,40),(12,45),(12,46),(26,8),(26,11),(26,14),(26,25),(26,31),(26,42),(26,59),(27,9),(27,10),(27,15),(27,24),(27,29),(27,43),(27,57),(27,63),(28,8),(28,13),(28,14),(28,25),(28,31),(28,61),(30,10),(30,15),(30,24),(30,29),(30,46),(30,63),(44,8),(44,13),(44,14),(44,41),(44,42),(44,47),(44,61),(56,8),(56,25),(56,41),(56,42),(56,59),(56,61),(58,10),(58,24),(58,40),(58,43),(58,46),(58,57),(58,63),(60,24),(60,29),(60,40),(60,45),(60,46),(60,57),(60,63),(62,14),(62,31),(62,42),(62,47),(62,59),(62,61),(12,11),(12,25),(12,31),(12,41),(12,42),(12,47),(12,61),(26,9),(26,15),(26,29),(26,40),(26,43),(26,46),(26,57),(26,63),(27,8),(27,13),(27,14),(27,41),(27,42),(27,47),(27,61),(28,9),(28,10),(28,15),(28,40),(28,45),(28,46),(28,57),(28,63),(30,8),(30,11),(30,13),(30,25),(30,42),(30,47),(30,59),(30,61),(44,9),(44,10),(44,15),(44,24),(44,29),(44,43),(44,57),(44,63),(56,9),(56,10),(56,29),(56,43),(56,45),(56,46),(56,63),(58,8),(58,11),(58,14),(58,25),(58,31),(58,41),(58,47),(58,61),(60,8),(60,13),(60,14),(60,25),(60,31),(60,41),(60,42),(60,47),(60,59),(62,10),(62,15),(62,24),(62,29),(62,40),(62,43),(62,45),(62,57),(12,43),(12,57),(12,63),(26,13),(26,41),(26,47),(26,61),(27,40),(27,45),(27,46),(28,11),(28,41),(28,42),(28,47),(28,59),(30,9),(30,40),(30,43),(30,45),(30,57),(44,11),(44,25),(44,31),(44,59),(56,11),(56,13),(56,14),(56,31),(56,47),(58,9),(58,15),(58,29),(58,45),(60,9),(60,10),(60,15),(60,43),(62,8),(62,11),(62,13),(62,25),(62,41),(12,59),(26,45),(28,43),(30,41),(56,15),(58,13),(60,11),(62,9)]
def mpG : Nat := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff
def NN : Nat → Nat
  | 4 => 5
  | 5 => 86
  | 6 => 115
  | 7 => 17
  | 8 => 1
  | _ => 0
def WT : Nat → Nat
  | 0 => 0xaa00ff00aa00ff00f3003300f3003300fa00fa00fa00fa00f0003000f00030003000300030003000ff00ff0030003000b000b000b000b0005500550050005000000000000f000f00ff00f000ff00f000ff00ff00f0000000fc00cc00fc00cc00fc00fc00fc00fc00ff00ff00c000c000ff00ff000000ff000000ff000000ff00ff00ff000000000055005500550055000f000f000f000f00ff00cc00fc00cc00aa00aa00a000a000ff000000f0000000f000f000f000f000cc00c000cc00c0003300300033003000ff003000ff003000aa00aa00aa00aa003300330033003300ff00ff00f000f000ff000000ff000000cc00cc00cc00cc005500500055005000
  | 1 => 0xea00ea00ea00ea00cc008800cc008800fa000000fa000000c800c800c800c800ee000000ee0000001100110011001100f000ff00f000ff00cc00ff00cc00ff000f0000000f0000000c000c000c000c00ff00aa00ff00aa00ff003300ff0033003300000033000000f300f300f300f300bb00bb00bb00bb00f0000000f0000000c000c000c000c0000000ff000f00ff0033003f0033003f000300330003003300ff00cc00f000c000cc000000cc000000fc00f000fc00f000cc00cc00c000c000ff00cc00ff00cc000300030003000300ff000000c0000000ff00aa00f000a0000500050005000500fe00fe00fe00fe00ee00ee00ee00ee00ff00ff00f000ff00
  | 2 => 0xfa00aa00fa00aa00ee00aa00ee00aa003300ff003300ff00fc000000fc000000
  | _ => 0
def WP1 : Nat → Nat
  | 0 => 0x550787fc1f01c03fe01fffc03fc0007f03f80fff81f8000ff27e607000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000e0000000000000003f8000000000000007f80000001e0000000000550787fc1f01c03fe01fffc03fc0007f03f80fff81f8000ff27e607000000000fdffffffff01ffffffffffffffc0007ffffffffffff8000fffffe07000000000feffffc3fffe3fffffffc03fffffff80ffffffc07ffffff00ff1ff8000000000aaf87803e0fe3fc01fe0003fc03fff80fc07f0007e07fff00d819f8000000000ffffffffff1fffffffffffffffc07ffffffffffffff807ffffffe1f
  | 1 => 0xf0fffffc00003fffffffffc000000000ffffffff800000000ffe000000000000ffffffffff1fffffffffffffffc07ffffffffffffff807ffffffe1f00000000032007fc000fe00001fffc000003fff800007ffc00007fff001f01f8000000000feffffc3fffe3fffffffc03fffffff80ffffffc07ffffff00ff1ff80000000000000000000000000000000000000000000000000000000000000000000000000fcffffc3ff003fffffffc03fffc00000ffffffc07ff800000ff1e00000000000cdff803fff01ffffe0003fffffc0007ffff8003ffff8000ffe0fe07000000000aaf87803e0fe3fc01fe0003fc03fff80fc07f0007e07fff00d819f8
  | 2 => 0x200000000fe000000000000003fff80000000000007fff000001f8000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000fcffffffff003fffffffffffffc00000fffffffffff800000fffe00000000000eefff803fffe3fffffe0003fffffff80fffff0007ffffff00f81ff8000000000effff83fffffffffffe03ffffffffffffffff03fffffffffff8ffff000000000f8ffffffe0003fffffffffffc0000000fffffffffe0000000fff800000000000f1fffffc0001ffffffffffc00000007fffffffff8000000ffffe0070000000000100003c0001c00000003fc00000007f0000003f8000000ff00e007
  | 3 => 0x100003c00e1c00000003fc0003f807f0000003f8007f80ff00e1e7000000000ddff87ffff01ffffe01fffffffc0007ffff80ffffff8000ffe7fe07000000000cdff803fffe1ffffe0003fffffff807ffff8003ffffff80ffe0ffe7000000000cdff803fff01ffffe0003fffffc0007ffff8003ffff8000ffe0fe070000000004507803c1f01c03fe0003fc03fc0007f03f8003f81f8000ff20e607000000000f5fffffc1f01ffffffffffc03fc0007fffffffff81f8000ffffe6070000000004507803c1f01c03fe0003fc03fc0007f03f8003f81f8000ff20e607000000000fdffffffff01ffffffffffffffc0007ffffffffffff8000fffffe07
  | 4 => 0xfeffffc3fffe3fffffffc03fffffff80ffffffc07ffffff00ff1ff8000000000100007c000000000001fc0000000000000000fc0000000000070000000000000f8ffffc3e0003fffffffc03fc0000000ffffffc07e0000000ff1800000000000fcffffc3ff003fffffffc03fffc00000ffffffc07ff800000ff1e0000000000032007fc0001e00001fffc00000007f800007ffc0000007f001f0018000000000effff83fffffffffffe03ffffffffffffffff03fffffffffff8ffff000000000aaf87803e0fe3fc01fe0003fc03fff80fc07f0007e07fff00d819f8000000000fdffffffff01ffffffffffffffc0007ffffffffffff8000fffffe07
  | 5 => 0x88f80003e0003fc00000003fc0000000fc0000007e0000000c018000000000000300003c00ffc00000003fc0003fffff0000003f8007fffff00e1ff000000000550787fc1f01c03fe01fffc03fc0007f03f80fff81f8000ff27e607000000000110007fc0001c000001fffc00000007f00000fff8000000ff07e007000000000fcffffc3ff003fffffffc03fffc00000ffffffc07ff800000ff1e00000000000aaf87803e0fe3fc01fe0003fc03fff80fc07f0007e07fff00d819f8000000000effff83fffffffffffe03ffffffffffffffff03fffffffffff8ffff000000000a8f87803e0003fc01fe0003fc0000000fc07f0007e0000000d81800
  | 6 => 0x32007fc000fe00001fffc000003fff800007ffc00007fff001f01f80000000002200780000fe00001fe00000003fff800007f0000007fff001801f8000000000feffffc3fffe3fffffffc03fffffff80ffffffc07ffffff00ff1ff8000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000540787c01f00003fe01fc0003fc0000003f80fc001f800000270600000000000ddff87ffff01ffffe01fffffffc0007ffff80ffffff8000ffe7fe07000000000550787fc1fe1c03fe01fffc03fff807f03f80fff81fff80ff27e7e7000000000ccff8003ff003fffe000003fffc00000fff800007ff800000e01e00
  | 7 => 0x88f80003e0e03fc00000003fc03f8000fc0000007e07f8000c019e0000000000aaf87803e0fe3fc01fe0003fc03fff80fc07f0007e07fff00d819f8000000000ccff8003ffe03fffe000003fffff8000fff800007ffff8000e01fe000000000088f80003e0e03fc00000003fc03f8000fc0000007e07f8000c019e0000000000aaf87803e0fe3fc01fe0003fc03fff80fc07f0007e07fff00d819f8000000000550787fc1f01c03fe01fffc03fc0007f03f80fff81f8000ff27e607000000000cdff803fff01ffffe0003fffffc0007ffff8003ffff8000ffe0fe07000000000abf8783fe0ffffc01fe03fffc03ffffffc07f03ffe07fffffd8f9ff
  | 8 => 0xccff8003ffe03fffe000003fffff8000fff800007ffff8000e01fe0000000000aaf87803e0fe3fc01fe0003fc03fff80fc07f0007e07fff00d819f8000000000550787fc1f01c03fe01fffc03fc0007f03f80fff81f8000ff27e607000000000eefff803fffe3fffffe0003fffffff80fffff0007ffffff00f81ff8
  | _ => 0
def WP2 : Nat → Nat
  | 0 => 0x2260608b0052b3015105162314212242815a28a11952c0858254652000000000236062bb1053b3235315363334216246cb5e2ca159d6c5858b557d2000000000fff6feffbb5ffab75f577d7bb5756befeb568db555d7ada55b455e2000000000aae8e88b6276b705752556635665a6ca817a69e5995ac89792766530000000003fa677b3defffebede9f3d3d3f3f7f7cfff7cf3f75b7a74f4fefd860000000000140223a1011a3231311363230206246cb1e2ca059c6c5818b517d0000000000551717749d8948fa8adaa99ca99a59357e85961a66a537686d899ac0000000000000010000800100808802000802100004892002282040488418a14
  | 1 => 0xf844423defdfc3c1c1e383c3e3c7c78f3e7cf3c6107060e0fee1000000000000009010044a00548a0a882844a8a941014a9724aaa28525aa4baa1d000000000cddd886ef724ed6d2562dad6d2ccac9b512af7cc8a4b5eb2b1f2379000000000551737769d99eafa9adbbdbcb9ba7b75ff979e3a77a7b7696fc9dac0000000003fa676b39a5ffab65e173d3935356b6ceb568d355597a5054b45582000000000010022321011a2221211343030206244cb160c20518685010b415800000000003222779108db1292da9d25292d335364aed5083375b4a14d4e0dc8600000000011021730188900b28a982118291251246e85041264a425484d09984
  | 2 => 0xc059884c210001412160c2c2c0c08083000830c08a4858b0b010279000000000336277bb18dbb3b3db9d373b3d337366efdf2cb37df6e5cdcf5dfd60000000000f846633defdfe3e1e1f3c3c3e3c7e7cfbf7cf3c7187870f0fef580000000000551737749d994afa9adbadbca9ba5b75fe959e3a77a5b7696f89dac000000000773777f59ddb5afadadfadbdadbb5b75fed59e3b77b5b76d6f8ddae0000000001f865733defdfcbe9e9e393c3f3e7d7cffe7cf3e65a7274e4fef984000000000ffbfdde7fffffcfcfcfef9fdfffffdf9f7e7df7fe73f3e7e7fee92f000000000febfddc5efee5cdceceec9cdcfdf9db934e1d35fa6393a7e74ae82f
  | 3 => 0xfffffffffffffefffffffdfffffffffffff7dffff7ffbfff7fefdef000000000aae8ea9b6277b707773576637665e6ce8b7e69e5d9dec9979a776d3000000000fff6ffffbbdffab7dfdf7d7bbd777befefd78db775f7aded5f4dde6000000000222062910053120252152421242142448a540821519481050a0548200000000022206081005212005005042104210240805008211110800502044020000000002fa464a3defffe3c5c1f3c3d3e3d7e78f3f7cf3d7117860f0fee50200000000032227691085b12925a15252925314364aa5408315594a1054a054820000000000000010044a00408808800040a0a141014a1420a2020024a04aa804
  | 4 => 0x5557377e9d99ebfb9bdbbfbeb9ba7b77ff9fbeba7fe7f7e9efd9ffc00000000088c8880a6224a505252052425244a48a012a61c4884a48929072251000000000010002321011a0221210303030206044cb060c20418605000b411800000000003fa676b39a5ffab65e173d3935356b6ceb568d355597a5054b4558200000000000090000442005482020828442888410102872488a085212a0b2219000000000fff7ffffbfdffaffdfdffdffbdff7bffffd79fbf77f7bfed7fcddee000000000fff7ffffbfdffaffdfdffdffbdff7bffffd79fbf77f7bfed7fcddee000000000ffbffff7fffffefefefffdfdfffffffdfff7df7ff7bfbf7f7fefdaf
  | 5 => 0x10021710088900928a982108291251242e85001264a421484c09884000000000feffddcdefee5dddedeecbcfcfdf9dbb34e9f3dfae797afef4bea7f000000000eefde8cfe776ff4d7567dee7d6edaedb917afbed9b5bdab7b2f667b000000000aae8c88b6266b505652452435645a48a016a61c5885a48969076253000000000150637329c99eaba9a9b3d3c393a7b74ff978e3a75a7a7494fc9d84000000000010002301001002202102010200040044a040400408405000901180000000000332277b118db12b2da9d25392d335364eed50c3375b4a54d4f0dd86000000000150617309c8948ba8a9a291c291a59347e85861a64a527484d89984
  | 6 => 0x140002a1000a1210100121210002002410a24800842448081503500000000004515006495004868004288948088081150009608020116202180128000000000fff6feffbb5ffbb75f577f7bb5756befeb5eadb55dd7eda5db557f2000000000abe8eabb7277b727773576737665e6cecb7e6de5d9decd979b777d30000000000040200a0010a3011101162210202242811a28a01942c0818250650000000000baeaff9b6affb797ffbd776b7f77f7eeafff69f7fdfee9dfde7fed7000000000fffefefffb7fffb77f777f7bf775efefeb7eedf5dddfedb7db777f3000000000000022100011020212112420202042448a140820518481010a01480
  | 7 => 0xfff6ffffbbdffab7dfdf7d7bbd777befefd78db775f7aded5f4dde600000000055161674990948b20a522918a11049256a0484104485252049011a00000000000140223a1011a2231311343230206246cb160ca051c685810b415c000000000055161774998948b28ada2918a91259256e85841264a525684d099a40000000000140223a1011a2231311343230206246cb160ca051c685810b415c00000000000008000040200500202002004200840000286040880840128032211000000000febfffd5efff5edefeffededefffdffdbef5db7ff7bdbb7f7eafcaf000000000ffbfdff5ffef5cfeeefee9ddefdfddbd7ee5d75fe6bd3f7e7daf9af
  | 8 => 0xfff6feffbb5ffab75f577d7bb5756befeb568db555d7ada55b455e2000000000fff6feffbb5ffab75f577d7bb5756befeb568db555d7ada55b455e2000000000fefffdcfeffeffddfdefdfefdfffbffbb5fbfbffbf7bfafff6fee7f00000000001002230101102221211243020204244ca140c20518485010b01580
  | _ => 0
def stateB : Nat → Nat → Nat
  | 4, 0 => 0xc0601404400000030020240b400000028090200540000000c020140740000000c02004004
  | 5, 0 => 0x150081d0040550001600801014175000120240101410500003008130040e5000020740101417500011008010140d50001a0080901404500002028090040e5000150240101410500003058020040e50000a024010a80550000900405040175000200240101410500003058010a805500012008090040e50000f0081e024055
  | 5, 1 => 0x30080102c0d500002028130040550000f0080e0100d50001100809014045000020281d004055000120081300405500003008290040550000f008090142d50000304c01014105000150081300405500003008090041850000a02401014105000120081d0040550000204c010141750000f008090140750000307401014105
  | 5, 2 => 0xf008090142c50000f0081c01404500003008010380d5000030080902c0450000c0080a0240550000f050090141050000f008080140d50002400809004055000030082200405500011008090040e50000f008140240e50000f0140403410500002024010142e500003008130a005500003008050100d50000209409004055
  | 5, 3 => 0x1500809014045000030240102c10500011024050101050002b00809004055000020240501017500002028010140d50000f0240e0101050000f018090140450000300809038045000030580a00405500003008010142350000300405034105000110040503410500003008130840550000f0040e0341050001602809004055
  | 5, 4 => 0x3008130040b5000020280901404500002024010381750000f00819014045000030080902005500002028090040b5000030080101426500003058020140450000303002024055000030081d01404500003058020040b500012008090140450000f008090200e50000f008090040050000302405010105000110240107c055
  | 5, 5 => 0x309c0204c055000030240103810500015008090040e5000030081301404500003008050101b50001102401038105
  | 6, 0 => 0x3c020242101404600c020280900405603c020c8090140460000f008010380d503c020240501033603c020a40900405603c0204c010bc05603c0207430004056000110080900405503c02024420040560000f0081402405503c130240101410603c020042a0140d603c020040503436603c02024010143a600c0204c09004056
  | 6, 1 => 0x3c390240101410603c020243f00405603c02024010f80560000f0080903804503c020243800405603c020040503437603c02024050100d60000f0040503410503c020242a01404603c020040503410600003008010140d503c020243101404600c02024010a005600c350080900405603c020240101437603c0204c30004056
  | 6, 2 => 0x3c020500900405603c0204c0908405603c020240107c05603c090840101410603c02024010380d603c020242a0bc0560000f0240501010503c02024010a80e600c020242100405603c020240501010603c020240101441603c27008010140d6000030080901404503c02004050100d603c020880900405600003008090040b5
  | 6, 3 => 0xc02024010141060001102401014105000020240101417503c16008010140d603c02024010f005603c02074010140d60000f0240103810503c270080901404603c020240103810600003008090040e503c020240101423603c0210c0900405603c09004050341060000f0080902005503c090042a01410600c02024010a8056
  | 6, 4 => 0x3c020f40900405600c020240101404603c160080901404603c0202430014046000020280900405503c02074090140460000305802004055000030081d00405503c27008090040e603c020242f01404603c0202401038046000120080900405503c0204c010140d603c27024010a805600003024010141050001500809004055
  | 6, 5 => 0x3c020240102005603c16024010a805603c020240101433603c02024210a805603c02024010bc0e603c270081302405603c020e40900405603c340080901404603c0204c0901404603c02024050101b603c090e00101410603c0900405010106000030081300405500c270080900405603c35008010140d603c0202401014266
  | 6, 6 => 0x3c1d0240101410600c160080900405603c02084010140d600c020740900405603c02024010143660000f008050100d503c0204c090040e603c090042f01410603c02024010c405603c350080901404603c090041f01410603c020243b00405603c16008090040e603c02024300040e603c021000900405603c020c809004056
  | 6, 7 => 0x3c35024010a805603c02074010bc05603c090c001014106
  | 7, 0 => 0x3c02024010140d603c02024010a805603c02024210040560000f008090140450000f008010140d503c350080900405603c0204c0900405603c160080900405603c020243000405603c020740900405603c02024010bc05603c270080900405603c02024010140460000f0240101410503c02024010141060000300809004055
  | 7, 1 => 0xf008090040e5
  | 8, 0 => 0xf00809004055
  | _, _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf468edf3c1c3650596d06b336a11b0b11305a3fc
  | 5, 0 => 0xd67f5486d1398d61cf013b66ce2b1e99cd25863bcbc0d6dbc1e4a7a3bcf3b18ebb91a71ab64d1918b06299f4ad125a8ba54097329ca25c599824036f977462979219213391f3368391d102e68eb61ca78d81a4048c4bf5248a929d1588fda7c684e5f6267260ed77710a9d7f70e1ea5a6d4558116c2ff0c86a8ee9d1657d924b64f578735c9f0e8855a092b54b1ed4624ac8495047e5402a47bf6ad9457edb133df092383d9ce7ff3cd4c2aa3804ebc9360e7af2344319b4329c744c2c19cd002bc622c725426d48234b1d6b22af3a93226c547c215e302e1fabb7ac1cc394241902c54013ae8e2711f7c0c30fa8f6f50b83f42708e2bac60809c5c607961e1e
  | 5, 1 => 0xff91a6bbfe1517d4fdc16d9bfb6d217ef7b80524f643547bf5d3b020f5817b0ff4679f50f40a9b85f083b17aefe809b1ef51b3dcec6c7512eaf0c0b0e9965c46e6d303b4e0c7acb1db955a5edb906797d6d2febfd687d982
  | 6, 0 => 0x91b832108da2451c8bc68ff18b36947988d8700988607bad8085b1597d18cc537cc9daf47a32b0d078ed5d8f7820cebe759d1e2672f44aff71fe07936bab070a6a9dadac652d1ff45d0e5ffb5cacf2ab5a5bc6815a040cd55943984456bcafee5659f2225587c1df5480030e5358281f52f097bb4f33a2e24d70b9c14d57265d4b6f08954531c23a423a8ecf3e02409f3a8cea7b33af1b3e3319ad6c2f82f4102f7a96d92bc71dab292ff38727061aca25e786911de2c35d1c10c9281bbac7fa1a2981f11915655c1827501c14419c6b128a2111104a2e740a9b508b09e402c209bfde18087ca17808698e20067b55d305b9f2a5059a991e03e684c50028554a
  | 6, 1 => 0xfe2898e0f8c48b53f720a53bf4a4909bf127a8def068ddbdee519012edfc4708ecff8356eb39fe2ee6012dcce5a72480e1b2532ce0f0c6ffdc888682dc3951c2dbdf4d96d91aa927d6c859d2d5286a8bd16d7e61d12b2ac7d0afd1b4cabfd627c81c6a56c78ca191c60ef3a7c3f7e519c042c8bfbe6f517fbb77b7d0ba0e2b34b9493c84b7f1aef8b7dc7777b7a15c17b524b747b4f738adb49d3481b42284c5b2211fe1ab0d7ec8a83765fca45ae568a37dbd12a036602b9f68b6679a3740e5998f12079574087595205e3c
  | 7, 0 => 0xfca34a55f1bab722ee1ba08fd8ca8ba7d5613140aba08d0ca0535ce28298eecf73984263733e3e3770c22997621ec6c83bb9d609379550cc17e4a1fa1428cb951191a171
  | 8, 0 => 0x94023af6
  | _, _ => 0
def CV1 : Nat → Nat
  | 0 => 0xb000300000b400300000ec002a0004dc003f80040000044002f8001d82a1641a1000007c0057c0020c2a20000044001280a11400100000d80a100000f0005d8002a02a10c001d80022800394003f400408003e4002882a2140048c00100000dd1212c00465962700048c00400000843a100000e81a1a800300000b5a2100000100016c0050000089a6428001102a1a0005e4001a0003180040000000000
  | 1 => 0xe000130862e800318002581a1e0002983a1b43a100000100a1441a1f800500000882a1d000250004d00023d0211400281962e10610000078001d000200000a00a25c002202a11c00300000041a10c004c02a1341a1ec003a000328002d8002ad961600042c004cc00420003e9962883a1b0001ec0012c3a100004b9961040012da64f8002000006c001280a2fc1a16c2a29d061b116104002a02a1f4003a81a1
  | 2 => 0x8002b8004e4003381a17c003000012c00388003d8005001a2c0001e5a21a40a2cc1a1f00a158004600a1dc1a1e01a180005000001c2a190001000007c1a1e8001c03a1ec0027d962f40043c001140047c0a14da646c0035400121921000000000094004c8001a11618800460003f0003b592120005102a1e800308002b80026c0a1e5a61440a27c3a10000088004b4003000000000000000a800560004d41a1
  | 3 => 0x559625596200000300a19c2a1619218596200000b80035c005203a1b41a1e80020c3a1b0003000000486108002243a1a9a21381a10c0042c2a1d8004940018800134005f0001e1962f00057c00324004dd0218800259962441a16c0a181a6108004540051c2a14c3a111962d5121000007000100000a00042da642400200000080036c00300000743a1780039400584005a000130004d40057400300000cc002
  | 4 => 0x4000261a647c004f01a23c001642a1ec1a10800134004280035da6400000000005486110001e8001b9a6454003f1a64941a1000005c2a2b8001741a120002703a100000d400500000040a1000040000040003000001d921042a139a64f51610000008003ac003542a19c001080a1e8001c81a16c2a11c0a224002d80030c1a10592121962840050400100000f400140004e02a1680045c00200000a8001
  | 5 => 0x91121f0003f43a1fc003e400304001a800484001600030000014004e5921443a1381a18400365a6424004cc0a2bc0048d061300010000000000c0002902a1c40053c0050c003000002c1a114004b8001a1a21e81a2180a2dc004c82a18000400000f01a2280040000080004f400200000600a1840044886100000f800111861540a191a610000055921019218c00200000fc002ec00300000480051c1a2
  | _ => 0
def CV2 : Nat → Nat
  | 0 => 0x5c0038281000000000000000000400028081840028081f802341816400382816c0018081b000180815c0028181780215a010000000000000000000001908410000000008c0191101340215a01480028081840038181e40211a41ac0038081f00038081a00038281180028181380190281780215a01c80038181080231141000000000600190181200028181
  | 1 => 0x8400499010c0230841880190081000000000000000000
  | _ => 0
def checkCutByIdx (s : Nat) (ws : List Nat) (ci p bits : Nat) : Bool :=
  match ci with
  | 0 => false
  | 1 => checkCutK dom_m41 roots_m41 7 s ws p bits
  | 2 => checkCutK dom_m22 roots_m22 6 s ws p bits
  | 3 => checkCutK dom_m27 roots_m27 5 s ws p bits
  | 4 => checkCutK dom_m28 roots_m28 5 s ws p bits
  | 5 => checkCutK dom_m29 roots_m29 5 s ws p bits
  | _ => false
theorem checkCutByIdx_sound {u ys ci p bits} (hc : checkCutByIdx u ys ci p bits = true) : ¬ RunD dom_m48 (goal_m48 &&& dom_m48) u ys := by
  unfold checkCutByIdx at hc; split at hc
  · contradiction
  · exact checkCutK_sound (by decide) low_m41 hc
  · exact checkCutK_sound (by decide) low_m22 hc
  · exact checkCutK_sound (by decide) low_m27 hc
  · exact checkCutK_sound (by decide) low_m28 hc
  · exact checkCutK_sound (by decide) low_m29 hc
  · contradiction
def cutHitH : Nat → Nat → List Nat → Bool := probe0123 checkCutByIdx CV1 383 CV2 37
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_m48 (goal_m48 &&& dom_m48) u ys :=
  probe0123_sound (fun _ _ _ hc => checkCutByIdx_sound hc) h
def auxOK : Bool := mkAuxOK dom_m48 goal_m48 roots_m48 pairsG mpG WT WP1 WP2 stateB HT NN 68 8 256 64 7 0 4 5 cutHitH
def Z (s : Nat) := mkZ dom_m48 goal_m48 pairsG mpG WT WP1 WP2 stateB HT NN 68 8 256 64 7 0 cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem chk_0 : auxOK && span (Z 4) 5 0 && span (Z 5) 86 0 && span (Z 6) 115 0 && span (Z 7) 17 0 && span (Z 8) 1 0 = true := by decide +kernel
theorem aux_ok : auxOK = true := (bAndL (bAndL (bAndL (bAndL (bAndL chk_0)))))
theorem z_4_0 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (bAndR (bAndL (bAndL (bAndL (bAndL chk_0)))))
theorem z_5_0 : ∀ i, 0 ≤ i → i < 86 → Z 5 i = true := span_ok (bAndR (bAndL (bAndL (bAndL chk_0))))
theorem z_6_0 : ∀ i, 0 ≤ i → i < 115 → Z 6 i = true := span_ok (bAndR (bAndL (bAndL chk_0)))
theorem z_7_0 : ∀ i, 0 ≤ i → i < 17 → Z 7 i = true := span_ok (bAndR (bAndL chk_0))
theorem z_8_0 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (bAndR chk_0)
theorem zs_0 : ∀ i < NN 0, Z 0 i = true :=
  fun i hi => absurd hi (Nat.not_lt_zero i)
theorem zs_1 : ∀ i < NN 1, Z 1 i = true :=
  fun i hi => absurd hi (Nat.not_lt_zero i)
theorem zs_2 : ∀ i < NN 2, Z 2 i = true :=
  fun i hi => absurd hi (Nat.not_lt_zero i)
theorem zs_3 : ∀ i < NN 3, Z 3 i = true :=
  fun i hi => absurd hi (Nat.not_lt_zero i)
theorem zs_4 : ∀ i < NN 4, Z 4 i = true :=
  fun i hi => z_4_0 i (Nat.zero_le i) hi
theorem zs_5 : ∀ i < NN 5, Z 5 i = true :=
  fun i hi => z_5_0 i (Nat.zero_le i) hi
theorem zs_6 : ∀ i < NN 6, Z 6 i = true :=
  fun i hi => z_6_0 i (Nat.zero_le i) hi
theorem zs_7 : ∀ i < NN 7, Z 7 i = true :=
  fun i hi => z_7_0 i (Nat.zero_le i) hi
theorem zs_8 : ∀ i < NN 8, Z 8 i = true :=
  fun i hi => z_8_0 i (Nat.zero_le i) hi
theorem checked : ∀ s ≤ 8, ∀ i < NN s, Z s i = true
  | 0, _ => zs_0
  | 1, _ => zs_1
  | 2, _ => zs_2
  | 3, _ => zs_3
  | 4, _ => zs_4
  | 5, _ => zs_5
  | 6, _ => zs_6
  | 7, _ => zs_7
  | 8, _ => zs_8
  | _ + 9, hs => by omega
theorem noCircuit : Lower dom_m48 roots_m48 goal_m48 9 :=
  lower_from_mk (by decide) (by decide) (by decide) aux_ok checked cutHitH_sound
end S_m48
theorem low_m48 : Lower dom_m48 roots_m48 goal_m48 9 := S_m48.noCircuit
def dom_L11 : Nat := 0x5555555555555575
def goal_L11 : Nat := 0x40454101414561
def roots_L11 : List Nat := [0x20,0x4444444444444444,0x5050505050505070,0x5500550055005500,0x5555000055550000,0x5555555500000000]
theorem low_L11 : Lower dom_L11 roots_L11 goal_L11 11 :=
  lower_slice (dSub := dom_m47) (TSub := goal_m47) (rootsSub := roots_m47) (L := 10) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [(0x20,5,4)] (by decide) (by decide) low_m47
def dom_L12 : Nat := 0x55555575
def goal_L12 : Nat := 0x1414561
def roots_L12 : List Nat := [0x20,0x44444444,0x50505070,0x55005500,0x55550000]
theorem low_L12 : Lower dom_L12 roots_L12 goal_L12 9 :=
  lower_slice (dSub := dom_m42) (TSub := goal_m42) (rootsSub := roots_m42) (L := 8) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [(0x20,5,4)] (by decide) (by decide) low_m42
def dom_L13 : Nat := 0xff04ff00000000
def goal_L13 : Nat := 0xea04e300000000
def roots_L13 : List Nat := [0xaa00aa00000000,0xcc04cc00000000,0xf000f000000000,0x40000000000,0xff000000000000]
theorem low_L13 : Lower dom_L13 roots_L13 goal_L13 8 :=
  lower_slice (dSub := dom_m40) (TSub := goal_m40) (rootsSub := roots_m40) (L := 7) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [(0x40000000000,42,34)] (by decide) (by decide) low_m40
def dom_L14 : Nat := 0x1ffff00000000
def goal_L14 : Nat := 0xefe300000000
def roots_L14 : List Nat := [0xaaaa00000000,0xcccc00000000,0xf0f000000000,0xff0000000000,0x1000000000000]
theorem low_L14 : Lower dom_L14 roots_L14 goal_L14 7 :=
  lower_slice (dSub := dom_m31) (TSub := goal_m31) (rootsSub := roots_m31) (L := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [(0x1000000000000,48,32)] (by decide) (by decide) low_m31
def dom_L15 : Nat := 0x5555557500000000
def goal_L15 : Nat := 0x40456100000000
def roots_L15 : List Nat := [0x2000000000,0x4444444400000000,0x5050507000000000,0x5500550000000000,0x5555000000000000]
theorem low_L15 : Lower dom_L15 roots_L15 goal_L15 9 :=
  lower_slice (dSub := dom_m43) (TSub := goal_m43) (rootsSub := roots_m43) (L := 8) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [(0x2000000000,37,36)] (by decide) (by decide) low_m43
def dom_L16 : Nat := 0xa0b0a0a0a0a0a0a
def goal_L16 : Nat := 0xa0a0a0202020a02
def roots_L16 : List Nat := [0xa0a0a0a0a0a0a0a,0x808080808080808,0xa000a000a000a00,0xa0b00000a0a0000,0xa0b0a0a00000000]
theorem low_L16 : Lower dom_L16 roots_L16 goal_L16 7 :=
  lower_slice (dSub := dom_m34) (TSub := goal_m34) (rootsSub := roots_m34) (L := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [(0xa0a0a0a0a0a0a0a,48,49)] (by decide) (by decide) low_m34
def dom_full6 : Nat := 0xffffffffffffffff
def goal_full6 : Nat := 0xaaeaefe3a3e3efe3
def roots_full6 : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]
namespace S_full6
def pairsG : List (Nat × Nat) := [(2,0),(2,6),(2,10),(3,1),(3,7),(3,11),(4,0),(4,5),(4,6),(12,8),(12,13),(12,14),(18,16),(18,22),(19,17),(19,23),(19,51),(20,16),(20,21),(20,22),(26,10),(26,24),(27,11),(27,25),(27,31),(27,59),(28,24),(28,29),(30,14),(30,22),(30,31),(34,32),(34,38),(34,42),(35,33),(35,39),(35,43),(35,51),(36,32),(36,37),(36,38),(44,40),(44,45),(44,46),(48,16),(48,32),(48,49),(50,51),(50,54),(52,53),(52,54),(56,24),(56,40),(56,57),(58,42),(58,59),(60,61),(62,46),(62,54),(62,63),(2,1),(2,7),(2,8),(2,11),(2,14),(2,16),(2,22),(2,32),(2,38),(2,42),(3,0),(3,5),(3,6),(3,9),(3,10),(3,15),(3,17),(3,23),(3,33),(3,39),(3,43),(3,51),(4,1),(4,7),(4,8),(4,13),(4,14),(4,16),(4,21),(4,22),(4,32),(4,37),(4,38),(12,0),(12,5),(12,6),(12,9),(12,10),(12,15),(12,24),(12,29),(12,40),(12,45),(12,46),(18,0),(18,6),(18,10),(18,17),(18,23),(18,24),(18,51),(18,54),(19,1),(19,7),(19,11),(19,16),(19,21),(19,22),(19,25),(19,31),(19,49),(19,55),(19,59),(20,0),(20,5),(20,6),(20,17),(20,23),(20,24),(20,29),(20,53),(20,54),(26,8),(26,11),(26,14),(26,16),(26,22),(26,25),(26,31),(26,42),(26,59),(27,9),(27,10),(27,15),(27,17),(27,23),(27,24),(27,29),(27,43),(27,51),(27,57),(27,63),(28,8),(28,13),(28,14),(28,16),(28,21),(28,22),(28,25),(28,31),(28,61),(30,6),(30,10),(30,15),(30,23),(30,24),(30,29),(30,46),(30,54),(30,63),(34,0),(34,6),(34,10),(34,33),(34,39),(34,40),(34,43),(34,46),(34,51),(34,54),(35,1),(35,7),(35,11),(35,32),(35,37),(35,38),(35,41),(35,42),(35,47),(35,49),(35,55),(35,59),(36,0),(36,5),(36,6),(36,33),(36,39),(36,40),(36,45),(36,46),(36,53),(36,54),(44,8),(44,13),(44,14),(44,32),(44,37),(44,38),(44,41),(44,42),(44,47),(44,61),(48,0),(48,17),(48,24),(48,33),(48,40),(48,51),(48,53),(48,54),(48,57),(50,16),(50,22),(50,32),(50,38),(50,42),(50,49),(50,55),(50,59),(52,16),(52,21),(52,22),(52,32),(52,37),(52,38),(52,49),(52,55),(52,61),(56,8),(56,16),(56,25),(56,32),(56,41),(56,42),(56,49),(56,59),(56,61),(58,10),(58,24),(58,40),(58,43),(58,46),(58,51),(58,54),(58,57),(58,63)]
def mpG : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def NN : Nat → Nat
  | 5 => 2
  | 6 => 149
  | 7 => 350
  | 8 => 278
  | 9 => 95
  | 10 => 17
  | 11 => 1
  | _ => 0
def WT : Nat → Nat
  | 0 => 0xcf0fcc00cf0fcc00cc00cc00cc00cc00cccc0000cccc0000ffff3333f3f333330c0c0c0c0c0c0c0cf3f33333f3f3333300000f0f0f0f0f0ff0f0f0f0f0f0f0f0ff000000ff0000000000ffff0f0fffffffff0000f0f00000fffffffff0f0f0f0ffff000000000000ff33ff33ff33ff3333ff33ff33ff33ff0f0f0f0f0000000000000000ffffffffffffffff00000000555555555555555533333333333333330f0f0f0f0f0f0f0f00ff00ff00ff00ff0000ffff0000ffffffff0000ffff0000c0c0c0c0c0c0c0c0aaaaafafafafafaf00000c0c0c0c0c0cfffff0f0f0f0f0f0ff333333ff333333ff00ff00ff00ff00f3f3f3f3f3f3f3f3aaaaaaaaaaaaaaaa
  | 1 => 0xfcfcfcfcfcfcfcfcff0c0c0cff0c0c0cccc0c0c0ccc0c0c0030f030f030f030fffc0c0c0ffc0c0c0fcf0fcf0fcf0fcf00c0c00000c0c0000000f0f0f000f0f0ffff3f3f3fff3f3f3f0f00000f0f00000fff0f0f0fff0f0f0f3f30000f3f30000ff0fff00ff0fff003f3f33333f3f33333f333f333f333f330f0f00000f0f0000cccc0000cfcf0000aaaaaeaeaeaeaeae03030f0f03030f0ffffffcfcfcfcfcfcfcfc0000fcfc0000cf0fcc00000000000f0f000000000000cfcfcccccfcfcccccc0ccc00cc0ccc003333ffff3333fffffcfcf0f0fcfcf0f0fffff3f3f3f3f3f300003f3f3f3f3f3fccccc0c0c0c0c0c0ffffc0c0c0c0c0c0cccccccccccccccc
  | 2 => 0xf000f000f000f000ccc0ccc0ccc0ccc0fc00fc00fc00fc000c000c000c000c00f333f333f333f333f300f300f300f3000f000f000f000f0033333f3f3f3f3f3fcccccfcfcfcfcfcffffcfcfcfffcfcfc333f3f3f333f3f3f000c0c0c000c0c0cfffff0f0fcfcf0f0003f3f3f003f3f3fffffccccfcfccccc
  | _ => 0
def WP1 : Nat → Nat
  | 0 => 0x3fe0000000000000000000000000e000000700000000000000000000000fffffc0000fffff007ffff000003fffff000003f83f1f03f0000000000000000fffffc0000fffff007ffff000003fffff000003f83f1f03fffffffffffffffff000003ffff00000ff80000fffffc00000fffffc07c0e0fc0ffffffe01fffffff000003fffffffffff80000fffffc00000ffe7fc07ffe0fc0ffffc000000ffc00000003fffffffff0000000ffe00000000ff80e007ff00e00007fffe01fffffff000003ffff00000ff80000fffffc00000f3e7fc07c0e0fc00000000000000000fff0000000ffe00007ff00000003ffc00000003c03c1c038
  | 1 => 0x3fffffffffffffffffffffffffff00000007ffffffffffffffffffffffffffffc000000000000000000000000000fffffff80000000ffffffffffffffff000fffffff001ffff800fffffffc003fffffffc3fc3e3fc7007fffe01fffffff00000001ff00000ff80000fffffc0000013e7fc00c0e0fc0ffffc01ffff00000fffffc0000fffff007ffff000003fffff0f9f03f83f1f03f00003ffffff003fffffffc000000000fffffff001ffffffff007f1ff800ff1ff00000000000ffffffffffc0000000000000000fffffffffff0000fff80000ffffffffffffff00000000003ffffffffffffffff00000000000ffff0007ffff000
  | 2 => 0xffffc00000000000000003fffffffff000000000000000000ff800007ff0000000000000000ffffffffffc0000fffff007fffffffffffffff0000fff83f1fffffffffffffff00000000003ffff00000ff8000000000000000ffff0007c0e0000ffffffffffffffffffffffffff00000ff80000fffffc00000ffffffffc0e0fc0fffffffffff00000000000000000000000000000000000000ffff00000000000ffffffe01fffffff000003fffffffffff80000fffffc00000ffe7fc07ffe0fc0007ffffffffffffffffffc01ff00000ffffffffffffffffff13fffff8c0fffffffffc01ffff00000fffffc0000000000000000000000000000f9f03f80000000
  | 3 => 0xffffc01ffff00000000003fe00fffff007ffff00000000000ef9f00073f1f000ff80000000000000000003fe00fffff000000000000000000ec0000073f00000ff80001fe0000000000003fe00fffff007ffff00000000000ec1800073f1f000ffffffffffffffff000003ffff00000ff80000fffffc00000fffffc07c0e0fc0ff80001fe0000000fffffc0000fffff007ffff000003fffff0c1803f83f1f03f007fffe01fffffff000003ffff00000ff80000fffffc00000f3e7fc07c0e0fc00000000000000000fffffc0000fffff007ffff000003fffff000003f83f1f03f00003fe0000fffff000003ffff00000ff80000fffffc00000f060fc07c0e0fc0
  | 4 => 0xff80001fe0000000000003fe00fffff007ffff00000000000ec1800073f1f000007fffe01ffffffffffffc01ff00000ff80000fffffffffff13e7fff8c0e0fffff803fffe00fffff000003fffffffffffffffffffffc00000fc78fc07fffffc0ffffffffffffffff000003ffff00000ff80000fffffc00000fffffc07c0e0fc000000000000ffffffffffc01fffffffffffffffffffffffff0000fff8fffffffff80001fe0000000000003fe0000000000000000000000000ec1800070000000fffffffffff00000000003fe0000000000000000000000000ffff00070000000ff80001fe0000000fffffffe00fffff007ffff000003fffffec1803ff3f1f03f
  | 5 => 0xff80001fe0000000000003fe00fffff007ffff00000000000ec1800073f1f0000000000000000000fffffc0000fffff007ffff000003fffff000003f83f1f03f007fc0001ff00000fffffc0000000000000000000003fffff038703f8000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff803fffe0000000000003ffffffffffffffff00000000000fc780007ffff000ffffc01ffff00000000000000000000000000000000000000ef9f00000000000ffffc01ffff000000000000000000000000000000000000000f9f00000000000ffffc01ffff00000fffffffe00fffff007ffff000003fffffef9f03ff3f1f03f
  | 6 => 0xffffffe01fffffff000003fffffffffff80000fffffc00000ffe7fc07ffe0fc000003fe000000000000003ffff00000ff8000000000000000f0600007c0e0000ffffffe0000fffff000003fffffffffff80000fffffc00000ffe0fc07ffe0fc0007fffe01ff00000000003ffff00000ff8000000000000000f3e70007c0e0000ffffc01ffffffc00000003fffffffff007ffffffe00000000ff9fe007ff1fe00ffffffffffffffff00000001fffffffffffffffffffc000001ffffc00fffffc0ffffffe01fffffff00000001fffffffff80000fffffc000001fe7fc00ffe0fc0ffffc01ffff000000000000000fffff007ffff000000000000f9f00003f1f000
  | 7 => 0xff803fffe00fffffffffffffffffffffffffffffffffffffffc78fffffffffffffffc01fe0000000fffffffffffffff007ffff000003fffffff9803ffff1f03fff80000000000000000003fe00fffff000000000000000000ec0000073f00000007fc01ffff00000fffffc000000000007ffff000003fffff039f03f8001f03fffffc00000000000000003fffffffff000000000000000000ff800007ff00000ff803fe0000fffff000003fffffffffff80000fffffc00000fc60fc07ffe0fc0ff80001fe00000000000000000fffff007ffff000000000000c1800003f1f0000000001ffff00000fffffc000000000007ffff000003fffff001f03f8001f03f
  | 8 => 0x7fffe01ffffffffffffc01fffffffffffffffffffffffff13e7fff8fffffffff80001fe0000000fffffffe00fffff007ffff000003fffffec1803ff3f1f03fffffffffe00fffffffffffffffffffffffffffffffffffffffff8fffffffffff007ffffffffffffffffffc01ff00000ffffffffffffffffff13fffff8c0fffff0000001fe0000000fffffc000000000007ffff000003fffff001803f8001f03fffffffffffffffff000003fffffffffffffffffffffc00000fffffc07fffffc000003ffffffffffffffffc000000000ffffffffffffffffff007ffff800ffffffffffffffff00000ffffffffffffffffffffff000003fffffffff03ffffff03f
  | 9 => 0xffc00000003ffff000000000000ffe00000000f000e007c000e00ff80000000000000000003fe00fffff000000000000000000ec0000073f00000ff800000000ffc00000003fffffffff0000000ffe00000000fc00e007ff00e00ff800000000000000000000000fffff0000000000000000000c0000003f00000007fffe01fffffff000003ffff00000ff80000fffffc00000f3e7fc07c0e0fc0007fc000000ffc00000003ffff000000000000ffe00000000f380e007c000e00ffffc000000000000000000000fffff0000000000000000000f8000003f00000
  | _ => 0
def WP2 : Nat → Nat
  | 0 => 0xa800148948049294522a4b9aa4828548a2a292849248a9152e0509097108a912d7fffb7eb7ff6d7bfdf5f67ddbfffeb7dfdf7d7f6dbffeeaf9faf6fecff7d6fd0488000200020000084110040010482000040402000104208040001200500024f8703edd5e0cdbd6f32e4bdbb6ea954eb7b2d2d4db6aa9952fa7cda97b0dad92c377eb74b5f96d6ba590a661dbcd36975dd929796db452ca59ba76c4cfa656c9cfed6012114f1ce09c4392edc7dcfe7304c424ff00710e21cbf80e125ff00e24eb57ffedfdfdffff77baeffbffcfa7dffbfbbbfdfffcfbdf7f3f7fcdfdaeffdbd4753a5c16ad495af5756259d2fbb626d7d75855492ffa80b9a2c4bc4bc5c4b8
  | 1 => 0x181c0e060701c0700701c7eff0fe7f3f8ff3f1fe3fc3fc7f00810007dfefffffe7e3f1f9f8fe3f8ff8fe38100f0180c0700c0e01c03c0380ff7efff820100002b8ac5a3e952b6a50a8a9da62d0449d92828a7aab6d0057f465d3b43b43a3b474357eb64b5f96d6b2590a4615b4d2297595929796db452ca513a76c48ca656c957bfc936b3f32429acd5b42449757ab14d4d6d2b2497566ad0f8f27686f3526d30129fedeeb0e31f63bc6d123823018cfb3bdb00ff8ef1de3407f1eda00ff1db0e8e47038197fcff1ff3fc8e0710e870380707e7fc7dcff9f2502fdf90500ffff171b8fc7e680300e00c0371f8ef178fc7f8f818038230060dafd0206faff000
  | 2 => 0xc16120101048000080000261c0cc160304c020180000000009a800004fa000000f8fc723a1f7fcff1ff3fcae4f15eaf1784f2feffcfddffbf2583fdf94f25ffff07038dc5e080300e00c0351b0ea150e87b0d010030220040da7c0206b0da000fe7e3fdfdf8ffbfeffafebdbb6fa9d4eb7b2d2f4df6be9bd2ff7effffb0dad92f070381c1e080300e00c030100e0100c0700c000000200000da7c02002010000cfffeb76b5ff7debbdd3b6eddfddfef75ddd2dff6df55eebdbfa7ed6dff65eed7357ffedfff9ef7f67bced737b6f239ffb7bfb79ffbef3de753ff7edacaff7db563e091693832028ac85a00000701800050040200403402800f0e27682010000
  | 3 => 0xddb9883632661080b84712acccf5dee145cc6c8e00c31c238ae8d83257f358248ca80012000610809843128c8490dc600484048600410c218ac0081253500824b02010984a000200c00c0310a0a2150886a0d000020220040c8580206309a000f377fbfcfff96f6be59ca771fbef379fdff9f9796fb672ce5dbff6e4efaff6c914a80012020200008845100400305820040444020003042080c0803202510024e357fbecfdf96f6b6598a771fbcf279fdbf9b9796fb472ce5d3f76c4edaef6c9078fc122a1f324290cd1b42449156ab1484d2d2b2495566ad058325684f2526da84036c94c0cdbd6532a4bdbb68a854eb2b292d4db68a9952f070d89790cad92
  | 4 => 0x9ca80012020610809847128c84b0dc600484448600430c218ac08832535108244fdfef67b5fffdff3ff3fcef5f5deaf7795f2ffffdfddffbf37a7fdf9cf65fffb86036d94e0cdbd6d32e4bdbb6aa954eb6b2d2d4db6aa9952f878da97b0dad92fb77fffdfffdfffff7beeffbffefb7dffffbfbfdfffefbdf7fbfffedffafffdb078fc362a1f36c6b0dd1b4645b1d6ab3585d2d7b6db556ead05836d68cf656edb82014994a049294d22e4b9aa4a29548a6a2d284924aa9152e8589297309a912f8703c9d5e0c9394f22e4b9ba4e2954ca7a2d284924aa9152fa7c9297309a912bca8149b4a069294da6f5b9ea4b2dd68a6a6d686924bad35aec5893b7359a936
  | 5 => 0xb12190b86a600200c00c0330e8a71789c6e8f808028230060c8d902067abf000d4fd3a5e16af495afd75725dd2fbfe26d7d75c57492ffea0b9e2c4be4bd5c4bc479fc926b1f324292cd1b42449556ab1494d2d2b2495566ad078725684f2526dfcf83edf5e0edbd6fb6f5bdfb6fadd6eb7b6d6d6db6badb5afe7cdbb7b5dadb6b06030d84e080300c00c0351b0aa150e86b0d010030220040d8780206b0da000dc38081612060080b807028000f0180005004080000300200ae0c832020100005030081412000000a004000000601000050040000002000000a0c02002010000fdb99cbf7a669294fa6f5bbeecf7dfe9e7eefe8e92cbbd37aeedd93b77fbf936
  | 6 => 0xeb77fffdfdfdfffff7baeffbffcfb7dffffbbbfdfffcfbdf7fbf7fcdffaeffdba04030c84c08030040080351b08a050e82b09010030020040d070000690ca000e96136d95c4cdbd6d32a4bfbf6ce974fb6f2b2dcdb68a9952faf0d897facad92e151b8ec7c68030060080371f8cf078fc3f8b818038030060d2f50006daef000dffde836336f1ce0bc4792edcffdfef345cc6cff00f31e23cbf8de325ff35e245377eb74b7f96d6ba594a4615b6d32975d5969796db652ca51baf6e48ea756c947ffeb76b5fb6d6badd1b4655b5d7ab75d5d2d7b6db556ead1fa76d68ef656ed5131883432600000a004002048651281454868080082100200a8d02006a35000
  | 7 => 0xbce836db4e0edbd6db6f5bdfb6badd6eb6b6d6d6db6badb5afc78dbb7b5dadb6d5e92012124a000088451265c0fc5e2304c4641a0003042089e880324ff10024a820149948049294d22a4b9aa4829548a6a292849248a9152e8509097308a9125317c924b3f124292494a42049652291494969292496524a5038f26484a35249e9613499584c9294d22a4bfbe4ce974ba6e2b29c9248a9152fad09097fa8a912ace836db4c0edbd6db6b5bdfb69add6eb6b696d6db69adb5afc70d9b7b5cadb61020001002000000800400000020100004004000000200000080802002010000169ec926a3b324292cd5b404093168b0490d4d232497566ad050f2768053526d
  | 8 => 0x47dfeb66b5fb6d6b2dd1b4655b5d6ab7595d2d7b6db556ead17a76d68cf656edbfafd5bbebf7b6bddeffffbeedb7fff9eeefffafb6dfff7ffeddbb7ff7fbfb7ffde936db5e4edbd6db6f5bfff6fedf6fb6f6f6dedb6badb5afef8dbb7ffdadb657dfeb66b7fb6d6b2dd5b4655b7d6ab7595d6d7b6db756ead17af6f68cf756ed1488000202020000084510040030482000044402000304208040803200510024f8703edd5e0cdbd6f32e4bdbb6ea954eb7b2d2d4db6aa9952fa7cda97b0dad92169ecb66a7b36d6b2dd5b4041b3168b4591d4d636db756ead052f6f6805756edfcf83cdf5e0e9394fa6f5bdfb4fadd6ea7b6d696934bad35afe7c93b7b5da936
  | 9 => 0x88402000000c18c0100202c986888442008000d4006008010b000c0059000c00aca8149b48069294da6b5b9ea492dd68a6a696869249ad35aec5091b7358a9368ce82012000e18c0984312cd8698dc62048404d600610c218bc00c125b500c2404a80012000200008841100400105820040404020001042080c0001202500024cb57eb64b5fd7deb3592a6e9dfcda6d759d929fd6df45acb5b3a7ec4dda65ec9cb456000114d1ce0140282e9c7cca65300c020fd00700a014b380e005da00e0047ad4012114304208c41902441547a310444242b00110620c0f8021206f00224
  | _ => 0
def stateB : Nat → Nat → Nat
  | 5, 0 => 0x400c02004005000000000800807018055
  | 6, 0 => 0x5402094180000c600000020150000c02c0a600000020020040003019600000050080340c02c0a600000078000300b0240f6000000000c02c0a0240f60000005418074000300a6000000380807c000300b600000010180801e0002660000004c20078000980b60000001018080000980a600000038120340c02c096000000b004020070000a60000004c200002602c0a6000000381e0340c02c0960000001008008220001b6
  | 6, 1 => 0x54200741e0000b600000008200740700019600000054200740002c0a600000008170800700019600000050120000c02c096000000102b060200000a6000000501e0000c02c096000000381f0801d0000b60000004c2b0800002c0a600000050000300b0280960000002015048000300b600000050080480d0300b60000002015078000300b600000050080780d0300b6000000200201c0003019600000048000300b0240f6
  | 6, 2 => 0x20150080d0300b6000000202001c000281960000005425060200000a600000008180740003019600000054020601d0340c600000008170600003019600000084180801d0000a60000001003008180000c600000070080541206000600000010020801d0001b60000004c03008000300b6000000100205c200001b60000008402060200002660000008408060000300a60000001008004200000a60000001008008000301b6
  | 6, 3 => 0x8180801d00023600000008180802f00019600000010080801e0001b60000005402060200002d600000008170602000023600000010080800006c0a60000001008008180180c600000054020801d0340b600000020020000c02c16600000020020800701819600000020020600003023600000050020340c02c0960000004c0300801060006000000201f0800002c296000000202007807000196000000542506020078006
  | 6, 4 => 0x50120600d03009600000050180780d0300960000002012068180000f600000038080601f0000c600000020120600003019600000050180340c0280960000002015048180340c600000020180780003019600000020150601e0340c600000008180800009819600000020180000c02819600000020150600d0300a6000000b0080080700019600000010020602007406600000038080481a0600d6000000100205c18080066
  | 6, 5 => 0x20150801e0340b6000000082b060200001960000005402094180800d600000020120600003016600000020150800d02c0a600000060200741e00019600000054180801d0780d6000000201807800030166000000100205c070000c600000090040200201c006000000100205c010000c600000060200740002819600000054180801d0340a600000020020600603019600000020180000c028166000000380807c200340b6
  | 6, 6 => 0x100801c000300a60000001008004000300a600000020020602008806600000010080602007806600000020200780002c1660000002002060200180560000001008060200180a600000020200000b02816600000020020042000019600000020180801e00023600000050200780d02c096000000201f0800002c0f600000008180801d01819600000020180800002823600000050200340b028096000000081706020018196
  | 6, 7 => 0xc02c1002809600000038080a0270000b600000010080080108800600000020020800d02c1660000001008008070000560000001002074000300b6000000201f0a8200000b60000001020074070000a600000020000440c02c106000000100205c000300b600000020180801e01819600000020020600d0301660000001003008180800060000002018080060281960000004c03008200000b6000000100208007000266
  | 6, 8 => 0x10200740002c0a600000020180801e03416600000020180800d0281660000005402074000300b60000001008048000300b60000001008078000300b60000001002080000980b600000038080601f0800d600000010080000c02c0a60000003808034110300b6000000200201c000640560000001018074000300a60000004c1d0000c02c0a600000048000300b04009600000078000300b040096000000b0040081701c006
  | 6, 9 => 0x380d0300b028096000000840205c180000c6000000100205c010800060000002002060200b819600000010200741e0000b6
  | 7, 0 => 0x38120000c02c096000000381e0000c02c0960000400817060200000c700024010080081808000700014020200000c02c0a700000038000300b0280960001300817080000300b700008008181182000019700002080000300b0400970000e02002060000303870000e02037008180800070000e02002060000c80c70000e020020602000043700000010020801d01c00600008080000300b0280f70000e020020fc180f4007
  | 7, 1 => 0x402002080000300b7000000201e0000c02c0f60000e02002080070003c7000080083f060200001970000e02002080000c80b70000804c18078000300b70000e00418080000280970000e02025080070000a70000e008180000c06c0970000402018080220000a700000020000300b0280f60001300818080000980b70000e02002080000c40b70000402002080070001970000e0201d0000c02c0a70000804c180000c02c0a7
  | 7, 2 => 0x100205c180000c6000180801e01c000240f70000800418080000280f700008008170000c02c10700000050080000c02c0a600008008180000c06c0f70000e020020000c02c39700002060000300b0240f70000004c0205c000300b600000008000300b04009600018080070000a0240f700000020120000c02c0f60000004c03008180800060000402018080220780070000804c12060000300b70000e02002094000300b7
  | 7, 3 => 0x1008008000300b60001402001060200000a70000001008080070000a6000130081700418080007000080081a060000300f700013008250801d01c00700000010020601d0000c60000804c200780002c1b700013060200741e0000b7000080083f060200001670000005008048000300b6000080081d0000c02c1070000005008078000300b60000004c02074000300b60000804c200000b06c0a700013060200740002c0a7
  | 7, 4 => 0x20200001102c1060000e020010000c02c0a700008060360000c0280f70000402002060000301970002c01008008180880070000402002004180800070000804c200000c02c0a70000e0203a078000300b7000000100205c200000b60000804c02004200000b70000e02018080000441b70002102002060200002370000e02002080070002d700000010080801e01c006000020800002c1b0240f70000e020020d0000300b7
  | 7, 5 => 0x4c02080000980b600000020130000c02c0a60000805402080000300b700004008180801d0001970000004c18074000300a600002080000300b0240f70000400817060200001970000e02020078000980b70000e0202009c0002c30700008048180d8000300f70000e02002060000303c70000806036078000300f70000e020200002602c0a70000e02025060000300a70000402018080000300a700000010020801d0000b6
  | 7, 6 => 0xe02002060000302d700000010080601e0000c60000e0081d0000c02c3070000e060200780006c0970000002013048000300b60000e020250800002c0a70000001002060200002660000002013078000300b60000e02034060000300a70000001008060000300a600014008200000c02c0970000e008170000c02c3070000402002060200000570000e060200001b02809700013008250601d0000c7000000b0040200201c006
  | 7, 7 => 0xe020200780002c3970000004c200740002c0a6000180801e0000b0240f7000000801e0000b0400960000804c01060200000a700008060200001b0280f700000008000300b0240f60000e020200000b0e40a700004020020fc180880070000804c02060000301b7000180800002c0a0240f700000054020601d0000c60000001008048180000c60000e020250801e0000b7000000800002c100280960000e0202b0800002c0a7
  | 7, 8 => 0x10080800002c0a60000004c020ac200000b60000200418080000240f700000010180801d0780060000800825080070000f700013008250801d0000b700000050020000c02c096000080801d0780002c1070001300817060200001b70000004c200741e0000b6000080081d0000c02c0f700000010180801d0000a60000e0201a060200000a7000080801d0000b0400a70000002015008000300b600008060200780006c0f7
  | 7, 9 => 0xe020000300b06c0a70000004c18080000980a60000e02003008000300b70001400801060200000970000805418080000300a700000054020801d0000b60001402002074000300b70002c0100205c180800070000e020020800002c2d700000010080801e0000b600008054020041808000700000010020ac1808000600018080000300a0240f70001c020150081808000700013008180801d0001b7000040082506020074007
  | 7, 10 => 0x840205c180800060000e020020e8000300b70000e020000300b0c00a70000e008010000c02c097000080fc200000b0280f700000060000300a0240f600000038080481a06000600004020180801e0001970000008408008180000c60000004c180801e0002660002c01008008200000b700014060200000c0280970000800818080000640570000001008008010800060000e0fc200000b028097000040201808000028197
  | 7, 11 => 0x4002015008200000b700008008010000c02c0f700013094180801d0000a700000050180000c0280960000002015048180000c600013008170fc200000b700000084020602007400600000020150601e0000c60000e020120000c02c307000080601d0000c0280f70000800818080220001970000e0201e0000c02c30700000048180000c0240f60000402002060200181970000002015060000300a6000000601e0000c0240f6
  | 7, 12 => 0x800002c0a0240f60000804c180800006c0a70000e020030080106000700000054180801d0000a6000000380807c200000b60001402018074000300a700008008000300b0c02970000e02018080000b40a70000e0801d0000b0c00a700000050120600003009600013094180801d078007000000501807800030096000080081e0000c02c1070000800825060000300f700004008170fc180800070000004c2b060200000a6
  | 7, 13 => 0x20150801e0000b6000080801d0000b0280f70002c01008060200000a70000002002080070001960002401008008180000c70000e02002094200001b700000054020941808000600000020150800002c0a6000000801e0000b0240f60001402002094180000c70000804c180801e0001b700000054180801d0780060000e02037008180000c70000e020020603d0000c70000e020180801e0002d70000e0801d0780002c307
  | 7, 14 => 0x4c03008180000c60000e060070000c0280970000e020330000c02c3070000e02002060200004470000e02002000320300b70000e004180000c02809700000050200780002c0960000e020020602000041700013008180801d0002d700008008250800002c0f70000e02002000310300b70000e0203e008200000b7000080801d0780002c0f70000e020330a0200000b700000050200000b02809600002060200001b0240f7
  | 7, 15 => 0xe008000300b06c0970001300817004180000c70000804c3f0800002c0a70000008408060200780060000008408060200000a600008060070000c0280f7000080081a060200000f70004201002060200740070004002015060200000a700008004180000c0280f70000001008008200001b600008008180800003019700014020020d0180000c700014020200741e0000b70000e020020803d0000b700014020200740002c0a7
  | 7, 16 => 0x8170602000019600008094180801e0000f7000080800002c300a40a70000402002004180000c70000809418080000280f70000e02018000110300b7000020fc200000b0240f70000804c02004000300b700008008000300b06c0f70000002002060000301960000e020010800002c0a7000080081808000030167000040203f060200000a70001300817060070000c70001402001060000300a70000e0203a0801e0001b7
  | 7, 17 => 0xe020180000c06c0a70000e02020078070003c70000e060000300b0280970000e0203b008180000c70000002002060200002360000800818080000b40f70000e02045008180f400700008080000300b0400a70001402025060200780070000e020200001102c1b70001402025060200000a700000008180801d00019600000020020600003016600004020020602000047700008008000300b0c00f7000080801e0000b0c0297
  | 7, 18 => 0xe020180000c0c00a7000000201e0000c02c1060000402002060220000c70000e0201a060000300a700008060000300b0280f7000080543f060200000a700000020000300b0400a60001402002060200002d70001300818080070002670000804c1801c000300a70000e048180000c02c0970003f060200000a0240f70000e0601e0000c02c0970000804c01060000300a700000010080081808006600000020020800002c166
  | 7, 19 => 0x400817060200880070000e02003008200000b70000805402004180000c70000e0801e0000b06c0970000e02035008000300b70000e02012060000303070001300817060000300b70001c02015008180000c700002060070000c0240f70000e020180780003030700008048180000c02c0f7000140fc180800002809700002004180000c0240f70000e0800002c1b02809700000020120000c02c106000080601e0000c02c0f7
  | 7, 20 => 0x402002080220000b70000001008008070000c600000038080601f0800060000001008008010000c6000080801e0000b06c0f70000003808000110300b60000e020020e8200001b70000e0201f0800002c30700000020180801e000196000040081808022074007000140080106000030097000080800002c1b0280f70000804c020000c02c1b70001300818074000300b70000002018080000281960001306020074070000a7
  | 7, 21 => 0xe0203e0081808000700008008010800002c0f700000020180801e000166000000100205c2001c006000080801e0000b0c00f700013008200740002c1b70002c02002060200001970000002002060200181960000002018080000281660000e02018078000303c70000e080000300b028097000080800002c300280f700013008170800002c1b70000e008010800002c097
  | 8, 0 => 0x380800818080000303080000804c3f060200000a703808008180800700026800000038080000c02c0a602002060200000c02c0f80000e02002128180000c700008008200000c02c10700014020020941808000700014020180801d0780070000e02002060200f400703802060200000c02c09800014020180801d0000a700008008200000b0c029700000050180801e00009600008008200780002c1070000800825060200000f7
  | 8, 1 => 0x804c02060070000c70380806020074070000a803808008280800002c308000020fc18080000240f70000804c02004180000c70000003808130200000b60380800817060000300b80000e06020078070000970000e02001060200000a70000e02002060000301b70000e008180000c02c0970000e0602001c000280970000e020330800002c3070000003808048000300b60000003808078000300b6038080d40206020000388
  | 8, 2 => 0x3808008200740002c1b800013008180801d01c00703808008170800002c1b800013008170602001c007000140083f060200000970000e008200000b06c0970380800801124180000c80000e02002060000303070000806020078070000f70000e02002068180000c700008008180000c02c0f700008054020fc180800070380800818074000300b800000020020000c02c106000080602001c000280f70380806036080000300a8
  | 8, 3 => 0x380800818080000980b800008008200000c02c0f70201300818080000300b80380800801060000301b80380800817080000300b80000002002060200001660000e008200000c02c09700008008200000b0c00f7038080d402060200000c80000e02012060360000c70000e020180d81e0000c703808008010d0180800080000e02018080000440b70000e020180d8000300a700008008200000b06c0f7000000200206020000196
  | 8, 4 => 0x804c02060000300b70000003808060000440c603808060200740002c0a800000020200000b0400a60000804c18080070000a703808008010800002c1b80000e020180801e0001b70000e060200780002c0970000e0200205c000300b70001402002080000300b70000e020180800006c0a700000038020000c02c0960000e060200000b0280970000e0203b008180800070000e02003008180800070000e02035008180000c7
  | 8, 5 => 0xe020180801e0003070000e060200000c02809703808008170041808000803808008180800006c39800008060200780002c0f703808008250801d01c0080000e02018080000c00a70000e00801060200000970000e020020942001c00703808060200741e0000b800000020200780002c1060000402002060200880070000804c180801e01c00700000020020000c02c0f600008060200000b0280f70000e02002074000300b7
  | 8, 6 => 0xe0203f0800002c0a700000038180000c0280960001300817060200000c700014020020041808000700000010080082001c0060000003808080000440b60200206036080000300f80200206020074070000f800008060200000c0280f70000804c020800002c1b700013008180801d0000b70000800801060200000f70000005008008000300b60000e02035008200000b70001300817060200000b7000020602001c000240f7
  | 8, 7 => 0x3808008250601d0000c80000e02002080000980b70000e02002094180000c70000402002060200000c70000002018078000300f60380811435008180800080000e02002004000300b700008008180d8000300f70000804c02080000300b700000020180000c0280f60000e02018074000300a70000e0203a0801e01c0070000003812060000300960000003818078000300960000e020180801e0003c70001402018080000300a7
  | 8, 8 => 0x2013008000300b60000e020200740002c0a70000804c180800002c0a70380800825060200002d80000005008048180000c60000e020021281808000700000038200780002c09600000050080601e0000c60000004c020601d0000c603808008200000b06c4b800000038200000b0280960000005008060000300a60000e02002060200003870000004c0205c180000c60380800818078000300b80000002012060000300f6
  | 8, 9 => 0x4c0205c200000b600000008200000b0400960000e020020ac200000b7038080d402060200f400803808008250801d0000b8038080e8180801e0003c80000e02002094200000b700000020200780002c0f60380800817060200001b80000e020020d0180000c70000001008008180000c60000e020200741e0000b70000804c180801e0000b703808008200780002c1b80000e008180800006c09700000020200000b0280f6
  | 8, 10 => 0x2002060200740002c0f80000e020020681808000700008008200740002c1070000e02001060000300a700000050080801e0000b60000804c18080000300a70000004c020801d0000b60000e0203a0601e0000c7000000100205c1808000600008008170800002c1070000804c020041808000700000050080800002c0a600008008180800006c0f70000e020020800002c39700002060200000b0240f703808008180801d0001b8
  | 8, 11 => 0x402002060200001970000e020020000c02c1b70000004c02060200002660000e0203a0801e0000b70000002013060000300a6038080d4020fc180800080000805402060200000c703808008200000c02c30800002060200000c0240f70000001008008200000b60000e020180801e0002670380800801124180800080000e02018080000980a703808008200000c02c4880000001002060200740060000e0201801c000300a7
  | 8, 12 => 0x3808094180801d0780080000e02025060200780070000e02002078000300b703808008010d0180000c80000e0202b060200000a70000e02002060200003c700008060360801e0000f703808094180801d0000a80000002013048180000c60000e02025060200000a703808008170fc200000b800000020130601e0000c60000e020020000c02c4870001400818080000300970000806036080000280f70000e0083f0800002c097
  | 8, 13 => 0x1008060200000a60000004c020ac180800060000e008170800002c30700013008250602007400700000050020600003009603808060200000c02c0a800000020130800002c0a60000004c180801d0780060000800818074000300f70000002015008180000c60000004c180801d0000a60380800801060200001b80000e020020000c02c3070000e020020e82001c007000080083f0800002c0f700000008180000c0240f6
  | 8, 14 => 0x8008200740002c0f7038080083a060200003c80002c0100800818080007038080e8180804d0780080000002015008200000b60000e0fc18080000280970000e02003008180000c700000008200000b0240f60000804c02060200001b700000054020602007400600014020020601d0000c703808008180801d0002d80000e02002060200002d70000001008060200780060000e008200740002c30700000020130801e0000b6
  | 8, 15 => 0x400201500818080007000140203f060200000a70000800801060000300f70000e020200000b06c0a700013008170fc180800070380800817060070000c800014020020801d0000b70380800817004180000c80000e0081801c000300970000e020020e8180000c70000e02012060000300b70000e0080106000030097000080fc18080000280f70000e02018078000300b700000050020800002c0960000e020180000c02c0a7
  | 8, 16 => 0x3808008180801e0001b80000806020074000280f70000e020200780002c3070000002015060200000a60000006020078000240f603808008200000b06c39800004020020fc180800070000e020020e8200000b70000e020200000b0c00a70001402002004180000c700000060200000a0240f603808008180800006c4b80000804c020fc200000b70000e020200780002c1b7000000840800818080006000080081801c000300f7
  | 8, 17 => 0x8060200741e0000f70000e020200000c02c0a70000e02018080070001170000005018080000280960000002015060200780060000e02002004200000b7
  | 9, 0 => 0xe020180801e01c0070000e020020601e0000c70000e02002060000300b703808008170fc180800080000e02018080070000a70000e0083f060200000970000e0203a060200780070000001008008180800060380800818080000300b80000002013008200000b60000005008060200780060000004c02060200740060000e020020604e0000c70000005008060200000a60000004c0205c180800060000e020020ac18080007
  | 9, 1 => 0x3808008000300b60000e020180800002c0a70001402002060200740070000e02002080000300b700000050020602000009600008008180801d0000f70000002015008180800060000e020020800002c3070000000818080000240f60000e020020801e0000b70000002013060200780060000e020020800002c48700014020020fc180800070000e020020800002c1b70000002013060200000a6000080083f060200000f7
  | 9, 2 => 0x38080800002c0a60000003808130180800060000003808048180000c600000038080601e0000c60000e02002060360000c70000003808060000300a60000800818080070000f703808008180d8200000c803808008180801d01c0080000e02018080000300a70000e020020041808000703808008170602001c0080000e00818080070000970000e020020e8180800070000e020180801e0000b70000804c020fc18080007
  | 9, 3 => 0xe020020fc200000b70000003802060000300960000e020180d8200780070000e020180d8200000a70000800818080000300f70380800817060200000c80000e00818080000300970000e020020602000030700008008180800002c0f703808008180801d0000b800000020020800002c1060000804c020602001c0070380800817060200000b80000e02002060200001b70000e008180800002c09700000038080801e0000b6
  | 9, 4 => 0x804c02060200000c70000005008008200000b60000e0203f060200000a700000020020800002c0f60000e020020801d0000b70000804c02060200000b70000003808060200001160000e0200205c200000b700000038020800002c0960000005008008180000c60000e020350081808000703808008180801e01c0080000002002060000300f60000e020020601d0000c70000e0200205c180000c70001402002060200000c7
  | 9, 5 => 0x3808008180801e0000b80380800825060200740080000e020020941808000700000020180801e0000f60000e020180801d07800700008008180d8200000f70000002018080000280f60000002013008180000c60000e020180801d0000a700000038180801e0000960380800818138200000c80000003818080000280960000e02002060200002670000e02002060070000c70000e02002004180000c7
  | 10, 0 => 0xe02002060360800070000003808060200000a60000003808008200000b60000003808008180000c60000e02002060200000c70000e02002060200780070000e02002060200000b70000e020020604e0800070000002013008180800060000e020020602001c0070000005008008180800060000002002060200000f60000e02002060200740070000e0200205c180800070000003802060200000960000e020020fc18080007
  | 10, 1 => 0x380806020078006
  | 11, 0 => 0x380800818080006
  | _, _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x23b80b9b033d3af1
  | 6, 0 => 0x6278a0406038636f5f8baed95f1a90705d7251395b5fc3705aababe45a9d1a2d5a2ff0635852fdd4539fcfe851f3a52851f2389e50e936d44e4e23664c41a40d4bc449d54a2237fd4815b8a446ec72b14654ab3441e623aa37fd23fa3728b190348b33e3343951e233a436fb2f3302db2a0f474b292453a2262ec8d62560818a24cfbc5522fbc66f20a3d0ec1df577681dedee811d273b5e1c2647501a8faf3f19a2c0c917fa5be717be932e1782412a15f6ebfd15ba99f91422f61713350bd4121676be11cb009411c78522118eae90116d64a30d41793a0c5b61f30bb6dee70ac1beb0073d441b0695d34703a0dcb9037f4389031158b201d93588007e9af4
  | 6, 1 => 0xd505768ecef08b68cb4da05aca287b8abd8784d9bccd9b23bb89843eba93c1ceba5916b7b7c74c1cb66ed765b5e00c91b3f7f9e5b242ebfcb0737f50aca5e51fabbaf176a95f8081a14344bc94d6d933945b1db29121b84690aaedca902f32498e96cd778dcafd378c1ed2778b4399298b1c7a6e899f11ce87f2e70e86162b6785ef7724858f3fff820f01e581da55ea81c38bbb8117a000807fd8838012aeb97f8e30e17e6c85827d32bfec7cebb4977c53ed1a7c43aa167be6c3507baf6a0e799e0aaf77d6637e75e5161c743db843740676d973aa7815736eaf5c723ecfa871a7082b6efdd7e86e12e43f6d7b1cc26be7482a69847c3c6650e701647e2d35
  | 6, 2 => 0xfdad4a1ffcf7930dfa020841f7e7cf77f6f8c872f2ccdd09f00b39e0ebdf4e77eaa48f06e9e79f4be81ff81ae4df005ae436436ae3f40cb1e300ea48df1f830bde846e10dafff37bdaf90928d93161f7d75282f4
  | 7, 0 => 0x2ac4132029d7f61f288a39cb283c35442716ca5a269bae022554747f253f02802532f57524fa8c3a2458fe58238b05762291572721cff9ea2113171721070a0c204e25781f3b5ff91f1f13721e84b66f1e656bbe1e50cc261df3941c1d494de51cc9aae31bd57cfd1b0f749019a01bab18fa58ac18e9739e1821cc4e17f4a49117e89bde17d8747a1757d1c91726ad29169d0c12165a251d15f691ae15bacb3c15284a6214bd883513ac891113192d5d13100c88129d47bc12398fc6122e39b4107799e70eaff2b60d72ae360c5102d70b89f47c0a84074d09ee33a109bc9eb708fa05bb08e11cd808bf106702549d1901985a060163c83d00d111cf001cd26c
  | 7, 1 => 0x581ec16b57cf3bd057747b345600aa4c5468f5d954500e0c54117fa953f2d60253dd800c539aae8d53488fcb532b6862526e78a7521fd1e051d4bee350dc5d1450b04f4a50a6d176507a43374f5377b14ee9fe124df3e6774d65d9b64d2256e14ce8b9cf4c7ae60d4beeeb144b73f4304b6c022e4b278c484a8c5a444a4f49f849e15f2148f66b7845bf8fc14566c4564386ccd7413608674060754f3e76e0663e3cd08a3ce117703b487e0b3b19703f3a4af4fd39ab777e399f6ecb399ce37837285f0c370b7fd436ed84d6368df3fe3682986236369d81361af436359023d13496947132b222ec307b2c712ec38f222cbfa3082cb625342c2e2b482b31e6e2
  | 7, 2 => 0x8164fc2f8098f830808b9c2a8081354380456c8a7f0d6d5e7ecd2a697e7dc5597d94475f7d7ddb0f7d258cd67bcca02e7bbbe5307abdfbbb7a51d9f079f43dff79c6db6278343ed777a0b4c57770766c75f04b8c75c852967327a42f70b9214d6ff45a116fc41d776facedf16da5be016d0400606cfecf456cc7c9c86c8d35e46c3c7a6e6b98320e6addd3466a3cecb7677662ae6773d75b667feacf6537004964f8be4364ef406f640d916463f741cd62ecdb54628c307662737ee5625943d260c355066072c7385f840a0a5f7fa1ce5f4843985ed4c93d5eca62565db632c55d6d2fde5bfb27395bc708225b53b6655a589a53598a475c589b0703587bf975
  | 7, 3 => 0xaca17106ab6cecefab3a2df3aa1f8760a5f39bf7a4ab3c12a3e612afa32b12a2a31bcf1ca24fcb1da22fc9dfa207736ca12f14d8a0ab181e9f4607a89c7f2cb59c2b10579b82ba4e9a56d5009a0a8d5999cdc3bd9927495998f58fa597a665a0979073f697815ed39640c433962d232395f2357194fe60f194c9a43c94b504a492c6345291c64a089163c0de90f23e6c8f81ba828f605b508ee5bf138e9a48e98e3cacf88df1d2878dc5dbdc8d5695b18befc8128afd98af8adb7c998aa570868a10c18f8999f073892bd4e9892aaa488886273c8836bdbc86d3cacc86af91308679851d8674c7dd84b7879384ad20ac8474ac608338efda8291e7f382299a25
  | 7, 4 => 0xe890c7a0e7ad1b9be73e490fe6cc9e55e64fcc80e61b20bbe601791fe5bce821e51032aae453798ae2d7e9e7e2c4f7bee2b4c1b5e2a0b2ece16418ffe11042b6e0278e21df9c71cedebe464fdd8951fedce4574ddc959c6bdb708665daf5ec39dae01222d9f51e79d9af6823d80c1511d7e7c0f2d799ad84d77af439d6ff38b8d4c353cad4b3b6c3d3bbd589d3771324d06f183dd03d098cccea5b41c8950f23c81cffd6c7f45315c3f1146dc3bbbb06c2b6c9bfc1304ca5c12e2d21c0fef81bbeb56bffbd641d29bcd30cb2b967552cb93831c0b90f75b2b6554224b5e2da97b5c9f2cab4e2eaaeb3dac829afdb527daebea888adc85de4ad08adcaacfbda90
  | 7, 5 => 0xfeb3fc7ffd684085fce1f70efc5d7936fb595a70f9eca589f9cbc57ff912f26bf8b60ba5f8a46305f7a8900bf72d6f07f4e65682f43fbec1f306b548f28af7e5f10d0098f02f86f0eff52019efd7a776ef9ff596ef37c4ddef0e17fded9716a7ed6da462ebc934b0eb13d531eb07c826eae22c94e8cdeed1
  | 8, 0 => 0x4a52c9a847a1183e4622c8e141afc2e94127cfec3f8612143e78967a3dfd75763bfb2e9a3a23a583385bfe5236a4714335debe07343012e932993b1f31b23303312641d42f9df5402c1ff2cd2a97a6392994fe2d2970b95b29287e7b26f7949025a66fd02459586d23b45dbc2365a2da2241647122408cd4217a846721549ba720c524e820078b1c1fc9e4c61edc1b801e69b3f31e4cdf2f1d3b156a1c7dee0c1c61a1851b935a391a8bdbf8185202a317261d5516e2a9be151b028d1441141a141c1d4e13c1074f1219ae6d10ef172410d8e67a0f992d2f0f6515920ac11adc0931f17a07cce10407b064b60506061103a31321017c69010143f4b50008382f
  | 8, 1 => 0x81c5f68f811afb6c807b7ded806f753a805f4dd67de7f12c7ddb86437dbd8b457ceafaa57c33626d7ac069227a2650eb78fe73437736cc127573ab5a7410cdd87332d99f730ae0a972750cfd70a7fc8e6f5a403a6ca6efcb6ae21403699503786957eb2b67e31d8667d7107b65ef19e16535722d631f14d562d0c17461df7aff6122c1df602f69675f75d18f5e9719175ddf8b0b5dd54a4d5cf6d6765cc6981d5c8ad1ab5c6c91c05c6bba235b8d8ea45af052375a7c8f8059b39fa25909963558fe4023585e80d25840a657583fceba56c466ce55f831e255be878854b709475403472e5259faeb51929c1f51540dbc508b1dde50465b795033f4f74ed6a5dc
  | 8, 2 => 0xb35d3c53b30c80ddb268387db25f6c26b17d44d4b11a6857ae46691dab9543f2a9bce1c3a7935b75a6fdb9c2a5f7c6d0a2d1ce59a29c227da223bcd4a1edca25a1ce1eb3a128a0c2a05a4dcb9f9259309f609f7c9ea1cd929e9f423f9e16fd2d9d1d6dcd9b53fec49b38fc489b34b4139b20147b9ac2dc719a18963a99ad1b309998f33898a4c55297ac6383965d8ff1960e658895e8cc9e94c3ece694a7bccf94a6cc2993b8c03e934aec7c9334c38493296d72920fe8be91f792b7907bd1668fc671e78f08d81b8efd82098db51e9d8cdfd7b48c6875848b7f3b0b8b1830838a56d34689d5d54487534fa286ec451a85b0652d8550843f832b0b5b8226f507
  | 8, 3 => 0xe9ebd58be9300795e91fd18ce90bc2c3e79446bae501fa2fe34f3324e2a6893ae252c0bde0bb1833e01a77fadff74fc8de7724e8de52d0c9db99aaabda26e560d8965077d88ce7a4d833c74dd7a2daded56a4f58d54ea324d364aca2d0e0c7fed069f6e2cffab0b7cf06c42bceca1041cd7f979fcd7619cbcd498b8cc9f19f36c94a2e62c8f9a094c8433c85c75ba299c7513bb2c74b6e1ec5c5b3cdc4820095c44de17ec121e05fc056152cbe7f0b3ebe70bb34bcca6bf1bcc051fbbc985905bbf123debaa6ab3cb9f33d1fb9d528eeb9633670b817c660b7e8b894b7c53875b770d76eb67abfd3b64709a9b5a9303db57799bfb475c470b3bccd2bb397d037
  | 8, 4 => 0xfe790ecdfe139fe2fda5a2ccfd507d98fb4d0daefaaace98fa96c21afa4d2364f89be883f7212245f6c38654f6103fbbf58eaef7f503872cf46ffd1af3d8b439f2979aebf25caea0f20a3462ed37ae2cecc3a266eb7b4281
  | 9, 0 => 0xba02e00eb9dae718b52b46a7b0ff5b3eb027f19aa9aea948a6ff6fd6a3c6dce5a083a6119f10acc69f0fd5299d946d3d9a0a5dbf9862a28e975b244d91ea4ae28dbe5f7986d3b88b7f69831a7da1dbe97b0019587975f080684a8ad66824a21666d7918b669a793e6331a7f461d142845f2209125d8a60885b22191e5a910dbe57bf1d9356f62db54bd60c8044e3a65144208407411d29d33df128b43b4003893967a15a36c28574327878923246e21430000e042fdbc9322e4c8d2925472b5722e8fde3227a167b20f6ebcf1ecde3051ebd127a1c1ea9931ae64582101a34d10e1b748d0c95ba3c07e778d807261b9b0660210503bb8d6f021fcc9400333cdf
  | 9, 1 => 0xfffa53b0fe953ee4fd4ac642fd2e962bfbbb9ce0fa8cd39af902aac2f84d4b43f78fb177f4061467f384a9c3efda28fee9a1d4c8e8bdd094e6625f9fe571d401e204ba82dbb9b2fbd74bd7d5d5d8de8ad5cd8878d52dc927d0d28f83ce235611cdbc4b89cba5ee31c7c13875c30368dcc1906f91bc8a208abae0d447
  | 10, 0 => 0xfa71243ef7cf61adf64538d5d48e65e8c045f6efad6a7fad9f495ed09dc63424832f695a751c9398658d18e94a8b93de3fd2b1313e5fb7e6395968df36aa2f6d2289b96a
  | 11, 0 => 0x3d153f44
  | _, _ => 0
def CV1 : Nat → Nat
  | 0 => 0x8000cb800b94008ac0b14c1aa00000c512700000182ad3c00c344aa601a7ac005bc3a81a2671912b501a100000cd924bc1ad881a800000781a2fc01000000b4002782a3503a3ec1a21000c280084800c6001080001fc1abb4010b400500000f5126002a2342ab00000181aa3c1a1000110000048008000003400220007b02aab03a81e163cc3a198008bc008b42a588001b1162fc006bc1a2b82b000000d41a5
  | 1 => 0x43a614002781a3b8002b000c00000000000000020010282aa00000c42a800000a02ab2d121581a6000005c00800000a02abc81a3b1121c02a2400028400ae40085800279162282a2401ae7c0024400a0c2ad64001380010000030001a000b00000384afb4006f9a628c1a1c42a5042a81c006bc008a400e601aa00000581a89c002d9a62380021c1a5582a200000e02aa383a3c516b382ad7c1a350006642a2
  | 2 => 0xb01a3f8001d800800000841a1e400548008182b0f42a23800c8c1a3e192cd01ad78004241a19c00520002d02aa8c2a289167eda6200000541abb82a2f82a68c002a82a97c1ab640a92e267d41a3a82a6a4008b80021c1a15000600000fe3211a3263512111162e1a620000000000e8003611218c1a24d1210000000000bc2a150002c43abad929544a1081a1401a26c008e5121ec002c0008102a2d81a641a6f
  | 3 => 0x21a28400032c011dc008d81a1f82a6602acd80020d122c6163ac2a200000ec008d02aa441a24c2a2b41ac00000c5a627400820010b84a4a81a26400600000641a2f02a2001a250003381a878005fc1a2c5a28581a1f81a800000fc1a1d800de4008f81a2f40039c2a7000001c1a6d02a65400a00000b82a5403a8f400c4c004f81a314869401a2202a6ac2abdc00189121e82a21c1a23c1a861121502aabc1a2
  | 4 => 0x643a3e01a2e42a2f400326126602ab741a2783af9800c811214e32400000903a2901a74116d2c1a154002643afc83a8b41a4802b00000000000180100000bc000164002a401022321501ae6000800000942a2a81ac301a2542a200000e43a10c002801aa3da6200000b41a2942a1fc002801aad0008dc3a3b82a8dd1225c1b100000881a4941a8e800c241a2d41a10000000000bd122d800bf01ae7400b842a2
  | 5 => 0x441abf516ae41aa000003800800000500011400d000007c1a25a32fcc010a01a1f80034d126202b000000481a1440089c0102400541163dc2ad4000b7c2a1f82a2182a200000b0008fc1a2cda62e41b1d41a8000007c008000009000cb82ab204a1381a2402a6b400200000a8008a42b030001cc2a2081ab81121181a2cc3a8e8008581a200000b81a28400249122d41a800000fc0020c00cf02a8643a1981ab
  | 6 => 0x902a2c02aa14010b01a200000e41a200000d9121f11250c1a2c01a100000ac00800000c0002040036c0026400b042a2741a4e000800000802ab841a200000dd925b5926183acf82a20000000000dc0039112b981a2b01a868002081a1a42a2b5121700012c008801a2300097400fe41aa08008cc00b281a1d81a5a81a2d5a62a81a254002680076c001301a8f8010dc1a2ac2a6404aa9c1a2d000139a2838008
  | 7 => 0x282a1ad1211c2a2041a82c003a40029000100000523212da290c1a5dc1a200000401a2701a2cc00b38002401a48c2a2a01a69c2ac4d121780013c008f81ad0000002163c01a1f42abc000100000044a1e6267c03a83c003f81a500000c41a2883ab6c1a1341a1c116200000b400674002e82a9b000cb5123e02a2ac1a2a2321bc3ac400057c00378002eda294c0029000db1a62781a6841a2182a28c00800000
  | 8 => 0x2800c0000038001d01a2cd12bfc008391214800b401a2000007c2a32c0089c1b074002d83a4c01ae91a31682a3e5a21cc00c1c4a1a8003743a35c2a2a41a800000b400a10001a42a2f000c401a2840029c1a2fc1aa081a8680106c003319264000b3c008e0008e43a3e000199a629516d2800b6d124000000000094006dc008582a20000009a62f81aa44008901a1e800200000001a3b800c400020000c
  | 9 => 0xd82a180003302a200000c41a2ac1a2702a6d81b0dc4a125162942a204008343a1882a1d800800000c02a219a625593006124801a3fc2a2d41a21212600000c42ad09121b1a2835a62000002232129162bc003ac003bc2ad94008000005c3a12c1a20800161162f43a1fc0080c0028c2a3d40079000e401a1a9a626c2ad682b0b42aae82a248008702b066326243a1102ab8c2ac082a8b800f342a2c82ad00000
  | 10 => 0x25a62e8006982ac5c3a3441a100000000007400270008a5a62a9a62a43ac0000000000502a2802aba42a2101a2d01a2201b1b000138002000006c3acc88716c00b8da629c00a5400c4c00800000f82a260002000013192b00000d83a2651216c2b03c002542ad2c1a2a0002cc2aaec2a66c2adb9a62000008c1a2ec2a28800c2da21d800b000003c3a3a83a8040015c1b1301a2642ab00000a80019800bfc1a1
  | 11 => 0xdc2aa11163dc1a8c02a888008c0005743acdc1a330008bc010f01a100000481a600000cc1a6cc1a72c1a24c4a6fd12b7000b00000ec0013800c51a62381ad00000c00025800a74008d8008a01aa39a62b4002ec010cc008081a22400b00000dd92688002f000b804a1fc2ab6000c000003e321402a8f41a188010f400ae42a2c41a70000000000d400fa632190007942a254002c82a200000002a1c81a2bd121
  | 12 => 0x4c2a3881a1b0008e9121942b0f800c2e32fb5a62cc1a81c00520008642a6f43a3742ab102a1f01af7c010dc1aa242b00000039162302a2141a280002b42a5942a100000ec00b00000c04aa0000000000381a82c2a3300050da28c02a1080013d122c1a62e01a290006ec2a5f400891127e9162e81a168001104aee41a86800c3c1a189125482a3683a88000fe00032000875162d02ab0000019921f400818003
  | 13 => 0x141a20000029121f43a264008d8010000005c0b140005482aa40008781a8980089c1af242ab000001c2a21000880010141a8c4002781aed42a2fc1a2a4003cda21341a2000000216980002a82ad9c00ae80010a321281a67d9215000100000943a2c0008781b0e8003441a2f4006a83a644010602aaf02a2b80029c00812124000004c1a2e02a200000042ab00000dc1a800000ac1ab00000002b07000805121
  | 14 => 0x242a80c1a7c4008483a3342a7000003c010301a1d0008f82abd9a28642a225121702a1a0008700b180003c4008000002c2a28c1b1f0001942ab1c3a1cc0033000840010e8004340083d16afc3a16c008541a8480081c002b41ab000000800de0003141a389a62ac002943a8e800c31122b0003a800ce03a35c1a800000000008632691a2100000301ad582a2742abe0010942a61d12200000202a200000782a2
  | 15 => 0x642a32e321d42a200000900029c008242a77c003f000c00000382a68c010c0003a4003dc008c11210000000000d44a1d84a114002042a289a6255029811225c1a2b4008043a2519260000068002a81a8541a3e903100000080087801000000a80014c002301abf400b14001f8002040020000000000c81a1842a5301a2c42aa9c2a27c00cac00b00000901a8340075112aa82a4d00105001000000000001400c
  | 16 => 0x603a13400bf03a200000c0006080029c4a6ca163941ab2212a61a2b04002fc0038800244001001a28a126b41a21400100000842a2c1122340085400234002a40089400a7400b6e32f9c0017112220008144a600000951625400200000be3213c00b7c00259a62000005c2aacc00b102a218871e03a1ac008144a1cc00b58001843a2c42aa31127a42a28c1a17c00fb400a7c0024000200000dc002b000848003
  | 17 => 0xc000eb82a2b5a2100000e82ac2c0085c1ade42a200000542a2a82a21c1a21c1a2542a28400c2c1a2a400342321342ab581a100000ec2a5f03a28c1b03d1637c003902a6181ab142a5d1163000006a3262c3ab183a100000d42a28000a004aae80020000084003b81abc4003682a2802abbc1b0f81a266321302a2ac2a2a42a1984a1b42a2311631c1a1101a80000000000d42a23c002f42a7000000400dd02b0
  | 18 => 0x74001ad1212c1a55c2a14400b482a12a321e000c0000000000a02b08512b0000060008e82a200000d000de40034632fe23210512662126a82ae082abd01a81c008dd16efa3210400e881ae0000000000103a131121e000d3000f941a2311620000094003103a31c003e01a80c1a2fc00b701a1b000de80085400319165943a81e16348008780029c1ac2c001041a8e80083c1a2883a10c2a2041a2f1a6200000
  | 19 => 0x340023400a5c00300000941ab101a400000982a2000004da62c83a6cc2abd01a800000fc3afe81a8f81a289121e192bbd9639583149a21681a2c0003b84ae741a27c002182a2441a7bc0081c2a3181a2b41a26c0062c1a1001a21c00800000703a8e81a4f400c363216400f00000002a8b0008c9a62f01abd01aab4002341a1683ab642ab10008a01ab8800185a62282a84c1ab742a2da12648008dda62242a6
  | 20 => 0x401000000a01a2c800c902aaf4010000006c1a4880024da21781a258002f01a28800800000dc2ab00000c42a8681ab440027c00ad800adc3ac7c2a2b02a6e02b085121e01a5c01ab782a27512100000381aa00000a43acb02b0200088400d5c00f041aa102abbc004000002800fe8002683a385166940061c1a1dc1a8b01a2c42a2d800cf400200000000004000874008dc008781a10000018008003a4482ad
  | 21 => 0x541a151923943a2102a2ac0035c2aa281a3401a8c83ab11a21b84aae02ab882a20000000000f01a29c1a100000c41a3b03a20000000000099215c1a2a916dfc002a83ab00000601a16000d682a19c1a10000035a620000000000f41a130011541b0ec2abdc1a108008240109c2a2bc008da321a81a2be32400000642a70000000000c02a25c2a2902a2fda28842aa000006400d9d12100000982a74192e00000
  | 22 => 0xc4a129167581af4916b941a3a000d58831b81a35c0023c1a37c0060000008008702abb42abb42ad000005d921e80b1683ae980102000c4800fd8005202a2581aa3400b00000042ab08008540085da62002aa0000011a289d163cc002fc00bfe163b4003c000b3c002dc3a11c00b2000439a629c1a5dc008d2321b81a801a62401b04c3a200000fa321202a60000000000cc00fc01b1000005000fb4002801a2
  | 23 => 0xa800a0592600000e5a620000085a62000005400b00000000000000091121bc002902a21801000000f01a279121a81aa11923042ae581ab000085c00bf82acb82a6000001800bd42a1b000c842a6000002c008000000000000000e8001bc2a1b01a8e81a3c0006f83b1a400744010581a1382a5441aaac00bb80020c2a175129d632f00000f43a28c00a00000000003000dc81a30212600000a01a25c2a3
  | 24 => 0xf82a2904a100000d192100000b02a368010bd1667c00871923f512200000ed121b0008b02a27c1a7a43a151a623512100000241b15c1a600000000001a16328006bc00a281a7383a32800a00000601a3a8002580059c1aa381aab41aaf51213800200000fc1a87c0012da62242a6000002c3a6442a11c01058002dc3ace81ab742a5781ac00000204aa7000200000f000d000000000000002000005c1aa00000
  | 25 => 0x501a204001e43a89c1a70a26744001321630000b00000000003000ca42a300000202a764001e80086800a403a200003f0002ec0029801080008000000000015a21b82a239122fc1a4ec1a29d16200000f800b202a2d80023800dbc2a3602a2f42a17c3a1101a2202a2001a2b01b0142a2901b1ec003ac3a17c00171121941a299121c4001c02ab101aa58008304aacc1a5c8002000002c3a6981a2c01ab20001
  | 26 => 0xd02b0ac00aa81a278010481a28c002ea32100000bc00e9800645162981a8ac002343a1b800100000482a2900a968006781aaa81a8c41a2101a274008000001400fe4008b83a23c00240008341a1c91623c008f5a21f400a000003c008440089800c00000744aa000006c1a7903a1300026c2a290010d6267a01adc02abdc0010000000000444aa181a80000034006000000000069923643a299926801a858008
  | 27 => 0x701b0d40083c2a2e01ab5c00800000081a1583a2000000c00d5000f2c2a26e321f02abc400100000b516ec42a2203a17c0027800234008e01a2e4003981a1281b000000841abfc3a8702a28400ba1a623c4a101122942a2a81a33e3213c2b0240022800c0000045a283800b48002cc3a305924282a300002dc1a8181ab00000e40085800194001880027c1a1ac3a3fda62641a2d43a8000000c00a0000000000
  | 28 => 0x50002ac0086c002f5a31280080800dbc0022c00a682a8702ab95a28000006116adc2aa303ac6e321982ad6c0083c003c8002302a8cc0084800800000e82a400000841ab8000225a21881a8f9121141a771a2bf800c90008ec0086c3a1a41a2fc3a1701a8c9a6204008b42a19000ac44ae44001441affc1a2382a32000b08010580089c3a32e2674c4a40000061a6200000e01a280003e84a6642a8e41a2c9a28
  | 29 => 0xd42abd112b5c2a2782a26000f21a62b9122084a414006d81a200000180035400d342aa3800280008841a2d400c88008d40087800b000005c3ab5c3a6000000000022321243b0c400ab1a62e03ab7c1abd02a278008bc1a119963f800500000e5a62802ad30008681a200000000007400800000e01a2623213400ca81ade41a168001b02a2501a8d42aa002ab000004c00a7800cce1630c2a800000e000265a21
  | 30 => 0x303a800000a83a3ac2a3501ad641a2d0001541b1442b0e41a5842a6d80020000068001f03a1959210000040010341a15c3aeb0002c5a6200000dc002a400800000701ac142aea81a20000000000301aa7d1224c00300000741a3d81a2202a2940080000000002a01a200000681a82c00641126b02aabd12d1c00c802a210003bc00c1e26758005fc1a880008980023800880002e4002b82aa4001000000e42a3
  | 31 => 0x8002f4002702a244006dc00b081a2181a1582a2d02aa7c1a100000e800840008201a2000004800254006fc2a6141a3ac1a821162a800cbd9212c0082000c0000024008362674400a8d124b82ad382afbc2a25c00b7d12d6c3a3e4003783a3f03a374002441b1680024da62a41a2f800215121dd16700000ad921142a4c0008a43a1c81a23401000000281abf4003c800f75126a800cf800f982a200000741a2
  | 32 => 0x7c2a200000041abd4001482aa000002c2a200000bc00cf0006002a59c2ab00000701a500000c1165702a24c2ad00000fc831ad92bb4005de32131a280000000000541a2d5926d81a1380023c0020000000000b81a24c3a5e0006c000228011e400b7c002d02a18112afc1a19d921bc2a62000b681a100004082aab1a28e400a482a2bc2a25801094008dc2ad000001c00200000442a22c0084c2a200000d0002
  | 33 => 0x41a289912121924b8003b232100000f81a3982a22d12b982a45000100000802a2000007c0021400d1916238002741ae46321000000000000002c81a2b5a627800a543ac8c002340028800f54001b81a2383a2e01a100000841affd163280023c1a83c008a1a628c2a5582adbd122641aaeda299c003f43a2cc00c7800258003401ae31a62b000ccc002102b08000ca000591a62d82a3a41ac1c2a23c2b01c006
  | 34 => 0x1c1a100000091625d121000007000800000201a2582a1dc3a349a625c1a189a653c1a3f800a00000ac3a3b81a18c1a8d8003141aab82abb82a27c1a254008000005c2a3503a1580020912d141a200000100033c2abd1a21483acfc0025c1b0f02a6501a578008e80083c2ab08008741a3700012c1aca42a82400cb42ab3d1219c0b1699212d123a400c8c0083400cd000800000b43a455123
  | 35 => 0x841a25c2ab00000c01a200000240027c4a100000cc00c00000e43a2480089c2ad38010e5a62b400a781a5941a8301a55a321e1121ec2a21a3215c1aa000000000034002e4002a41a2041a1600066c00d083a23112be4005601a4541a310010941a26c2a12592f3800870008541aa8400d00000f801065122783a3442a6d1a62602aa00000902ac302a200000191217d121e0003a9121301aa45126e82a1cd12e
  | 36 => 0x701a259a2804001482ab840b1a000de4003000003c1a2702ad00000bc008a42a200002000008c1a22c003382a4202a2bd12740006b82b0602a51216380010ba163000009800218002481a2699233400800000c0008940089400a2c2a2303a2842a1a02b07a1630c2a2241ab0000095162c01a300000000006c2a29c00bb83a24c008a41a1c4003542a48c1a8fc00c242a30000000000181a2b02a1a41a6
  | 37 => 0xa82ab982a2a000d9c2a2d82aa3c3a23c1a87c1a1dc00b7800aad166000003400228002ec1a800000102ab982a1d81a2941a3811655c3a2000003c1a2280034192100000ed16290008d41a2940023c3a20400c54002881a20800300000ba163b9121441a2000009c1ab7400dec1a8d82a23c001980011c2ad003a28c1aa359240512b3912ff82ab70003e00086c003542a61c001d02a6a800c901a19c2a200000
  | 38 => 0x9800ae81a1582a8000008e163c0003b82ab1c2a2902ae49a28fc2b0bc2a7a42a5781b000000441a2080103800800000e8003f40038400210002401a8b02a1f000200000c42a21c00d9000c00000a4003782b0000001c2a2b82a2481a2e000865a62cc1a2ec1a21c1a8682a14c2adec008b4001043afe4008e82a3a8008bc00c081a8fda2be800ca01a831a62882a600000f84a1642b021a62582a62401034002
  | 39 => 0x903a3a63265c008c000b083a8401ad9000402321441a3ec002081a86c3a1580089c1aa941a2c82a12000a7d9309c1a8499217c1aedc0013800a2800281a28b40026400aa800c0000f54008183a6c40081c00591921ec1af483a4242a2c8010b81a37800899921ec2a2204a1b84a174008a516e0400ae000219122b0002a800bec1a2a9a62cc1a2e42a648008000001e1636000300000280101c00859a6200000
  | 40 => 0x2c1a82000204002c400e942b06c2a2d42a388001801a2001a2f82a2c41a71c3ad5c00270002d1162440024c1a35c2ab91a210000018010d800c6d16784011701a3902a16c1a172326e4002102aaf02a848003881a98c2a1f03ad3800a381a2d00018c1aed400214001fc002e512200000fc3ab2112100831e0008f01a1804a6b0001000004c00700000983a28c1b10000001163fc1b16c2a298008d8869b4006
  | 41 => 0x680016c2a2bd12665122ac0100c00100000382a3dd1664192bd800600000000004c2a6b8002e02a270008542a13e321901a200000782b00400a000004c2aa1c006c83b025a6200000d992b9c1a24800334008982a2801a2441a1dc008741a8f0008c02a29c008f03ace4010f0010542ae3800c0c2a7b42b0884a1000003992ce800881167ec2aa1e126cc3a3302ad5c2ab341a3e40085c0010000280002dc2ab
  | 42 => 0xcc2ab45125319230000039923241a28d12aca3213400b32321fc0016800dfc0082c00bf192cac1a8000001e321603a2943a6c0008602aa0800b51926882aa002b0fc00800000dc1aa343a1bc1a26c2aa3000b041a3381a6bc00201831ec00c281a2940019c3a2d82a3600022400200000ec00524008f42a2083a3380081da62542a831a62c800ba51626912bd400200000dc1ab942a845921c01a1441aa481aa
  | 43 => 0xfc2abb02aba42a29c2aa943a1000006800300000000004d126851217c3af84002000005da6200000842a6e42ad540020c00c00000000007800f162673000f7c1a2000009c1a1a0002ac00c5e321b4002801a2381aac81a41512218001701b0080030000000000bc00ccc00c041a200000e42a2141a7dd963cc001b41a5583b000000443a64c1a17c1a300000a81a140006d9121401a25400cc112bf82a5dd121
  | 44 => 0xd801044001681a8b512b1c1ab00000000006c003000004800291a2b8c3a3b42afa61267c00cac1a5751620c1a7c02ab3c002841ab619256c3a89c008ac006282a300000502a1ac2a2c82a2000007c008101a1702a5304a15c1a53c1aef02a3bc2a2404a18e321f02a64800375121b5162dc2a100000541a800000ce321cc00280002903ac4c1a561921dc1a130010c00020000098002a800ca8001c0002d44a1
  | 45 => 0xc83a4040021800a7d92e842abad930c02a8000006192e0000054008ac008502a2741a200000542a2042a700000f5931ec1aaa5a623a3219912215a623a321543a1581a7001ab582a232321742a1a01a2b41ab92321882a2f43a229167ed167102aac40025d166000000c01030002000006c002f000d3800cec4a19c1a398002141a6000002400300000a01a2a02ab94002d400d02163982ab0000049a62
  | 46 => 0x74002902aeb400825a6200000844aa202a295162cc01000000142a6441a594004dc2a8c41a2bc00800000541a110008aa126c02aa84006fc1aa9c2a3b03a1e800b50002140034000af82a5fc2a70000039126242a21000b00000cc1a8ac00d3c003202a2881a9c01a1902a500000203ac70008fc00db01a27a321551675da213400200000402a2381a6d400d00000b9921e81a8d82a22c2a200000382adb4006
  | 47 => 0xd01a884002682ada01a2a43a185164840021800c00000981a17c1acd02a2fe32600000000001112b0000000000182a2ac2a27c2a8402b04400b2c2ac983a200000601a200000803a278002cc0089d1270000020003b82a5ac002444a6d400100000b81a2b81a23c008cc001582ab042a6ac1ab040029d122002b0be3211512100000c41a8000000c00b91029c81a8000008c1aa8c2a3f000500000f4008
  | 48 => 0x702a26c00bcda62f400b9c2a68193064001e0002c82a88c010000005c2ab001a5ec1a1602a2ec1a210008ec1b0181a1f216300000e0010ec0023800dc0004000000d121ec008d23212c0020000000010a02aca1a28b41a3a592b382a281a23dc2a5443a1fd12bcc1a8c400a082a200000902a3ca22470001780020c002f5162901b160008b42a23c1a2000001c0084400a351221c002000001c4a78c00815125
  | 49 => 0x602b0a1921d400632321d1121a03a8d81a2944a610003e00021800294008d82adc632100000c41a200008bc2a26d9636800d0000c002a2fc00170008e81a2e81aa101a8e400de8003f512f9c3a1000008800600000fc4a12c1a100000e4004302a56c0081c0021592bdc008cc0020800880001d8008501aafc1a1d03a630002682b0542a2b83a2a41a1e9a627c002481a8a41a2c42a2642a8b41a284008643a8
  | 50 => 0x39124f800860831601a2d41ad00000b0003b42a6c81b0f02a100000a8002c42af000009c010de12a859309c1a1041a2e9a28042a6401a1ad16aa4002581a800000ac1aab800800000942a27000a00000fc00b0000020006a43a8101a300000f04aa000000112400000c1a21fc2addda62340106a321c81af00000100059000200000a02a26c00200000a8003000003c1a3c40085112928001451211400834008
  | 51 => 0x6c2a6e42a2e02b04c2b000000a1926c4008981a1dd167bc00e441a60000a942ab000004c0025512200000a42a1a000f0c1a200000d632100000b80016000b0000000000cc2a7bc003a00066d92b6c005781a1001a2e01a3f8006402a200000dc1ab59121780028192600000241aa00000001a2e01acb2267b01a1502a844008942abdc00a2c00a00000403a87800250003341a28000fcc3a83800acc1a3381aa
  | 52 => 0x4a12a00000b01a5d81a23c010f82aa441aedd1261c00a4401071121bc1a200000801a2e80089c00820002383a2d000114008981b169a62801a2941a140002000006400cc4008880021d121c400ac42a8bc00c582a6a43a8ac2b06801188008700083c1a3741a300000dc2a100000900060232100000642a2480030000000000b400f2c1a1b81aa141a65c2a19c1a52800a7c0060000039126f81adf400d981a5
  | 53 => 0xd44aad43a56c008c8002000001c002cc1a2a4008303a400000342af182a200000b592c001a2c83a12c010bc3a13c2a2c41a200000d192690002bc00200000942aba80088c0085000200000401a1cc00d542a4a8008a8010000004800811121c400d25a21640028000800000000003c0039400825921b51629000d5c002a51622c00b24001000009c00cf800cc400a901abdc2a2000000000020001142a238002
  | 54 => 0xa00102c00cfc0080a321dc002bc002a42a8000001400a641ad700019a22a41126e41a1141a200000cd92e1da62bc1a29400bf800f48006000003400a0000098008000000000f00000cc1a8003a2881a6841a280008f41a2542ab2400d442a4d000200000b42a5741a2000008801000000000089c3a100000541a3d41a8d01a20000a8c1a2d44a1581a10000098001c43ac0000ce03a30c1a100000c5926
  | 55 => 0xc40081c00d0000088002f0008dc1a10000029121b000dc40100c0084000ad400b2400280008641a2601a115a624c00f59a621c007303a1242a2081ad3c2a1a0002b116b142a200000301a8903abf02a8703ad000007c00fa4010201a1401a535831d01ad2592c31a6200000000008d12a042ad1c3a14c00c00000941ae00000f800218008ac3abeda62f8001dc87122126081a3c02a26c1a8201a2a02a1
  | 56 => 0xf8002e11222000bb81a8381a2f00084c008c41a200000a40035d12d642aef01a6c00085592b981a256321102aa083afe48712400200000c82a70da2324006000008800b00000182a2142a6c41a99800c00000181a2000000000000000e0008b41a9e400200000881a118002b0008000009c1a324008f02a2782a228002000000000051a2b5c00d981a6e42a86c4a600000a40012116a5c0029c3ade8002381a2
  | 57 => 0x642a2f8010442a2042a7402a2e82ac0000000000a80102112110005241ade01ad8400e2c00a981ad16321301a849a6200000601ab6000bc00067c00be192ca1a238c3a5b02a52d162681a21c1a65c008602a28001000000dc1a2000006c1af342a6081a2b5031000005c00d00000f000cfc0034c1abc81b100000141ae14001f800c66321642ab541a800000dd162d41a12c2a1cd127c01a2482a11800dc4002
  | 58 => 0xb9a62502a26da6200000640018c010e84a68c1a8751220d92b6c3abb03a3a800100000fc003e9a62d8002480010c00c00000ec010b9a21ec2ab340102c1a5f42a8a2126000002e321c41b0e0002741a3582a2d00080000000000181a32c1a26c00bf4002be321bc1a260003080027c2a8d992c00000042a600000f02aa0000028008f8001a01ad301ab3c1a2902b066265ec3a30800800000300019c2a61c3a2
  | 59 => 0x791217800200000cc008a42a2c01a588010c1121a43a8d000a082ad181a1a40086112b000000400ae02ab642a3100020400bd01a2d000cf800a683a8084a1382aea000154002cc002080021c2a3dc00b85a28000006c008302a604008942ad00000bc00300000111221c00200000002ad4c3a60000000000100081c0082c2aa0000038001d800a68001b44aef82a2ee3219516b0c002e02abf91227d924701a2
  | 60 => 0x283a39c2aab40081800cb82a80000044002603a2643a85400300000f8008242a1c0006cc00b281a200000641a2d82ad38008442ad68002ac0087c3a2bd122c11260c4afa84a1642a3b916200000482b006321ac2a208008ec008b02a2840080216300000981a25c2aa44003c81adf401000000982a3a5a61663214c2a2081a146324044a1bc1aad2321341adac2a5282ab841a6783a3840084c0083800839923
  | 61 => 0xac2a6759212c0025c005c4008d8002b4001802a2000001c1aa5400b8e163742a82c00500000a800390002bda23942a200000741a245a623000865121000031512151121b41a8701a65c00cbc006242a2000003c008401aa0c1a1a1122443a18400300000343a200000881a28800200000c02b00c2a6c82a25c1ac401a200000000007400859a214d12205a28000000000000000d00023c2a3ac00bc912d181ab
  | 62 => 0xc0002842a500000a41a3ac1a2143ab00000343a3e01a2b81acd000f00000000002000c9800b78008dc1a84c87100000000001c829000001c2a2602abe82a1e40084d1629c2b0f11210000010002a41b0a44aaa992b79122ec0086c1a1641ab363265c2aadc2aa00000403ad143a25c001a8001c43a1101a27c00200000dd121841a80000000000e02a2742ab4216301a62181a1791620000038008dd930
  | 63 => 0x5800a8800300000cc002802a6302ab101a2781a284002102a12d16600000a400200000081a2cc1a1c02aa000006c0024800bc02a20da216c3a39c0013a1638c1a280010000007c00200000c81aaf81a2d0008901a2000000800138008ee321000006a3210d12b241aaf1a2961a6200000d81a800000000009000200000611212c2ab642a22e16379121041a2e40012c4a19232100000801b0fc4a1ec00800000
  | 64 => 0xd4003c800cd112add121a81ab24008802aa000001400bf82a2e41a2540081c2ae00000000007d16b2c008ad1210512ad512200000702a2184a6a41ab740021c1a2e9121b02a2f4006140016000a00000782ab1c1ae00000d42b08000d0000034001c01a20400c342ac003a825a6134003d8008dc003f81a23a321441a8101a288005302a21c008901a224010f01a1b41a1b4008f01a7ea16300000c01a1c8002
  | 65 => 0x4c00848002483a255a31881ab7c00cd03ad200012c1a1ac1a8a40032c3a3bc2abe0002c41a86c0081c0015c1a2181a32d926140103c002540089c00a8d16d00000b41aa2400b60002581a2c000cb42a69c2a2381a322321681a28a321a01a5802a27c1a215a62e81aa00000e800818008c5a28b41a2b800298002683a80000000000bc00ca03a300000a81a238008f81a8342a25d924182ab00000181ad60002
  | 66 => 0x64008701a26a32100000dc2a2e4003842a20000044002844aa2c0b1a03a3902aba400300000f40016c2abf5a28402a100000e1923983a194002d02a2f4003d42abc000c982adf83a2781a1000005d121d400299a6210008d400214005d44aab82a2bd167a01a5741a800000000002c2a650008fc00da04a1744aab000af02afc1926cc1a22c00871a28440085c2a28c2abb81a3203a2b5121b000c00000
  | 67 => 0xd4008f02a30000030010b42a2c82a29c2abb4002ac2a3880109c0062800dac3ac000008c2addc1b03c1a3e42a2002a2781a87c00c8992c00000cc00f4c002841a27800100000c192f08006e81ad0000078002e993000000c0002442aabc1a2e400300000241a100000d800200000a9921000001800800000be12a580027000a580020400200000f01a26c00300000a03ab0c2ad0000030001541b1bc1b000000
  | 68 => 0x883a1502a2681ae95127700b10000035122dc003e8003782ade40089c0028c0026c003b000b0000014002c800ad03a24c00a001a20000000000e116224008000009c0024c1adb82a7000002da217912100000701ac000002000d3c1a2981b10000050008ec3a2cda21841a61da25119302c1ab7c0050d12100000982abc43a100000a02aaf9a21e02a4681a8cd12f4c002a400b882aa34008542a168002241a5
  | 69 => 0x5c2a1842a23c00b9da62cc1a1581a20c2a1000000000000000242a1000002c003f8001b612a1992b5400515122000002400c000009512114008d42a20c010c0002880016c2a1041ae3c1a8c8001c00080000004008d5125d1126182a2b42a672321581a2d000800000182a3f41a2ec1a2b9162f400bcc2ab301aa341a141121c000d9c1a2b81afe42a67da28041a2981a2480100000061926c1924c000b
  | 70 => 0x903a25400220008e4002541a26400800000e01a2742ab90002181a344002142a15400100000041ad24002783a3000007c1af00000c000bd5165c00031c00a7c00ca400300000e82a640007641a56c2a2482a60c2a29c1a1b03ac64008c42abf91217a267681a2a8008b4002cc3a68c002d80087c2abec4a1942a2b40020000000000cc2ab080082c2a2a400b00000d41a2a82a21c2a2e1a62382ab00000581a3
  | 71 => 0x8000800000202a255162881a14912b5c00c3c3a80c1a81c2aa7a1632c2a2c01a11000b000003c001fc2a6dc1a200000682ab4c3abbc1af4c1aaf81a3941b0781a2a41a17000ae9a62fc1a2cc1a85c2a2ac1ad00000181a249a23384a1000001c2adc83ae302aa584a6181a8702a21c0033801000000642a8f98310000b00000000007000cf400ca5a21102a2201ab74001f9121ac006502a2c800ae01b0f800c
  | 72 => 0x4c0023400c641a8a800d1c001002a281a21000009c00bec2a21c2ac6c2a1000000000fb000b5c00f95a6200000e4010b81abf800364002000000000000000b5122000007c00a200108c2a2f91215c1a2902b0c8005c8008882a23c2aa000007632f6d921043a8a41a4341a700000502a7cc3a1e00026c2a200000b5162481a2302a63c0033e321b9126000004c00a90003582a2cc1b12c3b15c1a39800fc000b
  | 73 => 0xe8006240080c2ab4c2b0b42a6bd12100000f91210216358001d41a20000058008480b13da23884aaa800158010783a3301ab0000060005b91240000000000503a100000c01ae70001bc002b44a198001201a73c1a24800cb81ab901a4e02a89401000000ac00c00000702a4641a2f81a21c001dc001bc008000007c002f82a3341a1480044c1a8bc1aaf800c342adc42ab301ae5400820006d02a2501afc01a1
  | 74 => 0x781a2fc00b480b1e01a13800100000d41a3c992fe01a3d400d482ae00000141a431a62191626c1a2042a194008fc1b100000ec1ae042a2282a2840084592b000008916e082a21000cf512b7000fe81a208003850311c2ab981a17c00b000005c0025400141a625d1620c1aa4d92400000941a3ec0029c3a300000243a14400df11624c2a8d8005040030000035167d81a28800af03a30000000000b1963441ad
  | 75 => 0x2c2a2402a2dc2ad00000d8010e19634c2ab40002c000200000180089192148006701a3204a180010b400c2c2abac003501ab2800b0000000000c40022a2674400b982a2d01a36800bf000800000a44ae002a2d400114008ac2a6403a8680026c00a000003c00220003e0001f8007541a3702a22c1a28c002801a2e000b1c0022400300000cc2a7640081c1a295121ec0027400876321a82b0000009e32174002
  | 76 => 0xc01ad301a2000006c010e8001d8002f9a625c0086000a301b04c1a300000d00024d122d40025c1a600000202aa8c00bcc00280001100082800dec00bac1a2fda6200000441a2c400a0c010e5a62d82abd41a80da210000090002251215c1a8000007800ae41a2ec2a6e44a1f400ddc00ba992c95926c43a28c1a891a216000200000bd0292c00108008e4003501a2702a23c001602a19800e0000000000
  | 77 => 0x1c2a18e321c01b1a01a2c82ab00000582a2842a6f8003d800bd01a8642a2481ad2000b0000064008a01a10c1a1000000c2aa9516d781a80000a7800df42ab00000244a1282a2681b0f02ab00000e02a2800080000000000b82a295921241a2000008000318001004afb43a13c2a2e41a2000008a126e5a6200000dc1a800000000008c005901a2e0001542ab74007981a6cc008b00018c00a982a2581a2a000d
  | 78 => 0x3c3ab301ab30006882abc41a24c1a1cc3a3782a6802a1f800c6d16de000d500080000030002bd83100000742abb612674002d9a2b202a2b8002842b0f01ad2c1a5f02a20c1a140008be267c800a20008380080000068010fc0086c2a280002a00015800d4d1210000031162dc1ab784a6e81a1102a14c2a1c81a2000001c00b281a28e1639c3a34400a181a151a31bc0020000000000000009c002a0008
  | 79 => 0x181a2581ad84008ec1ad8da62000005c3a800000000004400b1c1a13c1a344008201a2fc00b680083800fb40010000000000b000d000005c1a3000005800275122e82a2201a1001a2780b100000002b059a62580087c1a2183a9a0002943a86c1a710002580020000029a62f41ae00000f00088116b8c00cb44a10000090010602a300000102a6dc2a2a03abc9a280000006126a4003b03a6882a2000002800a
  | 80 => 0x682a270005a82a6b81a8901a256321681a1301a524010701a30000050008f01a1402a800000c81b19000268008b4002604a400000f42a25400df0005541ab4c1a84c005c82a550008882ab659211c002dda2100000151227400de400ce81a2101abd4010f8008902aaa01a2a1a2b984a100000bc1b100000dc3a2681a2ac3a8e800224831e81b1c41a35000cd800bca32f1c1a3781a80c2a1c400200000f42a6
  | 81 => 0x619212c2a2741a540002b02aa94002901a6fc00229a621800591121e81a6a8008a41b0183a200000d4008000004c3a8c81a6302a2e42a345a6248002ec00868010fc2aa3c010a400c3800300000b1a21201a2d82ab000006c00500000cda62543abbc0080000090007bda62e4008e03a20c1a3fd123bc1a251924d81a3000005c1a325930fc001702a25800b7c2aa3c0082c1ae00000581ad2000c2c3a1
  | 82 => 0xfc002b03a159122b02a89c002d41af5112fbc2a55da62b81a2700024800605122041a27d121b5162481a84c008c80081c4a1ca12a4512bd0002000004912b20008c41a87400cf4002f02accc1adf4002c0002100025c01000000a400269a624c008f5162e80010c00400000dc006541a120002ec0083400266321940106112139165fc0051226700000cc006741ab7c2a2000005400259121602a20c008c1125
  | 83 => 0x40008b4003e0008542a27c008282abb83ace42a210006f0008a59240000051a21e41aad01abec00acc2a28c1aa0c00d901ad55122e82a675121f01a1502a2d01a1c400c8800c701a2601ab401a4fc008a80101c00800000902a418003cd163f01a3000007c2a2d43a3dc0023d9635c2ad202a700000ec1a26400cb42a21d121f03a260001c6126f42ad6c006b04a1c4008042a2002a8442a2b01a3cc001a4001
  | 84 => 0xcc2b0b42ab0da2bb00081000e082a1d41a27c1ad70001383a3f81a7940022c2a2b82ad000007800828005c8001f02a280008411217c006f42ab65122c8002f8002cc4a100000ec2a20000000000bc3a6101aa141ad000000000000000380020a3212800ba81b0201a2f43a19c3abac00651921a00026000f881a2a8003040062c00b541a2d02ab600029c008e42a2b40026c4a7b91213632ff81b1001a200008
  | 85 => 0x8c2a2c800b00000bc00200000b5a283c1a2881a1b4008a400c8000a5c0089c010c40028800c0000000000902a364001782a171a62000006c2a8a01a87c1a2e41ab00000101a300000c02a29c3ab00000882a21c1a30c1a14da28381a100000b01a300000ec0014da62242a26912174008383a6691219400298005fc01048008ed121d42a2000007912bcc1ac101a2000005000d802a20c2a2841aa9c2a200000
  | 86 => 0x1a685121d03a25800cd82a67e12a00000000000000025031f01a80000088006741a23c002b81a20e321182a25400c00000f02a2b11220000014002ac00200000000001912d1400230831542ac3800a702a218002c00085800b00000b00026c2a2de126000007c0080000001a2b3c0020000088008f8008ec00b180019c00b0000090831982a301930340080000da41a18512d2400898001d8008900013c3a2
  | 87 => 0x9c2a31400b00000c000f00000542a27800a00000340022000100000e0003901a4881a310002c01a2c41a80000000000f04ae24002a2163dc1a3342a2e0002282a8603a67c1a2000002000c7800b3c002f0002a800a8c4a7f40034800b401ac0000084002140020c008da326c512b05a21003a83800c8400800000140089c3a3b4006000008400291121280086e32156321b82a2483a1f800a2c01000000
  | 88 => 0xa42b0241a21c2a2000023000d48008542acb116200000840020c1b05c005702a2e40084800ddc1b19c007e0010d83ac881a1442a2000000d121d01a2f81af4000394002c800b141a2383ab00000941a6741ad102a6201ab0000040005d81a5bc0020800e0516200000e000cc00060912a641a25c002242b00000000000dc003cc3a1341a194003ec00cd9921e01a159a2500000f41a3343acb8002e01a200000
  | 89 => 0x782a3602a8a992bd81a2b82aa54002000005000d0c00338001d82a1601a200000c51222916761126280030000000000fc2abba3217c1a8e84a1c000c74008d82a18c1b04e321a4002a4001d41a20000000000591620000000000a81a2459214c002ec00888002e02ab941a11c00a441a1481adf81a18800230001841a200000882a2b41a8402ad00000ac2a985123c83a28c2aba4003643a12c001a800691a62
  | 90 => 0xe82ab7112b30008d82a7000007992b00000d4008c02b08400800000ac00800000242a2b00023c2aa0000000000c59218c00800000882a5b116e000000c008000006400b0a321d84a1042ab8c1aa1c1a200000cc1a8781ad040084c2a1b82a46232f100085c00100000402a21c1a2580080000000000f400200000b40013d12b000000000018006e000bbc3a8882a5401aa00000282a27c002e41a2ec00f781a1
  | 91 => 0xf00079000cfd121242a6c01a1481a27c1a26800b72163d42a70000064003502a2e82a27d122e80024800a01a6d3400d440089d122e1a23b42a200000a41a12800fdc001bc008a43a3a02a2e81a8502a88912231162000000000071a28d41a180002a83a3980085c3a3c800c9c2a800000641a2383a8881a14c1a80000000000a41a6d99268c002c81a8802b104001e0002002a7000004c4a1142a8a6321742a2
  | 92 => 0x41a100000f41a2301a200000903a6b80089400300000fc01000000240063c00200000c4010b400be000864008e82a85512661a6299a21c8008e0002b41a2fc1ab982a8d82ad441a6184a400000a83a3883a1802ac000006c2a248010ee32108003a43a3681a22000300000bc00b000008800b00000282a20000022326ad923702a80000000000500080c3a21800b7d121a992c00000b5a61c0008200030c00a
  | 93 => 0x3400a441a3000000000058003b0008282a64c1ac342a62992b6c00130001ac2a26c007b21636400a843acc4001c42aabc3a27c003401ad900032400298002a01a8c000d701a12c1ab00000000005000be44a148001fc1a2e02a2a4002000001000f201ab00000882a2881a735a62f40038c2a17c001702a83c00878002ec2b00c002a5a6295a2b9c4a4000008400a000009800c202a1c82ab15831ac1a8643b0
  | 94 => 0xa5a28202acbc00200000143a34c0082c2a5242abb192cf01a1742a6781a82c001ac002f2163ec1a2b03a200000402abbc001543ad281a38400df02a600000f81a2000007c1aaa2321a01a3d8002e02a20000014001943a29400c601ab00000041a200000d03abac0036400b8c2a300000a400cc04a100000d81ab101a1ec00ba5162780080000000000000008c1a29c001881a80c3a485921ec00cb800d
  | 95 => 0xa82a1bc3aca02ad7800802163f02a2a000c682ab500085d1225400f44003b00088e163f41a10a32ff02a225121b02b1782a330002a42a1081a2c41a3051677c1a189163103a2641a200000042abbc2a20c008e43ab3400d202aad000d000004c2ab000005592b2c00828008003a1381a200000e01adf03a8b0008341a7741b03c2a8302a5dd16ed01a3c41a1643a83c003f9a62842a10800a00000742ab00000
  | 96 => 0x42abbc1a200000481aa0e326891227c00858006000002c1a2381aab81a8d800b00000cc2a1a81ad380104000a45121103a8f42a214008d0003dc00321121a81a10000000000e4002301b0ac00d0000020003442a210006bc1a1400084c2a2e5162641a800000b4010d01a6bc1aa0c003842a2f000a00000bc00d0c1a2a83a30000000000142aba00087c0036800814008e4003141ae50002c41a27c00224002
  | 97 => 0xc80085400cdc00bdc3a289a28601a1000004c3a4e82a275121e82a56c0088400f5c002380086da6f201a29c2a2000009c00f8c0030000000000682a2959268d925441a8a40037c002c1a23f0008b000a0000058010dc3a30000cdc0088c00b54006283a8202abf5a6250003000000d16200000781a7f44aa000001c00b000005c2a3d9a620000000000bc00800000be32f081a8243a23400b000007c2b12d923
  | 98 => 0x6c2a2fc3adb00082c010dc008fc008cc00c000000000000000041a8c81a194008d000c3c0029c3a6d800cc42a2b81a748008923219400f80003cc2a2f800618002481a27992bd02a61c1a160003d03a2ac1a28c2a1ec1a524008441abe04a1a81a100000c01a6200037c00ba81a3a43a1002aaf02a5d82a23992b4c1aac400a00000ad929f8829c82aae01a800000401a8b02a20000059121082a2d800bf9121
  | 99 => 0x9c002141a300000a84aa901a3fd16200000302aa4c1a3ec2a6bc4a654002741a8f41a18400a89126401a800000ac00a783a4c02a200000684aa4c001ac0035c1ab681ae8916600000502a2000005c1a8b01a26c3ab281aa451655c0100000008008742a2542aec83a270006c43b0dc00818008000001c2a8dd121040040000032321bc1b00c00200000000004c008d00101c008c116e2c0100000000000b41ad
  | 100 => 0x15a2b882ab1800cc400b841ac00000e02a6ec2aba42a400000f02b0ec008583a4bc2b120004f81a4e800ab01a7000001c2a248008e02a6d02a28912b703ad38001202a60000000000e02a20000000000d41a24916200000000002400cda2655c00bc41a2bc1a1fc1a8841af481a16a321f0010401a80c2a1b42a5000003c001d632fd40023d125880100000000000a02a250010bc2a75c00ac82ac841a4bc00e
  | 101 => 0xd82a100000382a224002dc1a5603a23c0033c00100000482ab4c006240019c2a200000742a54c00305121b0006281a3ec006081a2241a4040010000000000ac2b11c002d83a229121181a25c00100000741a800000481a1642a100000d42a815a21bc010fc0064c3ad1000ca000300000082aa14008e80030c00aa2321dc1a389a62ac3ad980020c00c481a32c00fe1925881a80116254002000009592b142a2
  | 102 => 0xcc00ff8006b000ddd8317400d2000c0000000000a02aadc0075da21642aa79a21b000e0000005122201a6ec0025c1a23d9265c00268001882a2f800bb800bee163000000e324202a2c2124b000b681a3b91222c2a2c81aafc1a8000003400ba81aca01a84c008ac1a66da62802abbc4a1c5a62c81a35d926a992389126b8001ec1a2dc008343a1e1923304a1ac00898008342a7b912100000f0002a512535121
  | 103 => 0xdc83100000700067d1625c005681a1200100000000000102a6481a60da6200008b81a200000283a9d4002000003c1a2ec2a2742a2be16318008803adc81a8744aa783aca41a8f5121a82b0202b1b82ad8c1a17c008981a301a62642a60000096267b81a400000180021d9219192300000d02b0702a63c001063218c1a13c00a041a73400bcc008a03a2d912ae5a23d4001000002c2a200000041a600000
  | 104 => 0xee163781a6b1931000008c2a6982a200000fc1b1e5a62b80021c1ab7401080006a4010482ab683a114006e000df4002fc002e4003181a2501a9b800a5c2a5902b090001302a6580080000020002e400400000d41aa00000b212e001a1000000112d081a100000000001400269127e40023800a00000000002800bb5121a800214001103a271a233c0019800a3c001ec3a900000f8010bc2a2482ad
  | 105 => 0x94002cc2a2ec2ab082a60000384002bc2a2d82a200000681a28c2b0c42a2b1122202a2ec1a2c43a2963214000cf400da83b0502a2000009c001000009c3a39c2ac0c2a3401abbc2a15c2a25400e29124981a24000b00000604a1f4008bc00d480014c2abc03a1c000ce01a2001b07192199162501ab28008d82a2882a5c5a6244008000009401038002381a20000000000e2163000002400c981aab2321742a2
  | 106 => 0x400bf02ab441a21000c043a3e03a200000cc2ab00000c8006dd122c916b4c2a6581a2000000000000000301a5451624000d542a2341ab000004800200000080087800178008d400800000983a5f0008602a100000bc1a8481ad340087c2a24c1a6841a1c40027c1aca01a32c0010512b000008c002043a1f42a2583a300000d82a6b42ab782aa4400d901a204869b82a6fc0029592124008884aa8400a782ac
  | 107 => 0xb5121840088c0069c1a2c00028c1a35a321000000d92f00000081a1e1a2888002d82a1ac00aac4a134006444aac84a1b42a235a2898002e1a6150003201a1059247c1a1bc4a1b1931d000bc800f00000c4008801a3b80085000c241ad2c2a5b8008281a8b800b411214c1b020003e4008582abeda624e321f800b9c2a35d16d000007c002181a26c2a2c192b5c2a61c1a628002c01a2bc0084800ccd92bb82a2
  | 108 => 0xdc00af400345122a01a2c42a2c000df42a2681a63c3ae01122c1121401aba800b00000c400ba01a2a43acf000900000f4009301a6082ab4c1a348008283a2683a37c00c881a1242a2281a8602a2f800274002cc1ab0000080008b400dd63265000259921b59216800de82a2e41a2ec0050000019121ea2656c1a851125400080c006243a3000000400ca82a234010d4002641a2cd925281a298006a400ce0001
  | 109 => 0x2400c9c00200000f42a80000018003181a3801ab8d1220400aa1a62cc00a00000f40087da239d121b4002ec00169930441a800000f83ab00000c192cc592fe02a6141a2a8008102a2202aab42a200000902a69c2aa461632800dac1a200000d02ac5800b0e163e000800000d400c7c00875122f82a200000641a7000003c1ab6c010000003c2a1bc2a1d82a63612e542ab903ab34001203a8800024800add121
  | 110 => 0x844a1b400200000bc1a83c008c02abd03a8f983100000000007400dd59313800a0000000000b102900000f02a3bc2acc03a1e232180008f91222992b841a330006b4002441a2481a2441a8e4006f800cfc008880081912bbc2a20c1a2b8001482a1fc008680020c1a8f0008cc010981a12e163ec1a2641a1b51212800c3a32670002bc0026d1216c003841acdc00808008903a18000200000602a21c2a1
  | 111 => 0x98001e400b342a2c5a62d8002d81aa481aabc008cc2a700000540106c1a15c1a2d82a1c8008c81ab64002d000c701b144008043a6c41a3d0006ec0086400848005e01a29800b382a830002702a8a01a320010782a2501a1302a29c00200000a02a7ac3a2100087c4a1d0003803a1c81ab4a26e001a26116500000740a90c00280008141a2f82a2f0002000000000000000d1a62980017800179167a03a3b4008
  | 112 => 0xb02a6dc002582ab7da6200000043ad440023e169e8001d0001382a200000b800895a626e32fcc1a2140026c1a200000000001c002941af2000224001803a8881a3e001010004300022c1a10d1620000000000944aebc4aabc00aac00b2c0020000070008881a845a621000165a62402aa0000000000a000ef02a5883a3a8008981a50c008751664c2b03e126081a8391264c002f4008641a100000881a500000
  | 113 => 0x800800000563211c01000000f03ad8c1a8c04aea03a102321d5a628400c00000801a2a01a6442ab81921ec006902a224003902a8ce226041a8d592100000dc002000000000000000ac1ab00000341aa7c3acec2ada41a7601abd9121c82a200000483a3c81a4282a6d0001303a250002d4002e0005f4008c41b0c81a16c4a7403afa800dfc00100000ac1a26c1ab841ad00000382a8442a2641a11c1a19c002
  | 114 => 0xc000ae41a21c00866265f81ae92163000009192b8112b8c2a2ac00300000342a200000502a2b5a25ec1ad9c1ab542a15c3b000000f42a160002b5926502a200000c82b0000008c002cc2a20a26560010342abe41a3f001058008702a8ac0024c2a21800105a62491230000000000042a200000c03a1d400200000000005000b0632f00000481a25c00b482a6f41a21c00c240108800280008441a1f800200000
  | 115 => 0x39121b82a700000f81abf400d3512100000f91260000004001700034400c8400c282b00c002b116a98003d82a32800d00000f41a800000302a2302a2381a235a622800da19211000420001e1926901b1582a3881aa702abe81a13c2a28c1a1b9122e400300000a02a20c2a269121902a2404a1000082d16a680085c1a5f61260000076126cc3a2a81a23c0088c0082192b482a6f02a28c1a18d121202a524002
  | 116 => 0x45122b42ab3c4a1e400a840012c1a2b42ab9800839a62742abcd126fc00af42b0a51213800ff4008483a1141a35800dd81a32512b380084c2abb00035c0085c4a149a6200000fd923e4008691629c2a3ac3b0902a1f9121d80014c2a2851220000000000603a14a12600000d81ab50008f81a866321bd924000000000064008b83a43c0060000bb01a2000000000084001541a1d8008801a1000000000018003
  | 117 => 0xd83a39c2a33c00fe4002e02a255a24fc3a8000000000038010d00085512bf82aa701a3d01a1a9a62041a3a43a13592f00000f8008f8002000007400339126941a2b01a2802a2d03a3e400cb0001981a2b4010ac3a83c0025c002c81a600000cc008341ad602adec1b0380105a3218a321641a8cc006b82ab3c00e801a100000a5a23043a8c116a5400a3800f602a6000007c0032c1a8a4008501a67e326f9163
  | 118 => 0x542aed83a8a8002b800c443a1cda62001a4e42aa60002000000400a00000d83a20e321c81aa8000c00000bc008a0008a232f00000302a11e321b80040000040002241ae84001d81a88400ab0001283a2000006c001783ab000009800c29164b4008c01a2811214c0028632fe00068c00154008201b0b02abd1121881a2ec005b81a1702a2a41a1c000354005341a100000042a2e41a2142a6281a27c003c01a3
  | 119 => 0x7400200000c512b04002fc2ad3000114008e000800000f800200000bc004983a29c3a2fc2ab9000b083a8181a280003882a20000058002441a7e01a11c005a01a100000dd121c02a2ec0086e2650c00d40008b91238d930e42a15c002702a2042a695121cc002000008da627c002080104c1a3c42aabc00bc81a2b40012c1a6d81a2982ac00000e0008880076912b5000b380080000010001fc3a1901a374002
  | 120 => 0x42a23da61dc2b07c3a68c1a201a21000000c2a5802a1b02a1201a200000682a2c4002e81afb01a2041aa8c008d81a244008000008d92600000201a8d8002781a679162402aac41ad040015800200000d800d6c2ab000003da62342a1b4001000000000000000a00040000000000000008c2a2a81a291121703ad901a3c81ab383a1f42a12c3ad1c1a500000c800a00000902a2901a26400aa81a1b0008702a6
  | 121 => 0xf01a2041a1000007c1aa00000000006c008301a1483a2bc008f84a1b83a3a03a8042a29c4a1c0008a43a350008dc3a1391267c1a87c00b282a2782ab8e16300000600031000a00000e01a856321082a558006fc2a2f81a200000603a2f8001f51266000b32163dd924e9929dc3a87400300000b4010bc2ad043a398008541a20800231121642ab081a219a62d42a294002a84ae741aeac1a1282a78c2a200000
  | 122 => 0x7000e840100000089a621c2aee5162dc00c00002583a8e4001742a69c1a1f800bf400a5c1a1c9a62c41a2e88713c008d400860008142a629162d19235000d00000382a2e4003e11216400179924800084c00276321023212c2a2000009c1aa1c1a8a23219400500000340027800b04008000005d1627c1a8d80028000890003f03a154831040084c003d02b040008b04aab03ac681a3582aa34008b42a2f02a6
  | 123 => 0xdc005dc1a7880035400b4800f40002bc0086c3a10000012163c81a2642a2000006c1a2b02a728001642a2741a8000005c00d8c1a2cc002201a7d80b17c0100000034003dc3a20000000000f800c00000a9a62fd167a000c98002840b1f40080000061a620000000000f116a95923000000000054010cc0083c1ab440080400ac112600000142a2cc1a2840061800a5212eb1930b02a1cc4a1000000000000000
  | 124 => 0xc103155a6200000dc1a34c2a6b6321603a1081a1342b0c02b0bc2ab503a1141a800000283a89800d1c0051182900000a41a800000a82a2c216368002c82aa0800215a2500000701a100000b42abe80080000000000281a28d12b642ab5c00ce80013d165542a2d82ac6a163a42a6ec3a82c002bc871d02a21c1a27400b7400800000000007c008c42a4c4011b82ab8c0103c1a36000c58829940084400d6400d
  | 125 => 0x800c791216592b202aff42a2900022000588006681aaf82a21c1a1a9a62841acdc00d08002401a2dc002000000c1ac243a2341a24c010f00084c1a2c400a8c2aa180024c2af381a100000d42a200000ec2a259162be1260000018001a212e6c0023c2a200000000001c0080000000000b01af5c008381a818002e02a60000030002143a14c1a10800829121201aa00000000000000800000582ab2592300000
  | 126 => 0x29930242ab0000024002bc2a638003741a7382a3d5a28481a38800ab82a1643a3d82ab7c2a3f001000000000000000000000281ac7c00100000c8008d00086c00d802a70000000000902a2202a11c2a2000002400d283a3ad16200000982a1b0002f40116c00a9c00c000003c002141a7bc3ac0000000000e4002d8002c82a33912300000d400a401a4cc3a3142a2541adec2abbc2ac4c00600000741a2501ab
  | 127 => 0x28002d03a2901a600000a40081000300000742b09c2aa642aa911218400b501a2000000c3a1c41a53d12100000303a3a4008b4003682a77c2a6842a16e12600000ce1266c1a3e42a2f03b1f103100000ed121242b0380103000d8c2a26d121ec2a2b02a6802a23c2a2dc2a27c3a25800cb02a800000b1123ac2a5dda6289a2b082aa0000010006a000b101aa14005f42a219165c81aa481a3f82aa7c3a8ae32f
  | 128 => 0xe8001dc1aa3c2ab7583188008100083801000000d59217c1ae89a2100000751620000088008e41a200000d8008103a2243a37c1a800000c1121302ab6800c7800f0000000000e6321480012c008ec002a9121443a14e321a9121281a26800c883abbc2a1d82a27400874008ec00c00000c00080000000000a02a6001a1980082c002b42a2000000000045a2be80023c003143a169a28b800225a6200000b40b1
  | 129 => 0xe1a62142a6382a2e83a50400a583a600000f400100000401a2441a3900088512159162742a28d121f81a23c1a2d8001741a3000009000300000d8002cc00a79a62c00020c001e81a8182a2642a26c003000000000000000151222000c32321d41ab202ab000000000cb0001000004c00f000002e32152321341a8791660000de800f7400f4c008fc00d841a1b83ad583a250004981a8c42b00000064002dc2a2
  | 130 => 0x5400c91121b9122a02a14c2a6a400ad8008b82ac10008000007c1aaf02a87000c241a2f1a23aa1635000a681a1441a8e81ac901a2d400a00000082a2f800e4800c601a10000054002943a100000242a290003823210000000000601a2c192f682aa6c002241a848001443ac8c1b10000c5c2a2d512100000343a2000008c00120008b01a1802a868008000000800c40002c82ad781a8701ac7c2ada400600000
  | 131 => 0xf42a6d400f24002ac1a200000182aa19122000005d92300000741a1a80086401070008183ab2c00800000d000b5c1abf916b800021400f041a8082a8501a800000000006400c48002d83abb84a43c2abc800234002384aa301ad2c1ad803a10000051122981a8482aa000005c3a2d83a3c912100000d01a300000863213112b8912a74008181a2582ad80008000007c0011c1ad000005400844001282adf4010
  | 132 => 0x201ae8c1a84c1ab581a270008b81a8f41aa982b0602a8800026c00be400800000a80030000084001d000800000081afac1a300000000001592500000b01ac8c2ad0000000000f43a1000000000000000541aab82a2c1122000007c3a2102ac681a88c006fc00c241a131162391222c2a2b80011400898008803a2b42a100000702a73400200000c41a8fc2b02400c80008791250000000000d03a6780026c1a8
  | 133 => 0x542a5d02a5a1a6215a62fd122142a208008dd96300000a03adb82a611a626c002102aad42a2bc00800000dc002fc2a6782ad00000cc00668002884a1280082c00aa8001a8010ec1a1442a5400010000000000d0010d5929044a1ec3b1b01a8f02aaac1aa55a62b41a2801af444a145162dc1a20512100000402a2b400b8800b000000c00c0c008bc1a2e40031c008c81aa0000000000d400f601a710010f0010
  | 134 => 0x744a62da28dc2aa982a20000074001c81b038002bc1a22400800000a0002842a284008cc1a3b84aea02ab780021c008c81a66c008501a100000000005c1a200000f0002a82a8284a1900088400d15121fc0027512b00000940027400d98002cc1aab001064003f40104c002f4002583a565162a82aaa801124003b9a626800f602a600000501aa363216512b682a62c1ace02a2a000c48001640b1183a3e000b
  | 135 => 0x1800f182ab9c2a828003c02ab000003c00c3c2a6e81a2f4006482a8c80017000c281a3ec002d01a5641a648001f81a7f41abbc1a2ec1a36c1aae8010cc3a13c2a88c2a8c81a2182ada800c102a4402ada01a73c002502a28a163c04aac43aca00a9643a60000000000e44aad42a1e41aa602a2000008d921e8008dc002e5a230000000000243a200000d42a2b02a3ec1a2741a191a23600023c1a3f800200000
  | 136 => 0x882a2b41a16512a00000042a21400b442a3cd1236c1a1781ab79a6248003702abc81a214002f4003a800bbc0051c00aa02a3742b02c2a434008643a370008a03a80000000000841a8a81a1302a828008f1121943a2a0001ad16bed93100000f82ab0c1a21c002e0003ec3a800000102a28592f00000f800b00000e42a2b4001ec2a2000000000054002742aa8c1a3f82a20000000000e5121f02a200000
  | 137 => 0x101aa8c008ec00ca84a10000000000742ab000009d12200000000004c1a2a0002ba321601a8e81aa00000981a600000b000ba41a1041a2e82a1d41ad00000283a6501a3f0010d00057c2a8000007800200000ec2aa0800bec2ab342a8000009216300000000004c2a2dc00800000ec0054c1a58c2a3c8003d6321c42b070008c40104000c00000f42a3a41a27d126882a28400a7c1a28c006702a27800800000
  | 138 => 0x48003841abe42a6000006c00d0000094002143a3143a2b41a2142a295a21e8001202a8783a4a83ad7d162000003800a942a2bd031340089800100000cd921dc0022c00280003642b0fc1ac443a2d4003dd92b981a200000002a2342b0040024000a0000000000f4011dc008259230000050002e82a24c2a2003a600000cda284c8312912b041aae00089000a4c1ade01a50000075a620000064002d43a6cc2a6
  | 139 => 0x70003dc3a2581a8bd921182a2c81aba82abd0008fc4a1000000000c540024800800000b01a7a81a2941a8083a128008b5a31001a64400200000d02a3bc3a29400c781a2801a2bc00d3c1aff80026c2a1903a2480024116b0c0080c00f4a124c400174008e83a50000098008e116b542a2240075a321902a2302a2640107c2a53c2a261930684afd5a62c5121ed16eb81a260008e82a2b4002b01a275121842b0
  | 140 => 0x7c3a1bc00af0008f801000000e9a62b41ab50002381a300000941a2081a259a6279a62141a200000203a1e000c28002b00029800c000009c1a860002502a500000281b059a62201a1ec3ac8992b142a8c41a2cc00e443a8541a1841a8f03a17c0105c003100087d162202a6d81a2842a2542a800000f800859a627800c24001e23218801050008a01a66c1a2cc2b0982a27c0061c0024c2a600000841a2081a2
  | 141 => 0xe41ab0000000000c82a200000f02a8000006d121e80082c002000008c00100000c04a1c800fdc1a200000000000000094008f801006321863216c00cfc1afa0003b81a6323212c2abb21633400b0c2a225a624400b0592c65126b400800000742a2401a39800800000c41a3582add41a640002f4002200036c2a71d1210000000000dc005b82a6041a3d80101c008282a74400be000f4c2aa141a7982b0002a2
  | 142 => 0xc81a570008c400621166d44a1641a100000000004c2a27000ec4002fda62cc1a2cd9214da21302ab64008f800e181a3b0003a02a2004aab44aafc002719243da21c02a5ec2a2740064400dbc002f42a2001a1a82b0a800809121a1121182b08c0081000f581a100000481a3ac2aba000600000381ab0c2a248002a02a181125e5a6225162fc00bdc003e112b71a621c01000000000008c00180003d43ad282ae
  | 143 => 0xd82a2202b0c41a5041a2282a4641a2ce32191122dc2a84c010703a30c3a1a400ce02aa4c002502a2502a212163b81a2e5a21081ab201a2941a3191210e321d41a2d232100000c51261800294002ec0081c006642ab601a20112d301a41c2a1dc008783a800000f82aa1800d882a3f82a200000742a1c03a3403a394008702a3482aa20007f81a6442ab58008fc010d04a144004a8002984a1f82a88192c1c831
  | 144 => 0x30008cda21202a2041a800000b9a2b6c007000002400200000a1923382a61c1b100000b9a28382a315829dc00b00000000006000a75126582a12400c00000ac008543abbe163d43a8a0002fc00c7400b51121e83a28c00b3c00c6d92e0400c382a1301a400000dc1a18916700000803a3659210000058002741a69400b842b01c2a3ec2b100000b41a120001842ac00000ac2a2782a8480021400b781a8781a8
  | 145 => 0xf800c051212c002d0008e4002302ab5d9217c1ab00000342adac003941a24c2a200000e5a62c0001bda6200000141a6104a67400b5d16280006b512bac2a20000004008ac2a3ac0085c008d41ab100080c00280002880024232f802a3f80088800af42ad481a264008880086c00864003000004c008682a200000d01a25c001042a8bc3ad71126ac2a2f8008000002800b89a62821630c1a114002f01a1
  | 146 => 0x502a244008940086e126d112129a21504aa682a8c82a204008cc002783a3b02a100000b9121143a200000c41a1ec006ac1a2b800a2c0032c0020000071121142a2d02a200000f0002d81a500000b00a9b400830001d01a2ec003280025512100008fc008b0008e42a11c008ec1a779162840107800c68008dc2aabc3a1e81a2b81af740082400bb8008542ab00000542a2cc1a18c00871122cc00b743a800000
  | 147 => 0xb4008240088400a9c00b1512a9001010008601a23c004542a60000095921081aa841a2022674800500000b0008480084c008651215800318002cda62cc008bc0020000c30008d801184002881a2000007c0031da6239129942abac1ae4000d782a6fd921843a25c0108c2a3fc2ab20001dc008fd122b0002c41ab140023d163901a94400a91166281a208007e400800000842acb82a600000d2321e400c60005
  | 148 => 0x841a10800cd0002f81a600000ac002382a2b800220001a80080c2a2500010000000000481a89c3a3f41aa8000b29a62b4008282a264002201a660002882ace0008b800ce01a8a81a32800210871d00020c3a600000f00030c2a20916221a286000f0c1ab00000d4002c400276267b800858010942a10400858003a1162d03ac8c1a200000a800a0000000000b41a5281ad382a20000029a626c002642a6
  | 149 => 0x200021800325924b02a568008f11260000000000c000d00000481a2f42a1dc3a3741a2ec00bec1a8fd1664c1a2341a800000fc1ad584a13c2ac1000244006441ab9c002241aea82a690002943a28912100000042a6101a2000006992600000cc1ad542a270008541a97c2a1803a1b00082c0026da2166321e43a8f02ab0000039129000004192b8c2a800000142a2ac003f1162cc3a871126cc2a81c3a800000
  | 150 => 0x66321f6321682a2482aca42aba212401162d000cf800ca000ba02ae00000d81a278008101abf01a280003b82a3042a12400600000201ada000200000bc006141a3f912245926f41ab00000cc002481a2743a1404a48912ba00a9980025d921d83a6d800355a21b400dd41a24c2a6d800cec0034000dc192c581abdc2a43400a91a624c2b06c1a300000000000000016126d912a9c2abe41a3142a110008881b1
  | 151 => 0xb8008842a24c2a2e82a100000dc1a1e80035c1a2000008d12bc1162342b0fc2ac802a65c008b8002541a29c002302a63c00a4800800000a9122d81a1a512200000cc003041acb02a8343a186321141a11c1adac2a2c02abed121f400d000000000018001291227c1a10a163182a200000541b188008180069400bc592b50005e800274002000006800da0002e51218400880001842a654008902ab000002c008
  | 152 => 0xdc2a34d9264800fd9a62b02ab38001ac008b00014c1a2000000c1a8200020000000000a400b38008c82b0a02a200000e02a1f03a1000007192cac00569921c82a23c1ab30001442ad502a2d02a2303a2c42aa6800b880104c00200000dc2a2402a3b51214400a0000000000d400ab5126ac4a100000e82a2941a8000000000081921501a6d42aa7c2a2ec002000008c2ac39a2800000c82a66000231829d5926
  | 153 => 0xc00240008c43a2183a1e4008f41ad1c002503a59c4a1601a2000005c005dc2b07400c842a2fc002d9121000008400c8c0102c00284008d800338006d41a1b41a3b83ab4400200000080027c1a89c3a300000101a6081aa0000088003000006000ad000d591211c3ace01a8981a105122fda62942a800000c4003c800d301a694002e80020001100000180026c1ab61921402a6f512219162803a2d83a3
  | 154 => 0x800088c1a500000cc010c01a2641aa00000d42a2d01a200000e41a2482a10000000000081ae5c00bc8001be3210000018010a42a615a2800000a8008081a800000ac2a2d81a3f02aba41b100000041aae91210000000000e9a62c01b00000000000d02b094006b81a3000004c2a80000000000bd16dfc00200000b000a00000ec00200000042a78800189122d5121fc2a401a62d4002fc8310c1a7783b000000
  | 155 => 0x800b442abcc2a25400df8002bc1ad581a1881ad242aa383a63c2a16c1a2d1a6200000bc2a2b82b0142a1a02a300000c01a2e02b0d82ab00000c8008141aff01aaac2ad00000581a3dc001e4008742abd59218912f3512bf82abf41ab000008c1acc43a5b84a1b02a2b82b1ac1a8d81a27d12bd5162d8002e800350008b42adb43a1ec2b0b9a3100000d00087000200000d0003dc002902aa000008400200000
  | 156 => 0x9d121a512b40008cd92681122dc003b04a1f4002a632109926b800888003d512bd04a659831601a5542a1402aae400ba83a8f0008e000200000842a6081a30000000008001a20000008008d02aa682ade80081da2bb4008f82aae000c501a1000004626758001200087c1a1402a1d8008202b0942b099121742a6102a2ed0299000ca41a1841a3001b04800c481a8f00027da213c2a7d81a20000029167
  | 157 => 0x802ac4800c482ad9000b9400184008a0008e80080000000000642ac00000001af2000370008781adb42a3cc00c000005400a0c0060000004008f912100000ac00e2d921e5a6244008f6321b01a27000200000041a2742a17a1630000020008ac00a200026c003a02ab000003d96384003b5121742a26000d201ad000007c2a25d1226800cec00b5c3a84c00a69a626c0039c00d4c3a6543a1e400cdc1a831121
  | 158 => 0xe42b19c3a300000d80021c00375164000001996388002441a87c2a244008d4008302a80000021a21103a8441ad783a35800ad01a200000f83a1dc008682a29c00df0002742aa1c2adf80084d9300c2aa04006b400c942b0ac00ca0008a4008bc2a268002000001c1a2f8002903a2644aa44008242a2bc3a4d83a1ac004c82a6702a26c2aa602a47400bd9a62bc1a1b42a6d8001581a25c2aab1162d42a5841a3
  | 159 => 0x1c1a3482a2dc00c74010800032c001882a80000004001542a1941a81400c00000ec3a3403acd41a22da625000d74008102b0a8010ec00cb1126e5a62483b060002dc00800000002abdd165480089000bec1acc43a1c4002ac2a6e42a2a000c7c003491620000041122fc00859926542aa54001f5829d82a2ec3a9ec3ad94001ac1af9c2a24000cb82ab5400b3916600000c4008283a100000900027c002
  | 160 => 0x940011d1221c00c5c1a200000dc2a8182a279a210da62401a10000044010163210c1a65c0088400801029d41a39000c15921f42a3cc00800000000007112158008400086c4af0000014008081a5ada286da2324006e4002f0002a8003182a6e01adb4003791218c010a01a11c1a2ec00b301a100000f4001c41aa783aea84a7d8006202a2f5167cc0084c002f80028c00c843a5cda628c2ab2c2a200000bc1a2
  | 161 => 0xb82a2e401055122fc2a200000b8010d81a3fc008000002c4a6401a8b0008b02a854002182a8782a269a21119218d12100000000002c0028800af400800000282a100000b80080d1220000000000d81ae4800ccc002142a2001a300000c400849a620912200000781a8b0008a01a1c8002681a8a40106800e000007c1a3902a7b01a5a82a8a01a4382ad0000038008a40080000000000000000000000001fc001
  | 162 => 0xb000ce8008dc00b342a2ac2a2000001800c00000b41a3342adbc001741ad7c2a22000800000ada62a992c202b03c3a878008f01a2b91620c1a65c2a3000000000000000c112110008d41a2c40110000084008a99246c2ac201a8441a3dda6200000a02aaf82a2dc3a23000cf1930441a15c2aa3d1227c1a282321000000000c541a161127781a1fa163000003c0084c2a8c800800000a41b1781a388003bc008
  | 163 => 0x301adcc1a21da62000007c0023000260002f2321000000000074006d81a86800c9000f0000038008802a82c00888002d82ad0000c00000ac0084000dac001a41a89c1a55c002702a2ed16200000002a8e82a2a4003483a8c0003000003000898005000000000038002091628c0102800200000001a121121000006c1ac08002bc00200000eda62501aa0c003781a1201aa00000502a1a000b7000ae82a1bc001
  | 164 => 0xf800800000081a3f02a40000000000e02b100000d02b00c00234008a400bf1921a0831e02a200000882a29c001f82b0f4002ac010e01a5901aa6d92bdc1a23800200000d40035c1a2442aaf01a300000dc001dc008c800c141a2a42b000000e82a2944afc5121942ab5400bc5a62283a2684a138002202a6f02a234003e01aa741a3bc0080400dd02ac381a10c002883b0d02adf43a1981b1d400669a23
  | 165 => 0x32321902a209926e41a100000d8002901aa381abf83a2501a29e3246c1a2a44a10000061a28c8002c82ab00000000001c002282a20000080008004ae35923682adf42a160008982ac00000a00b14800cf4002302a884002e81a300000582aa4d12179a620c2ad441ad9000298002dc2a644002e03a13c1a8d02a20000000000101a1ac00db4008442a57c2a21c009e0003f43a51c00f981a2c84a6f82abac008
  | 166 => 0xc000de000ab112b640015400c0000085a258c1a29000d200023c2a7f800528002280080c4a61c1a1000001c1a28c1ad00000300013c3a200000541ab302a200000781a100000b912f20003943a198001441a22c1aab81a3f44a11c0024400bd400d3112164004000000000014008541a81e32100000502a2900026622a84002381a195162541a3c02a51400648010000002000100000d0008680100000015126
  | 167 => 0x6000231a62581af28002941a100000241a20400cdc2a8ac3a800000781a3501a2982a3000000000018008b41a8dc3a2000005400d58008c000151a6285121c0008382a2c83a8e5a6200000d00025c2a3000008c2a200000841a2d41a3582a2a00088a321500081c2ab9c2a40000004006382a3342a27800a00000b2163883a1b000ae82aa00000c02a200000004a614008f8004603a85c00b541b1701a200000
  | 168 => 0xc000800000b8008e03a32c1a108003f0002023265c2aa7912124010584a151a21a82a5703a8a8008783a8142abf400b782a2042ad000002c1a32c2a32c0070000094002c41a8344a1fc1a2a40010000000000d8010e43b069121
  | _ => 0
def CV2 : Nat → Nat
  | 0 => 0xa80191009700110384500028191c40038281000000000d40230181000000000400028187680190289f00028187f801902856058281a44001a4182b63181029e400382856c006a1049879911245c01101816c00281828000281877000381830400481865c02902874401a41829c00281827315800a9ceb4481a7a40290286540100189dc00281877631902a56802c1146
  | 1 => 0x6458281a4b40028185000000000880190184e00048184e00038289d001a5102e402b418e4402142835c0038281fc00180891001103854402311015214281a93402351027eb4281ae7aa6241a7a991004a90000000000000000007c00281850801a418212b6301a54500381a9c800381823002b2149980224187000000000a80038181a8002818a840220384
  | 2 => 0xc01a41820000000000000000001320841a90000000002802302812ec1902a48000382810000000000000000003f40281a5000000000bfe4381a4040224285000000000b00214383a00231a01fa80481a9280028184a80028182ec03241841001001891000481870000000004c002818a840230281980049a4272a4481a48100381b1beb2308698401a0189
  | 3 => 0xa80224287b330180a900000000000004828638004818e540038182780049a421001a00914980281b176b0842b10c38180a9780038181580210286e224281a55401103813c00381839c48381a4f001a41820c0214383e802b4187d315000a90000000006c01a4282ba329582920004990bf801808096a30280a9540294089ac0028184e058381a47800381831755900a9
  | 4 => 0x9c0080089f801104840000000004c0110381080190286a000382840e94280a96438281a4a00310284700214383d4008028930032630488005a301000000000000000000000000000000000000000000000480110181000000000cc0038181dc0230282cc0028187000000000d80028181a00038282c631808290000000002c0049a424802b0285400190284140295009
  | 5 => 0xa400281870000000000000000008c01a42822802a61067000382815c48382a52590280a94c004828e5e80281a9cc01802896c0048184d00028186fc0028183280048381480028189223180829ba30281a9fd10584a4d40028185b400482875c00382850000000008f26a41a4bb24381a42e31902a50000000003fa5901a4c224281a554005a1064e3100829d40230181
  | 6 => 0xfc02a41876eb6a41a75c00281827990281a40000000002401a0191ec018100920011428e986981029a400281870c005990562a4483a4000000000ec0110385700114487000000000d80049a420c01a4282000000000000000000000000000000000000940200191d801008099001801890000000000000000002002301819315000a9ec019018600000000094020428b
  | 7 => 0x9c02940890000000007100480a94ec0381a918004828682b230869ec02b02859a32801a9ad00180a9d001a0849000000000c402302828c02241874630180a9ea30802a9e80231a014802b418570010008950002818408003828ddc01a0185c00048384500295009fc00281829300180a9800028182b000381890000000000000000009800483817002302826c0028182
  | 8 => 0x880110381a590482a9c448381a90000000001001a08499c01902840000000004224180b1dc0038282a280381a92732241a58c00281827d10481a45c0210286c800381842402902854c02922470802a41811402a4187f214382a91001101811002b21432c0048286cac2111241800482810000000000000000003224281a78c0210286300038285500115106a40230181
  | 9 => 0xe402143831002a4181f001a418208002818590002818d3803241841002a41854610382a6240210184b802241875f3225925440110185a002a418e00000000084002818ed002a4181ec01a081192c1801a9f40028187940214189f40048284a001a4182880231101000000000780028182000000000cc6a241a716a5900a91000281860000000005800481810c0038183
  | 10 => 0x9ac0382a40e24180b1140100089eb15001a9fc03259041c02251475848381a50c00281896803241847e30281a93002319017c005a3010c0110181d0003818dc800281817f55100a9b001a0191040028186c86ac5127ac02241874801902866801a42827190480a9bab1a01a9e6b0281a972c2102a438004818ea400281870000000006484281a90000000007631802a9
  | 11 => 0x6001a41821315001a9dc002818d5802b224576b4281a74740281a5780048281a80038284540049a420000000003c0230282b002241870000000005000803894802301819401800898401902844c0028184ac011448ede31902a56800382827001a0089d00295809d80294089a86a950290000000007b34281a4af30842a94c02201849402b2143bc002818d8002b2143
  | 12 => 0xc002302820000000002991000a9e00028182d801a41826281001a9d0018100942b6241a788002818b0000000009c02a59059aa4481a4e802b21435d90584a4ba15003a9bc00381837c01a41820000000007c80480a94f36a41a49802a41870000000000000000000000000000000000004c02102865c02a41815ba5901a47438281a58c0038181e00069904e990582a4
  | 13 => 0xa401a41826c01a41820000000007c02902865a31801a9000000000f401142865000381860000000008f51801a96002103862a31901a50000000000000000000838180a9e40100809d2a4180a90000000005c01a0089d800180890000000001403259044355a00a900002818ef4003818d4800281832402963015802301810000000000c38180b16838280b1600049a42
  | 14 => 0x5c00281874802902853401000891801101871400483814100381a90801a4282980028182d0003818320005a2472001a41820000000003c01a42824e94380a93c38281a9cc28180a95000381830000000001400483817402a4186f800281836581001a9b324581a400000000026c2103a4000000000f448281a75224281a7fea4481a4a0019110b000000000840080191
  | 15 => 0xac00281851c0230281ac01902850000000002c58281a4ac0059101f401902860001101850801a4282000000000900231101f190482a4000000000d23191125c00214089b326a41a4b002a4187080290285ce24281a7a40231901d332142a9700084189d40028182e448382a9740028184606ab2265af32142a94838281a4380028185e802241851800381828e31a01a9
  | 16 => 0x400224187d801a41824800281859800281829230280a91800802916e32a40a90000000000000000001402a4185f7a6103a44000498115a94480a9ac58281a4d801a51020000000002801a4182000000000000000000e80048281f00110184000000000a00048284b802b0285200231101040230181e6c0281a4c002142833403102841280481a9e40080091c00290286
  | 17 => 0xec01a4282000000000e40110381e40038182e0005a247000000000d802a4187a400281874215000a94c004828ef802241878c00281820000000000000000000734581a4700038284000000000ec02319010000000002c005a301140230281000000000ac48281a6380210284f001a42827a14280a9000000000baa4281a4be31a0829b438281a58401a01898224281a5
  | 18 => 0x4c48281a9b800482814400281820c0028181540235102f402103864001a4282cc02302817000281826d00380b15c022418590005a3019214381a9f402142891000382813c0048184fc0048187500230181f6a5902a4f400281849058481a4be31001a9b402b2143000000000000000000d00295009d80028185fba611924ac0028182de32801a9540292247000000000
  | 19 => 0x5400483848800381890000000000000000000000000008838281a6a80038282f00038284b800382855730842a9940028181c990584a4b801a51021e14843a95000382844c0230181e402c51074802b418e000000000900049a420c0110381de80281a9a80048381cc0084289000000000000000000ca80281a90000000001c48281ae4c48180a9e0002818a000000000
  | 20 => 0x8402241872f42c1164000000000dc02b2143000000000000000000c458483a40c0280189000000000da31a08694001904860000000009802a41819a3295829a400382831402a41813c03263042b50382a4c80059009a00028181d401a418226c3241a49048382a55231a01a9000000000140231a01c400481847a3181029000000000b40028187280038283ef3215029
  | 21 => 0x5990480a96ab2311650000000001e80381a9b40028186a4005a2470000000004316251278402302813c0230281c80296247380028187000000000c80210286e724481a45802302868001a428200000000046a6140a97fa5901a41000281833c002818d240080191db15008295400281819000281870c01101866801a5102500190486d80049a420000000008b32141a9
  | 22 => 0x5630281a50000000000c0340284d624180b10c004838102c2102a4bc01904864401a418264019028470002818b98011018166b4281a7ec00381812c00382820ec3341a48402a4185440028182c0011008968022438594002818258004828a240190286a190582a4f40028185400114384b002143837001a418200000000032b0481a9000000000980028184100114287
  | 23 => 0x801902841c0100811500028187bc00281848448381a99ac0281a4a40190286580310284440048286a46a241a74614180a9b002242870002a4185000000000ac84481a95402a4187000000000e401902847400281857000281859400281822402301868400381811190280a98000281840002801898003241840048382a66c0114285e402902864402a4181f848281a5
  | 24 => 0x1002b2143f000382860000000004315a00a9dc0028183280114487740028187700214383580224185dc02301810000000008401a0189f00110384b402143831003241847f34281a4580190186ab20180a9ec0110481000000000d40028187200231101f400483810000000000000000004800382850000000007c0290286bec2301a43c02a41870000000004002b2143
  | 25 => 0x6002b0285a8006990420002818ed000281850000000004c00381890000000002802141832f51902a4e8005a2478c00590095c59802b1de94480a93403102847438281a4000000000d80038185d615801a9f80038282b340281a50801a01850000000005000381812801001895c02311014680281a93c59801b10000000006c02b21436c0048181b402a4186000000000
  | 26 => 0x9058281a4b400382817879902a4000000000540059101b401a42820000000006c0028182d048281ae04002818336b4481ae1c00481812c0110386000000000fc02251472400482874eb6241a76631a00a90000000006c02b2143540038285ac0028182000000000e000382847802c0287d800800892c0231a01940048181b8011418790002818474004818e
  | 27 => 0xf402a41861402311063002302829480280a948004828694029028e880214283d80048284a80018091900038181000028181480290285bd10583a4db40180a958002818e5631801a99402241870000000001230800a90000000008001144847c00281850400483810000000006403411444000482877402b2143b80110384000235102580028181
  | 28 => 0x540224187f801101863000482841e14180a92869001a9000000000000000000000000000dc02b22450000000001402902860000000001400803898ec1a01a9ac0038089000000000bc01a4282800214183f332242a53800180899c48380a97002b4187d058381a49c0038283eea4381a460002818a4ec1001a98715801a9ea10382a63c58481a42402302828e80481a9
  | 29 => 0x5214281a9eb32142a9fc01a4182c80038284f336a41a4b803241842c003818da848382a9480214283fc002818b7c02a4185000000000740028187000000000a001a42820000000004800381819c02b11452c0038185c402b2143f800381849294280a97801a41823848180a9100190284a00048181d00028182bec0382a528004818e7c02902863448281a5000000000
  | 30 => 0xf2a4382a4686a950298c0230181dc008481138023028670002818ae401901859231801a9e40324184ec005a3018500481a90000000000000000000002111040630842a96803102841580180b1000000000de14842a9000000000000000000a80290286e000381830590482a67990584a46438280a9c803241840c0295009000000000c402b21431ec3341a46b34281a4
  | 31 => 0xc4002818300000000044004818ae2a6259252bd0281a4fc023190100000000036c06a1245802a418efb0295a29480038185c038281a6080191105f80214389040048384000000000000000000cd00180a9ea24381a5680038286580180809680028181580231a019801101850c01a418500000000080029028e0c01103812838280a95000281826c01a0811280231101
  | 32 => 0x8c0048184000000000f00028182b00080289ba30281a55801a4182c8002818abc0115106900028182d4002818200000000066a6241a78402a4185380038181a401101810000000005401a08090000000000000000000000000004003263042001a42821480482a9b801a4182980214183c40038182300224185d40325904bec1101a40000000005802b0189000000000
  | 33 => 0x7469801a94401a4182f802319013800281813c28180b1b002b2143700038089ec48382a54c0028186b402b08494c004818606c3261246c0049a42e80059101eaa4281a4000000000000000000dc00481814900381b12ea4481a4f6c191124fe9615829380028183540110181040225145b801104812000281830000000001802b2149680230282a00048181de1581029
  | 34 => 0xf3045a267100310284a402b2143f402319013c02301845631a01a9000000000fc00381830000000001401a5102440294089b002b41878c0028181b790281a4500048186c40230286ac02140890340180a932a4380a99c03263044c02a418e4c004828eb802102869802a4185980100189bc02902850000000006401902890002243852ea5900a9a4019018480002818a
  | 35 => 0x2402141830000000004900481a9f802150090ec0281a98402143831c00281826ec2302a49c0325904e2b4281ae5801101812800481875c01a42827c0038183aa31000a91c0100189a448281a7d590581a45802302818002a41879c00599068732158296c0224185e40110089100038183f224281a5b00290285000000000bac3241a40000000002400382855801a4282
  | 36 => 0xf002b0849c00325904d80028181ac005a2477448281a5000231106900028182000000000e80028182e00190184b732140a94d80180a9d401142850000000004002311011ba591124fc029028ec40224287000000000000000000000000000e402801890da0180b194002818a000038183200280189e6c3241a49a26902a7a80210284c000381893c0028187b00028182
  | 37 => 0xe40048284af50382a48581001a99402a4187a80224187a801a5102f402302827848281a47838281a9480049a427c48281a5ab40281a5ac00281829002a4181b8010080998004828aa6c2302a442c2103a49c011448e000000000bc58281a4bc0214283a402801899590482a42190281a4840110184a80110486000000000340028182b6c0382a50401a4282280038181
  | 38 => 0xbc0080291fe24382a50355100a98400382863d10381a41402a41856802241870000000005c02a4187500028186e40049a42600326104000000000000000000ec00281822448381a48e32940a9bea4381a40000000004c0028182c00048181ec0190286c802103845048281aeb280281a9000000000f000803896800281821c02a418e4ab4281a7cc28180b1ac0180289
  | 39 => 0xdc0028191000000000000190184580028182200224187ac80382a94f32241a5840235102d80038282000000000000000000dc80480a9000000000a80028186000000000c40028185000000000a000481815c02b02850002b418eb991104a47800381824a30802a9e40028181c40028185a00230282ec01001893c0110184b800381840c00482813710582a4ae31901a5
  | 40 => 0xcd80482a9af15810290000000000000000008230281a9ec0230281a400281821c02a4187740038283000038182fc0028187000000000600224385000000000000000000f6c0281a4bc011008936c0381a40000000000190581a4980080291cc01143856400381817002a4181fc0324184e900483a97800281825800281823001143846838281a97c002818d180048187
  | 41 => 0x580038283f80231901c002a4185f002b2149e2a5901a44c02351021400481814c01a4282ec03311441740180a9eaa6241a7800295a096c0038185840049a42d230281a51c02b51014f1580829bc02c028e7000281873ac3341a4dab6241a7040038183c002a41874d80280a9580190286100214183b403263045802b4186d40049a428c01a0189880224187
  | 42 => 0x3c38281a90f00180a9000000000d80028182df34481a4a800281847000281827c0028183580230181300230282ec48382a46e24380b1000000000b00028186000000000f802b02858402b41875c0028182e001a4282000000000b800381819c02a59050000000006c01900892c01a4182000000000000000000440028185b048382a42c0038282fec2302a4ac48380a9
  | 43 => 0xd402a59050000000001802a4181580100191f6c1001a97c0049a42f402311016002241852000382813232801a9a80180189a614380a916c06a124a00028186d40038181540210286840048186f8019018bc884382a9000000000000000000340028187a80214183300038282000000000300028182e4023418bb000481812c02101862c004818a000000000840290287
  | 44 => 0x5c01a418294003818153a5902a4bc0295a09900028182dc02302820c0028182c00048284100028183a802a41810c0038181ec0225147200231901440049a42600028182600028181e402a01890000591010000000001002242873002b0285700048384740038282380028184f40190284cb32141a9400114385c800281852400382818a24281a5e00049a421c0038282
  | 45 => 0xf400281857ab6241a7000000000b400281862c02102867002a4181f2c1103a4d6a5904a49591004a9800048181b80028185f80059147e734581a46002b41877c00281829801901851c0231a01a40028186b630281a56724381a4000000000000000000ba14380a9000000000840038183800038189f000481844848381a5fc02b22450610382a608004828a4c0028185
  | 46 => 0x4c02302815401104819401151071800382821900804a9a848381a49c0325904e4002818a000000000b40028185680225107c2b1801a9d8002818af615003a99c48281a6eeb231165b448281a4fc0190484d400481811800381820000000001800382821c0028184da15802a9e001a4282000000000000000000000000000dc0028187a8002818eb80114385000000000
  | 47 => 0x4802302810c002818977d0281a46b45101a7000000000f00231a01a06a241a74c028018978011038126a4281a46c0038285fc0028181600191104c802940896c38281a61c38281a498003808998022514708003828ddc01a41820000000006332242a59190482a97048380a9000000000e800591019c02b22459800281855c38281a6c00028183000000000d00084389
  | 48 => 0x3848382a6f0002818d2800382843858281a48c0114487c6c0281a4000000000600110381ec02902876c0038183f80210286400028181c40059147f002b0189600290286140231901c80110381fc0224285a402b21430800281861802001912001a5102cc0038182a400281816a3059829dc38281a52002148490000000008802219047294180a9300028186e00100191
  | 49 => 0xec02a41814c00281828c01a4182000000000840110381e80110181e001a4182000000000c00038282e400482867058481a4fc02242859c01a0089f402902873c00381845ab6241a76f32259254224281a70800281860000000003c021580954002818a000000000b590482a40000000008800281875038280a9800038285000000000240028182580038185
  | 50 => 0x2c01801912400382834c0028182b802142838180281a94d81001b14c0231101aa80481a93334281a42000281822d80180a910029630134003828360002818a000000000000000000c80290286ec02c5107300028185c00231a01a80049a42b210382a6d402b41876e31000a9000000000e048281a6e590581a4ec0324184ce81001a90000000000000000000ac2301a4
  | 51 => 0x428180b18b16b22651000281822ac0382a46990281a4b80230181a724381a4d40214189d802a418e900028183d8011448ec002b0285e8002818518003828196b6301a50428180a92000281829400281820000000005402302810000000000c48381a60000000000000000000000000000000180890ec5a00b17230180a9a40038289e80038181880280189f73225925
  | 52 => 0xe80225905ca24281a5740110381000000000ed80482a900000000024002818546b4481ae5c00380890000000002e30281a5fc00281826ea4281a4080224187f400281827001a42824400281837002142839001a4182000000000173214869000000000ff34481a40000000001900180a9c4002818dc048281a7a215800a9e401a41820003341844355a0829f336a41a4
  | 53 => 0x1448180a9f4004818a8402143833801a4282000000000b231802a95a80381a9c4003818166a5904a4c802b02857c02143833c01a42820000000000000000003c0038183f438281a6400028182d80291a450000000007002259056c0191009f448381a4c001142842401a5102800295a09b214382a9540115107000000000180048381ff15000a9000000000ec02a4181
  | 54 => 0xd402351021c03259049c01902848c01904864b34481a40048281a68848381a97001a0089d00231101700224285580028182ee31008295c01a4282b2b4281a7dc01142850000000007800381810000000006d00381a9040330284000000000000000000000000000f002143830000000007402b21437e31800a9a8010038900000000084019028658005a301480038281
  | 55 => 0x200231101a002242879ab4281ae2401a41829469802a9e000382828c02902851591000a9707b25924b40038285c001a4282000000000a332140a9f00100189100110181ac0028187280231901280028182a80110181000000000c6c2311243c0038182d8002818e2000281859402b01890000000002a24381a58001103851c0190484a458482a48801902864355a01a5
  | 56 => 0xaea4482a4fc019018452b0281a91001a42829732242a59401808115800481818403102843002a41870000000006402119064448281a9840028187200231a01c000488111e30281a5ec03259040c0214183d002241875c69001a9ec0230181000000000d86a241a7000000000ac020428b8680381a96624381a55c48281a42002a59052c0190284000310284
  | 57 => 0xaab6a41a7980038284400038183500028181c40049a420000000008231001a97002a4089f900180a9f990582a42401a4182cc0110181c40326104940214183c00028187240028181ec01a418200000000046c2119245c0038282dc0028182780059905c80049a42100110481d848381a4cc6ab22650000000006332241a5d002319010000000008000281823aa4281a4
  | 58 => 0xeab4481a7080214183eaa4481a40c0028182b00190284ab15802a96c0028089480224287a800281821c0110381e00210284f458481a4dc02b4187480324184240110381ac0038183e336a41a49069008297631801a95002319017801141875c0028187f480483a9cc004828ad838281a66c02142836ea4380a964005a3018400382810002a4185e401a5102a80230181
  | 59 => 0x2402a01899000281875801a4182000000000940180089d00028183000000000000000000bc006a1040000000001c004828aa715001a98230180a90000000009401a4182b40180089a700180a9e800281863ac2301a45801a4182000000000f46ab21698401a4182f402a418efa15802a9d0002818ae80235102bc48281a50000000000900180b1880190286bc0290285
  | 60 => 0x8c00281844002302816ec3102a4b100803a984003818974003818d0000000007403402846400281825aa4380a90000000006002902873002b4187bc00281860000000005800381855802b01891802b418720019110b680200191cc02b41853500480a9040038182680028185d00190184380028183b848281a5c800281851802241879c0038089e80180289f00224185
  | 61 => 0xd990482a6d2a4483a40000000004079902a4f80231901b802142890c00281822624281a75c01008095458483a4b614382a9400038183d100180a9e402a418e7e15000a90000000000402251479a24382a55402241870000000003c01101872ac2119240000000000000000000c48281ae4aa4481a40c00843899631802a9000000000200215809100080289d40224185
  | 62 => 0x802111065800699040c0028185bc0048381500038282fc0038183b002241850000000006000482860000000000000000001630281a56180281a9000000000600080091ee94180a92402b1145d73215029200048181fb24481a4523059925a00290285eab1001a9b3321502948002818a3400382833480280a91c00381824c0110481280110381dc0038184f7d0281a4
  | 63 => 0x7eb4281a7440190089f8021438352b0841b1000000000d100180b16801a42820000000001e31a0829d401a4282b00028182d80028184f324581a4000000000000048287000000000100048281d40110089840214283dc02302843c0214283fa24382a54a81001a9e00214091cc01a4282dc0224287000000000340230282440059101ca30281a62801a41823402a4089
  | 64 => 0xfc0231104000000000000000000000000000100028181c06a958295715a01a9d8023018122c1001a91c02302814e31a01a9000000000cc0114287ac02302822400180893ba6301a44438180a9180231101f401a41829400381825802311013c02b418e0b26b01a90000000006002b2245000000000a8018018964002818209a0180a96c022428730002808918004828e
  | 65 => 0x6001141855000281871401008094448381a40f54280a9900048381dc01902863c004818a0000000002b00180a9480048281400110386480290285000000000f038281a59858481a40000000005c0038283ac6a241a7d000281868c00481816f50482a40c01101853c0028186880059905b0002818228005a247d80028181c215800a9000000000cc0038184e80230181
  | 66 => 0xe403341840401a51026059810311b30180a9380069904300110484fb32242a5e696140a95002301819c01a01850000000005401902844000281827480380a9c848281a6880231101c402301810c004828a2c0038184fe1581029c332158298000281896c02b2143840230282f001902863c01a4182000038182c755a00a9d800382815100481a9bc01104810002a4181
  | 67 => 0x4400381852401a5102480048187fc0326104400210286ae30281a6faa4180a99980480a9000000000e00110181000000000ad00483a9b802301811048180a99214381a9180180091000000000000000000e402143838002a4181280028184f4002818312c1001a9f46ab2169000000000000000000ac00841892c7b25924480290286c801801899ba5901a4
  | 68 => 0x600290287e8005a1069001a428268005a24e880334184dc00281819801101818ec5a00b1f40290285600280189d002243851000281854c0180291880230181c80038185500038281c40231a016990582a4d00181009000000000200210286b351902a4a00235102e0029028500000000056b1001a95000281831802a41872002301843838281a4
  | 69 => 0xd630599258800281872402319016c002818100000000026b6241a7f402a0189ac02302819001a0811000000000cc01a418200000000084002818500000000092c2103a4c801a42824c006a104e40028185040048287e80038182f00038185ec0231901ac03241846e24281a7440210184d401101818c02a41854b54280a90000000004c0028181000000000e00290286
  | 70 => 0x3002319013e14280a9e990482a6000000000ac01a41829755900a9000000000600028182d000281825438280a95402902852d00380a9f002301818c0114287e000382816f15008297c0211904040059147ff40281a77b32140a9bc002818e0000000001a80281a9b630800a93c0038183c8002818264019028580032590400000000014002818ebc01911047048382a5
  | 71 => 0x7002a4187dbe4381a4fb32251650000000006000382849215001a9cc0180289d2b4281aec80231901ef10382a4680048284000000000400028182440028189000000000fc0084389780190286b400281829858382a46c38281a48e14281a9daa4381a42334281a43c002818676a4480a9000000000dd90481a416c0381a4c002902863c0048184d900180a9c191105a4
  | 72 => 0xb580480a9140038182e802a01895480483a9700214383000000000cc002818d000000000ec00481875a14180a90000000002c00591019400281820038281a50c0038181fc0038282d00110487ac01a0089440224091d40334184f802902870000000008c01801896c48280a97c02950091402a4181740191104300028182ac0028181f40028182a802a418174002818d
  | 73 => 0x2c1146000000000b630281a5340059145000000000d8032590418011428700000000082a6140a94c011018e2400382851400281825002a4181840100189740114285306ab21690900180a96002119044c02a4187cc01a41821001104862048381a5fc0231a011402102861401104815402301814038281a9ac0038281000000000b058482a4dc0038185
  | 74 => 0x1c004818464005a301e40231901c802b0285000000000a400382893580280b130004818a10023018148022514530005a2471084483a9e8029028e4801a41822c02a41810402c02876802b2143000000000f402301846c01902860ec2101a4df06b21693402302845aa4381a4c4002818ec002101863402143893802b418ea00059809000110181f80028182400100091
  | 75 => 0x200028186000000000f315804a99734481a466c0381a44402a4187000290287900191009f801a41820000000005001810110000000004c00483812332241a5180048186000000000f00295809ac0028182b000381845802b0285d079902a4140018089780210384ad80481a9d801a018400000000038002818238023114b940038181000038182f001104867c0290285
  | 76 => 0xcc01902842802902861402902860000000005801a51020000000003402241877801800894c0038189f6a6241a7f40038283c802a418e4c0100189880028186ec02b4186f280381a93aa4480a93e31a00a9700038283000000000000000000000000000700028185000000000340038183540214183000000000e00224385000000000980028187e800381840802a4185
  | 77 => 0x8c01902894438180b10000000007c0048181c4004818a5900380a94c58381a418011428558002808998029028736c3241a4800231a0118004818ee800381860324581a43048280a9d734581a40000000008c0038285c8002818d72a5902a40000000006900380a99000842895c01a41825a32801a9000000000000000000000000000540230851880110484f002b0189
  | 78 => 0xdc02241859801102867c0048286f311902a498019028bbc48381a6700224187cc02a4187a726a6124880214383000000000000000000080048287f448382a58c00482817a30281a90000000006c0110181780310284000000000840190184d80224187bc02902860801103819802a4185dc00281822002301812048281a4b510483a4b00181009740190284
  | 79 => 0xc001a01890000000006c00591063058381a43fa6105a4e281001a98048281a9d294380a97a31a00a93e31902a5b8002818de002b2143aea4482a48402b2143cea4180a9b401a4182ec005910100000000018003818186a4481a4c40231901800231a010000000009b32140a9d048381a65c02103840000000001800381818800381833c02a08496ea4382a4880038089
  | 80 => 0x6d80280a94100180b1ab40281a78ac0381a96c0028186000000000000000000100038181000000000880290286786a95a29000000000000000000c828180a9f00038285c980481a98401a4182a038281a6000000000200114287000000000b40214383f001a42820800382813c0084811280038282440191106f401808110000000007002301840000000002624281a7
  | 81 => 0x700028183cc0224287fc0038184b480482a9a002141830000000000f045a267b002b2143a40028185340191106b8004818e380018089f802302821801a41820c0028181700224187c4002818afe25143a54ac0281a94402a4185cc02c0287a80028181d80049a42f8004818a88004828eac0038185940235102e732241a58848281a46800481863c003818d7c0049a42
  | 82 => 0x300325904af32142a9cc02b4187f800381839c02a41875c0325904f230281a50000000002448381a600000000088029224794002818af990481a44801a41824438281b17c00382822680481a97001808110000000005002b51017802a084900000000044004828ae0022428e2800482860000000006c0028185f028180a96280481a9f401a0809ec0028182e630841a9
  | 83 => 0x4c02319010800281810f26a41a44c0028183000000000eec2101a45615001a9e458382a4ac02b21433800382830000000000000281822402a4181ec00381816000381828b40281a7b000482847458483a43038180a9680280189e438281a49c01008111802b21435c0028184000000000dc0325904e801142879a31810293732242a50000000009802b0849080038185
  | 84 => 0xf800281818c48381a9d720841a97630281a64c00381817d00381a91232940a9e00190286000000000600028184b900804a9a80114187000000000000000000f742b01a9b00214283000000000000000000e048281a7dc0038182000000000240290286f80110089e800382856614280a9b40100809423059925ea24281a7000000000c00210286c0031028426c0382a5
  | 85 => 0x401a42823c0028091f0023110112a4281a4d802a41817c38281b1000000000e80049a42000000000000000000f069008290000000001802141837400281857c002818aa40230284d084482a9ec0231a01d000482878c02241870000000006458382a4e802311468732940a93d90482a61c0018091f802801896002319011c0038185e80049a424448281a93c0326104
  | 86 => 0x2002302818002b21439aa4482a47400382812800281823c01151055ac2301a4e448382a6000000000b801902845401a41825848382a4ac00281875401900899402a418162c0281a4e048381a50880382a9b00235102c232801a9e80110181d448382a65624381a5886a251276eb4281a70000000007000281864ec0381a9000000000340028185ec02b21439c0235102
  | 87 => 0xec0281a9c401904846231800a9da30281a5df34481a49ec1902a400000000010002818d0c0230181d00296247c80290287fab4481ae4001902863ac1901a47401902855802241877c00281825001101873c0326104000000000900110481a63059829180211106e40028185980038181ec0310284bc02301868631001a9b00290285000000000340296301
  | 88 => 0xd4002818e0c0018089b458381a4d80225905c802962474001000896c00281836231901a59aa4481a404002818768023418b7c004828654003828d000000000000000000b4020428b2058481a47e14380a90a80381a99048382a4b80325904a848382a90000000008f32141a9cc002818a000000000cc020428b280038282d181004a90402b2143a484381a9
  | 89 => 0x6802a418e3801a4182aac2102a4ac00281874801101870000000008b30841a9f40231a010000000005a24382a5340230282f80048384180038181ee25101a7680324184d6c1902a4eb045a26758019008945a0180a90000000004400281850000000006002a40890402a4181af15008294c0038184c40059101000000000d46a95029a000281850d00803a9f80048381
  | 90 => 0x86c06a1242859001b18400381846001901851c0231901640049a427f24481a48400800917b20180a9ce14381a9c231902a56801a4182a402351023b24381a410002818ed000281818740281a5000000000f80290287dc6ab22655d90482a4b80028187000000000e848281a5a800382834e30180a9480100189a724481a4fc002818d380028185a00224285280048184
  | 91 => 0xe80230181e732241a51c0049a42b802a41873c48381a60000000007002251071ec0382a5940059101a40190289000000000b00110381d3045a2674632801a98802a59058340281a55800381851ac1901a47401904841755a01a5000000000f2a5901a40000000000000000000000000005c48280a92c02b01891c005a247600214091580048381300028185000000000
  | 92 => 0xd80100089000000000f00230281dc58482a45801a4282b800483817c002818a7c0059107d80231101000000000e40290285540225145eaa5144a4e800281820000000002448281a42069001a9f6b6241a7cc02b2245000000000d802a4187fc6ab22654624381a5e8023018156c0382a51802940895ea4482a4f800481868510581a4540048381480028184c00100811
  | 93 => 0xd003261040c00481846296140a95eb6241a76a24382a5d480380a9b40180191eac2301a40aa4180a9b402958090000000002c0231101400038181900324184e40100389dc0059809f00048286eac0381a4980038283a40224187f181004a9d2c0382a47802241870400382812f10482a4dc0049a42cc7b26124aa32a40a9480018089640231901900230184
  | 94 => 0xdc01a41828801a4282ac0214383000000000000000000fc02b5101a002141838c0290287740028182400028189300190089f458382a46c0038185d00028183f802119062002141831eb4481a7000000000c802241871336a41a40000000000c01a41824231800a9f028180a90c01142841802302822f26a41a4a630280a960004818e000000000a00048187bfa6101a4
  | 95 => 0x3458482a49c02241871c002808900000000040003828d5c6ab2265000000000f002958094401101810000000008001000890002319012401a4282000000000a0005a301140038182000000000700028182e40038181fc58381a474005a3015801904840000000002c0038282100231a015c00281857c00800891401143868724581a4c40214383000000000f402a4186
  | 96 => 0x86c0381a45000482819802301813438180a9
  | _ => 0
def checkCutByIdx (s : Nat) (ws : List Nat) (ci p bits : Nat) : Bool :=
  match ci with
  | 0 => false
  | 1 => checkCutK dom_m45 roots_m45 8 s ws p bits
  | 2 => checkCutK dom_m39 roots_m39 7 s ws p bits
  | 3 => checkCutK dom_m44 roots_m44 8 s ws p bits
  | 4 => checkCutK dom_L11 roots_L11 11 s ws p bits
  | 5 => checkCutK dom_m48 roots_m48 9 s ws p bits
  | 6 => checkCutK dom_L12 roots_L12 9 s ws p bits
  | 7 => checkCutK dom_m46 roots_m46 9 s ws p bits
  | 8 => checkCutK dom_m36 roots_m36 6 s ws p bits
  | 9 => checkCutK dom_m47 roots_m47 10 s ws p bits
  | 10 => checkCutK dom_L13 roots_L13 8 s ws p bits
  | 11 => checkCutK dom_m41 roots_m41 7 s ws p bits
  | 12 => checkCutK dom_L14 roots_L14 7 s ws p bits
  | 13 => checkCutK dom_m40 roots_m40 7 s ws p bits
  | 14 => checkCutK dom_L15 roots_L15 9 s ws p bits
  | 15 => checkCutK dom_L16 roots_L16 7 s ws p bits
  | 16 => checkCutK dom_m30 roots_m30 6 s ws p bits
  | 17 => checkCutK dom_m42 roots_m42 8 s ws p bits
  | _ => false
theorem checkCutByIdx_sound {u ys ci p bits} (hc : checkCutByIdx u ys ci p bits = true) : ¬ RunD dom_full6 (goal_full6 &&& dom_full6) u ys := by
  unfold checkCutByIdx at hc; split at hc
  · contradiction
  · exact checkCutK_sound (by decide) low_m45 hc
  · exact checkCutK_sound (by decide) low_m39 hc
  · exact checkCutK_sound (by decide) low_m44 hc
  · exact checkCutK_sound (by decide) low_L11 hc
  · exact checkCutK_sound (by decide) low_m48 hc
  · exact checkCutK_sound (by decide) low_L12 hc
  · exact checkCutK_sound (by decide) low_m46 hc
  · exact checkCutK_sound (by decide) low_m36 hc
  · exact checkCutK_sound (by decide) low_m47 hc
  · exact checkCutK_sound (by decide) low_L13 hc
  · exact checkCutK_sound (by decide) low_m41 hc
  · exact checkCutK_sound (by decide) low_L14 hc
  · exact checkCutK_sound (by decide) low_m40 hc
  · exact checkCutK_sound (by decide) low_L15 hc
  · exact checkCutK_sound (by decide) low_L16 hc
  · exact checkCutK_sound (by decide) low_m30 hc
  · exact checkCutK_sound (by decide) low_m42 hc
  · contradiction
def cutHitH : Nat → Nat → List Nat → Bool := probe0123 checkCutByIdx CV1 10789 CV2 3079
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_full6 (goal_full6 &&& dom_full6) u ys :=
  probe0123_sound (fun _ _ _ hc => checkCutByIdx_sound hc) h
def auxOK : Bool := mkAuxOK dom_full6 goal_full6 roots_full6 pairsG mpG WT WP1 WP2 stateB HT NN 79 8 256 84 9 0 5 7 cutHitH
def Z (s : Nat) := mkZ dom_full6 goal_full6 pairsG mpG WT WP1 WP2 stateB HT NN 79 8 256 84 9 0 cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem chk_0 : auxOK && span (Z 5) 2 0 && span (Z 6) 149 0 && span (Z 7) 60 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem chk_1 : span (Z 7) 202 60 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem chk_2 : span (Z 7) 88 262 && span (Z 8) 67 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem chk_3 : span (Z 8) 103 67 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem chk_4 : span (Z 8) 105 170 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem chk_5 : span (Z 8) 3 275 && span (Z 9) 60 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem chk_6 : span (Z 9) 35 60 && span (Z 10) 17 0 && span (Z 11) 1 0 = true := by decide +kernel
theorem aux_ok : auxOK = true := (bAndL (bAndL (bAndL chk_0)))
theorem z_5_0 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (bAndR (bAndL (bAndL chk_0)))
theorem z_6_0 : ∀ i, 0 ≤ i → i < 149 → Z 6 i = true := span_ok (bAndR (bAndL chk_0))
theorem z_7_0 : ∀ i, 0 ≤ i → i < 60 → Z 7 i = true := span_ok (bAndR chk_0)
theorem z_7_60 : ∀ i, 60 ≤ i → i < 262 → Z 7 i = true := span_ok chk_1
theorem z_7_262 : ∀ i, 262 ≤ i → i < 350 → Z 7 i = true := span_ok (bAndL chk_2)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z_8_0 : ∀ i, 0 ≤ i → i < 67 → Z 8 i = true := span_ok (bAndR chk_2)
theorem z_8_67 : ∀ i, 67 ≤ i → i < 170 → Z 8 i = true := span_ok chk_3
theorem z_8_170 : ∀ i, 170 ≤ i → i < 275 → Z 8 i = true := span_ok chk_4
theorem z_8_275 : ∀ i, 275 ≤ i → i < 278 → Z 8 i = true := span_ok (bAndL chk_5)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z_9_0 : ∀ i, 0 ≤ i → i < 60 → Z 9 i = true := span_ok (bAndR chk_5)
theorem z_9_60 : ∀ i, 60 ≤ i → i < 95 → Z 9 i = true := span_ok (bAndL (bAndL chk_6))
theorem z_10_0 : ∀ i, 0 ≤ i → i < 17 → Z 10 i = true := span_ok (bAndR (bAndL chk_6))
theorem z_11_0 : ∀ i, 0 ≤ i → i < 1 → Z 11 i = true := span_ok (bAndR chk_6)
theorem zs_0 : ∀ i < NN 0, Z 0 i = true :=
  fun i hi => absurd hi (Nat.not_lt_zero i)
theorem zs_1 : ∀ i < NN 1, Z 1 i = true :=
  fun i hi => absurd hi (Nat.not_lt_zero i)
theorem zs_2 : ∀ i < NN 2, Z 2 i = true :=
  fun i hi => absurd hi (Nat.not_lt_zero i)
theorem zs_3 : ∀ i < NN 3, Z 3 i = true :=
  fun i hi => absurd hi (Nat.not_lt_zero i)
theorem zs_4 : ∀ i < NN 4, Z 4 i = true :=
  fun i hi => absurd hi (Nat.not_lt_zero i)
theorem zs_5 : ∀ i < NN 5, Z 5 i = true :=
  fun i hi => z_5_0 i (Nat.zero_le i) hi
theorem zs_6 : ∀ i < NN 6, Z 6 i = true :=
  fun i hi => z_6_0 i (Nat.zero_le i) hi
theorem zs_7 : ∀ i < NN 7, Z 7 i = true :=
  fun i hi => (range_split (range_split z_7_0 z_7_60) z_7_262) i (Nat.zero_le i) hi
theorem zs_8 : ∀ i < NN 8, Z 8 i = true :=
  fun i hi => (range_split (range_split (range_split z_8_0 z_8_67) z_8_170) z_8_275) i (Nat.zero_le i) hi
theorem zs_9 : ∀ i < NN 9, Z 9 i = true :=
  fun i hi => (range_split z_9_0 z_9_60) i (Nat.zero_le i) hi
theorem zs_10 : ∀ i < NN 10, Z 10 i = true :=
  fun i hi => z_10_0 i (Nat.zero_le i) hi
theorem zs_11 : ∀ i < NN 11, Z 11 i = true :=
  fun i hi => z_11_0 i (Nat.zero_le i) hi
theorem checked : ∀ s ≤ 11, ∀ i < NN s, Z s i = true
  | 0, _ => zs_0
  | 1, _ => zs_1
  | 2, _ => zs_2
  | 3, _ => zs_3
  | 4, _ => zs_4
  | 5, _ => zs_5
  | 6, _ => zs_6
  | 7, _ => zs_7
  | 8, _ => zs_8
  | 9, _ => zs_9
  | 10, _ => zs_10
  | 11, _ => zs_11
  | _ + 12, hs => by omega
theorem noCircuit : Lower dom_full6 roots_full6 goal_full6 12 :=
  lower_from_mk (by decide) (by decide) (by decide) aux_ok checked cutHitH_sound
end S_full6
theorem low_full6 : Lower dom_full6 roots_full6 goal_full6 12 := S_full6.noCircuit

def target (x : Fin 6 → Bool) : Bool := (12315919891984281571 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [1, 10]⟩, ⟨.not, [11]⟩, ⟨.not, [6]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 12 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def pt6 (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_full6.testBit r.val = true →
    roots_full6.map (·.testBit r.val) = List.ofFn (pt6 r.val) ∧
    goal_full6.testBit r.val = target (pt6 r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 12 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_full6, Avail mask256 roots_full6 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_full6 hfan 0 roots_full6 roots_full6 rfl hsup0
  set out := (execN C.gates roots_full6).getD C.output 0
  have hout : out &&& dom_full6 = goal_full6 &&& dom_full6 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_full6.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_cases hr64 : r < 64
        · exact hr64
        · have bad : 64 ≤ r := Nat.le_of_not_lt hr64
          have z := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : dom_full6 < 2 ^ 64)
            (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
          rw [hd] at z
          contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_full6 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_full6).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_full6)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt6 r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_full6).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd64 : dom_full6 &&& mask256 = dom_full6 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_full6 = goal_full6 &&& dom_full6 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_full6, hd64, hout]
  have hncT : ¬ IsConst dom_full6 goal_full6 := by unfold IsConst; decide
  have hnc_m : ¬ IsConst dom_full6 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd64]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_full6 roots_full6 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_full6, hd64]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd64 hd64 hnc_m hrun (show NatReach dom_full6 roots_full6 0 roots_full6 from rfl) hwsD
  have hL := low_full6 q next hq (avail_of_eq houtm hav_q)
  show 12 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_129229__k12_aux

theorem PEqualNP.Outside.V_meta_129229__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12315919891984281571 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12315919891984281571 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129229__k12_aux.upper, PEqualNP.Outside.V_meta_129229__k12_aux.lower⟩
