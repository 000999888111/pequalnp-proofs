import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_104572__k11_aux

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

def scr (_ _ _ : Nat) (_ _ : List Nat) : Bool := false
theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat} (_ : RunD dm y s zs) : scr dm y s pool zs = false := rfl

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

def mixWord (w : Nat) : Nat :=
  let p := ((w ^^^ (w >>> 30)) * 13787848793156543929) &&& 18446744073709551615
  let q := ((p ^^^ (p >>> 27)) * 10723151780598845931) &&& 18446744073709551615
  q ^^^ (q >>> 31)

def hw256 (seed w : Nat) : Nat :=
  let lo := mixWord ((w &&& 18446744073709551615) ^^^ seed)
  let hi := mixWord ((w >>> 64) ^^^ lo)
  (hi ^^^ (hi >>> 32)) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat :=
  let k := seed >>> 32
  let m := if k == 0 then 4294967295 else (2 ^ k - 1)
  hz (seed &&& 4294967295) zs &&& m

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
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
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

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

abbrev SliceFact := Nat × List Nat × Nat × Nat

def cutAt (facts : List SliceFact) (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match facts[hint &&& 255]? with
  | none => false
  | some (d, stock, _, bound) => checkCutEntry d stock bound s ws hint

theorem cutAt_sound {d T : Nat} {facts : List SliceFact}
    (sound : ∀ e ∈ facts, e.1 &&& mask256 = e.1 ∧ e.1 &&& d = e.1 ∧
      T &&& e.1 = e.2.2.1 &&& e.1 ∧ isConstB e.1 e.2.2.1 = false ∧
      Lower e.1 e.2.1 e.2.2.1 e.2.2.2)
    {s : Nat} {ws : List Nat} {hint : Nat} (hit : cutAt facts s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  unfold cutAt at hit
  cases he : facts[hint &&& 255]? with
  | none => simp [he] at hit
  | some e =>
    obtain ⟨hd, hs, ht, hc, lower⟩ := sound e (List.mem_of_getElem? he)
    rcases e with ⟨dm, ws', goal', lower'⟩
    rw [he] at hit
    exact checkCutEntry_sound hd hs ht hc lower hint hit

theorem certifiedLower {d T L : Nat} {roots : List Nat} {pairs : List (Nat × Nat)}
    (hd : d &&& mask256 = d)
    (hnc : isConstB d T = false)
    (hp : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 &&
      !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    (hnd : (roots.map (· &&& d)).Nodup)
    (proper : ∀ zs ∈ (roots.map (· &&& d)).sublists, zs ≠ roots.map (· &&& d) →
      unorientedCov pairs zs = false)
    (excluded : ∀ s < L, ¬ RunD d (T &&& d) s (roots.map (· &&& d))) :
    Lower d roots T L := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  obtain ⟨s, ws, hs_le, hnd', hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  obtain ⟨zs, hsub, hpz⟩ : ∃ zs, zs.Sublist (roots.map (· &&& d)) ∧ ws.Perm zs := by
    refine ⟨(roots.map (· &&& d)).filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd' (List.Nodup.filter _ hnd)).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = roots.map (· &&& d)
  · subst zs
    exact excluded s (by omega) hrun'
  · have hcov := unorientedCov_ok hd pairs hp hrun'
    rw [proper zs (List.mem_sublists.2 hsub) heq] at hcov
    contradiction

def readState {α : Type} (dict : Nat → α) (width : Nat) : Nat → Nat → List α
  | 0, _ => []
  | n + 1, code => dict (fld code width 0) :: readState dict width n (code >>> width)

theorem readState_map {α β : Type} (dict : Nat → α) (f : α → β) (width : Nat) (n code : Nat) :
    readState (fun i => f (dict i)) width n code = (readState dict width n code).map f := by
  induction n generalizing code with
  | zero => rfl
  | succ n ih => simp [readState, ih]

def rootCheck (pairs : List (Nat × Nat)) (f : Nat → List Nat → Bool)
    (ws : List Nat) (s : Nat) : Bool :=
  !coversP pairs s ws || f s ws

theorem lower_weaken {d T L L' : Nat} {roots : List Nat} (h : L' ≤ L)
    (prior : Lower d roots T L) : Lower d roots T L' :=
  fun p bank reaches available => h.trans (prior p bank reaches available)

def smallExcludes (d T : Nat) (pairs : List (Nat × Nat)) : Nat → List Nat → Bool
  | 0, ws => ws != [T &&& d]
  | s + 1, ws =>
    !coversP pairs (s + 1) ws ||
      !(nextD d (s + 2 - ws.length) ws (fun zs => !smallExcludes d T pairs s zs))

theorem smallExcludes_sound {d T : Nat} {pairs : List (Nat × Nat)}
    (hd : d &&& mask256 = d)
    (hp : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 &&
      !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true) :
    ∀ {s ws}, smallExcludes d T pairs s ws = true → ¬ RunD d (T &&& d) s ws := by
  intro s
  induction s with
  | zero =>
    intro ws hc hr
    have e := zero_done hr rfl
    simp [smallExcludes, e] at hc
  | succ s ih =>
    intro ws hc hr
    have cov := coversP_ok hd pairs hp hr
    have child := nextD_complete hr s rfl ws (List.Perm.refl ws)
      (fun zs => !smallExcludes d T pairs s zs) (by
        intro zs h
        cases he : smallExcludes d T pairs s zs with
        | false => rfl
        | true => exact (ih he h).elim)
    simp only [smallExcludes, cov, child, Bool.not_true, Bool.or_self] at hc
    contradiction

structure ExclusionData where
  dom : Nat
  goal : Nat
  roots : List Nat
  pairs : List (Nat × Nat)
  wireCount : Nat
  wireBits : Nat
  wordBits : Nat
  stateBits : Nat → Nat
  hintBits : Nat
  hashBits : Nat
  seed : Nat
  words : Nat → Nat
  firstTags : Nat → Nat
  secondTags : Nat → Nat
  stateCodes : Nat → Nat → Nat
  stateCounts : Nat → Nat
  stateHashes : Nat → Nat → Nat
  cutCounts : Nat → Nat
  cutHashes : Nat → Nat → Nat
  cutHints : Nat → Nat → Nat
  facts : List SliceFact
  symmetries : List (List (Nat × Nat))
  checkZeroCuts : Bool

def ExclusionData.stock (c : ExclusionData) : List Nat := c.roots.map (· &&& c.dom)
def ExclusionData.target (c : ExclusionData) : Nat := c.goal &&& c.dom
def ExclusionData.aRows (c : ExclusionData) : List Nat := c.pairs.map Prod.fst
def ExclusionData.bRows (c : ExclusionData) : List Nat := c.pairs.map Prod.snd
def ExclusionData.word (c : ExclusionData) (i : Nat) : Nat :=
  if i < c.wireCount then fld (c.words (i / 8)) c.wordBits (i % 8) else 0
def ExclusionData.tagA (c : ExclusionData) (i : Nat) : Nat :=
  fld (c.firstTags (i / 4)) c.pairs.length (i % 4)
def ExclusionData.tagB (c : ExclusionData) (i : Nat) : Nat :=
  fld (c.secondTags (i / 4)) c.pairs.length (i % 4)
def ExclusionData.tagsOK (c : ExclusionData) (i : Nat) : Bool :=
  (c.tagA i == projBit c.aRows (c.word i)) && (c.tagB i == projBit c.bRows (c.word i))
def ExclusionData.tagged (c : ExclusionData) (i : Nat) : Nat × Nat × Nat :=
  if i < c.wireCount then (c.word i, c.tagA i, c.tagB i) else (0, 0, 0)

private theorem projectZero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢
    rw [ih]
    rfl

theorem ExclusionData.tagged_eq (c : ExclusionData)
    (ht : ∀ i < c.wireCount, c.tagsOK i = true) (i : Nat) :
    c.tagged i = (c.word i, projBit c.aRows (c.word i), projBit c.bRows (c.word i)) := by
  by_cases hi : i < c.wireCount
  · have h := ht i hi
    simp only [ExclusionData.tagsOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [ExclusionData.tagged, hi, h.1, h.2]
  · simp [ExclusionData.tagged, ExclusionData.word, hi, projectZero]

def ExclusionData.code (c : ExclusionData) (s i : Nat) : Nat :=
  fld (c.stateCodes s (i / 32)) (c.stateBits s) (i % 32)
def ExclusionData.state (c : ExclusionData) (s i : Nat) : List Nat :=
  let code := c.code s i
  readState c.word c.wireBits (code &&& 15) (code >>> 4)
def ExclusionData.decorated (c : ExclusionData) (s i : Nat) : List (Nat × Nat × Nat) :=
  let code := c.code s i
  readState c.tagged c.wireBits (code &&& 15) (code >>> 4)
theorem ExclusionData.decorated_eq (c : ExclusionData)
    (ht : ∀ i < c.wireCount, c.tagsOK i = true) (s i : Nat) :
    c.decorated s i = (c.state s i).map (fun w => (w, projBit c.aRows w, projBit c.bRows w)) := by
  unfold ExclusionData.decorated ExclusionData.state
  rw [show c.tagged = _ from funext (c.tagged_eq ht)]
  exact readState_map c.word (fun w => (w, projBit c.aRows w, projBit c.bRows w)) _ _ _

def ExclusionData.stateHash (c : ExclusionData) (s i : Nat) : Nat :=
  fld (c.stateHashes s (i / 64)) c.hashBits (i % 64)
def ExclusionData.cutHash (c : ExclusionData) (s i : Nat) : Nat :=
  fld (c.cutHashes s (i / 64)) c.hashBits (i % 64)
def ExclusionData.stateIndex (c : ExclusionData) (s h : Nat) : Nat :=
  bsr (c.stateHash s) h 20 0 (c.stateCounts s)
def ExclusionData.cutIndex (c : ExclusionData) (s h : Nat) : Nat :=
  bsr (c.cutHash s) h 20 0 (c.cutCounts s)
def ExclusionData.loggedCut (c : ExclusionData) (s h : Nat) (ws : List Nat) : Bool :=
  let i := c.cutIndex s h
  decide (i < c.cutCounts s) && (c.cutHash s i == h) &&
     cutAt c.facts s ws (fld (c.cutHints s (i / 64)) c.hintBits (i % 64))

def ExclusionData.zeroCut (c : ExclusionData) (s : Nat) (ws : List Nat) : Bool :=
  c.facts.any (fun e => checkCutEntry e.1 e.2.1 e.2.2.2 s ws 0)

def ExclusionData.cut (c : ExclusionData) (s h : Nat) (ws : List Nat) : Bool :=
  c.loggedCut s h ws || (c.checkZeroCuts && c.zeroCut s ws)

def ExclusionData.SlicesValid (c : ExclusionData) : Prop :=
  ∀ e ∈ c.facts, e.1 &&& mask256 = e.1 ∧ e.1 &&& c.dom = e.1 ∧
    c.goal &&& e.1 = e.2.2.1 &&& e.1 ∧ isConstB e.1 e.2.2.1 = false ∧
    Lower e.1 e.2.1 e.2.2.1 e.2.2.2

theorem ExclusionData.cut_sound (c : ExclusionData) (hf : c.SlicesValid)
    {s ws} (hit : c.cut s (hk c.seed ws) ws = true) :
    ¬ RunD c.dom c.target s ws := by
  simp only [ExclusionData.cut, Bool.or_eq_true, Bool.and_eq_true] at hit
  rcases hit with hlog | ⟨_, hz⟩
  · simp only [ExclusionData.loggedCut, Bool.and_eq_true] at hlog
    exact cutAt_sound hf hlog.2
  · obtain ⟨e, he, hcheck⟩ := List.any_eq_true.1 hz
    obtain ⟨hd, hs, ht, hc, lower⟩ := hf e he
    exact checkCutEntry_sound hd hs ht hc lower 0 hcheck

def ExclusionData.permute (c : ExclusionData) (ws : List Nat) : List Nat :=
  pickMin 0 ws c.symmetries ws (hk 0 ws)
def ExclusionData.symmetriesOK (c : ExclusionData) : Bool :=
  c.symmetries.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms c.dom == c.dom) && (applyMoves ms c.target == c.target))

theorem ExclusionData.permute_ok (c : ExclusionData) (hsyms : c.symmetriesOK = true)
    {s ws} (h : RunD c.dom c.target s ws) : RunD c.dom c.target s (c.permute ws) :=
  pickMin_runD 0 ws h c.symmetries ws (hk 0 ws) hsyms h

def ExclusionData.check (c : ExclusionData) (s i : Nat) : Bool :=
  bar c.dom c.target c.pairs c.aRows c.bRows (maskP c.pairs.length)
    c.decorated c.state c.stateCounts c.stateHash c.stateIndex c.permute c.seed [] c.cut s i

def ExclusionData.root (c : ExclusionData) (s : Nat) : Bool :=
  rootCheck c.pairs (fun n ws =>
    let ws := c.permute ws
    c.cut n (hk c.seed ws) ws ||
      foundH c.state c.stateCounts c.stateHash c.stateIndex n (hk c.seed ws) ws) c.stock s

theorem ExclusionData.lower (c : ExclusionData) (L : Nat)
    (hd : c.dom &&& mask256 = c.dom)
    (hnc : isConstB c.dom c.goal = false)
    (hp : c.pairs.all (fun p => c.dom.testBit p.1 && c.dom.testBit p.2 &&
      !c.target.testBit p.1 && c.target.testBit p.2) = true)
    (hnd : c.stock.Nodup)
    (proper : ∀ zs ∈ c.stock.sublists, zs ≠ c.stock → unorientedCov c.pairs zs = false)
    (hsyms : c.symmetriesOK = true)
    (hf : c.SlicesValid)
    (tags : ∀ i < c.wireCount, c.tagsOK i = true)
    (checked : ∀ s ≤ L - 1, ∀ i < c.stateCounts s, c.check s i = true)
    (rootChecked : ∀ s, c.stock.length - 1 ≤ s → s < L → c.root s = true) :
    Lower c.dom c.roots c.goal L := by
  apply certifiedLower hd hnc hp hnd proper
  intro s hs h
  change RunD c.dom c.target s c.stock at h
  have hlen := run_len h
  have hcov := coversP_ok hd c.pairs hp h
  have hr := rootChecked s (by omega) hs
  simp only [ExclusionData.root, rootCheck, hcov, Bool.not_true, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hfound
  · exact c.cut_sound hf hcut (c.permute_ok hsyms h)
  · simp only [foundH, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hfound
    exact bar_all hd rfl rfl rfl (c.decorated_eq tags) hp (c.permute_ok hsyms) (c.cut_sound hf)
      checked s (by omega) _ hfound.1.1 (Run.perm hfound.2 (c.permute_ok hsyms h))
namespace Restriction0
def dom : Nat := 0x50505050505050505050505050505050
def goal : Nat := 0x50505050404040005040000040400000
def roots : List Nat := [272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (6, 22), (14, 30), (14, 78), (20, 22), (28, 30), (28, 60), (36, 100), (38, 54), (38, 102), (44, 60), (44, 108), (46, 62),
  (46, 110), (52, 54), (52, 60), (52, 116), (68, 100), (70, 78), (70, 86), (70, 102), (76, 78), (76, 108), (84, 86), (84, 116),
  (92, 94), (92, 124), (4, 22), (4, 30), (4, 54), (4, 60), (4, 62), (4, 78), (4, 86), (4, 94), (4, 100), (4, 102),
  (4, 108), (4, 110), (4, 116), (4, 124), (6, 126), (14, 126), (20, 126), (28, 126), (36, 126), (38, 126), (44, 126), (46, 126),
  (52, 126), (68, 126), (70, 126), (76, 126), (84, 126), (92, 126), (4, 126)]
def dictW : Nat → Nat
  | 0 => 0x808080008080800080808000808080010100000101000001010000010100000200020002000200020002000200020001010101010101010101010101010101000a000a000a000a000a000a000a000a000014140000141400001414000014140000000028282828000000002828282800000000000000005050505050505050
  | 1 => 0xa000a00080008000a000a00080008001400140000000000140014000000000028002000280020002800200028002000500000005000000050000000500000008080808080808080808080808080808101010101010101010100000101000002020202020202020000000000000000040404040000000004040404000000000
  | 2 => 0xa080a080a000a000a080a080a000a00141014101010101014101410101010102820280028202800282028002820280050400000504000005040000050400000a000a000a000a000a000a000a000a00140014001400140014001400000000002800280028002800280000002800000050005000500050000000000000000000
  | 3 => 0xa0a0a000a0a0a000a0a00000a0a0000141414001414140014001400140014002828202028282020282820202828202050500000505000005050000050500000a0a00000a0a00000000000000000000141400001010000014140000101000002828000000000000282800000000000050405040504050405040504050405040
  | 4 => 0xa0a0a0a080808080000000000000000141414141010000014141414101000002828282820002000282828282000200050505050000000005050505000000000a0a0a0a000000000a0a000000000000141414140000000014001400000000002828282800000000000000000000000050505000505050005050500050505000
  | 5 => 0xa0a0a0a0a0a0a0a0000000000000000141414141414000014141414141400002828282828280000282800002828000050505050500050005050505050005000a0a0a0a0a000a000a000a000a000a00141414141400140000000000000000002828282820202020282828282020202050505050404040404040404040404040
  | 6 => 0x2828282828282828282828280000000050505050505050505050000050500000a0a0a0a0a0a0a0a0a000a000a000a00141414141414141414000000140000002828282828282828202020202020202050505050505050504040000040400000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xae6bfff99fc3933bcffff0fc7f1ff07ffffff801fc1fffffc00ffff
  | 1 => 0x104000000300c000000000000000410000000c037b5cfffff1e678
  | 2 => 0x94600001c330e10000000380000200000007000000a00000001980
  | 3 => 0x1840000003c0c030000000078010450001800c1b20080003000030
  | 4 => 0x51940006603c6ca300000cc07801404000198001828000003300000
  | 5 => 0x51d40006603f6c138c0000387e1d4650001980f1b20080003000030
  | 6 => 0x600000078000000400000003800008000000070002ceb00033e1fb7
  | 7 => 0x72180007e1c070e328000fc078d9ad78001e77cdfb10c0003c0e038
  | 8 => 0x200000001c00003000000007800000000000000039ce0003f0fe3e
  | 9 => 0x80000001c000007c0000003ff000f90000007fe301f0000000ffc0
  | 10 => 0x51940006603c6ca000000cc000002f98000077fe384a300000e1987
  | 11 => 0x7c000007fe0000c7f0000f03ffe18860001e0701c29fa000330fff6
  | 12 => 0x7d940007fe3c6cf820000ffc00c1f518001ff8cc3be000003ff0000
  | 13 => 0x1ff80001ffffe03f0c0003ffe038
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x9a299b43920000f200ec551000001c6ab000f8000007c006abb
  | 1 => 0xfffe47baac713ffffc0d7510a26ffff9164890c0b0000d422a1c660
  | 2 => 0xfffe57babc733ffffcaf7578e67ffff95c0af08827fff2850083980
  | 3 => 0xffff65d664bc6dfffec188817883fffd175892d1b7fff826b004a32
  | 4 => 0xffff65d664bc6dfffecb8cc97893fffd975992f1b7fffb283321404
  | 5 => 0xffff75f674ff6dfffeeffdf9fefffffd9ffbb3f5fffff837f446abb
  | 6 => 0xffff8607890001ffff0dff13aaeffffe0394075507fffbbff7e7fbf
  | 7 => 0xffffe7ffedfd7fffffcfafdb78dbffff5ffef7ddfffffc37fc4eabb
  | 8 => 0xfffff8e553ffc1fffff18aa77d83ffffe0154caa07ffff3fff6febf
  | 9 => 0xffffff07ff2a89fffffdffb7ffeffffff7dddfffb7ffffc72a9ffe0
  | 10 => 0xfffffdd777beedfffffa0eee5513fffffffffffffffffffdfffbddf
  | 11 => 0xffffff07ff2a89fffffdffb7ffeffffffbff6fffdfffffefbbbfff6
  | 12 => 0xffffffd7ffbeedffffffafff7ddbfffffefffdeefffffffdfffbddf
  | 13 => 0x3ffffff9fffff27fffffffffffff
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0xbe550e27cb3ca41cea7163
  | 3, 0 => 0xbec716489c40b4ca480b4ce47cb4be45054be97174d2478b4be4346485c48b4be43074be57184a9c38b4
  | 4, 0 => 0xbe47172d6f91c3cb5ce47102d6f91d4c65d617132d6f9144cb5c64713256fa247135be46932d7291c4cb5be4718156fae470b5be47112d6f91c4c75bec70e2d6f91c4cb5be37132d6f95c4cb5be47122d7091c4cb5be47164d7491b4cb5be27132d6fb994cb5be479c2d6fb644cb5be47152d6f92030b5be47d32d6791c4cb5aa47132d6f91c4ca5
  | 4, 1 => 0x2f91c34b5be67132d6fa5c4c85
  | 5, 0 => 0xbe481c4cb602f91c4c4502f9132c2502f91c2c35be47132c96bec91c4cb6be475c4cb6be47132c3602f91c4cb5be471b4cb6be47132c86be47132c66cef91c4cb6be471340b6be47132c56be47132c06d2f91c4cb6c6f91c4cb602f7132c15be485c4cb6be471338b6d6f91c4cb6be471330b6bee91c4cb6be47184cb6be47132c26be47132c16be47132c46be991c4cb60247132c05be47194cb6
  | 6, 0 => 0x2f91c4cb5
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0xb854c27b9c8843a88c59f22c3a75c9a8
  | 3, 0 => 0xec524f7aec0773a4b8d5f450a1363d537c95fd9a5fde5952423f7e3a392411fe29950dda15dd4e3907c85a46075df1cf
  | 4, 0 => 0xff931c51fdc170baf5918adbf571ac54f1f4063ff0b56d4fedb7969ae2aea6f6de2f05d0dc037755d85ed8b4cdb08d2bcd7f4c71cc099565c396943ec2760bf5c00e73b0b93a77a1ae462494acffc133acf96bba9eb069938d8181e38c7bca1280a53419762de38864adf7ff501b6e034e2398324b749d814259505d24d115bf203adbfc09397d25027682af
  | 5, 0 => 0xec8a75d4db2fa991c5e65c92c31e83e7bcf48de4bb1602f7b426a0edafe8d701ae4624948e8123e28b24dddd85bda7e97adbdd33745045bb713aa6d970eb827469f3c903687e835760ca2c3a5cc00cad5963f23957ca02af5702a87e35feac932da29d9b2c09b2d920f9321b12f2e0f210a50ed40d8544830347cc28
  | 6, 0 => 0xae462494
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | _, _ => 0
def widthAt : Nat → Nat
  | 2 => 22
  | 3 => 28
  | 4 => 34
  | 5 => 40
  | 6 => 34
  | _ => 0
def NN : Nat → Nat
  | 2 => 4
  | 3 => 12
  | 4 => 35
  | 5 => 31
  | 6 => 1
  | _ => 0
def CN : Nat → Nat
  | _ => 0
def facts : List SliceFact := []
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 54, 6, 127, widthAt, 1, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  exact (List.not_mem_nil he).elim
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_0 : ∀ i, 0 ≤ i → i < 12 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_12 : ∀ i, 12 ≤ i → i < 24 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_24 : ∀ i, 24 ≤ i → i < 36 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_36 : ∀ i, 36 ≤ i → i < 48 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_48 : ∀ i, 48 ≤ i → i < 54 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 6 48 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 54 → dat.tagsOK i = true := (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 (range_split tagChecked_36 tagChecked_48)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 4 → dat.check 2 i = true :=
  span_ok (by decide +kernel : span (dat.check 2) 4 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 4 → dat.check 2 i = true := z2_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 12 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 12 → dat.check 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_24 : ∀ i, 24 ≤ i → i < 35 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 11 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 35 → dat.check 4 i = true := (range_split z4_0 (range_split z4_12 z4_24))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 31 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 7 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 31 → dat.check 5 i = true := (range_split z5_0 (range_split z5_12 z5_24))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 1 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → dat.check 6 i = true := z6_0
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, dat.check s i = true := by
  interval_cases s
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_4 : ∀ i, 4 ≤ i → i < 7 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 3 4 = true)
private theorem rootChecked : ∀ i, 4 ≤ i → i < 7 → dat.root i = true := rootChecked_4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 7 :=
  dat.lower 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Restriction0
namespace Restriction1
def dom : Nat := 0x55555555555555555555555555555555
def goal : Nat := 0x55555555444044005540000040400000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(106755252367353243439490072919770419280, 18, 22)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction1
namespace Restriction2
def dom : Nat := 0x8080000080800000808000008080000
def goal : Nat := 0x8080000080000000800000000000000
def roots : List Nat := [338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (27, 59), (27, 91), (51, 59), (51, 115), (83, 91), (83, 115), (19, 59), (19, 91), (19, 115), (27, 123), (51, 123), (83, 123),
  (19, 123)]
def rootAt (s : Nat) : Bool := smallExcludes dom goal pairs s xs
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_2 : ∀ i, 2 ≤ i → i < 4 → rootAt i = true :=
  span_ok (by decide +kernel : span (rootAt) 2 2 = true)
private theorem rootChecked : ∀ i, 2 ≤ i → i < 4 → rootAt i = true := rootChecked_2
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 4 := by
  apply certifiedLower (pairs := pairs) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro s hs hr
  have hlen := run_len hr
  change 3 ≤ s + 1 at hlen
  exact smallExcludes_sound (by decide +kernel) (by decide +kernel)
    (rootChecked s (by omega) hs) hr
end Restriction2
namespace Restriction3
def dom : Nat := 0x8080808080808080808080808080808
def goal : Nat := 0x8080808080008000800000000000000
def roots : List Nat := [338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(10675362343633157089965090588324265984, 43, 59)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction2.lower)
end Restriction3
namespace Restriction4
def dom : Nat := 0x88880000888800008888000088880000
def goal : Nat := 0x88880000888000008880000080800000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(170805797498130513439441449413188255744, 19, 23)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction2.lower)
end Restriction4
namespace Restriction5
def dom : Nat := 0x880088008800880088008800880088
def goal : Nat := 0x880088008000800080000000800000
def roots : List Nat := [320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (7, 23), (7, 71), (19, 23), (35, 99), (39, 55), (39, 103), (51, 55), (51, 115), (67, 71), (67, 99), (83, 87), (83, 115),
  (3, 23), (3, 55), (3, 71), (3, 87), (3, 99), (3, 103), (3, 115), (7, 119), (19, 119), (35, 119), (39, 119), (51, 119),
  (67, 119), (83, 119), (3, 119)]
def rootAt (s : Nat) : Bool := smallExcludes dom goal pairs s xs
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_3 : ∀ i, 3 ≤ i → i < 4 → rootAt i = true :=
  span_ok (by decide +kernel : span (rootAt) 1 3 = true)
private theorem rootChecked : ∀ i, 3 ≤ i → i < 4 → rootAt i = true := rootChecked_3
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 4 := by
  apply certifiedLower (pairs := pairs) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro s hs hr
  have hlen := run_len hr
  change 4 ≤ s + 1 at hlen
  exact smallExcludes_sound (by decide +kernel) (by decide +kernel)
    (rootChecked s (by omega) hs) hr
end Restriction5
namespace Restriction6
def dom : Nat := 0x888888880000000088888888
def goal : Nat := 0x888088800000000080800000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xf0f0f0f0f0f0f0f0, 60), (0xff00ff0000000000ff00ff00, 24), (0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction5.lower
end Restriction6
namespace Restriction7
def dom : Nat := 0x88888888888888888888888888888888
def goal : Nat := 0x88888888888088808880000080800000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (7, 23), (7, 71), (11, 75), (15, 31), (15, 79), (19, 23), (27, 31), (27, 59), (27, 91), (35, 99), (39, 55), (39, 103),
  (43, 59), (43, 107), (47, 63), (47, 111), (51, 55), (51, 59), (51, 115), (67, 71), (67, 75), (67, 99), (83, 87), (83, 91),
  (83, 115), (3, 23), (3, 31), (3, 55), (3, 59), (3, 63), (3, 71), (3, 75), (3, 79), (3, 87), (3, 91), (3, 99),
  (3, 103), (3, 107), (3, 111), (3, 115), (7, 127), (11, 127), (15, 127), (19, 127), (27, 127), (35, 127), (39, 127), (43, 127),
  (47, 127), (51, 127), (67, 127), (83, 127), (3, 127)]
def dictW : Nat → Nat
  | 0 => 0x8888888888008800888888888800880088888888000000008888888800000000888800008888000088880000888800008800880088008800880088008800880080808080808080808080808080808080008800880088008800880088008800880000000000000000888888888888888800000000000000008888000088880000
  | 1 => 0x8888888888888888888888880000000088888888888888880000000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xa2800000660df9a7fffffc388e7fffffc0ffffe21800000701e0
  | 1 => 0x1fb000003ffee0f8000001ff80143000038e03c0196000000f1dc
  | 2 => 0x1fc00003fffc00c000001f80000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xfffa9b724e63d8002692db4388c000007c06a9d2000003e0354e9
  | 1 => 0xffffededbffee7fffe0e49ffa03fff0c7f8eabd3fff65b492f1dc
  | 2 => 0x3ffffff3ffff2dfffffc1fcab16
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 4, 0 => 0x864305
  | 5, 0 => 0x87654369865436086532586543160654315
  | 6, 0 => 0x865435
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 4, 0 => 0x5a1a0d60
  | 5, 0 => 0xbb7aea859c4fc9ef6313c2df234baebf05fd4244
  | 6, 0 => 0x15ca0641
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xcd8c8f8f5fb0d8dc4c63ff0f15ca0641
  | 5, 0 => 0xffd34599d4c15cb9c769313ab179746ca94b85eb9b5fa1b5850e8ed67579441b6dcc3be66756c7955c26e745533478194eb0328a4367abed35713edf3326d8e12e702bb728c91d37231b2de615ca0641
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0xbc
  | 5, 0 => 0x5102701814
  | _, _ => 0
def widthAt : Nat → Nat
  | 4 => 24
  | 5 => 28
  | 6 => 24
  | _ => 0
def NN : Nat → Nat
  | 4 => 1
  | 5 => 5
  | 6 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 4
  | 5 => 20
  | _ => 0
def facts : List SliceFact := [(Restriction3.dom, Restriction3.roots, Restriction3.goal, 5), (Restriction4.dom, Restriction4.roots, Restriction4.goal, 5), (Restriction5.dom, Restriction5.roots, Restriction5.goal, 4), (Restriction6.dom, Restriction6.roots, Restriction6.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 10, 4, 128, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xff00ff0000000000ff00ff00, 24)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction3.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction4.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction5.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction6.lower⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_0 : ∀ i, 0 ≤ i → i < 10 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 10 0 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 10 → dat.tagsOK i = true := tagChecked_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 1 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → dat.check 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 5 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 5 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → dat.check 5 i = true := z5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 1 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → dat.check 6 i = true := z6_0
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, dat.check s i = true := by
  interval_cases s
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_4 : ∀ i, 4 ≤ i → i < 7 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 3 4 = true)
private theorem rootChecked : ∀ i, 4 ≤ i → i < 7 → dat.root i = true := rootChecked_4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 7 :=
  dat.lower 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Restriction7
namespace Restriction8
def dom : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def goal : Nat := 0xaaaaaaaaaaa0aaa0aa80000080800000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(181483929024500513847133123963609712776, 21, 23)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction7.lower)
end Restriction8
namespace Restriction9
def dom : Nat := 0xcccccccccccccccccccccccccccccccc
def goal : Nat := 0xccccccccccc0cc80ccc00000c0c00000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(181483929024500513847133123963609712776, 70, 71)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction7.lower)
end Restriction9
namespace Restriction10
def dom : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def goal : Nat := 0xf0f0f0f0e0e0e0a0f0c00000c0c00000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(213510504734706486878980145839540838560, 68, 69)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction10
namespace Restriction11
def dom : Nat := 0x4040000040400000404000004040000
def goal : Nat := 0x4040000040000000400000000000000
def roots : List Nat := [338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (26, 58), (26, 90), (50, 58), (50, 114), (82, 90), (82, 114), (18, 58), (18, 90), (18, 114), (26, 122), (50, 122), (82, 122),
  (18, 122)]
def rootAt (s : Nat) : Bool := smallExcludes dom goal pairs s xs
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_2 : ∀ i, 2 ≤ i → i < 4 → rootAt i = true :=
  span_ok (by decide +kernel : span (rootAt) 2 2 = true)
private theorem rootChecked : ∀ i, 2 ≤ i → i < 4 → rootAt i = true := rootChecked_2
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 4 := by
  apply certifiedLower (pairs := pairs) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro s hs hr
  have hlen := run_len hr
  change 3 ≤ s + 1 at hlen
  exact smallExcludes_sound (by decide +kernel) (by decide +kernel)
    (rootChecked s (by omega) hs) hr
end Restriction11
namespace Restriction12
def dom : Nat := 0x2020000020200000202000002020000
def goal : Nat := 0x2020000020000000200000000000000
def roots : List Nat := [338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction11.lower
end Restriction12
namespace Restriction13
def dom : Nat := 0x22220000222200002222000022220000
def goal : Nat := 0x22220000222000002200000000000000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(42701449374532628359860362353297063936, 81, 85)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction12.lower)
end Restriction13
namespace Restriction14
def dom : Nat := 0xaa000000aa000000aa000000aa0000
def goal : Nat := 0xaa000000a000000080000000800000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xcccc0000cccc0000cccc0000cccc, 14)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction5.lower
end Restriction14
namespace Restriction15
def dom : Nat := 0xaaaa000000000000aaaa0000
def goal : Nat := 0xaaa000000000000080800000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xcccc0000cccc0000cccc0000cccc, 14), (0xff00ff0000000000ff00ff00, 24)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction5.lower
end Restriction15
namespace Restriction16
def dom : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa0000
def goal : Nat := 0xaaaa0000aaa00000aa80000080800000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (19, 23), (21, 23), (21, 85), (25, 57), (25, 89), (27, 31), (27, 59), (27, 91), (29, 31), (29, 61), (29, 93), (49, 57),
  (49, 113), (51, 55), (51, 59), (51, 115), (53, 55), (53, 61), (53, 117), (81, 85), (81, 89), (81, 113), (83, 87), (83, 91),
  (83, 115), (17, 23), (17, 31), (17, 55), (17, 57), (17, 59), (17, 61), (17, 85), (17, 87), (17, 89), (17, 91), (17, 93),
  (17, 113), (17, 115), (17, 117), (19, 127), (21, 127), (25, 127), (27, 127), (29, 127), (49, 127), (51, 127), (53, 127), (81, 127),
  (83, 127), (17, 127)]
def dictW : Nat → Nat
  | 0 => 0xaaaa0000aaaa00000000000000000000aaaa0000aa000000aaaa0000aa000000aaaa000000000000aaaa000000000000aa000000aa000000aa000000aa000000a0a00000a0a00000a0a00000a0a000008888000088880000888800008888000000000000aaaa000000000000aaaa00000000000000000000aaaa0000aaaa0000
  | 1 => 0xaaaa0000aaaa0000aaaa000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x12400001c1c19248001c0e0e1e3fffffe01ffe7ffffe07ffff
  | 1 => 0x6000007e000007e000007fff81c000001fe0000e00000007f8
  | 2 => 0x1f00001fff800
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xfff27393c9c9fffa52fc1e1e30003e1b6016dc00007e036b6b
  | 1 => 0xffffe07f25253fffe7db7fff8fffc1e49fe923ff8e74924ff8
  | 2 => 0x3fffff9fffedc
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 5, 0 => 0x75432060743215875432676543260543205
  | 6, 0 => 0x754325
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 5, 0 => 0xa68d67f38a2d22027a9a6eb6282cd5050eabfa27
  | 6, 0 => 0x564c13b3
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xce3890929a9c1ad268896f0f564c13b30c48fb44
  | 5, 0 => 0xfc164012db19f5e6ae4e4958abeb39e983e9b95f564c13b33b2832652ee184092b3326f92a07b5711f5e285f1c24acdc1a4f360116c212501304517a07eb3eac06bfcd24062e3e5f047f1f070180b418
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x3104
  | 5, 0 => 0x201000a8900d3
  | _, _ => 0
def widthAt : Nat → Nat
  | 5 => 28
  | 6 => 24
  | _ => 0
def NN : Nat → Nat
  | 5 => 5
  | 6 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 5
  | 5 => 20
  | _ => 0
def facts : List SliceFact := [(Restriction13.dom, Restriction13.roots, Restriction13.goal, 5), (Restriction4.dom, Restriction4.roots, Restriction4.goal, 5), (Restriction12.dom, Restriction12.roots, Restriction12.goal, 4), (Restriction14.dom, Restriction14.roots, Restriction14.goal, 4), (Restriction15.dom, Restriction15.roots, Restriction15.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 9, 4, 128, widthAt, 3, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xff00ff0000000000ff00ff00, 24)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction13.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction4.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction12.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction14.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction15.lower⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_0 : ∀ i, 0 ≤ i → i < 9 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 9 0 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 9 → dat.tagsOK i = true := tagChecked_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 5 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 5 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → dat.check 5 i = true := z5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 1 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → dat.check 6 i = true := z6_0
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, dat.check s i = true := by
  interval_cases s
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_4 : ∀ i, 4 ≤ i → i < 7 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 3 4 = true)
private theorem rootChecked : ∀ i, 4 ≤ i → i < 7 → dat.root i = true := rootChecked_4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 7 :=
  dat.lower 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Restriction16
namespace Restriction17
def dom : Nat := 0xffff0000ffff0000ffff0000ffff0000
def goal : Nat := 0xffff0000eee00000ffc00000c0c00000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(226851449802204588161758175001890652160, 84, 85)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction16.lower)
end Restriction17
namespace Restriction18
def dom : Nat := 0x4040404040404040404040404040404
def goal : Nat := 0x4040404040004000400000000000000
def roots : List Nat := [338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(5337681171816578544982545294162132992, 42, 58)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction11.lower)
end Restriction18
namespace Restriction19
def dom : Nat := 0x2020202020202020202020202020202
def goal : Nat := 0x2020202020002000200000000000000
def roots : List Nat := [338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction18.lower
end Restriction19
namespace Restriction20
def dom : Nat := 0x22222222222222222222222222222222
def goal : Nat := 0x22222222222022202200000000000000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(42702100946941297375796029167908167712, 65, 69)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction19.lower)
end Restriction20
namespace Restriction21
def dom : Nat := 0x33333333333333333333333333333333
def goal : Nat := 0x33333333222022203300000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(45370982256125128461783280990902428194, 68, 69)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction20.lower)
end Restriction21
namespace Restriction22
def dom : Nat := 0x5050505050505050505050505050505
def goal : Nat := 0x5050505040004000500000000000000
def roots : List Nat := [272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(5337762618367662171974503645988520964, 72, 74)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction18.lower)
end Restriction22
namespace Restriction23
def dom : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal : Nat := 0xf0f0f0f0e000e000f00000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(13344406545919155429936259114971302410, 72, 73)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction22.lower)
end Restriction23
namespace Restriction24
def dom : Nat := 0x5000500050005000500050005000500
def goal : Nat := 0x5000500040004000500000000000000
def roots : List Nat := [272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (10, 74), (24, 56), (26, 58), (26, 90), (40, 56), (40, 104), (42, 58), (42, 106), (72, 74), (72, 104), (88, 90), (88, 120),
  (8, 56), (8, 58), (8, 74), (8, 90), (8, 104), (8, 106), (8, 120), (10, 122), (24, 122), (26, 122), (40, 122), (42, 122),
  (72, 122), (88, 122), (8, 122)]
def rootAt (s : Nat) : Bool := smallExcludes dom goal pairs s xs
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_3 : ∀ i, 3 ≤ i → i < 4 → rootAt i = true :=
  span_ok (by decide +kernel : span (rootAt) 1 3 = true)
private theorem rootChecked : ∀ i, 3 ≤ i → i < 4 → rootAt i = true := rootChecked_3
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 4 := by
  apply certifiedLower (pairs := pairs) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro s hs hr
  have hlen := run_len hr
  change 4 ≤ s + 1 at hlen
  exact smallExcludes_sound (by decide +kernel) (by decide +kernel)
    (rootChecked s (by omega) hs) hr
end Restriction24
namespace Restriction25
def dom : Nat := 0x55005500550055005500550055005500
def goal : Nat := 0x55005500440044005500000040000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(106339862280320740546729411157436682240, 26, 30)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction24.lower)
end Restriction25
namespace Restriction26
def dom : Nat := 0xf000f000f000f000f000f000f000f00
def goal : Nat := 0xf000f000e000e000f00000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(13292482785040092568341176394679585280, 72, 73)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction24.lower)
end Restriction26
namespace Restriction27
def dom : Nat := 0x30003000300030003000300030003000
def goal : Nat := 0x30003000200020003000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xf0f0f0f0f0f0f0f0, 60), (0xffff0000ffff0000, 48), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction5.lower
end Restriction27
namespace Restriction28
def dom : Nat := 0xf000f000f000f000f000f000f000f000
def goal : Nat := 0xf000f000e000e000f0000000c0000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(255215669472769777312150586777848037376, 28, 30)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction27.lower)
end Restriction28
namespace Restriction29
def dom : Nat := 0x30300000303000003030000030300000
def goal : Nat := 0x30300000202000003000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xcccc0000cccc0000cccc0000cccc, 14), (0xf0f0f0f0f0f0f0f0, 60), (0xff000000ff000000ff000000ff00, 8), (0xffff0000ffff0000, 48), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction5.lower
end Restriction29
namespace Restriction30
def dom : Nat := 0xf0f00000f0f00000f0f00000f0f00000
def goal : Nat := 0xf0f00000e0e00000f0c00000c0c00000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(256208696247195770159162174119782383616, 20, 22)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction29.lower)
end Restriction30
namespace Restriction31
def dom : Nat := 0xff000000ff000000ff000000ff000000
def goal : Nat := 0xff000000ee000000ff000000c0000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xcccccccc00000000cccccccc, 30), (0xf000f000f000f000f000f000f000f0, 4)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction30.lower
end Restriction31
namespace Restriction32
def dom : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa
def goal : Nat := 0xaa00aa00a000a00080000000800000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(706163147955254917693124995967352968, 21, 23)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction5.lower)
end Restriction32
namespace Restriction33
def dom : Nat := 0xff00ff0000000000ff00ff00
def goal : Nat := 0xee00ee0000000000c0000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xaa00aa00aa00aa00aa00aa00aa00aa, 7), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xff00ff0000000000ff00ff00, 24)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction32.lower
end Restriction33
namespace Restriction34
def dom : Nat := 0x3000300030003000300030003000300
def goal : Nat := 0x3000300020002000300000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction24.lower
end Restriction34
namespace Restriction35
def dom : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def goal : Nat := 0xff00ff00ee00ee00ff000000c0000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (9, 73), (10, 74), (11, 75), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (24, 56), (25, 57), (25, 89), (26, 30),
  (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (28, 30), (28, 60), (29, 31), (29, 61), (29, 93), (40, 56), (40, 104),
  (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110),
  (47, 63), (47, 111), (72, 73), (72, 74), (72, 104), (76, 77), (76, 78), (76, 108), (88, 89), (88, 90), (88, 120), (92, 93),
  (92, 94), (92, 124), (8, 30), (8, 31), (8, 56), (8, 57), (8, 58), (8, 59), (8, 60), (8, 61), (8, 62), (8, 63),
  (8, 73), (8, 74), (8, 75), (8, 77), (8, 78), (8, 79), (8, 89), (8, 90), (8, 91), (8, 93), (8, 94), (8, 104),
  (8, 105), (8, 106), (8, 107), (8, 108), (8, 109), (8, 110), (8, 111), (8, 120), (8, 124), (9, 127), (10, 127), (11, 127),
  (13, 127), (14, 127), (15, 127), (24, 127), (25, 127), (26, 127), (27, 127), (28, 127), (29, 127), (40, 127), (41, 127), (42, 127),
  (43, 127), (44, 127), (45, 127), (46, 127), (47, 127), (72, 127), (76, 127), (88, 127), (92, 127), (8, 127)]
def dictW : Nat → Nat
  | 0 => 0xff00ff00ff00ff000000000000000000ff00ff0000000000ff00ff0000000000ff000000ff000000ff000000ff000000f000f000f000f000f000f000f000f000cc00cc00cc00cc00cc00cc00cc00cc00aa00aa00aa00aa00aa00aa00aa00aa00
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x6007e000000000fc00000fffc015e1870000000038e3fc03e00f806619b00000000000f0f007e3d815555a0000000000333339c6cd
  | 1 => 0x78000000000000fff00000000001fe00000000000003fffc00000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xffffffe01f03fffc05555fffd43ffffff78638f0f8e3fc03e48f8ffffff9996db33492f0f02fe3dbfffffe5536daa892733339c6cd
  | 1 => 0xfffffffffffc00fffaaaa8492bfffffffff800ff2493fffd49300
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 6, 0 => 0x2c6886
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 6, 0 => 0x3c7df962
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 5, 0 => 0xffd571b6ed4c3803d467bb08ce38af7b99b2b7b8861a07ef65ccd1ff56bf5cdc3c7df96227caaced
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 5, 0 => 0x149502c1
  | _, _ => 0
def widthAt : Nat → Nat
  | 6 => 22
  | _ => 0
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def CN : Nat → Nat
  | 5 => 10
  | _ => 0
def facts : List SliceFact := [(Restriction25.dom, Restriction25.roots, Restriction25.goal, 5), (Restriction26.dom, Restriction26.roots, Restriction26.goal, 5), (Restriction28.dom, Restriction28.roots, Restriction28.goal, 5), (Restriction31.dom, Restriction31.roots, Restriction31.goal, 5), (Restriction33.dom, Restriction33.roots, Restriction33.goal, 5), (Restriction34.dom, Restriction34.roots, Restriction34.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 6, 3, 128, widthAt, 3, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction25.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction26.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction28.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction31.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction33.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction34.lower⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_0 : ∀ i, 0 ≤ i → i < 6 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 6 0 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 6 → dat.tagsOK i = true := tagChecked_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 1 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → dat.check 6 i = true := z6_0
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, dat.check s i = true := by
  interval_cases s
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · exact fun i hi => z6 i (Nat.zero_le i) hi
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_5 : ∀ i, 5 ≤ i → i < 7 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 2 5 = true)
private theorem rootChecked : ∀ i, 5 ≤ i → i < 7 → dat.root i = true := rootChecked_5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 7 :=
  dat.lower 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Restriction35
namespace Restriction36
def dom : Nat := 0xaaaaaaaa00000000aaaaaaaa
def goal : Nat := 0xaaa0aaa00000000080800000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xff00ff0000000000ff00ff00, 24)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction32.lower
end Restriction36
namespace Restriction37
def dom : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc
def goal : Nat := 0xcc00cc00c0008000c0000000c00000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(706163147955254917693124995967352968, 70, 71)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction5.lower)
end Restriction37
namespace Restriction38
def dom : Nat := 0xcccccccc00000000cccccccc
def goal : Nat := 0xccc0cc8000000000c0c00000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xf0f0f0f0f0f0f0f0, 60), (0xff00ff0000000000ff00ff00, 24), (0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction37.lower
end Restriction38
namespace Restriction39
def dom : Nat := 0xf0f0f0f000000000f0f0f0f0
def goal : Nat := 0xe0e0e0a000000000c0c00000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xaa00aa00aa00aa00aa00aa00aa00aa, 7), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xf0f0f0f0f0f0f0f0, 60), (0xff00ff0000000000ff00ff00, 24), (0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction37.lower
end Restriction39
namespace Restriction40
def dom : Nat := 0xffffffff0000000000000000
def goal : Nat := 0xeee0eea00000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xaaaaaaaa00000000aaaaaaaa, 31), (0xf0f00000f0f00000f0f00000f0f0, 12), (0xff00ff00ff00ff00, 56)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction25.lower
end Restriction40
namespace Restriction41
def dom : Nat := 0xffffffff00000000ffffffff
def goal : Nat := 0xeee0eea000000000c0c00000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (5, 69), (6, 22), (7, 23), (7, 71), (9, 73), (10, 74), (11, 75), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79),
  (18, 22), (19, 23), (20, 22), (21, 23), (21, 85), (25, 89), (26, 30), (26, 90), (27, 31), (27, 91), (28, 30), (29, 31),
  (29, 93), (65, 69), (65, 73), (66, 74), (67, 71), (67, 75), (68, 69), (70, 71), (70, 78), (70, 86), (72, 73), (72, 74),
  (76, 77), (76, 78), (81, 85), (81, 89), (82, 86), (82, 90), (83, 87), (83, 91), (84, 85), (84, 86), (88, 89), (88, 90),
  (92, 93), (92, 94), (0, 22), (0, 23), (0, 30), (0, 31), (0, 69), (0, 71), (0, 73), (0, 74), (0, 75), (0, 77),
  (0, 78), (0, 79), (0, 85), (0, 86), (0, 87), (0, 89), (0, 90), (0, 91), (0, 93), (0, 94), (5, 95), (6, 95),
  (7, 95), (9, 95), (10, 95), (11, 95), (13, 95), (14, 95), (15, 95), (18, 95), (19, 95), (20, 95), (21, 95), (25, 95),
  (26, 95), (27, 95), (28, 95), (29, 95), (65, 95), (66, 95), (67, 95), (68, 95), (70, 95), (72, 95), (76, 95), (81, 95),
  (82, 95), (83, 95), (84, 95), (88, 95), (92, 95), (0, 95)]
def dictW : Nat → Nat
  | 0 => 0xffffffff0000000000000000ffff000000000000ffff0000ff00ff0000000000ff00ff00f0f0f0f000000000f0f0f0f0cccccccc00000000ccccccccaaaaaaaa00000000aaaaaaaa
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x6183e1f800000f00f007f83fc1458c671c000033033c1c1cf8f0c58c7b60000003c0ee0f0fdb8285ad5b4000000cc037b3acdd
  | 1 => 0x7ffc000000000ffffff8000001f80ff80000003ffc001fff000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xfffffffff8fccf2af4b7f83fc3ffffffff1f8ff3573d3d5ff8fffffffffb6dafabcaee3f3fdbbfffffffdb6de95cd4f7b3acdd
  | 1 => 0xffffffffffff0ffffffcac2be7fffffffffc03fffc201fff506
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 6, 0 => 0x2c6886
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 6, 0 => 0x8fe3c9f1
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 5, 0 => 0xf07da970dc7e49f88fe3c9f156d1def05374dfd5
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 5, 0 => 0x2c7
  | _, _ => 0
def widthAt : Nat → Nat
  | 6 => 22
  | _ => 0
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def CN : Nat → Nat
  | 5 => 5
  | _ => 0
def facts : List SliceFact := [(Restriction36.dom, Restriction36.roots, Restriction36.goal, 5), (Restriction38.dom, Restriction38.roots, Restriction38.goal, 5), (Restriction39.dom, Restriction39.roots, Restriction39.goal, 5), (Restriction40.dom, Restriction40.roots, Restriction40.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 6, 3, 96, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction36.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction38.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction39.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction40.lower⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_0 : ∀ i, 0 ≤ i → i < 6 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 6 0 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 6 → dat.tagsOK i = true := tagChecked_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 1 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → dat.check 6 i = true := z6_0
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, dat.check s i = true := by
  interval_cases s
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · exact fun i hi => z6 i (Nat.zero_le i) hi
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_5 : ∀ i, 5 ≤ i → i < 7 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 2 5 = true)
private theorem rootChecked : ∀ i, 5 ≤ i → i < 7 → dat.root i = true := rootChecked_5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 7 :=
  dat.lower 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Restriction41
namespace Restriction42
def dom : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal : Nat := 0xff00ff00e000a000c0000000c00000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(882703934944068647116406244959191210, 68, 69)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction32.lower)
end Restriction42
namespace Restriction43
def dom : Nat := 0xffff0000000000000000
def goal : Nat := 0xeea00000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def moves : List (Nat × Nat) := [(0xaaaa0000aaaa0000aaaa0000aaaa, 15), (0xf0f0f0f000000000f0f0f0f0, 28), (0xff00ff00ff00ff00, 56), (0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction24.lower
end Restriction43
namespace Restriction44
def dom : Nat := 0xffff000000000000ffff
def goal : Nat := 0xeea00000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(1208907372870555465154560, 5, 69)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction43.lower)
end Restriction44
namespace Restriction45
def dom : Nat := 0xffff0000ffff0000ffff0000ffff
def goal : Nat := 0xffff0000eea00000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(5192217630372313364474373467013120, 64, 96)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction44.lower)
end Restriction45
namespace Restriction46
def dom : Nat := 0xffff0000ffff0000000000000000
def goal : Nat := 0xffff0000eea00000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(5192217630372313364192902785269760, 64, 96)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction43.lower)
end Restriction46
namespace Restriction47
def dom : Nat := 0xffffffffffffffff0000000000000000
def goal : Nat := 0xffffffffeee0eea00000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(340277174703306882224190799899808235520, 70, 86)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction46.lower)
end Restriction47
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xffffffffeee0eea0ffc00000c0c00000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (5, 69), (6, 22), (7, 23), (7, 71), (9, 73), (10, 74), (11, 75), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79),
  (18, 22), (19, 23), (20, 22), (21, 23), (21, 85), (24, 56), (25, 57), (25, 89), (26, 30), (26, 58), (26, 90), (27, 31),
  (27, 59), (27, 91), (28, 30), (28, 60), (29, 31), (29, 61), (29, 93), (32, 96), (33, 97), (34, 98), (35, 99), (36, 100),
  (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59),
  (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 56), (48, 112), (49, 57),
  (49, 113), (50, 54), (50, 58), (50, 114), (51, 55), (51, 59), (51, 115), (52, 54), (52, 60), (52, 116), (53, 55), (53, 61),
  (53, 117), (64, 96), (65, 69), (65, 73), (65, 97), (66, 74), (66, 98), (67, 71), (67, 75), (67, 99), (68, 69), (68, 100),
  (70, 71), (70, 78), (70, 86), (70, 102), (72, 73), (72, 74), (72, 104), (76, 77), (76, 78), (76, 108), (80, 112), (81, 85),
  (81, 89), (81, 113), (82, 86), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (84, 85), (84, 86), (84, 116), (88, 89),
  (88, 90), (88, 120), (92, 93), (92, 94), (92, 124), (0, 22), (0, 23), (0, 30), (0, 31), (0, 54), (0, 55), (0, 56),
  (0, 57), (0, 58), (0, 59), (0, 60), (0, 61), (0, 62), (0, 63), (0, 69), (0, 71), (0, 73), (0, 74), (0, 75),
  (0, 77), (0, 78), (0, 79), (0, 85), (0, 86), (0, 87), (0, 89), (0, 90), (0, 91), (0, 93), (0, 94), (0, 96),
  (0, 97), (0, 98), (0, 99), (0, 100), (0, 101), (0, 102), (0, 103), (0, 104), (0, 105), (0, 106), (0, 107), (0, 108),
  (0, 109), (0, 110), (0, 111), (0, 112), (0, 113), (0, 114), (0, 115), (0, 116), (0, 117), (0, 120), (0, 124), (5, 127),
  (6, 127), (7, 127), (9, 127), (10, 127), (11, 127), (13, 127), (14, 127), (15, 127), (18, 127), (19, 127), (20, 127), (21, 127),
  (24, 127), (25, 127), (26, 127), (27, 127), (28, 127), (29, 127), (32, 127), (33, 127), (34, 127), (35, 127), (36, 127), (37, 127),
  (38, 127), (39, 127), (40, 127), (41, 127), (42, 127), (43, 127), (44, 127), (45, 127), (46, 127), (47, 127), (48, 127), (49, 127),
  (50, 127), (51, 127), (52, 127), (53, 127), (64, 127), (65, 127), (66, 127), (67, 127), (68, 127), (70, 127), (72, 127), (76, 127),
  (80, 127), (81, 127), (82, 127), (83, 127), (84, 127), (88, 127), (92, 127), (0, 127)]
def dictW : Nat → Nat
  | 0 => 0xffff00000000ffffffff0000000000000000ffffffffffffffff0000000000000000ffffffff000000000000000000000000ffff0000ffff00000000000000000000ff00ff00ff00ff000000000000000000f0f0f0f0f0f0f0f00000000000000000cccccccccccccccc000000000000000000000000ffffffff
  | 1 => 0x3333ffff000000003333ffff000000003333333300000000ffffffff000000000fff0fff000000000fff0fff000000000f0fffff000000000f0fffff000000000f0f0f0f00000000ffffffff0000000000ffffff0000000000ffffff0000000000ff00ffffffffffffffffff0000000000ff00ff00000000ffffffff
  | 2 => 0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000000000000000000055555555ffffffffffffffff000000005555555500000000ffffffff0000000055550000ffff0000ffff00000000000044444444cccccccccccccccc000000003f3f3f3f000000003f3f3f3f0000000033ff33ff0000000033ff33ff
  | 3 => 0xffff0000ffff0000ffff0000ffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ff00ff0000000000ffffffff000000000000000000000000ffff000000000000ffff000000000000ff00ff0000000000ff00ff0000000000f0f0f0f000000000f0f0f0f000000000cccccccc00000000cccccccc
  | 4 => 0xffffff00ffffff00ffffff00ffffff00ffffff00ffffff000000000000000000ff00ff00ff00ffffffffffffffffff00ff00ff00ff00ffff00ff00ff00ff0000ff00ff00ff00ff00ff00ffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff000000ff0000ffff0000ffff00000000ffff0000ffffffffffffffffffff
  | 5 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0aaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000aaaaaaaaaaaaaaaa000000000000000055555555555555555555555555555555333333333333333333333333333333330f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  | 6 => 0xcccccccc888888880000000000000000cccccccc00000000ffffffffffffffffcccccccc00000000cccccccc00000000cccc0000cccc0000ffffffffffffffffcccc0000cccc0000cccc0000cccc0000cc00cc00cc00cc00ffffffffffffffffcc00cc00cc00cc00cc00cc00cc00cc00c0c0c0c0c0c0c0c0ffffffffffffffff
  | 7 => 0xeeeeaaaaeeeeaaaacccc0000cccc0000eeaaeeaaeeaaeeaacc00cc00cc00cc00e0e0a0a0e0e0a0a0c0c00000c0c00000cccccccccccccccccccccccccccccccccccccccccccccccccccccccc00000000ccccccccccccccccc0c0c0c0c0c0c0c0cccccccccccccccc0000000000000000cccccccc88888888cccccccc00000000
  | 8 => 0xf0f0f0f000000000fffffffffffffffff0f0f0f000000000f0f0f0f000000000f0f00000f0f00000fffffffffffffffff0f00000f0f00000f0f00000f0f00000f000f000f000f000fffffffffffffffff000f000f000f000f000f000f000f000eeeeeeeeeeeeeeeecccccccccccccccceeeeeeeeaaaaaaaacccccccc00000000
  | 9 => 0xfafafafaaaaaaaaaf0f0f0f000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0a0a0f0f00000f0f00000f0f0f0f0e0e0e0e0c0c0c0c0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f000000000f0f0f0f0a0a0a0a00000000000000000
  | 10 => 0xfcfcccccfcfcccccf0f00000f0f00000fcfcccccf0f00000fcfcccccf0f00000fcf0fcf0fcf0fcf0cc00cc00cc00cc00fcf0fcf0cc00cc00fcf0fcf0cc00cc00fcf0cc00fcf0cc00fcf0cc00fcf0cc00fcccfcccfcccfcccf000f000f000f000fcccfcccf000f000fcccfcccf000f000fcccf000fcccf000fcccf000fcccf000
  | 11 => 0xff000000ff000000ffffffffffffffffff000000ff000000ff000000ff000000ff000000ff0000000000000000000000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0cccccccc00000000fcfcfcfcccccccccf0f0f0f000000000fcfcf0f0fcfcf0f0cccc0000cccc0000fcfcf0f0cccc0000fcfcf0f0cccc0000
  | 12 => 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff0000000000ff00ff00ff00ff00ff00000000000000ff00ff00ff00ff000000000000000000ff00ff00aa00aa00ff00ff0000000000ff00ff00aa00aa000000000000000000ff00ff0000000000ffffffffffffffffff00ff0000000000ff00ff0000000000
  | 13 => 0xffccccccffccccccff000000ff000000ffccccccff000000ffccccccff000000ffc0ffc0ffc0ffc0c0c0c0c0c0c0c0c0ffc0ffc0c0c0c0c0ffc0ffc0c0c0c0c0ffc0c0c0ffc0c0c0ffc0c0c0ffc0c0c0ffaaffaaaaaaaaaaff00ff0000000000ff00ffffff00ffff0000ffff0000ffffff00ff00ff00ff00ffffffffffffffff
  | 14 => 0xfff0ff00f0f00000fff0ff00f0f00000fff0f0f0fff0f0f0ff000000ff000000fff0f0f0ff000000fff0f0f0ff000000ffeeffeeeeeeeeeeffccffccccccccccffccffccff00ff00cccccccc00000000ffccffccccccccccff00ff0000000000ffccff00ffccff00cccc0000cccc0000ffccff00cccc0000ffccff00cccc0000
  | 15 => 0xffff000000000000ffffffffffffffffffff000000000000ffff000000000000fff0fff0fff0fff0fff0fff0f0f0f0f0fff0fff0fff0fff0f0f0f0f0f0f0f0f0fff0fff0ffa0ffa0ff00ff00ff00ff00fff0fff0ff00ff00f0f0f0f000000000fff0fff0f0f0f0f0ff00ff0000000000fff0ff00fff0ff00f0f00000f0f00000
  | 16 => 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff000000000000ffff0000ffff0000ff000000ff000000ffff0000ffff00000000000000000000ffff0000ff000000ffff0000ff000000ffff0000c0c00000ffff0000c0c00000ffff0000aaaa0000ffff000000000000ffff0000aaaa00000000000000000000
  | 17 => 0xffffccccccccccccffff000000000000ffffcc00ffffcc00cc00cc00cc00cc00ffffcc00cc00cc00ffffcc00cc00cc00ffffc0c0ffffc0c0c0c0c0c0c0c0c0c0ffffc0c0c0c0c0c0ffffc0c0c0c0c0c0ffffaaaaffffaaaaffff0000ffff0000ffffaaaaeaeaaaaaffff0000c0c00000ffffaaaaaaaaaaaaffff000000000000
  | 18 => 0xffffff00ff00ff00ffff000000000000fffff0f0ffffa0a0ffff0000ffff0000fffff0f0ffff0000f0f0f0f000000000fffff0f0f0f0f0f0ffff000000000000fffff000fffff000f000f000f000f000fffff000f000f000fffff000f000f000ffffccccffffccccffffccccffffccccffffccccffff0000cccccccc00000000
  | 19 => 0xffffffff00000000ffffffff00000000ffffffff00000000ffff000000000000ffffffff00000000ff00ff0000000000ffffffff00000000ff00000000000000ffffffff000000000000000000000000ffffff00ffffff00ffff0000ffff0000ffffff00ffffff00ff00ff00ff00ff00ffffff00ffff0000ff00ff0000000000
  | 20 => 0xffffffffaaaaaaaa0000000000000000ffffffff00ff00ffffffffff00ff00ffffffffff00ff00ff00ff00ff00ff00ffffffffff00ff00ff0000000000000000ffffffff0000ffff0000ffff0000ffffffffffff00000000ffffffffffffffffffffffff00000000ffffffffffff0000ffffffff00000000ffffffffff00ff00
  | 21 => 0xffffffffaaaaaaaaff00ff00aa00aa00ffffffffaaaaaaaaff000000aa000000ffffffffaaaaaaaaf0f00000a0a00000ffffffffaaaaaaaaf000f000a000a000ffffffffaaaaaaaacccc000088880000ffffffffaaaaaaaacc00cc0088008800ffffffffaaaaaaaac0c0c0c080808080ffffffffaaaaaaaa00ff00ff00aa00aa
  | 22 => 0xffffffffcc00cc00cc00cc00cc00cc00ffffffffcc00cc000000000000000000ffffffffc0c0c0c0ffffffffc0c0c0c0ffffffffc0c0c0c0c0c0c0c0c0c0c0c0ffffffffc0c0c0c00000000000000000ffffffffaaaaaaaaffffffffffffffffffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffff00000000
  | 23 => 0xffffffffeeaaeeaaffffffffcc00cc00ffffffffeeaaeeaacc00cc00cc00cc00ffffffffeeaaeeaa0000000000000000ffffffffccccccccffffffff00000000ffffffffcccc0000ffffffffcccc0000ffffffffcccc0000cccc0000cccc0000ffffffffcccc00000000000000000000ffffffffcc00cc00ffffffffcc00cc00
  | 24 => 0xfffffffff000f000f000f000f000f000fffffffff000f0000000000000000000ffffffffeeeeeeeeccccccccccccccccffffffffeeeeeeee0000000000000000ffffffffeeeeaaaaffffffffeeeeaaaaffffffffeeeeaaaaffffffffcccc0000ffffffffeeeeaaaacccc0000cccc0000ffffffffeeaaeeaaffffffffeeaaeeaa
  | 25 => 0xffffffffff0000000000000000000000fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0ffffffff00000000fffffffff0f0f0f00000000000000000fffffffff0f00000fffffffff0f00000fffffffff0f00000f0f00000f0f00000fffffffff0f000000000000000000000fffffffff000f000fffffffff000f000
  | 26 => 0xffffffffffaaffaaff00ff00ff00ff00ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffff00000000ffffffffff00ff00ff00ff00ff00ff00ffffffffff00ff000000000000000000ffffffffff000000ffffffffff000000ffffffffff000000ffffffff00000000ffffffffff000000ff000000ff000000
  | 27 => 0xffffffffffffffff00ff00ff00ff00ffffffffffffffffff0000000000000000ffffffffffffff00ffff0000ffff0000ffffffffffffaaaaffff0000ffff0000ffffffffffff0000ffffffffff000000ffffffffffff0000ffffffff00000000fffffffffff0fff0f0f0f0f0f0f0f0f0ffffffffffaaffaaffffffffff00ff00
  | 28 => 0xfffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffff0f0f0f000000000fffffffffffffffff0f00000f0f00000fffffffffffffffff000f000f000f000ffffffffffffffffcccccccc00000000ffffffffffffffffcccc0000cccc0000ffffffffffffffffcc00cc00cc00cc00ffffffffffffffffc0c0c0c0c0c0c0c0
  | 29 => 0xffffffffffffffffffffffff00000000ffffffffffffffffffff000000000000ffffffffffffffffff00ff00ff00ff00ffffffffffffffffff00ff0000000000ffffffffffffffffff000000ff000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x3fc03f0fc0000000000000000000000000001fffe007ffe0ff00000c3c3c30ce3800000000000000000000001f801fe01f87c01cf8f0000333330c3db00000000000000000000000007e1e1e1e603f03f6e8000000003fffffffffffffffffe000000000000000000007fffffff
  | 1 => 0x80ff000003fffffffffffffffffe00003ffffe00000000007fffffff8000fffffffffffffffffffffffe0000000001ffffffffffffffffff0000fffffc0000000000000000000000000001ffffffffff800000000000fc0003ff00000000000000000000000001fffe0000007ffff000
  | 2 => 0xaf4f000003fffffffffffffffffe38ffc703fe00000000007fffffff9fff0000000ffffffffffffffffe07fffffffe00000000000001ffff9f3ffffffffffffffffffffffffe07ffc0ffffffffffffffffffffff9f3f000003fffffffffffffffffe07ffc0fffe00000000007fffffff
  | 3 => 0xf3ff0000033cffffffffffffffffff03fffffe00000000007c0fcffff3d3000003ffffffffffffffffffff03ff0c1e00000000007fffffffbf7f000000ff1ffffffffffffffe3fffc7fffe000000000003fff07fafff000000f3fffffffffffffffe38fffffffe000000000003fe3fff
  | 4 => 0x7500fc0003ff0000000000000001ff1c400001fffe0000007ffff0000424333330c3db00000000000000001c00f06007e1e1e1e603f03f6effdf000003ff3cffffffffffffffffffff0ffe00000000007ffff0f1ffff0000033f27fffffffffffffffffffffffe00000000007c0ff09f
  | 5 => 0xa0a000002aab68000000000000000e380039c0000000000738dacdd0a0a00000000000000000000000000e380039c000000000000000000f5f5ffffffffffffffffffffffffff1c7ffc63fffffffffffffffffff5f5000003ffffffffffffffffffff1c7ffc6200000000007fffffff
  | 6 => 0x7f00000003ff0000000000000001ffffc0000000000000007ffff00060c0000003f0fc00000000000001f8003f000000000000007ffe0ff050b00000030ce380000000000001c70038fc0000000000007c01cf8f0c2c000000c3db0000000000000000fc00f3e0000000000003f03f6e
  | 7 => 0x80ff03fffc00fffffffffffffffe00003ffffe0001ffffff80000fffffff000003fffffffffffffffffffffffffffe00000000007fffffff7fff000003f0fc00000000000001fffffffffe00000000007ffe0ff07fff000000000000000000000001fffffffffe000000000000000000
  | 8 => 0x9f3ffc03fffffffffffffffffffe07ffc0fffffffe0001ffffffffff9f3ffc03fc0f03fffffffffffffe07ffc0fffffffe0001ff8001f00f1f00fc0003ff000000000000000007ffc00001fffe0000007ffff00080fffffffffffffffffffffffffe00003fffffffffffffffffffffff
  | 9 => 0x9ffffffffc0ffffffffffffffffe07ffffffffffffffffff8001ffff1fff00000000000000000000000007fffffffe0000000000000000009f3ffffffffffffffffffffffffe07ffc0ffffffffffffffffffffff1f3f03fc03f0fc0000000000000007ffc0fffe0001fffe007ffe0ff0
  | 10 => 0xa0a00000000000000000000000000e380039c000000000000000000f5f555555555497fffffffffffffff1c7ffc6238e666666a8c725322f3d3cccccf3c24ffffffffffffffff03ff0c1ff81e1e1e19fc0fc091af4f3c3c3cf31c7ffffffffffffe38ffc703fe07fe01fe0783fe3070
  | 11 => 0x2003030000c300000000000000000000f0000001e001e000000f0e8a0afffffffffffffffffffffffe00e380039dffffffffffffffffff0a0aaaaaaaaab68000000000000000e380039dc719999995738dacdd0a0aaaaaa800000000000000000000e380039dc71999999500000000
  | 12 => 0xc00300000c3000000000000000000fc00000007e000000003f030008000fffffffffffffffffffffffe0000000001ffffffffffffffffff0000033000c0d80000000000000000000000000001e1e00003f00f608020fffffffffffffffffffffffe000000f001ffffffffffffffffff
  | 13 => 0x80800000000000000000000000000e00003800000000000000000008000fffffffffffffffffffffffe0000000001ffffffffffffffffff0000333330000000000000000000000000000007e1e1e1e6000000008c00fffffffffffffffffffffffe00fc000001ffffffffffffffffff
  | 14 => 0xc2c33333000000000000000000000fc00f3e007e1e1e1e6000000000c2c03030000c30000000000000000fc00f3e00001e001e000000f0e0c2c00000000000000000000000000fc00f3e0000000000000000000080833333000000000000000000000e000038007e1e1e1e600000000
  | 15 => 0xe0a300000c3000000000000000000ff80039c07e000000003f030000a0a033000c0d80000000000000000e380039c0001e1e00003f00f60000000000000000000000000000000000000000000000000000000000c2c333330c3db0000000000000000fc00f3e007e1e1e1e603f03f6e
  | 16 => 0xc080ffffffffffffffffffffffffc000380001ffffffffffffffffff408003c00300e000000000000001c0003800000001fe00007c000f800e2e333330c3db0000000000000000ff80f3fc07e1e1e1e603f03f6e0a0a33333000000000000000000000e380039c07e1e1e1e600000000
  | 17 => 0x8000fffffffffffffffffffffffe0000000001ffffffffffffffffff0000c3c3c00000000000000000000000000001f801fe01f800000000d000ffffffffffffffffffffffffc700000001ffffffffffffffffff5000c000030c0000000000000001c700000001f8000000007c01c000
  | 18 => 0x5000c000030c0000000000000001c700000001f8000000007c01c000002003030000c300000000000000000000f0000001e001e000000f0e0000c3c3c00000000000000000000000000001f801fe01f80000000000000000000000000000000000000000000000000000000000000000
  | 19 => 0xa0ac3c3c000000000000000000000e380039df801fe01f80000000050b0c3c3c30ce380000000000001c70038fc01f801fe01f87c01cf8f50b0c3c3c0000000000000000001c70038fc01f801fe01f80000000050b0000000000000000000000001c70038fc00000000000000000000
  | 20 => 0x5000c33003ccd800000000000001c700000001f801e1e0007ff1cf604cac03c00300e000000000000001c0fc38f3e00001fe00007c000f80408033f33300e000000000000001c00038000007e1ffe1e67c000f804c8033c003c3e000000000000001c0fc38000007e1fe00007ff03f80
  | 21 => 0x5c2cc000030c0000000000000001c7fc00f3e1f8000000007c01c0005000f333330c0000000000000001c700000001ffe1e1e1e67c01c00050b0033000c0d800000000000001c70038fc000001e1e00003f00f600000c3f3c0c0d8000000000000000000000001f801ffe1f803f00f60
  | 22 => 0x50b0333330000000000000000001c70038fc0007e1e1e1e6000000000c2cc3c3c000000000000000000000fc00f3e1f801fe01f8000000005cb0300000c30000000000000001c7fc38fc0007e000000003f030000c00f3c3c0c3000000000000000000fc000001ffe1fe01f803f03000
  | 23 => 0xe000fffffffffffffffffffffffff800000001ffffffffffffffffff6000000003f00000000000000001f80000000000000000007ffe00006000000000000000000000000001f8000000000000000000000000005cbcf3f3f3cffb80000000000001c7fc38ffe1ffe1ffe1fe7ff1ffef
  | 24 => 0x3fc0000000000000000000000000000000001fffe0000000000000000000000000000000000000000000000000000000000000000008000fffffffffffffffffffffffe0000000001ffffffffffffffffff000003fc0000000000000000000000000000000001fffe0000000000
  | 25 => 0x60c003fc03f0fc00000000000001f8003f00000001fffe007ffe0ff060c003fc00000000000000000001f8003f00000001fffe000000000060c0000000000000000000000001f8003f000000000000000000000060c0000000000000000000000001f8003f0000000000000000000000
  | 26 => 0x6020030303f0c300000000000001f80000f0000001e001e07ffe0f0e0a0a03fc0000000000000000000000e380039c0001fffe0000000000e0ff03fffc00fffffffffffffffff8003ffffe0001ffffff80000fffe0c0fffffffffffffffffffffffff8003f0001ffffffffffffffffff
  | 27 => 0x6c2c000003f00000000000000001f8fc00f3e000000000007ffe00006000333333f00000000000000001f80000000007e1e1e1e67ffe000060e003030000c300000000000001f8003ff0000001e001e000000f0e002003ff0000c300000000000000000000f0000001ffffe000000f0e
  | 28 => 0x60c0333330000000000000000001f8003f000007e1e1e1e6000000000c2c03fc0000000000000000000000fc00f3e00001fffe00000000006cc0300000c30000000000000001f8fc3f000007e000000003f030000c0033fc00c3000000000000000000fc00000007e1fffe0003f03000
  | 29 => 0x5000c3fc030c0000000000000001c700000001f801fffe007c01c00070b0000003f00000000000000001ff0038fc0000000000007ffe00006000c3c3c3f00000000000000001f800000001f801fe01f87ffe00000e2e33ff30c3db0000000000000000ff80f3fc07e1ffffe603f03f6e
  | 30 => 0x60c003fc03f0fc00000000000001f8003f00000001fffe007ffe0ff060c0c3c3c0000000000000000001f8003f0001f801fe01f80000000050b003fc00000000000000000001c70038fc000001fffe000000000070c0c000030c0000000000000001ff003f0001f8000000007c01c000
  | 31 => 0x8000fffffffffffffffffffffffe0000000001ffffffffffffffffff0000fc00000000000000000000000000000001fffe0000000000000070f0c3ffc30ce380000000000001ff003ffc01f801fffff87c01cf8f70f0c3c3c30ce380000000000001ff003ffc01f801fe01f87c01cf8f
  | 32 => 0x6000fc0003f00000000000000001f800000001fffe0000007ffe00000000fc00000000000000000000000000000001fffe000000000000000a00fc000000000000000000000000e3800001fffe000000000000000a0000000000000000000000000000e3800000000000000000000000
  | 33 => 0x7f00fc0003ff0000000000000001ffffc00001fffe0000007ffff0007f00fc0000000000000000000001ffffc00001fffe000000000000007f00000003f00000000000000001ffffc0000000000000007ffe00007f00000000000000000000000001ffffc00000000000000000000000
  | 34 => 0x20ff030000c300000000000000000000f001ffffe001e000000f0e7f0afc0003ff0000000000000001ffffc0039dfffe0000007ffff0000a0afc000000000000000000000000e380039dfffe000000000000000a0afc000000000000000000000000e380039dfffe00000000000000
  | 35 => 0xc2cfc000000000000000000000000fc00f3e1fffe000000000000007f00033000c0d800000000000001ffffc000000001e1e00003f00f600000ff3000c0d8000000000000000000000001ffffe1e00003f00f607f2003030000c300000000000001ffffc0f0000001e001e000000f0e
  | 36 => 0x7f8003c00300e000000000000001fffff800000001fe00007c000f804080ffc00300e000000000000001c000380001fffffe00007c000f807f2cff3333ffdb00000000000001ffffc0f3e1ffffe1e1e67fffff6e7f00333330000000000000000001ffffc0000007e1e1e1e600000000
  | 37 => 0x60c0fc0000000000000000000001f8003f0001fffe000000000000007f00fc0003ff0000000000000001ffffc00001fffe0000007ffff0007f00c3c3c0000000000000000001ffffc00001f801fe01f80000000050b0fc0000000000000000000001c70038fc01fffe00000000000000
  | 38 => 0x7fc0fc0003ff0000000000000001ffffff0001fffe0000007ffff0007fc003fc03f0fc00000000000001ffffff00000001fffe007ffe0ff07f0003fc00000000000000000001ffffc000000001fffe0000000000
  | 39 => 0xfffffc0000000000000000000000000001ffffffffff800000000000fc00000000000000000000000000000001fffe00000000000000000003fc0000000000000000000000000000000001fffe000000000000000000000000000000000000000000000000000000000000000000
  | 40 => 0x80ff03fffc00fffffffffffffffe00003ffffe0001ffffff80000fff8000fffffffffffffffffffffffe0000000001ffffffffffffffffff0000ffffffff00000000000000000000000001fffffffffffffff0000000fffffff0fc000000000000000000000001fffffffffffffe0ff0
  | 41 => 0xa0a00000000000000000000000000e380039c0000000000000000009f3ffffffc0f03fffffffffffffe07ffc0ffffffffffffff8001f00f9f3ffc03fc0f03fffffffffffffe07ffc0fffffffe0001ff8001f00f1f3f00000000000000000000000007ffc0fffe000000000000000000
  | 42 => 0xa0a30000082000000000000000000e380039c07e0000000038020000a0a03300080900000000000000000e380039c0001e1e00003800c400a0a03030000820000000000000000e380039c0001e001e000000c0c0a0afc03fc0a028000000000000000e380039dfffe0001ff8001a00d
  | 43 => 0xa0a03fc02a0b40000000000000000e380039c0001fffe00738c0cd00a0a000002a0000000000000000000e380039c0000000000738c00000a0ac0000208000000000000000000e380039df800000000700180000a0a03c00200a00000000000000000e380039c0001fe000070000c80
  | 44 => 0x20000000000000000000000000000000f0000000000000000000008a0afffffffffffffffffffffffe00e380039dffffffffffffffffff0a0afffffeaab68000000000000000e380039dfffffffffff38dacdd0a0afffffc00000000000000000000e380039dffffffffff80000000
  | 45 => 0x33000c0d80000000000000000000000000001e1e00003f00f60000000000000000000000000000000000000000000000000000000000020fffffc00c300000000000000000000f001ffffffffff80000f0e002003030000c300000000000000000000f0000001e001e000000f0e
  | 46 => 0xc00fffffcc3000000000000000000fc000001ffffffffff83f030000c00300000c3000000000000000000fc00000007e000000003f030000c0000000000000000000000000000fc0000000000000000000000000000fffffcc0d8000000000000000000000001ffffffffff83f00f60
  | 47 => 0xa0afffffcc0d80000000000000000e380039dffffffffff83f00f600a0a033000c0d80000000000000000e380039c0001e1e00003f00f600a0a00000000000000000000000000e380039c0000000000000000000c2cfffffc00000000000000000000fc00f3e1ffffffffff80000000
  | 48 => 0xe0afffffeebb68000000000000000ff80039dfffffffffff3fdbcdd0e0afffffcc3000000000000000000ff80039dffffffffff83f030000e0a300000c3000000000000000000ff80039c07e000000003f030000a0afffffeeafe8000000000000000e380039dfffffffffff3fdaffd
  | 49 => 0x408003c00300e000000000000001c0003800000001fe00007c000f804080000000000000000000000001c0003800000000000000000000000e2e333330c3db0000000000000000ff80f3fc07e1e1e1e603f03f6e0e2e00000000000000000000000000ff80f3fc000000000000000000
  | 50 => 0x5000ffffff0c0000000000000001c700000001fffffffffffc01c0005000c000030c0000000000000001c700000001f8000000007c01c0005000000000000000000000000001c7000000000000000000000000004080ffffff00e000000000000001c000380001fffffffffffc000f80
  | 51 => 0x6000000000000000000000000001f80000000000000000000000000050b0ffffff0ce380000000000001c70038fc01fffffffffffc01cf8f50b0fffffc000000000000000001c70038fc01ffffffffff8000000050b0000000000000000000000001c70038fc00000000000000000000
  | 52 => 0x60c0000000000000000000000001f8003f00000000000000000000006000fffffff00000000000000001f800000001fffffffffffffe00006000fffffc000000000000000001f800000001ffffffffff800000006000000003f00000000000000001f80000000000000000007ffe0000
  | 53 => 0x6aca03fc03f0fc00000000000001f8e3bf039c0001fffe007ffe0ff060c0fffffff0fc00000000000001f8003f0001fffffffffffffe0ff060c0fffffc000000000000000001f8003f0001ffffffffff8000000060c003fc03f0fc00000000000001f8003f00000001fffe007ffe0ff0
  | 54 => 0x7f00fffffff00000000000000001ffffc00001fffffffffffffe00007f00fffffc000000000000000001ffffc00001ffffffffff8000000070f0c3c3c30ce380000000000001ff003ffc01f801fe01f87c01cf8f6acafffffff0fc00000000000001f8e3bf039dfffffffffffffe0ff0
  | 55 => 0xfffffc03fc0f03fffffffffffffffffffffffffffe0001ff8001f00f7fff000000000000000000000001fffffffffe0000000000000000007fc0fc0003ff0000000000000001ffffff0001fffe0000007ffff0007f0afc0003ff0000000000000001ffffc0039dfffe0000007ffff000
  | 56 => 0x7fff333330000000000000000001fffffffffe07e1e1e1e6000000007fff300000c30000000000000001fffffffffe07e000000003f030007fff033000c0d800000000000001fffffffffe0001e1e00003f00f607fff03030000c300000000000001fffffffffe0001e001e000000f0e
  | 57 => 0x7fffc3c3c30ce380000000000001fffffffffff801fe01f87c01cf8f7fffc3c3c0000000000000000001fffffffffff801fe01f8000000007fffc000030c0000000000000001fffffffffff8000000007c01c0007fff03c00300e000000000000001fffffffffe0001fe00007c000f80
  | 58 => 0x7ffffc0000000000000000000001fffffffffffffe000000000000007fff03fc03f0fc00000000000001fffffffffe0001fffe007ffe0ff07fff03fc00000000000000000001fffffffffe0001fffe00000000007fff000003f00000000000000001fffffffffe00000000007ffe0000
  | 59 => 0x7ffffffffc000000000000000001ffffffffffffffffffff80000000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x7f980000000000924aaaaa003db60500000000000000000000000000787e0000000000d920aa00a03c90f506000000000000000000000000667e00000000004b60a0a0a015b0f506000000000000000000000000001e000000000000000000001490f506
  | 1 => 0x7f801e00001b35ac00000000001490ffff0000000000000000000000007ffe0000000000db6aaaaaa03db6f5060000000000000000000000007fe00000000000db6aaaaaa0292600000000000000000000000000007ffe0000000000db6aaaaaa03db6f506
  | 2 => 0x1c0e001e1849030128000000000016d8f5760000000000000000000003ff800603249b75ac00000000000001faff000000000000000000000381fffe0324805484db6aaaaaa03db7f50f000000000000000000000381801e032480548400000000001491f50f
  | 3 => 0x24ff800049019b35ac000000000040090af9000000000000000000002492801e490189040c00000000005499f597000000000000000000001f8f80061b6d8355ac00000000000249f07f000000000000000000001c7f800018491b35ac000000000002480af9
  | 4 => 0x49007ffe920c004000db6aaaaaa03df6f506000000000000000000004924667e920c1260204b60a0a0a015f0f726000000000000000000003c9e800059498b052c0000000000424900f100000000000000000000279380064b2589548c00000000004009f09f
  | 5 => 0x36db8014496189158c00000000005289acdd0000000000000000000036db8000496189158c0000000000420908d90000000000000000000049247ffe920c126020db6aaaaaa03df6f726000000000000000000004924001e920c126020000000000014d0f726
  | 6 => 0x7f80001edb6d804000000000000056d9f506000000000000000000007c7e0018d8491b2128000000000056d80ff00000000000000000000063f1801ec32498748400000000005491ff8f000000000000000000005b6d001e926c1271a0000000000016d0ff6e
  | 7 => 0x7fff807f800000003fbffe000155555f80000af9000000000000000000007fff801edb6d9b75ac000000000056d9ffff000000000000000000007fff8018db6d9b75ac000000000056d90ff9000000000000000000007fff8000db6d9b75ac000000000042490af9
  | 8 => 0x1f807f8381807e07b6c0ded76db40001ff9491f50f000000000000001f807f8381806607b6c0ded76db40001ff8001f00f000000000000001f800003807ffe07b6c04001fffeaaaaa03db7f50600000000000000007fff807ffffe00003fbffedb6bffffffbdb6ffff
  | 9 => 0x1fffff83ff806607b6ffffff6db55555ff8001faff000000000000001fffff83ff800007b6ffffff249555555f80010af9000000000000001f807f8381fffe07b6c0ded7fffeaaabffbdb7f50f000000000000001f807f8381ff9807b6c0ded7b6deaaab5fbdb70509
  | 10 => 0xffffffffffffff95555536db800049e389179d0411111115420908d9000000000000006aaaaac9242aabb61c76e86238e666666a8c72532200000000000000799999a49299816d03ed0c1fb01e1e1e19e80f0091000000000000002787879c0e078038db47037a06de01fe07836e0070
  | 11 => 0xffffffffffffff8060604361607e822410f0804921e001e01490ff0effffffffffffff95555536dbfffe49e389179ddf7bbbbbb57fbffddfffffffffffffff95555536dbd55449e389179dc719999995738dacddffffffffffffff95555536dbd54049e389179dc719999995630d08d9
  | 12 => 0xffffffffffffff8600005b00667e92fc0040004fe0a0a0a017f0f506ffffffffffffff806600586c7ffe9048122120db6bebeaa03ff6ff66ffffffffffffff806600586c661890481221200241e1e00017f00f60ffffffffffffff80606043617ffe822410f080db6beaabe03db6ff0e
  | 13 => 0xffffffffffffff8666661249000000f00093c0048141414602000848ffffffffffffff86666600007ffe0090008240dfebebebe63db6f506ffffffffffffff8666660000666000900082404fe1e1e1e601200000ffffffffffffff8600005b007ffe92fc004000dfeaaaaaa03ff6f506
  | 14 => 0xffffffffffffff8666665b6d666092fc12f3e04fe1e1e1e603600a68ffffffffffffff8666665b6d607e92fc12f3e04da1e141e616d0ff6effffffffffffff8666665b6d000092fc12f3e0048141414602400a68ffffffffffffff8666661249666000f00093c04fe1e1e1e603200848
  | 15 => 0xffffffffffffff9755557fdbe67edbff89579d4ff1b1b1b557f9fddfffffffffffffff9577557effe618d9eb9b37bd0651f1f11557f90ff9ffffffffffffff90505063d1e07ec3248854854921b001b05491fd8fffffffffffffff8666665b6d667e92fc12f3e04fe1e1e1e617f0ff6e
  | 16 => 0xffffffffffffffc0780060707fffc000382000db6bfeaaa07db6ff86ffffffffffffffc0780060707819c0003820009001fe00007c900f80ffffffffffffff9777777fffe67edbff9bf7fd4ff1f1f1f757f9ffffffffffffffffff97777736dbe66049f38997dd4ff1f1f1f7432908d9
  | 17 => 0xffffffffffffffd8787800007fff0400208801fb6bfeabf83db6f506ffffffffffffffd87878000078610400208801f921fe01f828000000ffffffffffffffd8000063807fffc724804001fb6aaaaaa07db7f506ffffffffffffffd800006380787fc724804001f920aa00a07c91f506
  | 18 => 0xffffffffffffffd8787863d1f87fc724a8dc85f921fe01f87c91fd8fffffffffffffffd8787863f1e07fc724b8fc856921f401f85491ff8fffffffffffffffd8787822d1f8614520a89c85f921fe01f868010889ffffffffffffffd8787822d180014520a89c85200154015840010889
  | 19 => 0xffffffffffffffdd7d7d36dbf8614de3a99f9dfd31ff11fd6a0908d9ffffffffffffffd8787863f1f87fc724b8fc85f921fe01f87c91ff8fffffffffffffffd8787863f1f861c724b8fc85f921fe01f868010a89ffffffffffffffd8787863f18001c724b8fc85200154015840010a89
  | 20 => 0xffffffffffffffd866007bec7e7fd76c926121fb61ebe0a07ff1ff66ffffffffffffffc67e667b7d7819d2fc3af3e09481ff41467ed00fe8ffffffffffffffc67e6660707e79c09038a240dfe1ffe1e67db00f80ffffffffffffffc678007b707e7fd2fc386000dfe1fea0a07ff0ff86
  | 21 => 0xffffffffffffffde66667bed787fd7fc92f3e1fda1eb41e67ed1ff6effffffffffffffde666663807e7fc7b480c241ffe1ebe1e67db1f506ffffffffffffffd87e787bfde619d76cbafda52241f5e15857f10fe9ffffffffffffffd87e78586c7e79944832a921fb61ffe1f83ff00f60
  | 22 => 0xffffffffffffffde7e7e63f1e661c7b4b8fec56fe1f5e1fe41210a89ffffffffffffffde7e7e5b6d786196fc32fbe1fda1ff41fe2a400a68ffffffffffffffde78787bf1e67fd7fcb8fc856fe1f4a1f857f1ff8fffffffffffffffde78785b007e7f96fc20c801ffe1fea1f83ff0f506
  | 23 => 0xffffffffffffffe000007c007ffff849000000db6aaaaaa07ffef506ffffffffffffffe000007c007f99f849000000924aaaaa007ffe0500ffffffffffffffe000007c000001f849000000000000000042480000ffffffffffffffde7e7e7bfdfe7fd7fcbaffe5ffe1ffe1fe7ff1ffef
  | 24 => 0xffffffffffffffe07f80345a7f8168412d0108924bfffe006b2e08d0ffffffffffffffe07f80345a000168412d01080001555400420808d0ffffffffffffffe07f8000007fff2000240000db6bfffea03db6f506ffffffffffffffe07f8000007f812000240000924bfffe0029260000
  | 25 => 0xffffffffffffffe07f807c7e7f99f8493f2128924bfffe007ffe0ff0ffffffffffffffe07f807c7e7f81f8493f2128924bfffe006b6e0af0ffffffffffffffe07f807c7e7f81f8493f2128924bfffe006b6e0af0ffffffffffffffe07f807c7e0001f8493f2128000155540042480af0
  | 26 => 0xffffffffffffffe060607f617ffffa6d10f080db6beaabe07ffeff0efffffffffffffff57fd536dbff8169e3ad179d965bffff156b2f08d9ffffffffffffffe07ffffc7f8001f8493fbffe000155555fc2480af9ffffffffffffffe07f807c7e7ffff8493f2128db6bfffea07ffefff6
  | 27 => 0xffffffffffffffe666667f6d7f99fafd12f3e096cbebeb467ffe0f68ffffffffffffffe666667c007ff9f8d9008240dfebebebe67ffe0500ffffffffffffffe07fe07f7f607ffa6d3ff1a84921f555e056d8fffeffffffffffffffe07fe043617fffa22434f080db6bffffe03db6ff0e
  | 28 => 0xffffffffffffffe67fe67c7e6661f8d93fa3684fe1f5f5e643680af0ffffffffffffffe67fe65b6d7f81b2fc36f3e096cbffff462b660a68ffffffffffffffe67f807f7e667ffafd3f61284fe1f5f4a057f8fff6ffffffffffffffe67f805b007fffb2fc244000dfebfffea03ff6f506
  | 29 => 0xfffffffffffffff87f8063807fffe724a44001fb6bfffea07db7f506fffffffffffffff878787ff1ff99ff6db8fc85b24bfeab587fff0f89fffffffffffffff878787c007ff9fc49208801fb6bfeabf87ffe0500fffffffffffffff77ff77ffffffffbffbff7fddffbfffff77fffffff
  | 30 => 0xfffffffffffffff87ff87effff99fd69bfbdadb24bffff587fff0ff9fffffffffffffff87ff87c7e7861fc493fa929f921ff55f86a480af0fffffffffffffff87ff863f1ff81e724bcfc85b24bffff5869270a89fffffffffffffff87f807ffe787fff6dbf6129f921ff54a07ed9fff6
  | 31 => 0xffffffffffffffff800000007fff2492400001fffeaaaaa03db6f506ffffffffffffffff800000007fe12492400001fffeaaaaa029260000fffffffffffffff87ff87fffffffff6dbffdadfb6bfffff87ffffffffffffffffffffff87ff87ffff87fff6dbffdadf921ff55f87ed9ffff
  | 32 => 0xffffffffffffffff80007c007ff9fcdb400001fffeaaaaa07ffe0500ffffffffffffffff800043007fffa6b6404001fffeaaaaa03db6f506ffffffffffffffff800036807fe16df3c00001fffeaaaaa06b2f0000ffffffffffffffff8000368000016df3c00001249400000042090000
  | 33 => 0xffffffffffffffff80007f807fffffffc04001fffeaaaaa07ffff506ffffffffffffffff80007f807fe1ffffc04001fffeaaaaa06b6f0000ffffffffffffffff80007f807f99ffffc04001b6deaaaa007fff0500ffffffffffffffff80007f800001ffffc04001249400000042490000
  | 34 => 0xffffffffffffffffe06043617fffa6b650f081ffffeaabe03db6ff0effffffffffffffffd5557fdbffffffffc9579dffffbbbbb57ffffddfffffffffffffffffd55577dbffffeff7c9579dffffbbbbb57fbffddfffffffffffffffffd55536dbffe16df3c9179dffffbbbbb56b2f08d9
  | 35 => 0xffffffffffffffffe6665b6d7fe1b6fe52f3e1ffffebebe62b660a68ffffffffffffffffe6007fec6619ffffd2612126d5e1e00057f90f60ffffffffffffffffe600586c7ff9b4da522121ffffebeaa03ff60f60ffffffffffffffffe0607fe1607fffffd0f0816db5e001e056d9ff0e
  | 36 => 0xfffffffffffffffff8007ff07819fffff86001b495fe00007ed90f80fffffffffffffffff80060707ff9e492782001fffffeaaa07db60f80ffffffffffffffffe6667fed7fffffffd2f3e1ffffebebe67fffff6effffffffffffffffe6667f806661ffffc0c2416ff5e1e1e643690000
  | 37 => 0xffffffffffffffffff807c7e7fe1fcdb7f2129fffffffea06b6e0af0fffffffffffffffff8787fd1ffffffffe8dc85fffffeabf87ffffd8ffffffffffffffffff8787f807861ffffe0c801fdb5fe01f86a490000fffffffffffffffff87863f1ffe1e7b6f8fc85fffffeabf869270a89
  | 38 => 0xffffffffffffffffffff800000012492648a53249555555f80000000ffffffffffffffffff807ffe7fffffffff6129fffffffea07ffffff6ffffffffffffffffff807ffe7f99ffffff6129b6dffffe007fff0ff0ffffffffffffffffff807f807f81ffffe44001b6dffffe006b6f0000
  | 39 => 0xffffffffffffffffffff80007fe12492648a53ffffffffffa9260000ffffffffffffffffffff80007fe12492648a53ffffffffffa9260000ffffffffffffffffffff80007f812492648a53b6dfffff5fa9260000ffffffffffffffffffff80007f812492648a53b6dfffff5fa9260000
  | 40 => 0xffffffffffffffffffff807f800124927fbfff249555555f80000af9ffffffffffffffffffff80007fff2492648a53ffffffffffbdb6f506ffffffffffffffffffff80007fff2492648a53ffffffffffbdb6f506ffffffffffffffffffff80007ff92492648a53ffffffffffbdb60500
  | 41 => 0xffffffffffffffffffffb6db80016df3ed9fdf249555555fc20908d9ffffffffffffffffffff8381ffe727b6e4ded7ffffffffffa927f00fffffffffffffffffffff8381806727b6e4ded76db55555ff8001f00fffffffffffffffffffff8381800127b6e4ded7249555555f80010009
  | 42 => 0xffffffffffffffffffffb6dbe6756df3ed9fdf6ff5f5f5ffd3a9acddffffffffffffffffffffb6dbe6116df3ed9fdf26d5f5f55fd3a90cd9ffffffffffffffffffffb6dbe0756df3ed9fdf6db5f555ffd289acddffffffffffffffffffffb6db80656df3ed9fdf6db55555ffc209a8dd
  | 43 => 0xffffffffffffffffffffb6dbff916df3ed9fdfb6dfffff5ffbaf0cd9ffffffffffffffffffffb6dbff916df3ed9fdfb6dfffff5ffbaf0cd9ffffffffffffffffffffb6dbf8756df3ed9fdffdb5ff55fffa89acddffffffffffffffffffffb6dbf8116df3ed9fdfb495ff555ffa890cd9
  | 44 => 0xffffffffffffffffffffc3610001a6b674fad3249555555f80000a08ffffffffffffffffffffb6dbffff6df3ed9fdfffffffffffffbffddfffffffffffffffffffffb6dbfff56df3ed9fdffffffffffffbafacddffffffffffffffffffffb6dbffe16df3ed9fdfffffffffffeb2f08d9
  | 45 => 0xffffffffffffffffffffd86c6619b4da76ab7326d5f5f55f97f00f60ffffffffffffffffffffd86c0001b4da76ab73249555555f82400a60ffffffffffffffffffffc3617fffa6b674fad3ffffffffffbdb6ff0effffffffffffffffffffc361607fa6b674fad36db5f555ff9490ff0e
  | 46 => 0xffffffffffffffffffffdb007fffb6fe64ca53ffffffffffbff6f506ffffffffffffffffffffdb00667fb6fe64ca536ff5f5f5ff97f0f506ffffffffffffffffffffdb000001b6fe64ca53249555555f82400000ffffffffffffffffffffd86c7ff9b4da76ab73ffffffffffbff60f60
  | 47 => 0xfffffffffffffffffffffefffff9fdfbffbfffffffffffffffff0ff9fffffffffffffffffffffeffe619fdfbffbfff26d5f5f55fd7f90ff9fffffffffffffffffffffeff8001fdfbffbfff249555555fc2490af9ffffffffffffffffffffdb6d7fe1b6fe76fbf3ffffffffffab660a68
  | 48 => 0xffffffffffffffffffffffdbffffffffeddfdffffffffffffffffddfffffffffffffffffffffffdbffffffffeddfdffffffffffffffffddfffffffffffffffffffffffdbe67fffffeddfdf6ff5f5f5ffd7f9fddffffffffffffffffffffffefffffdfdfbffbfffffffffffffffffaffd
  | 49 => 0xffffffffffffffffffffe0707819e4927caa53b495ff555ffc900f80ffffffffffffffffffffe0700001e4927caa53249555555fc0000a80ffffffffffffffffffffffffe67fffffffffff6ff5f5f5ffd7f9ffffffffffffffffffffffffffff8001ffffffffff249555555fc2490af9
  | 50 => 0xffffffffffffffffffffe3807fffe7b6e4ca53fffffffffffdb7f506ffffffffffffffffffffe380787fe7b6e4ca53fdb5ff55fffc91f506ffffffffffffffffffffe3800001e7b6e4ca53249555555fc0010000ffffffffffffffffffffe0707ff9e4927caa53fffffffffffdb60f80
  | 51 => 0xfffffffffffffffffffffc000001fcdb648a53249555555fc2480000ffffffffffffffffffffe3f1ffffe7b6fcfed7fffffffffffdb7ff8fffffffffffffffffffffe3f1ffe1e7b6fcfed7ffffffffffe9270a89ffffffffffffffffffffe3f18001e7b6fcfed7249555555fc0010a89
  | 52 => 0xfffffffffffffffffffffc7e0001fcdb7fab7b249555555fc2480af0fffffffffffffffffffffc007ff9fcdb648a53fffffffffffffe0500fffffffffffffffffffffc007fe1fcdb648a53ffffffffffeb6e0000fffffffffffffffffffffc007f99fcdb648a53b6dfffff5ffffe0500
  | 53 => 0xfffffffffffffffffffffeffff99fdfbffbfffb6dfffff5fffff0ff9fffffffffffffffffffffc7e7ff9fcdb7fab7bfffffffffffffe0ff0fffffffffffffffffffffc7e7fe1fcdb7fab7bffffffffffeb6e0af0fffffffffffffffffffffc7e7f99fcdb7fab7bb6dfffff5ffffe0ff0
  | 54 => 0xffffffffffffffffffffff807ff9ffffe4ca53ffffffffffffff0500ffffffffffffffffffffff807fe1ffffe4ca53ffffffffffeb6f0000fffffffffffffffffffffffff87ffffffffffffdb5ff55fffed9fffffffffffffffffffffffffefffff9fdfbffbfffffffffffffffff0ff9
  | 55 => 0xffffffffffffffffffffffff8067ffffffffff6db55555ffc249faffffffffffffffffffffffffff8001ffffffffff249555555fc2490af9fffffffffffffffffffffffe7fffffffffeb7bfffffffffffffffff6ffffffffffffffffffffffdbffffffffeddfdffffffffffffffffddf
  | 56 => 0xffffffffffffffffffffffffe661ffffffffff6ff5f5f5ffc3690af9ffffffffffffffffffffffffe67fffffffffff6ff5f5f5ffd7f9ffffffffffffffffffffffffffffe619ffffffffff26d5f5f55fd7f90ff9ffffffffffffffffffffffffe07fffffffffff6db5f555ffd6d9ffff
  | 57 => 0xfffffffffffffffffffffffff87ffffffffffffdb5ff55fffed9fffffffffffffffffffffffffffff861fffffffffffdb5ff55ffea490af9fffffffffffffffffffffffff87ffffffffffffdb5ff55fffed9fffffffffffffffffffffffffffff819ffffffffffb495ff555ffed90ff9
  | 58 => 0xffffffffffffffffffffffffffe1ffffffffffffffffffffeb6f0af9ffffffffffffffffffffffffff99ffffffffffb6dfffff5fffff0ff9ffffffffffffffffffffffffff81ffffffffffb6dfffff5feb6f0af9ffffffffffffffffffffffffff99ffffffffffb6dfffff5fffff0ff9
  | 59 => 0xffffffffffffffffffffffffffe1ffffffffffffffffffffeb6f0af9
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 4, 0 => 0xd387746a4e5dcc49f674a5d5ae874e3c5d5af9a4e3c5d9d3876a3c5ddd36a4e3c59b8a664e415d38a604e415dec59e674b59d9a7c3c2b5cda787673a5d3876a4e415d38a6a4e3c59d8a644e415
  | 5, 0 => 0xead5b19a4e3c6d9d3b087673c69b877d663c2c6de9f91673f3d600d3876a4e3c59d87644e412b6d7c59f87644e69d8a644e3c2b6ddd3b0674e3c6af9f877c643c6a79f877d663c6ae9f87644e3c6dcd5a7674e3c6d5af87644e3c6af9f9a644e3c6d9d387603c2b6dedcc59e674e6e7cda787673c6dedcc59f674a6dcc59f674e396dedcc59f674b6ded6876c5c2d6e8d5b1874e3c6ddd3604e3c2b6d7d5a7874e3c6de9f89674e3c6d6a787664e3c6d3b087634e3c6ded5876a4e3c69b877d663c2b6dec59f87674b6de9d9a7c3c2d6
  | 5, 1 => 0x9d877c643c2b6dec59f96674e6d3876a4e3c2d6ead5a7874e3c69b87664e412b6dec19f91674e6ccb187664e3c69d9a644e3c2b69b8a664e3c2b6b6b087674e3c6c5a79f87664e6dec59f877b4e6d387604e412b6ded687746a4e6d5a787664e3c6d38a604e3c2b6ea9f9a7c3c2b6ded3876a4e3c6ded5af874e3c6dca79f664e3c6d3876a4e3c2b6d5c5a787674e6d3b0875e4e3c6d5a7877c673c6decb88674e3c6cea787664e3c6a79f9a7c673c6d5a7875e4e3c6d5a79a674e3c6
  | 6, 0 => 0xeccea787674e3c7ded89f87634e3c7a79f877c67643c7dec8b087674e3c7eab19f877c643c7deb09f87664e3c7bc9b87674e3c2b7d5a78767644e3c7ead5b187644e3c79b87664e3c2d2c7a79f87645e4e3c7e8d59f874e3c2d7ded687724e3c2d7deb19f82674e3c7de9f877d663c2b7e89f644e3c332d7a79f9a67644e3c7ded5b1877c673c7decda787674e3c7eab19f9a644e3c79d87644e4c3c2d7deceb187664e3c700d387604e3c2b6deaa9f87674e3c7deb19f9a7c673c7bdb89f87674e3c7ded5b1875e4e3c7de9f674e3c2b21700af9f87644e3c6ded5b19a674e3c7d39f875e4e3c2b7decb7e674e3c2b7
  | 6, 1 => 0xe5a79f87674e3c7ea9f877c643c2b7ecd3b187674e3c7ded387604e3c2b7ded5b187664e3c7ded1b187674e3c7ea9f97874e3c2d7b69f87674e3c2b7de9f82674e3c2b7deaf9f87644e3c7deddd99f673c2d7ea9f9a644e3c2b700d3b087674e3c6de9f9a7c673c2b7d3a79f87674e3c7dea99f87674e3c7debf9f87674e3c7d59b87674e3c2b7ecdca79f674e3c7de9f88674e3c337de9f87746a674e700d5a787674e3c6dec29f87674e3c79b8767664e3c2b7deb5b087674e3c7dea79f674e3c137deac9f87674e3c7c5a79f8767644e7dea79f877b4e3c7ded6876c4e3c2d79d87644e3c2d2b7009b87664e3c2b6
  | 6, 2 => 0xdead9f87674e3c7d5a79f87674e3c7ded3b087674e3c7decbb087674e3c7eaa79f87644e3c7dca79f674e3c397de9f654e443c2d7dfa79f87674e3c7a79f8767664e3c7de9f715e4e3c2d7ecb687674e3c2d7dea79f87674e127de9f877d663c2c7ded6b0875e4e3c7d387604e4c3c2d700a79f87664e3c6ded5a787674e3c7ecc5a79f87674e7eaded5b1874e3c7decdb087674e3c7bca79f87674e3c7ead59f9a4e3c2d7dec59f87674e487009f874e3c2d2469b87664e4d3c2d7de9f87673f3d3c7b09b8767644e3c700ded6876a4e3c6eade9f9a7c3c2d700ded4b0874e3c6ded4bc874e3c2d7ead59b874e3c2d7
  | 6, 3 => 0xdedcc59f674e3c7deae9f87674e3c7deb5b182674e3c7dea79f87664e3c7e8b19f87644e3c7debb7e674e3c2b7ecd6a787674e3c7d7a79f87644e3c7deb0a287674e3c7dea89f87674e3c7dedcc5a79f674e7ded2b087674e3c7e89f644e443c2d7eca79f87664e3c7debe9f87674e3c7de9b877d663c2d79b87664e3c2d2b7ded6b187664e3c7deab9f87674e3c7ded587604e3c2b7ded79f87624e3c7009d87644e3c2b6de9d877c643c2d79b8767664e3c2c7d3b09f87674e3c7de9f876a644e3c7ec9b877d663c2d7009b87664e3c2c69b87664e4c3c2d7deb8b087674e3c7de9d9a644e3c2d7d387604e3c2d2b7
  | 6, 4 => 0xdedcc59f674e6b09b87674e3c397ded6b087634e3c7dca79f67644e3c7de9f654e3c332d7eab09f87644e3c7ded9d387603c2d7d9d39f87673c2b7de9f785e4e3c2d7dedcc59f87674e7de9b82674e3c2d7de9f675e4e3f3c7deb19f877d663c7dec19f87674e3c7ded5b087674e3c7ded7c59f87674e7deb19f674e3c217de9f7e674e3f3c7de9f88674e443c7deb5a787674e3c7deddd3604e3c2d7ddd39f674e3c2b7ded4b5874e3c2d7e8d39f874e3c2d7dec3bb7e674e3c7
  | 7, 0 => 0xea9f8784644e3c2d8de9d87674e3c332d8de9f87664e3c392d8ded5b19f87674e3c8de9f87674e3c2d0b8ded68784604e3c2d8deb49f87674e3c2d8dea79f8767644e3c800de874e2d29221e700deb5b187674e3c7eadeb19f87644e3c8deb19f87674e3c04800de9d87674e3c2b7ded69f5e4e3c332d8de9f8767544e3c2d8dfdeb19f87674e3c8deb09f87674e3c398deb19f8767664e3c8ead59f87644e3c2d8de9f8779674e3c2d800de87672d29281e700de874e3c2a221e7ec9b8767644e3c2d8deb2a29f87674e3c800de674e3c2b1f1e7de9f8785674e3c2b80087674e3c2b1e067dea49f87674e3c2d8ea9f87644e3c332d800ded587604e3c2d700de87673c2a281e7ded59f877c673c2d8
  | 7, 1 => 0xde9d87673c2d28700de9f87654e3c2d700de4e3c2d221f1e7debc9f87674e3c2b8de9f87674e3c2d0f8ded6a79f87674e3c800874e3c2d221e067e8deb19f87674e3c8deb09f87674e3c068dea29f87674e3c2b800de673c2d281f1e7ded7a79f87674e3c8de9d8784674e3c2d800de9f873c2b282270087673c2d281e067deb19f8786674e3c8d39f87674e4c3c2d8de9f87675a4e3c2d8deb79f87674e3c2d8de9f8767594e3c2d8de9f87674e3c1c168deb19f675e4e443c800debb7e674e3c2d7ded29f87674e3c2b800ea9f87643c2d287de9f8771674e3c2d800b19f674e3c1f067009f874e3c2d2206700ded687603c2d287e8de9f674e443c2d8deda9f87674e3c2b800eca79f87674e3c7
  | 7, 2 => 0x9f87673c2e28067de9f8785644e3c2d8ded19f87674e3c2d8de9f8767664e3c2b800deb1874e3c221e7deb0a79f87674e3c8de9f87664e3c332d8de9f8764604e3c2b8deba9f87674e3c2d8dea79f87674e4c3c8de9f87674e433c2d800dea787674e3c1e700deb187673c281e700de9f874e2a29227ded49f874e4c3c2d8ecdeb887674e3c2d8deb59b87674e3c2d800de9f87664e3c2b700de9f674e2b291f700dea59f874e3c2d7e4deb19f87674e3c8009f87674e2b29067ecdeb19f87664e3c8deb09f87674e3c338deb99f87674e3c2d8ebde9f674e3c332d800ded6b087674e3c7ded6bc87674e3c2d800de9f87672a29287de9c87675e4e3c2d800ec9b87674e3c2c7ec9b87674e4c3c2d8
  | 7, 3 => 0xde9f8786664e3c2d8deb8877e674e3c2d8009f674e3c2b1f067decf9f87674e3c2d800dedca79f674e3c700de9f673c2a281f700de87674e3c2d1d7009f87673c2a28067de9f8767514e3c2d8de9f8784664e3c2d8deb19f87674e3c25800deb09f87673c287de9f876d674e3c2d8ded59f87674e3c2b800de9d87644e3c2d7de9f87674e3c2d11800de874e3c221e177de9f8767564e3c2d8009f874e3c2e22067de9f9587674e3c2d8de9f87674e3c2b1b8deb09f87674e423c8de9f7e674e443c2b8ecd39f87674e3c2d800de9f874e3c2d237de9f87674e3c2d0e8deb09f8784674e3c800de9f87674e3c147009b87674e3c2d00700de87673c281e177ecded6b187674e3c8ded59f87664e3c2d8
  | 7, 4 => 0xde9f69674e3c2d700decb7e674e3c2d7deb09f8781674e3c800ded49f874e3c2a7ea9f87644e3c352d800ec9b87674e2d297de9f87674e3c2d098deb09f87674e3c228ecdea79f87674e3c8dec8b19f87674e3c800de9f4e2d29221f7deb09f8767634e3c8de9f8767554e3c2d800ea9f874e3c2d257de9f8786674e3c2b8009f87684e3c2d037009f874e2d2922067de9f87674e3c2d26800ec9b87674e3c2a7deb09f87674e3c148eadeb09f87674e3c800de9f87663c2d28700de9f672d29281f700de9f87674f4e3c700de9f4e3c2a221f700e89f87644e3c2d7de9f675e4e443c2b8009f87672d2928067009f874e3c2a2206700decdb187674e3c7dea69b87674e3c2d800deb09f874e3c227
  | 7, 5 => 0xde9f87674e453c2d800deaf9f87674e3c7009f673c2d281f06700de9f87674e3f3c700de87673c2b281e700deb19f874e29227dea79f87674e443c8ea9f87644e4c3c2d800ea87644e3c2d1e79f9b87674e3c392b8dea79f87674e3c2f8ded49f874e443c2d8deb19f87675d4e3c8ded49f874e3c2f2d8dea09f87674e3c2d8deb5b19f87674e3c8deb19f87674e3c038ded687604e4c3c2d8eaded59f874e3c2d800de9f674e3c2d21700dea79f87674e29700deb19f876729287dea79f8767624e3c8deca9f87674e3c2d8de9f877f674e3c2d800ded49f874e2d297de9f87674e3c2d07800a79f87674e3c397ec9b87674e443c2d8de9f87674e3c2d0d8ec9b87674e3c2f2d80087674e3c2d1e067
  | 7, 6 => 0xdea79f87675e4e3c800dea79f674e3c1f7deb19f675e4e3c33800deb19f673c281f7de9f9887674e3c2d800ded49f4e3c2d1f700a79f87674e3c06700b19f87673c28067de9f87674e3c2b25800d49f874e3c2d067debbb19f87674e3c800de87674e2a291e7de9f8767504e3c2d8de9f8777674e3c2d8e8de9f674e3c332d8de9f8778674e3c2d8de9f8772674e3c2d8de9d87674e4c3c2d8ec9b87675e4e3c2d800ec9b674e3c2d1f7decd9b87674e3c2d8de9f8767524e3c2d8dea2877e674e3c2d8009f4e3c2d221f06700de9f8887674e3c7ded8b09f87674e3c800de9f877d663c2d7deddd39f674e3c2d8de9f87664e4d3c2d800de874e3c2b221e7de9f87664e3c3b2d8deb09f8767644e3c8
  | 7, 7 => 0xde9f87674e473c2d800ded687604e2d297ded69f87664e3c2d8dea79f87674e3c15800ea9f87644e3c2a700de873c2d28221e700de9f87664e3c2d7ec9b87674e3c312d8de9f87674e3c2b1a8de9f8767584e3c2d8de9f8d87674e3c2d8de9f876c674e3c2d800ded687604e3c2a7dec89f87674e3c2b80087674e3c2e1e067de9f645e4e443c2d8de9f876f674e3c2d800dec5a79f87674e7de9f8767614e3c2d8ded9d39f87673c2d8dec69f87674e3c2d8ded6b09f87674e3c8de9f8b87674e3c2d8de9f8775674e3c2d8dea19f87674e3c2d8de9f87674e3c322d800deb19f4e3c221f7de9f8f87674e3c2d800b19f874e3c22067dec0b89f87674e3c8deb1a69f87674e3c8dea29f87674e3c2d8
  | 7, 8 => 0xded6b587674e3c2d8e0deb19f87674e3c800de9d87674e3c2a700de9f87664e3c2c7de9f87675b4e3c2d8de9f9087674e3c2d8deb39f87674e3c2d8de9f87664e4c3c2d800de87664e3c2d1e700de674e2d291f1e7ded5b18767644e3c8ec9b87674e3c392d800de9f874e2b292270087674e2d291e067deb19f87674e3c278de9f87675d4e3c2b8ea9f87644e443c2d800de9f9a7c673c2d7ea9f87644e3c2f2d8deb59f87674e3c2b800e99f87644e3c2d7deb19f87645e4e3c800de674e3c2a1f1e7ded687604e443c2d8ded687604e3c2f2d800de9f87672b292870087674e3c2a1e067dea79f87674e3c31800ea9f87644e2d297deb09f87674e4c3c800deb087674e3c1e7deb19f9a67644e3c8
  | 7, 9 => 0x9f87673c2b28067e8ded69f874e3c2d8debb9f87674e3c2b800deb187674e291e700ded6604e3c2d1f700ded387604e3c2d700d39f87674e3c2b7deb19f87674e3c20800d687604e3c2d067deb59f82674e3c2d8eade9f874e3c2d1a8dea29f87674e3c2e8de9d87674e443c2d8de9d87674e3c2f2d8de9f8767664e3c2c8deda9b87674e3c2d8decdb19f87674e3c800de9f82674e3c2d700de9d87674e2d297dea79f87674e3c398de9f7e674e3c332b8ded69f5e4e443c2d8de9f8767534e3c2d8deb19f877c67643c8ded49f874e3c392d8ea9f877e644e3c2d8ded39f875e4e3c2d8de9f87674e3c2d1d8ecde9f877d663c2d8ded59f87674e3c2d800ea9f9a644e3c2d700dea39f674e3c2d7
  | 7, 10 => 0xdebc9b87674e3c2d800de9f876a674e3c7decbb19f87674e3c8de9f9387674e3c2d800ec9b87674e3c2b7deb19f8783674e3c8de9f9287674e3c2d8dec99f87674e3c2d800de9f872d2928227de9f8767574e3c2d8dec3bb9f87674e3c8de9f87674e3c2d08800de9f4e3c2b221f700674e3c2d1f1e06700de87674e291e177009f87674e2e29067009f874e3c2b22067ecdeb09f87674e3c8de9f87674e3c2d108de9f87674e3c342d800de9f873c2a28227deb19f87674e3c008dea69f87674e3c2b800ec9b87664e3c2d7ded6b19f875e4e3c800ded5b187674e3c7e1deb19f87674e3c8dea79f87674e483c8de9f675e4e3c332b800de9f673c2b281f700ea9f644e3c2d1f700ea9f877c643c2d7
  | 7, 11 => 0xded49f874e3c332d8de9f87675f4e3c2d8de9f9a67644e3c2b8dea79f8780674e3c8deb09f87674e443c8ebde9f674e443c2d8ea9f87644e463c2d8deb09f87674e3c2f800de9b87664e3c2d7deb8b19f87674e3c800de9f87664e3c2a700de9f674e2a291f7de9f87674e3c2d0c8de9f876b674e3c2d800a79f8767644e3c700ded49f874e3c2b7009f87674e2a2906700eab19f87644e3c7ec9b87674e3c332d8de9f8e87674e3c2d8de9f8786674e3c2c800deb09f87674e297dea79f87674e3c068de9f8c87674e3c2d800de9d674e3c2d1f7ded49f874e3c2d068ea9f87644e3c2d1e8de9f87674e3c362d8009d87674e3c2d067ec9b8767664e3c2d8ded3b19f87674e3c800deb09b87674e3c7
  | 7, 12 => 0xded49f87844e3c2d8de9f877c67643c2b8ec9b8786674e3c2d800de9f3c2d28221f7ea9f87644e3c392d8e5deb19f87674e3c8de9f87674e3c2d0a8009f873c2d2822067ec9b87674e423c2d800de674e3c1f1e177ded687604e3c392d8009f674e3c2e1f0670087674e3c1e17067de9f9487674e3c2d8ec9b8784674e3c2d8de9b8767664e3c2d8de9f87664e443c2d8de9f876e674e3c2d8de9f87664e3c2f2d8de9f87674e3c2b278de9f9787674e3c2d8ded09f87674e3c2d8e2deb19f87674e3c8de9f87645e4e3c2b8de9f8768674e3c2e800deb1674e3c1f1e79f9b8767644e3c2b800de9f87664e2d297dea79f87674e3c338deb19f8785674e3c800de874e3c2d221e700b187674e3c1e067
  | 7, 13 => 0xea9f9b87644e3c2d800dea79f874e3c22700deb19f873c28227ded69f875e4e3c2b800de9f664e3c2d1f7de9d87674e3c392d8eade9f9a644e3c2d8009f87664e3c2d067009f674e2d291f067dea28767604e3c2d8de9f87674e4d3c2c800dea79f87673c28700de87674e2b291e7de9f87674e3c3b2c8deb09f87674e493c800ded49f873c2d287ded2b19f87674e3c800ec9b874e3c2d227de9f87674e3c2b208009f674e3c2a1f067deb09f87675e4e3c800deb09f674e3c1f7dea79f87674e423c8de9f8770674e3c2d800b09f87674e3c067decd9f87674e3c2b800ec9b87673c2d287dea79f8784674e3c8de9f8776674e3c2d8dedab19f87674e3c8ded59b87674e3c2d800de9f87674e3c157
  | 7, 14 => 0xdeb89f87674e3c2b800deb19f87664e3c700deb19f674e291f7ec9b87674e3c3b2d8de9f87674e3c2b1c800b19f87674e2906700ea9f87644e3c2b7dedb9f87674e3c2d8eade9f877c643c2d800de9f87674e3e3c7deb09f87674e3c318de9f877a674e3c2d8dea79f87674e3c22800ded687604e3c2b7de9f87674e3c302d8ded39f87674e3c2b8ded687604e3c2d068ded59f875e4e3c2d8decb9f87674e3c2b8de9f8783674e3c2b8debcb19f87674e3c8dea79f87674e3c378eadea79f87674e3c8ded69f874e3c2d038deb69f87674e3c2d8de9f645e4e3c332d8ec9b87674e3c2d228dec79f87674e3c2d8ded59f9a674e3c2d800de9f87674e403c7deb1a29f87674e3c8de9b8786674e3c2d8
  | 7, 15 => 0xde9f8773674e3c2d8deb09f87674e3c388ded687604e3c332d8ec9b87674e4d3c2d8
  | 8, 0 => 0xde9f87674e443c2d22900de9f674e423c2d1f8de9f9b87674e3c392d9de9f87674e3c2f2d22900deb19f87674e3c338009f87674e423c2d06800de9f877e4e3c2d22800de9f87674e3c312b8ecde9f87674e4d3c2d9de9f87674e3c332d1e9ded69f87674e4c3c2d900de9f87674e463c2b800ded687674e3c2d1e8009f8784674e3c2d068de9f87674e4c3c352d9ecde9f87674e3c3b2d9de9f87674e3c312d06900de9f87674e2d29228de9f87674e463c2d0690000de87674e3c2d1e7eade9f87674e443c2d9eade9f87674e3c2f2d900e9de9f87674e3c2d800de9f877e673c2d28800de9f7e674e3c332d800de9f87674e3c2b1e800deb19f87674e3c06800de9f874e443c2d22800de9f874e3c2f2d22800de9f87674e3c2a228de9f87674e3c2d1e06900eade9f87674e2d298
  | 8, 1 => 0xdea29f87674e3c2d069de9f8767644e3c2f2d9de9f8784674e463c2d900deb19f87674e423c800eade9f674e3c2d1f800de87674e3c2d1e1980000ec9b87674e3c2d700deb19f8784674e3c800de9f8767644e2d298de9f87674e423c2d1e900ea9f87674e3c2d068de9f8784674e3c2d1e900de9f87674e3c392b800de9f875e4e3c2d2280000de9f4e3c2d221f700009f874e3c2d22067de9f87674e3c392d06900de87674e4c3c2d1e8e8de9f87675e4e3c2d900de9f8767644e3c2a8de9f877e674e3c2d22900dea69f87674e3c2d800de9f87675e3c2d28800de9f67604e3c2d1f800de9f675e4e3c332d80000de9f673c2d281f7009f8767604e3c2d06800009f87673c2d28067ecde9f8767644e3c2d900debb9f87674e3c2d8de9f87674e463c332d9eade9f877e674e3c2d9
  | 8, 2 => 0xe0de9f87674e3c2d8de9f87674e3c2d221e9de9f9b87674e3c332d9eade9f87674e463c2d9de9f87674e423c392d9de9f8784674e3c392d900ded69f87674e3c2a800de9f87674e3c352a800de9f874e3c312d22800de9f87674e3c2d27800de9f874e463c2d22800eadeb19f87674e3c800de9f87645e4e3c2d8eade9f87674e3c2d1e900de9f9b87674e3c2b8ecded69f87674e3c2d90000deb19f874e3c227deda9f8784674e3c2d9de9f877e67644e3c2d900de9f87673c312d288de9f9b87674e3c2d06900de9f874e3c2d221e800de9f9a67644e3c2d800ecde9f87674e3c2d80000dea79f87674e3c70000deb19f87673c28700de9f674e3c2d221f80000ded49f874e3c2d700de9f87673c2d281e8009f87674e3c2d22068de9f8784674e3c312d9de9f8767644e443c2d9
  | 8, 3 => 0xde87674e3c2f2d1e800e1de9f87674e3c2d8de9f8767644e3c2d1e9de9f9b87674e423c2d900de9f87674e4c2d2980000de87674e2d291e7de9f9b8784674e3c2d9de9f8768674e3c2d069eade9f87674e3c392d900de9f87674e3c2d20800de9f87674e3c332b800de9f874e3c392d228de9f87674e3c332d06900de9f87674e4c3c2a80000de87674e3c2a1e700e6de9f87674e3c2d800decd9f87674e3c2d8ded69f87674e443c2d9de9f87674e443c352d9ded69f87674e3c2f2d900ecde9f87674e3c2c8de9f87674e463c2d229de9f8767604e3c392d900de9f87673c392d288ecde9f87674e4c3c2d900ecde87674e3c2d1e800de9f67644e3c2d1f800de9f877c67643c2d800de9f87674e3c2b068009f8767644e3c2d06800ded69f87674e2d29800deb19f87674e3c228
  | 8, 4 => 0xde9f8767604e3c2b80000de9f87673c2b287de9f87674e423c332d900de9f87674e3c2d1c80000ea9f87644e3c2d7de9f8767604e3c2d06900de9f87673c2d28068eade9f9b87674e3c2d90000ded687604e3c2d7de9f87675e4e3c352d900ded69f674e3c2d1f800ded39f87674e3c2d800de9f674e3c352d1f800de9f87674e423c2b8de9f877e674e4c3c2d9009f87674e3c2d0603800d69f87674e3c2d06800de9f9b874e3c2d22800decb9f87674e3c2d8009f87674e3c352d06800de9f8783674e3c2d800de9f8784674e3c2b8de9f87674e423c2d06900009f87674e3c2d067de9f8784674e3c2d069de9f8767644e463c2d900de9f9b87673c2d28800deb19f8767644e3c800de9f87674e3c2d008de9f87674e3c392d22900de87674e443c2d1e800ded69f875e4e3c2d8
  | 8, 5 => 0xecde9f87674e443c2d90000de9f87674e2a297ecde9f87674e3c2f2d900de9f87674e3c2b228eade9f87674e3c332d9de9f8784674e423c2d900de87674e3c2d1e1c80000de9d87674e3c2d7de9f87674e3c2d2206900ecde9f87674e2d29800de9f874e3c332d22800ded6b19f87674e3c800dfde9f874e3c2d22800eade9f87674e3c2b800e2de9f87674e3c2d800ecde9b87674e3c2d8de9f87675e4e4c3c2d900de87675e4e3c2d1e800de9f674e4c3c2d1f80000de674e3c2d1f1e700ecde9f87674e3c2a8de9f8767604e3c332d900de9f8785674e3c2d800de9f87673c332d2880000de9f874e3c2b227009f87674e4c3c2d068000087674e3c2d1e067de9f8767644e3c392d900de9f874e3c2d22068de9f9b87674e3c2d22900e3de9f87674e3c2d800deb89f87674e3c2d8
  | 8, 6 => 0xde9f8784674e3c2d22900dea29f87674e3c2d800de9f877e674e2d29800de9f87604e3c2d22800de9f8767644e3c2b80000de9f873c2d2822700de87674e3c2d1e188de9f8767644e3c2d0690000de87674e3c1e17700009f87674e3c2e067eade9f8784674e3c2d900de9f877e674e3c2a8ded69f87674e3c392d900de9f8767603c2d28800de9f874e423c2d228de9f87674e4c3c312d900de87674e3c312d1e800ded29f87674e3c2d800de9f87674e442d29800de9f87844e3c2d22800deb19f87674e4c3c80000deb187674e3c1e7de9f9b8767644e3c2d900de9f87674e443c2a8de9f87674e3c332d229de9f878467604e3c2d9de9f87674e4c3c2d1e900de9f87674e3c2f2a800deda9f87674e3c2d800de9f8784673c2d28800ebde9f87674e3c2d800e5de9f87674e3c2d8
  | 8, 7 => 0xde9f87674e3c2a1e8ded69f87674e3c2d069de9f87674e3c352d069de9f878467644e3c2d900ecdeb19f87674e3c800de9f87674e3c2d06800de9f8764604e3c2d8de9f87675e4e3c2f2d900de9f674e3c2f2d1f8009f87674e443c2d068009f87674e3c2f2d068009f87674e3c2d0602800de9f87675e4e2d2980000de9f87664e3c2d70000de9f674e2d291f700009f87674e2d29067ded59f8767644e3c2d9009f87674e3c2d0601800de9f87673c2d2822800de9f87675e4e3c2a80000de9f674e3c2a1f7de9f87674e4c3c392d900de87674e3c392d1e800009f87674e3c2a0670000deb09f87674e3c7de9f8767644e3c332d900debc9f87674e3c2d8de9f877e674e3c2f2d9ecde9f87675e4e3c2d900ecde9f674e3c2d1f800eade9f87673c2d28800ec9f87674e3c2d068
  | 8, 8 => 0xde9f87674e443c312d9009f87675e4e3c2d06800009f674e3c2d1f067ecde9f87674e3c392d900de9f87674e4c3c2b80000de87674e3c2b1e700deb19f87674e443c800deb19f87674e3c2f8de9f87674e4c3c2d06900de87674e3c2d1e06800de9f87644e3c2d22800de9f87674e462d298de9f87674e443c2d1e900ded59f87674e3c2d8de9f87674e3c2f2d1e9ded69f87674e3c332d90000deb19f87674e29700de9f87674e3c312a800de9f87674e3c2d1b800de9f8767643c2d28800de9f7e674e443c2d800de9f87674e2d291e800de9f87674e463c2a800eade9f87644e3c2d800de9f87674e3c2d04800dfde9f87674e3c2d8009f877e674e3c2d068ecde9f87674e3c312d900ded69f87674e3c2b8de9f9b87674e4c3c2d900de9f87674e3c352b800de9f8767664e3c2d8
  | 8, 9 => 0xecde9f87664e3c2d8de9f87675e4e463c2d900de9f9b87674e3c2a800de9f674e463c2d1f8009f87674e3c312d06800de9f87674e3c2e06800de87674e423c2d1e8009f87674e463c2d06800de9f874e3c352d228de9f8784674e4c3c2d900de8784674e3c2d1e800deb19f87675e4e3c80000deb19f674e3c1f70000de9f874e3c2d2270000b19f87674e3c067de9f87675e4e3c2d1e900de9f674e3c2d1f1e8de9f87674e443c392d900ded69f87673c2d288009f87674e3c2d1e06800de9f87673c352d28800e8de9f87674e3c2d8de9f877e674e3c312d900de9f8786674e3c2d8de9f87674e423c352d9ded69f8784674e3c2d9de9f8784674e3c352d900de87674e3c2d1e1b800de9f87674e3c392a8de9f87674e4c3c332d900de87674e3c332d1e800de9f675e4e443c2d8
  | 8, 10 => 0xde9f87674e443c2d069de9f87674e4c3c2d22900de87674e3c2d221e8de9f87674e3c2f2d06900de9f87674e3c332a80000de9f87674e2b29700deb19f87674e3c318de9f998784674e3c2d9ded29f87675e4e3c2d900de9f87674e2d29068de9f87675e4e3c392d9de9f87674e3c312d1e900de9f674e3c392d1f8eade9f87674e4c3c2d900eade87674e3c2d1e8ecde9f87674e3c332d9009f87674e3c392d068de9f9b87674e443c2d900de9f874e4c3c2d2280000de874e3c2d221e7ecde9f8767664e3c2d900de9f87674e3c2a068de9f9b87674e3c2f2d9de9f87674e3c352d22900ecde9f87674e3c2b800de9f9b87674e2d298de9f8767604e4c3c2d90000de87673c2d281e7de9f877e674e3c392d9eade9f87674e3c352d900de9f674e3c312d1f800e4de9f87674e3c2d8
  | 8, 11 => 0xde9f674e3c2d1f06800ecde9f874e3c2d22800de9f8767604e3c2a80000de9f87673c2a28700de9f87674e422d298de9f8767644e4c3c2d900de8767644e3c2d1e800de9f8784674e2d29800de9f87674e3c2d1a800dec89f87674e3c2d800ecde9f87673c2d28800de9f87674e423c2a8de9f87674e463c392d900de9f8784674e3c2a8ecde9f8786674e3c2d9de9f9b87675e4e3c2d900de9f9b674e3c2d1f800de9f877e674e3c2b800deb19f87674e3c398009f9b87674e3c2d068ecde9f87674e423c2d9de9f87674e3c392d1e9de9f877e674e3c2d069ecde9f8784674e3c2d9de9f8767644e3c352d900de9f8767644e3c2d800dea69f874e3c2d22800de9f87674e443c2b800de9f87674e3c2d25800de9f87674e3c2f2b800a29f87674e3c2d068de9f87674e463c312d9
  | 8, 12 => 0xde9f877e674e423c2d9009f8768674e3c2d068de9f9b87674e3c312d900de87674e3c2d1e1a80000de9f874e2d29227ecde9f87674e3c2d229de9f8767604e443c2d9de9f8767604e3c2f2d900de9f87675d4e3c2d800eade9f87674e3c2a800deb59f87674e3c2d800de9f87674e3c2d038009f87674e3c2d06048009f87674e3c332d06800de9f8767604e2d2980000de9f87672d292870000de9f874e3c2a22700de9f87675e4e3c2b80000de9f674e3c2b1f7de9f8784674e3c2f2d900009f87674e3c2b067009f87674e3c2d06058de9f87675e4e3c2d069
  | 9, 0 => 0xded69f87674e3c2d8de9f87674e3c352d800de9f87674e3c2d7de9f8767644e3c2d8de9f87674e3c2d228eade9f87674e3c2d800de9f874e3c2d227de9f8767604e3c2d800de9f87673c2d287de9f87674e423c2d8de9f8784674e3c2d8de9f87674e3c332d800de9f87674e3c2b7de9f87674e3c2d068de9f9b87674e3c2d8de9f87674e3c392d8de9f87674e3c312d8de9f87674e463c2d800deb19f87674e3c7de9f87674e3c2d1e8de9f87675e4e3c2d800de9f674e3c2d1f7009f87674e3c2d067de9f877e674e3c2d8de9f87674e443c2d8de9f87674e3c2f2d800de9f87674e2d29700de9f87674e3c2a7ecde9f87674e3c2d8de9f87674e4c3c2d800de87674e3c2d1e7
  | 10, 0 => 0xde9f87674e3c2d7
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 4, 0 => 0xe7d274eed05e8db6c72d9450bc183737a9ed5edc9073459c8b9c6a9e728fbb866451e6e161c8cecc4c6861f53ea2f582336a09f3080be7a2
  | 5, 0 => 0xfe8420effd3ea47cf72dc7cbf4ebc4e7f1dcf7c6f0169d07ee9cab61ee62b23ce6a40c37e1f35caedfa90d56deabfe88d8d048aed26b1880cdf30991cd975d1fba34e4c3b982d97db6e1ddc0a0d38aa699aa971b9974143895e494c18f134c108e0301f68aa5e1ee864718fa84a811e77ef1dd5d7dc31cd07b628c1f774f1416774ea7677366f0f66e4c74ca6d04ab386313893b61e872df6028c4f75b72bd0b5b1cb35d5a9e918858d3895a50075644441ab2084304420e3fc81d6d3b1de3793ac052782e56255c2d7659132b1ccdee2aa098c826e31736245dfd8d225728e30b125595099b7536083f1bc807572f330567e803
  | 6, 0 => 0x572b377956f036e6545c3f4253b02ca95194080350adaab64e39bd934dfeb07c4cc055384ad0fccd4954a44f46cec83344dc1e393f04a3c23e45cfc63dacb72c3da1a50d3b2aca3c39d0462535081ca534da6cba339f9b5f32a0e9363192dbda306a58fa30140c982d733d6a2d6333452c7989932c502e2226d7471326a0f33a23a29d6d237f893123026b1d21f52fc621d3aa9021459b971d4722c01bad2f801a7e6ef31977c25d189730f4187b5b1417dfc12117a3c8e2143047d31382d52112e0fc6a12b44a821261a87b11b23bdd11432edc0e46e0600d9444220a9539d409e8176c08c55b5208491059083a8fd104b514460292dbcf01efe88f003201c2
  | 6, 1 => 0xc6a695efc41cf063c11bf477bff07d04bf0becfbbe22b422bb53e462bad23643b81ff5f4b564844fb2707dd4af3b77eeae888bdfad24be2ead0d73e0abde34ffaa67ca0fa5f82755a421e44ba3c8c862a33cbeb7a310703ea2233a26a0a2d4289f9aee599d8a94439912762995b0eb8894d3b1d89205d8a99201cb73915b1af78ff8c2a48e5e6b7f8af806c088ff4e4688dae3f4888ddd838840173c8733289584c67d1d8434c59f84133abd83c88dc883404021807d38537bc702c079d4947d79bb83e678a5c8d5788cc35973b6c70e707ac4036b21a9f6687780996550ccfd652f2c0263644df2630e957b5dff94885dd3fdfa5ac202fa5a8b551059fa2474
  | 6, 2 => 0xfece79f0fd0ec269f5aaf927ee8db095ed3a607eea300287e7b9cb3fe76ddfede6183ab9e6098a60e46e4264e196e9a2df13bb7ddc2c4392db10a279d604e83ed31e037bd2bdcab8d00dd363cf153a67ce3fb1ffcdf3c6adcdc8b30dc862bf5bc811a480
  | 7, 0 => 0x2bbaef5a2b63355e29fc7cac29384ecb2932995c28de735828548799280c2a0126f6fb4b242b49c223ef806b23d27349233d45632299d02022478b5821bab85a1f1a30a51e0dc4031df4468a1dbf0a361d069db31bf965c31ba5e4d21b46cbbc1b26c84b1a675f87189be48e17ded4c917d729ca1788c8e51416bde412d14ffc12a91e5412a619841223110411ff69f11112fc5f0f597fd30db949190daaa2f30d1c33200c9a50520c7be2660c5b124f0c10ad440be2e7f10b632e4e0ad4270708ffee7408677b8f07dcfc1907a4ee5a070f36df06d1bb8e052e738a0471c04604453e5503a41fe5029d494202513c010211f275014bf91200c4bf4d0012d7a8
  | 7, 1 => 0x4eade3924df6cd454db870e44d6d18eb4c9c04fb4bdfe6ef4a52dd094a37f1dc49efe91c49beb7644990abf749193ecb479cc6e8471bf64746af897546250c534525d0af44ed91514458a19c42d1512b4275886f4271d1e5423cd32f41bacc684105a45240e4306d409b94d44065d3103f27ec9e3f18d46e3ef4e2d43ef295293e4ba55b3e42fc163e0c37dc3d8407e53bcbe5343a94314939278b8537b7e76f37b405a7364c9cc0362259b73612c1a235bee8f3350c99a4350015663425b6b8342399f432921f4532801c6b314d57053102f72530d8275830c5bca0300468f52ffdcc772f88154f2f74c1cb2f3e13e12eff9d632eefd9cf2eada7072dd06d57
  | 7, 2 => 0x6e41cc5e6db5514c6d62b2fa6cd79aea6adb75496a06c34a69b5012069af44d3697569b5691a16376914eb8a686879c66820283567c8643067bdc6066759207266e9c26c665fa65265eb507f65bdc081644d9fb863f9c709639b46c46398dee8637d81186301185e61c56d71618ee75a6138d1b760c3ab156098bc21602079f25faa615c5db532725d1591505cb6a0cc5bde48595bd1704f5a8f99cd5a1823ac58ed388358e3f73e58375ac2581a4d6157637f8a5760a9fe56d744b056cf0895568f65af55b195bd5586f8bd555cf58753303f8d523c615b522a5e815212453151ece33051abaa015115f2195082696e5044ee1d4fe6be664fa23b074f263b0c
  | 7, 3 => 0x963207c89460a94a9356b47b91a916599165d0399092b3a090154ff58fef697a8f6f6dde8f01a6368ec3d0798ebf825c8e1631b88e0083948c9a46c58bb4ce4a8bb115b08b7187ab8b38b6e98b0cf9248ab9f99a8a3391eb8928ff6488866089873c952f86e87ca686e70cd685593efb853f17c3847b1bcd82d7c18581ae7a7281976dfa812de94480f3af0580da10957ff0a7827fe161ea7f85f4317f321b827ead384d7e396cd77ddec81e7d4e3ecd7ccc79347c83a8c77c8312277c4ad4a17a4f155b7a436be2791b3e9178b1b9db7770080874b201d77410ea90736faf3b7330f1857240744c71b378837192dfe47120580d70e8718a6ff1dc506effc186
  | 7, 4 => 0xb44ea7d8b2fb62edb2fb5474b2486873b140f2d6b1335d59b0e77207aff9d67aaf98fdc3ae7a819dae3ec816ae284745adabd042ad0bbaacac940033abc4ab10aaa58e86aa4385e8a8446edaa7aacfe1a7371c71a6e89eafa6e39142a6a3698fa65e4887a620f723a58f01c6a511ad29a503a234a49f26f7a451f8e3a2f1d638a27b71dea230eb2da1f9f748a1a21793a19d0497a1731e45a1617d56a0c4dde3a08b02c5a078ffeb9f4e2df29f2ea0789f234fa09ed10ad89e1c41f69d3cb48b9d17a9339c87d4729c77939d9c75acc89c5f86d19c382f669a2e885999c80ab29927f51c9916535f98869346986b98e397b047cb97a1bb539767e0359681fadc
  | 7, 5 => 0xcd62c308cc1d3f3ccb9e8732cb312c07cb0a1fb3ca8dcc0dca6c34b8ca6a0a1dca400c71c8f4a021c87b6949c869666fc82a3441c7e2fa7ac78eba6cc6cd56c8c6c1715cc65ff9dfc6331af9c61fbe1ac5e73cfec5a2be4bc5a1dcb8c5792970c524b866c455555ec43439d5c3c4a1aec37cc353c266363bc1e6ce38c11ce9e1c0e63bf7c06ee8c2bfee15bebfe1259abf9daeb9bf74337cbf59a0eabef895c5becd91b6bde2003ebcea44d2bc2e19debc03992cbbb15464bba253eebad524dbba5ba419ba425716b97b646cb916a5ddb8831a24b8795ba3b7f44ddbb7744d9bb76bffcbb74099d1b6b5a2cab6450ba4b6103b5bb5f69cebb4909157b4736796
  | 7, 6 => 0xede94381edd11c79ed7d43caec888c21eba62a67eba19f03ea6de16ae9fe3554e9ec327ae94d352de859b179e7c42038e764f4c9e72b35bce6ff406de67798dee62a3f66e554ed10e51662d0e3a1bae8e2ec8c8de28307d7e11cb352e0edf68fe0db12c4dfc21adcdf47f0cfdf467641df2f902ddefa318edec9e373de071275ddf9eee7dbbff5e5dbb97306dbaddb42db0d77f4dacc35ebda33ac4bda05e62fd8a083e9d8829d7ad7bdd973d7b56e67d6daa867d6d99134d6ca46d8d531f511d42d4243d3eab39dd38d2cadd338ce4cd3097c92d187a127d17a3b93d154bbbcd08f08e0cf28b1ffcf19e949cec5e0dbceaf4a62ce87938fce6ba23acd80bcec
  | 7, 7 => 0xffa7641ffef7f5b4fec253f4fe2be781fe112c77fd7592effd639015fcfd6bc4fc2ebe87fbbb9b02fb7c8635fb75dfc2fa8f501df9fe8534f9c0b776f94c00d0f8c30519f82ce7b4f7d93930f7035a8ef5b4e64af5a79d7ff50aa214f490bfd2f41bc275f2c5d8daf1db20faf1d8fb58f19dc9b3f0af178cf046d5b0f00dc795eff168f5efa20936ef0ebd6cee8531dc
  | 8, 0 => 0x21b348582147529c20d7c7051ea1c93d1d90ce5d1d7e0a4a1d20df691ccb8c2c1c8006ca1c7609331be8d94a1a9fcc221a4c722219f04e921986c9dc17ded4c917d470b816e7228116a6462f16358f381609184815777e8b13e3525113b0471013936c0b1379cd9b120851fd11d1d888111f9f95107e852410409b260f2134290cffca580cd260b50cb92f6e0c5fb4c20c34604d0b2a6ba20b172fa80b0d3b240a1d138c0a08a04309b2d43709ab2ee60978f91909542e910950012508ee97cf089539ba079868f007332d7c063794930617e6390577d0a3055fc3d7050a336704ba4d21037334030326f2a3020de1b8016dcc22014df15e00fb329900b084d1
  | 8, 1 => 0x49af714b49555fd04903f8d4462b12df4522009744e825794454d5ce441a09f3440db4fa429993804150eca34003b0793ed8eb393ed789053e9dade73e4fc0b33d454b8c3d1b38973cb865853c7b23013a9ed3123a5455dd3a2d2dad39f6b43839c199623987be44396050563943269538437ef937b85b4337b3d72f36481b0434d0a833341c5afa33bda9ef336c71be334f475231790a4131695f9d31068c8b30c4797b30bbfefc2f626d3d2f6036e52ed7ec6c2d3476db2d283daf2c536ffa2b5632642b4356032af0b6222ab77d3a2ab03c45292a725a2921b7e229120b74259d0ed2254936232478b27c24508778231d761922d0bd692239d34321e76832
  | 8, 2 => 0x6d29fdc26cd88bfd6c89e82c6b64a75a6b122f7b6aeaedb26a27a2076993ddf468eca5f067c29c5a67082afa6663894365a7f1b4647cc33b6419f899633cc7f0626bced96231f3bb62024a2361c86f05617824c86131a82e6127509560fb2eb96072beba605a5510602079f25fdd36f35dfabd505dd164a65c68973c5b945d275a9c3bee5a65c2795a53c1d359b1ef3758ffb6e558243a8457edc10f56e9808755b01864549ad25f549420bb54868b3e54314da953be55935392afef537264d152ec2ba852df7c06528dd2c4528958965213f08251e81882514654294faac7224f7017184f3bf3b74cd27fc54b2fb8de4b1918a94af599194a4f86e14a0bbcd1
  | 8, 3 => 0x995c7e079908142f98a5411d9778dd5396724e6e95c6afa9953b181f95341da394ca98ed93c2b9709322a3da92e90303906cd1d190154ff590034d1b8e5b58088cacbb188b4f7ecd8b0ee9708a225a3f89b8d589887f30c0884555a28810e07686f22d6586e1b17486bb7f7b865afeb9850c6a9c84a2e5e68427055182faf0d382913f7981ae7a728193b2e780537a45804c4534801d00d07efc41e87dd443ca7cf1c3087c2493f57ba95b5a7b493b557b1107587a467e04797593ea793ff9c279061ea478c9fc6c788a64f7779f56d973d1b2ab7397d78d72b90280723fed6571fa139a71c8d40d71a5f2a1719fd7cf7199ee9471925a986db0ea2f6d6bf2f1
  | 8, 4 => 0xc36579a6c328bebec31187b3c2bf3a08c2795133c2407c7cc1b73913c11744f5c0d480dec01ad720bfe0fc02bf1c83e5beb2ff2fbdf5ef6abd0b0a1cbcf0c3dbbc873f25bbe79520bb2a57afbadf4a12bac7849dbaabe707b5b1ac12b45a7560b42017b7b2acadb8b249daa6b06e6befb035bc26af83ab41af49d023ae9922c9aca85e22aba5264aab3ba194ab1fcc83a8ee3f01a8b463e3a73a170ba69a0175a6763d97a63c6279a603838ba5def07ca50e5701a49f26f7a46e416ba21581d9a1d2b5a3a0f685289ff8b91f9ff6874a9fc003df9fa6f5999f9478ea9f1b9f6c9efacf559d73e40d9ccc07609be095859b8015999b5afc4d9b1d42879b073895
  | 8, 5 => 0xf1578a1bf146191bf08585f2f04f0c7deff21729ee7f03d2ee4528b4ee1bda18ecf29e8eeb83b444eb391cdae9a79f97e93c20a5e7d16286e7aa9f11e6a5cd87e63c48d1e55ff151e52fe5cce49453bee491aff4e30425c2e2e7efe7e2bb72e3e0ae0758ddcf75e4ddab8c32dc56a361dc3068fddbb68dcbdb975fd1d9fce9a7d9dea1f7d99765f8d95d8adad93e8c61d73a36a7d6ef41f9d5f0aeced5624fd3d4c45b94d477408fd3ca01fad3c4eec4d3607d44d2af81d9d275a6bbd2244704d1b88831cec360adcea57d58ce6ba23ace576246ce2cc8fdce234b17cbc6697ecb8edac4c95bff45c8cefa8cc85ea5f9c4f0e310c4de855fc4214646c3a2b42b
  | 8, 6 => 0xfe62c681fdfe216cfd79f870fd68515efca68050fc3801bbfc375eecfb974956fabfe53bfa660d3ff9f8dd78f9897f72f8e3b4b4f8bd02b2f6cffd84f699840ff65c08bef439103bf3cf8b85f2e325eaf2279672f227466ef1c10ed1
  | 9, 0 => 0xf9034649f8a07337f5c1e1c3ddcf75e4c8e7d80ac1fff3ebbdf5ef6ab81f6c9eb7e8f329b1418643af6b49329ed41d53983eb11395c6afa98aab6e5f77cfa2d268906bd4672e5f96632224bd60f664b351bc40eb5152bc354faac72242e3220139d9d4113939be7b347272a92e27fb1729120b7406716fb106379493
  | 10, 0 => 0xf5c1e1c3
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xbb4d0c3e7366f0f6
  | 5, 0 => 0xfdf02513fcb3ae94fc47c074f915d801eb0b3d9ae1677a60d063c126c9f01d60c2d83b1bc1bbb905b640da7bb4f5f439b3ff50f9a2f2dfeea1c638e8a13657ec9af2a1e191c3ec90919968387e6cf18f79d4947d7887107776a8557c736ac3ee6825d04f657990eb63dbd1a962b9cb2b6008e9935be7402c5ac202fa507772ae5046001b44dc1e393eee0ab03d029218370e39f735c47bd133c3c282339f9b5f31e83369306ecdfd2a51dbe328c7f06a27b8372c26a0f33a2550d2c91c825f1b15546f8c0d944422062847c1
  | 6, 0 => 0x24fb702b24f134d324d4909524c6b52e2485b1ec24508778242a558123db736d2396e94422e2e6e52289c5b3205d1f631ff76a551f3351a01ee038671ea8a0691e93a0531df6313f1d20df691d10cea01c9b35da1c553b9e1a26de6f197e9e6f19659bd019176ee218c10e5d18862cc21823f51417ce08fc17bda86b174ea7eb16db7e9e16bf7bd9164aa7b61610454715fc4bea13c63e0b12d14ffc12b683de12acad69126856a0122aea0311b92d6611aaaf0610d5a8a8103183020fa6fce60f65035a0edf740a0d7f3a8809bfc9cb0918aa2207d1ae7406468383063d3a25062e1f9705193e8704a642f203a802ca03888b15014bf91201228bce00d57b39
  | 6, 1 => 0x46b590924593f81c4565e3394547cb0a44c04d4b43f898df43eec26a42db655542c906eb4200150541a00021415cdc1e411423c14097e7bd40931d4f4055bda140306c84400b8b463edc56213ed649823ecb799c3e8e465b3e8e1e4c3d170f393ce9b3d03c8e81913a9f52f93a31f61038139f7637a04f6b376e549b3621cd4135e2f9a93499699933340a8232f905b632921f453152326330b9521c2fd25c852f74c1cb2ef225322edf42e52ed9f4992d9d82732cdab3e72c7fc3442c7123962c4c97d62bc6bb642b749bac2b63355e28eb2f7f28cf28c52878cf2e284563c7283d22b32807db86270d3ffa269a496e269072f9259d0ed22567375a254f650f
  | 6, 2 => 0x62e392a262668a586250fae161bfbe2461bee7126197890e618ee75a6126f4316121d44560d5a6b15d3c4cbc5cbfa9c35c0ef10a5ad6f55e5a1e78915a0f888a59f11ceb59dff3b259ad88575976d8175960f892593145db58ffb6e55886a69c5885cd1f58846e7c585ab25a5845cb8957186f6155d2b21f55b0186455a9535c551be461550684655456f77c544fddf653f376ad53ab957c5372273051abaa015135927450ca544b50bcd122506236125012347d4f3d95fa4e5ec6c04da72e8c4d1bbb6f4d11e4fa4cfc0c784c9e3b104bc8556a4bbdb01e4b9e5f1c4b1bdd974b0c2f874ac5e4714a5ac31c4a04281c489a105e481d82bf47f5dc66471434dc
  | 6, 3 => 0x7c2376937be371077bd568d97b7bfd027b6523bd7ab556e67a6435df79dcd9a17912c6fe7894901a7885279778353e0077bf00a277320fed76b5775c75afa9a5759e45ed749419047486c3db7402da5d73f2d5d87399899b723ad4c172339b8f71bab72871b3788371ab0de770ef50d070ea8b0470237c266f4e82666ef1d10d6ec03e966eac3c0c6e5d98b06cbcdbc16cb1b6766b9be7946b1fc45e6b118a5f6afbae4c6adffa746ad0fcae6a3b167b6a1bb1966a17119c6993ddf46980ce9d68f17d2868ee8f2168bf026268950f95687321676853144267fd04cf67815e2d667754526604cd3265bdc08165b3eb9a658df1da64e73c7f63d6acf163b311b2
  | 6, 4 => 0x96d48bbf96120ba495d2eeeb95d2359194cca5c79444cbc893eb529193c61b4493c205fe9391cea892ee4608927a57689231e6d392129380920e70af92095b5491c82d7091b0ca7290d1cd1990546e5190154ff58fe5ad4d8eefb1b08ea6498f8e449e1a8de86bbf8dde060d8da259758d773eb08ad9b3458a70e74a8a5f4aac8a1cbb3089e9326289653fa68942c609890627cc88c2df9a86f22d6586f19d8586d06fc585b024d1858b45738561c90485069397849f09df84433aad8357f95a834dab8d8246b1148229e537815fc35a8110bf838105a91f80c1f45f802e79637fa0c7b67f584e1c7efa5ca77ce6832c7ce3737c7c508f877c435de67c23b067
  | 6, 5 => 0xb83000b1b806f460b74099d1b6a05bf1b650877cb641ffc3b580d31ab5619ff3b54b05b9b4f14a8ab40fcc6fb2283edbb1335d59b0e77207b08868e9af5c34bcaf21af1bae512b0bae391903ae31e59dae0258deadf1238ead5bae01ad486ca3ad1f5ab2ad12ceb1aa98082daa4385e8a9b0a55aa7a9e0d4a7310b1aa6bb01cca6a56e62a687258aa6662186a56a4457a4f84dcfa4d67cfaa3b0e787a22da171a1e695bea12b09f0a0eba7dda0871a1ca05d11b8a020982fa01e9407a00e76fd9f3679779e679e839d9dbe8e9d3e270d9cfdebff9cb4f1389c86ef1b9bb5de749b28fb399a69571a9a4e200d9a0eb30199a892a3996f0b0398c3785898c3732e
  | 6, 6 => 0xda1d746ed94b0e81d7ed077cd7c5b272d7540a45d74cb1d0d4b3579ed40bc05cd2f57aa7d2446f63d1368f16d0f3266ecfb9e55acfb6cc3fcec51ef9ce87372bce6bfebfce2b52d5cde004aecd2daf02cd0e6628ccf04af9cc13c641cbc8e806cb90350ecb44f68dcb15756ccaef7b41ca400c71ca123be5c9092699c9011539c836c68ac7c0f134c78eba6cc77f4a44c7636033c6cd56c8c6b88ac1c53a89c0c5083045c4c02fecc42244f1c4201a56c41b7616c3691bdfc368ec40c2839b51c225a7bec11ce9e1bfd505b8bf5db2a6be9ca002be4d8e48bde89da3bbe8030bbb7f9f32bafc64b8bade0dc2b9f0cd32b916903fb8be64a8b8915ec7b854c2f6
  | 6, 7 => 0xfd0afd07fcd88d28fbced501fac42996fa99a53efa6003f6f9d134d3f96e97ccf7d33782f6dbf510f648db97f5dc2e15f5c1e1c3f4287951f41283d6f3a6aef1f2953842f1e235e7f0fbb0d4f0c0eb53f06fbba8efab8f96ef27feddee2c546eecc6a63eecc320e5eba97802eb8900a6eae28f95eab1d4c5e9c3ac11e9742e2de9475420e92c58c5e8ecd1efe89f9e26e88a4de7e830109ae7b1c8cfe75dda6ce6f9e46be6e06406e3842ffae2a37a4ce299a3d7e265de16e1bef248e1874d7de156f2f2e14d1c7de0fe988be0b550a6dfacad96df7617bcdf3896d7dd747271dd2ea813dcfc4dacdbccd40fdb6791f3db38a4c5db1550f3daad532eda2079a6
  | 6, 8 => 0xffc5a994ff7cdd43ff16c1a7febf07f7fe1d920cfe1521a3fdcf405efdce23d1fd7592ef
  | 7, 0 => 0x5b692fa05afbeb705ae8089059ea4090599b1e205895338055fc3d70533916b04be0c8404a8a9aa04a6eb1d04a2737604987735046a0ba0040e45de03f869cb03c99ef103bbdbed03b41e7b039b4bca037f83850373340303613f1f0351f10e033b35270329895b0326f2a3031ed054030e032202e459e702e3da0602e0f542029b5b19029a34bc0293f713028709f102780899026c2cf702636c3402624497025b4034023161f7022d0d77021d153e0215ac98018269390181cdc80164e45d015405a00152d4f5013dc57700e93db500e3dffc00d94b6100c43e01009cdfde0092989e007a2d7a00771bb400572dad00322ed2001ee5120015f6cb00130228
  | 7, 1 => 0xbdf7f4b0baea3420b981c2b0b4bd3600b39014a0b07edb20afffe5e0ae355880adef9e30ad48c120acd9efc0ac6b2ec0ab034020a900de70a84e51b0a71b9000a714e480a4942b70a34795e0a320d520a2c4c190a2b6deb09f6ab5f09ee7cc809ebe4e309c84dee09b1f09d099de1000998abda0961e9c2095f735f0948316808e3661a08b641f208b3f7b6089a470a087045ae081c45ba07dda7cf07909f06076f8a130763a0a7075f9a9c0759ca32075095fb074ea961074a36db073f3b140733d60a0720752006fddaea06bb58e8069dfb940696c7e90680ae2406716fb1066e6ed5063946a10637949305e9794005e1e06205dee8ed05c3c61405b99740
  | 7, 2 => 0x11ae96ea118ff68a118fc816118db2fb11757f071153d7dd114f55641137573e11209ad9111670d011035e6810ddc6c010d3c90210d0bfe110a68b2b10897286104857b1102db97f10238590100680060ffb36050fea639c0fe8c2410fd961850fcfba380fceb0ad0f6fa76e0f19a8c40f0da6cb0efe388b0efb1c660ef475920ec514c10ea1ea580e9effa70e7644990e5780b50e3f47860e35e4b00dbdb9a20dbce8790d85dfb30d793b110d6a8c160d5c5ad20d58fc190d4883240d2046d90d08577a0cdbd8c80cc1086d0ca7c5ca0ca75c270c8cf12f0c82c8110c80de1e0c5e1b990c56e4cf0c4eb8d80c3de1b20c19435b0c17ddea0bf22d790bf1624f
  | 7, 3 => 0x1a566c4b1a2879021a103cc619f95ed61986c9dc1969ea221969a01b1938e03819186beb19148ac7190da06018ad9e4818a120c01889f57d187f95681869479e18432f421808da5c17fe374f17dc49b717c45c3117ab32bc167da0e316752f92166ba5b41656fd8315e9d67a15e5af5b15db3c3315d519fc15d2b4c615c5033c15a01c57159290d1158e4bc81588a46b1577a14715777e8b15369a85152ca70e151432b314ace4e514620c1a14238ca1142239391418ce2b140a2bf11408644a13eb1ba213d0f7fb13c16e9013baa8681361cb3b135b2e271346b82b13210a5e12ed9b9d12ce3669127a442612331dbb1225beaa11eb317f11dd088d11d1d888
  | 7, 4 => 0x20a9f2552075d7b72069c6642064bb04206243ef20422b5920289037201eb9c21fca28991f8aadcd1f68bcae1f56dce61f1ff2821efa5a1f1ea8a0691ea867ee1e4f9da91e342a0d1e08a27c1e034f161dfcd02d1df2f9b81dd43b501dcf2b7e1dcf030d1db4b4da1da380971d9bdb111d9591e91d9257351d72d0c91d7145581d70eade1d6bb8f21d5483d91d241d0e1d20df691d1362171ca0645b1c709c7a1c63af221c1044001c00901a1bfd3cc91bfd37611be578c41bdbba011bd668e21bcfb64f1bb8f3dd1bb8e8641b8577dd1b3003b91afbc6a51aeff9a21ad1b97a1ad129241ab2eaa61a9f54eb1a8dd73e1a7dd4c61a7c7c571a68db761a5c7ed9
  | 7, 5 => 0x264f9a91262577a726034c45260068fa25f5c10925f4784625ddce7f25d8407a25cf8ff325c0ce1d25bb66dc25a1c705259d0ed22596d74e258418d4257d131c2575a4a72568ee68256696ea255204012543d510253210d1251a400a25138274250f5808250963ff24fedc9124eb2c1624e44c5424d9043f24d78b23248e36cc247fdc38246d514624508778244b132f2434cb10243125b2242ce9fa242af49b23ee2a8323c7a0fc23a98c4e23960dae2356f2fa234bd8f4234374a7231cbe2822fe7bb522e64a1622b1cab422b160e5226d7d8d223bae96223a1c9b2236ca16221fabe921fa1ee321bfb987219f2c02214fd295210f7b75210103fa20e45b20
  | 7, 6 => 0x2e64f8e92e3965ef2e383c402e27fb172e01c2cb2dd6760f2dc38e182db44ac72db42a022d877ec22d4ac5bf2d4211c82d2720ec2d2281f72ce7ae9b2cb101c02c9163d82c484fa92c2eb2802c25bbb72bf168cf2bc962ab2baec3462b7feff82b780d212b67c0572b5632642b3ec9d92ae8ad5c2ad9345d2ab985e52a39e63b2a238dfe2a181a6e29829f93294f1d832921b7e229187d7629120b7428fc424628c6905e287ba046287b48c82872abf1284f34312833ead528166d1d27fbb4b827de985427d2c4ae27afb2cb27a079fb279c21eb2791ebfe279083362782aafb275a55e5272f18ec26d89fae26c413d926a4e7a9268c57492675dec5265030c8
  | 7, 7 => 0x3616840635f5d7b735d1f01c35c99c8c35b906e635b1acb735ada04335a37f17358f67c635598b99355174e334d60e4c34c63a4834b01ddf34ae48dc349c76be347272a9344c445c342e4ebe340ebf0c340a661633d7156b33a3d82d3357205133489e73332c8a0a33052c5332eb3c8432ddccb232d9ea9a32b16166329629f832946e5a328bb1d9325658ad3242058332179c9031f1c9ec31c7eb9b31b2f10e31a0a9603166996e30d0747530cb83ba304aeec5302b6e2430201edf301a1ddb2fccbba42fb8c7c72fb1058e2f6b33d12f5b1e962f4270182f3d7c732f33038d2f2d397d2ef267022edb40cf2ed7ec6c2ea3219e2ea05a0e2e868aa22e740494
  | 7, 8 => 0x3d3986773d0bda083cdd67143cce7cb83cb9d43b3cad2b5c3ca272863c98cc443c945b683c802cfd3c7656883c64735b3c3f3fa53bb80c863babc1b13b8c944d3b202a273b0770a63b05509b3ae3513d3abb305f3a9f1fd63a9ed3123a7d46c03a620c8d3a3506ac3a2dffb33a050c9039fe8d3739f7a9e139f3637439d9d41139b78ae0398a92ab398757e23964f6fa39443e61394326953939be7b39193b0d390e3f0539001da438eef43038c94f0838ba226038ab2542387790ff38437ef9383f06d13818c38d380a015d37ff985837fc0b4137a419ae379494ef3788b94d378256ef3719492936b6761736a0abe636982d9736551dfe365341aa36481b04
  | 7, 9 => 0x4479810c444d9773443496bf442d2cd544158df9441101e843ffd54343f2b53543d21a9543cd6ee7437926234364858e43638ce1434ff5ff42feb11842ec46f142e3220142da45f842d62c9242adb53b429c16f6427c286a4229c364421ff87141b9342c41986ebc41779ea54144679e411f8a55411423c14112026d40e9e11440e16d8440d7d2bb40c42bc640885571404f5e314012dab6400b89783ff940e03ff0b35d3fe33f423fd85ff03fd0c1133fa59b413fa2067f3f8de9293f8a80533f6e3e1f3f0b30733f0b091e3f00a7ac3ee704ca3ee5099d3ed5b7c23eb2da7b3ea07f1a3e9dade73e90302d3e6ef3db3dfb15163dae70283da14df23d6b2455
  | 7, 10 => 0x4b4bc8584b3fdd014b2fb8de4b2c74814b1918a94afd72184af1a6524ad59c3c4ac686194a942d9d4a7a18654a4487994a26d0b44a2352264a1d376d4a1146f84a0bbcd149f8bd5549efb34949ad621c497bb45c494fb840492441d449194fe648f203f048ed845148dadfdb487f54bb485eb4aa4849d5f847f0a1da47d039cb47b1d9d947a80364479a112d4788da6a47535a5047283cfd471fe94d46efd9b546ed9af746b914f546940e2e46920b5d467aab89464a2c3f464466284643b8724632fd26462eb9b6461a07924603360345ff3a4745fa531645f6978b45f4296345a5fedc45230c5c44f6175b44f042e244e8257944b92f5b4493f36c44809b4a
  | 7, 11 => 0x52b21e3f528373085272dad0525394035213f0825213043151d2729e51c3b1af51bc40eb51b9d74e51a17215519fdb2c5190c9f451906f875189d6915171f860516723135152bc3551526024513e2ed75135927450cd8c58508d36cf505ce318503cc72050122d0a50114a454ffb8a1e4fc0aea94fbf97464faac7224f797e074f78a8604f5e36244f5804a34f253e954ed892ca4ec9e0cb4e7ee1844e71cd974dff654b4df0cf7e4dd4dc6b4d95d6ab4cf8d0f14cd3bd234c7604c04c4266494c42401e4c2eb1364c2c47bb4bf84daf4bf78cf24be0b4f74bc52c804bbe377f4bb49ffc4bb2494f4baf851e4b94f4754b91bbe84b8849c04b669baf4b507c88
  | 7, 12 => 0x58ba711758b4afb058962cad5887bf4b5881f6505869f58c586460da5860d439580a952357f19a2c57af2b7d57abf45a57abe46557a0b1295799358c56adb0c456a512d256a16dbe56510bd4563395ec55fe760755b867f055ad4cdf5580345055505b3a5550338755451c8d553b46185504847a54f7cee154d7dcfb54d2122d54a89ae454a10f6e548a61f85489a45954876a9a54868b3e5473693c543b4710542d67ec542abba7541423e853f2f93f53e8458653debb9553d2992753bf765f538808a95386749d5349a3aa53226eff5318ca8f5312d5d953086f43530538395301ce8852ebb7d452eb8f6352d4794052cd1b2352c7945052c344ae52b60129
  | 7, 13 => 0x6072beba60347c035fecca4b5fe50ff25fa4f2c15f8863ca5f05c3605efab08d5edc6b1b5ec76d585ebd11ac5eb2997a5e9303185e56bc7a5e322ec55e2d401c5e200f3f5dfdba5d5de31cb45de066415dce05315d9190d85d4aff1d5d28b6575cf6e7185ccc3f215ca5e0475ca266aa5c9d92a15c6eff7f5c53621d5c535aba5c41d3615c38c5495c2e7af65c24f1185c0ac9325bbc25d65bb82f335bb6e3645b832e965b80de485b3269ca5b205b845b0e2e175afec9fe5ac70a6c5abecccb5aa7553a5a52e1885a3fd4035a376bf659f771b659cd780659cc72a059b1ef37599aa4795976cc7b595c9e2f58ffb6e558f5e72258f15d9058d9bedd58c5f961
  | 7, 14 => 0x664478be661f837b65e75f6665e248f665b38b4e65a92e6865945fc56579ea77656a85c3654dfa7865499b71653020a6650b41e564e947fa6458719a6454f08e644a63586434c92763fc5eb263f19f8563eeece463db017263a316f863a30359639e79876349088963466ce2633cc7f0633c0fac633b463c6332ef67632f6a22632224bd62df83d362d171d962cde19262abf668629ddcfa62764da96246f7d161e5206261c86f0561bfbe2461ab454461a39a57619b79a8617c0ceb6151ff546144ccdf61378ec0612750956126f431610bbbc560f91d9c60f664b360ec3f7c60de5e2860d1fa7560d000f260cfa68560adb87360a65a1160964c5460949977
  | 7, 15 => 0x6c7c10386c726f686c65aa986c59726f6c3dfdf76c368b836c358fb16c30b1476c2bea1b6c233abe6c12a7fd6c080d696bfda4656b9355166b92f10d6b6fce006b64a75a6b3664d76b33105c6b2c6c8a6b11fd6f6afc6bc16af3c6c16ab395da6aa1683d6a71e7d96a6915ba6a58242b6a4200a26a31d0586a20757169b955f869ac416669aad1a269a1eb0c699732bb6993ddf4698f1bdc6984ebb869579e93693b80776933f5ff68f157fe68b77ce068906bd4688a023b6868f9b46850cfac683b947068265af367f59f0c67f01a4a6772e503672e5f9667280e54671c725a670bb18d670043a766f1908466e6ce1e66cf7d6466bc1a25665947136653a0e4
  | 7, 16 => 0x72c602c072c006d172be4f1072b2fdc1729cf943728875897287b0ab727b8b647278164f7269c236724aa2e0723ac636721a901b7206be3471d9160b7199ee947199e04d7180ffb17171c7b671692654715e2aa17149021a7146c12c711b909c70e1f15670deb74b70de5ed770c280bb7080dce7702ed41d7024edf4701c8ad96fe7b4066fc374906f9848656f73b55f6f739b896f5ceed46f36bc7c6f1c15eb6f100ba26f014b376ed286146e9e8b346e868f186e47f1bd6e3e68076e3e1b486e3532f36e15d1b36dbb14be6db0ea2f6db0131d6d6f5d256d5e7d846d53cc096d0564576ce7195b6ce50b6e6cd240a96ccd0f456cb22d776ca827be6ca1509d
  | 7, 17 => 0x7957aab97956dea57949b92b7931c008793050a778c9fc6c78bc769078a89379789aab8d7895b2797885279778814a02786c82557855eb567848f5607842316978407a277822e416781b3d6e7819473477f5ca7677dfaf8977d074d877cfa2d277bc91e77788a7a5777c8f867759e2dc774a5a067718c7cd76ff64be76b0cfa8769539027664b4f27631a0807612da7975debf7275a8b81d75859221754d829e7531ab81752f670c7525d818751c01a374f4ec4674f36a8674ef5ea374e5882e74c98f8e7498fe97746997cc74644d72745eaf4e744db3c3742a438d74042b037403912073f7bddc73f0686f737b06fd734abfa4731d352572f8ec2e72c7aa7c
  | 7, 18 => 0x804ae6a08037722e801d00d07fdf105f7fc4b4a77fbfb8df7fb7ca367f5c01417f435d0a7f353dfc7f065f657efc88f07ef039847ee5d2db7ed976d97ed895677ec70dc97ea0f3d27e3db6227e360dbe7e0fdb667de357cf7dcc89087d8be64a7d6a9eca7d3d78847d2b9e267d0d2e307cf1c3087ccd33e57cc67b117cbc98627ca561237c8a3f537c6369177c5e63a17c5064357c4241df7c34e2317c3039447c2493f57c0c660b7bf3be897bd1dc467bb5b45e7bb09a847b9627aa7b3693e87b30519a7b2d49277b18e0577afc5ae47af2846f7ae443bf7abc9dcc7ab8702d7a61b19d7a540b287a2a2e6a7a1d337279e5e268798e01f8797a3d15796726a5
  | 7, 19 => 0x888709bf8877a2bc884d2ea188389d418836f7c48810e07687f25bec87c3b2dc878129aa877f784a86f22d6586cfe72f86afaf7386acfbdd86a79cfe86641566860d47e085ee438485e46d0f85a8baae85989c8a8547385885472c48852dd69b852c160f84ecffcd84956893848c00798485bc25846d0b19845c5d548428ad7483f05c1783e6f45c83c2e4e283b66b0a83ae5f308397517c8397057f838cf7fa8385c22c835a2b58831530f382eaf92482cc739d81e02df981bfc01c81b4abe9819abbbc8197963981939688815ef29f813c69c480f924e180d90ef380d12c5280c56c6e80bf391a80bcff7780a76c7080a655ab808686b4805f7c74804c4534
  | 7, 20 => 0x906ad43190612727904e883990391ff48fe6235a8fe0a5098fd784198fd243cb8fa1ec458f850a688f68bf158eea045c8e5b58088e3659928e3563ff8ddce1c48d8a6b948d7ada4a8d7823fc8d7031868d6e77218d1d64c88cffc0fc8cc880b08c57bf728c4fe0968c4b83328c0ea7be8be533818bbbce448bb5f4798b91f3c18b8d09538b8578d68b6c68898b54423f8b1580368af7017a8adc9c808ac9d9358aab6e5f8a8122638a5dd7f08a507f468a4b9d1d8a145b378a009dae89db494489d0bed989b3b3e789a0e89b899babc8896c7727895c6a70894c935b8945888c89192b5e891571118900421588f1407e88ceb5bb88c79b5388c061ff88aac8fb
  | 7, 21 => 0x96f6627196f25af696cfd66896cadf50969dfcda96724e6e965a48949659b24d963183ba96173d3a961156f295f0c3de95ec32db95db8bc295c7b1a995c6afa995bd054b95af772b95a90619954d84c2953b181f9517c59f950be9fd950a38a794c6f86a94bcd48394b67a0194ad6f2c9474d8b2946b91e49448cecb93fbd71a93b4475793a82c699354bb409330b6b7931b410f92f3e16992e5809a92e2c99092c50f6092c4a10c927a7efb921c9a499214630e9213736e91d9458291cb6da591bf20da91b0ca72919864f9918abf11917e965891772a7a91612b709157f400914b074c9149e1589149396b912d2c63911f0b4490d191c290cf1e5f90b4ccaa
  | 7, 22 => 0x9e01af4b9dfcb8059d97666c9d93986b9d90cd5c9d73e40d9ceaf11c9cda40219ca54ce09c88d0289c7cb4289c59bc5e9c46a6259c06bf569c064ec29bd338169bcd12ec9bcba1c79bb9a6c89ba021c29b8f3ad89b6105149b5cbcd19b0af6549b0738959afd09209ad5e15e9acc0ae99abc4b5e9aa254c29a47daf69a41e4639a305c0c9a27ce3b9a06365c99ded56799a831e3997497aa99545495994a8923993ead2d990e1f16990ccead9895fd0a987c0346985a6fc4983eb113983e610f9834fa32982283a9980c358a97df9ca297df7feb97cb7a5497c7928897c37ad697ba6950979877399796b81a977b2a339738c31597200c78971f118997098ca5
  | 7, 23 => 0xa3773528a35af45da3523dcaa3323316a322ff7fa3146c49a2c02d19a2b9ce93a29bedaea27b09daa26fe530a26f773ea25f6468a22da171a2189ecca20e17c9a1cd24c0a1734b2fa16e5995a16915fba138279da1205cafa113105ea0fd86a9a0e96116a0e95149a0e2f2f3a0ce67c1a0b6697aa09d2c92a05d76a8a05d7113a05d2e8ba05be00ba04a42aea02e522ba00bd121a00505b79ffaa4c49ff8b91f9febd1a89fcbfc709fc6de399fb332099facf4149fa7490c9f9500b59f85a2109f51e9b89f4d178e9f2adb169f1b9f6c9f0c67939efacf559edbb6c19ed41d539ec795b79ec75df89ec6dc689eb74d7d9e6ff3419e5b036b9e56d2b29e037efa
  | 7, 24 => 0xaadae1c2aad25eb2aaa03d27aa7442c6aa6935c1aa66121faa0ff6dca9e09ef2a9ddb97da9c486f8a9b844b7a9415ae6a93808fea8ea64bca8be3bf9a8ba768ea8b463e3a89baac3a87f934ca862e058a85a4709a82d737fa7e02831a7dd48eea7dc9327a7dba6aba7c02c66a7be7a1aa797f572a792a7eda79013eba781b6c3a7516f71a7439bdfa742ed9fa73d9141a710441fa70d66f2a70a4b7ca6f64d8aa6f29257a6a74b96a6a66eb4a6a48d3da69041cba679fb5aa6779109a660609ea63377aca602856ba5ee0f9fa59f49cba5946c5ca5630a4ea51f4024a4ca08aea4b4d4bba45e40c9a4496fa5a440cab9a4153c0da40bc0baa409e830a37d83c6
  | 7, 25 => 0xb0bc8d3cb09bf5ddb0940286b083b472b07fb646b07c5cccb060e4f1b0597857b0445aabb03aa983aff3ecf0aff2a3b3afb0bb33afb08ba6af96e312af8526caaf6b4932af59a1c9af43e183af35b6a4af026ebeaefc0ca1aef68793aef0d260aeee2229aede08a6ae99dfd8ae7466bbae731f7eae4cdcfdadb276daada76787ada60929ad9a265dad95652dad7e3d9aad1c35fbad10f855ad081d59acc66ce6acc0c6aaacbdedd1ac72c2c6ac6807c3ac5fc8d6ac5681b9ac48a6b1ac3d4914abf36491abe364bcabd53b86abcd5bfeabc4f92cabb3f68eabb003adabac6e20ab77066eab758b53ab3ba194ab363b51ab2ca11eab27a582ab1e77d3ab00520b
  | 7, 26 => 0xb7ed262fb7e8f329b7e5e9b1b7dee2b4b7da5b5fb7a62a67b76de02fb7695ca3b72ace5fb7253b32b6dc4c72b6d88dafb6d1383fb6b51e32b6b03ad5b658f61ab64eadbfb6494871b609b1c3b5ffdb4eb5e5a5b2b5a932dbb5a6deb1b59b83b3b58f8410b58d1d8eb573dd42b535b621b4ba73bbb4a96725b47c4173b474c1dfb472f1a2b45a7560b44c4039b4409e57b43c2938b428d68db41c1a9db41957efb40cc5dab3e42f22b3d527feb3af387bb3a311aab2ea83c7b28188b7b280a194b2747ddcb25b6374b22aaf6fb2022723b1f43666b1e8362ab1e6c96eb1e6b24db1e617a0b1d30ea6b18a9e0eb1418643b0fbbc98b0faa7bfb0c7a905b0bd4627
  | 7, 27 => 0xbf0b9011beeff231bee0ac4ebedb699ebeb315e5be9cf1babe95d56ebe89da1dbe8650abbe35c32dbe35b7b4be043273bdfa12f1bdf5ef6abdf25d57bddb618ebdc7e258bda55f92bd998699bd96b306bd7895f5bd639afebd5c1945bd25ad4fbd0b0a1cbd061aedbcdecef7bcc824f0bc7e8e44bc76c345bc754a41bc726436bc6a1564bc2545f9bc06a979bbeebdf3bbb5af88bba2ea2dbba2d28ebb60bcbfbb3e4684bb13d731bb12db26baf5fad6bacd552ebaabe707ba878c7cba869b6eba846311b946b8bfb9452382b93a1414b91e7a79b916903fb8fbf1a3b8b5d43bb89e4678b8838f5eb8740292b8685fb5b85364d5b81f6c9eb807857ab806f460
  | 7, 28 => 0xc598c2bcc58e3d1cc53c1b8ec52d6ad5c50a1d81c4f615b3c4b82de2c4b82062c4b528c0c4b0a265c48fd476c46525b7c452f615c452ae14c451c1cec45063fcc43134a5c4161806c41259eac3ddb6f2c37ec304c377db2bc3764d00c36e04b6c365d63ec36579a6c35ae091c35a4855c33e000dc3342998c33317e2c321e4d0c3196f7ec3105b5ec30c62e8c3053673c2f96e1ac2ce4de1c2a21047c294b052c269db4fc2688d25c2407c7cc227f392c21a6cc0c20779e1c1fff3ebc1e0d34ac1c8eb4bc184ab82c1680f88c137f6d7c12b3414c0f810d0c0e27695c0c94cf7c053e708c05231c3c0498bcebfc24c01bfbb93cabf7514c7bf655036bf247a5a
  | 7, 29 => 0xcc485807cc149d93cc0e876ccbe08045cbc60c31cb8edac4cb8ea4cecb8981afcb7d9b6dcb749c28cb6cfa0ccb4dea26cb174e05cb105421cb0463cfcacc0381ca8523d8ca484972c9f0b267c9c8da36c9be1847c9bb0038c9ae47e3c98c430fc989453bc984a955c979bb52c975bac7c96c299ec94b6f71c940ecb5c90ce64ec8f2feb0c8e7d80ac8d9a5bcc8c39bfac8c1713fc8766f60c85ea5f9c82d31e3c81cfb07c80ceaaac808ae22c7d5108dc7a2a315c7828ffac76b8bd7c743ef67c72d1122c7123231c6e50697c6cfd404c6aa28dfc68cfb8cc6701c72c66a055dc664f597c651d942c62d016fc5dc56bfc5da0f49c5c9dd30c5ba0111c59b15dd
  | 7, 30 => 0xd3b2f9e0d3ad953bd3a580dbd3976b60d3435383d332da55d31cbd3ad2f57aa7d2e13ad7d2c11b79d2bcbad8d26e0cf6d2691d8bd2013166d1c06130d1bf3f68d1835465d1760688d168f69ad16421ced163327bd154f218d151e27fd0d0c3afd0ccecead09d0aead0933261d0922019d08aab5cd0590e76d048f5dfd040a866d01f931cd0189a73cff34409cfc73533cfbee118cfb6cc3fcfb4ef9bcfa25557cf82b708cf7f0b07cf65d49bcf497608cf341d99cf2e3e97cf22c2b2ceaf388fce9667f4ce594cf7ce56a7adce44b40bce3a40e3ce22c898ce0243fecde6162ccdc9111bcd87c778cd7da866cd50eba8cd46350ecd460096cd4246f5ccd1b316
  | 7, 31 => 0xd9eac05bd9e87a86d9a8886bd94dcf92d93af45fd919a79cd8f3ed4cd8e65478d8e51e7cd8bf53ded8b9c498d8b9179dd8a05c23d85caebbd85409bbd84ebf6cd841e62fd8357418d833b522d8165404d7e7668fd7b09328d7a77781d7600a51d75b9be0d74d7783d7341de0d7324632d70f3455d6f420eed6e8ecbed6cce9dbd6c75f7dd6ac2ccfd6ab0f38d6a52af3d6740a00d654b3f3d6493fb0d62f9cb4d5fdb05dd5eaf417d5bfe599d5b112a6d59e6e1ed576116cd569791cd54ade81d5477ad2d543f097d5361ecad5244546d517311ad4f24144d4e73372d4c860e4d4bc9d70d4b28b5bd4ab9bccd49c249ad4136da3d3e368bed3dcb289d3d139b4
  | 7, 32 => 0xe2701f2fe1de881ae1a3aeeee161148de15c282ce13e6917e118f1a7e10cd858e0f971d9e0cc9003e09217a9e08d5a1de07d77a1e068b727e057b167e04db315e01e654ddfd02bf8dfbee619df733dbfdf5a3664df4aae63df4a9a49df1ed083de42f251de3ea1d1de370769ddcf75e4ddc47d43ddbb5316ddb2a0a1dd7eb9b1dd472f38dd369033dcf776f5dcea2033dcdcb8bcdcb5b394dca70b78dc626805dc32c90edc3068fddbe51605dbbf12b9db860872db8408b9db7cecf4db5d999bdb112d29db0a9bf5db005bc7dabbd621dab91dd3daab51ffdaa8b4dfda7fc64eda749fa8da64b752da5784b1da4f8b1fda3fc912da3bcc7ada202737da0b3c69
  | 7, 33 => 0xeb2e6691eb258a25eb24901ceafa6f60eae9456aea7ac361ea6fbc3dea525ee2ea265f51ea264fd1e9cd24a8e9a50c4de971a5b1e95ef191e9598d33e94d3eace943f9a4e935e445e930808ce8ee823de8ed79b7e89a94b6e89143c0e86751efe8491062e82d76d1e7fa99ade7f6d5c1e7eec4d5e7b2e4aee7609006e7541024e74e0d5ce710c2bce6d98107e6c00e4be6b48303e6b28ee7e668eb87e64afb24e6375220e61f1f10e61876eee611a5b1e60ea079e58876aee56c86dbe53ff283e5333f30e5333344e4dcd280e4dac5e3e4993971e462bffce41a4925e39d5196e390f311e38fabd4e37266b7e367b309e30bfec1e2f230dee27e9fc5e27b6f58
  | 7, 34 => 0xf023fddceff7d852efea33b3efc6617befc3069eefbbd210efa0bbadef9ae636ef96a41eef95c430ef76def3ef71cdd1ef5c3d82ef38f9cfef321559ef15b58cef128e44ef064d43ef02a3c7eeb6dd60ee9bbfdbee89d147ee7b4789ee6b26f0ee647348ee57d4b7ee3b06cfedbaab41edabfc72ed95e7f9ed94d48fed814c12ed7fea57ed7f7bd9ed6ff12bed2b56aced2a42d4ed293f6bed2064e8ed03b441ecf6e7b5ecf29e8eecbb57f9ecb547c0ec8df60dec8a687dec77af1eec73681dec551359ec4fcfcbec4b4f31ec475ab5ec30a426ec158f46ec0faf1debe7c00bebd22f20ebb9b8f2ebafb8a6ebacde8aeb9c3e7eeb814a58eb6ed555eb470b6a
  | 7, 35 => 0xf7018e15f6fca1b3f6f9836ff6b96a1cf6acd655f6632e07f65c08bef658d3b5f64029f5f6378dc1f6356f7ef5eb00f4f5c1e1c3f5954997f58fd92af561a4ddf51db295f50f5e94f4fa209ef4b58167f4a05b37f4504779f434e438f43178a5f40950dbf40045a1f3f7f5f4f3d313d0f3cef03df3ca218ff3b3e4cdf3b261c4f308fda8f2e153c9f2dcaf31f2a50116f29d4314f293c93df28dbed9f2824af6f2809aaaf2656209f232379df2279672f226b055f2243a23f217c405f209eb3df1f4a23af1b8bc18f1acaff5f195ffdcf178de23f13a605af100cc95f0f7781bf0b3039df0aec8d0f0a367faf08e99a0f07c4510f06ba693f060289bf051fc56
  | 7, 36 => 0xfd3a6391fd08d2c0fcdcc6acfcbd7447fca95115fca68050fc4bfe6cfc353158fc0bf24afc093b7ffbf81131fbd7b133fbd12759fbaef764fba56d86fb9bd34dfb9a9d40fb952a6cfb8691b3fb7386a3fb6e6598fb57a126fb49d2e5fb311874fb2d0dcdfb270fddfb11867cfb0ee1cefafb3f4efadc30dcfac16430fac0379bfabfe53bfabe877bfabd8b30fa47ce04fa0946d9f9b10c63f9897f72f96e97ccf91c113ef9145973f90484cbf9034649f8dc22bef8d65b8cf8d493e5f8a07337f86af26cf864423bf85eab38f84697f6f8305315f7e0184cf7d7c40cf7c0f4dcf7b8ed94f7aafeebf7767dbff7697ac5f7573a2af7549ea1f737ce3df7337440
  | 7, 37 => 0xfffe3a8aff9d2276ff644d9aff3a6965fef44ee4fee5668cfedf5d70fed3ff00fe7d6a90fe0b564bfded148dfdd361f2fdc3cfdefdaf3fbdfd92d616fd91a7adfd903622fd42adb8
  | 8, 0 => 0xc859f6e0bd7b74b0bd00dad0bb3c2ec0ba1486e0b65a85a0b64fd180b60b6120b2d3c0f0afc23a40a6ce5cb0a64cf170a643ae409ebdb2b09508cae092fa0fc092b8f9c09162607090ad98d08f86c7308f7354708c9408a087082ca085e12720836a7ac0824f2350793278c076a49b50763cfa2075fa7be074ea96106716fb105e9753405e0a7e505bdf18305b520ed05495f9e0540acdc053e39f6051cde0104cbdecd0454a63104237fd404131c0903cecea403bc12b003566eeb02d2deaa028c0c57026d3d8302545a1202432c680238056b018666100156cd3a00de6d8100de250d00cd92f600c1da4c00b899dd008213cc00731478006abfe40046e71f
  | 8, 1 => 0x19ac1cc919853ff819678fbd195342a318d544441884d9661822065417fc49a717e28e5a17d9827216c428a115ba8a03158ab62a158010611567d7e415490910154374e014b9c6cf1462bca9145f7d2214556bda145468ef143328651419cbc61412badf138ec9f91350c6a7132c00b9131c22af13104e3e12d6d08112d11c2712a84d06127c0d1911b5f32611a2a764118ff68a1101c41e10adc878105cc8521024013e1004b9670f1c1fb40ef2c3240eacb4e20e99d7590e92f28b0e8372e60e73140f0e417f3f0e4076d70e3bbc5e0e01e1400de931140db4c1470d7fac5e0d77857f0d3be56b0d2c34290d1870810d08577a0cfa1c960cc041780c992144
  | 8, 2 => 0x237879ae23725f63235b4fbf2353ef8e2342f58f23372a762300b10122fca62922fb1a9822dc4bc422ae0416226b37b7223bae96222ca4be21cbe984216ebe1820ead85220e9b76120e1de62209b60c6208ecb162083192e207c9eca20788fb420644a5a2017e1021f995d341f6dcaa01f46ec6e1eeb40381ee4195c1eb12ddc1eae64c41e9506d21e8d7e0b1e35f3271e32c8bd1e083b981dfa53131dcbe20e1d2354dc1cd1a3d41c59441b1c25709f1c1d05681c0587e81bbb5a841bbab00b1bba68451bb8f3dd1bb8e8641b8328391b3864871b28d11a1afb66c31a83070a1a68275a1a67b98d1a5a36861a4b55a01a3925431a2beea619f3583919c6c4dc
  | 8, 3 => 0x2d4211c82d21dd342d17b1c32d0605d62ce5cc8a2cb515d62ca5f3622c89ff622c87e8562c7b3ab82c2ea6ad2bf899752bf09ce82be380212bc7e4bb2b8df1b82b7cec4d2b6da6392b57d1a32b52d19e2b111e8d2b00ede02afe8f892af4fe912aedf6af2ac965be2a950ad32a6808182a60d84a2a2be57a29b7434b299086d8298bea7129860cfb2971b804295570fc29547039290dad4228ed15c028aa56f7284f343128166d1d280a4161271ff69f2675dec52625bb48261faaa125f302ce25ca34cb25b927b025998c78257faf98252a7312251dd7462506e67f24f86f2524e2373224bd5bfd242c3cd824188f442410105423f3ea9723c969c623af8a2f
  | 8, 4 => 0x38c5fb0b388dcca5388c1fed38432ef5383f06d137d8cd5637befd2a37a329a037a253e13797dc023751041d37256cb336eb9195364e2af035d1f01c35c19ef135b906e635976d0c352e2a5c34ce7dfc34b0a7fc34a00cf7347c53183477f59b347272a9345b5df9340a3bd033ff95e233fc92fb33d7e4a333b2cd64338d7836336e24c7335fc52333449007333e00b932e1276332ce0f3132a2a9f7329a61ca31d5c51331b3a4e7319a6640316c405d3166996e31608b223125f6f530fae6fb30dc582130270e303020a33c30201edf2fc44b4a2f9ab8592f4270182f35d11e2f31c5e02f24a9ea2ee6632b2e27fb172db42a022da7f7322d90117c2d6562bd
  | 8, 5 => 0x42d1e15342c705a142bd074f42a55cae4279d60441d2ba7241b954a341a420be41696c3a4156acdf411423c14112dc84410fe8db41040b2840d1e0f140b0974a408cc3d14070ae34406280f63ff34fdf3fc26b603f7cda803f6e3bb83eff9d3b3eab66733e9009083e7b4a083e75c25d3e1548593daf50223dadd2bb3d70ba303d43d3a53c64735b3c3cbf563c34df3a3c184fef3c0c633c3bfdefc83bfafc1e3bdf20f43bd8e72a3bcf312b3bb6621b3b9177683b6c5e193b66303d3b38d1943acd28b63a5fe96c3a4ebc2a3a38b3513a3529f23a27b2b73a08e3e33a05752039e9825539d9d41139c9d50c3976f127393a5b5c3939be7b39126c7e39001da4
  | 8, 6 => 0x4eac42e24df4d97a4da8f4434da72e8c4d5ee8f14d1e16e64d08f93a4cbc5d704c9d8e9c4c98e63c4c72a3bd4c58b0ad4bbe377f4b351fe64af321db4ad716594aad6eae4a8961ff4a864e124a7a18654a76d9e449fa797b49e94c6949ca8b6549b3d4d6496bcee6495f9375495f2010493d5a9349037f7548e733bc48b258ef48a9effc48a138c248939e9148938a1b485f14ef485649aa4804d5fc475c30d8474cb6fe4747e3be47283cfd4726c7da46d85e8846b914f5465818dd462e98eb462486874607535145c1b3754571f58544e2351a44e0203b4493f36c4479810c444c45294404551e43df43f5433ba8e542e6806942e35aba42e3220142dbd623
  | 8, 7 => 0x58c8d45758c4358d58c343a458bb5198587d84c2585579655844edd05841ca105827217e580dde4e57e926fa57db691a57c7efc4577513cf5760eeba5704611556f1b81f56bb0f8256ba44635633740755fee27c558aa583555555085543815a5539458554fda57154f06fea54d6727354b93f23547fd263543b020353f405c653bb540453a4418f538572bb5358d4d15351cf4e531e003a5309ffe252cf2707521de7a1521d7e8251f7e0ff51f39fd251bc40eb51a9da3b517b26a4516d1ac9516c82995152bc355147c329513592745122e7135111f170509dfff5505e63cd4fc6e7994f82f0914f7777b04f66692a4f55b1994f3e2dc94eff9c054ee2bc57
  | 8, 8 => 0x63b8310f638bafba637ab59f636ca9f06332ef67632224bd631ce2926303779762f577cc62a76eed628916b8626d93cf6264b51e620e5e056205d8946204c1d16203ae7861d650cc61d1a3376151ff5460f664b360e46fcf60d99f9b60d8ddd860a20104607c86716027d20a601d7a36601d656c5fd269615fab27c35f7d64a05f4728b05f3bbf1d5ee8150d5edbf8195e047ea65dfa4c645d88d69c5d2053265ce442d45c8d32bd5c547b085bfcad0b5b7e9ad65b7769fd5b6696ce5b659f0f5b3c36f75b0e05c35b010d7c5ab618ce5a583a1159ffe03c59fbe69559dfa24f59c6087659c56d2059b785a359868d98595b672e591d08e25909c26358f19648
  | 8, 9 => 0x6d6e766c6c9cd9746c7c10386c4845716c2e5f6b6bddf6566bdab1656bd1d05a6b98395b6b8e49d56b6efd486b4019296afc6bc16ae3be766ac4f2876ac452016ab7d1e46a8f7eed6a8dd1136a8d91556a81586f6a7e65ac6a6fc41c6a0cf10a69edbb7d69aad1a2699b0e9a6998abfb692d72af6926c82668f6bca168c0b16068906bd4688bdf69686d10956850cfac677f1198672e5f96670c5de266a025b8663728666600b6316560d87f65266fab652528ee652137d66502caa064c26bc464b99d7b649363da6462b50a644e52366437c939643090c86425cba3641b04216403ded463f1bd7363f19f8563edbcfd63dc6de263d9eb8963d4f62763c2292f
  | 8, 10 => 0x77ffad0777ea4f6177dfaf8977dded8477d77bd177cfa2d277a412667796625a777c8f867777b771773e5d8b76d9ba57769b9c9b76909d3e76334bb275ee6d4775e033d1757b427b75545f4b7537ad5b74ea299274b36cc2749859317492c59d748a949b744c5cc7743f0c277415e3527400d19373fb28e373e27d55739f111e73971f03736897a973322296729852927268cf16725e3fe3721f221d7212fac572018d4271c7b22471892d897180ffb1714f526b713dd40870f3e5f970de5ed770d44f527099da54708e54b0705ab8816fbb95ee6f2c5a3f6f1918b96f08fe476ef8ac436ed286146e868f186e0c18906dbf510d6dbb14be6db70c7b6da2b07c
  | 8, 11 => 0x82bf7ec882703ded81ff527c80f3754e807e4b488077f7d080697ac6805f7c74805ec42480349195800b684380056adc7fabefdb7f99ef7f7f8214027f599c087f2258ab7f0e61307ef6c8f67ef496157eeda17b7e69425a7e584fb77e54807f7e2ce4147dec1d2a7d7f986b7d51b0c97d5127667d0dde7d7ceecddf7ce5377a7ccece6f7ca5bef37c7bb2c47c1837827c05a95d7bd2882e7b8c35067b8a58867b803d507b7aea557b1cf2827aeee9a27ae6790d7ad3bdb17aae34467a9692c77a3fbfe07a22df9379f3cd2a79ceb5eb797bf1457908a88d78e924f978dbb97978be927e78bca7017859d3ef7858353b784884eb783cda6a78166bf177ffe710
  | 8, 12 => 0x8e8c43ab8e4eb46a8e0f950e8decd2e58dae9ed48da4a0398da34f8f8d89ffd38d7205bb8cc7c5708cb65e248caa81788c8dea528c85317c8c1f5b428be55dee8b4562e58b1580368b0aaf728aab6e5f8a83d4e18a3401928a05908d8976aa1c89723275894c935b8912d88688ad97d088abe5ba888972e9886b0ac98811fef187acb281876698928753a08e873a0ad886fb144f86edc97886ed76cd86aff2b3864bd7ce862ad06985f0f54b85cbfaf585af0ce38561c90485480ab08514c83384fd79cf84abef318497328f848ab93c84677c8a845d7ec6842f0dc18410cc4583bfafce83a7478f83a0e0fa839a5b0b835cdcbc8352c0a3833e0de88339980b
  | 8, 13 => 0x984d4e83983eef02983eb113983e610f9838f0c69822655197fa38e197e25c9897c5c2c2979e5bba979b58a3975135ef97383e0897188d8f96a5c51296935fb196100360960fd34d95d433399576b017956fbdb7956aae839525ea32951e0f4d9517c59f950f3b3b950be9fd94f7792d94a2290594882bcd94468e649429c94c93d621bf93b9626393790867934af00d92e66b139276b2049275bb0c9257562591aa61b5919864f99161bb3c915b0a6b913dc06e91341b44912dd936910f0a6290f3fe1890d52f4490c90f7290a9c77790a871e59090c03c9067db2a903509b7900ee2898ffb37228fc696028f9acd408f84cd5a8f63c2f08f278ce78ed411f9
  | 8, 14 => 0xa22a26a8a227ae5ca2197813a1b2aec7a1a112a1a1943298a16915fba1649e54a0e96116a0d3306ca0ccfbc8a0926301a05d76a8a02d00bfa0120929a0108010a002903a9fb5a3069facf4149f40d5c99f19213d9f161c089edd81299ed41d539ec75df89e73fc739e62666b9e5b036b9e3bcc189e1348f79e0f73929d90fc569d666ff29d5b89a39d40370f9d34bf6a9d0da0a69cfae44c9cd4a2cb9c9d53ed9c8e39ce9c76cc119c4f5c8e9ba6f3cb9b8041769b4242899b21212f9ae4f72e9adfc0409abcb7279a7e89479a7ced2e9a3dc42c9a305c0c9a035dad99fc660d99f9873899b818a899aa0465998e4d589982eaf0994f1a64994468d6993fb8ef
  | 8, 15 => 0xae219d89ae17a4f1adfadfd9adf24027ad88bb71ad4d1b5dad35d38aad03a9d4acc67250ac3eaf1eac08488cabe0c65eab9bab8fab5c56b6ab4651e4ab38d87dab203577aab81ef7aaa63c4eaa2d017caa242e2caa0d880ca9fa4a78a9df1707a946866da914ec98a9100cf8a9015c32a8cb6c2ca8839fd4a874d702a85a4709a84de9a8a834aa9da8140e8aa740fcbaa70358c4a6efef84a6b9760fa6aacc1fa69e6a00a670b501a602856ba5ee0f9fa569f1a2a55cca38a4f191e9a4c9dc0ca4b08e36a4a602daa472c40ca4517c53a4432fc8a4289655a4153c0da3c24f95a3b62dd6a37d83c6a330d7a2a3292f8ca2f89961a2a63d0ca268a012a25e27d1
  | 8, 16 => 0xb909d4f7b8f31f33b8e4649cb8cff9d9b8c595c8b8bf67a7b8915ec7b81f6c9eb7e8f329b7e733eab7ca3328b7b85af0b73595dfb711c482b68033b8b5f3f617b5d464eeb5b50a7ab58d1d8eb54842c6b5303672b4cd6360b482eac9b47e50d6b4694caab44f9fd4b42bd361b3ce74f9b3afa625b381a6b7b376b375b340995cb3270dbab326933db2c84d3db2be76c8b2142c42b1f699ecb1eed1ecb1da5124b183e53fb16a5c4bb1418643b0f56c2bb0ef1484b0d076d1b08dea2eb08868e9b06ee884b06ec013b04364fbb0354eefaffc86dbafbc3e86afaa56f6afaa3173af6b4932af686133af4fd2d7af43c322af1d0939af1a508eae733f92ae50bd08
  | 8, 17 => 0xc26c78aac26484bcc22b9e64c1fff3ebc1f11431c1d182e6c174a990c149ce2ac13753f0c12647a8c11f8816c0efa638c053e708c03029d0bff50283bfe9b94bbfe5cb00bfd55b2dbfb33fd6bf90143abf670918bf2edc2ebf100d5abec66fd8bea81983be8a94b9be71a00ebe65a9e7be55b070be17ca27bdfb9810bde8fa0cbd4c5e7cbd2c63efbcfff9b9bce2d9c6bcd3fec3bc6a7a0dbc23e9e1bc0a55cebc00cc2dbbd4b646bba33fefbb9df91bbb7ddf0abb664d64bb60d124bb5f6b61bb477f8abb3ae4b3bb2052a9bafdfe12bad22a6dbac8c868bac284faba9b8db4ba4f6fd1ba1e7fb7ba0ef1d9b9e80642b99334c9b990c0b4b93a1414b90bd2f0
  | 8, 18 => 0xce62e738ce61e7fbce56a7adce4d24e7ce39e295cd9f8b86cd9e00d8cd80bcb2cd775941ccf977facc9ff8cacc868244cc293c90cc0e228bcb3e456ecaee856bcae6eb23caa1a423ca933c6dc9fd13e2c9ca4098c96ef595c93977c0c9351a77c916d95ac8f2feb0c8f2ae15c8e7d80ac8b6410cc8988117c8951f6ec888a0d0c867ef50c836c68ac81b3b03c80e3117c7bd4eb2c7a3a621c67aacabc5c03c17c5415871c517c378c512e76cc4f802ddc4f615b3c4e67227c4c66b10c4b0145ac4963d96c48acafcc47e9c4fc4776ec2c476d9c7c452ae14c43dfd1ec42bfcb4c404dde1c3ff0704c3f62800c3e7cb06c3d7592cc3645ed2c29e5fdac29c82b9
  | 8, 19 => 0xd98f96bbd933cb34d91cca71d905b277d904eb8ad8ce4479d8c3b196d8b9f75fd8b9c498d8929a8bd81296aad7ccae9dd7b7c401d7b09328d7a911f4d7a0ffbbd79ec83ad7852c68d6cce9dbd6bd07fdd64eeca0d63a1f08d618e329d6011ce1d5efb305d5db65ebd5aeef57d59e6e1ed556ae6ad537e7d6d4b4c805d48ea290d4208965d405a20ed3a829acd2be7d27d2b297bcd28110d4d279f976d2781cf6d262e286d24735b6d2461d6ed24594e7d1e2c1d5d186c1d0d175a1a3d16b6754d128a8add0c31960d0b224b7d09d23cad03adc80d0362e71d00ae15bcffd0e34cfdf21a2cf881a55cf7084efcf6427dacf043061cef68fb3ceecdc4fceb2424e
  | 8, 20 => 0xe49264a9e47e4ef2e45822c9e439958fe4302c8de396119de36225aae35fc063e348632de342017ce311e9b8e2ec0fa1e2e760aae2df2e6ae2cd795ce2b1074be24bfa0be1f58345e1cb557be1bfd48ce1a00835e1818708e17e6240e110da6ae0c0605de0afc56be0a62c1ce03f03e7e01f4634e0152f3ae0009cf6dfce88fddfb3be4fdf79e331df733dbfdf63a501dee2234fdec23fe3de6312c3de545d02de2c994ede2a9d20dd84ae39dd778287dd5649f5dc887696dc78aa70dc6a7cd2dc59db9cdbf056e6dbb64e08dbaa70badb21a509db163872db0a9bf5daff5757da943fc1da905ee0da6730a7da4861d3da41b0e6da3fc912d9bb1208d9a671ba
  | 8, 21 => 0xeea04ff0ee85de92edde8e42edbfbf6eed84b555ed4dda38ed28ea7aecce3452ec723957ec6d350cec43c939ec0f9158ebf55d91ebd223c1ebc412aeebb2ce38eb93ff64eb6f964fea9e2ce3ea88a74fea73f7f8ea6ea30aea4bb160ea3d7e83ea2a6018e9e891b9e9c78d06e9a50c4de9787a7ce91ee5f9e8d369a0e8ac9d5be89d74d2e89cf02be87f90a4e8696b27e84d09e5e849cc8ce8439a10e8160beee80bceabe8081a6ee7d3c92fe79cd046e7978be7e77a5f36e770f61de74cba72e74121dae70ad7efe6e8fb92e6e7c04ee6e16d9be6c87117e6be2f5ae68af3d9e66e16dbe65118bbe599c291e57c90a2e540b076e53efb9de4dc7b0ce4bf9bf8
  | 8, 22 => 0xf8e435c4f8a07337f88898f6f80bb159f7c0f4dcf7b9b46cf7aafeebf7988980f789038af75eae62f63b8bf0f63adbedf606c43af5dff14ff5c32c37f5c1e1c3f57b8747f566aea4f5597891f5501d9cf541f297f53d9a00f521ac97f5081779f50592fff4b962fbf49da91ff4547f45f419416bf410ce99f40d7125f3e69ccbf3a410b9f39e85fbf39b6382f398bae2f3833b80f36f638bf34cd559f32f362cf32e0685f312e382f2e13571f2b3f0edf24a291af2373414f1fcaee5f1eac91bf1cbfa47f1874119f1686499f12580fbf0b02ae4f09f62d2f0764fc6f04a7ac4f042e70df034520eefc77d4aef96a41eef2b7e2feee6c193eece37fceea9ec6c
  | 8, 23 => 0xfffe3a8affeb6acaff8bf32eff53bb8dff29201cff10122afe6c91c6fe3d5adbfe25f891fdf1af4ffd8c2e70fd5efd7cfd510901fd08d2c0fcf578c6fcd759f5fc8c8970fc4a8ea8fc432861fc42faeffc37445ffc17ec32fc00e577fbe1d7bdfb9e52a6fb60cfe1fb4d83b3fb3c6364fb16699cfb0a1c8ffb025962faec6371faeb5780facf5030face7c7bfab4de0bfa9f8650fa64f7c5fa379c3af99bd50cf98a5095f9196d61f9034649
  | 9, 0 => 0xfd8c2e70fc4a8ea8f7c0f4dce6e8fb92e49264a9e0009cf6d5db65ebcf043061c1d182e6b8bf67a7b1eed1eca85a4709a1649e54979e5bba8c85317c807e4b48805f7c747c183782757b427b6151ff5460d99f9b51f7e0ff388dcca528166d1d2675dec520ead8521c0587e8154374e0
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x298a010464540207
  | 5, 0 => 0x18154080322a0103d3140208a62804114c50082298a010453140208002822034c5008229aa0900d3140208a62804114c5008200000000e5101205c6a804054c50082298a010453140208c4aa0401885448040080883e4540207c8a8040f4c50082298a010453140208c8a804074c50082000a688080140108a62804119440481728849000014c108c89084094c50082298a010463040200c8a904034c50082298a010462151201a62804118c4048000000005d3140208c6a804054c50082000a0083e4540207
  | 6, 0 => 0x40032041800a6084645482010000000e0000001f12a6101800000010020821000000013288090100140108ca2124000040440c00a00810000000100298210005004200000004001011040021820d9152080b288090263105203000000020000001692a4101801401070029a20e00500414000000080000003002802054d5308100080882e5101204a4a904054952080c00a8880c350c20484a104040040441b10a8900e2151203a8aa04080050041c000000580101107c8a904058554080800a60840014c1080029821000000024000000380149107000000179121080c00000050014c108000000160000002400a008463548203
  | 6, 1 => 0x1400404417288090180000001002022079150081322a010100104108ca20240b4952080400000058014d10700000008000000100080881000000080000000391100804000000580101103002a020000500423288090200101107a8aa04060040441c00a00838010110700180200005304232880901e25502030000000600500410008608000101107000000178d54080f288090100108108002122015154080c0000005e4484204000000040030040322a010100000001002982114c50082292a410100000009000000038c404804000000080149107a8aa04040000001c00a00828000000bc829240400000004008088280000001
  | 6, 2 => 0x28020d8954080c000000180000008a8aa04040000000400a008080000006c8a804060000000400a008400000009c8a804040052441c00a00840000000300000016005304232242101635502040000000000000024000000380000009002022060000002c00808830014c1080029821000000020000000380101106000000018854480f12a810180140103000000120053042292a410080000009000000078954080400a00840000000b002802100050042000a088080000003000000178854480800a008400000009c8a80406005404031aa81010000000bca202408005004232880901635482030028020b9150081c00860828014c108
  | 6, 3 => 0xca212400005004220a80901e4540204c82924060053042000a008400140103002a22035154080c000000080140107c6a90408005004080000004801401020028020a0040441f22a01018014c108002802060040441000a6084001401070000000e0000002400a0083e5101204ca2124000053441c000000580000001002102100053042000000040000000b000000034952080b28849000014c108c42a24020000002292a4101e5101202000000078d54081000000038000000ac8a8040f8954080800a008380000009a8aa04094c5008231aa010142508203002982100040441c0000004e45402070000001791520804000000265101203
  | 6, 4 => 0x8000000280080881e2151203002082100000002400a6084425082030000001600500420000000080000000000000020050042322a0101625502000028021000000023288090200000001000000138542080800000040014c1080020220c000000040000000801401030028020d5154080322a010200000001ca20240a00530420000000480000000002082100043041400000000000000bc4aa04000032041400a008400000004002982119440480e128410064544201caa18408000000061284100d3140208ca202407895408031aa010100101104a8aa04000043041698a0104000000010020220c00000000008088365101204
  | 6, 5 => 0x84a104000000001722a410080140103c2a804098954080800a008400000008002802095154080800a6084000000030000000e0050041c0000001e5101204a8aa0408005004231282101e41492020028020f9150081000a00840000000700000012000000031aa41018000000a0028020e0000002c0000004e4540203002802040050042312a810080101102ca2024055154080f128210100000001c42a24060000002e92a410080000000c8a804060000000000a608400140108a8aa04020053042292a4101625402020000001200530420000000565101202000000138954080a128410100000000002022060050042000a608464540203
  | 6, 6 => 0xa8aa040400000014000000342508201c6a804059052480310a8901651012020000001191500813288090180101107a4a904000000001c00a008180101106002022080000002c000000580000007000000030d43080f20a490042508202c8a8040400000020008408400140103000000160052441c00a00840000000b000000059440480800a4080e414d204ca2024040050041e92a410000080100c8a804079150080e92a4101e4540203000000135140480e12841005254820300000000005404000000000e51012050021021000500420000000200144105a4a904000050042000800800014d1070000000000500420000000100000005
  | 6, 7 => 0xc8a8040400500420000000200140108002802100040440e92a410080000008000000120000000c000000252548201000000000000002c000000080000004c42a24000000002c00a008164540207a6280410005004229aa610200140108c8a804040053441f20a49008000000900000003915208040080881001401080000000e0000002f00a8901d354c20400000002000000280000004e254c204c8a80406005004200000004e5101204ca2024059150080c008088100101107c6aa040989540808000000264540203000000160050041c00000028000000aca20240a0000002c0000005800000090028020b4952080400a60840000000b
  | 6, 8 => 0x90020220951540806a2a810180000005c8a804074c50082310a89000014c108
  | 7, 0 => 0xca2024040050041400000058000000800280204001004040000004604162040000000c0000001e92a41008000000b00000005895408080000004001511010000000c005144080000002800000090002c2000004840000a0081800000020001420800000018000b08080140107001902060000000000000048000000a002982100050040c000508100000008002022040040441c0000000800000030000000a000000180000003000000070000000c0000002000a6084001401020018020109420804000000200016103002882020040441000a8081000021020000000c0000000800a0081e41492010000000a0000002c000000580000003
  | 7, 1 => 0x160000000a9aa6102651012030000000200544404000000380000008002982060042440c00a008180101107002a2206004244000000003001041030002c206005204040000000800000040000001600000014006208180101106002922020000002c000000180000007000000160020040400000000000e1040000000c0053040400a0082800000000000000c0000001400a0083801011030028820800404412a2a81008010110200298206000000000000003801401030000000e0000000c000508180000007002922040000002c00a0083800000030028020e00000010000000400140108000142020000002000000028000000b
  | 7, 2 => 0xc8a804080000001322a0101801441020020220e0004840800a00830000000a000000020040440800a0082801011070001420200000014000000300101102000000120000002c0000003800000080002c202000000080000005800000090000000388544800000000500140104000000060000000000860818000000800280206003204000086881800000030028020400400400000000080101105002802080002840800a008100016104000000020000002322a0101801081080000000c0000000400a8080800c01010002c204003004000064081800161000000000e000000280062081000000090001c2060050041000a608454550201
  | 7, 3 => 0x12000000080000000001401050001c2080000000c0005081800000000028020c0000002400a2081425082020028020200058404000000400104103000000080004840c00a208000016101000242000000001c00a008300101103c42a24060000000800a008280100100000142060040440c00000038000000a0000000000048404006008000000008000000100000001c0000005d25482000000000c000000200000001800000030001c2040000001c0084880800000070000001400404414004208000000006000000160050041c0000000625502010000000e00000010000b0810014c1080000000e00530402128410000016103
  | 7, 4 => 0x8000284000000004800000080000001000200400008088200101102000000040050042000000058010110200000016002104000000000800000050000000a0000000c00000028000000800024208000484080064081800000080020220e00500404000000380151104002022080000001000010808010d104000000040050042000000020014c100000000100050040800000058000000b0002c202005104000000003525482020000000a0052040c00a008400012100001882020000002000000038014010300000014000000000000005e3151204000000040000002c00840800014c103000000000050040c000308000140108
  | 7, 5 => 0xc4aa0404005304000000005800121030000001600000004000000500108100002802099052480000a408080006100000000020031041000a6081001091010000000588544800000b082000000070000001400000008008008080000007a4a904060000002000a608454550200000000100043040400000038000000a00292200000000080000003800121000021020800320408000308000104102000000160003840aa2a810100000007001082060000000400000008000000b000000140050040800010820000000b00290204000000040020080800000000002c20400000002128410180000006c898840600000004000000280000006
  | 7, 6 => 0xc000000280084081000000000000c20400000008004208200000008000000020050041c000000200000005c8a804060052440c000000380000005c82924040000000c0000001e51012020000000e0050041800050800000000200202204000284000005080800000030000000589540808000b0810000a100c89884040000002b020b1010000000b000000120002840c00000040000610400202208005004200000000800000030000000800000024000000100084100002802080000001000808838000000bca2024040000001c000000380000009001082040000002310a89008000000000000008000000200000002000c4104
  | 7, 7 => 0x202204005004100000003c2508202000000000000002000000006414920300288208000000040000004001441040000001000028403288490000000004000000040031040400a88810000a10200014207944048100000000800841010001c2020000000800a68810014410100292206000000280009080801441030000000c0050040800000045254820300280208005304200000003800000080002c20200000014000000400140103002802020050040c00000000000000b002022080052440000000058000000b0000000a0000001c000000180000008000000150942080c0000002800000090000c20000544410008088300000004
  | 7, 8 => 0x280208000000140000000000000050000000e0050040ea2a810080000005000000000050041000a008100006101000000120000002c000b08080016101000000139152080400000010015110300000016000000080000005800000070000000e004204040000004000000060000c20200000010008088380000003000000059150081000000028000000600004204000000240000001525482020000001000000018000000580000009002922000005840400000008000000b0000000e0000002c0000001000000060000001200000024000000580140107000000020042440c00820818000a1000002c2020000002400808818000a101
  | 7, 9 => 0x4840c000b082001011060029220200500414000000100104104c4aa0402000084040080881545502000000000600000020008088280012101000000080050041720a4901e31512040000000c0005841000a008380000007000000100000002c00000058000000b0000000e0000001000000058000000500190208005004200001081000000090029020000404418000508080002103000000160050041c0000004000000080018020200028400000000180000008000000120000001000a00830000a10200202208004104200000000000000020000000a000484000000000000000070000001200000010008488100101105
  | 7, 10 => 0x140030040400a4080800c8100000000160002840400a0081800121020008020189540800000000400000002a4a9040200100400000b080800021000000000e0000001722a0101641492020000000200500420008208080000009002902060050041400a8881800000010000000f515408000080882d2548201002a02080054040800a40800000a104002902060000000000000038010110600000006000000180080881001401070000000e000000140000000000061030028020400048400008088200000000000042000000002c000b08200000000002802040050041800620810000000a0002420400300404000000342508201
  | 7, 11 => 0x2802080000001800000048000000b0000000e00210407224210200148104000000080000001400000038014d10400100202004044140009082000000040000000a00000010000b08080000005000000060050041c000b0818000000000298202004044140080881800000080000000a00000008000b0806255020000188200000000200000004000000020008020000000000000000100000007002182040000840c00000058000e1040000001400000000006208100101102c42a24000032040400000048000000800000012000000040007080800000070020220a000000200000004000000090028020600520400006208000000009
  | 7, 12 => 0xc20200000000000b0810000e104002182000021040320a490080000001000000139440480a128410100101104000000080000002000000038000000100000010000000232880902000000090028020800424400008088200012104002982020000001000a008200140102c6aa0408004044140000001800000070000000a00000020000000180148100000000060000001c0000005800061030000001000000008008208180000006002902040000001c0000003800061010000000c000584132880901000000090000001388544808000000080140103c8a804060050042000a0083800000070000001600000014000b08100140101
  | 7, 13 => 0x142019150080ea2a8102001481010000000749520808000b0808000000100292202000284040000004800000070000000e0000000c00000050014d104002802060000002400a00820000000b0000c2020000002000000058000000b0020220a0050041c000000580000005000000120003840800000058000000700000001094208080080881e21512030029821000000020008408200140108002122000000001c000508000100100002802040000002c000b0810010910300000016000000200000005800000020020a2080040440c000508080000008001882060000001c0000005800000070000000e0000002318a890200000008
  | 7, 14 => 0x2022080000002c00000020000000b000802020000002400000048000000b0000000200000020000b080000000060020220a005004100064081000000040000000a000000240000005000000070001c2040002840400a00830000000400000004003204000000005800000080000001200000024000000280000009000000000003840000a488080109100002182060040441000000020001610200000006000484100000004000121030000000400000014000b081800000030000001400058400000000380000006000000080000001c000000400002101000000040000002800a0080801011050001c20200000014008088300140102
  | 7, 15 => 0x2322421018014410400004206000000280000001000000090000000600000000000908100000003000000080000002800000058000000b000142000000001400a00810000000a00000006000000080000000801401020000000a0000000c0080881000161040000000c0053040c00a00818000a10100000002000084040000003000000050000000e000000180000003e21512030000000c0041440c00a20800001210000000004000000032880902000000030002c2040000001c000000280000008002802100000000c0000005e3550204c8a804040000001800070800000000500280210004244000080080000c4101
  | 7, 16 => 0x42040000002000a008400140102000000060001840c00a008280012100000000160000002400820810014c102002082100000000c000000400151104000000140001840000000040000000a0000000e0000000800000000000e103000000060050040c0000003800000050000000f8854480800a208064149202000000120000001c0080881000000000002c20600430404008608100109102c42a2402003204100000003000000070000000a003204100080881000841020000000a0000000c000000000000008002a22040053041000808830010d1040000000e0000002c00000038000000b0028020a00000000000000380150101
  | 7, 17 => 0x95154080000a008300000008002022040043441000050818000000200000016005004080000000d25482010028020a00410400000000200000006000000140000002400a0082800000000002c202000000200000004000000020002c2020000001000000028000000900000008000000180000004001011020002420000410420000000500000000000000060002841000000030000000084a10402005004180086082001081020028020a0040440c000508200006102000000160000000c000108000151104000000040000002000a20800000000800280208005304100009080000000050000000a0000002c000000000012103
  | 7, 18 => 0xe0005840c0005081800000050000c2080053441000a888200000008a4a904000054041000000058014910200202209885448040000003800000030002c202005204040000004800c8101001902040000001800070808000000b000000120000001000a208000140105000000100041040000a4881801401080000001200510408000000100002101000242040000002322a4101000000020002c2020050041a1284100000000070001c20800500408000000080140104000000020000840000848808000e104000142040000001800000008000610200108207885448040000004800801000020220600000024000108200000000
  | 7, 19 => 0x288202000000280009080d45502020000000c00058400000000380000003002182040000001000000000000000a000000040050041400070824350c204000042060003841000050810000000100000000000000140000003001401030000000800000000000000480084104002a2206000000280000000d2548200000000080000000712a61020008410200014206002004040000004001091000000000a0000001c0000003801011030028021000530408000000400000008000000140000001400000030000000bc42a24020043040e128410000140105000142040004840c0000001001401030000000589540800000000180148100
  | 7, 20 => 0x14205911008040000001000161010000c2060000002320a4900000c81030002c200000000200007081801401030002c204000000180000002001011030000000f9150080800808820001210100280200000000200000001801401040000c2060000002c0080881001011030000000e00000004000000480151100a6a98408000000000000003d2548202000000000000000c00000050014010400000010000000200003081000161040000001200500414000000280000002002802100000002c00a20818000210300280210005004000000003001451030020220f90524804000000464540202c42a240600000004000000500000002
  | 7, 21 => 0xe00008400000000500151100c42a240400000020006408100000005000000100031040400a40820000e1020028020a0000000400a80810000000b0000001000404410000000500000003000000120000000800000038008010100280211905248000000002000000030029220400000024000b081000000080000000a00410404000000080000009001802000053042000000018000000b000000000000002000000048000000400000016005004140000000000000080000000600000020000000080000006000000140020040400a608080000004002802060003840322a01016510120300000006005004200000001e5101202
  | 7, 22 => 0xc00000028000000400000002002902060000001c0000005d4550200000000020000001400a8081800c41000020220800424410000000580000001001082034d53081000200800000000a002982080000002c000508100000002000000120005841000a6082001481020000000e00000020000000580084101000000060050041400808818000610100190202004304000086083000021030001c2020000000c00000020014810386a18408000000140000000000000080000000c0000001c00000030000000900000016000000040000005e4540203002802080051040c000b0808000000b0000000000434408000000380140108
  | 7, 23 => 0xa8aa040600500408000000580101107000000040000001c00000040000000100000012005004180000005000000010000000e00000004000000280012101000000140000001400a60840000000100202206005204040080881000000060000000000018404000b08100101106000042000000000c000000280000006000000060000000c00a8080001011060000000a00000018008088180000008000142020000002c00000048000000b0000000e000000280003081801401020000000400514408000000580000007000242060000002800000008000000200000004000084000080882800000010000000000000020008608180000007
  | 7, 24 => 0x28020400300404000000580150103000000120000002400a00818014010200298202000000040000005800000060001c20600000014000000380000003000242000000002c00000040001610200000008003204180000005d4550204000000160000002000808810000000b0002c20600310400000b08180000004000000135140480c00a208080000004000000100010040400000008000a101000802000000001c00420818000000b0002c2080000001400000000010110600000002000000040007080801011070002420400430400008088100000000002802040000002000a0080800021020000000e0051440f12a810000000007
  | 7, 25 => 0xc00430400006208000000009c8a8040800200404006008065101204002902059440480c0020080000c41020021820a0000001310a890080140106000000080000000400000048014d104000000160000001c00000028000000ac4aa0406000000140000000001011040020220a005004080000003800000020000001200000024000000400000008000000160000001c00620808000e1030000001000000014000508200040101c829a408005104040009082000c8101ca2024060000002c0005080801401020000001600210404000000400000007000000100040440c000b082000000080000420000544404000b08180149101
  | 7, 26 => 0x1882000000000c00000000000000400000011915008100000004000000020020220a0054040400a0083000000050028020e000000200000004e2151200c6a904040000001800868820010910200288206000000180082082000000000002c206000000000000003d25482000000000e000000200000000800000070018020000000028000000580000008001902000050041c0000005801011060000001751540804000000400000001c6a904060000001000a008400108104a8aa040000018404000b080000000070020220c0002840400000000000000884a104000000000c000000400000003000000120000002800a888180140104
  | 7, 27 => 0x1c20000430414000000380101102000000080031040c0080881800c8105000000080000002c00a00838000000a0000000e0000001c00000040000000b000042080000002c000b0808000e100000000000005840000000058000000b0002c20200000010006408180140108000000100000002c000708180149101000242060000001c000000380016100000000000000001400000018000000bc42a24018954080400a8882000000090002c2060000002c00a60810014010800000005915008080000001000000080020220e000000000086081001481010000000a0000002800840840000a101002022060000001c00a008180000005
  | 7, 28 => 0xe0000001f10a890100000009002982000000002000000058000000a0000000c0000002292a410180000007000000120000001c00000030000000600290208000000000003082000841020028020c00520410000908000144102000000040000002c00000040000a1010002420800048408000000480144104c8908404000000200000002000061020028020600210400000000180140104c42a240400000024000000580000002000000120053040800000038014d1030021a2060000002c00a008100000003002802060053040000a88810000000b00000002005004200000005000000030028020200320400000000480000009
  | 7, 29 => 0x20220400000014000000280000007000000120000002e92a410180000008000000000000002c0000004000c010100000002002004000000004801401040000c20400310404008408180000008c8a80408000000000082080000121000000001000000028000000200006100000000160003841000a208100000000000000060000001c00420820000000b002a02060032040000090818000000800000008000384000000003000c8102000000000000001c0007081000061010000000600000020000000400148101c082c4060000000f0aa4101001011050002c200004044140000004000000000000001590524800000000400000003
  | 7, 30 => 0x108207915108040086081001011050028820600000008000000480000008c62a24080040441c000000100016101000000100000001c000b08080140107000000120000000c0000004801011070028020800000010008088380000005000000100000002000808828000a1020000000e0000001c000108080000005000000040000001b12a81008000a1030028020a0000001c00a208180012100000142000000002c00a608400150102002982060000001c00a0081800121000029a2040000001c000000400140108a4a904040000002c0000004000c41000019020a0001840000808818000a1010028020e00100400000000300000007
  | 7, 31 => 0x210210000000180080881d455020000202204000000000000004801441020000000a00534410000000252548200002022080040440800000008000000b00290203944048100000002800000060000001000000020000000500000003000000060000002c00000028000a10000024204000000200000004000000060000000800000008000000180000009000000120050040c004008000140102002a0208005004180000002801011030000000a000000061284100001401060000000e00008404000000580000007002802060000002c0082080000000080000000200000028000000380149102002802100000002c000000580149103
  | 7, 32 => 0x280208000000140000000801011060000000800000028000b08200140102000000140000002c00a008180000009c4aa040000000024000000442508203a8aa04040000001c0062080800000010000000000058410004008000040101000000040040441c0000000000000070028820a00210404000b0808000000b00208204005304200000002000c4103002802040000002000a688180000007000000100000002400a60808000000900000010000284080000005800000010000001000038400000000400140107000142060031040400000038000000b00014200000584080001080801401000000001000500408000000380040101
  | 7, 33 => 0x42080000000c0001081000000060000000a000000180005080800000050000000800000014000000280000000000242080000002c0000004e4149200002082020050041aa2a81018000210300000017944048080000001801441010000000c0004840400a008400101102002802100000002c00a808000101103c4aa0404005004180000000800c01010000000000420400008088180000009000000040054040c00000058000000b002a220400500400000000580000008000000040000001400808828010c106002102020001840400000048000000b0028020800500414000000380080101000242020051040c00640810000000b
  | 7, 34 => 0x2802060000002c000000380000007a4a904020000000000a4081801401040000000a00000020000000000144101002902000001840c0000000001401050000000a0000001400000040000000a0000001200500400000000180000002000000100000000000000058000000a0002c2060000002c00808820014c103000000000000002800a008180150100002082080003840400000048014410500280210000000231aa410080000005000000000000001c000000242508201000000100000001310a8900001401050028020e0000001c00000048000210400000016000000180000004800000000000000a00058404000000280000009
  | 7, 35 => 0x6005004080042082000c41030020220d5154080c000508000000006001082080000001c008408180000003000000000000001c000b0808000a1010000000e00000004000000380000005000000060000001c00860818000000b002982040000000c00a00810000000b0000001000510404006408300140103000000020000001c00000040000000000000010000000040064080e45402030028020a0000001c0003082000161000028021000038404000000364540202000000040000001f2880901800000060000c2080005840c00000018000210200202208000000240000002800000070002c2020052040b12a81018000000b
  | 7, 36 => 0xa8aa04040000000b0aa4100801081020018820400028408000000080000009000142060000000800000038000000a000000120040440f10a8901800000000000000c0000002000a0082800000040028020a0000002400a608400000009c42a2404000000100060080801011030029020949520800000908200000000000000120000000c0000002000c41030000000800000008000000480000008000000020000000000000058000000700000014005204040000003800000020020220e0054040000a00840001610000188208000184000000004000000020000000600000014000000380000001002982020000000c000708080000003
  | 7, 37 => 0x3001401080000000c0000002000000050000000bca2024060042440800000040000e100000142000000002c000000400000008c4aa04060000002000000058000000b
  | 8, 0 => 0x60005840000000010000e104002982000000001000000038000000000000010000000100040080001501000018820600000008000000100000005002a220400000020000000400148100000000020000001400a20810000000200024204000000080000001800021030000000400000014000000000000003000000060000001000000018000000600000006000000200000003000000010029a20800000010000000500148100002802060000002000a008100000008002882080051040c00a8881800161040000000400000020000b08180016102000000040000001c0007082000121000000c2060000001c008008000000002
  | 8, 1 => 0x280200000000200000002800000020000000800424404008008080000007002a220200000020000000080101104000000060005840000a8082001501030000000000000010000000280000006002102000000001c0040080800000090000000c0000002000a88808000000500000006000000000000002801041010002c2040000000c000000300000002000000080054040c00000030014c10400290204000000200000003000000040000000c0053040400000010014c1040000000a00008408000000200144100000242000032040000030818000e10000000006000000240000002800000050000000c00510408000908100012101
  | 8, 2 => 0x8020200500404008208000000008000042020000001c00030810010c102002802080050040c000000180000005000000020000001c000000180150101000000000000001400000010014c1040000000a0005841000000018000000000000016000000100000004000000010021220000000008008008000002101000000060050040c0000002001491000000000000000014000000380000004000242000000000c00000038010c1030002c206000000000000002000000010002c20600000020000000380000008000000000031041000a60818014c1020000000800000018000000080000008002a220200028400000000180000008
  | 8, 3 => 0xa0043040400000038001210300000008005104000000001800161010000001000048400000000400000008000000100000002000000040000000200000010000000040084881000000000000001600310404006408180000002000000120000001c0007081801441040008020200410408008688200000004000000100002840c006208180000003002082080000001c000b0818000000400000008000000080020080800000080000000800000008008088100000003000000100004840400010808000000800188206000284000000003800000080000000e002004000084880000c41010000001200048408000000100000008
  | 8, 4 => 0x2882040000001000090810000000b0000000e004204000000001000161000000c2000000000c000000100148104000242080054040400000038014c1030000000000000008006408100000007000042040021040c00050818000a1030000000400000018000000400000007002802000000000c0000001000000040000000c000000040000004000000030000000c00000018000b08200000003001902040000001000a20800000e1020000000a00048400000000500084100002a2200000084080000002800000000002c204005444080000003800000090020220600000010000000200000000000000020000001400a488180000007
  | 8, 5 => 0xa0000002000840818000a1040001c2020021040c00a4880000c4100000000160000001c0000002000000050002420400100400000b080800c0100000000080000000c006208100000004000000040000000000000038000000b0019020600000008000b080800000070000000600028400000000080000005000000100040440c000108000000007000000040000000800000038000000700000006003104080086882000000070001c2020041041000050808000000200000004000000080000004800121030002c2060000001000a6081801481000002c2020000000c0000004800000010000000200000008000000380000006
  | 8, 6 => 0xc2020000001800a8081000000030000000a0000001000000040000000700000016000000140000003800000030000000e00048404000000180140104002182000000000c000000280000008001802020000001c0000001800000050000000e0043040800a4081800000080029020800048410000000380000007000000040002840000a88808000a1030002c2080000001c004208080000006000000140000000c000000000000007002a02000000001800000038014c1010000001000058404000000400000008002182040000002c0000003000000000000000e0000001c00a2081801011020000000000320404000000200000007
  | 8, 7 => 0x20005840800a4880800000030000000800000020006408100000000000000100000001800000010000e1020000000e000584000040080800000040002c2040054040c000000480016102002082020000001c000000380000006002122000000001c000000080100100000142020000000800a888000002101001902040000001c0005081800000080001c2040021040000a40810000000700000002000000200000000000161000000000800058408000000100104101000000080000001000a6080000000030000000a0051040c0000004801481030002420200000014000000280000000002a22000000001c000000380108101
  | 8, 8 => 0x4000184040000000000000080000000a00000004000000100000000000242040000000c000000080012100002182020050040400000000000000b000000080005840c000000100000003000000100000000c0000001000000050000000e000084080000004000c410000000006000284000005080800401000000000a00000014000000100002104000000100000000c00a4080000000080010820200000020000000180000000000000020000002000a8881000000070028020400530404006008000002100000000080000000800000040000000800000016000184000040080800000090000000600038400000000280000005
  | 8, 9 => 0x1082000000001000000000000000300188204005444100000001000000070029820000000008000000100000004000000040000001000a80810000a10000000010000000080000002000000030001420800000000000000400000008001082080040440800000020000a101002082040043040000a008080012100000000040000001c00a408180000003000242040000000c0000002001401010000000a000000200000003800061040000000000404408006208000000003000000040042440c00000010014010300000010000000200000003800000070000000e000000200000003801501030029220000320410000000400108101
  | 8, 10 => 0x600000008000000400000003000000020000000800000040000e1000000000a000000180003082000000050000000c000000000000004000161000002c20400000000000000380000008002a02020000001800a68820014810100014202004204000042081000061000000000c00000004000000300000009000000080000000c0000000800000080000000800000014000000180000001000000060004840c00a20810014010300024204003204040001082000000070001c2020000001c0007082000000090000000e00058404000000100016103002082000000001800000028010c100000000040000000000820810000000b
  | 8, 11 => 0x200000010000b0810000a10200000008000484040000001000000030002c2080000001000000008001610100290200005004000000003000000070000000c0000002c008208180000006000000040000002c000000100000006002922000000001800000038000000300000006000000200000002800c8100000000080000001000070800000000300108208000000200000002800000050001c208000000100084081000000080000c204000584000000001000000020000000200028400000000180000002002a02020000000c0000004000000000002c208004244000080080001401020000000a000000200062081800c8100
  | 8, 12 => 0xe0000000c00a4881800000080000000600000010000000000000008002082000000000c000000480150102000242060000000000090800000a1020000000e00000000000000380000008000000060000001c000508180148101002902020000001800600808014c1030000000c00000000000000480080101000000020000001400000040001210000000008000584040000004000000030001420400510400000908000000006000000080000001000a88800000a1000029220400000000000b080800000050000000e0000001c0084081800c81020000000e0003840800848818000e1040020820800000010008208180000002
  | 8, 13 => 0xe0000001c0000000000000080021020400000020000000000108104000000160000000000000040014010100014206000000000000003000000010000000c0000000c0000002001011020000000600000010000000380000005000000040000001800000038000a103002a22060000001000000040015110200202208000000080000002000000080000000a0005841000a80800010410000024208000000040084081800000030000000e0054040800a408200000003000242080004840c000000080000005000042000000001c00a60820000000000000004003004040084880800000040029820400000008000000000080100
  | 8, 14 => 0x142060001840400a4881000000020000001000000014000000080000000000000000000000800a40810014c1010000000a000000240042080800000080000c2060000000800000038000000100218200000000080000002000000020028020400000010000b0800000000800000008005004000005081000161000000000e0000000c0000000001441010002c204000484040000001800000080000000c00000000000b081000000010000000e0052440c0000004000000020000001000000010000000400000008002802040000000c000000200148100000000040000840c00a60808000000b0000001000000024006208200002102
  | 8, 15 => 0x10000000200086081000c81000001c20000000010000000000000009000142020000001c0000001000161000021a208003104100000001800000080000000e00000008000000180150101000000040000001c008408200148103000000100000000c00030808000a102002a220000510410000000180000004002882000000001c0000004000000020000000c00420404000308080000005001802000000001400000008010110400000006000000080062081000000030000000a004244040000002800000020020020200000018000000380012104000000040000001c0000003800000020000000400000018004208080000007
  | 8, 16 => 0x290208001004000001082000121040000420600000008000000100000008000000060000000400420810000a101002982000052040c00000010014c102002a020000000014000000000016101002122000040040000000038000210300000014000000200001080001511040000001600000010000000380084102002922020000001c00000020000000200288202000000080000000000121010000000c00530408000000180000007002a020000524404000000400000003000000100000001c0000004000000040000000c00000018000000400000003000000080054440c0000002800000080001420200000018000000400000007
  | 8, 17 => 0x800048400000000400000007000000060000000c0000000800000000000000e00000018000000480016100000000020000000c0005081000000090000000800544404000308000000003000000120001841000030818000000800210204000000180003081001511000018020200000008000000400148102001902060004840000000040000e1030000000e00038408000000280016100002122040000001c0000001800000020000000c00000010000000380150104000000040005840c000000300000008000000100001840c000b081001441040000000e004204080005080800061020000000800000014000000400000009
  | 8, 18 => 0xa0000000c000000400000005002022040000001000000000010c103002a02080000000000a4080800000080000000e00048408000000000000008000142040000000c00a0081000000020000000e00510408008608180012102000000160000000c00a008200000007000000040000000c0000004001491020000001600000008000b08100000007000000100000000c00000058000a1000000000e00300400008488180000000000000100000002000400800010410300000008000000240005081000000030000000c00000020000000480000008000000040000002c004208200000000000000060000000c00a208000000004
  | 8, 19 => 0xc000000080084881000000050000001600000014000000380000002000000080005841000000038000000800000002000000200007081801081010000000e0021040000000030000000800004200003204040000001000161030000000a0000000800a6080000000050000000a0000000c00000058000000800108206005004000000001000000030000000c0000000c000000000000005000000100004840c008208100109103002082060000001000000020000000b000000040000000c0000003800c41010000000e000000080000002800000020000000c00000010000508100016100000000060052040400a608080101103
  | 8, 20 => 0x2c00a40810000a1000000000a00210408000000300144103002102000000001c0003080000000040000000400400404000000480000003000000040032041000000040014c102000000080052440400000030000000700004208000484000000003000000060000000800008404000000000148102000000060004840c00000008000000800000004000000040084080000000050000c2000000000c00000010000a101000000100000001c000000200084100001902060003840c006208000151104000000080010040000a0082000000050029820000000014000b08200016103000000040000002000000040010c101
  | 8, 21 => 0x1000430404008088200101103000000060000001400a488000000008000000080000000c00a60818015110200000008002104100000000000121040002420600000020000000100000006000000100000000c000000200006102002122020000001400000040000000000202206000284000086082000000070000000e0002841000640808000a101000000080020040000a48800000e10100000012000000180084880800000020000000a0000001c0080080800121030000000c00018410000000000104100002a0200000000180000003000000030002c202000484080000004800c41010000000a00544400002008080000008
  | 8, 22 => 0x80000000800000048000000800000004000484040000002801441010028020000048404000000400000000001882000000002000a808100000000000000080010040000000018000000b002882020000001000a888180012101000000020000000c0000002001491020002c20600028400006408200000005000000160000001c0000000000c8100000000080000001400000038000e100001082060000001400000040000000b0000001000000010000b08000108104000000060005840000a608100002102002882020000840000090808000a1020000000000000004000000400000005000142000000001c00000018000e104
  | 8, 23 => 0x18000b080801091020000000400000008008608000000000000000140051040c008208080000000001902020052040400000010000e101000000080000001000000010000000b0000001400000008000000400000003000000100000000400000018001610100014204000000140060080001091020000000e0043041000000040000000400014208000000080000002000021030001c20800000014000000280000007
  | 9, 0 => 0x8000000100000001000000020000000400000010000000300000006000000080000000000000040000000200000000000000080000004000000060000000c00000000000000300000004000000000000002000000020000000800000000000000000000001
  | _, _ => 0
def widthAt : Nat → Nat
  | 4 => 44
  | 5 => 52
  | 6 => 60
  | 7 => 68
  | 8 => 76
  | 9 => 68
  | 10 => 60
  | _ => 0
def NN : Nat → Nat
  | 4 => 14
  | 5 => 61
  | 6 => 153
  | 7 => 484
  | 8 => 407
  | 9 => 31
  | 10 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 2
  | 5 => 51
  | 6 => 521
  | 7 => 2386
  | 8 => 1515
  | 9 => 28
  | _ => 0
def facts : List SliceFact := [(Restriction1.dom, Restriction1.roots, Restriction1.goal, 8), (Restriction8.dom, Restriction8.roots, Restriction8.goal, 8), (Restriction9.dom, Restriction9.roots, Restriction9.goal, 8), (Restriction10.dom, Restriction10.roots, Restriction10.goal, 8), (Restriction17.dom, Restriction17.roots, Restriction17.goal, 8), (Restriction21.dom, Restriction21.roots, Restriction21.goal, 7), (Restriction23.dom, Restriction23.roots, Restriction23.goal, 7), (Restriction35.dom, Restriction35.roots, Restriction35.goal, 7), (Restriction41.dom, Restriction41.roots, Restriction41.goal, 7), (Restriction42.dom, Restriction42.roots, Restriction42.goal, 6), (Restriction45.dom, Restriction45.roots, Restriction45.goal, 6), (Restriction47.dom, Restriction47.roots, Restriction47.goal, 6)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 237, 8, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction1.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction8.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction9.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction10.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction17.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction21.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction23.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction35.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction41.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction42.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction45.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction47.lower⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_0 : ∀ i, 0 ≤ i → i < 12 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_12 : ∀ i, 12 ≤ i → i < 24 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_24 : ∀ i, 24 ≤ i → i < 36 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_36 : ∀ i, 36 ≤ i → i < 48 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_48 : ∀ i, 48 ≤ i → i < 60 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_60 : ∀ i, 60 ≤ i → i < 72 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 60 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_72 : ∀ i, 72 ≤ i → i < 84 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_84 : ∀ i, 84 ≤ i → i < 96 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 84 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_96 : ∀ i, 96 ≤ i → i < 108 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_108 : ∀ i, 108 ≤ i → i < 120 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 108 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_120 : ∀ i, 120 ≤ i → i < 132 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_132 : ∀ i, 132 ≤ i → i < 144 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 132 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_144 : ∀ i, 144 ≤ i → i < 156 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_156 : ∀ i, 156 ≤ i → i < 168 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 156 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_168 : ∀ i, 168 ≤ i → i < 180 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_180 : ∀ i, 180 ≤ i → i < 192 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 180 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_192 : ∀ i, 192 ≤ i → i < 204 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_204 : ∀ i, 204 ≤ i → i < 216 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 204 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_216 : ∀ i, 216 ≤ i → i < 228 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_228 : ∀ i, 228 ≤ i → i < 237 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 9 228 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 237 → dat.tagsOK i = true := (range_split (range_split (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 (range_split tagChecked_36 tagChecked_48))) (range_split (range_split tagChecked_60 tagChecked_72) (range_split tagChecked_84 (range_split tagChecked_96 tagChecked_108)))) (range_split (range_split (range_split tagChecked_120 tagChecked_132) (range_split tagChecked_144 (range_split tagChecked_156 tagChecked_168))) (range_split (range_split tagChecked_180 tagChecked_192) (range_split tagChecked_204 (range_split tagChecked_216 tagChecked_228)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_12 : ∀ i, 12 ≤ i → i < 14 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 2 12 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 14 → dat.check 4 i = true := (range_split z4_0 z4_12)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 36 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_36 : ∀ i, 36 ≤ i → i < 48 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 60 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_60 : ∀ i, 60 ≤ i → i < 61 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 1 60 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 61 → dat.check 5 i = true := (range_split (range_split z5_0 (range_split z5_12 z5_24)) (range_split z5_36 (range_split z5_48 z5_60)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 36 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_36 : ∀ i, 36 ≤ i → i < 48 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 60 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_60 : ∀ i, 60 ≤ i → i < 72 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 60 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_72 : ∀ i, 72 ≤ i → i < 84 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_84 : ∀ i, 84 ≤ i → i < 96 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 84 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 108 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_108 : ∀ i, 108 ≤ i → i < 120 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 108 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_120 : ∀ i, 120 ≤ i → i < 132 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_132 : ∀ i, 132 ≤ i → i < 144 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 132 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 153 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 9 144 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 153 → dat.check 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_12 z6_24)) (range_split z6_36 (range_split z6_48 z6_60))) (range_split (range_split z6_72 (range_split z6_84 z6_96)) (range_split (range_split z6_108 z6_120) (range_split z6_132 z6_144))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_24 : ∀ i, 24 ≤ i → i < 36 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_36 : ∀ i, 36 ≤ i → i < 48 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 60 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_60 : ∀ i, 60 ≤ i → i < 72 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 60 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_72 : ∀ i, 72 ≤ i → i < 84 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_84 : ∀ i, 84 ≤ i → i < 96 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 84 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 108 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_108 : ∀ i, 108 ≤ i → i < 120 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 108 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_120 : ∀ i, 120 ≤ i → i < 132 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_132 : ∀ i, 132 ≤ i → i < 144 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 132 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 156 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_156 : ∀ i, 156 ≤ i → i < 168 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 156 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_168 : ∀ i, 168 ≤ i → i < 180 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_180 : ∀ i, 180 ≤ i → i < 192 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 180 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 204 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_204 : ∀ i, 204 ≤ i → i < 216 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 204 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_216 : ∀ i, 216 ≤ i → i < 228 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_228 : ∀ i, 228 ≤ i → i < 240 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 228 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 252 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_252 : ∀ i, 252 ≤ i → i < 264 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 252 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_264 : ∀ i, 264 ≤ i → i < 276 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_276 : ∀ i, 276 ≤ i → i < 288 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 276 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 300 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_300 : ∀ i, 300 ≤ i → i < 312 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 300 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_312 : ∀ i, 312 ≤ i → i < 324 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_324 : ∀ i, 324 ≤ i → i < 336 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 324 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : ∀ i, 336 ≤ i → i < 348 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_348 : ∀ i, 348 ≤ i → i < 360 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 348 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_360 : ∀ i, 360 ≤ i → i < 372 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_372 : ∀ i, 372 ≤ i → i < 384 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 372 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 396 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_396 : ∀ i, 396 ≤ i → i < 408 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 396 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_408 : ∀ i, 408 ≤ i → i < 420 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_420 : ∀ i, 420 ≤ i → i < 432 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 420 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_432 : ∀ i, 432 ≤ i → i < 444 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_444 : ∀ i, 444 ≤ i → i < 456 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 444 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_456 : ∀ i, 456 ≤ i → i < 468 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_468 : ∀ i, 468 ≤ i → i < 480 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 468 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : ∀ i, 480 ≤ i → i < 484 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 4 480 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 484 → dat.check 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_12) (range_split z7_24 (range_split z7_36 z7_48))) (range_split (range_split z7_60 z7_72) (range_split z7_84 (range_split z7_96 z7_108)))) (range_split (range_split (range_split z7_120 z7_132) (range_split z7_144 (range_split z7_156 z7_168))) (range_split (range_split z7_180 z7_192) (range_split z7_204 (range_split z7_216 z7_228))))) (range_split (range_split (range_split (range_split z7_240 z7_252) (range_split z7_264 (range_split z7_276 z7_288))) (range_split (range_split z7_300 z7_312) (range_split z7_324 (range_split z7_336 z7_348)))) (range_split (range_split (range_split z7_360 z7_372) (range_split z7_384 (range_split z7_396 z7_408))) (range_split (range_split z7_420 (range_split z7_432 z7_444)) (range_split z7_456 (range_split z7_468 z7_480))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_24 : ∀ i, 24 ≤ i → i < 36 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_36 : ∀ i, 36 ≤ i → i < 48 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 60 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_60 : ∀ i, 60 ≤ i → i < 72 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 60 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_72 : ∀ i, 72 ≤ i → i < 84 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_84 : ∀ i, 84 ≤ i → i < 96 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 84 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 108 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_108 : ∀ i, 108 ≤ i → i < 120 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 108 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_120 : ∀ i, 120 ≤ i → i < 132 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_132 : ∀ i, 132 ≤ i → i < 144 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 132 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_144 : ∀ i, 144 ≤ i → i < 156 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_156 : ∀ i, 156 ≤ i → i < 168 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 156 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_168 : ∀ i, 168 ≤ i → i < 180 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_180 : ∀ i, 180 ≤ i → i < 192 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 180 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 204 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_204 : ∀ i, 204 ≤ i → i < 216 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 204 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_216 : ∀ i, 216 ≤ i → i < 228 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_228 : ∀ i, 228 ≤ i → i < 240 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 228 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_240 : ∀ i, 240 ≤ i → i < 252 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_252 : ∀ i, 252 ≤ i → i < 264 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 252 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_264 : ∀ i, 264 ≤ i → i < 276 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_276 : ∀ i, 276 ≤ i → i < 288 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 276 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_288 : ∀ i, 288 ≤ i → i < 300 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_300 : ∀ i, 300 ≤ i → i < 312 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 300 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_312 : ∀ i, 312 ≤ i → i < 324 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_324 : ∀ i, 324 ≤ i → i < 336 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 324 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_336 : ∀ i, 336 ≤ i → i < 348 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_348 : ∀ i, 348 ≤ i → i < 360 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 348 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_360 : ∀ i, 360 ≤ i → i < 372 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_372 : ∀ i, 372 ≤ i → i < 384 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 372 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_384 : ∀ i, 384 ≤ i → i < 396 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_396 : ∀ i, 396 ≤ i → i < 407 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 11 396 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 407 → dat.check 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_12) (range_split z8_24 z8_36)) (range_split (range_split z8_48 z8_60) (range_split z8_72 z8_84))) (range_split (range_split (range_split z8_96 z8_108) (range_split z8_120 z8_132)) (range_split (range_split z8_144 z8_156) (range_split z8_168 (range_split z8_180 z8_192))))) (range_split (range_split (range_split (range_split z8_204 z8_216) (range_split z8_228 z8_240)) (range_split (range_split z8_252 z8_264) (range_split z8_276 z8_288))) (range_split (range_split (range_split z8_300 z8_312) (range_split z8_324 z8_336)) (range_split (range_split z8_348 z8_360) (range_split z8_372 (range_split z8_384 z8_396))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_24 : ∀ i, 24 ≤ i → i < 31 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 7 24 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 31 → dat.check 9 i = true := (range_split z9_0 (range_split z9_12 z9_24))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 10 i = true :=
  span_ok (by decide +kernel : span (dat.check 10) 1 0 = true)
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → dat.check 10 i = true := z10_0
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, dat.check s i = true := by
  interval_cases s
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
  · exact fun i hi => z10 i (Nat.zero_le i) hi
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_6 : ∀ i, 6 ≤ i → i < 11 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 5 6 = true)
private theorem rootChecked : ∀ i, 6 ≤ i → i < 11 → dat.root i = true := rootChecked_6
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 11 :=
  dat.lower 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Top
def target (x : Fin 7 → Bool) : Bool := (340282366915639659563314777577379332096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [3, 9]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [11, 8]⟩, ⟨.and, [14, 4]⟩, ⟨.and, [13, 6]⟩, ⟨.or, [15, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, Top.dom.testBit r.val = true →
    Top.roots.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    Top.goal.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ Top.roots, Avail mask256 Top.roots v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates Top.roots hfan 0 Top.roots Top.roots rfl hsup0
  set out := (execN C.gates Top.roots).getD C.output 0
  have hout : out &&& Top.dom = Top.goal &&& Top.dom := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : Top.dom.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 128 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : Top.dom < 2 ^ 128)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates Top.roots r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates Top.roots).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates Top.roots)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates Top.roots).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : Top.dom &&& mask256 = Top.dom := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& Top.dom = Top.goal &&& Top.dom := by
    rw [Nat.and_assoc, Nat.and_comm mask256 Top.dom, hd63, hout]
  have hncT : ¬ IsConst Top.dom Top.goal := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst Top.dom (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail Top.dom Top.roots w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 Top.dom, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach Top.dom Top.roots 0 Top.roots from rfl) hwsD
  have hL := Top.lower q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_104572__k11_aux

theorem PEqualNP.Outside.V_meta_104572__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366915639659563314777577379332096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366915639659563314777577379332096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_104572__k11_aux.upper, PEqualNP.Outside.V_meta_104572__k11_aux.lower⟩
