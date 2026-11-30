import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_77851__k10_aux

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

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega


def dom_n0 : Nat := 0x3333
def goal_n0 : Nat := 0xfeeefaeafeeafae0
def roots_n0 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0]
def dom_n1 : Nat := 0xffff
def goal_n1 : Nat := 0xfeeefaeafeeafae0
def roots_n1 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]
def dom_n2 : Nat := 0x55550000
def goal_n2 : Nat := 0xfeeefaeafeeafae0
def roots_n2 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]
def dom_n3 : Nat := 0xffff0000
def goal_n3 : Nat := 0xfeeefaeafeeafae0
def roots_n3 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]
def dom_n4 : Nat := 0xc0c0c0c
def goal_n4 : Nat := 0xfeeefaeafeeafae0
def roots_n4 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_n5 : Nat := 0xf0f0f0f
def goal_n5 : Nat := 0xfeeefaeafeeafae0
def roots_n5 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_n6 : Nat := 0x33333333
def goal_n6 : Nat := 0xfeeefaeafeeafae0
def roots_n6 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_n7 : Nat := 0xcccccccc
def goal_n7 : Nat := 0xfeeefaeafeeafae0
def roots_n7 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_n8 : Nat := 0x55555555
def goal_n8 : Nat := 0xfeeefaeafeeafae0
def roots_n8 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_n9 : Nat := 0xffffffff
def goal_n9 : Nat := 0xfeeefaeafeeafae0
def roots_n9 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_n10 : Nat := 0xc000c000c000c
def goal_n10 : Nat := 0xfeeefaeafeeafae0
def roots_n10 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_n11 : Nat := 0xf000f000f000f
def goal_n11 : Nat := 0xfeeefaeafeeafae0
def roots_n11 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_n12 : Nat := 0xcc00cc00cc00cc
def goal_n12 : Nat := 0xfeeefaeafeeafae0
def roots_n12 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_n13 : Nat := 0xff00ff00ff00ff
def goal_n13 : Nat := 0xfeeefaeafeeafae0
def roots_n13 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_n14 : Nat := 0x333300003333
def goal_n14 : Nat := 0xfeeefaeafeeafae0
def roots_n14 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_n15 : Nat := 0xffff0000ffff
def goal_n15 : Nat := 0xfeeefaeafeeafae0
def roots_n15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_n16 : Nat := 0x5555000055550000
def goal_n16 : Nat := 0xfeeefaeafeeafae0
def roots_n16 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_n17 : Nat := 0xffff0000ffff0000
def goal_n17 : Nat := 0xfeeefaeafeeafae0
def roots_n17 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_n18 : Nat := 0xc0c0c0c0c0c0c0c
def goal_n18 : Nat := 0xfeeefaeafeeafae0
def roots_n18 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_n19 : Nat := 0xf0f0f0f0f0f0f0f
def goal_n19 : Nat := 0xfeeefaeafeeafae0
def roots_n19 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_n20 : Nat := 0x3333333333333333
def goal_n20 : Nat := 0xfeeefaeafeeafae0
def roots_n20 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_n21 : Nat := 0xcccccccccccccccc
def goal_n21 : Nat := 0xfeeefaeafeeafae0
def roots_n21 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_n22 : Nat := 0x5555555555555555
def goal_n22 : Nat := 0xfeeefaeafeeafae0
def roots_n22 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_n23 : Nat := 0xffffffff00000000
def goal_n23 : Nat := 0xfeeefaeafeeafae0
def roots_n23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfeeefaeafeeafae0
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_n0
def pairsG : List (Nat × Nat) := [(1, 5), (1, 9), (4, 5), (4, 12), (8, 9), (8, 12)]
def r1sG : List Nat := [1, 1, 4, 4, 8, 8]
def r2sG : List Nat := [5, 9, 5, 12, 9, 12]
def mpG : Nat := 0x3f
def pool6G : List Nat := []
def xsM : List Nat := roots_n0.map (· &&& dom_n0)
def goalM : Nat := goal_n0 &&& dom_n0
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xb9ef265f
  | 3, 0 => 0xb9ef265f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x330000000000000000000000000000000000000000000000000000000000000030300000000000000000000000000000000000000000000000000000000000002222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x243
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3a000000000000000000000000000000000000000000000000000000000000002d0000000000000000000000000000000000000000000000000000000000000017
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n0 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n0 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_n0 goalM u ys) : RunD dom_n0 goalM u (ori ys) := h

def Z (s : Nat) := bar dom_n0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_n0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_n0 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_n0 roots_n0 goal_n0 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n0 goal_n0 := by
    have h0 : isConstB dom_n0 goal_n0 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_n0

theorem low_n0 : Lower dom_n0 roots_n0 goal_n0 4 := S_n0.noCircuit

theorem low_n1 : Lower dom_n1 roots_n1 goal_n1 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc, 4, 6)] (by decide +kernel) (by decide +kernel) low_n0
namespace S_n2
def pairsG : List (Nat × Nat) := [(18, 22), (18, 26), (20, 22), (20, 28), (24, 26), (24, 28)]
def r1sG : List Nat := [18, 18, 20, 20, 24, 24]
def r2sG : List Nat := [22, 26, 22, 28, 26, 28]
def mpG : Nat := 0x3f
def pool6G : List Nat := []
def xsM : List Nat := roots_n2.map (· &&& dom_n2)
def goalM : Nat := goal_n2 &&& dom_n2
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xa1e221b5
  | 3, 0 => 0xa1e221b5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5500000000000000000000000000000000000000000000000000000000000000505000000000000000000000000000000000000000000000000000000000000044440000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x243
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3a000000000000000000000000000000000000000000000000000000000000002d0000000000000000000000000000000000000000000000000000000000000017
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n2 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n2 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_n2 goalM u ys) : RunD dom_n2 goalM u (ori ys) := h

def Z (s : Nat) := bar dom_n2 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_n2 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_n2 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_n2 roots_n2 goal_n2 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n2 goal_n2 := by
    have h0 : isConstB dom_n2 goal_n2 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_n2

theorem low_n2 : Lower dom_n2 roots_n2 goal_n2 4 := S_n2.noCircuit

theorem low_n3 : Lower dom_n3 roots_n3 goal_n3 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000, 16, 17)] (by decide +kernel) (by decide +kernel) low_n2
namespace S_n4
def pairsG : List (Nat × Nat) := [(3, 11), (3, 19), (10, 11), (10, 26), (18, 19), (18, 26)]
def r1sG : List Nat := [3, 3, 10, 10, 18, 18]
def r2sG : List Nat := [11, 19, 11, 26, 19, 26]
def mpG : Nat := 0x3f
def pool6G : List Nat := []
def xsM : List Nat := roots_n4.map (· &&& dom_n4)
def goalM : Nat := goal_n4 &&& dom_n4
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x5a4cf9db
  | 3, 0 => 0x5a4cf9db
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0000000000000000000000000000000000000000000000000000000000000c000c000000000000000000000000000000000000000000000000000000000008080808
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x243
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3a000000000000000000000000000000000000000000000000000000000000002d0000000000000000000000000000000000000000000000000000000000000017
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n4 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n4 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_n4 goalM u ys) : RunD dom_n4 goalM u (ori ys) := h

def Z (s : Nat) := bar dom_n4 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_n4 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_n4 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_n4 roots_n4 goal_n4 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n4 goal_n4 := by
    have h0 : isConstB dom_n4 goal_n4 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_n4

theorem low_n4 : Lower dom_n4 roots_n4 goal_n4 4 := S_n4.noCircuit

theorem low_n5 : Lower dom_n5 roots_n5 goal_n5 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c, 24, 26)] (by decide +kernel) (by decide +kernel) low_n4
theorem low_n6 : Lower dom_n6 roots_n6 goal_n6 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x33330000, 1, 17)] (by decide +kernel) (by decide +kernel) low_n0
theorem low_n7 : Lower dom_n7 roots_n7 goal_n7 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0, 2, 6)] (by decide +kernel) (by decide +kernel) low_n4
theorem low_n8 : Lower dom_n8 roots_n8 goal_n8 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x55550000, 10, 26)] (by decide +kernel) (by decide +kernel) low_n2
namespace S_n9
def pairsG : List (Nat × Nat) := [(1, 5), (1, 9), (1, 17), (2, 6), (3, 7), (3, 11), (3, 19), (4, 5), (4, 6), (4, 12), (8, 9), (8, 12), (10, 11), (10, 14), (10, 26), (16, 17), (18, 19), (18, 22), (18, 26), (20, 21), (20, 22), (20, 28), (24, 25), (24, 26), (24, 28)]
def r1sG : List Nat := [1, 1, 1, 2, 3, 3, 3, 4, 4, 4, 8, 8, 10, 10, 10, 16, 18, 18, 18, 20, 20, 20, 24, 24, 24]
def r2sG : List Nat := [5, 9, 17, 6, 7, 11, 19, 5, 6, 12, 9, 12, 11, 14, 26, 17, 19, 22, 26, 21, 22, 28, 25, 26, 28]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_n9.map (· &&& dom_n9)
def goalM : Nat := goal_n9 &&& dom_n9
def NN : Nat → Nat
  | 4 => 3
  | 5 => 25
  | 6 => 12
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xea843b238f7fb5ba7d680bdc
  | 5, 0 => 0xfe96cb13eea19148ec4ef7f4ec2a0a81ea902df2e05b7550dd7da8b0d088ffa5ceef2316c42dbd66a88cb28a9f5f5890887f5fa986b042d186981ddb7f95d5887a04c1c1748073fd5e2e0e3054b1cb124f6731104188c1e52515df97197bee940f7afd40
  | 6, 0 => 0xf8b3c781ea902df2ceef2316b41bdfa392b4184b599be9b22c35619120b0149c1f16380d14e17f6b09e2bbbd090d6eb4
  | 7, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x555555550000000000000000000000000000000000000000000000000000000033333333000000000000000000000000000000000000000000000000000000000f0f0f0f00000000000000000000000000000000000000000000000000000000050505050000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000000000000055005500000000000000000000000000000000000000000000000000000000000f000f000000000000000000000000000000000000000000000000000000000000ffff
  | 0, 1 => 0xfa00fa0000000000000000000000000000000000000000000000000000000000f0fff0ff00000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000eeeeeeee00000000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000ccc0ccc000000000000000000000000000000000000000000000000000000000aaffaaff00000000000000000000000000000000000000000000000000000000aaaaaaaa
  | 0, 2 => 0xfffff0f000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000fffafffa00000000000000000000000000000000000000000000000000000000fff0fff000000000000000000000000000000000000000000000000000000000ffaaffaa00000000000000000000000000000000000000000000000000000000ffaa000000000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000fafafafa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x5a6f6ad6d47ad0b6a4e0b5
  | 5, 0, 0 => 0x5dab40d6f16ad036b45cd5a18168b4e65b45ab4a1ad17b5686035681816d16ad026b4e306ad8166a0c35b522d5218168ace55b562d5a18165a0a35b52305a1ad49b5686
  | 5, 0, 1 => 0x2d16ad016045682816d16ad046059ac40d4166ad035059ab38d6728b5686b45ac40dad16ad036
  | 6, 0, 0 => 0x5e2d5a14166ad035b45ab40d8116ad00505a2d4194168ad055b460d5a18168b588505a2d5a14168b5675b4e2d5a1ad48b5686
  | 7, 0, 0 => 0x168b5685
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 29
  | 5 => 34
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1ffff880000000000000000000000000000000000000000000000000000000001f88f870000000000000000000000000000000000000000000000000000000001c7fc7f0000000000000000000000000000000000000000000000000000000001c7fc0800000000000000000000000000000000000000000000000000000000003f83ff00000000000000000000000000000000000000000000000000000000003f8388000000000000000000000000000000000000000000000000000000000007807f0000000000000000000000000000000000000000000000000000000000007fff
  | 0, 1 => 0x3f83ff0000000000000000000000000000000000000000000000000000000000380380000000000000000000000000000000000000000000000000000000000007707f0000000000000000000000000000000000000000000000000000000000077078000000000000000000000000000000000000000000000000000000000000700000000000000000000000000000000000000000000000000000000000003f83ff0000000000000000000000000000000000000000000000000000000000000077
  | 0, 2 => 0x1ff83800000000000000000000000000000000000000000000000000000000001ff80000000000000000000000000000000000000000000000000000000000001f87ff70000000000000000000000000000000000000000000000000000000001f87f800000000000000000000000000000000000000000000000000000000001c07c770000000000000000000000000000000000000000000000000000000001c000000000000000000000000000000000000000000000000000000000000001c07c0000000000000000000000000000000000000000000000000000000000003803f7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1b66b080000000000000000000000000000000000000000000000000000000001688e870000000000000000000000000000000000000000000000000000000000c5d466000000000000000000000000000000000000000000000000000000000084400000000000000000000000000000000000000000000000000000000000001b81dd000000000000000000000000000000000000000000000000000000000012010800000000000000000000000000000000000000000000000000000000000180440000000000000000000000000000000000000000000000000000000000003fbb
  | 0, 1 => 0x1603e2200000000000000000000000000000000000000000000000000000000013babdd00000000000000000000000000000000000000000000000000000000013a2b990000000000000000000000000000000000000000000000000000000000dff5ff0000000000000000000000000000000000000000000000000000000000977178000000000000000000000000000000000000000000000000000000000096713800000000000000000000000000000000000000000000000000000000005b95ff00000000000000000000000000000000000000000000000000000000004994f7
  | 0, 2 => 0x1ffebdd0000000000000000000000000000000000000000000000000000000001ffc0440000000000000000000000000000000000000000000000000000000001ffffff0000000000000000000000000000000000000000000000000000000001fe7fbb0000000000000000000000000000000000000000000000000000000001edfef70000000000000000000000000000000000000000000000000000000001edc0440000000000000000000000000000000000000000000000000000000001e47e2200000000000000000000000000000000000000000000000000000000017bbfff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 24 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 24 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 24 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 24 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 3 => 3
  | 4 => 20
  | 5 => 130
  | 6 => 21
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xdd0fa7b635fb1d0812d3ebc6
  | 4, 0 => 0xf8b3c781c80e0e6cab287fcd8ea5022f8d1fcca979238a6e789459df76fc77b46c37d5ca53ad8950516d59cd49ac97fc4182401c3248e3cb20b0149c1f16380d1db02e6a11f700f709ec53e70162e051
  | 5, 0 => 0x62f720365f84236f5c34cd135b35c641599be9b258fb8f2d58b3bd535836681f57e66fe5577eeb9757647bd9569c8b90564c935655e50f085553a5b250e1ccfb49a52f42476b048344b7c79043e31893420b317640e196b33fbe43133f4a3df73b4dcee13b1e5a1b38748005364aa81e3623390134b0cb8f333979263216e1eb303a1b042fea22ca2e0794482dcf3e202c3561912b2489912a6b985927b9bfe126b8440225bdec56258c480e23423e9a21a8620b20b0149c202fbf561f16380d1e29e5df167b5bfa14e17f6b13195c25129dfe450e4e5b030d59fc0a0b7c984c0aa74b4309e2bbbd09224761091b60c3090f6918090d6eb405d2f105042f0bce
  | 5, 1 => 0xfb45f17ffa4da410f9cd4ecaf8b3c781f5c54831f2b12500f16c2f4cefbcd746ee7f0edfe6f78b7ee5c07ab4e402e0d9e39fa026e3804b31e2aafe28e269044ad7717f5dd5d7a2cecd39c9f0c6bcc35fc3e14ac6bb285d15baa62ab4b98e8086b8fccd3eb7fd87f4b762f0afb5b5bc32b41bdfa3b2d4fedab1391e7cac656c7fab95585aaacb8ff0a9e72701a928e4a3a8c42078a78f0814a18c6593a1454acb9dcd98c69d7eda3a989ce8d7974979bd9443ba2892b4184b916f2716910080238fd54a878f9570a78c461a4b8b4dccdc8a03e7927f5dffb97cfbddfb77f7b44a776b283a712ca5fc712a8d6570e709316f92c96d6c51a7bf6aba946b6490fcc5
  | 5, 2 => 0xff5b7bcaff29d782
  | 6, 0 => 0xe39fa026e269044ad5d7a2cec3e14ac6b98e8086b762f0afaacb8ff0a78f08149dcd98c6974979bd8fd54a877f5dffb962f72036569c8b90564c935634b0cb8f258c480e21a8620b202fbf561e29e5df0d59fc0a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x500000000000020000000000002
  | 4, 0 => 0x200000000841020000000000003000000000000100000000000050000000000007000000000000200000000c810500000000000050000000000008000000000000500000000000000000000000004000000004110000000000000000000000000004000000000000200000000000020000000000001
  | 5, 0 => 0x20000000000002000000000000200000000000050000000000002000000008510400000000000010000000000006000000000000400000000000010000000000003000000004110200000000000020000000000004000000000000300000000000000000000000000000000000000500000000000050000000000003000000000000300000000c51050000000000003000000000000500000000000070000000000005000000000000800000000000010000000000002000000000000200000000000020000000000001
  | 5, 1 => 0x200000000000020000000000007000000000000200000000c510300000000000010000000041102000000004110200000000000040000000000003000000000000200000000000020000000000004000000004110100000000000020000000000000000000000000500000000411020000000000002000000000000300000000000040000000000000000000000000000000000000010000000000005000000000000400000000000050000000000004000000000000500000000000020000000000002
  | 5, 2 => 0x50000000000000000000000000800000000411010000000000000000000000000000000000000000000000000003000000000000300000000000020000000000005000000000000200000000000010000000000003000000004110000000000c51050000000000000000000000000200000000000020000000000007000000000000100000000000030000000000005000000004110400000000c51030000000000004000000000000400000000000020000000000004000000000000700000000000030000000041100
  | 5, 3 => 0x2000000000000700000000c510300000000000010000000000001000000000000000000000000010000000041100000000000000800000000c51040000000000005000000004110000000000000000000000000008000000000000200000000000000000000041100000000000000000000000000070000000000004000000000000200000000411010000000000001000000000000000000000000050000000081101000000000000500000000000080000000000000000000000000100000000c11010000000041101
  | 5, 4 => 0x100000000c5104
  | 6, 0 => 0x100000000000000000000000000000000000000200000000000010000000000005000000000000100000000000010000000000003000000000000400000000000000000000000003000000000000000000000000020000000000002000000000000500000000000040000000000002000000000000300000000000000000000000004
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_n1 roots_n1 5 s ws hint
  | 1 => checkCutEntry dom_n3 roots_n3 5 s ws hint
  | 2 => checkCutEntry dom_n5 roots_n5 5 s ws hint
  | 3 => checkCutEntry dom_n6 roots_n6 5 s ws hint
  | 4 => checkCutEntry dom_n7 roots_n7 5 s ws hint
  | 5 => checkCutEntry dom_n8 roots_n8 5 s ws hint
  | 6 => checkCutEntry dom_n0 roots_n0 4 s ws hint
  | 7 => checkCutEntry dom_n4 roots_n4 4 s ws hint
  | 8 => checkCutEntry dom_n2 roots_n2 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n9 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n5 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n6 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n2 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n9 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_n9 goalM u ys) : RunD dom_n9 goalM u (ori ys) := h

def Z (s : Nat) := bar dom_n9 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 25 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 25 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 12 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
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
def RootG (s : Nat) : Bool :=
  scr dom_n9 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_n9 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_n9 roots_n9 goal_n9 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n9 goal_n9 := by
    have h0 : isConstB dom_n9 goal_n9 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_n9

theorem low_n9 : Lower dom_n9 roots_n9 goal_n9 8 := S_n9.noCircuit

namespace S_n10
def pairsG : List (Nat × Nat) := [(3, 19), (3, 35), (18, 19), (18, 50), (34, 35), (34, 50)]
def r1sG : List Nat := [3, 3, 18, 18, 34, 34]
def r2sG : List Nat := [19, 35, 19, 50, 35, 50]
def mpG : Nat := 0x3f
def pool6G : List Nat := []
def xsM : List Nat := roots_n10.map (· &&& dom_n10)
def goalM : Nat := goal_n10 &&& dom_n10
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xc40555c9
  | 3, 0 => 0xc40555c9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc000c00000000000000000000000000000000000000000000000000000000000c0000000c00000000000000000000000000000000000000000000000000000008000800080008
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x243
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3a000000000000000000000000000000000000000000000000000000000000002d0000000000000000000000000000000000000000000000000000000000000017
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n10 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n10 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_n10 goalM u ys) : RunD dom_n10 goalM u (ori ys) := h

def Z (s : Nat) := bar dom_n10 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_n10 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_n10 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_n10 roots_n10 goal_n10 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n10 goal_n10 := by
    have h0 : isConstB dom_n10 goal_n10 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_n10

theorem low_n10 : Lower dom_n10 roots_n10 goal_n10 4 := S_n10.noCircuit

theorem low_n11 : Lower dom_n11 roots_n11 goal_n11 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc000c000c000c, 48, 50)] (by decide +kernel) (by decide +kernel) low_n10
theorem low_n12 : Lower dom_n12 roots_n12 goal_n12 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc000c000c000c0, 2, 6)] (by decide +kernel) (by decide +kernel) low_n10
namespace S_n13
def pairsG : List (Nat × Nat) := [(1, 5), (1, 17), (1, 33), (2, 6), (3, 7), (3, 19), (3, 35), (4, 5), (4, 6), (16, 17), (18, 19), (18, 22), (18, 50), (20, 21), (20, 22), (32, 33), (34, 35), (34, 38), (34, 50), (36, 37), (36, 38), (48, 49), (48, 50), (52, 53), (52, 54)]
def r1sG : List Nat := [1, 1, 1, 2, 3, 3, 3, 4, 4, 16, 18, 18, 18, 20, 20, 32, 34, 34, 34, 36, 36, 48, 48, 52, 52]
def r2sG : List Nat := [5, 17, 33, 6, 7, 19, 35, 5, 6, 17, 19, 22, 50, 21, 22, 33, 35, 38, 50, 37, 38, 49, 50, 53, 54]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_n13.map (· &&& dom_n13)
def goalM : Nat := goal_n13 &&& dom_n13
def NN : Nat → Nat
  | 3 => 3
  | 4 => 11
  | 5 => 12
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x95071e9e71ba34e51bd78d48
  | 4, 0 => 0xdf866f6092cde7807d4fb6c17be4219c76e444896eff0b5a63f25c0d5f214d133f9a6a3935c853791cdd3626
  | 5, 0 => 0xfc6186b5fab4a6aef7570b67ba2e045467d0cec255bbd1f43ed5279027b801ee2352f7d61249c6e80ed4e76f003c1023
  | 6, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00cc00cc00000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000aa00aa0000000000000000000000000000000000000000000000000000000000aa000000aa000000000000000000000000000000000000000000000000000000550055005500550000000000000000000000000000000000000000000000000044004400440044000000000000000000000000000000000000000000000000000000ff000000ff0000000000000000000000000000000000000000000000000000000000ff00ff
  | 0, 1 => 0xff00aa00ff000000000000000000000000000000000000000000000000000000ff00aa0000000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000ff000000aa000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000fa00fa00f000f000000000000000000000000000000000000000000000000000fa00f000fa00f000000000000000000000000000000000000000000000000000f000f000f000f0
  | 0, 2 => 0xff00ff00ff000000000000000000000000000000000000000000000000000000ff00ff00aa00aa00000000000000000000000000000000000000000000000000ff00ff00aa000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ff00fa00f000f000000000000000000000000000000000000000000000000000ff00f000fa00f000000000000000000000000000000000000000000000000000ff00f000f000f000000000000000000000000000000000000000000000000000ff00aa00ff00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x9b4e64a48e64bc4e64
  | 4, 0, 0 => 0x51e839968d49ccb46a8e65a410722d22d39968d4184b66a0e55bad0732d1883995cd41ccb56a0e65
  | 5, 0, 0 => 0x51a838d68d41cc36b51a8399a8d5a0e66bd1a8399a8d41cc06a350731580d41cc050510730568d41cc16a3507311a906a0e66
  | 6, 0, 0 => 0x146a0e65
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 24
  | 4 => 29
  | 5 => 34
  | 6 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x71c780000000000000000000000000000000000000000000000000000000000000077000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffff880000000000000000000000000000000000000000000000000000000000071c0800000000000000000000000000000000000000000000000000000000001f81ff0000000000000000000000000000000000000000000000000000000000007fff
  | 0, 1 => 0x1e07e000000000000000000000000000000000000000000000000000000000001e000000000000000000000000000000000000000000000000000000000000001e07e000000000000000000000000000000000000000000000000000000000001e000000000000000000000000000000000000000000000000000000000000001e00000000000000000000000000000000000000000000000000000000000000198618000000000000000000000000000000000000000000000000000000000019861800000000000000000000000000000000000000000000000000000000001986180
  | 0, 2 => 0x1fffe000000000000000000000000000000000000000000000000000000000001ff80770000000000000000000000000000000000000000000000000000000001ff80000000000000000000000000000000000000000000000000000000000001ff80000000000000000000000000000000000000000000000000000000000001f861800000000000000000000000000000000000000000000000000000000001f861800000000000000000000000000000000000000000000000000000000001f861800000000000000000000000000000000000000000000000000000000001e07e77
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1575d780000000000000000000000000000000000000000000000000000000000a9a6f70000000000000000000000000000000000000000000000000000000000a980440000000000000000000000000000000000000000000000000000000000a026220000000000000000000000000000000000000000000000000000000001565908000000000000000000000000000000000000000000000000000000000156590800000000000000000000000000000000000000000000000000000000001b81dd0000000000000000000000000000000000000000000000000000000000006fbb
  | 0, 1 => 0x1edfe660000000000000000000000000000000000000000000000000000000001ed90440000000000000000000000000000000000000000000000000000000001e47e220000000000000000000000000000000000000000000000000000000001e436220000000000000000000000000000000000000000000000000000000001e410000000000000000000000000000000000000000000000000000000000001bbe9dd0000000000000000000000000000000000000000000000000000000001ba6fbb00000000000000000000000000000000000000000000000000000000019a6999
  | 0, 2 => 0x1fffe660000000000000000000000000000000000000000000000000000000001ffb6f70000000000000000000000000000000000000000000000000000000001ffb6660000000000000000000000000000000000000000000000000000000001ff90440000000000000000000000000000000000000000000000000000000001fff9dd0000000000000000000000000000000000000000000000000000000001fe7fbb0000000000000000000000000000000000000000000000000000000001fe79990000000000000000000000000000000000000000000000000000000001edfef7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 24 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 24 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 24 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 24 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 3
  | 5 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xaa8483f1a5e2e6eb6a627947
  | 5, 0 => 0xf150752eede69525d8f9f269d51ee616d1cd36f1cffad924bf98b147bef1a836a5e2e6eba3f876e69661eed3963660d18c58126482092a6e6e21827544608fe22932dee32659db28236d2b7b11927a610893e0840322b61c
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x100000000000000000000000001
  | 5, 0 => 0x1000000000000000000000000010000000000000000000000000000000000000000000000000001000000000000000000000000000000000000001000000000000000000000000000000000000001000000000000000000000000010000000000001000000000000100000000000000000000000000000000000000100000000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_n11 roots_n11 5 s ws hint
  | 1 => checkCutEntry dom_n12 roots_n12 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n13 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n12 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n13 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_n13 goalM u ys) : RunD dom_n13 goalM u (ori ys) := h

def Z (s : Nat) := bar dom_n13 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 11 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_n13 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_n13 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_n13 roots_n13 goal_n13 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n13 goal_n13 := by
    have h0 : isConstB dom_n13 goal_n13 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_n13

theorem low_n13 : Lower dom_n13 roots_n13 goal_n13 7 := S_n13.noCircuit

theorem low_n14 : Lower dom_n14 roots_n14 goal_n14 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x333300000000, 1, 33)] (by decide +kernel) (by decide +kernel) low_n0
theorem low_n15 : Lower dom_n15 roots_n15 goal_n15 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc0000cccc, 4, 6)] (by decide +kernel) (by decide +kernel) low_n14
theorem low_n16 : Lower dom_n16 roots_n16 goal_n16 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5555000000000000, 18, 50)] (by decide +kernel) (by decide +kernel) low_n2
theorem low_n17 : Lower dom_n17 roots_n17 goal_n17 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa0000, 16, 17)] (by decide +kernel) (by decide +kernel) low_n16
theorem low_n18 : Lower dom_n18 roots_n18 goal_n18 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc000c000c000c00, 3, 11)] (by decide +kernel) (by decide +kernel) low_n10
theorem low_n19 : Lower dom_n19 roots_n19 goal_n19 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0c0c0c0c, 24, 26)] (by decide +kernel) (by decide +kernel) low_n18
theorem low_n20 : Lower dom_n20 roots_n20 goal_n20 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3333000033330000, 1, 17)] (by decide +kernel) (by decide +kernel) low_n14
theorem low_n21 : Lower dom_n21 roots_n21 goal_n21 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0c0c0c0c0, 2, 6)] (by decide +kernel) (by decide +kernel) low_n18
theorem low_n22 : Lower dom_n22 roots_n22 goal_n22 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5555000055550000, 10, 26)] (by decide +kernel) (by decide +kernel) low_n16
namespace S_n23
def pairsG : List (Nat × Nat) := [(32, 33), (34, 35), (34, 38), (34, 50), (36, 37), (36, 38), (36, 44), (40, 41), (40, 44), (42, 43), (42, 46), (42, 58), (48, 49), (48, 50), (52, 53), (52, 54), (52, 60), (56, 57), (56, 58), (56, 60)]
def r1sG : List Nat := [32, 34, 34, 34, 36, 36, 36, 40, 40, 42, 42, 42, 48, 48, 52, 52, 52, 56, 56, 56]
def r2sG : List Nat := [33, 35, 38, 50, 37, 38, 44, 41, 44, 43, 46, 58, 49, 50, 53, 54, 60, 57, 58, 60]
def mpG : Nat := 0xfffff
def pool6G : List Nat := []
def xsM : List Nat := roots_n23.map (· &&& dom_n23)
def goalM : Nat := goal_n23 &&& dom_n23
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xbe37fa2f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000aaaaaaaa00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000000000000000000000000000000000000000000000000000e0f80000000000000000000000000000000000000000000000000000000000001c0700000000000000000000000000000000000000000000000000000000000000e0e0000000000000000000000000000000000000000000000000000000000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff80800000000000000000000000000000000000000000000000000000000000f0fc0000000000000000000000000000000000000000000000000000000000009c574000000000000000000000000000000000000000000000000000000000004ae2e0000000000000000000000000000000000000000000000000000000000025293
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n23 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_n23 goalM u ys) : RunD dom_n23 goalM u (ori ys) := h

def Z (s : Nat) := bar dom_n23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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
def RootG (s : Nat) : Bool :=
  scr dom_n23 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_n23 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_n23 roots_n23 goal_n23 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n23 goal_n23 := by
    have h0 : isConstB dom_n23 goal_n23 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_n23

theorem low_n23 : Lower dom_n23 roots_n23 goal_n23 5 := S_n23.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(1, 5), (1, 9), (1, 17), (1, 33), (2, 6), (3, 7), (3, 11), (3, 19), (3, 35), (4, 5), (4, 6), (4, 12), (8, 9), (8, 12), (10, 11), (10, 14), (10, 26), (16, 17), (18, 19), (18, 22), (18, 26), (18, 50), (20, 21), (20, 22), (20, 28), (24, 25), (24, 26), (24, 28), (32, 33), (34, 35), (34, 38), (34, 50), (36, 37), (36, 38), (36, 44), (40, 41), (40, 44), (42, 43), (42, 46), (42, 58), (48, 49), (48, 50), (52, 53), (52, 54), (52, 60), (56, 57), (56, 58), (56, 60)]
def r1sG : List Nat := [1, 1, 1, 1, 2, 3, 3, 3, 3, 4, 4, 4, 8, 8, 10, 10, 10, 16, 18, 18, 18, 18, 20, 20, 20, 24, 24, 24, 32, 34, 34, 34, 36, 36, 36, 40, 40, 42, 42, 42, 48, 48, 52, 52, 52, 56, 56, 56]
def r2sG : List Nat := [5, 9, 17, 33, 6, 7, 11, 19, 35, 5, 6, 12, 9, 12, 11, 14, 26, 17, 19, 22, 26, 50, 21, 22, 28, 25, 26, 28, 33, 35, 38, 50, 37, 38, 44, 41, 44, 43, 46, 58, 49, 50, 53, 54, 60, 57, 58, 60]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 2 => 1
  | 3 => 17
  | 4 => 33
  | 5 => 80
  | 6 => 290
  | 7 => 195
  | 8 => 29
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x8734ed5
  | 3, 0 => 0xfa28ec4eec7607f7e0a094ccd80099bcd3af69ecd1bda046b085eab18f3e59e08ca26ab958dd81e8542d3cf75054b4354277433422d6dfef17016cc4140c5e81066b7e6f
  | 4, 0 => 0xfc2b54f3fbc4f6dbef329e06ebe8bb1fea855237e5dd9106c93c0c4dc4a5db71c48a3b52c17d1a58bd0c2883b5a7a72db11f11bfa93c6a1e96032761747f6f6c7322f2bd6ce45966577ac0f350a600154cc9ac2b45e2da7044b80e0a3d0f04fe38caf7462de49449296d6e6027f47fe42648fde41cfcac701a8e15f2149a3b5000b1a036
  | 5, 0 => 0xb1759700b11c2471aed803b2aa231821a9c6794c9dd962889bfc9f1e926947538febc0c48eb0573f8e3c355289634dbf8892c2c78151af9e7fec9d537fda4eaa7f26204d7cbd4f9c7cb4e4df7a4924d676b3416c756498da718a309c705161556e8316d96c65570f6ab3841268b5405a6732eeab5bd8327a5bc1e21c5b45ae1559df37c558a02f6d56c00a97529505545027f3b74b331d2f493e932547574647472624e3447d03a3443511bc4432d5cb3d6050de3d3a169c3d287cb338c809f838c4f6873575a32e315d4fbf2538064a21f4bc392085b8381f8d6d411a152cda10d9e76c108ccbb21078a91d0cbb604308d00aef01c403db01548c1900fe325c
  | 5, 1 => 0xf4fa3cb8ea9b7f5de62edce6e5e8f774e331499ee142338bcd1709f3c54e12d4c48fa864c1f99409c1f7b603c0491e99bb7872ecb5f65d16b3782521b1d8176d
  | 6, 0 => 0x3d58ffe73c43a1fe3c3c2a323be092d83af8c8873aae04d83a8906683582312932008a2930bfa5f230aea32c2fbe19942f2b863b2ebb61c42b4cdf84281d34a2256a2da72525ce5d23aa133921f48c8d21eb433c219f0041219084bb2056e993200769371fb10f7a1f1b30f31e9ce19d1cc1c7601c6d86181bf3181018917f94176adfb516da8c6f149ae07f1182c6e9114f891e10f31c580ebbf6f60e5c2def0e0efed00ce8d0e80cdeecc20c95bc360c7b645309ea917808c28abe08ad51ce089d8c4e08993414074d7544074667d80741a7a407299a30058872c2052d688b02d5aaf50240b0b901d750db0178a59700bd628100ae951800aa571900924263
  | 6, 1 => 0x6eaf552a6e0c00676dc766ec689eda7667cd129d65fb2f3065d90201659a2c8a64cba8fe63ba960e6399698a6377836d635f662163593cf1629a1d466287a9766266db8a621ee9a361170055606b7518605cf9925c6b5b2e5c132dfc5becf3ba5be005685b12549a55ce9e0555ca4cb15495d0a75412d21c539fb7ea535f7b1552a06bc2524263ad51ed4470519c89944fbba7894ecd7c284e54bd934d3c625a4cd391e84cb02b5b4bcac3884bb6a0f34a56232947a0981e47440be246f5e80846d407a546cce31a46a501424646e00c451125cf446755734432246e42c9bb70427a014541565d9440ee78033fde3bf63e8fb1d63e8136503e66de6d3db489d7
  | 6, 2 => 0xa9a87301a898adeca8255610a776d0b9a76b4f4da750f76aa683c8d2a3981dd5a3226704a07792429f0ccacc9e73e15c9dd6753a9dd647ab9bd7494f9aac9e129a4a83089950b96898aadf4f981307c2980d6f1897c47c1b97a57ac197394b48958ffed7956457209559d7e49522500391044f17900d21a48eaae5848dd86dd48c9b8cc68c7eab998b8b8f368a7a9db88a69f73588d52f7f868435eb85753428852511f58338a74282641cb97dbbec7d7d908acf7d6e825a7c7e1f537c6007d37c1d2c577b97a5ea7b07922d792f85fc78780e7277a60ff376ad33d2761d9e8875c9b77f731d8acd71976acb70b39b0470a7275b70397887703080d56ef35a18
  | 6, 3 => 0xe12e834bdcd07cdcdcbc9009dbbc6b1edb749832da9b71c7da1e7a29d9624ad3d7fb9027d7744917d75911abd6df7c99d6c1d7b4d55aedbed4e6c38fd4861306d2b65212d2aec811d1bb4020d1592998d0fb3010d0fb1cfdd0e09d4ccfc1ef54cea6c849cc98182ccc35fd22cb843643ca011952c879566ac80b3e80c7f1dfaac6e417f6c63deca2c6315ab4c595e201c46ef841c13bbc25c0a273d9c03ddbb7bfe1c44dbfcbde74bd599473bcf64694bc83116dbc45abcfbb2c7caab9d31f25b8bd25c9b60a28a2b5a15830b57ac8adb42d7a8ab0f7f7a1b0f72b05b0722955afa76697aeb691e3ae98c2d7adc5f095ad23c7b6acc344cbacbd3eedaba8a25f
  | 6, 4 => 0xff844943ff6a154ffdaefc54fccfe7aafbec75b6fb6e252af9bb2a49f9854b66f81fc38bf7b65705f7815c1bf727ffc3f6c286d1f6b5bc52f5e3f479f4d0135ff22ed358f0fac2f7f064dccbf04a4fabefb20903efa703a7efa50aa1ee73db6eedf3b601ed34212bec66b1a2e996270de97c4700e9186316e2199ef9e1fdf0a7e1d5d790e15381bb
  | 7, 0 => 0x480017ee47c656fb477294e643cfd0223fd89f2f3efe3b2b3eb72f933d7b1e3a3d4337b83d0508da3ce83b323cc117773c8dd9ac3a1a9e38376a4f69363bc04334f9221f34e3ed303284b8663265f799315f0dca3002663c2fd35fd92ee5f83b2ea681922e00a7792de5fa242d2b64b72ceb381e2c4d451b2bf8d6b72ad2a9b42ac299d127a4a9782572009524ba3ed621f40ce0212245071f505e561cf1298c1c1160c61ae554351acafc5219b22bfc19b15e6817802805171222bd16ed244d15dadce1128177ed11c9fc59106602d20ecd7e060eccb7400de1f81f0b1f7fa90b19a1d30b198ec009703723082f241e07cb40340297623900f26ece00993e4c
  | 7, 1 => 0xaf359018a906a98fa8fc3611a8fa3d0ba79e5861a64e8b36a5ef21d7a54e664ba304b735a1eb84609fb89e4d9eadcef39b6ed1639a8d182a9a31aaa697b3be83907613238f0950aa8ed4acb68e9d72eb8cbedd858c0b847c895dd9a187abe5728704d3d1868841c185db428984fccbd184135e9583b31a7d824f20f6813bcdaf8128f3f3811277057fdfe9057d80b43b79930e21764d3db574289a007212583371e3fb216a3c8bb968db01f76897507568273a5d6722ad0064bb1a68644d152063ff7f4761ede056619f6a4560c081b75f40357b5d3edab75b17602059ccc4ac5593a3e150c1bb7d4f1c75a54cd3f7294cae6cf64c8d80f44b953a214a598181
  | 7, 2 => 0xfc1eeddafa359d84f7d668baf7a272fef77c0b91f4c886ecf3caa704f3498f0ef1dccc71ece124ddeb8687baeb2014dbeb05af72ea5d0618e9f6ba3be9a9cac8e9430aa7e91e322fe7f44a52e7d7a280e66acd38e5116fb3e3c453f9e3aa85bde2295a12e17cf3aae0fcdae2dd44ebefdcf66048dae5b725d7fb8f7bd6363344d3e57a00d3d6fe7ad277431ed111535acf1a6defcedaf033ce16f6e3cdef810bcda49f1acb694c08cad7f953c7bf284bc5eaeea0c48f09f6c11b76cfc0a2a7aec060a091bf75efa6bf1a8222be769f18be620e8cbd15572dbc0e880fbbc01f92b8f04debb67e4a96b5ec2866b5c668b8b3c7f7b0b32747c9b1d8d9dfb0b06ff8
  | 7, 3 => 0xff3d59a2fdf4a2a0fded189f
  | 8, 0 => 0xf9554771f92dd199f61649e1eab44034d43a869fc43bc065c02871deba47a138b749d50ab03b1c5fa42346309437159c8ff96af68f8b65ae8d2c30e477cbd18262a89ff75b40b6ca59e4d22044efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360242a74e0196926bf167ebc1d0ee8d64b
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x55005500550055000000000000000000000000000000000000000000000000003300ff003300ff00000000000000000000000000000000000000000000000000050005000500050000000000000000000000000000000000000000000000000000ffff0000ffff00000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000000000000ff00ff00000000000000000000000000000000000000000000000000000000000f000f
  | 0, 1 => 0x707070707070707000000000000000000000000000000000000000000000000050555550505555500000000000000000000000000000000000000000000000005050f0f05050f0f000000000000000000000000000000000000000000000000050505050505050500000000000000000000000000000000000000000000000003030f0f03030f0f00000000000000000000000000000000000000000000000000ff00ff00ff00ff0000000000000000000000000000000000000000000000000077007700770077000000000000000000000000000000000000000000000000005500ff005500ff
  | 0, 2 => 0x1111ffff1111ffff000000000000000000000000000000000000000000000000111155551111555500000000000000000000000000000000000000000000000011111f1f11111f1f00000000000000000000000000000000000000000000000011111111111111110000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a0000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a
  | 0, 3 => 0x5555555555005500000000000000000000000000000000000000000000000000554455445544554400000000000000000000000000000000000000000000000054545454545454540000000000000000000000000000000000000000000000005050505050505050000000000000000000000000000000000000000000000000444444444444444400000000000000000000000000000000000000000000000033333f3f33333f3f00000000000000000000000000000000000000000000000033333333333333330000000000000000000000000000000000000000000000001515151515151515
  | 0, 4 => 0xaaaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000aaaaaaaaaaa0aaa0000000000000000000000000000000000000000000000000aaaaaaaaaa00aa00000000000000000000000000000000000000000000000000aaaa0000aaaa0000000000000000000000000000000000000000000000000000a5a5a5a5a5a5a5a5000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a000000000000000000000000000000000000000000000000088888888888888880000000000000000000000000000000000000000000000005555555555555555
  | 0, 5 => 0xcccccccccc00cc00000000000000000000000000000000000000000000000000ccccc0c0ccccc0c0000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000cc88cc88cc88cc88000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000bbbbbbbbbbbbbbbb000000000000000000000000000000000000000000000000aaaaaaaaaaffaaff
  | 0, 6 => 0xeeeeaaaaee00aa00000000000000000000000000000000000000000000000000eeee0000eeee0000000000000000000000000000000000000000000000000000ecececececececec000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea000000000000000000000000000000000000000000000000eaeae0e0eaeae0e0000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000ccccccccccccc0c0000000000000000000000000000000000000000000000000ccccccccccc0ccc0
  | 0, 7 => 0xf0a0f000f0a0f000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee000000000000000000000000000000000000000000000000eeeeeeeeeeeaeeea000000000000000000000000000000000000000000000000eeeeeeeeeeaaeeaa000000000000000000000000000000000000000000000000eeeee0e0eeeee0e0000000000000000000000000000000000000000000000000eeeecccceeeecccc000000000000000000000000000000000000000000000000eeeeaaaaeeeeaaaa
  | 0, 8 => 0xfafa0000fafa0000000000000000000000000000000000000000000000000000faaafaaafaaafaaa000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8000000000000000000000000000000000000000000000000f0f5f0f5f0f5f0f5000000000000000000000000000000000000000000000000f0f0fffff0f0ffff000000000000000000000000000000000000000000000000f0f0f0f0f0fff0ff000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000f0f00000f0f00000
  | 0, 9 => 0xfcfca8a8fcfca8a8000000000000000000000000000000000000000000000000fcecfcccfcecfccc000000000000000000000000000000000000000000000000fcccfcccfcccfccc000000000000000000000000000000000000000000000000fafafafafafafafa000000000000000000000000000000000000000000000000fafafafafaf0faf0000000000000000000000000000000000000000000000000fafafafafa00fa00000000000000000000000000000000000000000000000000fafaf0f0fafaf0f0000000000000000000000000000000000000000000000000fafaaaaafafaaaaa
  | 0, 10 => 0xffa0ffa0ffa0ffa0000000000000000000000000000000000000000000000000ff88ff88ff88ff88000000000000000000000000000000000000000000000000ff05ff05ff05ff05000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000fefefafafefefafa000000000000000000000000000000000000000000000000fefefafafef0faf0000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc000000000000000000000000000000000000000000000000fcfcf0f0fcfcf0f0
  | 0, 11 => 0xffccffccffc0ffc0000000000000000000000000000000000000000000000000ffccffc0ffccffc0000000000000000000000000000000000000000000000000ffccff00ffccff00000000000000000000000000000000000000000000000000ffccaa88ffccaa88000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc0000000000000000000000000000000000000000000000000ffaaffaaffaaffaa000000000000000000000000000000000000000000000000ffaaff00ffaaff00000000000000000000000000000000000000000000000000ffaa0000ffaa0000
  | 0, 12 => 0xffff0000ffaa0000000000000000000000000000000000000000000000000000ffff0000ff000000000000000000000000000000000000000000000000000000fffafffafffafffa000000000000000000000000000000000000000000000000fffafff0fffafff0000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000ffeeffaaffeeffaa000000000000000000000000000000000000000000000000ffeaffe0ffeaffe0000000000000000000000000000000000000000000000000ffccffccffccffcc
  | 0, 13 => 0xffffaaaaffffaaa0000000000000000000000000000000000000000000000000ffffaaaaffffaa00000000000000000000000000000000000000000000000000ffffaaaafff0aaa0000000000000000000000000000000000000000000000000ffffaaaaffaaaaaa000000000000000000000000000000000000000000000000ffffaaaaff00aa00000000000000000000000000000000000000000000000000ffffa0a0ffffa0a0000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000ffff0000fff00000
  | 0, 14 => 0xfffff0f0fffff0f0000000000000000000000000000000000000000000000000fffff0f0fffaf0f0000000000000000000000000000000000000000000000000fffff0f0fff0f0f0000000000000000000000000000000000000000000000000fffff0f0ffaaf0a0000000000000000000000000000000000000000000000000fffff0f0ff00f000000000000000000000000000000000000000000000000000ffffccccffffcccc000000000000000000000000000000000000000000000000ffffc0c0ffffc0c0000000000000000000000000000000000000000000000000ffffaaaaffffaaaa
  | 0, 15 => 0xffffffffeaeae0e0000000000000000000000000000000000000000000000000ffffffffc0c0c0c0000000000000000000000000000000000000000000000000ffffffffaaaa0000000000000000000000000000000000000000000000000000ffffffffa0a0a0a0000000000000000000000000000000000000000000000000ffffffff50505050000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000fffffafafff0faf0
  | 1, 0 => 0xffffffffffaa0000000000000000000000000000000000000000000000000000ffffffffff00ff00000000000000000000000000000000000000000000000000fffffffffafafafa000000000000000000000000000000000000000000000000fffffffffafaf0f0000000000000000000000000000000000000000000000000fffffffffafa0000000000000000000000000000000000000000000000000000fffffffff0f0f0f0000000000000000000000000000000000000000000000000fffffffff0f00000000000000000000000000000000000000000000000000000fffffffff0a0f000
  | 1, 1 => 0xffffffffffffff00000000000000000000000000000000000000000000000000fffffffffffff0f0000000000000000000000000000000000000000000000000fffffffffffafff0000000000000000000000000000000000000000000000000fffffffffff0fff0000000000000000000000000000000000000000000000000ffffffffffaaffaa000000000000000000000000000000000000000000000000ffffffffffaaff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x7a61533
  | 3, 0, 0 => 0x86764d2748d754d27469544b3c47f544c3a4695a523246960522747869463246f54413c478694d2747a614c3a4695a4b3046e60413b48676463248d75463246e54413c469604b3b4
  | 3, 0, 1 => 0x7a5453334
  | 4, 0, 0 => 0x88694e4127569544c302656e5441302758269544c3c57a544c3a3356954413c2558a695a4b3256954413c26578693e322757a544c3a1556e54413b325007a544c154695a41373257a54534c3a569544b302756e60412f275
  | 4, 0, 1 => 0x696041372758a695a4a32569544b3b3257a544c3a0c5695a4b322f56f54413027569604b2f275007a543a0c486763e32275695a41302558d753e32275695a41302656d544132245695452322758a695a4c3056960413b255
  | 4, 0, 2 => 0x8a69544c3c5
  | 5, 0, 0 => 0x8a69544c30276008a695a4c3256960412f27256007a6957320c5866e60413227686745441322768a695f41302768a6954413c2768869413f322768a695a4c322768a705441322468269544c473d6866754413d27682695453322768a69544b322768a69594132276
  | 5, 0, 1 => 0x7a6954322356954413b32256866c6954413d6695a41322f256827754502e2767a69574c320c67a69594e412767a54413a271568a695449322760086775a4c3258a69544c32266007a5441271558a6e5441322768a695441271b600007a544c3a4866954413c276
  | 5, 0, 2 => 0x8b695941322768d75544132276866955413227686675a413227686695a4a41326695441302726689696041322568d8660412d27680695941322766b69604132276826954413c276007a77543d0c5866960413b27686694132271e60086695a4b3250082544c3d045
  | 5, 0, 3 => 0x866962413227686695a413027686695a413228669544b322f2768a695a41322568a695a4132266008269543d0c58a695a41302766d695441322767a77544c3d0c68a7a695a4c3268269544c30276867654413227669544130272568a86695a4c3267a69544c32236
  | 5, 0, 4 => 0x786954413227686775e412e2766e5441322f2768669604b3227686695a413832669544137322768369544c413d68b6954493227686695a4b4132686696041382768269544c3d0c67a69643f322768269544c383268a6f5441322768a69544a322768a82695a4c326
  | 6, 0, 0 => 0x8669544132270c77a7765544c3227700544132270401600826954413d2067a77544132270c77a69544c413d0c700866960412d2760069544c32270268369544c413227700826954453227686695a41322d2777a69594132271377a69544132270f7007a694932270a67a69544c4138327826954494132277
  | 6, 0, 1 => 0x86695a413d276695441322f2725700008269544c3d5007a4132200a046008a695441322067a7054413224137008269544129276006954412719016007a775a544c32600886954413227682695954413227700865432271304600866954412e2760082695432201c6008677544c32276008254434132276
  | 6, 0, 2 => 0x7a69544132271e77a69645441322777a69544c32220c786695a41322c27786695a413227017007a54412719036008254412719046008677544132206008669544b32276008669594132276008269544c322068669665a413227700695441322002682695a544c322777a69544f4132277007a694120190a6
  | 6, 0, 3 => 0x7a543220131167a695d5a41322777a6963594132277826965544c322778669544a4132277008277544c322768269544132270c7007a693220130a6007a544136322068469544941322770086695441201b67a696454493227700867054413224600827754412e276006954322713016008d66544132276
  | 6, 0, 4 => 0x86695a4132206007a54413d2717686695a41322f2777a695554413227789866954413d2778677735441322778a8669544c32277007a544127140468269544c47322770082695a544c3267a695941322708786695a584132277007a5432271303600825432271304600826954412e2767a695441271b137
  | 6, 0, 5 => 0x8669604132272570082775441322067a69544c47413d7008269594132276007a544332271367a54413d3836277007a69543d20136007a695432270d6007d69543227136866954413b322777a69635a4c322777a706354413224700866960412f2767a6954493227137008654413d270467a6954534132277
  | 6, 0, 6 => 0x86775a41322768a6954413227267008270544132246007a4132270a03600824132270a04686756954413227700866e5441322760086695441271b60086695d413227600007a54413a2758d865441322d277007a695429271360069544241322768673695441322777a695c544132277008a695a4132276
  | 6, 0, 7 => 0x7d694132270a68a69544132272577a6954413227067007a54271913046008660413227046006954413d27016008669544932276898669604132277007a77544c271967a6954413d270778669655a4132277008667544132276007a775441271a60086695641322760082695441201b67a6954413227097
  | 6, 0, 8 => 0x8269544131276008a695441302767a6962544132277008254413d270467a69635441271b7007a694129270a60086544132200468a8269544c32277007a77542e27136866954413228277007a434132270a6007a69635a4c3267a69544132271877a6954512a27207007a69413d200a67a6954413432207
  | 6, 0, 9 => 0x886959544132277866c695441322777a6960544138277007a4127190a046007a5443413d2768669544b4132277006960413227016007a69542e2713687695a544132277008a544132270467a69635449322770086695441201967a69544132271677a69544132270b77a6954413227087007a77544120196
  | 6, 0, 10 => 0x8669544130276007a77543220136007a69593227136008269544c2719686695a4c4132277008269544932276007a77412e270a68a6954413227247007a695441321860069544132200167a775450412e277007a6954512a2060082544c32270468986775441322770054413227040260082695441271b6
  | 6, 0, 11 => 0x7a6954201b136008254413220046007a70543224136866954413832277007a3227130a046007a69412e270a6006b69544132276007a774c32270a67e6954413227207007a544c413d046866954424132277007a775432270c68a86695a413227700007a69574c3257a69544132271d7008669543220136
  | 6, 0, 12 => 0x865a4132270467a69544132270d77d69544132271377a69544441322777a775e54412e2777a6954504c32277007754413227016866954413d270170082695441201967a77544132270770082695450322767a544132272011786696654413d2777a695a544138327008169544132206008969544132256
  | 6, 0, 13 => 0x86695a4132270777a77544c322b2777a69544134321870086544132270367a77544c32270c7007a694132270867a69544932270d7007a543d2713046007a695441292060086695a41271960084695441322760086695a4c413268a69685441322777a6954413d270c7007a774132200a6007a54434132206
  | 6, 0, 14 => 0x7a54412019046007a544132201160082695432270c6008869594132276866960413227017866960413227207007a695441201468a82695a4132277866954494132277008269543220136008269544130276007a6941201b0a6007a704132240a60086695a4132256007e69544132206008469544932276
  | 6, 0, 15 => 0x7a6954413d0c60086695441292760086695a3227136867069604132277007a775441292767a695b4132272078269544c322d2778269544138322777a695441322712700695a413227016007a54413d362060082694c32270a600865443413227600866954413d206007a6954271b13600694132270a026
  | 6, 1, 0 => 0x7d6963544132277006954413227006008269544c3d276007a543220130460086544127190460082694132200a6007b695441322067a6959413f322778a69544132272077a69645941322778a69544132270478a6966544132277007a413d270a0468269544132270777a695441322705700007a77544c3d5
  | 6, 1, 1 => 0x7a695432220c600867754412e2767a69544132270e7867754413227017008a69544c322768269544c322b2778677665441322778269544c32270c70082544132270368a7069544132277007a6941271b0a6007a695420191360086696041322060086694132270768d8669604132277866b69544132277
  | 6, 1, 2 => 0x7a695b41322068669544132271f7
  | 7, 0, 0 => 0x8670695441322777a695441322720198007a6954413220137007a695a544132207007a796954322713700007a6954413d216007a776954412719700007a7754412e27600866954413227017008669544132272077a695a58544132278008669544132270470086696654413227700007a54413d36276007a54413d32270470000866954413d276
  | 7, 0, 1 => 0x7a695b41322767a696354413227208007a695d5441322777a69635441322704800007a69542719136000086696041322767a69544c41322d2780082695441322d277007a694c4132270a700007a5432271304600007a6954412e276000082694132270a6007a695441322a20700007a7754403227600007a77544c32276007a69544132270c7
  | 7, 0, 2 => 0x7a6963544c32277007a69544c413d2770000826954413d2767a706963544132278007a6054413227047000086695441322060086695441322f277007a695432272413700007a7754413220600007a69594132276008582695441322777a69655a544132278007a6956544132277008d8669544132277007a775a544132277007a7769543227137
  | 7, 0, 3 => 0x695441322702600827069544132277007a695445413227700007a694127190a6007a545141322704700007a695441201b67a69544c41322b27800007a7054413224600007a69544139276008269544132272077a69544c4132270c800007a4132270a04600008a6954413227600826954413227047007a695441322019700866954413227217
  | 7, 0, 4 => 0x7a6954322d27137000082695441322067a695a544c413227800007a693227130a60082695a54413227700007a54413632276007a696554413227700007a69544c413d600007a54413d27046007a69413227240a7007a69544132201c7007a6954484132277007a77694132270a7007a69635441322070000867754413227600008269544c32276
  | 7, 0, 5 => 0x7a69543227130477a6965544c4132278007a77544c41322770000827754413227600007a69543d2713600007a69544c3222600007a69544932276000086695a4132276007a706954412719700007a695441271b6007a6954413d3627700007a5432271311600826954413227217007a6954412720197007a6954414032207007a69544c4132207
  | 7, 0, 6 => 0x7a695a54413227078007a6954413d32207007a7069543227137007a69635a41322770086695441322725700007a69544120196007a695a5441271977a69544c474132278008a8669544132277007a695a544c41327007a6941322d270a700007a54413220046007a6954322720137007a5441322713047007a5a54413227047008669544c4132277
  | 7, 0, 7 => 0x7a69543227211377a69545141322720800007a695432201360000866954412719600007a77544127196007a695a543227137007a69413227200a77a706960544132278007a694132270a0470000865441322704600898669544132277007a6954413d2d27700007a69413d270a67a696054413227208007a69544134322777a695441322724138
  | 7, 0, 8 => 0x7a6954512a276007a696054413220700007a69544134326007a6354413227047007a695441322707700007a7254412d27600007a7154413227600007a69574132276008a8269544132277007a775441322e27700866954413227247007a69544138322777a706954514132278008269544c413227700867769544132277007a70694132270a7
  | 7, 0, 9 => 0x7a54413227036000082544132270467a696354413227248007a69413227210a7007a696054412d277007a6954322713117007a695441322d207007a6954514132207007a795441322d2777a695a5441322d27800007a694132200a6008279695441322770000866954322713600007a77543227136007a695432271310700006954413227016
  | 7, 0, 10 => 0x7a6959544132277008c826954413227700007a695441352760082695441322724700007a774132270a600007a544341322760082776954413227700007a6954413d20600007d6954413227600007a6a544132276007a695a54413d277007a69544c4127197007a69544941322770000826954412719600008169544132276007a544c413227047
  | 7, 0, 11 => 0x7a69544127146007a69544c3227137000082695432271367a70695441322713800007c695441322767a695441322a27208007a695450413227700007e69544132276007a79695441271977a6954413227201387a695a5441322c27800007a695441292760086695441322d277007a69544132201b77a695441322713048007a775441322d277
  | 7, 0, 12 => 0x7a7754413d27600007a5441271904600007a54413227116
  | 8, 0, 0 => 0x7a69544c41322770082695441322767a69635441322777a6954413227197008669544132276007a775441322767a695441322a2777a69544132272177a7269544132277007a695441322067a69544132271377a695a5441322777a70695441322777a69544132272077a6954413227047007a6954413d276
  | 8, 0, 1 => 0x7a695441322d2777a6954514132277007a694132270a67a6960544132277007a695432271367a69544132272477a77695441322777a6954413d32277007a69544127196007a544132270467a79695441322777a69544132272277a6954414032277
  | 9, 0, 0 => 0x7a69544132276
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 28
  | 3 => 36
  | 4 => 44
  | 5 => 52
  | 6 => 60
  | 7 => 68
  | 8 => 60
  | 9 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1f07f1fe0e1000000000000000000000000000000000000000000000000000001f07f1c20fff00000000000000000000000000000000000000000000000000000300f03e0010000000000000000000000000000000000000000000000000000000fff001ffff000000000000000000000000000000000000000000000000000000f8f001f1ff000000000000000000000000000000000000000000000000000000000e3ff1ff0000000000000000000000000000000000000000000000000000000001fe0fff00000000000000000000000000000000000000000000000000000000003e01ff
  | 0, 1 => 0xe3f8fe3ff01f0000000000000000000000000000000000000000000000000000e3fffe3ffe100000000000000000000000000000000000000000000000000000e3f8fe3ff1ff0000000000000000000000000000000000000000000000000000e3f8fe3ff0100000000000000000000000000000000000000000000000000000e3f8fe03f1ff00000000000000000000000000000000000000000000000000001f07f1fe0fff00000000000000000000000000000000000000000000000000001f07f1fe0e1f00000000000000000000000000000000000000000000000000001f07f1fe0fff
  | 0, 2 => 0xffffffc3ffff0000000000000000000000000000000000000000000000000000ffffffc3fe100000000000000000000000000000000000000000000000000000ffffffc3ffff0000000000000000000000000000000000000000000000000000ff1f1fc23e000000000000000000000000000000000000000000000000000000e3f8fe3ff1ff0000000000000000000000000000000000000000000000000000e3000e3e01ef0000000000000000000000000000000000000000000000000000e3000e3e000000000000000000000000000000000000000000000000000000000000000001ef
  | 0, 3 => 0xfffffe01f0000000000000000000000000000000000000000000000000000000e0f8ee3df01000000000000000000000000000000000000000000000000000001ce7e1fdce1000000000000000000000000000000000000000000000000000001c0701c00e00000000000000000000000000000000000000000000000000000000e0e03dc0100000000000000000000000000000000000000000000000000000ffffffc3ffff0000000000000000000000000000000000000000000000000000ff1f1fc23e0f0000000000000000000000000000000000000000000000000000fffffffffe10
  | 0, 4 => 0x1ef0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e3f8fe3ff010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e00000000000000000000000000000000000000000000000000000fffffffffe10
  | 0, 5 => 0xe0e001c00000000000000000000000000000000000000000000000000000000000003c000000000000000000000000000000000000000000000000000000000000003c0000000000000000000000000000000000000000000000000000000000e00001c1e000000000000000000000000000000000000000000000000000000000000001e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff1f1fc23fef0000000000000000000000000000000000000000000000000000000001fe0fff
  | 0, 6 => 0x3c0000000000000000000000000000000000000000000000000000000000e0e03dc1f000000000000000000000000000000000000000000000000000000000000001ef0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0e03dc1f0000000000000000000000000000000000000000000000000000000e0e03c0000000000000000000000000000000000000000000000000000000000e0e001c000
  | 0, 7 => 0xe0e03dc1ff000000000000000000000000000000000000000000000000000000e0e001c1ef000000000000000000000000000000000000000000000000000000e0e001c1ef00000000000000000000000000000000000000000000000000000000003c0000000000000000000000000000000000000000000000000000000000e0e03dc1f000000000000000000000000000000000000000000000000000000000003c01ef
  | 0, 8 => 0x1c0001c0000000000000000000000000000000000000000000000000000000000000000001ef00000000000000000000000000000000000000000000000000001c0701c00fe000000000000000000000000000000000000000000000000000001f07f1fe0e1000000000000000000000000000000000000000000000000000001cfff1c1ffff00000000000000000000000000000000000000000000000000001c0701fe0fff00000000000000000000000000000000000000000000000000001c0701c00e0000000000000000000000000000000000000000000000000000001c0001c00000
  | 0, 9 => 0x1c0001fc01e0000000000000000000000000000000000000000000000000000000e0e03dc1f0000000000000000000000000000000000000000000000000000000e0e03dc1f000000000000000000000000000000000000000000000000000001c0701c00fef00000000000000000000000000000000000000000000000000001c0701c00e0000000000000000000000000000000000000000000000000000001c070000000000000000000000000000000000000000000000000000000000001c0701c00e0000000000000000000000000000000000000000000000000000001c0001c001ef
  | 0, 10 => 0xe0f80e01f0000000000000000000000000000000000000000000000000000000e0f80e01f1e00000000000000000000000000000000000000000000000000000e3f8fe3ff0100000000000000000000000000000000000000000000000000000e0f80e01f00000000000000000000000000000000000000000000000000000001c0701fc0fef00000000000000000000000000000000000000000000000000001c0701c00e0000000000000000000000000000000000000000000000000000001ce7e1fdcff000000000000000000000000000000000000000000000000000001c0701fc0e00
  | 0, 11 => 0xe0f8ee01f0000000000000000000000000000000000000000000000000000000e0f80e3df0000000000000000000000000000000000000000000000000000000e0f80e3df0000000000000000000000000000000000000000000000000000000e0000e3c01e00000000000000000000000000000000000000000000000000000e0f80e01f0000000000000000000000000000000000000000000000000000000e0f80e01f1ef0000000000000000000000000000000000000000000000000000e0f80e01f0000000000000000000000000000000000000000000000000000000e0000e000000
  | 0, 12 => 0xff000e0000000000000000000000000000000000000000000000000000000000ff000e0000000000000000000000000000000000000000000000000000000000fcff0fc1ffef0000000000000000000000000000000000000000000000000000fcff0fc1fe000000000000000000000000000000000000000000000000000000fcff0fc1fe000000000000000000000000000000000000000000000000000000e0f80e3df1ef0000000000000000000000000000000000000000000000000000e0f80e01f0000000000000000000000000000000000000000000000000000000e0f8ee3df1f0
  | 0, 13 => 0xff000ffe00000000000000000000000000000000000000000000000000000000ff000ffe00000000000000000000000000000000000000000000000000000000ff000fc000000000000000000000000000000000000000000000000000000000ff000e0001ef0000000000000000000000000000000000000000000000000000ff000e0000000000000000000000000000000000000000000000000000000000ff000ffe00000000000000000000000000000000000000000000000000000000ff000ffe00000000000000000000000000000000000000000000000000000000ff000fc00000
  | 0, 14 => 0xff070ffe0e000000000000000000000000000000000000000000000000000000ff070fc00e000000000000000000000000000000000000000000000000000000ff070fc00e000000000000000000000000000000000000000000000000000000ff070e0000000000000000000000000000000000000000000000000000000000ff070e0000000000000000000000000000000000000000000000000000000000ffe0efffc1f00000000000000000000000000000000000000000000000000000ff000ffe00000000000000000000000000000000000000000000000000000000ff000ffe01ef
  | 0, 15 => 0xfffff00000000000000000000000000000000000000000000000000000000000fffff00000000000000000000000000000000000000000000000000000000000fffff00000000000000000000000000000000000000000000000000000000000fffff00000000000000000000000000000000000000000000000000000000000fffff1c00e000000000000000000000000000000000000000000000000000000fffff00000000000000000000000000000000000000000000000000000000000fff80ffff0000000000000000000000000000000000000000000000000000000ff070fc00e00
  | 1, 0 => 0xfffffe0000000000000000000000000000000000000000000000000000000000fffffe01f0000000000000000000000000000000000000000000000000000000fffff1c00fef0000000000000000000000000000000000000000000000000000fffff1c00e000000000000000000000000000000000000000000000000000000fffff1c000000000000000000000000000000000000000000000000000000000fffff1c00e000000000000000000000000000000000000000000000000000000fffff1c000000000000000000000000000000000000000000000000000000000fffff0000000
  | 1, 1 => 0xfffffffff0000000000000000000000000000000000000000000000000000000fffffffe0e000000000000000000000000000000000000000000000000000000ffffffc1fe000000000000000000000000000000000000000000000000000000ffffffc1fe000000000000000000000000000000000000000000000000000000fffffe01f1ef0000000000000000000000000000000000000000000000000000fffffe01f000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa02c0a80410000000000000000000000000000000000000000000000000000005037042073d00000000000000000000000000000000000000000000000000000200802000000000000000000000000000000000000000000000000000000000007f7000ff7b000000000000000000000000000000000000000000000000000000283000514a00000000000000000000000000000000000000000000000000000000061750c60000000000000000000000000000000000000000000000000000000000ce06b50000000000000000000000000000000000000000000000000000000000060084
  | 0, 1 => 0x63889633100e000000000000000000000000000000000000000000000000000042d6c431ac10000000000000000000000000000000000000000000000000000042a8b431514a0000000000000000000000000000000000000000000000000000428084310000000000000000000000000000000000000000000000000000000021283202514e00000000000000000000000000000000000000000000000000000f03f0ee07bd00000000000000000000000000000000000000000000000000000f03d0ea061d00000000000000000000000000000000000000000000000000000a03f0a80739
  | 0, 2 => 0x907f7900ff7b000000000000000000000000000000000000000000000000000090564900ac100000000000000000000000000000000000000000000000000000903c3900794a0000000000000000000000000000000000000000000000000000901409002800000000000000000000000000000000000000000000000000000063a8b63751ce000000000000000000000000000000000000000000000000000063a8b63751ce000000000000000000000000000000000000000000000000000063808637008400000000000000000000000000000000000000000000000000002128320651ce
  | 0, 3 => 0xdad6cd31a8000000000000000000000000000000000000000000000000000000dad6cdb9ac100000000000000000000000000000000000000000000000000000dad6cdb9ac10000000000000000000000000000000000000000000000000000098564988ac1000000000000000000000000000000000000000000000000000004ac2c4b984100000000000000000000000000000000000000000000000000000b53d3b427b4f0000000000000000000000000000000000000000000000000000b51d1b423a0f0000000000000000000000000000000000000000000000000000d2948d312800
  | 0, 4 => 0x2529324653ef000000000000000000000000000000000000000000000000000025293240536b000000000000000000000000000000000000000000000000000025293200514a00000000000000000000000000000000000000000000000000002500024600840000000000000000000000000000000000000000000000000000468184710221000000000000000000000000000000000000000000000000000004010040022100000000000000000000000000000000000000000000000000000020200441e00000000000000000000000000000000000000000000000000000dad6cdb9ac10
  | 0, 5 => 0x4ae2e431c14000000000000000000000000000000000000000000000000000004ac2c4bd84b000000000000000000000000000000000000000000000000000004a8084bd0080000000000000000000000000000000000000000000000000000040e02415c1e000000000000000000000000000000000000000000000000000000862608cc5f000000000000000000000000000000000000000000000000000000842408884300000000000000000000000000000000000000000000000000000b53d3b467bef0000000000000000000000000000000000000000000000000000252932ce57ff
  | 0, 6 => 0x6fa9b631514a00000000000000000000000000000000000000000000000000006f8086ff008400000000000000000000000000000000000000000000000000004ee3e4fdc7f100000000000000000000000000000000000000000000000000002d6b72ced7ff00000000000000000000000000000000000000000000000000002d4342ce86b500000000000000000000000000000000000000000000000000004ae2e4bdc5f000000000000000000000000000000000000000000000000000004ae2e4bd85b000000000000000000000000000000000000000000000000000004ae2e4b9c570
  | 0, 7 => 0x94540940a800000000000000000000000000000000000000000000000000000090540900a80000000000000000000000000000000000000000000000000000006febf6ffd7ff00000000000000000000000000000000000000000000000000006febf6ffd7ff00000000000000000000000000000000000000000000000000006febf677d3ef00000000000000000000000000000000000000000000000000006fc3c6ff86b500000000000000000000000000000000000000000000000000006fe2e6ffc5f400000000000000000000000000000000000000000000000000006fa9b6ff53ef
  | 0, 8 => 0xbd000bce00840000000000000000000000000000000000000000000000000000b57d3b46fbef00000000000000000000000000000000000000000000000000009c7769cceff100000000000000000000000000000000000000000000000000009e57c9e8ae3100000000000000000000000000000000000000000000000000009c7f79c8ff7b00000000000000000000000000000000000000000000000000009c5749ceaeb500000000000000000000000000000000000000000000000000009c5749c8ae3100000000000000000000000000000000000000000000000000009c0009c80000
  | 0, 9 => 0xdea1adfd43e10000000000000000000000000000000000000000000000000000def6edfdedf00000000000000000000000000000000000000000000000000000daf6edbdedf00000000000000000000000000000000000000000000000000000bd7f7bceffff0000000000000000000000000000000000000000000000000000bd7f7bc8ff7b0000000000000000000000000000000000000000000000000000bd7f7b00f94a0000000000000000000000000000000000000000000000000000bd574bceaeb50000000000000000000000000000000000000000000000000000bd293bce53ef
  | 0, 10 => 0xf4fd0f51fa630000000000000000000000000000000000000000000000000000f0fc2f15f9e20000000000000000000000000000000000000000000000000000f2fc8f31f8420000000000000000000000000000000000000000000000000000f0fc0f11f8420000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffffff9ff7b0000000000000000000000000000000000000000000000000000def7edfdeff10000000000000000000000000000000000000000000000000000ded7cdfdaeb1
  | 0, 11 => 0xfafeefb9fd720000000000000000000000000000000000000000000000000000fafecfbdfcf20000000000000000000000000000000000000000000000000000fafc8fbdf8c20000000000000000000000000000000000000000000000000000faa8afbd51e20000000000000000000000000000000000000000000000000000f8fe4f99fc720000000000000000000000000000000000000000000000000000f5fd3f57fbef0000000000000000000000000000000000000000000000000000f5fc0f57f8c60000000000000000000000000000000000000000000000000000f5800f570084
  | 0, 12 => 0xff808f7700840000000000000000000000000000000000000000000000000000ff808f3100000000000000000000000000000000000000000000000000000000fdff7fdfffff0000000000000000000000000000000000000000000000000000fdff4fdffef70000000000000000000000000000000000000000000000000000fcff4fd9fe730000000000000000000000000000000000000000000000000000fffdbffffbef0000000000000000000000000000000000000000000000000000fdff4fdffef70000000000000000000000000000000000000000000000000000fafeefbdfdf2
  | 0, 13 => 0xffa9bfff53ef0000000000000000000000000000000000000000000000000000ffa9bfff51ce0000000000000000000000000000000000000000000000000000ffa9bff9536b0000000000000000000000000000000000000000000000000000ffa9bf7753ef0000000000000000000000000000000000000000000000000000ffa9bf31514a0000000000000000000000000000000000000000000000000000ff818fff02a50000000000000000000000000000000000000000000000000000ff808fff00840000000000000000000000000000000000000000000000000000ff808ff90000
  | 0, 14 => 0xffd7cfffaeb50000000000000000000000000000000000000000000000000000ffd7cfffaeb50000000000000000000000000000000000000000000000000000ffd7cff9ae310000000000000000000000000000000000000000000000000000ffd7cf77aaa50000000000000000000000000000000000000000000000000000ffd7cf31a8000000000000000000000000000000000000000000000000000000ffe2efffc5f40000000000000000000000000000000000000000000000000000ffc2cfff84b40000000000000000000000000000000000000000000000000000ffa9bfff53ef
  | 0, 15 => 0xfffff2ee87bd0000000000000000000000000000000000000000000000000000fffff0a885380000000000000000000000000000000000000000000000000000fffff266018c0000000000000000000000000000000000000000000000000000fffff06003290000000000000000000000000000000000000000000000000000fffff9a8ad180000000000000000000000000000000000000000000000000000fffff02001080000000000000000000000000000000000000000000000000000fffc8ffff8c60000000000000000000000000000000000000000000000000000fffffff9ff7b
  | 1, 0 => 0xffffff77018c0000000000000000000000000000000000000000000000000000ffffff31f94a0000000000000000000000000000000000000000000000000000fffffbeeffff0000000000000000000000000000000000000000000000000000fffffbeeafbd0000000000000000000000000000000000000000000000000000fffffbee018c0000000000000000000000000000000000000000000000000000fffff9e8af390000000000000000000000000000000000000000000000000000fffff9e801080000000000000000000000000000000000000000000000000000fffff960a908
  | 1, 1 => 0xfffffffff9ce0000000000000000000000000000000000000000000000000000ffffffffafbd0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffffff9ff7b0000000000000000000000000000000000000000000000000000ffffff77fbef0000000000000000000000000000000000000000000000000000ffffff77f9ce
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 142 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 142 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 142 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 142 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 3 => 6
  | 4 => 71
  | 5 => 619
  | 6 => 2503
  | 7 => 1201
  | 8 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xeb61dcb8dc44c7babae83022983e7d905608a60f3d287cb3
  | 4, 0 => 0xdde245f3db4a3d63dace2ab0d747958ed5972591cb0e2eedc9ae77cbc7b7b11ec454972cc1aaf337bfb502e0bf69eb85bdd57161bac9452eb6285577b1fb4376a3abab779e42a4a79dd647ab9cd0795b9aa103908dad5c36879f76d886f1b7c8863928e884f8ce5984f0daf982a252387c77af7e7711ff056a117a1b6972060865fd79c06390e63e5bc1e21c5b12549a59783ce655c2cf7a54aeb08d549dc7025324f7ab4d6b09b44c1665734a70dc714a1968ea44c8440e4199d3ad36a1b98e33f8bbfc2ed8e4b42eaf8e0a2c75bc4a279fa4701a71855b19a758b614c00f01149ae07f13f676ae0ffab4580bd46e2e09b50f79094bb49f05b9760803300b6a
  | 4, 1 => 0xfccd0db9fa95f4c9f5b7b12cf508693df45465ace206a30ae15381bb
  | 5, 0 => 0x1b7710261af254461acafc521a085695198327091932068f190bdb8e183fa53717cc6e1b178c2766171222bd1704454a16647a3d160c22861595c9df151f9d8b13a1891312ef21be12d79d3612b63616120feeaa11f4dd9811b01acc114cb765105bec8e1040c29b100592d10fef0d4c0f829e5e0ec9da310e73836c0b693ace0b3189830b1f86600b1f7fa90b196ba30aeb2c900a871ee00a51368708b1c47308adc81f08ac99d0088563d608496c6d083deb5007bf630c07911fda06eda9e106dbd0ad0661a97f0621f1d6052fa14604ef63d604664a8a02f0724f02de6f2a02976239023290a301d0f80e016bb57e015c793601388cea00e3363100993e4c
  | 5, 1 => 0x32ceb04b32967aeb3293992c3284b8663275ed2f3259562c31aae0eb318e8e3a315db9bb30669ed12fec0b482fd4040c2fbc97762ee5b6912ebb61c42e8a52b82e726d222e0d458c2e00a7792de041542d9b40532d2659312c6618f82bca7be02bba903e2ba3460b2b7ed51f2b6ed6c12ac498772ac299d12a8ce5af2a1306ae295911aa294f345c291be001279ee76027118a4026cd5740268c546a25afaff12587590523ba725123829413234d05bc230a381322e81c832258be2f21ff689b21ce81f72188faba2122450720e0173420c0447720408e9f200769371fda93d31f942c271f40ebb91db79d801d4fc3c31d0ba2a41cd9c0c21c4866031bafa05e
  | 5, 2 => 0x4eef42b84d9d00f34d962ec44d60c0384d0211904cc2bc9b4c97c15f4c4177114c3488bf4bdc50544bd13bc84b953a214b05be714ac4b4ff4a7eb0034a59818149e282cf49326864486588bf483be6ab4754840e473c769a471c3b6c463d1733453c3c5c44cc989344c4a64f44a65fd3444b137843b3fe6c43b125e7433e11064237843941f10ceb40bd3699405efd863fb309ef3eeed60b3ecc08983e9010eb3e404a5f3d7b1e3a3d4583063d2d284a3d1d039d3c8dd9ac3c02a0e13aaaa6803a70152039e786d039c3d17239bc197a3969c2be394a7cf4385b5d42380b058f379c2fd236d90aa0366a29d235eeead83528e20634c9e94434153ffa33040135
  | 5, 3 => 0x6c9c56166c8c203a6c8913746c71afae6bec29416baf4b8c6b73bf316b54e19b6a3c8bb96a1def1369b75cfe69904ec9694dd75369169fbe68f4465d685ab458680340d167d016fb674d691765f7f92665d5f83f64650fe36377836d62e7eeda62c869f062b21bf56299ad70624ece16613f57415fd370605f83ab945f31cd4e5ef99d995ef44a365e6298cc5e529a3a5e1025ee5dfa6b9f5d3edab75d3e5eaa5c633ec55c132dfc5becf3ba5b54299b5a910f105a2cc3785a14b60459ccc4ac570248ea565196d7562d855856141b5a54b9933a53f14a5953adc048533f93f752884a7d5231488251f2e351519b213d51525a07510129e15083b2f54f2dd7e6
  | 5, 4 => 0x844db11f83f29ca082e81a8082707825821af87c820d4afb8146c4c8810d6b7f80dabcd27ecf471f7eae36b57e62b4a97e2cf12b7df0b0397d80b43b7caaa36a7bf6842c7bc5433f7b97a5ea7b39569f7b1f50537b1de27e7ad3207b7a86e5107a7d38807a6e9843792aa02978ed702f77e0daa477642b52776214cd774452e676b812ad76b1b11a768623e8764d3db575bbf3697484b9a7746f99947464c68a74289a00740795d37338c21272e4cf6572be95237298887472338af37212583371b4ca2b7176b09b708ce1ca706f54cc702bc4796fea4c426fe762bb6f5b54346f46521b6e8d0c2b6dd97cd36dd1ddec6d4a672c6d0b04896d07d65f6cd58f86
  | 5, 5 => 0xa2e2a640a2dab2e0a2663263a190d48da135b15da120db97a01dbf5ba01cee4a9fe3b4da9f865f739f734be49f13b1cb9eed462e9e8805839e4369769dde89e59dd647ab9d4395c79cc5ce959bfd25b69aeb9ab098922a99986eafab9846712796ee98d996d84c2995f6c76f95e4142b9555b2bf94d368f494cf941793c09fc892f9fd159291f03a91de532b91477833914463e490fc1f5390e517b3907f4ba08fa1088c8f5d59028f5a5aeb8f06c68f8ec9dfb48e1c1f488de692598ddfcf228dd86dd48d4008d78d205ed08be2c2cf8b90fae38a9f065f8a5c6804898aca24883114288818ff728686f2bb85b91b6d85aed44784f1981a84a0f884845de955
  | 5, 6 => 0xbc8a8079bc2199d6bab5c79dba7370f1ba68d3b3ba2f885aba06b2eab9fd3847b9659da8b8cdd9c1b88adb77b8466301b80cd5a1b574c2ceb554a9bfb3df6f02b241586ab1ec4cb0b1b39816b1a25981b1626603b0e12e06b06279bbb04e2ec3b0416f98b03186e9af8085e6aea0eec1ae33822cae1b1240adf020d7adae17caada1614cad4ac9ebacd0a007aca72315ac7b1991ac6f53a9ac1febadac11ca64abc58a2eab51f953aac0a361aa3edb8ea930f9eba7df559ba799383ba7564004a747bb54a6db5148a6b9e07fa683c8d2a5f642fba5f30feda5cf54f3a5894ebfa4dc3890a4d77105a46d20cea45fd927a4472464a3b9a7fda345a021a30094b5
  | 5, 7 => 0xd3ca8f6fd303e9bcd2da9312d2ca5f25d2baaaa8d2a26677d1f17fd7d1bd3c37d1b7e16cd1592998d0ebb755d0e3a414cf6ec789cf350696cea418fbce89994acd75bc24cc820fb7cbedd2decb8dcfebc9d5527bc94bcd9cc89d7b8fc878afbac862bf95c816f2dbc7f1dfaac783dfbac5d03946c5bc8c70c5976097c55ff0b9c50996fcc49eaffdc473b875c450d1f8c413d94bc3fc8947c3c6aa64c2af1756c27a43c8c25d714fc1bf8710c1b4ae9cc1adacefc195835ec1894dd3c145d505c0c77a13c0a6f1cdc096a91fc060a091bfc6bf12bf9cb886bf49ac59bf422f07bf2a2193bf1a8222be9c8a63bd599473bd58faeebd556a3bbd368556bc8c3fa6
  | 5, 8 => 0xf0192083ef9d80a0ef447508ef178177ee77b9c0ee551485edfec2dfedc88735ed78d8feed622e38ed27172eecbf0af2ec93350fec8cd062ec54ee17ec1b0274ebe8b261eb8fcdecea0fada0e99782fce9878779e8facd21e8f806d4e8e30755e8ad481ae86134e2e7f1e914e7984fb2e72b8cd8e6e2b16ce6daed5de6d595a4e6aee516e59a944ae5782921e48a8acee4811541e477f237e423f341e36094f1e23e6f13e2295a12e226bfbbe0d3a059e0cabbfce0068c5adf94cb1ede7c3f2cde4e7524de1d0a8cdd9edac7dd856feddbff4600db242495d98ff63bd974017fd84d931dd7fd01e4d7fb8f7bd774c8d9d6c98e7ed5f2619cd566695bd5278077
  | 5, 9 => 0xfffdd255ffbf66d1fe99558ffe00912efded189ffdcb4bd5fda51193fd3d543ffcf8d4a3fccfe7aafc588839fc3b2783fbaa1e59fb942f0afada8282fa46fc06f9f044a0f9afccaef973b35ef8b80297f8a592d7f7c30a32f7a31d20f6f51116f6eddd48f5dcf619f5c2e25bf5316d75f50d1478f4a0da50f46fda19f42af2cef3f5cbfef39bdeebf380fd78f3498f0ef2cf159cf2b2f42df1733894f0b9267cf0b8065cf0a87decf0630d12
  | 6, 0 => 0x6956239068582340677b932063d77d2063a013b062f60380626d8910621f9fe061909390612365d05fcb68405d8d5fa05cff7de05c6c8a205c54fb805bda34a05b78e4a059886570567fa510560fcea0544cdf60518d5c504f3a79804e70ca904ddb57304cc89530498bcfd04741334045c05c00441dcb70438fa7d0437d0d703ed92a803d6e65503c61cd003b6a790036321e0034e7221032dcf4702fbbdeb02f5fddb02f2e5b202f2cd0102f0724f02ef67e502d338cd02c256eb02b6e61802a2564e02976239027b432e026f67e9026aed280261ca1e025c416e01eb76ea01afdb03018511c7016a2dec0166af5f007d1f41006fe7a2002514380014ac10
  | 6, 1 => 0xbaab2fc0b9e8c080b902c6d0b7340060b619aaf0b4c061f0b49b0210b1f7fa90b19a1d30b198ec00af203cc0af1588d0ad79ab60a9410810a83948a0a8353450a6fa3900a6c80af0a42aebf0a06af5309c80e5009c7067a09bdaa1609a59ca209937df40991e7a509917c47097f4255097b206e0979a5d3096007a60954eda1094b9571094b711c09426d5e0930a69e09309006092f65e909109c0508fbb0f208f88e9108a584ed0892763f087422cf083182e1082f241e0828fed7082691ea082470f7080ba27907f6ad0207e0fb83078c515207780a8f075f54fb074bbea7071421fb070b6e270709560f06e2e06806d79cfb06bb320006b6b95906a40df3
  | 6, 2 => 0x10d2e4f210c5295710bfb41810bb35d610ae369910987933108dfb0010795ddf106d6529105d174e102a73eb1005d7ca0ff482f60fe6c67b0fd1d4910fa62cf90f99a4cc0f8fbf640f634f260f573c4f0f32ce300f32a2810f28c78c0f0151b40ee8d64b0edabba70ed4c1050ebe310e0ebcc9260ebbdfe60ea1de430e5d667f0e50d3070e4ce4f90e499dbe0defd7f70def61370ded94520db766cd0d9a67fd0d7fc1df0d78dc5b0d7587300d60e47c0d48d7080d4750620d45ace30d2168a50d1e370b0d17b2ad0d1077030cd408630cd020e50cc5da7e0cbbf41b0c7d955a0c7772010c76b2fc0c50292d0c4feadd0c3de4c00c289b580c23ba7d0bc5cbb0
  | 6, 3 => 0x1722689617155627170706f5170095b516ed244d167ebc1d166b912e165e8ffb1637db9c163374cb16202697160e528215ead3ea15cc3d4a15c683ec15bcd8b815b2a53715a39f84159b56a6158cf5071544d8471533b7fd1511f02a15095eec14c596e1148feb9a1466eac3145be6f11430b4c61419704e13a474e1138eec7e138aa421135185f9132809e313277c4413277ab812ed65f812ebea9a12ded9d712d1616712c4639112a7ef4f12a6ab2412a5b21f12a15cce129f8b19129b1125128e86e2125842a712489037122ebf771204e72a11fe555911f0541311b3f3e411a747891176c85e1158fb6a112e0729112082bb10fecef410faeb3210ee709e
  | 6, 4 => 0x1c9308ff1c6ef0421c2e05161c166f5f1c15aea41c152d3e1c1503291c0e6cb21c09c7461ba5c5371b171d281b0c122d1b0644b21aed17821acafc521ac426e21a8dde0a1a8c40601a3c6d051a3a96351a28899f1a181d6d1a1563af1a0fd8341a0ba3591a03450119f1274919e6935f19df8ffe19dee4d419c5f3be19b9c86819b2ab3b19aa60081993f64019870eec1981218219728323196926bf195b02621944a5f3190e7d63190d0e041909091618da7e6718ce2c7618c367c318bc18ae18afbeaf18a80085185ae1601850c2901843d43e183a8b8e183516f71805060f17fa190117f275bf17ed39d917ec8ed51788e3251766891f175f7dac172af90d
  | 6, 5 => 0x234e4b94233bab0922f3eb8822d93bbd22cfb36122ae49fd22a61a21228741b9228313a0227d2b9e22502271224cd1a2224308e32240b602223cd0d72222d26422138d7a21eb302921e3ed0d21d6d25821a0749d2188faba2171d8012133aa1221220d992117075420f7b48820dc7ec920b871ce2027e3301ff147e71fc882a41fc3edc11fbbfbe81fbacff51f58176b1f46511d1f3c87371f0d383f1f00c5871ea65d111ea4c5a41e9ba01f1e552ad01e4ab73e1e3a7d7b1e33ca591dfc4fb01df055e11de527be1ddc248b1dd9276e1dd645d51dd17f9f1daf7aff1da93eb81d7722761d3fbb751d2e1bf21d0839f91cfddd5e1cda810e1cbc51791ca1c872
  | 6, 6 => 0x295312b5294551f0293e105d29095e472908249e29067f0b29007e6628e0b01128d427a828c771b428c3c87b28bcf1aa28b2e1ea28997e9b2893df722892791e27e4956727bf8f0327a2b1ad279df268277bf7442718f8a727025a7926f670d726f49a4e26c65b7f26b8bfe526a98a20269d0485269455312691dff62690439a26822a1b266a576826602460265babae264e3279263344542613f6fd25cbfa5225b8e1ae25b515bc2579079a25548afa254da576253870872501a26124f4abb424f054f024d6b1d02491e4b624868b092465f4e22461748c242a74e0240171f623ef534823e82f8423daeaff23cb3c4423c6de8523c4c63823a8da94237b121b
  | 6, 7 => 0x3092a0e2308487ca2fe2e0532fbca8982f52df4e2f52be822f3679eb2f1482242efe40192ef39fb92ee197fb2ed0ead62ec2c0172eb8b4e82ea15e5e2ea07b222e9f17e82e93b2902e796cff2e76fb5e2e717f782e3359162e143c642de5fa242ddc86752db649c72d97bb0f2d851e242d7eac952d5cd03e2d598c312d44c2ca2d3e290c2d2059702ce25d032cd9989b2cac7e4a2c7756c52c6618f82c5d5b532c5943b72c20cee52c0466192bf5fe322bf3edcf2be0c9432bd981bf2b94eb122b93415e2b862f342b40051f2ac498772a8854e22a7d9d152a6f218f2a5553532a1fbbbc29f1b85829e4207529d53e9629c9501129c4b9f829c2baac29676491
  | 6, 8 => 0x381516bf37f131a537c7183d37c08b4037bb71f8375c328c37460a903715cd5436db17c736936f68367fe06b363bc15f35fdbf9935c6467c35a62ada358ad93f358038233578c84e3572de9c355ab1d03544324d353e516b353cf1b33535d36d3528e2063505ba5e34f6108234b61f79346c0f7e343d615f3424537933f8b6f933f5fa6d33b9b7a933b0f4e3338a1e19337fa1c63331c9d2332b6cf033132c233304013532e0ac8132d838b332caf5f432c2068732a70117328aa66a326b44773268995b3234461932176507320f02f831ef11e031cae27131bdaf9d315acc6d314ce6a1312ec516311a968e30fcc69730f28d1230f1c3a630ec4ec230b6d8d5
  | 6, 9 => 0x3e7774b13e6d7a013e5dbb7f3e54466a3e51fe3b3e26d9273db145ca3d9991003d74b8883d32797a3d2ac3a03d2a59a03d287a803d0e653e3d084ce73d0577723d0508da3cd54ec73cd4cbae3cc98e253c7eb0e93c57fac93c5090503c2e28d93be89f973bafe2c23ba453603b889faf3b7cf6613b2c35b33b1c0a203b11ed543af3c39b3ac149d03a9e53f63a87e35f3a810fb93a75cc833a7015203a2919be3a24eb8c3a1a9e3839f45ca439bc08b239955ad53977cb6c3944bdf939424cbb393738c13929bb1a3928b26a3922fce739213f1d38fe1c8a38c17d2738b3a14738ab9cc1389e3ae43895e6533870fc4e38549b453839e430382293d1381ada52
  | 6, 10 => 0x4571c325456cd12f45361a9f453591d24505400644f7874544efaef644eecb5944e3171544ad8b4f448b584244629d154400e17d43dfd57c43d0d33c43a3a239439cf8a64371d2af435ff13d433b59b6433585924328f2a3431ee6844314ce3a42e23c0142d071d142c3c8b242a5c751429fbbee4270b87541df900c41d3439141bf15a941b8e9904197cdb14191a713417ae7e74170bc264134187f4103154f40f40ffa40dc028640c6133740c03b1f40a843404090fe934084cc3740429616403e738d4027cfa63fcfecc43faa646c3f8a32283f4ed7c93f4469d73f313b653f2cdcc13f23db193efe3b2b3ef57a873ee60e733e8c6d673e86a84a3e845f2a
  | 6, 11 => 0x4bc90bda4bafb81c4bac0adf4ba69ee04ba07d3a4b9779ef4b85183a4b7eba714b7d2cad4b766c804b6be3774b5da2624b53d6034ac95c654ab25ae44a6281b74a5fc07f4a4cd7ba4a2148034a19e0d649ed531c49e1b22349b453c7499b5245498b1467495faea7494735504911807a490de2b048ea497248b14f3c48948327487b23f148789b27486412c448619c924861424c4859eb6048376ef048335e004813697147a969a647972179478b6134478594614774d29a47730c86474faf68471d5bec4705b7e84702dc3b46f506fc46f4d906463c9e97462ee210462101e545e42abb45b576e545a94df5459bebe6459a7aba458feefb458a565145761e3b
  | 6, 12 => 0x521c231652162d2851dc257d51858ff25171a2a851451f35512bb5fe511553f85115050e50f8b25950eb246750c6eb7b50c6d60e50bdb0b650b0fb6050b00b3f50903fbe50871a39504410155011dd494f94b8d24f87fa2d4f5a6fd74f25ad804f23a3794eef42b84edf7aca4edd410e4ed160d14ec87d024eb804f24ea46b0e4e94fe3a4e93dc6e4e8393474e8225634e635b894e5e7bec4e304d304e197f304e142ea64df656554df500aa4ddfac4c4da66f5d4d7b509a4d71b8604d37cc034d28a2c64d0e5c5e4d0d61ac4cf1becc4ce69ba94ce6620e4cdc74604cd640494cc7c8214cba213e4cb8f4624ca53e9f4c6613b24c2a04e94c272b804bf71d73
  | 6, 13 => 0x587fcf4b587bbdb4586da4355867f084582310d457f82ab457a4463f57820063575fcb0d57362f88573206db57316161570000b756ed1c7b56dbcf0a56b59cc556b13491569515865688f48c56713ef956572be556245e8a56003eb9559679ce557784d6556960a4555df3b9553dfa35552427a05522f61055060b4854d8e59054bb116254853bb4547d82545477e0bf54768c985469c3a65462abd0545e03ba545907f8544d5c36542e82fd542a9fec54214e0b53fbbe5e539c32de5396465d5390f7b8538beeb7537036055361368e5360bdce531c309252fd234e52e7ddef52e32ea252e1023b52b8d9aa529e82285281bc6d5270f6e45270e9b852277d2d
  | 6, 14 => 0x5f5bf45d5f48864b5f16df6a5f0b51575eda81035e656a0e5e64bd3a5e4f04e65e48d56d5df3c6e45df298bb5ddf67e95dc4fbd95da496675d93bf535d750e685d73bb595d42d3d55d3edab75d2b7f395d1285205d03b9ec5cff8ca15cb5e07f5c8bf8425c8727fb5c8580145c37daa95bd6d2185b659f7c5b44afe85b40b6ca5b37018e5b343e7e5b2f5aed5b1ef03a5b1760205b10f1c15b0742dd5af814a75ae799a65aaa28805aa86bc45a910f105a8b69f85a64f0cb5a47b8765a248a1b59e4d22059d0bcda598f6cca598895645943b165593e24fa592f854e5921960d591f80e65918aad958edd49358e0146858c94f5558a76e4c58988a3b5895043a
  | 6, 15 => 0x65db712965af630c659a5792657b38786564da556551e045654f43636541f6776539ae46650c780065079f2e64818a93647d1d57647309a4645d37e66456be916437af456430b85d641e36046415b43d63cbe68e63ac53e56397fc7263800a706354dce7634d4b7d63464687633e4e9d631b9b4d6313876862f6f5d962e981ad62b6707a62a89ff762a0e51562935a986288f091625ac58762387252622643676213d29d61f7222a61b0ce8d61a0a914619afdce61891ce26175c9e861734d6061670f9161597ca76158bd67611deee96118a71460df19d360dd8b7660a42f02608f0109604d6f1b601a8869600fe9165fd3f5195f91e3405f7332555f6bdcae
  | 6, 16 => 0x6c0b2e346c08ef766bf5cd7b6be760056bc738476ba8875c6b98f7886b86d8da6b7a5d706b504f2a6b4376226b2aa9616b22cfba6b0e77016aefe1a56aed43bc6acc82b86a6d725d6a6ad72f6a55e1356a5413406a3c8bb96a3213056a08220869e7917869be6e3d69bb13af699447e76993e63769904ec968e9a1a368bee2ec68ae8ce6689806866897507568939ee068377a74682cfc41681a00b06808476567fda5b667e9fe8b67dbe1ff67d44f0c67cc5ab667c9752c67c088236799ca886799124b6795492f6794428467729a9d676bb23d6734a07f671180f466c925b066a1c10c6688a4b3665c40e9664a2e4d65ff6a2e65fdbe0a65ecef6c65e93dc0
  | 6, 17 => 0x73722950733f29b9730ae2ca7304240872fd269c72dc8f7572a5fc7c72942ec7728550887273e6997261ed2371fe564e71ee52ba71d9977671d4c35871c6dce271ad6efa7190510671853a97716d676771631f6771296bde711a767a70c29dae70ac0f4570722264706fd944703171d9702759d96fac034d6fa28b5f6f742fc46f658ee36f07c7836f062a7c6ef0f18c6ee13b6a6edbcb486e9f61156e991aae6e74d7686e6dbd796e464c076e2b15666e1721966e02eec26dff1bfb6deecba36d6172a36d57c1b96d4f0de56d4c1e466d4935986d419a0f6d40eb2e6d2eb8f96d17afcd6cee2f236cacc3ea6c76c0d66c7449096c4919c46c453e1d6c24c4ee
  | 6, 18 => 0x7a403fb57a18590079f474e879c3821679b4a839799febcd7976ef16793e01827922799578f708f978ed702f78ba6f2e789ffcfc787c20127877a19e786b20207843832f7838a9c277d62f1f77cd771577cbd18277c708b577c57d5977ba681c7794c80f7791cd22777fc344775957287720d11377075dda76dcc51876b8026476b13fc4769905697683bf9376795c03765a45a9764e172f763c00f47628d29f75c905bf75766dee755f44847526b5217500485474ff7fa474f8aee274cc570674b31bd774ab750f748aa99a74837475747a456a746d807974653a0474529e8e743b6ebe7419a07b740ca3c47404923d73de7fd073c434f573ab9b33739d6ef2
  | 6, 19 => 0x83114e2f830e87b682f798d582e711de82ba668282771924826f8f238261ddd882572dd2824ee7ca8209a612819c26e68192eb99818fdcca815abce68105c12f80dabcd280d1c6c180b8c97c80b1852280a3cb7480a1645e808d6ce08086da8d80463c818035e0d97fe457a97fcf8a267f64161b7f110a0a7ef9d6787ef1f6427eef988d7ed1dc287eb7f9e87eb3423b7e97d8617e7062897e6b005c7e518dcc7e0f27f87de5e2f37d77ddab7d68a6c77d5416fd7d4f5f387d1360dc7cfb179c7cfb163b7c9266867bfd110c7bdb22907bcdb6a37bba2dba7b9fcde17b79ec407afac6a87ac9b8907ac3e1087a5c81167a5ac6337a51abd97a4f8cde7a4d16ac
  | 6, 20 => 0x8a78343c8a76d6d98a7313b78a6e20898a59bbc18a475fed8a28d8968a24d52f8a15c06189ea5d7e899f1155891cdb7b89148cd388ac191588a4e8f2880dbdb587f2185f87e5a18a87d4677187bf553887ba31dd8781f3e88781e194874efb6d874104398719d8bd87198e61870d917686fb6c7686de1e4486d57b2c86bfcae3864f2f8686448212862d2fb386283188860fc65285eb68b785cfadff85b9eee285a908c18577d885856e0b6d854cb0a885475d7585437c808520278985199a22850b95fe850a7cd584ec78e884e9fccf8498ca8e84738b7f845c63d2845637f2840206a983ee054e83bfd02683bf71ac83bbb99883aef0c68339f19c8328c4a2
  | 6, 21 => 0x8ff96af68fd357068fcffd1f8fa1f62d8f8b65ae8f86862d8f7f396d8f6088828f381db08f295bc48f1d5d518f17c7668f02524a8ecef1528eb931e08eb3ee738ead3fb68e9b92298e76b9b18e60d4608e228ca68e05cf9c8dfa8a278dd424298dc5786f8da5d4788d9aff0d8d9154b78d8a9b6f8d452c1b8d3f6ff78d302a028d2c30e48d227ba88d1f39648cbdcd4b8cb24ca88c899ec68c89107e8c76e4128c6c29718c5fd6378c491a168c4371148c3332908c1004358be212a78bcc7cdd8bc354ba8bc2f73f8bbc36f48b792e568b5cd5cd8b49d0598b34a47b8b3227778b2f2b7f8b1b39fd8b19b7c88b04dcb88afb28808af6f49c8af4dc708a862dfd
  | 6, 22 => 0x96f3194896eae86c96bb290b965b0485962fdc8c9608812995c62ad995b99e2f958ca145956f25f9956cd1a7952537b994ff018294f20c5594ec4b0594e3528c94e2b7a694b2eb3894b0dbf194a1ea94949410e394901383947cfc899475b1e394669d52945fbc139444258b9400e2b093db5acd93a6cc55937496fc936d5d87935d9867934f2dc49325fcc19315a0d192f3e4889295b592929280409281b4d39274a528925c5ae1922ad2949221dfc79202320891d7069f919509529180cfe5917102769155cba0912e86b9912299f99112ca9d9108383590f25fd990d0378190a5a7e6908d554b9081cf049073234a905e36f490503754903d90e99037a29e
  | 6, 23 => 0x9c1c128c9c1719c19c029e899b9499419b837b049b5bb1f19b52b2589b10d3f09af3a5179ae478519ac04df89abd02799abbbe959a91b62d9a79e24f9a759f419a5e5fd59a56ee569a3db8bf9a23b0e59a1cefb89a158b9b99fe4fdc99e91fd099af1b26998bcfd199885ab3995790b7994ec0629938637599357d919929f73199232e869909283a98ef4da498c58d0f98b61d5698a4197098a21690987fdaf7987b7460986f0e639867106798427eae9839f57d98361428980fa25b97f4810397eea95497d861f897cd224897bb039a97ba2eaa97a689f0979e2e229773f442976de83c9754ba5197356364972d7091972b1cb8971f7fbf97099188970464ce
  | 6, 24 => 0xa3e9d068a3dcda9ea3d38329a3bb3777a398ac2ea3907eeea380afdda37bcb20a369c598a3593a05a345a021a3351181a2e072faa2d0f07ca2ae2ccaa28e7069a26df006a2515c25a23e3149a20f8e61a1e53f60a1b60c82a1af46aea1ad3066a19522f2a1745b98a172742aa15fa9dea15dc5e5a0f92c9ea0f1a496a0bf0ec6a0ba8c4fa0af3d64a09a887ca060d4e7a037fc62a0264b92a0153735a010042b9f67cab99f643e339f5ea7a59f4d72d69f469a319ecf60d39ec7c8b79eaa44479e5fc3239e5cb9a39df6a84e9da9f2ea9da9a9399d9b72049d2ef03c9d0ad2639cd493139cc380299cb91f069c7675b69c6395789c638aca9c5651499c4c8c90
  | 6, 25 => 0xaa631bb8aa4ba25eaa4544bbaa32de0caa2e3a96aa2423dcaa1ed5f7aa0f9412a9e741f7a9cc9ab6a9a9cc85a9907e58a9835e0da974f4a6a96b3d5ea944d142a8e6f272a8a72972a88fbb28a84315e6a83da742a82eb297a82e2574a8277b0ea8037771a7ef6af0a7ed6f8ea7e07051a7b5d4dca77db8c7a754e387a7540288a7381182a731eb4ca7250e10a6d71b65a6afa58da6ae75daa6768364a64b82cca640abbda61aec0fa6070061a5c55066a59432e8a591412da5904268a5536046a50738fda505548da504f31da50155e6a50069c4a4cf8320a48c58c8a48c460aa4723cffa470caa2a46a78e5a45070c3a44d673da443bed1a4234630a406231d
  | 6, 26 => 0xafedb434afd1c83bafc82b12afa29f8baf85cf8daf7fb897af6f0579af5fffc6af470c66af451055af31501aaf2498e4af163198af11b012aeea6f27aee9412baec5bf2eaebb9167aead7523aea9f176aea90596ae7a07f8ae4f3d3cae288fb8adf62d26ade3b525adcd0e94adbef010ad9e7681ad87aba0ad7c2950ad6cb7a6ad5e09e2ad444677ad26a34dad1760b6ad1082d8acf09e76acd1bfacacd1ac99ac5efcdbac598a13ac47fb30ac3bcc57ac260d39ac18eea6ac14a2e9ac05f72fabe68b3cabdbea2eabd33beeabd06a40abc9a709abc121e9abb8bae8ab7b52adab79d2ccab738d99ab287f60aaf860f8aadb85f3aad24ca0aa994c0aaa8ff4fa
  | 6, 27 => 0xb6c745b3b6a894c8b68a3fb6b668f405b651061fb650d6b6b63f71f7b63ea31cb62f407eb61ecb8fb6142983b5aa49adb545ff79b526d93db4f4f1c8b4d870c0b4ccb0dbb4b70f84b4b385deb4a95c2eb4a6978cb4783648b457cd60b43d5ea9b3f37ff8b3bef058b3b96c7cb390f841b35aefa8b328f816b3124904b2f698f4b2bd40dbb2b96bfeb2aa4fc4b29e475cb28bb2aab2831dfdb2703a2fb25e1b81b259a973b2395506b21631a8b2110892b204e9ffb1faf50fb1f1e989b1aa77afb183e441b165fce9b0e8eb41b0e7594fb0e73dafb0e12fb9b0e0351cb0caea23b0bfc7d7b0ab9910b0721642b064e7c1b0443e12b03b1c5fb012768daff5a17b
  | 6, 28 => 0xbc886154bc77fd23bc6aaa3fbc29ef1dbc1fcf15bc08914dbbf0f846bbefa84bbbed3c4abbe9f6dabbe8a43bbbdba126bbd828ccbbd7439fbbd5d798bbc7133abbc01f92bbbb2494bba80b1abb9554cdbb8a8b6fbb6c4870bb639398bb336463bb2d6daebafd75fcbaf8579fbaf3de28bad36796bab76194baafa67cba90fbf4ba879279ba601ca1ba47a138ba3a7919ba395bbeba084ee9ba042ecbb9e64724b9dd9279b9a5abf7b978175fb95bf854b9008a16b8b56134b8873eb6b8610c11b832d350b81c86e6b813aba2b7ea4c53b7da2f40b7cbebfdb7c51bbdb7aa7e56b792fabab78bd479b749d50ab7454b89b740e981b73008afb72bfc32b6eb0984
  | 6, 29 => 0xc2e2fb5fc2c9aaa2c2742114c264e8a7c256cdbac249b10ec1fd94bec1e22041c1ce592cc1c5ae3cc1a671b8c1a163d1c1489010c1465de8c1438dfbc13dbec6c1009540c0d4aecec0cad5f0c0c437dac0b195f3c084739dc07fd875c0500a4ac02871debff9ab6cbff8de97bfcdc6ffbfc965babf792233bf6ef146bf55071bbf309476bf1f8944bf0ab37ebec8c63dbec5fc52bec1ae41be9f9425be9f0fa5be9b9205be937088be381453be159bfbbdcd8cc1bdc5a021bdb3ec25bdb1cb17bd9e2a49bd88ba3fbd70375abd318850bd2dda18bd24638bbd12bed1bcf879d7bcf80b4bbce0ee17bcdc53d7bcd8af87bcc95120bcb5f9c4bca06b93bc8cd216
  | 6, 30 => 0xc98fcd82c913d4c4c8df3329c8da031cc8c4c8e4c8c1c799c8bad58ec8bad4eec8ac0975c8aa7b48c8964421c87f2059c87d0e7ec85246a6c85012d2c84cd046c8357a45c819feadc80af22ec7e9128dc7c6f986c7b969a6c7b51296c7781b5fc766568bc75aa013c758fffbc7370cc0c732c3a2c7118b50c6eafab3c6d9a3e1c6cdd11ac6c18d2cc6b55f67c691cc83c686c8f2c67acc89c64be26fc629c73fc61da8ffc60ea00fc5dbc5b7c5c92d82c55d93a5c5491281c53d52fac4f17c22c4e7fd55c4dfec6fc4c8bfc2c476fc82c4628c2dc43bc065c4374b3ac4164caec406c3f6c3d8f733c3827a75c3823fcdc380b1afc37b4137c3248b03c3077362
  | 6, 31 => 0xd000bef7cfd62497cfd24ec8cfc63844cfa45b40cf9d6ffdcf6f8754cf543e9bcf171212cef951f5ced40b9ccecb05edcea8ef3bce9697dfce6b659dce5b4dccce4c51a2ce449887ce3806aace10b25bce078ca6ce0562f4cdacce71cd9bd94dcd66305ecd5604dbcd4ae39fcd3bad64cd18a10accde85f8ccbdc9cfccb92b8ccc94ffa7cc684041cc52d254cc3dbb03cc2b5c7ccc1d5516cbe9c9f6cbb8d6e8cba892edcb8b3933cb7d72eccb69b168cb50d9e6cb418ca9cb3c8f48cb3a3a7ccafc3a61caf409afcaca8817cac0bd15caa3d448ca91b59aca8e3519ca7074eeca5a887dca592b90ca4a0ac8c9fba24bc9ec4e45c9c932d0c9bb232bc9901028
  | 6, 32 => 0xd60f6057d5cf0959d580ed1cd5652269d52c7513d52be75bd5018c0ed4f8f7c4d4f6a572d4f48f2ad4f26931d4ee2432d4eb7512d4ab66d0d499a6e4d45ab438d459c74cd4596a20d43a869fd4113c6ad3ff0914d3fcff7dd3e57a00d3c82579d3c5c492d3ad40c3d39a4900d38cd556d38328efd3592efbd33e81a6d32d5babd3231c0dd31f0cebd2f50777d2f274dfd2db6bbed2d200f6d2b557c0d2ad42e3d2a60669d2846f97d281ea23d2818fffd27ddd69d277150ad25628d3d24a03a1d243bfa0d2367bb5d227a095d1ba8415d1a5cc9dd1a120ddd18b7db2d16516bdd1515e39d1231b07d113e0a9d0cb6bfed0b1121bd07fa50ed01b2153d0011d36
  | 6, 33 => 0xdd3bba32dd338440dd1606e5dd13f97adcb4ba0edc86624adc508e93dc29c0fddc1a97dddc14de50dc0d1a39dbb84a9edb95b675db95469fdb9447c5db5a32c9db49ceeddb41ab40db362147db35ee8bdb32bcf1daf372a8daef14cddabae9dada9544d8da895319da7b3542da526aa6da51a9a1da1a2cb1da161a65d9f70451d9d3059ed9bbcdfdd9a4b253d9a14ef6d9978dfed982c8fbd981614cd9780d44d972b586d94c78ccd8f49365d8e82218d88ce72fd87cc9c1d848cda9d83420ded8326b5dd82c25d7d824d365d81b3539d80f2da2d7f3de1cd7f10eb8d7d5d77dd7b10725d7859a9bd76d8d27d7479962d71eb54fd6a332b4d687bc3ad62f38eb
  | 6, 34 => 0xe4ad08b7e4764083e44c6182e41f2a5be3e66f29e3de0ef7e39e1265e3990d74e37f5dabe33f4fa2e3115863e3106e12e2f07cd8e2b6643de28dcdf4e260d469e25d905ce2590ed6e244b55ee2293bbfe2099ef4e1f673ebe1e6612ee1c1513be1bb3677e1ac8abde1909ee4e17abd6ee1660bdfe1412719e1232a51e11162d4e0d17bb7e0b13948e09a2384e098ef3de02f330ae013ccaddfe12f1bdfe06ae1dfdcb5a4dfca1832dfb41a88dfb1d947dfaa6a2adf7325badf6d8150df66fd53df5c01addeb1fadbde977dc7de90c9b4de808106de62cc22de4f3b30de486e55de45f785de0908dcddd97f6fddc76448ddc760c1dd9df69ddd5162a9dd47a2ec
  | 6, 35 => 0xeb2014dbeb1a9bc8eb134ac1eae36aa4eadc660deac49d33eab44034eaac3b0beaa21083ea8a20dbea681c3bea31a50cea2a348aea080100e9d7aac5e9c5a95ae9c4d5cfe9c148f5e9a6a013e9942c9ce991bd54e984f115e9662a53e9262754e91e322fe89acd90e8688851e83278e2e82aec11e818f2fae7d08ee8e7c7a543e7bfd717e7bc1e00e7aaedb2e7a87c26e73dcc11e738178ee72b8cd8e6ca31f8e6babf96e6b54ee2e69efff8e689e873e67edfd6e666e665e652bfc4e64c977ce6371234e61a8922e606fba5e5f93c5de5c6fdf8e59a4bdce5839e4fe57b0f05e5782921e55cbfe8e54ed277e542f83be5159907e5116fb3e501b9fce4b843a0
  | 6, 36 => 0xf0edc1a3f0e43947f0baa007f0a7140ff0979986f0945cbff08b0e3fefcd79c8efc034feefb87663ef9d80a0ef95be8def8cabc4ef88549def5f9731ef1a53fbef0cfe70ef03a8feeed39095eed26ccaeebf023deeb4623aee9fbcd2ee4826fbee42fa70ee39e296edfadadfedf00c4cedd9e0a9edcf55dbedc224d2edac0ba6ed929b2bed589f70ed510d1ded4d57faed1ede7ded1c0faeed19c6f9ed148f40ed09f100ed03d35fece05157ecdf00e9ecdc5d87eccb1c68ecaefd5dec9c2465ec737131ec66c4b5ec61e03cec41d777ec15bfe8ec0db663ebf52873ebd3d22febd032e7ebc400e5ebb7756ceba4fe10eb9e1ad9eb9163c8eb607d24eb576e8f
  | 6, 37 => 0xf83989bdf81404faf80abc96f7fa1a29f7dd5dcff7c7ccddf7940a2df7712f20f760f6a9f747eed5f72ec109f70569cdf6f535f7f6dbf79af6c1cf77f6bcedbbf684bf6ef67ab570f66bbaeef643883df6376b04f62fcd0bf62a5c7ff61f9c84f61d721af61649e1f5f81425f5dbf51af5b4ee16f5b2784ef5a74eadf58012f0f54c8b6bf524d273f51d4b8df4e8c295f4c930adf4b1393ef49a4325f45b2b65f447ca3af3ee0630f3eb797df3dc3983f3a77070f391ebd2f35fc0dbf311585ef2b6500af27b317ef27182eaf26fedb7f245a6a0f22c7eabf20d2c36f16df488f16ad3a3f1649c4df15e4927f1480d4bf1408135f101fc6ef0f73096f0f34fdb
  | 6, 38 => 0xff213a97ff114c7dff083ac1fea4a5a6fe90b031fe64aba8fe3cc758fe3a97effe1584a5fdf6a660fded189ffdd593ddfda5345afd224669fd0daae1fca4ac84fc81a534fc384d0bfc331212fc287618fc20dd5afc1eeddafc1d4e80fc07e85cfc02cecffbe1b6edfbcc8b3cfbcb785cfbb66340fbb2d812fb9bbf1ffb797b61fb6e1217fb668744fb185e60faf397f8faef58b7fadab05cfad3ffe0facfb439fac3d065fab042fefa9e9b60fa8f86eefa868decfa325977f9ffdd1ff9f899fef9f779d9f9da0e89f9ad7989f9a970f8f99310e1f991739bf97762a1f9554771f92dd199f9158fc7f90a28f3f8ab1084f89e2a03f883a775f86db858f854d9e6
  | 6, 39 => 0xffb1701cffa3c156ff6bb1a7ff58e3f3ff4357a2ff3a811dff32ed62
  | 7, 0 => 0xeb2ba8a0e9187990e62c7b30e50224f0db6ae630db3a33c0d60e47c0d4c5b2b0d359d660d2e3d660d2c2e290cf6d6570cda57470cd4669f0cd29d6b0c5bdf350c23ba7d0c041eab0bedd9ed0b8daa5b0b8bbf6b0af1fed60aeb16150ae68dfb0a9f6c030a5133e10a4a180909efeca509d69a7109bdaa1609ab8b680954eda10907828d08cb2a350801277907f908f707f0d02407e6419707a389060790ca2a0769545207540f0806d33f740626d8910621f9fe05e2e7ad05c078cc0544cdf6052b8f9904e56c6204be9b5d0499b2c10451cc9a0426a5410402104d02f5fddb02c7e1c6025a06d3020fff7e01c0cf2f019bcd0d01737d88011dc737002f4827
  | 7, 1 => 0x19edd2a919e4b4771983ef5b19728323196926bf194d07b418ed5c0818bc18ae18b98c20189246be1867ad141803566017c2485d17c02815179ba5681773f9151742223f17416487172371541703b38d16ff67ae16c885cc169f5cd9168319a4167ebc1d167506e11658ec56159b56a6155b070715571efa14f312d414c25be7147ef837147be17a147805fc14755aa7147387c8144456111439cce4141f8fdd140ddc3213b478a212fd05a512c7ac7e12b5374512a036a6129b1125126f593f126ac74e11f546a6116093e1111d5c611106cdc710eee49c10dfc44d10bcd6ce10af5719109989db108a8de8108a262d10739a890f970d4b0f52f7e70f1c517e
  | 7, 2 => 0x259565192547379b25029ba3250036df24f1d90e24c639ab249d63ef24923197248349f2241a19e723fc0e4423d4986c23937e852358f6eb22f2b39022b3913a226d9e5f225227cd2238b79e2222d264220a9a9b2209c1492205790021da3c2021d460ea21b4474221a9023c2136416c212bd53220bd10b42085ba6f2070a600204508b51feab86f1fbe639e1f96edc61f28e87e1eb180c41eaec2be1dbf2e791da0f8bb1d42c60e1d2459041d22f2e51d0c61251cc9b3b41cc1ea541c91f0b51c8d2d2f1c7f660e1c3bd1d81c1a73291c02e4e51b9b06e31b54b30e1b36540e1af782c81ad3e37a1a6beff41a52295d1a51558f1a4426601a28899f1a1563af
  | 7, 3 => 0x3544324d352b3a5934dfdb9934d1c21a34bd92e334bca48e33e83ed833c0c90033ac49493354954533513a6032db8bcc327c9e7a3263f9b831c32ec331b30d7c313507a630cd8a4230c2219f30b17a1b30a9414830a6803d30a331313092a0e2307f0a6530797d6f30452eee2ff1212a2ff00c9c2f474c872f21b87a2f1583e82eb8b4e82ea7d59d2d7c3bfb2d6782ad2d5cd03e2d54bb612cf45da32c9d909e2c33b3742b5379482aa950482a9cb8fe2a7d9d152a339e2929e93d1729ac83962990644b2955dcb1293de185292e66d9292c0d9728f2496d28a5bcb4285b3b5827928aca27819342276f815f26dddbc726c74c06268e2ccc25e407c625e00859
  | 7, 4 => 0x434d74414307780a42de074342a809fe424b4c7341cd32dd417604ab414c6349412582f0411da5b740fd5c8940f62fdf40b9cff8409e34a4400015073ff1a89f3fd242ec3fc0243e3f643da43f521ef63eca17bc3e8587753e0da1cd3e0800243dad5fbf3da3a9703da141243d9f9c853d9cd9ed3d88f5423d41059b3d084ce73ce7d84a3cd4cbae3c8ae61d3c79d3023c5cd0913bcc4b8e3b9517d93b6b92a33b4067bb3aefec363aa5adab3a9cdd1a3a2919be3a1aa6c2398f9d1e392a1219386dc6753860df7e382614fb380b1a5e37fc88ca37a8b67b37a1d1e4375c328c372ddac836aa157736a016f73661bf2536209e1535a833393578c84e3551f278
  | 7, 5 => 0x52652dd552377d075164663951529dc45111b38450ba5f8b509f8ca3509cfade506e3a1a505960925046c44250429db54fed6a864fc5f4ae4f85907a4f4e6d214ed13bb34dcff4e94d5602a84d476b1d4d2e4be94d2885244cd640494c50a0f34c1021324be20cd84bba97004b550f714b43cfa04b36c4a04ac95c654a93910d4a258bc54a0c99e049e5240849dfd619497bcdb248be36e948a30f48482cc71147e5621747c0936847aec13b4749554c4716cec6470ecdb246f3f1d646e757da46cd9c50463a0f1745d1eda1458b6160455fb1d04541e8484514c0b444aae862449d41de4488eff6440fed9243fdcee443ee7c4343cc419643cb072843a4cbbe
  | 7, 6 => 0x60364b426013f4556001d5a75fecffb25faaa4325f938c875ebd6c475e6214035e4f53365e471a635dfdbd4f5db7a25f5c6c86d75bf8a09c5bcd8fcd5b8b47325b8a9b545b7badac5ab5abb15a9a33625a910ab55a4482815a24f22f5a0f56b159bf3e13595fd07059428c4e58bcfd2358652e3d57c46348572b3dcc56cff38d56cdce4e56b1349156a65876567ab1f456713ef9564fc878562852a05619d07f560409b255fdc57d55e7a0d655da7180555e780a552f3dc75516b86d5514da2a54bb1162545907f85400b90d53fc1e2653ebb6ee53e9ff7853d9433553ad13b6533d435d532b31af52fd234e52e1023b52d41b9452c6dafb52b23514526f455b
  | 7, 7 => 0x6bf5ec266bf2d3266be357526bd02c766bc4a6676bbf6b7e6b58cb236b3d020a6afb3f026af4746f6aeac5db6ad542766a866f276a20792e6a0e5a8069999003699447e769904ec96986998d697c39836952e2d969415288690b8184690b0d3968f8c50e688b91116874221a685bd80f684ad96a682054d967af13ba679e3ab8679b211f67360e8c6716b47367108e5267103ec5664b1a33664a2e4d6608c4136601c8f46580f960655e0be1655be55d64ede01564d6e24c6438425e6430b85d63e020e463d8096f63716914630363cc62a89ff7628eab4b620d6f8d61fe340661b0ce8d61759bb26131850560f5b64260a42f0260965ffb608a602b603fd012
  | 7, 8 => 0x78e4f5a278d7caf178ba6f2e779b444e773a3b4c770282c076e1ad9c76b73a4776abcfae7663a7c6764401fc76374ac775b7bbb075a337077596bf2d75910ad3759045d87584e273752fd48174e1c74f74b31bd7749a204b745985b3742c1b037414985b740279ad73f742fa73a4843a739f2b397391a15173793d247357372d733d135672f58c2c7278be2072675a3b724ff73c71801e4471631f67712a2db97106087970e422b07082196870227bd6700149d46fef2b266f9675c96f36b6b86f321f156f1f7e7a6ee55b736ea16f056e3ca8b56e04382c6d97aec66d7b8cdc6d6ed5cb6d42739e6d16df326cd46e566cb455396c96dad26c615d286bf88c41
  | 7, 9 => 0x86448212861b4d85861a5c8185e77d9d85cf5b4385b3ccb1859d96c6857f3777855c728484d2c17584d0ab2d848b98f38402ce3784013fe783974926838f9fac836cb1a6836a9b7e83490ab082fc96368260f229824ebd7681f4635f81a9d2f781a2fbbd816c4ed88124f5e7811ec7de810644fc80d4e88780b185228077f719804dee4d801c3ae37fbb0c1d7f82a65d7f2d59fd7f1e4fa97ed5e67c7e67abc27dd7bdf57dc3c7c37db0481d7d55c27b7cf79aef7c40e7c27c3a52057c1b05047bdc910e7b9abeb87b7c8fb07b4367897ae964887ac3e1087ac297f57ab727867a98c0657a7938dc7a5ac6337a51c30479ff8fe979fc07f679e8d72b7985c097
  | 7, 10 => 0x9542aab194ffe11f94ea215094dbd1b49492ddb29477c98794213f9093a06ffc936b4ccf9353153f92e1305c92bd460992a935379244de8392427637923c767591ffdd07917f8e97913e368f91360aec911bcb6190dec3a290c13cd390970119903af60b900cc7b68faa1b9f8f9730f68f95124e8f66a91b8f0252678ef8c9ee8e5c135a8e349d828e3118c78dbf9f568dbaa4a18d8425078d4f66ca8d452c7b8cb80d3c8cac4f718c5ba5cf8c53b6888c27a7848b9a7c8c8b659dc48b4b4a8a8b3625d88b1d15ca8ac1d3288a7a9a9d8969c3558911bc2488f2ca4188c8f86088c3fb8588ac191588a3b6dc87a84624877f470c86bb2776868acfaf8646d6de
  | 7, 11 => 0xa184c90da156df12a08ce91fa07a6a93a039bc45a022680c9f9b20929f574e1a9f36c9de9ee8568d9e86591b9e34edaf9deb9d439ddb52d89dc6e8679d717a869d3b975e9c6b500d9c08a19f9bed4a379bea8a5f9bce994c9bca85189ba44aeb9b87d20b9b67b39d9b4c7f429b237b579b0132a19a80d3c49a7af97c9a79e24f9a02cdee99f9d8c399d4553f999e3acc991cda3d98fd6fd798e639c898c8770b989ed4679839f57d97eea95497e4107297de4ccf97a2ad88979476b89790a9e0977c745d976de83c97181da996f519d9967edfc8966e67f096608734964fc4fc960bbbd995d3ae3195cb9afe95a70165959b5dd2958aec45956af0e495546bd0
  | 7, 12 => 0xae6ff2a8ae08364cadf62d26adf473f8adb8d1c0ada97aa9ad70b361ad1f9a1cac719787ac584a90abf80939aba7945fab8e1314ab858806ab75d046ab7128a0aabb0592aa9c248faa7319c3aa70fe3daa6baa8ba99d0106a96bd003a9536d8da92e1f67a91c00b9a8fdcabba8f48ae1a8dc75baa8aceb64a888922ba84de7dba837e8f9a7de7870a77db8c7a7697e48a7420870a70cc526a6ea9da8a6bea662a69e95f1a648124ca643b4c5a61c3eeda5dd0329a57263d1a558841ea4c92733a45bcc45a3efa234a3dc3944a3bebdf8a3bd12ada3ac4ce7a38fee89a32013a5a3091510a2729855a26835d3a203df1fa1ea2ffda1ad3066a1a94993a185d949
  | 7, 13 => 0xbbd7439fbbb173d8bbaec883bb553d6fbb32f41dbaf4e799bab4727abaa031c9ba322c81ba2b822db9c192a0b9a45e1db981579cb978175fb96ac126b940c30cb93140c9b8db3bf4b83b37d1b806c79fb7f96484b7d2f7b7b7ba7b55b7acf0edb7aa7e56b7794bf6b75d58fdb750509fb6e02c80b6df5327b6c414e4b6b375dab5f481dbb5e0fc76b5d6d36bb5bdd37bb5611d4db536f93db535655eb51da5ecb49043bcb3ef6d88b399a266b3954d11b35ff266b275c1e6b25ec8e9b259a973b19f34c8b19e29acb1838f47b158ad0fb14a7c74b141b29ab0fdc4c9b0bd8805b0b62913b0316723aff87daeafe37ca7af99e6ccaf1d0a4eaf0a244eae9fb3e9
  | 7, 14 => 0xca1e5d15c9ad816cc98e47ffc982fc62c972257ac92fe007c90dcec6c8bac5fac88323f1c8357a45c82a4e78c7fd48dcc7b80108c7abb727c77d5d96c753aa54c74aa3c2c6dc9e7ac66c1ee5c6579413c6457565c634e73dc629c73fc613a061c5ca4838c5af49adc58557c3c5825014c5742e9cc5547d17c52d073fc5164b1ec492f2f4c4782d84c4628c2dc3827a75c3753fb4c2d474bfc242cba7c2157f87c1ad5ec7c18ac36bc1645d2cc1522335c0edcc81c09467eac08ae272c04a8d0ec026c9e4c02126d4c016ba9bbfd6d0e9bfa320febf942fc8bec1ae41bebd2cbbbeaf8f93be2c3e52bdf9dc12bd95ab3dbd541193bcfd0d22bcc844cbbc41653b
  | 7, 15 => 0xd9f67adfd9e2caf7d99ad6ebd992242bd80e38fad7fdd228d7c1c93cd7a6873cd753c3f4d749a837d71460e3d7000549d6a4388cd69e5019d676da41d647465fd5f72ec6d544585fd519e096d5053b33d4f48f2ad4c65289d4b4a79ed48d31c6d45050ead428db12d4034cd6d3f99519d3f12e28d3ba0645d35f5289d358ca24d2c7c583d23eabb7d20f18d0d1c37e0ed175aa0ed16516bdd118e234d0bc3a17d0ab1f49cff609b7cf54f589cef2f817cee4c42bced40b9cceca0d03ceb7c1d8cea8ef3bce904c00ce63f497cdc8ba32cd9702facd52d7cdcccd458fcca5cfb7cb884e68cb78c448cb5387c3cb41d630cad8ea57cab0ad57ca8c625dca5896e9
  | 7, 16 => 0xe836ca65e7c6b1e2e7baf5ffe78c552be76e1fb8e7311744e72b167be7125d9fe6c3db03e6a45857e6918e0be666e665e62388c3e604fcffe5f93c5de59e6d1ae5685c65e50d18f3e4ee680be44b50b2e445238de4386609e3cc9162e3412cc1e286305de27df1c3e2760958e260d469e2182b15e1f09bdde1edd638e1c02f6ee0b0bd65e042b81de03fa7b4df1b03fddf0b1436deae0fc1de7c5035de6748a4de2570bcde139a83ddf5fcc6dde38353ddce86eeddb2f137ddae2572dc64a835dc5b1b28dbff73e2db7c6105db747efcdb2c04c2db27b5cbdb152e11db08c38bdae80bf1dae1e332dab6ff36da8a437ada70651bda5e734eda067d68da025fd3
  | 7, 17 => 0xf3898ba0f303e5cdf2dc4118f29f8f19f29bf981f28c5bebf26d989ff24622c7f1de1c4af1af9c79f198da04f179c596f13196a3f05ab396f029aa86efb5a3deef2e9b0feeeb9e09eee28738eecba126eeca28f2eeb98278ee9b0dd6ee9a4055ee18b783edbd194fedacebaceda087bded71f1d3ed6973f8ed070007ed03ec8becf3ebfdece046c1eccf062fecc677f9ec9f0221ec85e6b5ec663512ec58a0dbec4ae460ec31def3ebf3dd49ebeba476ebe13684eb7d2b56eb6b0ca8eb500845eb406b8feb1c83beeade399aeacf38b1eace13c6eaac3b0beaa4dc92ea483678ea36d74aea26b1ebe9e3dfc4e9b88a37e9877a69e98254f0e8a202a5e892c0b4
  | 7, 18 => 0xff89d50dff33d146ff257e59ff123350ff0a3806fee73185fee14d72feceb7ccfebb539efe96364ffe87aae0fe64aba8fe09dc14fdb187fafcf8d4a3fc4e4806fbadfa39fba0a51cfb8cf931fb3c38d9fb25dc2ffb1f7172fabb6945fab21684faa3a2ccfa1398e4f98cef47f8efc2edf8ec2452f879cc89f8437cc5f8350b36f8037aa5f7af6be0f78cfa2ef779aaaaf6b22f67f6b00b97f63e7977f5f81425f542c7dcf4da989ff4b6683ef46969daf4643038f45693a4f452118af42e45c1f3c7c4c5
  | 8, 0 => 0xfe971ab2ee12c54de5f2c308c708d5a6c68acfd0c0a94172bc1d1430b40748eeb158ad0fa0e187958302b3d669904ec95d017f514e31041e46d95771358f846f1957081117a485a0
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x4304120b00000204412090000052500207000000008410a000004204120b0000010481203
  | 4, 0 => 0x540c1200000000000000000000525002010000000041103000003144120d0000000109107000000000001300000000c51110000000000000000004204120b00000000c9111000002144120d000003144120e0000000105107000000000001400000544c020000000000c51110000000000014000000000001400000000c911100000304c0200000002044120900000510c920000000531092070000010481200000003150d20200000544c020100000204c9201000000000000a000004304120b000000008410a0000054041201
  | 4, 1 => 0x13000003150d2020000000000014000000000000a00000001051070000020441209000000000001400000314c420000000000c91110000000000013000000008410a00000524c020100000000c91110000020441209000000008410a0000000000007000000010910700000544c9205000002048020100000510c920000000204412090000000105107000000000001300000424c42040000053109207000000000000a000004204120b000004204120b00000000c911100000000c911100000525002010000053041201
  | 4, 2 => 0x2050920100000524c020000000000c9111000004304120b00000000c5111000003150d2020000010481203
  | 5, 0 => 0x109107000000000000b0000000000003000000000000e00000500c52070000000000000000000010c1000000000109107000002050920100000000000000000000000002000000000000f00000544c020100000000c911100000524c02010000000000001000000010d10000000000c910000000000000140000053101201000000000000f000000004110a0000000000003000000010d10200000000411020000000000007000000000000f0000000109107000000000000a000000000000e00000000c910c0000000041100
  | 5, 1 => 0xa0000000000001000005110920000000001091070000000000012000005200220000000001091070000000000011000000004110000000000000120000020509200000005250020100000000000010000000000014000000000000a000000010d10200000000c91110000000000004000000010910600000001091030000000000001000000000000f0000000105107000000010d10300000000c911100000000c510e00000000c91110000000000000000000008110100000001051070000000000014000000004110a
  | 5, 2 => 0xc910c00000544c0201000000004110b000000000000a00000400c5210000000004110b0000000109103000000010910700000001091020000000109107000000010910400000000c911100000104c520600000000c4104000000000000a00000001091060000000109105000005400a20000000000c510000000000c910c000000010d10300000000c511100000524c0200000000000000400000000c911100000104c52060000000105105000000008410a000000000000b0000000000002000000010510700000000c1100
  | 5, 3 => 0xc510c00000424c420400000000c41040000000041100000000010910500000000c4100000000000000b00000534402000000000000012000000000000100000000c511100000000000110000010481203000000000000200000001091030000053041204000000010d103000000010510700000535002000000000000008000000000000f00000000000110000000041101000000000001300000000c910c00000000c510f0000000000012000000000000500000000c9101000005348420000000000c911100000000c5111
  | 5, 4 => 0x200000000c511100000000c9111000000000001300000500c520700000000c91110000020441209000000000000a0000000109105000004050020000000104812030000000000014000000010510700000000c9100000005110920100000000c510f000005310920000000000c5111000000010d102000000000000f00000504c820000000000c51110000000041109000000008110100000000000010000000109107000000010d10200000001091060000052002200000000010910200000001091030000053041201
  | 5, 5 => 0x54041200000000000000a00000000411000000040500201000000000000f0000000000014000000000000200000000c9111000000000001400000000c9111000000004110a00000001091000000000105107000000000001100000531092070000000081100000000000000b000000010d102000000000000f00000540c12010000000109100000001048120000000001091040000053041204000000000000f00000000c9111000000000001200000000000140000053109207000000000000b000000000000b00000524c0201
  | 5, 6 => 0x10d103000002044120900000000c510f00000504c820000000524c0201000000000001400000540412000000000041108000000004110b00000544c02000000051002200000000000001100000000c510500000424c9201000000004110b00000104812000000053500200000001050520600000000c911100000001091070000000000011000000000000f00000000c9111000000004110b0000010505206000000010910500000524c020000000000000000000000000011000000010910700000000c410400000000c5111
  | 5, 7 => 0x400000000000020000000000002000000010910300000000c410b00000001091020000000109106000004204120b0000051002200000000000000f00000000c51110000000000000000004204120b00000314c4200000000000000b000005448520600000000c510e000000000000b00000000c0100000000010d1020000000000013000000000000700000540c120000000001091070000000109100000000010510700000000c010100000000000140000000109107000000010510500000000000140000000109104
  | 5, 8 => 0xc511100000001091070000000000002000002048020000000000c910c00000500c52070000000041102000000010d10300000525002000000000109107000000000000f00000001091070000000109107000000000001300000500c520700000000c11000000000109106000001050520600000000c5111000000010910700000001051050000000000007000000010d103000003144120e0000000105107000000000000f000000000001400000001091070000000105107000000000000b000000010d10300000204c9201
  | 5, 9 => 0x8110100000205092010000000000014000000000000100000000c911100000000000130000000000000000000000000f00000540412000000000109107000000000000f000002144120e00000000c5111000000010910500000001091000000000109107000000010d103000000004110b00000000c410b000000000000f000000000000a000000010910200000540c12010000000105107000000000000b000000010d103000000000001100000000000040000000105105000000008410a00000424c5206000000010d103
  | 5, 10 => 0x204c920100000000000000000010505206000000000000a000000010910200000001091050000000109103000000000000f0000000000002000000000000b000000010d102000000000000f0000000000005000000000000f0000000000011000000000000f0000051002200000000010910700000000c510e00000104c5206000000000000e00000000c410b00000000c511100000000c9100000000000001100000000c5111000000004110b00000530412040000010485206000000000000b00000304c0201000000000000f
  | 5, 11 => 0xa000004204120b0000000105107000001050920400000204c120300000000000140000000000000000002050920100000000000040000020509201000000000000f0000000000014000000000000f00000424c4204000000000000b000000000000f00000000000040000000000015000002044120900000000c91110000053109207000000010910000000000c911100000204c9201000000000000f000000010d10300000000000110000000000001000005250c201000000010510700000104812030000000000011
  | 5, 12 => 0xb000000000000b00000000c911100000535002000000000109107000000000000a000000010d102000000000000400000000c510c00000000c410400000000c911100000525002010000000000011000000004110a0000000105107000000010d1030000000000002000000010510500000000000010000053101200000000000000f0000000105107000000010d102000000000001300000000c5102000000000000e0000000109105000000000000f0000000000013000000000000000000000411020000000109102
  | 5, 13 => 0x8410a00000405002000000000000012000000000000000000000000000000000109107000000000000e00000000c9111000000010910400000000c9111000000004110900000000c511100000530412040000000000002000001048120000000000000120000000109107000001048120300000000000040000000000014000005100220100000204c1203000000000000b000000000000f00000001091060000000109104000000010910300000544c020100000510c920100000000c9111000000010910500000000c5111
  | 5, 14 => 0x10910700000000000010000000105107000000000000b00000001091060000000000014000000000000f000000004110b00000304c020000000000000020000052500201000003150d20200000000c9111000005348020000000000c51110000000109102000000010d10200000000c5111000000000000a0000021484200000000000000500000000c510f00000000000110000031505206000001050520600000504842000000020441209000005250020000000000c911100000000c911100000000c51050000000109107
  | 5, 15 => 0x30000000000014000000000001400000000c910c000000000000f0000000000000000004244120600000205092010000000000002000005350020000000000c910c00000304c0201000000000001300000000c511100000000c510f000000000000f00000000c9111000000000000f00000104812030000020509201000004350c20100000001091070000053041201000000010910100000104c520600000000c51110000052500200000000010d1020000000000011000000000000f000000000000e0000000109107
  | 5, 16 => 0x140000000000000000005308120000000001091040000000000011000000000000f0000000000001000000000000f00000000c911100000001001000000000000001000000010d10200000510c9201000000000000f000000000001300000000000050000000109104000000008410b000000008410a0000000109104000000010d1030000000000000000000010d102000000000001100000104c520600000544c82000000000108100000004304120a0000053504200000000000000700000204c9201000000000000a
  | 5, 17 => 0x53041204000005400a20000000000c51110000000000000000000010510700000000c911100000000c910c000000008410b000005300a200000000000000a000000000000100000524c02010000000000004000000010910400000000c0101000000010510700000000c5111000000000000f000000000000b00000000c5111000000000000100000000c5100000000004110900000510022000000053041200000000010510500000204c9201000000000001400000530022000000020441209000000010910200000000c510f
  | 5, 18 => 0x109107000001050520600000000c5111000000010d1020000000109105000003150d2020000052500200000000010d102000000000001400000304c020000000000000010000000000007000000010510700000000c911100000000c510f0000000000005000000000000a00000000c910c000000010d103000000000000700000000000120000000000005000000010d102000005348020000000000841000000052500200000000010910200000001091020000000000012000002050920100000000c9111000000000000a
  | 5, 19 => 0xc510f00000204c9201000000000000c00000000c9111000005400a2000000053500201000005100220100000000c911100000000c8100000000010d1030000000041100
  | 6, 0 => 0x20000053484201000000000000c00000000000010000000000002000000000000f000000000000300000504c8200000005010d200000000000000300000000000140000000000003000000000000b000000000000b0000000000007000000000000400000000000040000000000006000000000000600000000c510f0000000000011000000000000f00000048412000000000000002000000000000e000000000000400000000c51000000051480201000000000000e000000000001400000000000050000000000007
  | 6, 1 => 0x10481200000005448420000000000000020000000000012000000000000b000000010d103000005110d20000000000000040000000000014000000000000f0000000041104000000000001100000001091060000010440200000000000000c000000000000500000000000040000000104101000000000e10100000001091060000053402200000000000000400000000c5111000001044020000000314c42010000010509200000000000001400000000c510600000000411060000000000008000000000000400000000c5105
  | 6, 2 => 0x700000000000020000051500200000000010d103000000000000b000005250020000000000c51050000000000007000000000000f000000000000200000000000020000000041102000000010910600000000121000000021484201000000000000600000000000070000053484200000000000000b000001048120100000415042000000000000004000005250420000000001091050000051109200000000000000c000000004110200000504842010000041109200000000000001100000000000040000000000004
  | 6, 3 => 0x200000000c51000000000000004000000008110100000000c0101000000000000a00000535002000000000000003000000000e1000000000002100000000010910300000425082000000021484200000000000000f00000000000030000020509200000000010510600000001091050000000109107000000000000b000000000000500000000c51050000000909200000000000000700000104812000000000109106000005048420000000048022000000000000002000000000000f000000000000c000000010c100
  | 6, 4 => 0xf00000534802000000021484200000000000000f00000000000040000000105107000000000001400000000000120000000105107000000004110b00000000c5111000000000000300000000000110000000000000000000000000f0000000109102000000000000400000000c010700000001091020000000000005000000000000700000000000050000054484201000000000000200000000000070000000006101000000000001100000000000030000000105106000000000000400000000000040000000109107
  | 6, 5 => 0xe00000424c92010000000081101000000000000f0000000000004000000000000c000000080620000000000000030000050504200000000000000a000000000000f00000001091040000000000004000000010910300000000000050000000109106000000010d103000000010910100000534842000000000000007000000000000c00000000000110000000000005000000000000400000000411000000040500200000000004110100000000c5105000000010d103000000000000600000001091010000000000004
  | 6, 6 => 0x10d10200000001091010000000000000000000000000b00000534842010000021484200000000010d1030000000000004000000000000f000000000000200000000000120000000000003000000000000200000535002000000000000013000000000000400000000000020000000000004000000000000f00000000000020000000000007000000480e20000000000c510e000000000000f000005048420000000000c510f000000010910200000000000020000000000014000005348420000000000000060000054480201
  | 6, 7 => 0xc4101000000000000f0000020480200000000000e10000000058812000000000012100000000000000700000000c5107000000010910200000504842010000052500200000000000000000000000000040000000000003000000000001400000204c12000000000000004000000000000600000510022000000000000007000000010d10300000001051050000000080100000000010d10200000000411020000000109101000000000001100000104402000000000109104000004150420000000000000140000000002101
  | 6, 8 => 0x400000000c410400000001051060000054484200000000000000700000510c12000000000002100000000008410b0000000000004000005448420000000038062000000053484201000000000000c00000544802000000000000004000005108120000000104c920100000000000030000000000003000005100220100000000c4101000000000000500000000411080000000109102000000000000400000424c92010000000109104000000000000f0000000000014000000000000f000005300a201000000000000c
  | 6, 9 => 0x504842000000005881200000000010d10300000000000070000000109103000000000000a0000050484201000000000001200000000c010700000000000070000000000004000000000000c000000010910500000000000030000051109200000004050020000000415042000000051500200000000000000a0000000109105000005040a2000000000085100000000000000700000314c42010000000041101000005100220000000000000030000000000008000000000000b0000000000006000000000000c0000000000002
  | 6, 10 => 0x544c8201000000000000f000000000000f000000004110100000534802000000000109102000000010910400000000c91110000000000002000000010d10300000000401010000000000011000000000000b000000000000a00000534842000000000000006000000000000400000000000040000000109106000002148420000000000000030000000000004000000004110400000000c9101000000000000400000000000110000000109100000000000000e0000000000000000000010d1020000000000002000000010d103
  | 6, 11 => 0x10910600000000000110000000081101000000000000f000000010910100000000000110000000109103000000000000b00000001091010000000000011000000004110a000000000e1000000000109105000000000000300000524c02010000000080100000000000000f00000001091070000051500200000000000e101000000010d10300000000000040000053500200000000000000e000000000000a0000000000002000000010d103000000000000f0000052500200000000000001400000038412000000000000004
  | 6, 12 => 0x10d1030000000000004000000000000a000000284120000000000c9111000000000000f000002048020000000104812000000000000004000000000000c000000000000f0000000105107000000000000b000000000000f00000000000010000054480200000000010d1030000000000007000000008410b0000000041108000000000000000000204802010000000101100000000000000700000525002000000000000004000000000000500000000c410400000000c5105000000000000600000000000040000000000003
  | 6, 13 => 0x4110a00000534802010000054041200000000000000b0000000000009000000008410b000000004110200000001051070000000000002000000000000f00000000000040000000109101000000000000c00000000000050000000000004000000000000f00000504c8200000000000000f000000280220000000001091010000000105105000000000000c000000004110b0000000000014000000010910400000000000060000000000004000000008110100000000000030000000000014000000010510700000000c9111
  | 6, 14 => 0xc01070000053484200000000000000b000000000000000000000c911100000000c010700000001091060000000000014000000000000a000000190920000000000c5105000000008110100000544802000000000000014000000010d10300000424c9201000000000000300000544c0201000000010910700000000c91010000000108100000000000000300000001091030000000000011000005350020000000544c020100000000411040000000000006000000000001100000000000040000000105105000000000a101
  | 6, 15 => 0x584020000000204c9201000000000000c0000051480201000000000000e0000000000011000000000000f00000544c82010000052500200000000000000e000000001210000000000000030000000000002000000000a100000000000000300000000000020000000000011000000000000200000001091000000000100101000000000e10100000000c510700000544842000000000081100000000000000b0000000000000000000000000f000000000000e0000002802200000000290920000000000c51110000000041104
  | 6, 16 => 0x1400000514c02010000000000006000000000000b000000000000a000000000000c0000021484201000000004110b000000000000600000000000070000000000004000000000000c0000000000002000000000000200000000000030000051480200000000000000f00000000000070000000109107000000000000b0000054041200000000000000c00000000000020000000000012000000000000700000214842000000000000011000000010910300000324c820100000000000020000040500200000000000000f
  | 6, 17 => 0x30000000000007000000000000f0000000000002000000010510600000540c1200000000000000500000104812000000000000003000000000000c00000000000070000051002200000000380a20000000000c410400000000c510e000005448020100000000061010000054085200000000000000300000000000020000042484200000005400a200000000000000c000000000000c0000000000004000000000000600000544c82010000000100100000000000000300000510c920100000000000140000000000003
  | 6, 18 => 0xa0000000000012000000000000200000540412000000051480200000000000000700000000000010000005909200000000000000a0000000012100000000000000c0000000000012000000000000a0000041504200000000000000300000544c0201000000010510500000504842000000000000001000000000001400000000c4104000000000000400000000000020000051109200000000000000600000000c010500000534802010000054484200000000000000a00000000c010500000534802000000000109103
  | 6, 19 => 0x5348020100000104812000000000109102000000010910500000000021000000000000011000000010510700000000000070000000109103000000000000500000000c5106000000000000e00000000000040000000105105000000000a100000000010d10200000000021000000000000004000000010010000000000000060000000000000000000010510500000000000070000000105107000000000000200000510c920100000000c110000000000000000000050484200000000004110100000000000040000054484201
  | 6, 20 => 0x51500200000000000000400000415042000000000105106000000000210100000001011010000000084102000000000000500000000c510600000000411060000000000011000000004110b00000001091030000054484200000000000000600000534802000000000000005000005250020000000000000030000053481200000000000000f000000010510700000544802010000000000002000000004110100000544c020100000000000070000054480200000004050020000000000000040000000109106000000000000b
  | 6, 21 => 0xc410400000514802000000000000000000000000000f00000000000070000000041104000000008410000000514802010000021484200000000008510e000000004010000000000c110100000000000050000000000014000000000000b000000000e1010000050484200000000000000f000005350020000000000000020000002909200000000000000400000000c911100000001091070000000100100000000000000a00000001091000000000000004000000000000700000000c510500000540412000000000000002
  | 6, 22 => 0x1091070000010481200000005400a20000000000411010000000000007000005250420000000038412000000000000007000000000000200000000000070000000000011000000000000b0000051002200000000000000e00000000c0101000000000000200000000c510f00000104c9201000000000000f000005048420100000001091020000000000007000000010810000000000000020000000000003000005300a201000000010910500000000000050000021484201000000000000f000000000000b0000000109102
  | 6, 23 => 0xb000000000000f0000000000004000000000000c000000000000b0000000000005000000000000f000000000000e00000000000140000010504200000000000000b0000000000004000000000001400000000c910000000000061010000054484201000000000000e0000000000005000000000000f0000000000004000000000000100000000000040000010509200000000000000e0000000000002000000000000c0000000000003000000290920000000000000140000000000007000000000000b000000000000b
  | 6, 24 => 0x544802010000000109105000000000000b00000000c4101000002050920000000000000040000000109104000000010910300000000000040000000000006000000000000c00000000811010000000041103000000000000f000000000000b0000051002200000000000e100000000000000d000000010910700000000c4104000000000000b00000000c510f0000000000003000000000000600000000811010000000000006000000000000b0000000000003000000010d102000000010910400000000000040000010509201
  | 6, 25 => 0x41504200000000000000c000005100220100000001091070000052500200000000000000800000000000040000054484200000000000000b00000000000040000000000007000005348020000000104812000000000000004000000000000b00000540412000000000109103000000000001400000544842010000000000006000000000000b000000000000c000000380220000000000000020000000000007000000000000e00000000000050000051002200000004250820000000001091050000000000004000000000000c
  | 6, 26 => 0x520412000000000000002000000000000400000000000010000054480201000000000000200000000411010000000108100000000000610000000001091010000000105105000000000000300000504842000000000000007000000000000b000002048020000000000c910100000001091030000000109107000000010d10200000104c120000000000000110000001909200000000008410b0000000109103000000000a10000000314c4201000000000000400000204c92000000000000004000000000a1010000000000007
  | 6, 27 => 0xf000000000000f00000001091030000005909200000000000000b000000000000a00000000c0101000000000000200000000000120000000109103000000010910600000000c911100000000000000000000109101000000010910300000514c0201000000384120000000104402010000000000005000005000a20000000000c0105000000010510500000001091010000000000009000000000000c00000000000040000000000003000000000000b0000000041108000000000000e000005300a20100000000c4100
  | 6, 28 => 0x10d10200000000c9111000001050920000000000000110000053481200000000000000500000524402000000000109102000005300a201000000000000c00000001091010000000000011000000000000e0000000000012000000000000b0000000109105000000010910000000000c91010000000000002000000000000300000104402000000000000011000000000000f000000000000e000000000000b000000000000b00000000411040000000000004000005250020000000000000070000000000002000000000000b
  | 6, 29 => 0x1048120000000324c82010000000000006000000000000000000204c92010000040500200000000010d103000003150420000000000000130000000000004000000000a10000000544802000000000109103000000000e101000000004110100000001091060000000000006000000004110200000540412000000000041104000000000000a00000000121000000020480200000001050920000000204c92010000000109102000000010510700000104c9201000000000000f000005400a20000000001091070000000000000
  | 6, 30 => 0xc91110000000006100000000000000b00000510c9201000000000000b000000001210100000000c510500000000000040000053484200000004250820000000540812000000054484201000000000000b00000205092000000000000003000000010d102000000000000f00000104402000000000000006000000010d1030000000000007000000000000f0000000000002000000000a10000000000021010000000000011000000010910600000000411080000000109105000000000000e00000000000060000051480201
  | 6, 31 => 0xa000005350020000000000000020000000081103000000000000c0000053500200000000000000a0000051109200000000000000c000000000000400000000c9101000000000000b0000000000011000000000000f00000000000060000051480200000000000000a000005400a2000000043504200000000004110100000205092010000000000002000000000000200000000000000000000000005000000000000c000000000001200000000000070000000000002000000010d10300000001091040000000000005
  | 6, 32 => 0x11000000000000900000000000040000000000002000000000000c000001040220000000000c4104000000004110b000000000000b0000000000007000005400a200000000000000b000000000000b000000000000f0000000000002000005250020000000000000040000000109101000000010d1020000000000004000000000001400000001091040000000000003000000000000f00000000000040000051002200000000000000500000500c52000000054480200000005300a20100000000411000000000000003
  | 6, 33 => 0x109104000000000000c000000000001200000000000110000010440201000000000000600000000000070000053480200000000000000e00000000c11010000000000014000000000000e0000000041104000000000000f00000000000060000003909200000000000000400000000000030000000109104000000000000b00000000c9101000005100220000000001091040000041504200000000000000f0000020480200000000004110a00000105002000000052412200000000000000000000000000050000000000006
  | 6, 34 => 0xf000000010910400000000c9111000000010910200000504842000000000109106000000004010100000324c820100000214842010000000000011000000000000500000204c92010000000084100000000000000b0000000000005000000004110200000104812000000051109200000000000000c000000000000a0000000000003000000000000f000000000000c000005048420100000000c51110000000000011000000000001200000514802000000000109107000000000000200000104402000000000000003
  | 6, 35 => 0x42508200000001048120100000000000050000020509200000000000000e0000054041200000000000000a0000000000012000000004110100000000000000000000109107000000010910400000000000020000000109106000000010d103000000000000c00000424c9201000000000000b0000000000003000000000000c000000000000300000104c92010000000000004000000000000400000038412000000000105106000000000000400000104c1200000002148420000000000841000000050406200000000010d102
  | 6, 36 => 0x53041201000000000000f00000544802000000000109105000000000000700000001091030000000109104000000010910200000000c0101000000008410200000000000020000000081103000000000000400000000411020000042508200000004050020000000000c0100000000000000200000205092000000000000006000000000000b0000000000005000000000000200000000000110000000105106000000000000300000204c920100000000000030000000080100000000000000a00000000000110000000000004
  | 6, 37 => 0x411010000000000006000000000000b0000000000004000000000000c0000000000004000000000000f00000000000110000000000004000000000000200000000000070000052101200000000000000b000000000000500000535002000000000000014000005110920000000000811010000000000002000000000000900000000c910000000304c020100000510c920100000000c510f00000001051050000000000004000000010d102000000000000b00000001091010000000000011000000000000b0000000109105
  | 6, 38 => 0xc510f0000000000007000000000000b0000000000005000000000000400000000061010000000109102000000010910400000000000030000000081103000000000000f000000000000f000005348420000000000c91110000000081100000005148020000000000000030000000109101000000000000200000000c910c000000000000c00000105092000000000000005000000000000c00000000c91010000052402200000000010d102000005200220000000000c1100000005400a2000000010509201
  | 6, 39 => 0x500000000000040000000000004000000000000a0000004806200000005400a200000000010010000000000000070000000000007000000000000b00000001051050000000000004000000000000a00000000000040000000000012000000000000f000000010910700000104402010000050109200000000010d103000000584120000000535002000000000109104000000000000000000000411040000000000014000000000000b000000000000b000000000000b000000000000d000000000000b
  | 6, 40 => 0x40000000006100000000010910400000000c910100000544c82010000000000002000000010d102000000000000b00000000000110000000002101000000000000c0000000109102000000008010000000304c0201000000000000300000000c010100000514c0201000000010910600000000c5111000000000000200000000000020000000041104000000000000b0000000109101000000000000b00000000000020000010509200000000000000400000001001010000051002201000000000000f000000000000a
  | 6, 41 => 0x1100000000c510e000000000000b000000000000f00000000c5100000000000001400000000c9101000005448020000000000000110000000109105000000010d102000000000000f00000415042000000000000002000000000000e0000054484200000004050020000000000c010700000000c51110000053480200000005150020000000000000090000000000007000000000000f000000000000f000000000000d000000000000400000001091060000000000005000000000000b00000000000070000000109107
  | 6, 42 => 0x109102000000004110100000000c4101000000000000f000000004110000000000c0101000000000000f00000324c820100000214842000000000000006000000000000f00000000000040000000105105000000000000b00000000c510f0000000000014000000000000300000000000040000053500200000000000000f0000000000007000000000000c0000000000002000001044020000000000401010000050484200000000000210100000000c01010000010504200000000000000b0000000000004
  | 6, 43 => 0x10810000000205092010000051500200000000000000900000000811000000000000004000001050920100000001051060000000000004000000000000e000000000000e0000000000002000000000000f000000000000c000000000000800000504842000000000000006000000000000700000000c5111000000010d102000000000000b000000000000e0000000000006000000000000700000104c1200000000000000600000524c02010000000109107000000000000400000000c510e000000000000c0000000105107
  | 6, 44 => 0xc91010000010440200000000000000b0000000041102000005400a200000000000000200000000000040000050504200000000000000b0000000041102000000010d1020000020509201000000000000700000000000110000000000005000000000000300000000000030000000000007000000000000b000000000000f000000000001100000000c910100000001091010000000000011000000000000c000000000000f00000000000070000010402200000000000000e000000010910300000544c02010000000000007
  | 6, 45 => 0x424c92010000000084100000000000000700000001091040000000109103000005148020100000000c110100000000000130000000000001000000010d1020000000000004000000001210000000001091030000010440201000000010d103000000000000700000000000110000020509200000000010910200000000c511100000304c020100000540412000000000000005000004050020000000000000080000000000011000001050920000000058c12000000000000002000000010910100000205092000000000109105
  | 6, 46 => 0xf00000534802000000000000006000000000000c00000000c9100000000000000b000000000000f0000000000012000000000000b000000010d103000000000000b000000000000f0000051101200000000000000f000000000210000000000411020000000000002000000000000500000000000070000051480200000000004110600000000411010000000041108000000000000100000000000040000000000005000000000000200000511092000000000000005000000000000400000000000050000000002101
  | 6, 47 => 0x1091060000000000003000004250820000000205092000000000041106000000000a101000000000000e000000000000f000004050020000000000000030000050484200000000000000f00000515002000000000000002000000000000400000304c02010000041504200000000000000300000514c0201000000000000700000204c1200000000000000500000000c9101000000000000400000104c9201000000480a200000000010910100000544842000000000000014000000000001400000000000010000000000001
  | 6, 48 => 0x1000005448420000000028062000000053480200000000000000c00000000c410400000038022000000000000004000000480a200000000000000800000000c910100000511092000000010481201000000000000700000000000120000000000007000000010510700000305092000000000000004000000000000200000214842000000000109101000000000000f000000000000f000000000000700000000000020000000109107000000000000a000000000000400000504842000000000000004000000008510e
  | 6, 49 => 0x4000000010910600000104402000000050484200000000008510600000001091070000000000005000000000000400000000c41010000000000004000000000000f000000000000e0000021484200000000010110000000000c910100000000000070000000000001000000004110100000001091060000050504200000000000000600000415042000000000000004000000390920000000104812010000000000002000002050920100000001091020000054484201000000004110200000000c51110000000041102
  | 6, 50 => 0xb000000010d10200000534842000000000000011000000000000f0000050504200000000280620000000000c511100000000c91110000000000011000000000000100000000c510e000000010910700000000000030000054480201000000000610100000530412010000000000005000000010510700000214842000000000000003000000000000c0000000041101000000000000b000000010910600000105092010000000000011000000000000f00000001051070000010481200000000010d100000000000000b
  | 6, 51 => 0x535002000000000000004000000000000400000000c01070000000000002000000000000b0000000000002000000000000b000000000e10100000000c510600000000c91010000000000002000000010c10100000000000020000000109102000000000000a0000000000006000000000001100000000c910100000000000020000000000000000000000001400000544c8201000000000000400000000000110000000000012000000000000f00000000000040000054041200000000584120000000000000070000020509201
  | 6, 52 => 0x20000041504200000000000000600000534402000000000041102000000000000f00000000121010000000002101000005150020000000104812000000000109102000000000000c00000304c920000000205092000000000000004000001050920000000000000050000000109105000000000000e0000000000011000000000000f000000000000600000000000010000050508200000005250020000000000000040000000109106000000000000600000000000020000000041102000000004110e0000000084102
  | 6, 53 => 0x21010000051109200000000010510600000104812000000000041102000005448420000000000000040000000000006000000000000600000534842000000053480200000000000000c00000000c510700000000c910100000001091060000000000011000000000000e00000000000020000000041101000000010910500000000000000000000000014000000000000300000001001000000000000006000000000000c00000524c0200000000000000b000002048020000000000c911100000544802000000000000008
  | 6, 54 => 0x1051070000000041103000000000a100000000000000a0000050484200000005350020000000000c0107000000004110200000000c4100000000000000b0000000000007000000000000b0000051002201000000010d10300000324c8201000000000001100000204c920100000000000020000000109100000000000000c00000001091050000000000002000000000000b000000000000b000000010910600000000411020000000109107000000000000f0000000081101000000001210000000000021010000000000004
  | 6, 55 => 0x10481201000000004110600000000c110000000000c910c00000524c0201000000000000f000000000000b00000000000070000000000012000000000000400000000000020000000000005000000000000300000000000050000000000004000000000000f000000008510e000000000000a0000051002200000000000000700000535042000000000000007000005304120100000000000070000051480200000000000000f00000000000060000000000007000000000000400000009092000000000000006000000000000c
  | 6, 56 => 0x500000000000040000000041100000000000001100000530412010000000000007000000000000500000000000020000040500200000005150020000000000000060000000000006000000000000800000000000070000000000002000000000000b0000000000005000000010d10300000001091030000000000002000000010910500000205092000000000000014000000590820000000000c1101000000000000200000000061000000010481200000000000000f000002048020100000405002000000000000007
  | 6, 57 => 0x210100000000000070000000000011000000000000b0000053440200000000000000100000524c02010000000000003000000000210100000000000110000000000007000001050420000000000000030000004841200000000010510500000204802010000053480200000000000000c0000003909200000001044020000000001091020000000000004000003150420000000000c911100000305092000000000000005000000000001100000000000050000000000002000005404120000000105092000000000109101
  | 6, 58 => 0x8110100000000c110300000000000140000000000000000005448020000000104022000000052500200000000000000c00000000000030000010440200000000000000100000204802010000000000004000000000000200000514802000000000109101000000000000c000000000000c000000010910100000000000110000000000002000000000000700000000000050000000002100000000000001100000104402010000000000004000000000000f0000051002200000000000000700000204802000000000000002
  | 6, 59 => 0xa000000000000e000000000000c0000000041103000000010d103000000000000f0000040500200000000000000c00000104402000000051500200000000010d103000000000000f00000000c41010000000109103000000480e20000000000000080000000000003000000000000c00000000c410100000204802000000000000006000000010d102000000000001100000001051070000000109100000000000000f00000000c510500000000000000000053484200000000000e101000000000000f00000000c4101
  | 6, 60 => 0x10d10200000000000040000052500200000000000000300000000000020000000109106000000000000300000511092000000054480200000000000001200000000000010000010509201000000000000b00000424c920100000514802000000000000003000000000000700000000000070000000000001000000000000f000000000a100000000010010000000000000000000000109102000000000000f0000000000005000005404120000000000c51020000000000010000000008010000000000000040000053500200
  | 6, 61 => 0xf000000010910100000510c92010000020480200000000010d102000000004010100000000000030000000000000000000000000500000000c9111000005304120100000000000070000000000004000000380620000000000000040000000000011000000588020000000000000140000000000002000000000000f000000010810000000000841020000051002200000000010910100000000000070000000109102000000000001100000510022010000000041102000000010910200000000c51070000000000006
  | 6, 62 => 0x51480200000000000000200000000000140000000000007000000000000b0000000000002000000010910300000104812010000000000011000000000000b000000000000f000000000000a000000000000e00000524c02010000010509200000000000000f00000000000030000000000004000000000000e0000000000002000000000001100000511092000000000081103000000000000b0000000109103000000000000a00000000000040000000000004000005400a200000000000000e000000010d1020000000000007
  | 6, 63 => 0x7000000004110300000001091010000000109103000000000000500000000000040000000000004000000010910600000000000020000000000011000000000000200000000c11030000000084100000000000000d00000000000070000000000002000000000000b0000000000005000000000000f00000000c910c0000000105106000000010d10100000000c910c0000053480201000002048020100000000000040000000000011000000000000a000000000000c000000000000f000000010910700000000c9101
  | 6, 64 => 0x53484201000000000000400000000000030000042508200000000000000400000304c02010000000041104000000004110100000001091010000020509200000004050020000000524402000000000000011000000000000700000000411010000051500200000000000000700000000000080000000000005000000000210100000000c9111000005250020000000001041010000000000004000000000001100000524c0201000000000000c000000010910400000000c51020000000000001000000000000f000000000000b
  | 6, 65 => 0xf0000000000005000005348420100000000000030000000000005000000000000e00000000c510500000000000010000000000004000000000e100000000000000400000544802000000000000005000000000000e00000424c92010000000000011000000000000b0000000109101000000000a100000000004110b00000000000110000041504200000000590920000000000811010000020480200000000000000200000000000040000000000003000000000000100000000000070000000000013000000000000b
  | 6, 66 => 0x2148420100000000c0100000000000000b00000540412000000000000011000005040e200000000000000b0000000000012000000010910000000000000040000000000004000000000000c0000050484201000000000000e00000000000040000000006100000000000000800000000c5111000000010510700000000c91010000000109103000000004010100000424c9201000000000e100000000000000c0000000109100000001048120000000000411020000000000009000000000001100000314c42010000010481200
  | 6, 67 => 0x105105000000000001100000514802000000000105106000000004110200000105092000000000000002000000000000f000000010c10100000000c010100000000000080000000000003000000000000a000000010910300000001091070000000000014000000000000e000000000000c000005400a200000000010d102000000000000b00000000c010100000000000020000000000007000000000000f000005348420000000424c920100000001091060000000000014000000000000f0000004841200000000000000f
  | 6, 68 => 0x7000000000000f000000000000a0000010509201000000000000a0000052504200000000000001100000000411080000000000005000000000000200000000c51050000000000002000000000000400000000c5111000000010d102000000380a2000000000000004000004250820000000000c410400000000c5111000005348020000000000000060000010481200000000000000800000001091010000000109104000000000000700000001051050000053500200000002050920100000001091070000000000012
  | 6, 69 => 0x50000000000011000000010d102000000000000f0000000109103000001050920000000000000040000000041100000004250820000000000000000000020509200000000000000f00000000000020000000000004000005400a200000000284120000000001051070000000109101000000000000f00000000000040000000000004000000000000f0000000000014000005404120000000000000040000010481200000000000a10000000000000030000000000001000000000000f00000000000030000000000008
  | 6, 70 => 0x109107000000000000f00000000811030000000041101000000000000400000000c010700000000000010000051109200000000008410000000000000040000051002200000000000000300000000c41040000000000004000000000001400000000c5106000000000000400000000c510500000000c9101000005008520000000000000050000000000002000000000000400000000000140000000000001000000000000c0000000081101000000380a2000000000000004000005241220000000001051070000000081101
  | 6, 71 => 0x50406200000000000210000000000811000000000000003000000000000a000000000000100000000c510000000540c5200000000010910100000000000040000000041104000000000000200000000c1101000000010910300000000411030000000105105000000000000e00000000000040000000000006000000000000b000000000000f00000425082000000000000004000000000001100000001091000000000000002000000000000900000000000020000000000004000000000000300000000000040000053504200
  | 6, 72 => 0xf0000000000013000000010d10200000000c910100000000c51110000000000007000000000000a000000000000400000515002000000000000002000000000001400000000000110000000000006000000000000700000000000050000000000011000000000000f0000000000012000000000000500000000000110000010440200000000010d103000000000000200000000000110000021484200000000004110b0000000000002000000010d10200000000000030000000000006000000000000500000514c0201
  | 6, 73 => 0x140000000000001000000010d10300000000000030000000000001000000000000f0000052500200000000000000600000000000090000000000004000000000000b0000000000003000000000001100000000c910100000511092000000000000003000000000000b0000042504200000001048120000000000c9111000005100220000000000000060000000000011000000000000b00000000c41040000000000004000000000000a0000000000000000000010d102000000000000e0000000000006000000000000e
  | 6, 74 => 0xc000000000a100000000000000b000000000000f00000425082000000000000004000000000000b0000020509200000000000000e00000204802000000000000006000000000000700000314c4201000000010910300000544842000000053480200000000000000f000000000000c000000000000400000001091020000054041200000000000000f00000000c510700000544c820100000000000010000000109102000005400a200000000000000300000000000140000000000004000000000000300000000c510e
  | 6, 75 => 0x2841200000005110920000000000411030000000000012000000000000200000000411000000000000005000000000000b000000000e10100000000c5111000000000000b000000000000c0000000002101000000004110e00000534842000000000000007000000010910600000000000020000050484200000000000000a0000010509200000000000000400000000c410400000000000120000000000012000000000e1000000000041101000000000000600000001091050000000000001000000000000a000000000000f
  | 6, 76 => 0xc911100000000000020000000000002000000000000b0000053480201000000000000f000000000000500000204802000000000000002000000010910200000205092000000000109101000001048120000000001051070000053500200000000000000100000000000060000000000005000000000000b00000000c9101000000010910300000000000060000000000003000000010410000000000851000000000000004000000000000600000525002000000000000003000000010d10300000205092010000000109106
  | 6, 77 => 0xf000000010d1030000000000004000000000000b000000000000900000001081000000000100100000000000000400000028412000000000000004000005400a20000000000c511100000000c91050000000000005000000000000a000000000001100000001091050000000109104000000010d10200000000c410400000425082000000005841200000000010910500000000000050000000000006000000000000100000000000020000000000000000000000000c000002050920000000544c0201000000000000a
  | 6, 78 => 0x5400a200000000000000700000511092000000000000006000005100220000000000000140000000000006
  | 7, 0 => 0xa1000000000101100000000000000600000000c910100000000c9101000000000000500000000c11000000000000014000000000000b000000000e101000000000000300000000000050000000000004000000004110000000000021000000000000007000000000000f00000000c81010000000041100000000000610000000000000010000000000001000000000000100000000000070000000012100000000004110000000000411010000000006100000000010d100000000010110000000000000010000000006100
  | 7, 1 => 0x10010000000000000030000000006101000000000000f0000000000001000000001210000000000000030000000000003000000000e10100000000121000000000081100000000000000b0000000002100000000004110000000000c91000000000108100000000000000400000000c010100000000811000000000000005000000000a10000000001051000000000000005000000000000200000001091000000000002100000000008110000000000121000000000006100000000000001100000001091000000000000001
  | 7, 2 => 0x300000001081000000000041100000000000a100000000000000200000000061010000000000006000000000000600000000811000000000000011000000000000500000000c41010000000109100000000008510100000000000040000000006100000000000000f000000000000c0000000041101000000000000b000000000000e0000000084100000000000000f0000000006101000000000000f0000000080100000000004010000000000000030000000101100000000000000c0000000000000000000000000b
  | 7, 3 => 0x50000000000004000000000000100000000000050000000002100000000000000700000000c11000000000000005000000008010000000000000070000000000004000000000000f0000000000004000000004110000000001011000000000002100000000004110100000000c91010000000000006000000000000b00000000000040000000100100000000000000700000001041000000000012100000000000000200000000000000000000000005000000000000b000000010910000000000000070000000006100
  | 7, 4 => 0xc1100000000000000500000000000020000000000004000000000000f000000000a100000000000000400000000000020000000109100000000000000c000000000001400000000c91010000000000003000000000000f000000000000300000000000000000000000007000000000000b00000001051000000000109100000000000a101000000000210000000000c01010000000100100000000000000a000000000000200000000000040000000000005000000000a100000000000610100000000000040000000000007
  | 7, 5 => 0x101100000000000000100000000000000000000108100000000000000f00000000000110000000085100000000008110000000000c1100000000000e100000000000000f0000000000004000000010510000000000000020000000002100000000000000e00000000000050000000000003000000008410000000000000040000000000005000000000000200000000c5100000000000000200000000401000000000100100000000000a10000000000c01010000000000001000000000000b000000010d1000000000109101
  | 7, 6 => 0xb000000000610000000000c5100000000000e10000000000000040000000000001000000000000300000000121000000000041101000000000a101000000000210000000000000070000000000003000000000000700000000000040000000000006000000008410000000000000050000000080100000000000000400000000401000000000000006000000010d100000000004110100000000c9100000000000000600000000841000000000000003000000000a100000000000000300000001091000000000000001
  | 7, 7 => 0x400000000c5100000000000001100000000000030000000012100000000000000e0000000000002000000000000e0000000006100000000000000300000000000010000000002101000000000000100000001051000000000002100000000000a100000000000a101000000000000a0000000108100000000000000100000000000010000000104100000000000000e00000000000050000000085100000000000a1000000000081100000000000e10100000000000030000000000003000000010510000000000c1100
  | 7, 8 => 0x20000000000002000000010910000000000000110000000002100000000000610000000000000000000000000006000000010910100000001001000000000040100000000010d1000000000000003000000000000f0000000000007000000010d1000000000000006000000008410000000000000060000000000005000000004010000000000000040000000000002000000000000200000001091000000000041100000000000000b0000000000005000000000000f00000000000070000000000002000000000000f
  | 7, 9 => 0x200000000000110000000000003000000000a101000000008010100000000000010000000000007000000000000f000000000001100000000c410100000000000000000000085101000000000000300000001001000000000000002000000000610000000000000110000000108100000000000000700000000811000000000041100000000010910000000000c81010000000000005000000000000f00000000000050000000000005000000008110100000000c1101000000000000300000000c5100000000000a100
  | 7, 10 => 0x1100000000000050000000000006000000000000100000000000110000000100100000000000e10000000000c510000000000000010000000000003000000000000100000000061000000000085100000000000000500000000000040000000000006000000000000e000000004110000000000000040000000000002000000000000c000000001210000000001011000000000109100000000000000b0000000000005000000000000700000000801000000000000002000000010410000000000c91000000000085100
  | 7, 11 => 0xa100000000000000100000000000070000000000001000000000000200000000021000000000000006000000000a10000000000c41010000000104100000000008510100000000801000000000000002000000000000f000000000000700000000411000000000000007000000001210000000001091000000000000002000000000000e000000000000600000000000060000000006100000000008410000000001041000000000085100000000000000200000000000040000000000005000000000000b0000000000002
  | 7, 12 => 0x10410000000000411010000000085100000000000a101000000000000700000000c4101000000008510100000000061000000000000004000000001210000000000000000000000105100000000000000f0000000109100000000000000100000000c91000000000000004000000000000e0000000000002000000000001100000000c5100000000010d100000000000000c000000000000200000000000050000000000004000000000000f000000000a1000000000000003000000000001400000000000030000000000000
  | 7, 13 => 0x801000000000000011000000001210000000000000040000000040100000000000000600000000000030000000084101000000000e101000000000e1010000000040101000000000000500000000c910000000001081000000000000000000000000000b00000000811000000000101100000000000000200000000c9101000000000001100000000000070000000000002000000000000b000000000000000000000411000000000100100000000000a10000000000c5101000000000210100000001081000000000000005
  | 7, 14 => 0x2100000000000000c00000000c5100000000000610000000000411000000000000007000000000000700000000000010000000041101000000000001100000000061010000000000002000000000000f0000000000006000000000000c00000000000020000000002100000000000000f000000000000400000000000040000000006100000000000000f000000000000b000000010810000000000000020000000041100000000000210100000000121000000000000004000000000210100000000411000000000012100
  | 7, 15 => 0x210000000000c11010000000041101000000000000600000000000060000000000005000000000000400000000c91000000000101100000000000000c00000000000040000000000003000000000000700000000000070000000041100000000000000f0000000000007000000000000000000000000020000000000001000000000000b000000000a100000000001210000000000000010000000000007000000000000400000000000050000000041101000000000000b000000000000b00000000000040000000000006
  | 7, 16 => 0x200000000c1100000000000e100000000000000400000000c01010000000080100000000000000300000000000020000000000011000000000000e0000000002101000000010d10000000000000110000000109100000000000000400000000c5100000000000000700000000000000000000006101000000010110000000000c91010000000000006000000000e101000000000000300000000000060000000108100000000000000200000000811000000000000003000000000000100000000411000000000000001
  | 7, 17 => 0x1100000000801000000000000004000000000000b0000000000001000000000000b0000000002100000000010110000000000000060000000002101000000010510000000000000010000000104100000000000210000000000000060000000000004000000008510000000000c5101000000010d100000000000001100000000000010000000108100000000000a1000000000081100000000000000700000001001000000000012100000000000000300000000000030000000000002000000000e10100000000c9101
  | 7, 18 => 0x400000000c110000000000c5100000000000000b0000000000007000000000000c000000000000200000000851010000000104100000000000000200000000851000000000000011000000000000a00000000841000000000012100000000000610100000000401000000000109100000000000000300000000c11010000000080100000000000000700000000000030000000000002000000000e1000000000000005000000000000400000000000060000000000001000000000e10100000000c51000000000000003
  | 7, 19 => 0xf00000000c11000000000002101000000000000b0000000000002000000000000e0000000000003000000000210100000000000040000000000004000000000a10100000000000040000000000002000000000a1000000000000004000000000000200000000000010000000108100000000000610000000000811000000000000002000000000a1010000000000002000000000000b0000000101100000000010d10000000000c110100000000000020000000000003000000004110100000000000070000000105100
  | 7, 20 => 0x104100000000008510000000000c1100000000000000f000000000000b0000000012100000000000000f000000000000300000000841010000000000006000000000000e00000000401010000000109100000000000000c00000000000020000000041100000000000000c000000000e100000000000000f00000000000000000000105100000000000000c00000000000050000000002100000000010d1000000000000002000000000000f0000000080100000000000a10000000000c510100000000000010000000041100
  | 7, 21 => 0x500000000000000000000000011000000001210000000000061000000000000003000000000a101000000000000400000000411000000000000006000000001210000000000000010000000000005000000000000500000000000050000000000011000000000000200000001051000000000000001000000010910000000000000020000000002100000000000000300000000000030000000100100000000000000600000000000060000000000005000000000a1000000000084100000000004010000000000c4101
  | 7, 22 => 0xa10100000000061000000000000001000000000000200000000c11000000000000007000000000000600000000000010000000000001000000000000500000000000020000000000006000000000000b000000000000c000000010d1000000000041100000000008410000000000000040000000040100000000000000100000000000050000000000001000000010d100000000000000700000000c510100000000000010000000002100000000000000500000001001000000000000003000000000210100000000c9100
  | 7, 23 => 0x100100000000000000600000001011000000000000002000000000a1000000000000001000000000000c000000000000b000000000000700000000411000000000000006000000000000400000000021000000000101100000000000000b0000000109100000000000000c0000000105100000000008410100000000c510100000000061000000000000003000000000210000000000401010000000000004000000000000b0000000002101000000000000c0000000012100000000000a10000000000c51000000000000004
  | 7, 24 => 0x40000000000006000000000000600000000c41010000000085101000000000000500000000121000000000000003000000010910100000001041000000000000002000000000000c000000000e10000000000000060000000000003000000010910000000001091000000000041100000000000000100000000000020000000000006000000001210000000000c910000000000811000000000000001000000000000400000000841000000000040100000000008410100000000c910100000000000040000000040101
  | 7, 25 => 0x210000000000c110000000000000060000000000003000000004110000000000801010000000000003000000000610000000001091000000000000000000000000000e000000000a10000000000061000000000012100000000000a10100000000000050000000006100000000000000f000000000000100000000061010000000000006000000000000f00000000c8101000000000000c00000000000110000000104100000000008110100000000851000000000100100000000010110000000000000060000000000003
  | 7, 26 => 0x4000000000000f0000000109100000000008410000000000000020000000000002000000000610000000000000070000000000011000000000000200000001091000000000000004000000000000500000000061000000000000001000000000000100000000000020000000000004000000000a100000000000e100000000000e100000000004110000000000c910100000000000010000000000001000000000000200000000061000000000000000000000000000400000000c910000000000000010000000000004
  | 7, 27 => 0x110000000041100000000000a1000000000105100000000000a100000000000001100000000021000000000000004000000000000400000000000050000000006101000000000000300000000c11010000000000006000000000a100000000000000c0000000101100000000000a100000000000000100000000c110000000000000030000000000004000000008410100000001001000000000000002000000008510000000001091000000000000003000000000000000000000c9101000000000000b00000000c5100
  | 7, 28 => 0xe101000000000000e000000000000a00000000000020000000105100000000000210000000000c9100000000000e1000000000000003000000000a10000000000000040000000084100000000004010000000000000000000000000000000000000000300000000c110000000000061000000000000006000000004110000000000061010000000000001000000000000700000000000010000000041100000000000000b00000000000040000000000001000000000000c000000004110100000000000010000000012100
  | 7, 29 => 0x11000000000e101000000000000b00000000000110000000084100000000000210000000000401000000000000004000000000000e0000000000004000000000000100000000c51000000000000004000000000a1000000000002101000000000000500000001081000000000081100000000000000300000000000110000000012100000000000000b0000000000005000000000000500000000000040000000000005000000000001400000001091000000000000007000000010410000000000851000000000000006
  | 7, 30 => 0xc510000000000c1101000000000a1000000000000006000000000000b00000000000040000000000002000000000610100000000c1100000000000000300000000c5100000000000000600000000000010000000000002000000000000b000000000000200000000000040000000000006000000000000b00000000000020000000000005000000000000f000000000000f00000000000040000000080100000000000000e000000000e100000000000000e00000000c11000000000040101000000000000200000000c9100
  | 7, 31 => 0x84100000000000000200000000c910100000000401000000000000007000000000000100000000c8101000000000000300000000811010000000000003000000000000200000000000040000000000002000000010410000000000851000000000109100000000000000300000000c9100000000008010100000000811010000000109101000000000000100000000000050000000000004000000000000500000000000050000000000007000000010510000000001011000000000041101000000000e1000000000002100
  | 7, 32 => 0xc000000000000f000000000e1010000000000004000000000610000000000801000000000000001000000010910000000000c510000000000000020000000104100000000000000f0000000085100000000000000c00000000c01010000000000001000000000000100000000801010000000000001000000010d10000000000000010000000000003000000000000f000000000000f00000000411000000000000011000000000e10000000000801000000000108100000000000000000000000000070000000081100
  | 7, 33 => 0x1000000000a100000000001210000000000000060000000000000000000000610000000000c810100000000801000000000081101000000000000200000000000040000000000011000000000000b000000000000700000001041000000000002100000000000000100000000000070000000000006000000010910100000000000050000000000005000000000000000000001081000000000012100000000000000b000000000000f0000000081100000000000000f00000000000040000000000002
  | 7, 34 => 0xc81010000000000006000000000a1000000000104100000000008510000000000811010000000002101000000000000400000000000030000000041100000000000000100000000000010000000000002000000000000700000000c110000000000801010000000000011000000000a101000000000000e0000000000004000000000000300000000000020000000000002000000000000f0000000000007000000010910100000000000070000000000001000000000e100000000000000f00000000000060000000000011
  | 7, 35 => 0x411000000000084101000000000000400000000401010000000000002000000000000300000000000050000000000005000000000000c00000000801000000000041100000000000000c0000000080101000000000000000000001011000000000000001000000000000e000000010910000000000000070000000000011000000000000100000001051000000000006100000000010d10000000000021000000000000002000000000a10100000000000040000000108100000000000000300000000c51010000000081100
  | 7, 36 => 0x20000000100100000000000000100000000000020000000012100000000000000300000000121000000000000004000000000000f000000000000300000000000010000000000011000000000000300000000000020000000000006000000000e1010000000006100000000004010000000001091000000000002100000000010d100000000000001100000000000060000000000004000000000000e00000000841000000000000001000000000000700000000c9101000000004010000000000c91000000000012100
  | 7, 37 => 0xc0000000000001000000000000700000000061010000000000003000000000000100000000000040000000000002000000000000700000000c910000000000c0101000000000000200000000021000000000000004000000000000100000000c91000000000000005
  | 8, 0 => 0x10000000000001000000000000000000000000000000000000001000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_n9 roots_n9 8 s ws hint
  | 1 => checkCutEntry dom_n13 roots_n13 7 s ws hint
  | 2 => checkCutEntry dom_n15 roots_n15 6 s ws hint
  | 3 => checkCutEntry dom_n17 roots_n17 6 s ws hint
  | 4 => checkCutEntry dom_n19 roots_n19 6 s ws hint
  | 5 => checkCutEntry dom_n20 roots_n20 6 s ws hint
  | 6 => checkCutEntry dom_n21 roots_n21 6 s ws hint
  | 7 => checkCutEntry dom_n22 roots_n22 6 s ws hint
  | 8 => checkCutEntry dom_n1 roots_n1 5 s ws hint
  | 9 => checkCutEntry dom_n3 roots_n3 5 s ws hint
  | 10 => checkCutEntry dom_n5 roots_n5 5 s ws hint
  | 11 => checkCutEntry dom_n11 roots_n11 5 s ws hint
  | 12 => checkCutEntry dom_n14 roots_n14 5 s ws hint
  | 13 => checkCutEntry dom_n7 roots_n7 5 s ws hint
  | 14 => checkCutEntry dom_n12 roots_n12 5 s ws hint
  | 15 => checkCutEntry dom_n18 roots_n18 5 s ws hint
  | 16 => checkCutEntry dom_n8 roots_n8 5 s ws hint
  | 17 => checkCutEntry dom_n16 roots_n16 5 s ws hint
  | 18 => checkCutEntry dom_n23 roots_n23 5 s ws hint
  | 19 => checkCutEntry dom_n4 roots_n4 4 s ws hint
  | 20 => checkCutEntry dom_n10 roots_n10 4 s ws hint
  | 21 => checkCutEntry dom_n2 roots_n2 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n9 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n20 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n5 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n14 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n12 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n18 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n10 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n2 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_16 : ∀ i, 16 ≤ i → i < 17 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 16 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 17 → Z 3 i = true := (range_split z3_0 z3_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 33 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 33 → Z 4 i = true := (range_split (range_split z4_0 z4_16) z4_32)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 80 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) z5_32) z5_48) z5_64)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_272 : ∀ i, 272 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 290 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 288 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 290 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) z6_32) z6_48) z6_64) z6_80) z6_96) z6_112) z6_128) z6_144) z6_160) z6_176) z6_192) z6_208) z6_224) z6_240) z6_256) z6_272) z6_288)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 195 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 192 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 195 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) z7_32) z7_48) z7_64) z7_80) z7_96) z7_112) z7_128) z7_144) z7_160) z7_176) z7_192)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 29 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 29 → Z 8 i = true := (range_split z8_0 z8_16)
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
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 10 := S_63.noCircuit


def pt6 (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val
theorem roots_63_bits : ∀ r : Fin 64, roots_63.map (·.testBit r.val) = List.ofFn (pt6 r.val) := by decide +kernel
theorem dom_63_lt : ∀ r : Fin 64, dom_63.testBit r.val = true := by decide +kernel
theorem lower_to_circuit6 (f : (Fin 6 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 64, T.testBit r.val = f (pt6 r.val))
    (hncT : ¬ IsConst dom_63 T)
    (hlow : Lower dom_63 roots_63 T lb) :
    ∀ t : ℕ, HasCircuitSize 6 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = T &&& dom_63 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 64
    · rw [dom_63_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_63_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt6 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : dom_63.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have h64 : dom_63 < 2 ^ 64 := by decide
        exact lt_of_lt_of_le h64 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = T &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws63 : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hws63
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega


def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 14]⟩], 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369895817296935648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18369895817296935648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369895817296935648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18369895817296935648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_63

end PEqualNP.Outside.V_meta_77851__k10_aux

open PEqualNP.Outside.V_meta_77851__k10_aux in
theorem PEqualNP.Outside.V_meta_77851__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369895817296935648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369895817296935648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨upper, lower⟩
