import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114442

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
def dom : Nat := 0x8080808080808080000000000000000
def goal : Nat := 0x8080800080000000000000000000000
def roots : List Nat := [338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (75, 91), (75, 107), (83, 91), (83, 115), (99, 107), (99, 115), (67, 91), (67, 107), (67, 115), (75, 123), (83, 123), (99, 123),
  (67, 123)]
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
end Restriction0
namespace Restriction1
def dom : Nat := 0x88888888888888880000000000000000
def goal : Nat := 0x88888880888080800000000000000000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(170808403787765189493924574548358856704, 67, 71)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction1
namespace Restriction2
def dom : Nat := 0x8080808080808080808080808080808
def goal : Nat := 0x8080800080000000800080008000000
def roots : List Nat := [338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(10675525236735324343370285909272428544, 51, 115)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction2
namespace Restriction3
def dom : Nat := 0xa0a0a0a0a0a0a0a0000000000000000
def goal : Nat := 0xa080a000a0000000000000000000000
def roots : List Nat := [272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xcccccccccccccccc, 62)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction2.lower
end Restriction3
namespace Restriction4
def dom : Nat := 0xaaaa0000aaaa0000000000000000
def goal : Nat := 0xaa800000a0800000000000000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (67, 71), (69, 71), (69, 77), (73, 77), (73, 105), (75, 79), (75, 107), (97, 105), (99, 103), (99, 107), (101, 103), (101, 109),
  (65, 71), (65, 77), (65, 79), (65, 103), (65, 105), (65, 107), (65, 109), (67, 111), (69, 111), (73, 111), (75, 111), (97, 111),
  (99, 111), (101, 111), (65, 111)]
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
end Restriction4
namespace Restriction5
def dom : Nat := 0xaaaaaaaa0000000000000000
def goal : Nat := 0xaa80a0800000000000000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction4.lower
end Restriction5
namespace Restriction6
def dom : Nat := 0xaaaaaaaaaaaaaaaa0000000000000000
def goal : Nat := 0xaa88aa80aa80a0800000000000000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (67, 71), (69, 71), (69, 77), (73, 77), (73, 89), (73, 105), (75, 79), (75, 91), (75, 107), (81, 89), (83, 87), (83, 91),
  (83, 115), (85, 87), (85, 93), (97, 105), (99, 103), (99, 107), (99, 115), (101, 103), (101, 109), (113, 115), (113, 121), (117, 119),
  (117, 125), (65, 71), (65, 77), (65, 79), (65, 87), (65, 89), (65, 91), (65, 93), (65, 103), (65, 105), (65, 107), (65, 109),
  (65, 115), (65, 119), (65, 121), (65, 125), (67, 127), (69, 127), (73, 127), (75, 127), (81, 127), (83, 127), (85, 127), (97, 127),
  (99, 127), (101, 127), (113, 127), (117, 127), (65, 127)]
def dictW : Nat → Nat
  | 0 => 0xaaaaaaaa000000000000000000000000aaaa0000aaaa00000000000000000000aa00aa00aa00aa000000000000000000a0a0a0a0a0a0a0a000000000000000008888888888888888000000000000000000aa00aa00aa00aa00000000000000000088008800880088000000000000000000000000aaaaaaaa0000000000000000
  | 1 => 0xaaaaaaaaaaaa00000000000000000000aaaaaaaaaa00aa000000000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x948000038ee0ffcffffffff81c24200000e380307ffffe007fff
  | 1 => 0x7c00000ffc00031c0000781f80001800000003f0a420001986006
  | 2 => 0x1fe00003fffc00f8c0001ff81f8
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xfff9aad579ee18000c44ab4d00c00062255a680600000fe006edf
  | 1 => 0xfffff80ffc8907fffc3c791fa43fff9ddaa597f9fffa99f99644f
  | 2 => 0x3fffffe3ffff61fffffedffdbfc
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 4, 0 => 0x765415
  | 5, 0 => 0x76543269765436076432506543058765436
  | 6, 0 => 0x765435
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 4, 0 => 0x19e10eff
  | 5, 0 => 0xfb1877f4e47d1aa6a9b21cba565c6ad5083447a4
  | 6, 0 => 0xe4bd492f
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xe4bd492f48e22ac23b226b7d3889b69f
  | 5, 0 => 0xe4bd492fd3b032e1b84012e6b661c666a8c06b7da53347cc92a35e638ea935db8b544fde85fe85d87554f1e8429b1e78369dce712bd8ce80292d9b4c125aeedb107a390209f72e11046481cd021a1bcf
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x2b
  | 5, 0 => 0x491507420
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
def facts : List SliceFact := [(Restriction1.dom, Restriction1.roots, Restriction1.goal, 5), (Restriction3.dom, Restriction3.roots, Restriction3.goal, 5), (Restriction4.dom, Restriction4.roots, Restriction4.goal, 4), (Restriction5.dom, Restriction5.roots, Restriction5.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 10, 4, 128, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xffff000000000000ffff0000, 16)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction1.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction3.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction4.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction5.lower⟩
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
end Restriction6
namespace Restriction7
def dom : Nat := 0x88888888888888888888888888888888
def goal : Nat := 0x88888880888080808880888088808080
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(170808403787765189503184116671632670848, 3, 7)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction2.lower)
end Restriction7
namespace Restriction8
def dom : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def goal : Nat := 0xa080a000a0000000a000a000a000000
def roots : List Nat := [272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(10675525236735324343949007291977041928, 113, 115)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction2.lower)
end Restriction8
namespace Restriction9
def dom : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa
def goal : Nat := 0xaa800000a0800000aa8000008080
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(3461478421054147158042305500282880, 13, 77)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction4.lower)
end Restriction9
namespace Restriction10
def dom : Nat := 0xaaaaaaaa00000000aaaaaaaa
def goal : Nat := 0xaa80a08000000000aa808080
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction9.lower
end Restriction10
namespace Restriction11
def dom : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def goal : Nat := 0xaa88aa80aa80a080aa80aa80aa808080
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (3, 7), (5, 7), (9, 25), (9, 41), (11, 15), (11, 27), (11, 43), (13, 15), (13, 29), (13, 45), (13, 77), (17, 25),
  (19, 23), (19, 27), (21, 23), (21, 29), (33, 41), (35, 39), (35, 43), (37, 39), (37, 45), (49, 57), (51, 55), (51, 59),
  (51, 115), (53, 55), (53, 61), (67, 71), (69, 71), (69, 77), (73, 77), (73, 89), (73, 105), (75, 79), (75, 91), (75, 107),
  (81, 89), (83, 87), (83, 91), (83, 115), (85, 87), (85, 93), (97, 105), (99, 103), (99, 107), (99, 115), (101, 103), (101, 109),
  (113, 115), (113, 121), (117, 119), (117, 125), (1, 7), (1, 15), (1, 23), (1, 25), (1, 27), (1, 29), (1, 39), (1, 41),
  (1, 43), (1, 45), (1, 55), (1, 57), (1, 59), (1, 61), (1, 71), (1, 77), (1, 79), (1, 87), (1, 89), (1, 91),
  (1, 93), (1, 103), (1, 105), (1, 107), (1, 109), (1, 115), (1, 119), (1, 121), (1, 125), (3, 127), (5, 127), (9, 127),
  (11, 127), (13, 127), (17, 127), (19, 127), (21, 127), (33, 127), (35, 127), (37, 127), (49, 127), (51, 127), (53, 127), (67, 127),
  (69, 127), (73, 127), (75, 127), (81, 127), (83, 127), (85, 127), (97, 127), (99, 127), (101, 127), (113, 127), (117, 127), (1, 127)]
def dictW : Nat → Nat
  | 0 => 0xa000a000a000a000a000a000a000a0000aaaa0000aaaa0000aaaa0000aaaa00000a0a00000a0a00000a0a00000a0a000000aa000000aa000000aa000000aa00000000aaaaaaaa00000000aaaaaaaa00000000aa00aa0000000000aa00aa0000000000888888880000000088888888000000000000aaaa000000000000aaaa
  | 1 => 0x880088008800880088008800880088008088808880888088808880888088808822aa22aa22aa22aa22aa22aa22aa22aa22aa22aa22aa22aa0000000000000000222222222222222222222222222222220a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a00aa00aa00aa00aa00aa00aa00aa00aa00880088008800880088008800880088
  | 2 => 0x8888888888880000888888888888000088888888880088008888888888008800888888888080808088888888808080808888888088888880888888808888888088888080888880808888808088888080888880808080808088888080808080808888000088880000888800008888000088808880888088808880888088808880
  | 3 => 0xa8a8a0a0a8a8a0a0a8a8a0a0a8a8a0a0a8a8a0a0a8a8a0a00000000000000000a8a0a8a0a8a0a8a0a8a0a8a0a8a0a8a0a0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa0000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a08888888888888888888888888888888888888888888880808888888888888080
  | 4 => 0xaa88aa00aa88aa00aa88aa00aa88aa00aa88aa00aa88aa000000000000000000aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00a000aa00aa00aa00a000aa00aa00aa000000aa00aa00aa000000aa00aa0000000000aa00aa0000000000aa00a000aa00a000aa00a000aa00a000aa000000aa000000aa000000aa000000
  | 5 => 0xaaaaa0a0a0a0a0a00000000000000000aaaa8800aaaa8800aaaa8800aaaa8800aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aa000000aaaa0000aa000000aaaa000000000000aaaa000000000000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a0a0aaa0aaa0aaa0a0a0aaa0aaa0a0a0a0a0aaa0aaa0a0a0a0a0
  | 6 => 0xaaaaaa00aaaa0000aaaaaa00aaaa0000aaaaaa00aa00aa00aaaaaa00aa00aa00aaaaaa00aa00aa000000000000000000aaaaaa00aa000000aaaaaa00aa000000aaaaaa0000000000aaaaaa0000000000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a00000000000000000aaaaa0a0a0a0a0a0aaaaa0a0a0a0a0a0
  | 7 => 0xaaaaaaaaa0a0a0a00000000000000000aaaaaaaa88880000aaaaaaaa88880000aaaaaaaa00aa00aaaaaaaaaa00aa00aaaaaaaaaa000000aaaaaaaaaa000000aaaaaaaaaa00000000aaaaaaaa00000000aaaaaaa0aaaaaaa00000000000000000aaaaaa00aaaaaa00aaaaaa00aaaaaa00aaaaaa00aaaaaa000000000000000000
  | 8 => 0xaaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a00000000000000000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaaa0aaa0aaaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaaaaaaa00aa000000000000000000aaaaaaaaaa000000aaaaaaaaaa000000aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0
  | 9 => 0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaa00aaaaaaaaaaaaaa00aaaaaaaaaaaaaa000000000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x83f81fffffffff003fff800ffff006003800000000000fc00007fc01480920000000000ee08003071807803ffffffff0000ff80007ff
  | 1 => 0xad8b6c3fffffff33cf009e738019c78e3ffffffff0fc0ff81f07ff8c6861bfffffff03c0fc807007d9c18e07fffffff0fc00381f0003
  | 2 => 0xf6b5b6dffffffffc711f639cf8eadeb6dbfffffff33cffc9e7387dff9ffc7fffffffffff03ffff803090a4820000000038e009c63001
  | 3 => 0x4001000000000000e00000070090a4820000000038e009c63001ffbffeffffffffffff1ffffff8f7fb80000000000ffff1f8000000
  | 4 => 0x1020800000000000e001c03000000200000000000000001c0000001020800000000000e001c03000004001000000000000e00000070
  | 5 => 0x9024800000000038e001c63000084241000000000380e01c60070080240000000000380001c6000001420900000000000ee01c03070
  | 6 => 0x7f980000000000ffff03800000052149240000000cc3003618c782094a4920000000038ee09c6307109024800000000038e001c63000
  | 7 => 0x53169a40000000cc3e037d8f78253100000000000cc3e03000000052549340000000cc30e3618c7f2ff9ffe7fffffffffff03fffff83
  | 8 => 0x2000000000000000000780000000000000000000000000000
  | 9 => 0x1620b80000000000efc1c037fc01600000000000000efc0000000006003800000000000fc00007fc000002000000000000000000780
  | 10 => 0x60070000000000f000007e00000527493c0000000cc30ff618c7fe52149240000000cc3003618c78252149240000000cc3003618c782
  | 11 => 0x72100000000000fc3003000000063c71d00000000f03fe07e0f87063871c00000000f03f007e0f80060070000000000f000007e00000
  | 12 => 0x60070000000000f000007e0000073979e40000000fc3f037f8ff8273900000000000fc3f03000000072179240000000fc30037f8c782
  | 13 => 0x63871c00000000f03f007e0f80060670380000000f000fc7e007fc60600000000000f000fc000000060070000000000f000007e00000
  | 14 => 0x7c07e000000000ffc0007ff000073f00000000000fc3fff000000063e71f80000000f03ffc7e0fffc63e00000000000f03ffc0000000
  | 15 => 0x7e100000000000fff00300000007d07e800000000ffce007ff3000ff9ffc7fffffffffff03ffff803fc1fe07fffffffffc003fff0003
  | 16 => 0x7c67e380000000ffc0fc7ff07fc7c600000000000ffc0fc00000007c07e000000000ffc0007ff00007e17f240000000fff0037ffc782
  | 17 => 0x7f97fe40000000ffff037ffff827f900000000000ffff0300000007f87fc00000000ffff007fff8007e77f3c0000000fff0ff7ffc7fe
  | 18 => 0x7ff80000000000ffffff80000007fe7ff80000000fffffc7fffffc7fe00000000000fffffc0000000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x1fc03f00376f800fdb7000000001d803a00256e000adb4000000000b401700166180070b30000000001c0030000278000493
  | 1 => 0x2000000120800100000000000001e1c3c30dc0b781f06db00000000c0018001409000500480000000020404104800180a0003
  | 2 => 0x1954aaa8a8611e4318f0c0000000acc1998334dd81a5286c00000006224445569a01b4a500300000006224445569a01b4a5003
  | 3 => 0xffffffe08911120104e008420f0ffffffe6234447569a21b4a50930000001f76eeedfefb1ff7bdf0f0000001f76c000fefb1f9000400
  | 4 => 0xffffffe62b5457569e61bca70b3ffffffe6235447569a21bca5093ffffffe60a1414521e403c07020ffffffe4ab55574596e1ace70f3
  | 5 => 0xffffffe6aa1554579ec03ce7060ffffffe6a91552578ce03ce20f0ffffffe6a35547579aa1bce50d3ffffffe6ab5557579ee1bce70f3
  | 6 => 0xfffffff733c000deba279000400fffffff533e667ccb227e5ad793ffffffe6ab5557579ee1bce70f3ffffffe6ab5557579ee1bce70f3
  | 7 => 0xfffffff73bf677debe67fdaf7b3fffffff73bc000debe679000400fffffff5bbf777cdb6e7edef7f3fffffff733e667deba27f5ad793
  | 8 => 0xfffffff9dc3bb8a965d84b5ab6cfffffff9c03b80a940904b50248fffffff91dba3aa8256e4b0afb4fffffff81c3838a025484a0a924
  | 9 => 0xffffffffdfbfbefb7ffe7f5fffcffffffffdf8000fb7ffe1000400fffffff9ddbbbaa965fe4b5affcfffffff9ddbbbaa965fe4b5affc
  | 10 => 0xfffffffe003c00f208007e00000fffffffdffffffedf7ffefffffffffffffdffffffedf7ffefffffffffffffdf3ffe7edf2b7effd7db
  | 11 => 0xffffffff33c000feba279000400fffffffe9f3d3ef33fe87e4f9f4fffffffe1e3c3cf23f487e0f924fffffffe1c3c38f22d487e0a924
  | 12 => 0xffffffffc03f80fb48907f50248ffffffff3ffe7ffebf6fffaffb7ffffffff3fc000febf6f9000400ffffffff33fe67feba27ffad793
  | 13 => 0xffffffffde3fbcfb7fd87f5fb6cffffffffddbfbafb6dfe7f5affcffffffffdd8000fb6dfe1000400ffffffffdc3fb8fb6dd87f5ab6c
  | 14 => 0xffffffffe03fc0ffc8907ff0248ffffffffffc000ffffff9000400ffffffffdfbfbefb7ffe7f5fffcffffffffdf8000fb7ffe1000400
  | 15 => 0xfffffffff3c000fffab79000400ffffffffea3fd4ffded07ff7268ffffffffe27fc5ffda91fff524bffffffffe07fc1ffc891fff024b
  | 16 => 0xfffffffffdbffaffedfe7ffaffcfffffffffd8000ffedfe1000400fffffffffc3ff8ffedd87ffab6cfffffffff3ffe7fffab7fffd7db
  | 17 => 0xfffffffffffffffffffffffffffffffffffffc000ffffff9000400fffffffffe3ffcffffd87fffb6cfffffffffffffffffffffffffff
  | 18 => 0xffffffffffc000ffffff9000400ffffffffffbffefffffe7fffffcffffffffff8000fffffe1000400
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0x6a8cd194
  | 4, 0 => 0x25344a68cac55e94d1957edd29a32b15aa5346561374a68caca6c8cd19584b111a32b2a2a5344965374a68aabb708cd195
  | 5, 0 => 0x76b529e34659db97080d19694ed6a53439a53b5a90d19676b53253465a33b5a94d1968aed8a53465a43b5a94d19694ad2a33465a5334a80d19695158253465a5436e94d1967eed6a534559daf5a94d19694ed6a94a65a2bb7094d19676d56a53465a5435888d1967eb52a23465a53c5a94d19676b529b34659dba5a94d19695156a53455a5416494d19684b52a23465a53b4a80d13694ed6a53451a53b5aa9099694ed6a534619c335a94d19676b529a3231a53b728cd196
  | 5, 1 => 0x94ed6a53449a5456c94d196
  | 6, 0 => 0x94ed6a5346443ca76b529a3201e53b5a94d1920e01db85a94d1969515db94a68cbca76b529a324de53b5a94e1a32e0252d3464483694ed6a534642bca7aed6a53465e03f76b529a32f2a0bb5a94d1970129db94068cb4a80ed6aa4a65e53b5a94d1908e0253b5a9458a60129db74a68cb4a76c96a5344dc04a76b529a26c0253b5894d19694ed6a534640bca76b529a3209e53b60b529a32f29dad4a68c8d794ed6a84a68cbca76b52a13465c04a5a94d0b06d29dae5a94d197951602d4a68cbca86b52a23465e53b5a9519a32f2a1bb5894d197
  | 6, 1 => 0x253b5a68589694ed6a534643b8095155a53465804a4a68c8606d2a4bb5a94d1970129dad5094cb0094b5299140da53b5a9d29a32f2a2bb4a68c91794ed6a53e68cbca7ced6a53465e1c276b529a32f2a23b5a94d19700ed8ad4a68cb4a76d96a53465e53b5a94e9a32f2a02d4a88d1970129dad32284b4a76b529a3259e54776b529a32f29dad4a68c977
  | 7, 0 => 0x4a76b4d1912d29dad4a68c83794ed6a534648b8094ed6a5342da53b5aad29a32e0253b5a94c8a694edcad4a68cbca8aed6a53465e53b5aa929a32f29dad4a80d19701296a534641b4a80ed6a53465e53b5a94d191ef29dad4a68c897
  | 8, 0 => 0x253b5a94d196
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0x57007d6a
  | 4, 0 => 0xd4d3a115ba71569fb84ce553b210c560975391ab8e1c87c772b8e67d468fc62e130210fa012ae14e
  | 5, 0 => 0xeaa9a89ae92ccfbdceeaef73ce8fe3acbe702090b699ef3db0ca19b5a2b39c0f9843a7c08a587a907a160d8b77d9396473e33eb57157cf926e1146e35e8b390b5d4010a95c3b2944562aa7cc4cbd24644955263839e296ef306b03352be0829b2b84193728d7151d285bd29021194ea41c7641a21904df20119d54710fa5215e0e2a36e401eccb0e
  | 6, 0 => 0xd6601e94d1375e8bcd5c08d4c5a78f94c1b1a392bb1fec06b85cff05b1ed8cc5b17d728aaf162b56acbe7cf6ab6db1d3a8d0a99b9a8110358d46b229885f6e67834f091d82a4d4f67cb3a7907b3ec42a7317d19a71711e906e1464b96a8442f65e7891b95cfd13045c985ec0556c6ecf5293afe34f028b954d641c474d55fe2149cae3c4471a153f428e097a41a6a4433c296db63bfcb35232117439316f6831292a23e6288f84a0278547b117fd2121176e3d5b1755eb420d6a747c0c1848a30b96cc440ac8d075026010770138c0460061ba1d
  | 7, 0 => 0xf9ef2490d183c896b3badaffb373bd507175eb405fb873b25f3a7b79547ebb8f469d79d946660a772fa74e9f2f295229242761f201b9713d
  | 8, 0 => 0xd702c34c
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0x3d2c7aa53327958615b1e2eb
  | 5, 0 => 0xf951ef18f6ec032ef5dd1eceed2942f7e5dbf89bd702c34ccef156eebb1fec06ab4fe09da89dba51a76e9d2ea6f4f08d970fdb5e8adaad327b6663e575264bef73d0b5506f9c9d0664a8e9e95b75f9df59e23c5858f21d1e51d3c28f503e81a84e2b183d4c7ae16c4b8ed6743bfcb3523633bea93493614f316f683130fb69a02dfe335a292a23e6286e2f3c1d91c19a1b33f7cf183efe481805bbc0143ddc250c70fa3c04ed20c804c9a23202a9fb06
  | 6, 0 => 0x882c6cd686e4edf88535cea084bc37de8306f55682bbf11a7d5425307c16bce2756657667405f0e96d8152536ca6c8a36ae2940665b705a661c88bec611fd1b35d49dd9f5ac1ef17581b47c357ddfec756ec0e3c56b7cdb354f5972d53adbb1e534aef2d50b496e84fc946844f69c3094d15698c4d0d555d4994b95b4544de2340d31ba53f134f9d383d971234ad1f8730e48c902fc78db12f04f8f12e3af12c2e149eac2df627922ca1e9822bd7b9362ba1746a2a0bcce828af9f8622a076a522631db41e1e489d1b7315691751b0f816ee81cc16cf8ba315c77f2b13d74615137b1dc60fe8ef950b8c04240804f56207d0f88704a068f801b9713d00a4ddeb
  | 6, 1 => 0xfa01c2cff7f2dc3cf6e0fde0f6a9fbeaf268d549ed5df211ea9e889cde9cb3dfdbe7b674d702c34cd6c294c3d41f355dd3b88f8fd3918e75d183c896cd9d8b66c1ed04e2bbee72eeb1a34252af62eea6aa858d03a8f63ecea417103d9d596ebd9c723dc19b05e59a
  | 7, 0 => 0xff76bc70f7131a73f4512fc7dfad734fde9cb3dfd702c34cd06d2d32bfaa9912bbee72eea528ac8f7e81189877207e6270686e706ee431186c5661bf5a1c9b0228691e8625ba629523824c3e
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x4144000040880d4080202
  | 5, 0 => 0x20000000c0040081000000040000000400000000004008100000004000000060000000000000010010510000210204000000100000002000000030000000000000010006288000000003000000040000001000408808000000100000006000000080000002000000040000000000000010004008100041101001002040000000c0000002000c11010000000200000000000000180000004002102040000000c000000180000000
  | 6, 0 => 0xc2000000000c0000001000c91000000000200000008000000000000004000000060000000000000010010d1000000000600000008000000100000003000000080000000c0009080000000010000000200200408004008000000003000000040000000000000008000000300000006000000080000001000000010018220200000010002088080000001000000020000000800000018000000400000000000000000000001800000040000000800000010000000080105100000142000004840000828800000000300000000000000000000000800000000000000800000008000000080000003000000000000000c000508000000004
  | 6, 1 => 0x2000000000020040000000008000a10000000002000000040001080000000000021a200000000040000001000000020000000800000004000000100000002000000000000000c004288000000001000000040000000c000000200000003
  | 7, 0 => 0x4000000000000001000000020000000800000010000000200000002000000000000000000000000000000400000000000000000000000
  | _, _ => 0
def widthAt : Nat → Nat
  | 3 => 32
  | 4 => 39
  | 5 => 46
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | _ => 0
def NN : Nat → Nat
  | 3 => 1
  | 4 => 10
  | 5 => 34
  | 6 => 53
  | 7 => 14
  | 8 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 3
  | 5 => 44
  | 6 => 90
  | 7 => 19
  | _ => 0
def facts : List SliceFact := [(Restriction6.dom, Restriction6.roots, Restriction6.goal, 7), (Restriction7.dom, Restriction7.roots, Restriction7.goal, 6), (Restriction8.dom, Restriction8.roots, Restriction8.goal, 6), (Restriction9.dom, Restriction9.roots, Restriction9.goal, 5), (Restriction10.dom, Restriction10.roots, Restriction10.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 75, 7, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xffff000000000000ffff0000, 16)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction6.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction7.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction8.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction9.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction10.lower⟩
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
private theorem tagChecked_72 : ∀ i, 72 ≤ i → i < 75 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 3 72 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 75 → dat.tagsOK i = true := (range_split (range_split tagChecked_0 (range_split tagChecked_12 tagChecked_24)) (range_split (range_split tagChecked_36 tagChecked_48) (range_split tagChecked_60 tagChecked_72)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → dat.check 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 10 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 10 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → dat.check 4 i = true := z4_0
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
private theorem z5_24 : ∀ i, 24 ≤ i → i < 34 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 10 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 34 → dat.check 5 i = true := (range_split z5_0 (range_split z5_12 z5_24))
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 53 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 5 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 53 → dat.check 6 i = true := (range_split (range_split z6_0 z6_12) (range_split z6_24 (range_split z6_36 z6_48)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_12 : ∀ i, 12 ≤ i → i < 14 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 2 12 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 14 → dat.check 7 i = true := (range_split z7_0 z7_12)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 1 0 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → dat.check 8 i = true := z8_0
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, dat.check s i = true := by
  interval_cases s
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_5 : ∀ i, 5 ≤ i → i < 9 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 4 5 = true)
private theorem rootChecked : ∀ i, 5 ≤ i → i < 9 → dat.root i = true := rootChecked_5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 9 :=
  dat.lower 9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Restriction11
namespace Restriction12
def dom : Nat := 0xcccccccccccccccc0000000000000000
def goal : Nat := 0xc8c8c8c0c8c0c0c00000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(181483929024500513837294860457631285248, 90, 91)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction1.lower)
end Restriction12
namespace Restriction13
def dom : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def goal : Nat := 0x8080800080000000800080008000000
def roots : List Nat := [226854911280625642308916404954512140970, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(10675525236735324343949007291977041928, 26, 27)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction2.lower)
end Restriction13
namespace Restriction14
def dom : Nat := 0xf0f0f0f0f0f0f0f0000000000000000
def goal : Nat := 0xa080a000a0000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xcccccccccccccccc, 62)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction13.lower
end Restriction14
namespace Restriction15
def dom : Nat := 0xff000000ff000000000000000000
def goal : Nat := 0xea000000e0000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xaa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction4.lower
end Restriction15
namespace Restriction16
def dom : Nat := 0xff00ff00ff00ff000000000000000000
def goal : Nat := 0xea00ea00ea00e0000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(338953139004072225094913792896307036160, 73, 89)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction15.lower)
end Restriction16
namespace Restriction17
def dom : Nat := 0xffff0000ffff0000000000000000
def goal : Nat := 0xeac00000e0c00000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(3461478421054147158042305500282880, 76, 77)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction4.lower)
end Restriction17
namespace Restriction18
def dom : Nat := 0xffff0000000000000000000000000000
def goal : Nat := 0xeac80000000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (113, 115), (113, 121), (114, 115), (114, 118), (116, 118), (117, 119), (117, 125), (120, 121), (122, 123), (122, 126), (124, 125), (124, 126),
  (112, 115), (112, 118), (112, 119), (112, 121), (112, 123), (112, 125), (112, 126), (113, 127), (114, 127), (116, 127), (117, 127), (120, 127),
  (122, 127), (124, 127), (112, 127)]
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
end Restriction18
namespace Restriction19
def dom : Nat := 0xffff000000000000ffff000000000000
def goal : Nat := 0xeac8000000000000eac0000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(340277174624079928635746076935438991360, 51, 115)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction18.lower)
end Restriction19
namespace Restriction20
def dom : Nat := 0xffff0000ffff00000000000000000000
def goal : Nat := 0xeac80000eac000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction19.lower
end Restriction20
namespace Restriction21
def dom : Nat := 0xffffffff0000000000000000
def goal : Nat := 0xeac0e0c00000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction17.lower
end Restriction21
namespace Restriction22
def dom : Nat := 0xffffffff000000000000000000000000
def goal : Nat := 0xeac8eac0000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xffff000000000000ffff0000, 16), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction19.lower
end Restriction22
namespace Restriction23
def dom : Nat := 0xffffffffffffffff0000000000000000
def goal : Nat := 0xeac8eac0eac0e0c00000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (66, 70), (67, 71), (68, 70), (69, 71), (69, 77), (73, 77), (73, 89), (73, 105), (74, 78), (75, 79), (75, 91), (75, 107),
  (76, 77), (76, 78), (81, 89), (82, 86), (83, 87), (83, 91), (83, 115), (84, 86), (85, 87), (85, 93), (88, 89), (90, 91),
  (90, 94), (92, 93), (92, 94), (97, 105), (98, 102), (99, 103), (99, 107), (99, 115), (100, 102), (101, 103), (101, 109), (104, 105),
  (106, 107), (106, 110), (108, 109), (108, 110), (113, 115), (113, 121), (114, 115), (114, 118), (116, 118), (117, 119), (117, 125), (120, 121),
  (122, 123), (122, 126), (124, 125), (124, 126), (64, 70), (64, 71), (64, 77), (64, 78), (64, 79), (64, 86), (64, 87), (64, 89),
  (64, 91), (64, 93), (64, 94), (64, 102), (64, 103), (64, 105), (64, 107), (64, 109), (64, 110), (64, 115), (64, 118), (64, 119),
  (64, 121), (64, 123), (64, 125), (64, 126), (66, 127), (67, 127), (68, 127), (69, 127), (73, 127), (74, 127), (75, 127), (76, 127),
  (81, 127), (82, 127), (83, 127), (84, 127), (85, 127), (88, 127), (90, 127), (92, 127), (97, 127), (98, 127), (99, 127), (100, 127),
  (101, 127), (104, 127), (106, 127), (108, 127), (113, 127), (114, 127), (116, 127), (117, 127), (120, 127), (122, 127), (124, 127), (64, 127)]
def dictW : Nat → Nat
  | 0 => 0xaaaa0000aa000000000000000000000033ff33ff33ff33ff0000000000000000333333333333333300000000000000000f0f0f0f0f0f0f0f000000000000000000ff00ff00ff00ff00000000000000000000ffff0000ffff000000000000000000000000ffffffff0000000000000000000000000f0f0f0f0000000000000000
  | 1 => 0xccc0ccc0ccc0ccc00000000000000000cc00cc00cc00cc000000000000000000c0ccc0ccc0ccc0cc0000000000000000aaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaa00aa000000000000000000aaaaaaaaaa00a0000000000000000000aaaaaa00aaaaaa000000000000000000aaaaaa00000000000000000000000000
  | 2 => 0xcccccccccccccccc0000000000000000cccccccccccc00000000000000000000ccccccccc0c0c0c00000000000000000cccccccc000000000000000000000000cccccc00cccccc000000000000000000ccccc0c0ccccc0c00000000000000000ccccc0c0c0c0c0c00000000000000000cccc0000cccc00000000000000000000
  | 3 => 0xff000000ff0000000000000000000000fcfcfcfcf0f0f0f00000000000000000fcf0fcf0fcf0fcf00000000000000000fafafaf0f0f0f0f00000000000000000fafaf0f0faf0f0f00000000000000000f0fff0fff0fff0ff0000000000000000f0f0fffff0f0ffff0000000000000000f0f0f0f0f0f0f0f00000000000000000
  | 4 => 0xffff0000f0f000000000000000000000ffff0000000000000000000000000000fff0fff0fff0fff00000000000000000fff0fff0f0f0f0f00000000000000000ff00ff00ff00ff000000000000000000ff00ff00ff0000000000000000000000ff00ff00000000000000000000000000ff00f000ff00f0000000000000000000
  | 5 => 0xffffff00fffff0000000000000000000ffffff00ffff00000000000000000000ffffff00000000000000000000000000fffff0f0fffff0f00000000000000000fffff0f0fff0f0f00000000000000000fffff0f0ff00f0000000000000000000fffff0f0f0f0f0f00000000000000000ffff0000ffff00000000000000000000
  | 6 => 0xffffffffffff00000000000000000000ffffffffff00ff000000000000000000ffffffffff0000000000000000000000fffffffff0f0f0f00000000000000000ffffffff000000000000000000000000ffffff00ffffff000000000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x8f1f1f0fffffff07f07f83fc01f80ff00ffffffff000fff8003fff8000ffffffffff0000007ffffff80006773ffffff0000001c7cfe3
  | 1 => 0x90000000000000630000000000dfbfbf9fffffffcffcffe7ff0ffddb9b99cffffffcf3cf0e7870fcb3676773ffffff38f38f9c7cfe3
  | 2 => 0x915005000000006306e8000ee00915000000000006306e8000000090015500000000630000374ee0090000000000000630000000000
  | 3 => 0x204040600000003003001800f00204040600000003003001800f000206060300000000c00f00780030915155a00000006306e8374efa
  | 4 => 0x2240466000000030c3001878f002200460000000030c00018780002200000000000030c00000000002200460000000030c0001878000
  | 5 => 0x2246466300000030c30f1878f032246460000000030c30f18780002246000000000030c30f00000002246000000000030c30f0000000
  | 6 => 0x4d98988c000000c73c70638301ccf9f9f8fffffffc7fc7fe3ff01fccff98ffffffffc70fffe383fff4c98988c000000c70c70638301c
  | 7 => 0x7000e000000000f800007c000006ede988c000000f7cf7f638301c6cd8d8ec000000f70f707b83f1c4d98988c000000c73c70638301c
  | 8 => 0x70e0e0f0000000f80f807c03fe070e0e000000000f80f807c0000070e00000000000f80f8000000007080e080000000f80c007c03000
  | 9 => 0x7f009800000000fff00063800007f000000000000fff00000000007cf8f8fc000000ff0ff07f83ffc7cf8988c000000ff0ff0638301c
  | 10 => 0x7f98f88c000000fffc707f8301c7f98e080000000fffc707c030007f98988c000000fffc70638301c7f00ff00000000fff0007ffc000
  | 11 => 0x7fe0ff80000000ffff807fff0007fe0ff00000000ffff807ffc0007fe00000000000ffff8000000007f98ff8c000000fffc707fff01c
  | 12 => 0x7fffe000000000fffffffc000007fff988c000000ffffffe38301c7fff0000000000ffffff80000007fe0fff0000000ffff807ffffe0
  | 13 => 0x7fffff00000000fffffffffc0007fffe0f0000000fffffffc03fe0
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xe186303d03b01d800f0000000001f81f000ff78003bbf000000000007ff0000007fbf77f000000000001800000000c24440
  | 1 => 0xffffffff7a03805e70082e64440000000005ebae74ff4fba7dd0ff0000000050a2844c24c0a6050f00000000032618018718c8c64cc0
  | 2 => 0xffffffff7af3945e75eeae65ef0ffffffff7af3945e75eeae65ef0ffffffff7ae3d45e75ccaf75ef0ffffffff7ae0005e75cc8040880
  | 3 => 0xffffffffad5d7bb38b3759baf0fffffffffa14518b00b045822f00ffffffff8f1c7ba3da3b51da30fffffffff7af3d65e75eeaf75efa
  | 4 => 0xffffffffaf4578b3db0c59faf00ffffffffaf1d7bb3da3b59fa70fffffffffaf1c7bb3da3b51da30fffffffffae0560b3d00859f8400
  | 5 => 0xffffffffaf5d7bb3db3f59faf0fffffffffaf5d60b3db3f59f8c00ffffffffaf5c7bb3db3f51dab0fffffffffaf5800b3db3f0040800
  | 6 => 0xffffffffff9ffffffe7b7fff77fffffffffcf9e7fe7de7b73db33fffffffffcdfe7fe78ff7f39bbbfffffffffcd9e7fe78e73739b33f
  | 7 => 0xfffffffff00780fc20007e24440ffffffffefde7ff7df7f73dbb3fffffffffeddf7ff78f777bbbf3ffffffffffffe7ffffffff3dbbbf
  | 8 => 0xfffffffff1e79cfc2fc4fe27ff0fffffffff1e780fc2fc4fe24cc0fffffffff1e000fc2fc48000880fffffffff1879cfc2e407e27770
  | 9 => 0xfffffffffe0660fff00873d8000fffffffffe0000fff0080040000fffffffffdffffffaff7ffbfffffffffffffdfe7fffaff7f39bbbf
  | 10 => 0xffffffffff9ffffffe7b7fff77fffffffffff9f9cfffe7b7e67770ffffffffff9e7ffffe7b73db33ffffffffffe07e0fff0087ffc440
  | 11 => 0xffffffffffe7fcffffccffffff0ffffffffffe7e0ffffccfffccc0ffffffffffe000ffffcc8040880ffffffffff9ffffffe7b7fff77f
  | 12 => 0xffffffffffff80fffffffe64cc0fffffffffffe7ffffffff3dbbbffffffffffff800ffffff8040880ffffffffffe7fcffffccffffff0
  | 13 => 0xffffffffffffe0fffffffffccc0ffffffffffff9cfffffffe67ff0
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0x85b5cb48d848a4
  | 4, 0 => 0xd63611316c8585cb5aa1617316e8d854c5b23617296f8d854c5a23717255f6172485
  | 5, 0 => 0xc688d844c6d698d85cc6c688d834c6c6c8d85cb6caf8d85cc6c6b8d85cc6c6a8d85cc60288585cb5c6381848c6c636172c769a38985cc6cec8d85cc6c637d848c6d2c8585cc6
  | 6, 0 => 0x32a185cc0d80c688d85c96c688d85cc19f2a2361740c7ca88d85cc0df1b237d85cc70288d73040580c6360c1426c69a2361731c0a185cc0c16ca89e361731f2a268d85cc70288d85cc0180c6c8d848c6c6c8e161731c0b236173016c6892361731f1a236174cc7031a173040db2a2361750c7d688d85d431f1a237985cc7c688e261731f1a2361758c7c688e061731c0c636585cc6031c1f6173180ca88d8305602361730205b1b2361738c7c688d85d531f2a2361754c7
  | 6, 1 => 0xc688dd61731f1a236173cc7c6c8d85cc05f1a236985cc7031a2330511b2c288d85cc702da236173180c6860c1436031ba361731b1b238185cc70359a36173180c688d854c6
  | 7, 0 => 0x31a238585cc7c6896361731f1a2361738c7031a235cc1180c686173036d71a2361731f1a236173037031b2361731b1a236173017d31a2361731f1a268d85cc70318d85cc09b1a2361750c7c6ca2361731c0c688d83056
  | 8, 0 => 0xc688d85cc6
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0x8ed515d61ec7b4fa
  | 4, 0 => 0xfac0ad6baddac9ac9d8ab872890849b57129dc8d5a6d192a34120779128271b4
  | 5, 0 => 0xb7960aef9dd0edf16928ab645b9db6795af645434fa6e4814b4da53f3f11e8d136d947532f31bd8e27535898212c08b511063a0e0f6c1ad7
  | 6, 0 => 0xf8012445eae60f57c25a6b9dbcbd5b30b5580abaaed6c2bcabe27d7ca671e36f8c793151893b6ee68784566c811a224e7fc8aabe77174bbb6fff59976e746f8e67d63edf636861a1609d0e645f6b37ed5aa64b7551b6e7194a854a334171f86d353b1321347a7ee02d9e92192d70df012c48308d281eae9524a5767f2439f1d023f5b73e227990fd212e16011ecbbe501a728e0b19c9e83215058627107b3ef90ab03b970905f30e0327e35d004027da
  | 7, 0 => 0xbed5b13eb9a1e78c9a3d123391968d8c82b06641815f13d56abdfa625e6a5e2953918ac24e6626c94459b3f03ba9babf2721ad531813c5981362fa7c
  | 8, 0 => 0xefa17d4e
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 3, 0 => 0x8279cb47
  | 4, 0 => 0xc715e2c19d1ffe2f6adabc5335d3332c280efb65
  | 5, 0 => 0xf0dd1d85efa17d4ee5e02c96c2f38be6c2c9e282bad8ca93a3e9a4629dd345f99d88c7189c7b549497d031459407bb12913bfe96909b2e378c7931518967da5d811a224e80b6dffa7dee2c397bae3fc879af9386704d8d5a5f0529c55e6a5e295dde00c65c6a6d285b6f29b956544e30562d9cb755985d36547d850d4f2b7ad3497b418149282e3548ba317f3d7aedff3ad8936c3957fbf5347a7ee03192c35d30a0e7cf3044aa2f2fd86b8e2f0fd4ba2f0a651e2d67acad28a733ec27c59b5f274c4a4c271f7cf226ae7ffc1ee8c6211bbbeef31aab5e57153b449511b887d7113fdd130940ade706578c450644751402fb9ebf02f87e2c0286909b00a1f9c8
  | 5, 1 => 0xf6cf4218f586915c
  | 6, 0 => 0x431d4bc240cc0a183ff3b0c23e201d053b8bd3743b51cf5539aeb8e839344cac383f62ba36eb759336bd029f35aaba83358cc6983539a709353257d53411cf6b33e6c1d431c9911f3132d034312a13e82f7c8d622d22eade2c9e2d262c79dc412b862b142a1f679829dd6802286ac867282e78572800c53f27ddff6e277280532737ac1522faaea52291ba4d20875f1a1fba08ed1def17f21dda59551d3f22fa1c6de3081b174558182c9dbb16da1c78152c0a1514db6230131bf36713187bc31284f9e8120c620d11c9092c119da21d110efc550fd859330f48b5ec0a082e460622d9a505fcac130559b3b004399c660395d94c00fa3a0300a3bc5a005f6e67
  | 6, 1 => 0x907a746c8ef8fdd88ab70a5488b0ce1d881ee8e587c3bb4d83e0393983affe03816c8cb18041276a7fdb94de7ea45b447e7758527da78f7b7cbbc1957c3c91ce78751890781eaa3477c6e9ac74ebba8074d5454e72b265a070df00496fdb358a6fce93e96dbf76636abdfa6268a6b6f068440def6814ce7e67e6d614678fbd6667150e2c668ffec565ca661c63d387c96282211b616c54a760e86c9e5f971a325eabe9475bad65415b82a2a65a2acf6f5997eeb958a69ca756364953561288e4551ad82e53f5d18b53918ac2514beb6b512f4bfe50a9cf3f4f94316e4f9131484f47d5b04b3a30b44a12a172497b418148f600bf48d2d717474e5339462298c0
  | 6, 2 => 0xffed2374fe74ba7afaef54a5efa17d4eef8e932fef614ec5eab7daeee55e6c17e45a5eecde7c1911dd2167b0dbd0ac32dbbe23a5d6ee0c7ad49c18a4d416c17bd3afe6cdd2d78723d1a59703cf9f8124cf3b72c2cb211e44c3244705c2bc1813c2362576c10f8ab3b9f7fe08b3a49f9cb32eb265af5378cdaf11787aadb27b09a91d1ed4a320f671a2461b7aa0f9aeb49efd35389ba1be829b42bd1c97d9ede99570bb8b942461d1921495bd91d9f1bd
  | 7, 0 => 0xf9ddd615f84c2d51efa17d4edb49c097a2461b7a9570bb8b8b06a4688782eb1a82c35061808f4afe7aaea52f5d128af25c7faa3c58fa4467541707814107d8883e738ef73034545d2cd8dda714b0c4af0cefe9c9
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 3, 0 => 0xc0104
  | 4, 0 => 0xc0106001802080030041800868818010d103
  | 5, 0 => 0x86a1840000000000000000280000002001882040031040a8062900500c52000000000e0000000c00000038000000500188204000000100000002800000020000000e00000014000000380105101000000060043440c0000001000000020000000b4041480000000038010d10300212200c932080000000010000000500000004003104080000002800000060000000a0000001c0000002800c4102a020a40000000014006288080000006a018a40000424400000000300000006a89904000000000c000000380000004a899040000000016a064900000000030000000f4c4248000000001500c52000000000e0000000c0062081324c8200
  | 5, 1 => 0x24350c200
  | 6, 0 => 0x2000000180000002801051000000000400000004000000000000003000000020000000c0000003801051010000000c000000040064080001051000018a20000048400000000080105100000000060000000c008488000000003000242000000001400000038000000200210200000484000000000000000030000000e002144000000002000000050018a200000284000000002800000040000000c003244000000001800000050000000400000010000000380109100002082040031440000000038000000600000004000000000040080001051000000000a0000000c0080080000c51010010020000000008000000080000002
  | 6, 1 => 0x200200004244000000002000000030020a200000000140000003000000020018a200000084000082880000000060000000e0041440400010800000e100001002000000001800828800000000500000004000000000000002000000000000c2000000000400000018000000200000002000000080000000800000030000000400000014000000100000005000000060000001800050800010d1000001c200000000180000001000000020020a200003144000000001001051000000000400008400000000300000005000000040000001c000000200000004000000020000001c0000001000000020001420000000010000000100000005
  | 6, 2 => 0x1840000030800000000000014200004344000086880000000020000000400000000000000180000002000000080000000000000030000a100000000000000001000000028000000200000002000000080042880000000030020a20000000004000000280000004000000040000000c00000000010c10000000002000000080000001000000010018a20000000014000000280085100000000020000001800000010000e100
  | 7, 0 => 0x200000000000000000000000000000020000000200000000000000000000000000000020000000000000010000000000000000000000040000000000000020000000000000000000000080000000
  | _, _ => 0
def widthAt : Nat → Nat
  | 3 => 28
  | 4 => 34
  | 5 => 40
  | 6 => 46
  | 7 => 46
  | 8 => 40
  | _ => 0
def NN : Nat → Nat
  | 3 => 2
  | 4 => 8
  | 5 => 14
  | 6 => 44
  | 7 => 15
  | 8 => 1
  | _ => 0
def CN : Nat → Nat
  | 3 => 1
  | 4 => 5
  | 5 => 66
  | 6 => 172
  | 7 => 21
  | _ => 0
def facts : List SliceFact := [(Restriction6.dom, Restriction6.roots, Restriction6.goal, 7), (Restriction12.dom, Restriction12.roots, Restriction12.goal, 6), (Restriction14.dom, Restriction14.roots, Restriction14.goal, 6), (Restriction16.dom, Restriction16.roots, Restriction16.goal, 5), (Restriction17.dom, Restriction17.roots, Restriction17.goal, 5), (Restriction20.dom, Restriction20.roots, Restriction20.goal, 5), (Restriction21.dom, Restriction21.roots, Restriction21.goal, 5), (Restriction22.dom, Restriction22.roots, Restriction22.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 54, 6, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xffff000000000000ffff0000, 16)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction6.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction12.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction14.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction16.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction17.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction20.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction21.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction22.lower⟩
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
private theorem z3_0 : ∀ i, 0 ≤ i → i < 2 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 2 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → dat.check 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 8 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 8 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → dat.check 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_12 : ∀ i, 12 ≤ i → i < 14 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 2 12 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 14 → dat.check 5 i = true := (range_split z5_0 z5_12)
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
private theorem z6_36 : ∀ i, 36 ≤ i → i < 44 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 8 36 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 44 → dat.check 6 i = true := (range_split (range_split z6_0 z6_12) (range_split z6_24 z6_36))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_12 : ∀ i, 12 ≤ i → i < 15 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 3 12 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 15 → dat.check 7 i = true := (range_split z7_0 z7_12)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 1 0 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → dat.check 8 i = true := z8_0
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, dat.check s i = true := by
  interval_cases s
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_5 : ∀ i, 5 ≤ i → i < 9 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 4 5 = true)
private theorem rootChecked : ∀ i, 5 ≤ i → i < 9 → dat.root i = true := rootChecked_5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 9 :=
  dat.lower 9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Restriction23
namespace Restriction24
def dom : Nat := 0xcccccccccccccccccccccccccccccccc
def goal : Nat := 0xc8c8c8c0c8c0c0c0c8c0c8c0c8c0c0c0
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(181483929024500513847133123963609712776, 26, 27)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction7.lower)
end Restriction24
namespace Restriction25
def dom : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal : Nat := 0xa080a000a0000000a000a000a000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(13344406545919155429936259114971302410, 24, 25)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction8.lower)
end Restriction25
namespace Restriction26
def dom : Nat := 0xff000000ff000000ff000000ff00
def goal : Nat := 0xea000000e0000000ea000000c000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xaa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction9.lower
end Restriction26
namespace Restriction27
def dom : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def goal : Nat := 0xea00ea00ea00e000ea00ea00ea00c000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(338953139004072225113288479380256849920, 9, 25)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction26.lower)
end Restriction27
namespace Restriction28
def dom : Nat := 0xffff0000ffff0000ffff0000ffff
def goal : Nat := 0xeac00000e0c00000eac00000c0c0
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(3461478421054147158229952621488810, 40, 41)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction9.lower)
end Restriction28
namespace Restriction29
def dom : Nat := 0xffff0000ffff0000ffff0000ffff0000
def goal : Nat := 0xeac80000eac00000eac00000eac00000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(340277174624079928654192539534171832320, 83, 115)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction19.lower)
end Restriction29
namespace Restriction30
def dom : Nat := 0xffffffff00000000ffffffff
def goal : Nat := 0xeac0e0c000000000eac0c0c0
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction28.lower
end Restriction30
namespace Restriction31
def dom : Nat := 0xffffffff00000000ffffffff00000000
def goal : Nat := 0xeac8eac000000000eac0eac000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction29.lower
end Restriction31
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xeac8eac0eac0e0c0eac0eac0eac0c0c0
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (2, 6), (3, 7), (4, 6), (5, 7), (9, 25), (9, 41), (10, 14), (11, 15), (11, 27), (11, 43), (12, 14), (13, 15),
  (13, 29), (13, 45), (13, 77), (17, 25), (18, 22), (19, 23), (19, 27), (20, 22), (21, 23), (21, 29), (24, 25), (26, 27),
  (26, 30), (28, 29), (28, 30), (33, 41), (34, 38), (35, 39), (35, 43), (36, 38), (37, 39), (37, 45), (40, 41), (42, 43),
  (42, 46), (44, 45), (44, 46), (49, 57), (50, 54), (51, 55), (51, 59), (51, 115), (52, 54), (53, 55), (53, 61), (56, 57),
  (58, 59), (58, 62), (60, 61), (60, 62), (66, 70), (67, 71), (68, 70), (69, 71), (69, 77), (73, 77), (73, 89), (73, 105),
  (74, 78), (75, 79), (75, 91), (75, 107), (76, 77), (76, 78), (81, 89), (82, 86), (83, 87), (83, 91), (83, 115), (84, 86),
  (85, 87), (85, 93), (88, 89), (90, 91), (90, 94), (92, 93), (92, 94), (97, 105), (98, 102), (99, 103), (99, 107), (99, 115),
  (100, 102), (101, 103), (101, 109), (104, 105), (106, 107), (106, 110), (108, 109), (108, 110), (113, 115), (113, 121), (114, 115), (114, 118),
  (116, 118), (117, 119), (117, 125), (120, 121), (122, 123), (122, 126), (124, 125), (124, 126), (0, 6), (0, 7), (0, 14), (0, 15),
  (0, 22), (0, 23), (0, 25), (0, 27), (0, 29), (0, 30), (0, 38), (0, 39), (0, 41), (0, 43), (0, 45), (0, 46),
  (0, 54), (0, 55), (0, 57), (0, 59), (0, 61), (0, 62), (0, 70), (0, 71), (0, 77), (0, 78), (0, 79), (0, 86),
  (0, 87), (0, 89), (0, 91), (0, 93), (0, 94), (0, 102), (0, 103), (0, 105), (0, 107), (0, 109), (0, 110), (0, 115),
  (0, 118), (0, 119), (0, 121), (0, 123), (0, 125), (0, 126), (2, 127), (3, 127), (4, 127), (5, 127), (9, 127), (10, 127),
  (11, 127), (12, 127), (13, 127), (17, 127), (18, 127), (19, 127), (20, 127), (21, 127), (24, 127), (26, 127), (28, 127), (33, 127),
  (34, 127), (35, 127), (36, 127), (37, 127), (40, 127), (42, 127), (44, 127), (49, 127), (50, 127), (51, 127), (52, 127), (53, 127),
  (56, 127), (58, 127), (60, 127), (66, 127), (67, 127), (68, 127), (69, 127), (73, 127), (74, 127), (75, 127), (76, 127), (81, 127),
  (82, 127), (83, 127), (84, 127), (85, 127), (88, 127), (90, 127), (92, 127), (97, 127), (98, 127), (99, 127), (100, 127), (101, 127),
  (104, 127), (106, 127), (108, 127), (113, 127), (114, 127), (116, 127), (117, 127), (120, 127), (122, 127), (124, 127), (0, 127)]
def dictW : Nat → Nat
  | 0 => 0xf0f0f0f000000000f0f0f0f000000000cccccccc00000000cccccccc000000000f0fffff000000000f0fffff000000000f0f0f0fffffffffffffffff000000000f0f0f0f000000000f0f0f0f0000000000ff00ffffffffffffffffff000000000000ffff000000000000ffff0000000000000000ffffffffffffffff
  | 1 => 0xf0f00000f0f00000f0f00000f0f000000ffffffffff000000ffffffffff000000ff0000ffff000000ff0000ffff000000ff000000ff000000ff000000ff00000000ffffffff00000000ffffffff00000000ffffff0000000000ffffff0000000000ffff000000000000ffff000000000000ff00ff0000000000ff00ff00
  | 2 => 0xff00ff00ff000000ff00ff00ff000000ff000000ff000000ff000000ff000000f0f00000f0f00000f0f00000f0f00000cccccccccccc0000cccccccccccc0000cccc0000cccc0000cccc0000cccc00003f3f00003f3f00003f3f00003f3f00000f0f0f0f0f0f00000f0f0f0f0f0f00000f0f00000f0fffffffffffffffff
  | 3 => 0x33003300330033ffffffffffffffff000f000f0f0f0f0f000f000f0f0f0f0f000f000f000f000f000f000f000f000f0000ffffffffffff0000ffffffffffff0000ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000ffff000000000000ffff000000000000ffcc0000ffcc0000ffcc0000ffcc
  | 4 => 0xff000000ff000000ff000000ff000000f000f000f000f000f000f000f000f000cc00cccccccccc00cc00cccccccccc00cc00cc00cc00cc00cc00cc00cc00cc00aaaaaa00aaaaaa000000000000000000aa00aaaaaaaaaa0000000000000000003f003f003f003f003f003f003f003f00330033ffffffff00330033ffffffff
  | 5 => 0xff00ffff00ff0000ff00ffff00ff0000ff00ff33ff33ff00ff00ff33ff33ff00ff00ff33ff33ff000000000000000000ff00ff00ffffff00ff00ff00ffffff00ff00ff00ffffff000000000000000000ff00ff00ff00ff00ff00ff00ff00ff00ff00ff0000000000ff00ff0000000000ff0000ffff000000ff0000ffff0000
  | 6 => 0x30f030f030f030f030f030f030f030f030303030f0f0f0f030303030f0f0f0f0303030303030303ffffffffffffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff000000000000000000ff0fff00ff0fff00ff0fff00ff0fff00ff00ffffffffff00ff00ffffffffff00ff00ffffffffff0000000000000000
  | 7 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f000000000f0f0f0f000000000f0f0f000f0f0f000f0f0f000f0f0f000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f000f000f000f000f000f000f000f000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c000c000c000c000c000c000c000c0003ff03ff03ff03ff03ff03ff03ff03ff
  | 8 => 0x33333333cccccccc33333333cccccccc333333333f3f3f3f333333333f3f3f3f333333333333ffff333333333333ffff333333333333333333333333333333333300ff003300ff003300ff003300ff0022aa22aa22aa22aa00000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f0f0f0000
  | 9 => 0x5555555555555555555555555555555533ff33ff33ff33ff33ff33ff33ff33ff33ff33ff33ff33ff000000000000000033cc33cc33cc33cc33cc33cc33cc33cc333f333f333f333f333f333f333f333f333f333f333f333f0000000000000000333333ff333333ff333333ff333333ff33333333ffffffff33333333ffffffff
  | 10 => 0xa0a0a000a0a0a000a0a0a000a0a0a000a080a080a080a080a080a080a080a08088888888888888888888888888888888888888888800880088888888880088008888880088888800888888008888880055775577557755775577557755775577555555ff555555ff555555ff555555ff5555555555ff55ff5555555555ff55ff
  | 11 => 0xaa00aa00aa000000aa00aa00aa000000aa00aa0000000000aa00aa0000000000aa000000aa000000aa000000aa000000a8a8a8a8a8a8a8a80000000000000000a8a8a0a0a8a8a0a0a8a8a0a0a8a8a0a0a8a8a0a0a8a8a0a00000000000000000a0aaa0aaa0aaa0aa0000000000000000a0a0a0a0a000a000a0a0a0a0a000a000
  | 12 => 0xaa88aa8800000000aa88aa8800000000aa88aa00aa88aa00aa88aa00aa88aa00aa88aa00aa88aa000000000000000000aa880000aa880000aa880000aa880000aa880000aa000000aa880000aa000000aa80aa80aa80aa80aa80aa80aa80aa80aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00a000aa00aa00aa00a000
  | 13 => 0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aa000000aaaa0000aa000000aaaa000000000000aaaa000000000000aaa8aaa8aaa8aaa8aa00aa00aa00aa00aa88aa88aa88aa88aa88aa88aa88aa88aa88aa88aa88aa880000000000000000aa88aa88aa80aa80aa88aa88aa80aa80aa88aa88aa00aa00aa88aa88aa00aa00
  | 14 => 0xaaaaaa0000000000aaaaaa0000000000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a00000000000000000aaaaa0a0a0a0a0a0aaaaa0a0a0a0a0a0aaaaa0a0a0a0a0a00000000000000000aaaaa000aaaaa0000000000000000000aaaa2222aaaa22220000000000000000aaaa0000aaaaaaaa0000000000000000
  | 15 => 0xaaaaaa00aaaaaa00aa00aa00aa000000aaaaaa00aaaaaa00aa000000aa000000aaaaaa00aaaaaa000000000000000000aaaaaa00aaaa0000aaaaaa00aaaa0000aaaaaa00aa00aa00aaaaaa00aa00aa00aaaaaa00aa00aa00aa00aa00aa000000aaaaaa00aa00aa000000000000000000aaaaaa00aa000000aaaaaa00aa000000
  | 16 => 0xaaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa0aa00aa00aa00aa00aaaaaaa0aaaaaaa00000000000000000aaaaaaa0aaaaa0a0aa00aa00aa000000aaaaaaa0aaaa0000aaaaaaa0aaaa0000aaaaaaa0aaa0a0a0aa00aa00aa000000aaaaaaa000000000aaaaaaa000000000aaaaaa00aaaaaa00aaaaaa00aaaaaa00
  | 17 => 0xaaaaaaaaa000a0000000000000000000aaaaaaaa88888888aaaaaaaa88888888aaaaaaaa88000000aaaaaaaa88000000aaaaaaaa80808080aaaaaaaa80808080aaaaaaaa222222220000000000000000aaaaaaaa0000aaaa0000000000000000aaaaaaaa000000aaaaaaaaaa000000aaaaaaaaaa00000000aaaaaaaa00000000
  | 18 => 0xaaaaaaaaaaa0aaa0aa00aa00aa00aa00aaaaaaaaaaa0aaa00000000000000000aaaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaaaaaaa00aa00aa00aa0000000000aaaaaaaaaa00aa000000000000000000aaaaaaaaaa000000aaaaaaaaaa000000aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a00000000000000000
  | 19 => 0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaa00aaaaaaaaaaaaaa00aaaaaaaaaaaaaa000000000000000000aaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a0aaaaaaaaaaaa0000aaaaaaaaaaaaa0a00000000000000000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaaa0aaa0
  | 20 => 0xc0ccc0c0c0ccc0c0c0ccc0c0c0ccc0c0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0c0c0ffffffffc0c0c0c0ffffffffc0c0c0c0ccccccccc0c0c0c0ccccccccc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c000c000c000c000c000c000c000c000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aa00aa000000
  | 21 => 0xcc00cc00c000c000cc00cc00c000c000cc00cc0000000000cc00cc0000000000cc00c000cc00c000cc00c000cc00c000cc000000cc000000cc000000cc000000c8c8c8c8c8c0c8c0c8c8c8c8c8c0c8c0c8c8c8c0c8c8c8c0c8c8c8c0c8c8c8c0c0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc
  | 22 => 0xcccc0000c0c00000cccc0000c0c00000cccc000000000000cccc000000000000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc00cc00ccc0ccc0cc00cc00ccc0ccc0c0c0c0c0ccc0ccc0c0c0c0c0cc00cc00cccccccccc00cc00cccccccccc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc000000cc00cc00cc000000
  | 23 => 0xccccc0c0ccccc0c00000000000000000ccccc0c0cccc0000ccccc0c0cccc0000ccccc0c0ccc0c0c0ccccc0c0ccc0c0c0ccccc0c0c0c0c0c0ccccc0c0c0c0c0c0ccccc0c000000000ccccc0c000000000cccc00cccccc00cccccc00cccccc00cccccc0000ffff0000cccc0000ffff0000cccc0000cccc0000cccc0000cccc0000
  | 24 => 0xccccccc0ccccccc0ccccccc0ccccccc0ccccccc0ccccccc0c0c0c0c0c0c0c0c0ccccccc0c0c0c0c0ccccccc0c0c0c0c0cccccc00cccccc00cccccc00cccccc00cccccc00cccccc000000000000000000cccccc00cccc0000cccccc00cccc0000cccccc00cc00cc00cccccc00cc00cc00ccccc0c0ccccc0c0ccccc0c0ccccc0c0
  | 25 => 0xcccccccccc00cc00cccccccccc00cc00cccccccccc00cc000000000000000000ccccccccc0c0c0c0ccccccccc0c0c0c0ccccccccc0c0c0c00000000000000000ccccccccc0c00000ccccccccc0c00000ccccccccc000c000ccccccccc000c000cccccccc0000cccccccccccc0000cccccccccccc00000000cccccccc00000000
  | 26 => 0xccccccccccccccccccccccccccccccccccccccccccccccccc0c0c0c0c0c0c0c0cccccccccccccccc0000000000000000cccccccccccccc00cccccccccccccc00ccccccccccccc0c0ccccccccccccc0c0cccccccccccc0000cccccccccccc0000ccccccccccc0ccc0ccccccccccc0ccc0ccccccccccc0ccc0c0c0c0c0c0c0c0c0
  | 27 => 0xe8e8e8e8e8e8e8e8c0c0c0c0c0c0c0c0e0e0e0e0e0c0e0c0e0e0e0e0e0c0e0c0cfcccfcccfcccfcccfcccfcccfcccfccccffccffccffccffccffccffccffccffccff00ffccff00ffccff00ffccff00ffccccffffccccffffccccffffccccffffccccccccffffffffccccccccffffffffccccccccffffffff0000000000000000
  | 28 => 0xeeeeeecceeeeeecceeeeeecceeeeeecceeeeeecceeeeeecc0000000000000000eeee0000eecc0000eeee0000eecc0000eaeaeaeaeac0eac0eaeaeaeaeac0eac0eaeaeaeac0c0c0c0eaeaeaeac0c0c0c0eac8eac8eac8eac8c0c0c0c0c0c0c0c0eac8c0c0eac8c0c0eac8c0c0eac8c0c0eac0eac0eac0eac0eac0eac0eac0eac0
  | 29 => 0xf0f00000fffffffff0f00000fffffffff0f00000f0f00000f0f00000f0f00000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c00000000000000000f00ff00ff00ff00ff00ff00ff00ff00ff000f000ff00ff00f000f000ff00ff00f000f000f000f000f000f000f000f000eeeeeeeeeecceecceeeeeeeeeecceecc
  | 30 => 0xf0f0f0f0f000f000f0f0f0f0f000f000f0f0f0f0f000f0000000000000000000f0f0f0f0f0000000f0f0f0f0f0000000f0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f000000000f0f0f0f000000000f0f0f0c0f0f0f0c0c0c0c0c0c0c0c0c0f0f0f000f0f0f000f0f0f000f0f0f000f0f0f000f0f0f0000000000000000000
  | 31 => 0xf0f0f0f0fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0f0fff0fff0f0f0f0f0fff0fff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f00000f0f0f0f0f0f00000f0f0f0f0f0c0f0c0c0c0c0c0c0c0c0c0
  | 32 => 0xf0fff0fff0f0f0f0f0fff0fff0f0f0f0f0fff0fff0f0f0f00000000000000000f0fff0ff00ff00fff0fff0ff00ff00fff0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc0000000000000000f0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0fff0fff0f0f0f0f0fff0fff0
  | 33 => 0xf3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3ff0000000000000000f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f33333f3f33333f3f33333f3f33333f333f333f333f333f333f333f333f333f300f300f300f300f300f300f300f300f0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0ff0000000000000000
  | 34 => 0xfafafafafaf0faf00000000000000000fafafaf0fafafaf0fafafaf0fafafaf0fafafaf0fafafaf00000000000000000fafafaf000000000fafafaf000000000fafa0000faf00000fafa0000faf00000faf8faf8faf8faf8faf8faf8faf8faf8faf8faf8faf8faf80000000000000000faf80000faf80000faf80000faf80000
  | 35 => 0xfcf0fcf0cc00cc00fcf0fcf0cc00cc00fcccfcccf000f000fcccfcccf000f000fcccf000fcccf0000000000000000000fca8fca8fca8fca80000000000000000fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc000000000000000000fc00f000fc00f000fc00f000fc00f000fafafafafaf0faf0fafafafafaf0faf0
  | 36 => 0xfcfcf0f0fcfcf0f00000000000000000fcfcf0f0f0f0f0f0fcfcf0f0f0f0f0f0fcfcf0f0f0f0f0f00000000000000000fcfcccccf0f00000fcfcccccf0f00000fcfc0000fcfc0000fcfc0000fcfc0000fcfc0000fcfc00000000000000000000fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0fcf0fcf0f0f0f0f0
  | 37 => 0xfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f00000000000000000fcfcfcfca8a8a8a80000000000000000fcfcfcfc00000000fcfcfcfc00000000fcfcfcf0fcfcfcf0fcfcfcf0fcfcfcf0fcfcfcf0fcfcfcf00000000000000000fcfcfc00fcfcfc000000000000000000fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
  | 38 => 0xfcfcfcfcfcfcfcfcc0c0c0c0c0c0c0c0fcfcfcfcfcfcfcfc0000000000000000fcfcfcfcfcfcf0f0fcfcfcfcfcfcf0f0fcfcfcfcfcfcf0f00000000000000000fcfcfcfcfcfc0000fcfcfcfcfcfc0000fcfcfcfcfcf0fcf0fcfcfcfcfcf0fcf0fcfcfcfcfc00fc00fcfcfcfcfc00fc00fcfcfcfcfc00fc000000000000000000
  | 39 => 0xff000000ff00ff00ff000000ff00ff00ff000000ff000000ff000000ff000000ff00000000000000ff00000000000000fefefefefefefefeaaaaaaaaaaaaaaaafefe0000fefe0000aaaa0000aaaa0000fe00fe00fe00fe00aa00aa00aa00aa00fdfdfdfdfdfdfdfd5555555555555555fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
  | 40 => 0xff00f000ff00f000ff00f000ff00f000ff00f000ff00f0000000000000000000ff00f000ff000000ff00f000ff000000ff00f000f000f000ff00f000f000f000ff00c000ff00c000ff00c000ff00c000ff00aa00ff00aa00ff00aa00ff00aa00ff00aa00ff000000ff00aa00ff000000ff003300ff003300ff003300ff003300
  | 41 => 0xff00ff00f0000000ff00ff00f0000000ff00ff00cc00cc00ff00ff00cc00cc00ff00ff00cc000000ff00ff00cc000000ff00ff00c000c000ff00ff00c000c000ff00ff00aa00aa00ff00ff00aa00aa00ff00ff00aa000000ff00ff00aa000000ff00ff0000ff00ffff00ff0000ff00ffff00ff0000000000ff00ff0000000000
  | 42 => 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff000000000000000000ff00ff00ff00f000ff00ff00ff00f000ff00ff00ff00f000ff00ff00ff000000ff00ff00ff000000ff00ff00ff000000ff00ff00f000f000ff00ff00f000f000ff00ff00f000f000ff00ff0000000000ff00ff00f000f0000000000000000000
  | 43 => 0xffaa0000ffaa0000ffaa0000ffaa0000ff55ff55ff55ff55ff55ff55ff55ff55ff5555ffff5555ffff5555ffff5555ffff33ff33ff33ff33ff33ff33ff33ff33ff333333ff333333ff333333ff333333ff00ffffff00ffffff00ffffff00ffffff00ffff0000ffffff00ffff0000ffffff00ff00ffffffffff00ff00ffffffff
  | 44 => 0xffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaaa00aa00ff00ff0000000000ffaaffaaa0a0a0a0ff00ff0000000000ffaaffaa00000000ffaaffaa00000000ffaaff00aaaa0000ffaaff00aaaa0000ffaaff00aa000000ffaaff00aa000000ffaaaaaaff000000ffaaaaaaff000000ffaaaa00ff000000ffaaaa00ff000000
  | 45 => 0xffccccccff000000ffccccccff000000ffcc0000ffcc0000ffcc0000ffcc0000ffcc0000ffcc00000000000000000000ffcc0000ffc00000ffcc0000ffc00000ffcc0000ff000000ffcc0000ff000000ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0c0c0c0c0ffc0ffc0c0c0c0c0ffc0ffc000000000ffc0ffc000000000
  | 46 => 0xffccffc0ffccffc00000000000000000ffccff00ffccff00ffccff00ffccff00ffccff00ffccff000000000000000000ffccff00ffcc0000ffccff00ffcc0000ffccff0000000000ffccff0000000000ffccf0c0ffccf0c0ffccf0c0ffccf0c0ffccf0c0ffccf0c00000000000000000ffccccccffccccccffccccccffcccccc
  | 47 => 0xffccffccff00ff00ffccffccff00ff00ffccffccff00ff000000000000000000ffccffccf0c0f0c00000000000000000ffccffccf0c00000ffccffccf0c00000ffccffccccccccccffccffccccccccccffccffccc0c0c0c0ffccffccc0c0c0c0ffccffcc00000000ffccffcc00000000ffccffc0ffccffc0ffccffc0ffccffc0
  | 48 => 0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0fff0f0f0f0f0f0f0fff0f0f0f0f0f0f0fff0ccc0fff0ccc0fff0ccc0fff0ccc0fff00000fff00000fff00000fff00000ffccffccffccffccffccffccffccffccffccffccffccffcc0000000000000000ffccffccffcc0000ffccffccffcc0000ffccffccffc0ffc0ffccffccffc0ffc0
  | 49 => 0xfff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f0f0fff0fff0fff0f0f0fff0fff0fff00000fff0fff0fff00000fff0fff0ff00ff00fff0fff0ff00ff00fff0fff0f0f0f0f0fff0fff0f0f0f0f0fff0fff000000000fff0fff000000000fff0ff00f0f00000fff0ff00f0f00000fff0fcf0fff0fcf0fff0fcf0fff0fcf0
  | 50 => 0xfffcfffcf0f0f0f00000000000000000fffcfffc00000000ff00ff0000000000fffcffccfffcffccf0f00000f0f00000fffcfcfcfffcfcfcff000000ff000000fffcf0f0fffcf0f0fffcf0f0fffcf0f0fffcf0f0fffcf0f0ff000000ff000000fffcf0f0fffcf0f00000000000000000fffcf0f0ffcc0000fffcf0f0ffcc0000
  | 51 => 0xffff00000000ffffffff00000000ffffffff000000000000ffff000000000000ffff0000000000000000000000000000fffcfffcfffcfffcff00ff00ff00ff00fffcfffcfffcfffcf0f0f0f0f0f0f0f0fffcfffcfcfcfcfcff00ff0000000000fffcfffcf0f0f0f0fffcfffcf0f0f0f0fffcfffcf0f0f0f0ff00ff0000000000
  | 52 => 0xffff0000ffff00000000000000000000ffff0000fff00000ffff0000fff00000ffff0000fff00000ff000000ff000000ffff0000ff000000ffff0000ff000000ffff0000ff0000000000000000000000ffff0000f0f00000ffff0000f0f00000ffff0000f0f000000000000000000000ffff0000aaaa0000ffff0000aaaa0000
  | 53 => 0xffff333333333333ffff333333333333ffff3333333333330000000000000000ffff00ffffff00ffffff00ffffff00ffffff00ff00ff00ffffff00ff00ff00ffffff0000ffffffffffff0000ffffffffffff0000ffffffff0000000000000000ffff0000ffff00ffffff0000ffff00ffffff0000ffff0000ffff0000ffff0000
  | 54 => 0xffffaa8800000000ffffaa8800000000ffffaa00ffff0000ffffaa00ffff0000ffffaa00ff000000ffffaa00ff000000ffffaa00aa00aa00ffffaa00aa00aa00ffffaa00aa00aa000000000000000000ffffaa00aa000000ffffaa00aa000000ffff5555ffff55ffffff5555ffff55ffffff3333ffff33330000000000000000
  | 55 => 0xffffc0c0ff00c000ffffc0c0ff00c000ffffc0c0c0c0c0c0ffffc0c0c0c0c0c0ffffc0c000000000ffffc0c000000000ffffc000ffffc000ffffc000ffffc000ffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaa00ffffaaaaffffaa00ffffaaaaffff0000ffffaaaaffff0000ffffaa88ffffaa88ffffaa88ffffaa88
  | 56 => 0xffffccccffff0000ffffccccffff0000ffffccccccccccccffffccccccccccccffffcccc00000000ffffcccc00000000ffffcc00ffffcc00ffffcc00ffffcc00ffffcc00ffff0000ffffcc00ffff0000ffffcc00cc00cc00ffffcc00cc00cc00ffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffc0c0ffc0c0c0ffffc0c0ffc0c0c0
  | 57 => 0xfffff0f000000000fffff0f000000000fffff0f0000000000000000000000000fffff000fffff000fffff000fffff000fffff000fffff0000000000000000000fffff000f000f000fffff000f000f000fffff000f000f0000000000000000000ffffccccffffccccffffccccffffccccffffccccffffc0c0ffffccccffffc0c0
  | 58 => 0xfffff0f0ff00f0000000000000000000fffff0f0ff000000fffff0f0ff000000fffff0f0fcfcf0f0fffff0f0fcfcf0f0fffff0f0fcfcf0f00000000000000000fffff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f00000000000000000fffff0f0f0f00000fffff0f0f0f00000fffff0f0ccccc0c0fffff0f0ccccc0c0
  | 59 => 0xfffff0f0fffff0f0ff000000ff000000fffff0f0fffff0f00000000000000000fffff0f0fffff000ffff0000ffff0000fffff0f0ffff0000fffff0f0ffff0000fffff0f0fff0f0f0fffff0f0fff0f0f0fffff0f0fff0f0f0ff000000ff000000fffff0f0fff0f0f00000000000000000fffff0f0ff00f000fffff0f0ff00f000
  | 60 => 0xffffff00f0f0f000ffffff00f0f0f000ffffff00f0f00000ffffff00f0f00000ffffff00cccccc00ffffff00cccccc00ffffff0000000000ffffff0000000000fffffcfcfffffcfcffff0000ffff0000fffffcfcfffffcfcccccccccccccccccfffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0ffff0000ffff0000
  | 61 => 0xffffff00ffffff000000000000000000ffffff00ffffc000ffffff00ffffc000ffffff00ffff0000ffffff00ffff0000ffffff00ff00ff00ffffff00ff00ff00ffffff00ff00ff00ffff000000000000ffffff00ff00ff00ff00ff00ff000000ffffff00ff00ff000000000000000000ffffff00ff000000ffffff00ff000000
  | 62 => 0xfffffff000000000fffffff000000000fffffff000000000ff00ff0000000000ffffffccffffffccffff0000ffff0000ffffffccffffffccccccccccccccccccffffffccccccccccffffffccccccccccffffffc0ffff0000ffffffc0ffff0000ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ff000000ff000000
  | 63 => 0xfffffff0fffffff00000000000000000fffffff0ffffff00f0f0f0f000000000fffffff0fffff0f0ff00ff00ff000000fffffff0fffff0f0ff00ff0000000000fffffff0ffff0000fffffff0ffff0000fffffff0fff0f0f0ff00ff00ff000000fffffff0f0f0f0f0fffffff0f0f0f0f0fffffff0f0f0f0f00000000000000000
  | 64 => 0xffffffff00f000f0ffffffff00f000f0ffffffff0000ffffffffffff0000ffffffffffff0000ffff0000000000000000ffffffff000000ffffffffff000000ffffffffff00000000ffffffff00000000ffffffff00000000aaaaaa0000000000ffffffff000000000000000000000000fffffff0fffffff0fffffff0fffffff0
  | 65 => 0xffffffffaaaa0000ffffffffaaaa0000ffffffffaa88aa88ffffffffaa88aa88ffffffffaa88aa880000000000000000ffffffff55775577ffffffff55775577ffffffff55555555ffffffff55555555ffffffff33333333ffffffff33333333ffffffff333333330000000000000000ffffffff00ff00ffffffffff00ff00ff
  | 66 => 0xffffffffcc00cc00ffffffffcc00cc00ffffffffcc00c000ffffffffcc00c000ffffffffcc000000ffffffffcc000000ffffffffc0c0c0c0ffffffffc0c0c0c0ffffffffc000c000ffffffffc000c000ffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaa00ffffffffaaaaaa00ffffffffaaaaaa000000000000000000
  | 67 => 0xfffffffff0f0f0f0ff00ff0000000000fffffffff0f0f0f00000000000000000fffffffff0f00000fffffffff0f00000fffffffff0c0f0c0ffffffff00000000fffffffff000f0000000000000000000ffffffffccccccccffffffffccccccccffffffffccccc0c0ffffffffccccc0c0ffffffffcccc0000ffffffffcccc0000
  | 68 => 0xffffffffff00f000ffffffff00000000ffffffffff00c000ffffffffff00c000ffffffffff000000ffffffffff000000fffffffffcfcfcfcffffffff00000000fffffffffcfcfcfcccccccccccccccccfffffffffcf0fcf0cc00cc00cc00cc00fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0ffffffff00000000
  | 69 => 0xfffffffffff00000fffffffffff00000ffffffffffccffccccccccccccccccccffffffffffcc0000ffffffffffcc0000ffffffffffc0ffc0c0c0c0c0c0c0c0c0ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ff00ff00ff000000ffffffffff00ff00ff00ff0000000000ffffffffff00ff000000000000000000
  | 70 => 0xfffffffffffff0f0ffffffff00000000fffffffffffff0f0ffff0000ffff0000fffffffffffff0f00000000000000000ffffffffffffc0c0ffffffffffffc0c0ffffffffffff0000ffffffffffff0000fffffffffff0fff0ff00ff00ff00ff00fffffffffff0fff0f0f0f0f0f0f0f0f0fffffffffff0fff00000000000000000
  | 71 => 0xffffffffffffffff555555ff555555ffffffffffffffffff0f000f000f000f00ffffffffffffffff0000000000000000ffffffffffffff00ffffffffffffff00ffffffffffffff00ffff0000ffff0000ffffffffffffff000000000000000000fffffffffffff0f0fffffffffffff0f0fffffffffffff0f0ffffffffffff0000
  | 72 => 0xffffffffffffffffff000000ff000000fffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffff0f0f0f000000000ffffffffffffffffccccccccccccccccffffffffffffffffccc0ccc0ccc0ccc0ffffffffffffffffcc00cc00cc00cc00ffffffffffffffffc0c0c0c0c0c0c0c0ffffffffffffffffaaaaaaaaaa00aa00
  | 73 => 0xffffffffffffffffffffffff00000000ffffffffffffffffffff0000ffff0000ffffffffffffffffff00ff00ff000000ffffffffffffffffff00ff0000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x8000677300006739fffffffffffe00000038f9fc600000038f07e700003e1ffffffffffffffffffffc0000000ff007fffffffffffffe000003fc000003fffffffffffff8000000001fff8000000003fffc00000007fffffffffffffffffff0000000000000fffffffffffff
  | 1 => 0x988c000098c6000000000000000000c706038000000c70f81800008cc600008c6300000000000000000061e3c0c00000061c0f0e00019ffc00019ffffffffffffff8000000e3ffff8000000e3ffffc00033b9ffffffffffffffffffff0000001c7cfe3fffffffffffff
  | 2 => 0x8000ffff0000fffffffffffffffe000000ffffffe000000ffffffe0001ffe00001fff0000000000000000001fffff80000001fffffc00003fc000003fc00000000000000000003ffe0000000003ffc000000070780000707c0000000000000000007c03fe00000007c07ff0
  | 3 => 0x8067007300670039fffffffffffe00071f0001fc600038f00007e7003ffffe003ffffffffffffffffc0001ffffffffc0000ffffffffe007c03fc007c03fffffffffffff80003fc001fff80001fc003fffc00f8007800f8003ffffffffffff00007f800001f00003f800000f
  | 4 => 0x4600630046003180000000000000061e0001e0600030e000078701fe01fe01fe01fffffffffffffc003ffe000fffc001ffe001fffe019d9dcc019d9ce7fffffffffff8001c7ce3e7f18000e3ce3c1f9c0338039ffffffffffffffffffff00038f8000fe3fffffffffffff
  | 5 => 0xe0e0f000e0e0f8000000000000001f00f807fc0000f80f80ffe001c001e001c001f0000000000000003e00000ff80001f00001ffc0026002300260031800000000000000638000180e00031c0003e060023233180232318c0000000000000030f1878f0300018718703c3
  | 6 => 0xffff0000ffff00000000000000001ffffff8000000ffffff000101fe01fe01fe01fffffffffffffc003ffe000fffc001ffe001fffc03fc000003fc0000000000000000007ffc0000000003ffc000000007300798073007cc00000000000000f8f0003fe30007c70007ff3
  | 7 => 0x8d19190cfffffffffffffffffffe0e60e10708039fffffffffffff060ecee60e0ece73fffffffffffc03c03e71f3f8c03e01e71e0fce0c1c1c0c1c1c1c07fffffffffff807807c03e001807c03c03c001c07fffff807fffffffffffffffff000ffffffffff0007fffffffff
  | 8 => 0x915155a000000000000000000000c60dd06e9df40000000000000122a2ab40000000000000000000018c1ba0dd3be800000000000023c7c7c3c7c7c7c1ffffffffffff83f83fc1fe00f83fc1fc1fc007c68cffff8c8cffffffffffffffff073070fffffff070838fffffff
  | 9 => 0xf001f001f001f000000000000000fe00007f80000ff00007f0000183030183030300c0000000000001c01c00e000701c00e00e000300819198c181918c6000000000000060078c3c7818078038c381e18103030183030300c0000000000000c00f007800300f0070070003
  | 10 => 0xf1f1fff000000000000000000000fe0ff07ffffe00000000000011e3e3e1e3e3e3e0ffffffffffffc1fc1fe0ff007c1fe0fe0fe003c3c7c00007c7c00000000000000003f83fc00000003fc1fc00000007807f800f807f8000000000000007f0007ffc00007f8007ff8000
  | 11 => 0xf1fe0f01f1fe0f80000000000000fe0fff807fc00ff07ff80ffe11e3f7f3e3e3f7f9ffffffffffffc1fc1ff9ffc3fc1fe0ff9fff0fc3c7efe7c000000000000000000003f83ff3ff87f8000000000000478f8fff8f8f8fffffffffffffff07f07f83fffff07f83f83fffff
  | 12 => 0xfff1fff000000000000000000000fffff07ffffe00000000000011efe3efe3efe3e7ffffffffffffc1fcffe0ff3ffc1fe7fe0fe0ffe3c7ffffc7c7ffffffffffffffff83f83ffffffff83fc1ffffffff878fffff8000000000000000000007f07ffffffff0000000000000
  | 13 => 0x9327271327272709fffffffffffe11e11f08f81c611f08f08f00672242cee64242ce73fffffffffffc20c20271f3f8c20210271e0fce44848443fffffffffffffffffff84184042020707ffffffffffffc7ff8fff8fff8fffffffffffffff07ffff83fffff07ffff83fffff
  | 14 => 0x30606070606060380000000000007007003801fc070038038007e0448c8cc68c8c8c63000000000000c30c3c61e3c0cc3c61c61c0f0c81010181010100c0000000000001801800c007801800c00c001e04f9f9f8f9f9f9f87ffffffffffff0ff0ff87fc0ff0ff87f87f803f
  | 15 => 0x336746636767463180000000000071e71f30f1e0671f38f30e078666ce0000cece0000000000000000e3ce3e0000000e3e71e0000000cd819dc19d819ce0000000000001c79c00e3e7f01c7ce00e3c1f819333339b333331cc0000000000038c38f1c78fe338f1c71c703f3
  | 16 => 0x50e0a0f0a0e0a0f8000000000001901f00c807fc1900f80c80ffe0122a2a340000000000000000000018c1ba0dd03e80000000000002cd9d9dcd9d9d9ce7fffffffffff9c79c7ce3e7f19c7ce3ce3c1f999b3b38033b3b38000000000000038f38f9c7c00038f9c79c78000
  | 17 => 0x5db94663b9b946318000000000019e79e130f1e079e1cf130e0787bb73ffff7373ffffffffffffffff3cf3c3fffffff3c39e3fffffff76e6e7fee6e6e7fffffffffffffe79e7873c3fffe7873c73c7fffeedcdcce5cdcdce73fffffffffffcf3cf0e7870fccf0e78e78fc3c
  | 18 => 0xdfbfbf9fbfbfbfcfffffffffffff9ff9ffcffe1ff9ffcffcfff87ebf7f7f3e000000000000000000033ff3ff9ffc3fc000000000000376fee67ee6fee73ffffffffffffe79e7ff3c387fe7873ff3c7e1feedcffffdcdcffffffffffffffffcf3cf0fffffffcf0e78fffffff
  | 19 => 0xf6eaeaa5eaeaea52fffffffffffff39f22f91620bf22f92f92088bbf7f7f3f7f7f7f9fffffffffffff3ff3ff9ffc3ff3ff9ff9fff0fd7efefe7c000000000000000000067fe7ff3ff87f800000000000029535349d3535364c00000000000c8cc8f647b0e3c8f6476477c33
  | 20 => 0x4400400042000000000000000000000e1c0001c00000c0701fff7f75bf7f7f6adffffffffffffffffc7fe3c477fc7fe7fe61137dbffaabfabffa95fffffffffffffce7fffe4588ffc8bfffe48227fb757fd7f5757fabfffffffffffff9cf917fff11ff917c97ff844f
  | 21 => 0x8001000100010800000000000000c000006000000c0000060f00000000000000001000000000000000000000000000000000001e000001011081010108400000000000000007003870100700300301c1000200200202001000000000000000000e0000e0000e0060000380
  | 22 => 0x8101408141014840000000000000c00c006e00300dc06006cf01010202810000000000000000000001801800dc0060000000000000024545428000000000000000000003183741ba00d0000000000000040800000808004000000000000006006000000000600300007800
  | 23 => 0x40a0a250000000000000000000006006e0370e1a0000000000000
  | 24 => 0x4000000000000000000000000000000001c0000000000000000a0000001500000000000000000000003b80000000001eec000000140000002a00000000000000000000007700000000003dd8000000000000004000000000000000000000000000000000007800
  | 25 => 0x400000404000000000000000000001c000000001c00c0000000000008a00800095000000000000000000001c3b80038000019eec0000011400000000000000000000000000003877000000000000000000020002000200000000000000000000007000000e0000060000
  | 26 => 0x40452040404a900000000000000001c00e1dc401c00c00cf764000808a40000000000000000000000003801c3b88000000000000000100140101002a00000000000000000700007700070030003dd8000200280202005400000000000000000e0000ee000e0060007bb0
  | 27 => 0x9001500150015000000000000000c600006e80000dd00006d0000120000002a00000000000000000018c00000000001ba000000000024000000540000000000000000003180000000000374000000000040a0a2d0000005400000000000006006e0370efa0000000007bb0
  | 28 => 0x9101008000000000000000000000c60c00600030000000000000012002a000000000000000000000018c0000dd0000000000000000024445460000000000000000000003183041ba07c000000000000004800aad000000000000000000000630000374efa0000000000000
  | 29 => 0x9000000150000000000000000000c600000000000dd000000000012202a102a202b0800000000000018c1800dd00601ba0c00dbe02024405420000000000000000000003183001ba00c0000000000000048808040a880842000000000000063060030001806e8300307808
  | 30 => 0x9000050150000a80000000000000c60000001dc00dd000000f760120000a00000000000000000000018c0000003b80000000000000024000140000000000000000000003180000007700000000000000048000000a800000000000000000063000000000006e8000000000
  | 31 => 0x9001550000000000000000000000c600006e9dc0000000000000012002aa00000000000000000000018c0000dd3b80000000000000024005540000000000000000000003180001ba770000000000000004800a800a800a80000000000000063000037400006e8000368000
  | 32 => 0x9101500151015000000000000000c60c006e80000dd06006d0000122020100000000000000000000018c1800c0006000000000000002440000054400000000000000000318300000000037418000000004800aa80a800ad40000000000000630000374ee006e800036fbb0
  | 33 => 0x9101558151015ac0000000000000c60c006e9df00dd06006df77012202ab00000015000000000000018c1800dd3be0000000001eec024405560000000000000000000003183001ba77c000000000000004880a840000000000000000000006306003740180000000000000
  | 34 => 0x9151118000000000000000000000c60dd06081f00000000000000122a00b40000000000000000000018c1ba0003be80000000000000245400285454001400000000000031837400000d03741b4000005048a80000a8a800000000000000006306e800000006e8368000000
  | 35 => 0x9150000000000000000000000000c60dd00000000000000000000122a08842a2a084200000000000018c1ba01c38081ba0da0180e08245400005454000000000000000031837400000003741b4000000048a80000a8a800000000000000006306e800000006e8368000000
  | 36 => 0x9150050000000000000000000000c60dd0001dc00000000000000122a00002a2a000000000000000018c1ba00000001ba0da0000000245440205454421000000000000031837418000c03741b4183c04048a88040000000000000000000006306e83000180000000000000
  | 37 => 0x9151058000000a80000000000000c60dd0601df0000000000f760122a20b00000000000000000000018c1ba0c03be0000000000000024540140545402a000000000000031837400077003741b4003dd8048a80280000000000000000000006306e8000ee00000000000000
  | 38 => 0x9151508151515000000000000000c60dd06e80300dd06d06d0000122a2a100000000000000000000018c1ba0dd0060000000000000024545400545454000000000000003183741ba00003741b41b4000048a882c0a8a885600000000000006306e8300ef806e8368307bb8
  | 39 => 0x915155a000000000000000000000c60dd06e9df40000000000000122a2aa02a2a2b5000000000000018c1ba0dd3b801ba0da0dbeec024545540000000000000000000003183741ba7700000000000000048a8a840a8a8ac200000000000006306e837401806e836836f808
  | 40 => 0x24545568545456b40000000000003183741ba77d03741b41b7ddd048a8aad0000000000000000000006306e8374efa0000000000000
  | 41 => 0x20006000600060000000000000001800000f000001e00000e0000013001180130018c0000000000000031c0000c0700018e0001f0320003fffc0003fffffffffffffff8000003ffffff8000003ffffff8000233180002318c000000000000000001878f0300000018703c3
  | 42 => 0x400400404002000000000000000001c0001c0001c00c0000700000008800800084000000000000000000001c38000380000180e023c7c7c3c7c7c7c1ffffffffffff83f83fc1fe00f83fc1fc1fc0078103030183030300c0000000000000c00f007800300f0070070003
  | 43 => 0x2040000040400000000000000000600600000000060030000000004080000080800000000000000000c00c000000000c0060000000008001000100010000000000000001800000c000001800000c00000100020002000200000000000000030000018000003000001800000
  | 44 => 0x20400000404000000000000000006006000000000600300000000040808cc680808c63000000000000c00c0061e3c0cc0060061c0f0c81010181010100c0000000000001801800c007801800c00c001e0102020002020200000000000000030030018000003001801800000
  | 45 => 0x2200000046000000000000000000618000000000061e0000000000440000008c000000000000000000c300000000000c3c000000000081010181010100c0000000000001801800c007801800c00c001e010202030202020180000000000003003001800f0030018018003c0
  | 46 => 0x2200000046000000000000000000618000000000061e0000000000440c8c068c0c8c03000000000000c3003c61e000cc3c01c61c000c8803fc011803fc00000000000001860003ffe0001878003ffc000110023002300230000000000000030c000187800030f0001870000
  | 47 => 0x220046000000000000000000000061800030f0000000000000000044008c008c008c00000000000000c3000061e0000c3c00061c00008801000118010000000000000001860000c000001878000c00000110000002300000000000000000030c000000000030f0000000000
  | 48 => 0x224046600000000000000000000061860030f1e00000000000000044808c008c808c00000000000000c30c0061e0000c3c60061c000089010181190100c0000000000001861800c007801878c00c001e0110023002300230000000000000030c000187800030f0001870000
  | 49 => 0x224046604640463000000000000061860030f1e0061e30030e078044808cc000000000000000000000c30c0061e3c00000000000000089000001190000000000000000018618000000001878c00000000112023302320231800000000000030c3001878f0030f18018703c0
  | 50 => 0x224600004646000000000000000061861e000000061e30e0000000448c00008c8c0000000000000000c30c3c0000000c3c61c00000008918018d191800c60000000000018618780007819878c380001e1912300002323000000000000000030c30f000000030f1870000000
  | 51 => 0x224640604646403000000000000061861e3001e0061e30e3000780448c80c000000000000000000000c30c3c6003c00000000000000089180001191800000000000000018618780000001878c38000000112300000000000000000000000030c30f00000000000000000000
  | 52 => 0x224646004646460000000000000061861e30f000061e30e30e0000448c8c008c8c8c00000000000000c30c3c61e0000c3c61c61c000089190181191900c0000000000001861878c007801878c38c001e0112320300000000000000000000030c30f1800f000000000000000
  | 53 => 0x224646634646463180000000000061861e30f1e0661e30e30e0786448c8cc600000000000000000000c30c3c61e3c0c00000000000008919198c00000000000000000001861878c3c7818000000000000112323302323231800000000000030c30f1878f0030f18718703c0
  | 54 => 0xaf1f5f0f5f1f5f07fffffffffffe6fe0ff37f803e6ff07f37f001f45fe8dfe8dfe8dfffffffffffffcc33ffe61efffcc3dffe61dfffe891bfffd191bfffffffffffffff986187bffffff9878c3bffffff91237fff8000000000000000000030c30f7ffffff0000000000000
  | 55 => 0x814144a000000000000000000000c00dc06e1c340000000000000102000002020010000000000000018018000000001800c0001e000c99999cd999998e6000000000001c61c78e3c7f19c78e38e381f9d7afafb7afafaf9bffffffffffff37f37f9bfcf1f37f9bf9bf83cf
  | 56 => 0x9150000151500000000000000000c60dd00000000dd06d0000000000808a40000000000000000000000003801c3b8800000000000000000100010001000000000000000000000038000007000003000000000028000000540000000000000000000000ee00000000007bb0
  | 57 => 0x2b465773574657b98000000000006de61e36f9fc66df30e36ff7e6568caee600000000000000000000dbcc3c6df3f8c0000000000000ac0118015c011800000000000001b78000c3c0001b7c000c38000048a80280a8a805400000000000006306e8000ee006e8368007bb0
  | 58 => 0xc3878783878787c1ffffffffffff81f81fc0fe00781fc0fc0ff8068101c1e10101c1f0000000000003003001f00ff83001801f01ffc102020202020203000000000000060060030018006003003003e0015aba339ababa35cc0000000000036f36f9878fe336f9b79877bf3
  | 59 => 0xcc00ffff9800ffffffffffffffff8e0000fffffff8e0000ffffffe98013001300130000000000000031c00018e000031c00018e0000102020202020203000000000000060060030018006003003003e002040404000000000000000000000c00c0060030000000000000000
  | 60 => 0x4c980000989800000000000000018e18e000000018e0c70000000099013100000000000000000000031c30018e0c000000000000000132026202620263000000000000063860031c180063830031c3e0026404c4000000000000000000000c70c0063830000000000000000
  | 61 => 0x4c988080989880c00000000000018e18e0c0060018e0c70c00f80099310100000000000000000000031c31c1800c0000000000000001326200026262000000000000000638638300000063831c3000000664c33b9cc4c339cffffffffffffc70c701c7cfe3c706381c783f3
  | 62 => 0x4c98988c000000000000000000018e18e0c706038000000000000099313118000000000000000000031c31c18e0c070000000000000132626002626260000000000000063863831c000063831c31c0000264c404000000000000000000000c70c7060030000000000000000
  | 63 => 0x4c98deef9898def78000000000018e18e0f7f7e3f8e0c70f7eff9f99313f1f31313f8fffffffffffff1c31c18ffc07f1c18e18fff03f326263fe626263fffffffffffffe3863831c1fffe3831c31c3fffa64c4c464c4c4c63000000000000c70c70638301cc706386387c0c
  | 64 => 0x4e9e9e8f000000000000000000018f98fec7f603e000000000000199ff31ff31ff31ffffffffffffff1c3fff8e0ffff1c1fff8e1fffd33fe623263fe6318000000000006387fff1c180e6383fff1c3e06264c7c7e4c4c7c7f000000000000c70c707f83ffcc706387f87ffc
  | 65 => 0x4f9f988c9f9f98c60000000000018ff8ffc7060398ffc7fc70f8189f3f3118000000000000000000031ff1ff8e0c07000000000000033e7c7c3e7e7c7c1ffffffffffffe3fe3fc1fe00fe3ff1fc1fc007a74f4f47cf4f4f63c00000000000c7cc7f63fb01fc7f63f63f7c0f
  | 66 => 0xddb9b99cb9b9b9ce7fffffffffff9e79e1cf0e1f99e1cf1cf1f878a141412141414190000000000003203201900c383201901901f0c33e7e7e3e7e7e7f1ffffffffffffe3fe3ff1ff80fe3ff1ff1ffe07a7cfcfc780000000000000000000c7fc7fe3ff01f0000000000000
  | 67 => 0xdfbfbf9fbfbfbfcfffffffffffff9ff9ffcffe1ff9ffcffcfff87ebf7f7f3e000000000000000000033ff3ff9ffc3fc000000000000376e6e672e6e6e739fffffffffffe79e7873c387e67873c73c7e1e6edcdcce5cdcdce73fffffffffffcf3cf0e7870fccf0e78e78fc3c
  | 68 => 0x4d0098009d0098000000000000018e6000c7000018fd000c700000993939bd393939de0000000000031c31f98fcfbfb1f98f98f9fef932727378000000000000000000063863f31f9f7f000000000000026004e004e004e00000000000000c7000063f0000c7e00063e0000
  | 69 => 0x4d9d98dc000000000000000000018e78fdc707df800000000000009b313bb93b313bdc0000000000031cf1c18fdfbf31fb8e18fbfef1366277700000000000000000000639e3831fbf7e000000000000026cc00004ecc0000000000000000c73c700000000c7ee380000000
  | 70 => 0x60c0c0e0c0c0c0f0000000000001e01e00f007e01e00f00f00ff80c18181c000000000000000000003c03c01e00fc0000000000000018203020302030300000000000007806003c018007803003c03e0026cecc6e4ececc77000000000000c73c7ee383efcc7ee3ee387fbc
  | 71 => 0x6cd84060d8d84030000000000001ee1ee03001e01ee0f703000780c58d01018d8d0180000000000003c33c3d800c003c3de1d801f0018a031a0000000000000000000007866003c3d8000000000000000346a6a7500000000000000000000f60f6e7b73f1a0000000000000
  | 72 => 0x6e00de00de00de00000000000001ef8000f7f0001efe000f7e0000dc01bc0000000000000000000003df0001efe00000000000000001b36363b3636363d8000000000007b87b83dc1f8e7b83dc3dc3fe6366c4c466c6c4c63000000000000f70f70638301cf707b86387c0c
  | 73 => 0x6e98de8c00000000000000000001ef98e0f7f60380000000000000dd313119bd31318c000000000003df31c18e0c073dfd8e18e1f031ba62623000000000000000000007be63831c180e000000000000037234c006f234c00000000000000f7c30f6380000f7f1876380000
  | 74 => 0x6ed8deecded8def6000000000001ef9ee0f7f7e39efef70f7eff98ddb1bdd800000000000000000003df3dc1efefc700000000000001bb037b8000000000000000000007be7803dfdf800000000000000374c6f466f4c6f63000000000000f7cc707bfb01cf7f6387bf7c0c
  | 75 => 0x6ede988cdede98c6000000000001ef9efec706039efef7ec70f818ddbd311800000000000000000003df3dfd8e0c0700000000000001bb78512800000000000000000007be7bf81b870d0000000000000376f00006f6f0000000000000000f7cf7f0000000f7f7bf0000000
  | 76 => 0x6edede00dedede00000000000001ef9efef7f0001efef7ef7e0000ddbdb1d9bdbdb1ec000000000003df3dfdee0fc73dfdefdee1ff31bb7b03837b7b03c0000000000007be7bfbc01f807bfbdfbc03fe0376f607000000000000000000000f7cf7f7803f000000000000000
  | 77 => 0x6ededeef00000000000000000001ef9efef7f7e3e0000000000000ddbdbdde00000000000000000003df3dfdefefc7c0000000000001bb7b7a337b7b7b18000000000007be7bfbdfd80e7bfbdfbdfbe06376f6f4600000000000000000000f7cf7f7bfb01c0000000000000
  | 78 => 0x6f00df0015001500000000000001efe000f7f80000dd00006d0000c18181e000000150000000000003c03c01e00ff80000000001eec3fbfbfbbfababa94bfffffffffffffe7ffbffdf8ffc8be4be48222b76f6f77ef6f6f7bc00000000000f7cf7f7bfbf1ff7f7bf7bf7fcf
  | 79 => 0x7000e0f0e000e0f8000000000001f00000f807fc1f00000f80ffe0e001c001c001c000000000000003e00001f000003e00001f000001c000000380000000000000000007c000000000007c0000000000037efefff8a8a8ad6800000000000f7ff7ffbfffff06e836836fbba
  | 80 => 0x7000e000e000e000000000000001f00000f800001f00000f800000e001c0a1c001c150000000000003e00001f003b83e00001f01eec1c003800380038000000000000007c00003e000007c00003e000003850704870507064000000000000f80c807c030e0f806407c07c30
  | 81 => 0x7080e080e080e0c0000000000001f01800f806001f00c00f80f800e101c10000000000000000000003e03001f00c0000000000000001c203800382038000000000000007c06003e000007c03003e000003840404070404060000000000000f80c006003000f806006007c00
  | 82 => 0x70e00050e0e000a8000000000001f01f000001dc1f00f80000f760e1c00001c1c00000000000000003e03e000000003e01f000000003c3807c3f83807c1fffffffffffffc07c001fe00ffc03e001fc007b870000070700000000000000000f80f800000000f807c00000000
  | 83 => 0x70e08000e0e08000000000000001f01f00c000001f00f80c000000e1c080c1c1c08060000000000003e03e006003c03e01f006000f01c381000383810000000000000007c07c00c000007c03e00c000003870000070700000000000000000f80f800000000f807c00000000
  | 84 => 0x70e0e000e0e0e000000000000001f01f00f800001f00f80f800000e1c10101c1c10180000000000003e03e01800c003e01f01801f001c382020383800000000000000007c07c030018007c03e000000003870404000000000000000000000f80f8060030000000000000000
  | 85 => 0x70e0e0f0e0e0e0f8000000000001f01f00f807fc1f00f80f80ffe0e1c1c1e000000000000000000003e03e01f00ff800000000000001c383820383838300000000000007c07c03e018007c03e03e03e003870704070707000000000000000f80f807c03000f807c07c00000
  | 86 => 0xfdb9f99cf9b9f9ce7ffffffffffffe79e1ff0e1f9fe1cf1ff1f879e1ffc1ffc1ffc1ffffffffffffffe03ffff00ffffe01ffff01ffffc3fc03ff83fc03ffffffffffffffc07ffc001ffffc03ffc003ffff8707ffff0707ffffffffffffffff80f807fffffff807c07ffffff
  | 87 => 0x7900f500f500f500000000000001fc6000fee8001fdd000fed0001edd5d5ebd5d5d5f5ffffffffffffe73e45f22ff97e45f25f25ffd7dbffaabfabffa95fffffffffffffce7fffe4588ffc8bfffe48227fefcfcfe7cfcfcff3fffffffffffff3ff0ff87ffcff0ff8ff8fffc
  | 88 => 0x79e01500f5e01500000000000001fc7f0006e8001fddf8006d0000f3c00001ebc00000000000000003f8fe000000003fbbf000000001e4578003d4578000000000000007f18377e000007f741b7e000003c8070007a807000000000000000fe30007c00000fee8007c00000
  | 89 => 0x79f5f5faf5f5f5fd000000000001fc7fddfeefff5fddfedfedfff4f3ea00a1c1c00000000000000003f8ffba0003b83e01f000000001e7d4402383800000000000000007f1ff7418000c7c03e000000003cfa80007afa8000000000000000fe3fee8000000feeff68000000
  | 90 => 0x7200e000e600e000000000000001f18000f800001f1e000f800000e1c1c1e1c1c1c1f0000000000003e03e01f00ff83e01f01f01ffc1c380000383800000000000000007c07c000000007c03e000000003870000070700000000000000000f80f800000000f807c00000000
  | 91 => 0x7246e000e646e000000000000001f1861ef800001f1e30ef800000e401cc01cc01cc00000000000003e30001f1e0003e3c001f1c0001c803980000000000000000000007c60003e3c00000000000000003900700073007000000000000000f8c0007c00000f8f0007c00000
  | 92 => 0x72e00000e6e00000000000000001f19f000000001f1ef800000000e501cd01cd01cd80000000000003e33001f1ec003e3d801f1df001ca039a0000000000000000000007c66003e3d800000000000000039237331f3237318c00000000000f8c30f7c78f03f8f1877c703c3
  | 93 => 0x72e0e6f000000000000000000001f19f00f8f7fc00000000000000e5c1cde1cdc1cdf0000000000003e33e01f1eff83e3df01f1dffc1cb839bc000000000000000000007c67c03e3dff000000000000003970730073707300000000000000f8cf807c78000f8f7c07c70000
  | 94 => 0x72e64663e6e64631800000000001f19f1e30f1e07f1ef8e30e0786e5cc0001cdcc0000000000000003e33e3c0000003e3df1c0000001cb9800039b980000000000000007c67c780000007c7be38000000397073787370737c000000000000f8cf807c7bfe0f8f7c07c77ff0
  | 95 => 0x72e6e0f0e6e6e0f8000000000001f19f1ef807fc1f1ef8ef80ffe0e5cdc1e000000000000000000003e33e3df00ff800000000000001cb9a020000000000000000000007c67c7b00180000000000000003973400073734000000000000000f8cf8f6000000f8f7c76000000
  | 96 => 0x72e6e6f3e6e6e6f9800000000001f19f1ef8f7fc7f1ef8ef8effe6e5cdcde600000000000000000003e33e3df1eff8c0000000000001cb9b98039b9b9800000000000007c67c7be3c0007c7be3be38000397370787373707c000000000000f8cf8f7c03fe0f8f7c77c07ff0
  | 97 => 0x7c98f88cf898f8c6000000000001fe18e0ff06039fe0c70ff0f818f9313119f131318c000000000003fc31c18e0c073fc18e18e1f031f103e183e103e0c0000000000007f81803fc07807f80c03fc01e03e007c007c007c00000000000000ff00007f80000ff00007f80000
  | 98 => 0x7cf8988cf8f898c6000000000001fe1fe0c706039fe0ff0c70f818f9f00001f1f00000000000000003fc3fc00000003fc1fe00000001f3826003e3826000000000000007f87c031c00007f83e031c00003e6c7c767c6c7c7b000000000000ff0f707f83f1cff07b87f87fcc
  | 99 => 0x7cf8f8fcf8f8f8fe000000000001fe1fe0ff07ff9fe0ff0ff0fff8f9f1f119f1f1f18c000000000003fc3fc1fe0c073fc1fe1fe1f031f3e3e003e3e3e000000000000007f87f83fc00007f83fc3fc00003e7c70787c7c707c000000000000ff0ff07c03fe0ff07f87c07ff0
  | 100 => 0x7e98fe8cfe98fec6000000000001ff98e0fff6039ffec70ffef818fd31fd19c001c000000000000003ff31c1ffec073e00001f000001fa63fa3000000000000000000007fe6383ffd80e00000000000003f4c73007f4c7300000000000000ffcc707c78000fff6387c70000
  | 101 => 0x7efe988c00000000000000000001ff9ffec7060380000000000000fdfc0001c1c00000000000000003ff3ffc0000003e01f000000001fb9bfbce60026000000000000007fe7c7bffdff1e3800031c00003f6f7f77f0007000000000000000ffcf7f7ffbf1ff800007c00000
  | 102 => 0x7efefeff989898c6000000000001ff9ffefff7fff8e0c70c70f818fdfdbddfc1c00000000000000003ff3ffdefefc7fe01f000000001fbfa6233fbfa6318000000000007fe7ffb1c180e7ffbffb1c3e063f7f4c4670700000000000000000ffcfff638301cf807c00000000
  | 103 => 0xff0000ffff0000ffffffffffffffffe0000007ffffff000000fffefe000001fe000000000000000003ffc0000000003ffe0000000001fc00000000000000000000000007ff800000000000000000000003f7f7f7ff070707c000000000000ffcfff7ffbffff807c07c07ff0
  | 104 => 0x7f00e00000000000000000000001ffe000f8000000000000000000fe013001fe013000000000000003ffc0018e00003ffe0018e00001fc02600000000000000000000007ff80031c000000000000000003f800a807f800a80000000000000fff0000374000fff8000368000
  | 105 => 0x7f00ff0000000000000000000001ffe000fff80000000000000000fe01f001fe01f000000000000003ffc001fe00003ffe001fe00001fc03e00380038000000000000007ff8003fc00007c00003e000003f8070007f807000000000000000fff0007c00000fff8007c00000
  | 106 => 0xff00ffffff00ffffffffffffffffffe000ffffffffff000ffffffefe01fffe00000000000000000003ffc001ffffffc0000000000003fc03fc3ffc03fc1fffffffffffffff8003ffe00ffffc003ffc007bf807f807f807f80000000000000fff0007ffc000fff8007ff8000
  | 107 => 0xffb9b99cffb9b9ce7ffffffffffffff9e1cf0e1f9fffcf1cf1f878ff73733800000000000000000003fff3c39e1c3f00000000000003fc7ffc3ffc7ffc1fffffffffffffff83ffffe00ffffc1ffffc007ff8f8f87ff8f8f83fffffffffffffff07f83fc01ffff83f83f800f
  | 108 => 0x7f00005000000000000000000001ffe0000001dc00000000000000fe000001fe000000000000000003ffc0000000003ffe0000000003ffabfebfffabfd5ffffffffffffffffc8bfff88fffffe4bffc227bfdcffce00000000000000000000fffcf0ffff0fc0000000000000
  | 109 => 0x7f040000ff040000000000000001ffe01c0000001fff00c0000000fe01fe01fe01fe00000000000003ffc001fff0003ffe001ffe0001fc038003fc038000000000000007ff8003e000007ffc003e000003f8000287f800054000000000000fff0000000ee0fff8000007bb0
  | 110 => 0x7f15ff5aff15ffad000000000001ffe0ddfff9df5fff06dffff774fe2bfea1fe2bff50000000000003ffc1bbfff3b83ffe0dbfffeec1fc57fc03fc57fc00000000000007ff8377ffe0007ffc1b7ffc0003f827fa97f827fd4800000000000fff00e7ffcee2fff8067fffbb2
  | 111 => 0x7f00e000ff00e000000000000001ffe000f800001fff000f800000fe000001fe000000000000000003ffc0000000003ffe0000000001fc000003fc000000000000000007ff80000000007ffc0000000003f807f807f807f80000000000000fff0007ffc000fff8007ff8000
  | 112 => 0x7f40ff00ff40ff00000000000001ffe600fff8001fff300fff0000fe8080c1fe808060000000000003ffcc006003c03ffe6006000f01fc03fc03fc03fc00000000000007ff8003ffe0007ffc003ffc0003f8070007f807000000000000000fff0007c00000fff8007c00000
  | 113 => 0x7f46ff00ff46ff00000000000001ffe61efff8001fff30efff0000fe8c8cc7fe8c8c63000000000003ffcc3c61e3c0fffe61c61c0f0dfd180003fd180000000000000007ff98780000007ffcc380000003fa07fb07fa07f98000000000000fff3007ffcf00fff9807ff83c0
  | 114 => 0x7f808080ff8080c0000000000001fff800c006001fffc00c00f800ff01010000000000000000000003fff001800c0000000000000001fd1bfd8ffd1bfcc6000000000007ff987bffe781fffcc3bffc1e1bfa37f807fa37f80000000000000fff30f7ffc000fff9877ff8000
  | 115 => 0x7f980000ff980000000000000001fff8e00000001fffc700000000ff30000000000000000000000003fff1c000000000000000000001fe03fe03fe03ff00000000000007ffe003fff8007fff003fffe003fc07fc000000000000000000000fffc007fff0000000000000000
  | 116 => 0x7f98988cff9898c6000000000001fff8e0c706039fffc70c70f818ff31311800000000000000000003fff1c18e0c0700000000000001fe626003fe626000000000000007ffe3831c00007fff1c31c00003fcc23007fcc2300000000000000fffc701878000fffe381870000
  | 117 => 0x7f98e08000000000000000000001fff8e0f8060000000000000000ff31c001ff31c000000000000003fff1c1f000003fff8e1f000001fe637a33fe637b18000000000007ffe383dfd80e7fff1c3dfbe063fcc6f4600000000000000000000fffc707bfb01c0000000000000
  | 118 => 0x7f98f88cff98f8c6000000000001fff8e0ff06039fffc70ff0f818ff31f119c001c000000000000003fff1c1fe0c073e00001f000001fe63e23000000000000000000007ffe383fc180e00000000000003fcc70407fcc7060000000000000fffc707c03000fffe387c07c00
  | 119 => 0x7f98ff8ce000e000000000000001fff8e0fffe039f00000f800000ff31ff1800000000000000000003fff1c1fffc0700000000000001fe63fe03fc03fc00000000000007ffe383fff8007ffc003ffc0003fcc7f807fcc7f80000000000000fffc707ffc000fffe387ff8000
  | 120 => 0x7fdeffefff00ff00000000000001fffefeffffe3ffff000fff0000ffbdffde8c8c8c63000000000003fffdfdffffc7cc3c61c61c0f0dfe63fe33fe63ff18000000000007ffe383fff80e7fff1c3fffe063fcc7fc67f807f80000000000000fffc707fff01cfff8007ff8000
  | 121 => 0x7fe09880ffe098c0000000000001ffff00c706001ffff80c70f800ffc13001ffc13000000000000003fffe018e00003ffff018e00001ff811983ff8118c0000000000007fffc00c3c7807fffe00c381e03ff000007ff00000000000000000ffff800000000ffffc00000000
  | 122 => 0x7fe0e0f0ff000000000000000001ffff00f807fc1fff0000000000ffc1c1e1c1c1c000000000000003fffe01f00ff83e01f01f000001ff8383c000000000000000000007fffc03e01ff000000000000003ff070007ff07000000000000000ffff807c00000ffffc07c00000
  | 123 => 0x7fe0fff000000000000000000001ffff00fffffc00000000000000ffc1fe01ffc1fe00000000000003fffe01fff0003ffff01ffe0001ff83fc03ff83fc00000000000007fffc03ffe0007fffe03ffc0003ff070787ff0707c000000000000ffff807c03fe0ffffc07c07ff0
  | 124 => 0x7fe64663ffe64631800000000001ffff1e30f1e07ffff8e30e0786ffc1fe01ffc1fe00000000000003fffe01fff0003ffff01ffe0001ff83ffc3ff83ffe0000000000007fffc03fffff07fffe03fffff83ff07ff870007000000000000000ffff807ffffe0f800007c00000
  | 125 => 0x7ff80000fff80000000000000001ffffe00000001fffff00000000fff00001c1c00000000000000003ffffc00000003e01f000000001ff9bffcffc03fc00000000000007fffc7bfffff1fffc003ffc0003ff37ff9a3232318c00000000000ffff8f7ffffe330f18718703c3
  | 126 => 0x7ff8ff00fff8ff00000000000001ffffe0fff8001fffff0fff0000fff1f119c1c1c000000000000003ffffc1fe0c073e01f01f000001ffe26233ffe26318000000000007ffff831c180e7ffffc31c3e063ffc4c4600000000000000000000fffff0638301c0000000000000
  | 127 => 0x7ff8fffc00000000000000000001ffffe0ffffff80000000000000fff1ffe131300000000000000003ffffc1fffff831c18e00000001ffe3fe3383838000000000000007ffff83fff80e7c03e03e000003ffc7fc670700000000000000000fffff07fff01cf807c00000000
  | 128 => 0x7fff0000ffff0000000000000001ffffff0000001ffffff0000000fffe00002a000000000000000003fffffe00000001ba0000000001fffc000000000000000000000007fffffc00000000000000000003ffc7ffe7ffc7fff000000000000fffff07fffffcfffff87fffffc
  | 129 => 0x7fff180cffff1806000000000001ffffff0700039ffffff0700019fffe01fffffe01fffffffffffffffffffe000fffffffffe001fffdfffc03fc00000000000000000007fffffc001fff80000000000007fff8007ffff8003ffffffffffffffffff800001fffffff800000f
  | 130 => 0xffffeaa5ffffea52fffffffffffffffffff91620bfffffff92088bffff7339ffff739cffffffffffffffffff9e1c3f3ffffff9e3f0f1fffee67000000000000000000007ffffff3c387e00000000000007fff8f87ffff8f83ffffffffffffffffff83fc01fffffff83f800f
  | 131 => 0x7fff1500ffff1500000000000001ffffff06e8001ffffff06d0000fffe08a5fffe0952000000000003fffffe01c3b8bfffffe019eec9fffc114800000000000000000007fffffc03877100000000000007ffffdd6fffffdab7fffffffffffffffffff8f11dffffffff9844d
  | 132 => 0x7fff0000ffff0000000000000001ffffff0000001ffffff0000000fffe2ab5fffe2b5a000000000003fffffe0dd3bebfffffe0dbeee9fffc5543fffc56a0000000000007fffffc1ba7707fffffc1b7dd83fff8aa800000000000000000000ffffff8374ee00000000000000
  | 133 => 0x7fff4060ffff4030000000000001ffffff3001e01ffffff3000780fffe8001fffe8000000000000003fffffe6000003fffffe6000001fffd0003fffd0000000000000007fffffcc000007fffffcc000003fff80007fff8000000000000000ffffff8000000ffffff8000000
  | 134 => 0x7fff808000000000000000000001ffffffc0060000000000000000fffe8cc7fffe8c63000000000003fffffe61e3c0ffffffe61c0f0dfffd1803fffd1800000000000007fffffcc3c0007fffffcc380003fffa3007fffa300000000000000ffffff9878000ffffff9870000
  | 135 => 0x7fff988ce0e00000000000000001ffffffc706039f00f800000000ffff311800000000000000000003ffffff8e0c0700000000000001fffe6003fffe6000000000000007ffffff1c00007ffffff1c00003fffc0407fff8000000000000000ffffffe003000ffffff8000000
  | 136 => 0x7fffdeef46464631800000000001fffffff7f7e3e61e30e30e0786ffffb1d880808060000000000003ffffffee0fc70c006006000f01fffe6233fffe6318000000000007ffffff1c180e7ffffff1c3e063fffcc467fff8000000000000000ffffffe38301cffffff8000000
  | 137 => 0x7fffe080ffff0000000000000001fffffff806001ffffff0000000ffffc001ffffc000000000000003fffffff000003fffffff000001ffff8003ffff8000000000000007ffffffe000007ffffffe000003fffef77ffff8000000000000000fffffffbfbf1fffffff8000000
  | 138 => 0x7fffe0f0ffffe0f8000000000001fffffff807fc1fffffff80ffe0ffffc1e1c1c1c000000000000003fffffff00ff83e01f01f000001ffff83c383800000000000000007ffffffe01ff07c03e000000003ffff07800000000000000000000fffffffc03fe00000000000000
  | 139 => 0x7ffff800fffff800000000000001ffffffff00001ffffffff00000ffffcde68c8c8c63000000000003fffffff1eff8cc3c61c61c0f0dffff9803ffff9800000000000007ffffffe3c0007ffffffe380003ffff07800000000000000000000fffffffc03fe00000000000000
  | 140 => 0x7fffff00ffffff00000000000001fffffffff8001fffffffff0000fffff1f9c1c1c1f0000000000003fffffffe0fff3e01f01f01ffc1ffffe3f262626318000000000007fffffffc1ffe63831c31c3e063ffffc7e00000000000000000000ffffffff83ffc0000000000000
  | 141 => 0x7fffff8cffff0000000000000001fffffffffe039ffffff0000000ffffff19fe01fe00000000000003fffffffffc073ffe001ffe0001fffffe3000000000000000000007fffffffff80e00000000000003fffff807fffff80000000000000fffffffffc000fffffffff8000
  | 142 => 0x7ffffff0ff00ff00000000000001fffffffffffc1fff000fff0000ffffffe000000000000000000003fffffffffff800000000000001fffffe33ffffff18000000000007fffffffff80e7fffffffffe063fffffc67fffff80000000000000ffffffffff01cfffffffff8000
  | 143 => 0xffffffffeaffea57ffffffffffffffffffffffffff22ffff92089efffffffec0c0c070000000000003ffffffffffffce007007000fc1fffffffc00000000000000000007ffffffffffff80000000000003ffffff87ffffffc000000000000fffffffffffe0ffffffffffff0
  | 144 => 0x7fffffff40404030000000000001ffffffffffffe6003003000780fffffffe80808060000000000003ffffffffffffcc006006000f01fffffffc00000000000000000007ffffffffffff80000000000003fffffff8a8a8054000000000000fffffffffffff06e8368007bb0
  | 145 => 0x7fffffffe000e000000000000001ffffffffffffff00000f800000ffffffff3131318c000000000003fffffffffffff1c18e18e1f031fffffffe62600000000000000007ffffffffffffe3831c00000003fffffffa3232318c00000000000fffffffffffff30f18718703c3
  | 146 => 0x7fffffffffff0000000000000001fffffffffffffffffff0000000fffffffffe01fe00000000000003fffffffffffffffe001ffe0001ffffffff83838000000000000007fffffffffffffc03e03e000003ffffffff0700000000000000000ffffffffffffff807c00000000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xc0000180000000184888000000018902200000000000000000000063fffffc000000066003ffdffffffefffc000000000000000000003e00007800000000199f800000000266780000000000000000000003fffff0000000000000ff7ffffffbfff
  | 1 => 0x33f80067e000000e73667e000000e76b99e000000000000000000057b000afc00000166e9c3c00000167c373c000000000000000000033e000678000000613bbf80000006266ef80000000000000000000603fffff0000000c24440ff7ffffffbfff
  | 2 => 0x3ff8007fe000000ff7eefe000000fffbbbe00000000000000000007fc000ff0000001fefddc0000001fff77400000000000000000000fc0001f80000003fde2200000003ffc88800000000000000000001e70003cc0000007e277700000007e4ddd0
  | 3 => 0x3000006000000309000110000018900004400000000000000000001fff003ffc0000cdfefddfc00006dfff777c000000000000000000303e00607800019800199f80000d80026678000000000000000000600c00c03000033000000f00001b000000f
  | 4 => 0xac0d81581e00166e000561e000b3e0001d9e000000000000000000e00401c00000171200062c0000b920018880000000000000000000c300018600000c24612660000062462419800000000000000000018003fffff0001848000880ff7ffffffbfff
  | 5 => 0xf3ce01e798001f89fc4ffe0000fc9fc9ffe0000000000000000001e01c03c030003f12000eec0001f92001bb80000000000000000003303e06607800739800199f80039d8003667800000000000000000575ec0aebf000b3759baf0f00059f59f0fcf
  | 6 => 0xfff001ffe0001fefff79980000ffffff6660000000000000000001f81f03f03c003fde000eefc001ffe001bbbc000000000000000003f00007e000007fbc0004400003ffc0011100000000000000000007e07c0fc0f000ff78003bbf0007ff8006eef
  | 7 => 0x7ffffe0000000000001fefffffff7ffe000000000000000002018000030001402031911000200003120440000000000000000004000000000002804002000000400000000000000000000000000007fffc0ffff000ff7ffbffff0007fffffffff
  | 8 => 0x5782b00000004abdd02a3574010000000800000000000000000000a13d60000000940a8bdd59e802000000100000000000000000000040000000000028040020000004000000000000000000000000000001ffc003ff0000007fbf77f0000007ffdddf
  | 9 => 0x7003006006007a01003b0000076000036000000000000000000000c18630c30cc0e00cc066003c0cc06c06c003c00000000000000001c3af61875f81e81dacfd38781d80dacf86e78000000000000000038618c30c3303d03b01d800f03b01b01b000f
  | 10 => 0x70c3f80000007a07603b667e010000000800000000000000000000e18630c30cc0f40ec076003c0ec06c06c003c00000000000000001c30001860001e81d802000001d80d800000000000000000000000381f80303f003d0087ffc44003b0007ff9110
  | 11 => 0x70fce061f9807a076fcceee0076036fc9bba000000000000000000e1ae70c35cc0f40ec9f741fc0ec06c9ef407c00000000000000001c35ce0000001e81d93ee83f8040000002000000000000000000003861fc30c3f03d03b01db33f03b01b01b4ccf
  | 12 => 0x7fc3f80000007bfff03b777e010000000800000000000000000000e78630cf0cc0f46fe076223c0ec37e06c08bc00000000000000001c3ffe187ff81e81dbfffbbf81d80dbffeeef80000000000000000387ffc0000003d03b7fff77f0080000004000
  | 13 => 0x9104008208010e111088818011108108100600000000000000000102180104300208202309130020210231204c00000000000000000204101fffff84104042020607fbffffffdfff800000000000000003fe1fc3fc3f03dfff81dbbbf03b7ff81b6eef
  | 14 => 0x1830c018618030430918499803091891890660000000000000000022410020820041443021830004302102100c00000000000000000040820041040080082041060008204204201800000000000000000078e38c71c730bf0bb85dc0cf0bb85b85b803f
  | 15 => 0x19308018610030e31910c19003191891080640000000000000000032600030c00061c63201022006323120000880000000000000000064c300618600c38c646326600c6462462419800000000000000000c98600c30c018718c8c64cc018c8c48c48330
  | 16 => 0x28f14e29e298985f894c0f7e0981fc94c1fde000000000000000005ab2c600000139d3aa9d543e80200000010000000000000000000064c300618600c38c646326600c6462462419800000000000000000c98600c30c018718c8c64cc018c8c48c48330
  | 17 => 0x2852bda8a57e984981b374f1e9814c1b3e5bde000000000000000050a384514701309302b8953c1302982b93c4c00000000000000000a1453ea28a7a6126053039ffa605305307e7f80000000000000001428a11451404c24c0a6050f04c0a60a60f030
  | 18 => 0x29514228a28098e9914c8a1e09914c14c1e060000000000000000052a28400000131d32299143c002000000100000000000000000000a1750ea2ea1a61279d30287fa6053dd30781f80000000000000001429ffd453ff4c24c0ffbf7ff4c0a60ffffdff
  | 19 => 0x428614c30c2b431422a11420b422a12a12088a00000000000000005ebae75d75cd3fd3ee9f743fd3ee9ee9efc0fc0000000000000000bd75ce0000027fa7dd3ee87f8040000002000000000000000000017aeb9d75d734ff4fba7dd0ff4fba7ba7bf03f
  | 20 => 0xffffffffffffffff9520a814415024a21812e1c0025c10812c17000000000000000000850c298618568628454228416845425424111400000000000000010a38570c70bd0c519a845087d08a8da848227800000000000000021431ae18637a18a11519a10fa1150951b044f
  | 21 => 0xffffffffffffffffa4412a2482508c088046224608c4440464f101ffffffffffffffff4892564924a91811888c448e91888c88c9e22bfffffffffffffffe54a2a45145509289704b870509704b04b05c57fffffffffffffffca94440a288812512e0860e0012e0960840b80
  | 22 => 0xffffffffffffffffb549ab349354aca8d456e2c74adc46456cf315ffffffffffffffff6a93560000015951a8adc58e80200000010003fffffffffffffffe9524ac00000232a3511a891d00400000020007fffffffffffffffd2248512490846046222012304622322207880
  | 23 => 0xffffffffffffffffb871c038e380b84b895c49980b895c95c96661ffffffffffffffff70e00071c0017097120002201712b920008883fffffffffffffffee00700e00e02e100017122202e240017248887fffffffffffffffdab4d580000056556e2b71e3a0080000004000
  | 24 => 0xffffffffffffffffbd01c03c0380bce0105cc8880bdd0005c92221ffffffffffffffff78f3d679e7a978979abcd7be979abdabdbeeebfffffffffffffffee1c728e38e42e12e25712f782e25725727dd87fffffffffffffffdc38e51c71c85c25c4ae25ef05c4ae4ae4fbb0
  | 25 => 0xffffffffffffffffbd78003cf000bcebdd0081100bdd5ed0004441ffffffffffffffff7ae3d479c7a179d732bdd7bc17bab92bdbeec3fffffffffffffffef5c7a8000002f3ae657baf7800400000020007fffffffffffffffde80f01e01e05e70082f744405ee8002f69110
  | 26 => 0xffffffffffffffffbd79eb3cf3d4bcebdd5eebdf4bdd5ed5edf775ffffffffffffffff7af3d600000179d7babdd7be80200000010003fffffffffffffffef5e7acf3cf52f3af757baf7d2f757b57b7ddd7fffffffffffffffdebce51e79c85e75eeae65ef05eeaf6ae4fbb0
  | 27 => 0xffffffffffffffffbd01e03c03c0bce0105ee8880bdd0005ed2221ffffffffffffffff7a038078070179c020b9911017ba000b924443fffffffffffffffef40000f00002f380400200002f740000000007fffffffffffffffdebcf59c71c85e75eeaf75efa5ccae4ae4fbb0
  | 28 => 0xffffffffffffffffbd492b000000bce8d446a24740100000008001ffffffffffffffff7a83d400000179d120bdd59c00200000010003fffffffffffffffef54788000002f3a6457baa7800400000020007fffffffffffffffde80f58000005e70082f7567a0080000004000
  | 29 => 0xffffffffffffffffbd70003ce000bceb990081100bdd5c90004441ffffffffffffffff7a93d67927a979d1a8bdd59e97ba8c8bdbe66bfffffffffffffffef527ac000002f3a3517bab3d00400000020007fffffffffffffffdea4959e492a5e746a235123a5eea32232788a
  | 30 => 0xffffffffffffffffbd71ca3ce390bceb995ccbde0bdd5c95c9f761ffffffffffffffff7ae39471c70179d732b997bc1732b92b93ccc3fffffffffffffffef5c728000002f3ae65732f7800400000020007fffffffffffffffdeb8e01e71c05e75ccae64cc05eeae4ae4b330
  | 31 => 0xffffffffffffffffbd71ea38e380bceb995eebde0b995c95c9e661ffffffffffffffff7ae3d470070179d732bdd7bc1732000b934443fffffffffffffffef5c7a8000002f3ae657baf7800400000020007fffffffffffffffdeb8f01e71e05e75ccaf74cc05eeae4af6b330
  | 32 => 0xffffffffffffffffbd79e03cf3c0bcebdd5ee9980bdd5ed5ed6661ffffffffffffffff7af3d671c70179d7babdd7be9732b92b93ccc3fffffffffffffffef5e000f3c002f3af740204402f757b40011107fffffffffffffffdeb8f51e71e85e75ccaf75ef05eeae4af6fbb0
  | 33 => 0xffffffffffffffffbd79eb3cf3d4bcebdd5eebdf4bdd5ed5edf775ffffffffffffffff7af3d671c72179d7babdd7be9732b92b93eec3fffffffffffffffef5e7ac000002f3af757baf7d00400000020007fffffffffffffffdebcf59c71c05e75eeaf75efa5ccae4ae4f330
  | 34 => 0xffffffffffffffffbd7942000000bcebdd4c8b1e00100000008001ffffffffffffffff7af01600000179d7ba0106ae80200000010003fffffffffffffffef5e004f3c012f3af740204452f757b40011157fffffffffffffffdebc001e78005e75ee80408805eeaf68002220
  | 35 => 0xffffffffffffffffbd790a000000bcebdd44835600100000008001ffffffffffffffff7af15279e2a979d7ba25c3a297babda258aeabfffffffffffffffef5e200f3c402f3af744306402f757b44211907fffffffffffffffdebc149e782a5e75ee8150a8a5eeaf68122aaa
  | 36 => 0xffffffffffffffffbd79ca000000bcebdd5ccbde00100000008001ffffffffffffffff7af38079e70179d7bab9933017babdab92ccc3fffffffffffffffef5e4acf3c952f3af751a8d5d2f757b5193d557fffffffffffffffdebc958000005e75eea351aba0080000004000
  | 37 => 0xffffffffffffffffbd79eb38e390bcebdd5eebdf4b995c95c9f761ffffffffffffffff7af3d600000179d7babdd7be80200000010003fffffffffffffffef5e728f3ce42f3af75732f782f757b5727dd87fffffffffffffffdebce51c70005e75eeae65ef05ccae48006220
  | 38 => 0xffffffffffffffffbd79eb3cf3c0bcebdd5eebdf4bdd5ed5ede661ffffffffffffffff7af3d600000179d7babdd7be80200000010003fffffffffffffffef5e780f3cf02f3af757ba6602f757b57b59987fffffffffffffffdebcf59e79ea5e75eeaf75efa5eeaf6af6fbba
  | 39 => 0xffffffffffffffffbd79eb000000bcebdd5eebdf40100000008001ffffffffffffffff7af3d479e7a179d7babdd7bc17babdabdbeec3fffffffffffffffef5e7a8000002f3af757baf7800400000020007fffffffffffffffdebcf59e79ea5e75eeaf75efa5eeaf6af6fbba
  | 40 => 0xffffffffffffffffc68e3dc71c7f471466a33461f466a36a36199fffffffffffffffff8104188208328028014008c028014014003303fffffffffffffffef5e7acf3cf52f3af757baf7d2f757b57b7ddd7fffffffffffffffdebcf59c71c05e75eeaf75efa5ccae4ae4f330
  | 41 => 0xffffffffffffffffc78e3dc71c7f47b476a3b461f476a36a36199fffffffffffffffff8d9c7f8f38fe8e39cd466ccfe8cdced46db33fffffffffffffffff1a3fff1c7ffd1c519bfdfbbfd19a8dbffeeefffffffffffffffffe3475ee38ebfa38a3359ba70fa3351b59f0dcf
  | 42 => 0xffffffffffffffffd7aebdd75d7f67b67eb3f5e1f67eb3eb3e1f9fffffffffffffffffaf5d7baebafecf6cfd67ebc3ecfd67d67c3f3fffffffffffffffff1e38f71c71fd1ed1da8ed187d1da8da8d8667ffffffffffffffffe3c71ee38e3fa3da3b51da30fa3b51b51b0ccf
  | 43 => 0xffffffffffffffffd0a20c514419601608a005601608b08a001d81ffffffffffffffffa14000a28002c02c100002002c116100000803ffffffffffffffff420a31441465805002c113805822802c206e07fffffffffffffffe80140280280b000005820400b040005840100
  | 44 => 0xffffffffffffffffd6ae3dd75c7f67166ea33561f66eb3ea361d9fffffffffffffffffa1457ba28afec02c1166ebc3ec1161167c3f3fffffffffffffffff428a31451465805822c117805822c22c207e07fffffffffffffffe8514028a280b00b045820c00b045845840300
  | 45 => 0xffffffffffffffffd7023056046167a010a3b000167e000a360001ffffffffffffffffae0000ac0002cf40200100002cfc0000000003ffffffffffffffff5abaf75d75fd9c59bacdd787d9bacfacf87e7ffffffffffffffffeb57462bae8cb38b375822f00b3759f5840fc0
  | 46 => 0xffffffffffffffffd78c0057180167b476008000167ea360000001ffffffffffffffffae1d63ac3acecf40ed67e103ecfc06d67c043fffffffffffffffff5c0fc1581f859e8043ffe22059f8003ffc8887fffffffffffffffeb81582b02b0b3d00859f8400b3f00059f0100
  | 47 => 0xffffffffffffffffd78ebd80000167b476b3f4e1e0100000000001ffffffffffffffffaf1d60ae3ac2cf68ed67e1002cfd46d67c0403ffffffffffffffff5e3af75c75fd9ed1dacfd387d9fa8dacf86e7ffffffffffffffffebc71eeb8e3fb3da3b51da30fb3f51b51b0ccf
  | 48 => 0xffffffffffffffffd7a2bc00000167b618b3f5e000100000000001ffffffffffffffffaf4560ae8ac2cf6c3167e3002cfd61167c0c03ffffffffffffffff5e8a315d14659ed862c3178059fac22c207e07fffffffffffffffebc75eeb8ebfb3da3b59fa70fb3f51b59f0dcf
  | 49 => 0xffffffffffffffffd7aebdd75d7f67b67eb3f5e1f67eb3eb3e1f9fffffffffffffffffaf5d7b8e38fecf6cfd67ebc3e8ed46d46c333fffffffffffffffff5eb8f75d71fd9ed9fa8ed587d9facfa8d8767ffffffffffffffffebd15e2ba2bcb3db0c59faf00b3f58459f0fc0
  | 50 => 0xffffffffffffffffd7ae30575c6167b67ea3b100167eb3ea360401ffffffffffffffffaf5c18aeb832cf6cfd410ac02cfd67d4003b03ffffffffffffffff5eb0375d607d9ed9f8021587d9facf8000767ffffffffffffffffebd6002bac00b3db3f0040800b3f59f0000200
  | 51 => 0xffffffffffffffffd7ae8c575d1967b67eb0c5e0167eb3eb081f81ffffffffffffffffaf5d18000002cf6cfd618bc000200000000003ffffffffffffffff5eb8f75d71fd9ed9fa8ed587d9facfa8d8767ffffffffffffffffebd71ec00000b3db3f51dab0f0080000000000
  | 52 => 0xffffffffffffffffd7aebdd75d7f67b67eb3f5e1f67eb3eb3e1f9fffffffffffffffffaf5d60aebac2cf6cfd67e3002cfd67d67c0c03ffffffffffffffff5ebaf75d75fd9ed9facfd787d9facfacf87e7ffffffffffffffffebd75ee38e3fb3db3f59faf0fa3b51b51b0ccf
  | 53 => 0xffffffffffffffffd7aebdd75d7f67b67eb3f5e1f67eb3eb3e1f9fffffffffffffffffaf5d7b8e38fecf6cfd67ebc3e8ed46d46c333fffffffffffffffff5ebaf60000059ed9facfd78780400000000007fffffffffffffffebd75e2baebcb3db3f59faf00b3f59f59f0fc0
  | 54 => 0xffffffffffffffffd70eb1d61d6767a076b3f081f67e036b3e021fffffffffffffffffaffd7faffafecf7fff67efefecfdfff67dbfbfffffffffffffffff5ebfff5d7ffd9ed9fbffffbfd9facfbffefefffffffffffffffffebd7ffc00000b3db3f7ffff7f0080000004000
  | 55 => 0xfffffffffffffffff7efbfc71c7fefbefef7f7e7f476a36a36999fffffffffffffffffcd9e7fcf3cff9e39cdce6ccff9cdcedcedf33fffffffffffffffff7efbf77df7fddfddfeeff7e7ddfeefeefc7ffffffffffffffffffebd75eebaebfb3db3f59faf0fb3f59f59f0fcf
  | 56 => 0xfffffffffffffffffffe3dfffc7fffffffa3b571fffffffa365ddfffffffffffffffffffffff8e38ffffffffffffffe8ed46d46d333ffffffffffffffffffe3ff7fc7fffffd1dbfff3a7fffe8dbffceefffffffffffffffffff7fffffffffffaff7ffbffffff7ffffffffff
  | 57 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000003ffffffffffffc0200000010003fffffffffffffffffc0fc1f81f87ff8043ffe2207ffc003ffc8887fffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 58 => 0xffffffffffffffffe1c30e618619c8bc90e486661c90e40e40f981ffffffffffffffffc1879cc30f33903901f89ddc3901c81f93f743ffffffffffffffff830c398618672072039019987203903903e607fffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 59 => 0xffffffffffffffffe603ffe607ffcf0000ff7eeffce6000fffbbbfffffffffffffffffcc0660cc0cc39e0001ce600039cc001cec4003ffffffffffffffff9b3cff9e79ff3c739b9cd99ff39b9db9dbe67fffffffffffffffff3679fc00000e78e73739b33f0000000004000
  | 60 => 0xffffffffffffffffe6cc00679801cf1ce60000001ce6e760004001ffffffffffffffffcd9e7f8e38ff9e39cdce6ccfe8cd46d46d333fffffffffffffffff9b0cf99e19e73c72039cd998739b9039dbe607ffffffffffffffff3619f000000e78e40739b3300000000004000
  | 61 => 0xffffffffffffffffe6cf0e679e19cf1ce6e406661ce6e76e40f981ffffffffffffffffcd9e1c0000039e39cdc80ccc00000000010003ffffffffffffffff9b3c019e78073c739b900000739b9db9018007ffffffffffffffff3666033ccc0e78e730c24440e7373b0c4a110
  | 62 => 0xffffffffffffffffe6cf3fc71c7fcf1ce6e73667f466a36a36999fffffffffffffffffcd9e7f0000039e39cdce6ccfc0000000010003ffffffffffffffff9b3cc19e79873c739b9cc000739b9db9d98007ffffffffffffffff3679fe38e3fe78e73739b33fa3351b51b4ccf
  | 63 => 0xffffffffffffffffe6cfbfe79f7fcf1ce6f776e7fce6e76f7efb9fffffffffffffffffcd9e7fcf3cff9e39cdce6ccff9cdcedcedf33fffffffffffffffff9b3cff9e79ff3c739b9cd99ff39b9db9dbe67fffffffffffffffff3679ff3cf3fe78e73739b33fe7373b73b7ccf
  | 64 => 0xffffffffffffffffe7cf3f800001cfbcf6e7b667e0100000008001ffffffffffffffffcdfe7fcffcff9e3fdfce6eeff9cdfffcedfbbfffffffffffffffff9bfcff9ff9ff3c7fbf9cdddff39bfff9dbf77fffffffffffffffff367fff3cfffe78e737fbf77fe7373b7fffddf
  | 65 => 0xffffffffffffffffe7cf3fe79e7fcfbcf6e7b667fcf6e76e76f99fffffffffffffffffcf9e7f0000039f79edcf6ccfc0200000010003ffffffffffffffff9f30c79e619f3ef3d80ec007f3db9d80d9007fffffffffffffffff3e79ff3cf3fe7de7b73db33fe7b73b73b7ccf
  | 66 => 0xffffffffffffffffe8d34e69a699d85d81ec0e7e1d81ec1ec1f9e1ffffffffffffffffd1a69cd34d33b0bb03d81cfc3b03d83d83f3c3ffffffffffffffff9f3cff9e79ff3ef3db9ed99ff3db9db9dbe67fffffffffffffffff3e79fc00000e7de7b73db33f0080000004000
  | 67 => 0xffffffffffffffffefdf7fefbeffdffdf7efbe7ffdf7ef7ef7f9ffffffffffffffffffdfbeff000003bffbefdf7cffc0200000010003ffffffffffffffffbb7dffbefbff7d779fbcf9fff79fbdfbdfe7ffffffffffffffffff729b9375370efa4c0f79d0f0ef3a60f7bf030
  | 68 => 0xffffffffffffffffff03f07e07e1ffe010fff8881fff000fff2221fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000007ffffffffffff80400000020007fffffffffffffffff81f83f03f0fff0087ffc440fff8007ff9110
  | 69 => 0xffffffffffffffffffffff800001ffffffffffffe0100000008001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000007ffffffffffff80400000020007ffffffffffffffffffe003ffc00ffffff8040880ffffff8002220
  | 70 => 0xfffffffffffffffff0e38e71c719e81e88f447e61e88f48f48ff81ffffffffffffffffe1c71c000003d03d11e88fcc00000000010003ffffffffffffffffc30e39c61c67a07203d11b987a23903d23ee07fffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 71 => 0xfffffffffffffffff6ee8c77dd19ef1eeeb045e01eeef7eb085f81ffffffffffffffffefde1cefbc33df7dfdc90ecc3dfdefdc81fb03ffffffffffffffffdf0ef8000007bef243dfdb9800400000020007ffffffffffffffffaf5d7800000f65f6e7b73f3a0080000004000
  | 72 => 0xfffffffffffffffff703b0760761efa010f7f0801efe000f7e2201ffffffffffffffffee0760000003df4021efe10000200000000003ffffffffffffffffdbbeffdf7dffbc7bbbdddf9ffbbbdfbdfbfe7fffffffffffffffffb779ffbef3ff78f77739bb3ff777bf73b7ecf
  | 73 => 0xfffffffffffffffff7cfbf800001efbcf6f7f6e7e0100000008001ffffffffffffffffef9e7fef3cffdf79edcf6ccffdfdcedcedf33fffffffffffffffffdf3cfe000007bef3db9ed99f80400000020007ffffffffffffffffbd7983baf30f7db3f73d8800f7f59f73b1200
  | 74 => 0xfffffffffffffffff7efbff7df7fefbefef7f7e7fefef7ef7eff9fffffffffffffffffefdf7f000003df7dfdefefcfc0200000010003ffffffffffffffffdf8ef8000007befa63dfdf9800400000020007ffffffffffffffffbe7dffbcfbff7de7b7bfb73ff7f73b7bf7dcf
  | 75 => 0xfffffffffffffffff7ef3ff7de7fefbefee7b767fefef7ee76fd9fffffffffffffffffefde7f000003df7dfdcf6ecfc0200000010003ffffffffffffffffdfb6ac000007befbf95b8f1d00400000020007ffffffffffffffffbf6003bec00f7df7f0040800f7f7bf0002200
  | 76 => 0xfffffffffffffffff7efb077df61efbefef7f1801efef7ef7e6601ffffffffffffffffefdf7fefbeffdf7dfdefefcffdfdefdefdff3fffffffffffffffffdfbe39df7c67befbfbd31f987bfbdfbd23fe07ffffffffffffffffbf7c7000000f7df7f7a63f300080000004000
  | 77 => 0xfffffffffffffffff7efbfc71c7fefbefef7f7e7f476a36a36999fffffffffffffffffefdf7f000003df7dfdefefcfc0200000010003ffffffffffffffffdfbeffdf7dffbefbfbdfdf9ffbfbdfbdfbfe7fffffffffffffffffbf7dfc00000f7df7f7bfbf3f0080000004000
  | 78 => 0xffffffffffffffffff03f03c03c1ffe010fff8880bdd0005ed2221fffffffffffffffff1e79c71c723f0bf13f89ffc1712b92b93eec3ffffffffffffffffdfbeff0c30afbefbfbdfdf9fd0ca84a84a222fffffffffffffffffbf7dffbefbff7df7f7bfbf3ff7f7bf7bf7fcf
  | 79 => 0xfffffffffffffffff803ce780799f84000fc4eee1f89000fc9bba1fffffffffffffffff00780f00f03f08001f891103f12001f924443ffffffffffffffffe00001e00007e100000000007e240000000007fffffffffffffffffffffde79eafffffffffffff5eeaf6af6fbba
  | 80 => 0xfffffffffffffffff883cc790799f85400fc4ce81f89a00fc93ba1fffffffffffffffff0e794f1cf23f09713f897bc3f12b93f93eec3ffffffffffffffffe1cf01e39e07e12e27f126607e25727f259987ffffffffffffffffc29e13c53c0fc24c0fe254f0fc4a60fe4f130
  | 81 => 0xfffffffffffffffff8c3ce798799f85c80fc4eee1f89e40fc9fba1fffffffffffffffff1879c000003f0b901f89ddc00000000010003ffffffffffffffffe30f01e61e07e17203f122207e27903f258887ffffffffffffffffc61873cc30cfc2e407203330fc4f207207cc0
  | 82 => 0xfffffffffffffffff8f1ca79e391f85f895c4bde1f89fc95c9f761fffffffffffffffff1e380f3c703f0bf12b893303f13f92b92ccc3ffffffffffffffffe3c0c7e7819fe17e240cc447fe27f240d9117fffffffffffffffffc78003cf000fc2fc48000880fc4fe48002220
  | 83 => 0xfffffffffffffffff8f30079e601f85f89e401101f89fc9e406441fffffffffffffffff1e518f3ca33f0bf13608be03f13f93610bf83ffffffffffffffffe3ca01e79407e17e26c106407e27f26c211907ffffffffffffffffc79063cf20cfc2fc4d002b80fc4fe4d002ee0
  | 84 => 0xfffffffffffffffff8f3c079e781f85f89fc49981f89fc9fc96661fffffffffffffffff1e61cf3cc33f0bf13c80eec3f13f93c81fb83ffffffffffffffffe3cc39e78007e17e27901dd87e27f240031107ffffffffffffffffc7987000000fc2fc4f203bb00000000004000
  | 85 => 0xfffffffffffffffff8f3ce79e799f85f89fc4ffe1f89fc9fc9ffe1fffffffffffffffff1e79c000003f0bf13f89ffc00000000010003ffffffffffffffffe3cf39e79e67e17e27f13ff87e27f27f27ff87ffffffffffffffffc79e73cf3c0fc2fc4fe27ff0fc4fe4fe4f330
  | 86 => 0xfffffffffffffffff853c278a781f84981fc4a9e1f894c1fc9e261fffffffffffffffff1ff9ff3ff3ff0bfdff89fffff13ffff93ffffffffffffffffffffe3f03fe7e07fe17fbc001ddffe27ffc003777fffffffffffffffffc79fffcf3fffc2fc4ffbfffffc4fe4fffffff
  | 87 => 0xfffffffffffffffffd03e07c07c1fce010fee8881fdd000fed2221fffffffffffffffff5efbdf7df77f6bf57fabffd7f57fb7fb7ffd7ffffffffffffffffea3f57ec7ebfed519bf572a7feae8dbf6caaffffffffffffffffffc79e73cf3ccfc2fc4fe27ff0fc4fe4fe4fff0
  | 88 => 0xfffffffffffffffffdf1e07de3c1fcff995ee9981fddfc95ed6661fffffffffffffffffbe380fbc703f9ff32b993303fbbf92b92ccc3fffffffffffffffff5ef01f3de07f3af77f326607f757b7f259987ffffffffffffffffeb9e03e73c0fe75ccfe64cc0feeae4fe4b330
  | 89 => 0xfffffffffffffffffdfbef7df7ddfcffddfeefff5fddfedfedfff5fffffffffffffffffbf394f3c003f9ffbab997bc3f33f920018883fffffffffffffffff7e4ade78007f3ff751a8d5d7e67f240031107ffffffffffffffffefc003ef800fe7fee8040880feeff68002220
  | 90 => 0xffffffffffffffffff03c07e0781ffe010fcc8881fff000fc92221fffffffffffffffffdfffffffffffebfdffeffffffdffffffffffffffffffffffffffffbf8f7fff1fffd7fbe8cd5c7ffbfffe8d9777ffffffffffffffffff7e003ffc00ffaff78000880ff7fff8002220
  | 91 => 0xffffffffffffffffffafc07f5f81fff67efcc9881fffb3efc92621fffffffffffffffffe07e0fc0fc3ffc021fff1103ffe001ffe4443fffffffffffffffffc0fc0000007ff8043ffe22000400000000007fffffffffffffffff81f83f03f0fff0087ffc440fff8007ff9110
  | 92 => 0xfffffffffffffffffff0007fe001ffff990081101ffffc90004441ffffffffffffffffff9fffff3ffffff9edfffddfffffcedffff77fffffffffffffffffff3ffe000007fff3dbfffbbf80400000020007fffffffffffffffffd7feffaffffffb3f7ffef4ffffd9f7ff9fdf
  | 93 => 0xffffffffffffffffffffff800001ffffffffffffe0100000008001ffffffffffffffffffe7fcffcff3ffff33fffffc3ffff93fffffc3ffffffffffffffffffcff8000007fffe67fffff800400000020007ffffffffffffffffff9f83ff3f0ffffccfffccc0ffffe4fffb330
  | 94 => 0xfffffffffffffffffffebdfffd7fffffffb3f5f1fffffffb3e5fdffffffffffffffffffffc7bfff8ffffffff476ae3fffffff46cbbbffffffffffffffffffff001ffe007fffffc0204407fffffc0011107fffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 95 => 0xffffffffffffffffffffce7fff99fffffffccffe1fffffffc9ffe1ffffffffffffffffffff9c000003fffffff99ffc00200000010003fffffffffffffffffffcfe000007ffffff9edddf80400000020007fffffffffffffffffff983fff30fffffff3d8880fffffff3b3220
  | 96 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000003ffffffffffffc0200000010003ffffffffffffffffffffc1ffff87ffffffffe6607ffffffffd9987fffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 97 => 0xfffffffffffffffffecfffff9fffff5ce6ff7eefffefe76ffffbbffffffffffffffffffd9e7fff3cfffeb9cdce6ccfffdfcedcedf33ffffffffffffffffffabff7fd7ffffd59bbfdf7a7ffbecfbffcfefffffffffffffffffff01f83f03f0ffa0007fbc440ff78007ff9110
  | 98 => 0xfffffffffffffffffeff3ffffe7fff5fefe73777ffeffffe76fddffffffffffffffffffdf800fff003febfde0002203fdfffe0008883fffffffffffffffffbccc1ff9987fd7e279cc4407fbff279d99107fffffffffffffffff77ffffefffffaf777fbff7fff7fbf7ffffdf
  | 99 => 0xfffffffffffffffffeffffffffffff5fefff7fffffeffffffffffffffffffffffffffffdfffffffffffebfdffeffffffdffffffffffffffffffffffffffffbffc1ffff87fd7fbffde6607fbffffffd9987fffffffffffffffff7fe73fffccffaff7fe27ff0ff7ffffe4fff0
  | 100 => 0xffffffffffffffffffcfffff9ffffffcf6fffeefffffe76ffffbbfffffffffffffffffff9ffff00f03fff9edfffddfff32001f934443ffffffffffffffffff3ffe000007fff3dbfffbbf80400000020007fffffffffffffffffe7f83fcff0fffe7b7ffc440ffff3b7ffb110
  | 101 => 0xffffffffffffffffffff3f800001ffffffe7b777e0100000008001fffffffffffffffffff800f3c003fffffe0102203f33f920008883ffffffffffffffffffffff981987fffffffffffff3d80039da8007ffffffffffffffffff7fffc03c0ffff7f7ffff7ffcc8007e4d110
  | 102 => 0xffffffffffffffffffffffe79e7ffffffffffffffcf6e76e76f99fffffffffffffffffffff7ff3c003ffffffefefefff33f920018883fffffffffffffffffffcfffff9ffffffff9edddffffffff9dbf77ffffffffffffffffffff9ffcf000fffffff3dbbbffccfe48006220
  | 103 => 0xffffffffffffffffff000ffe001fffe010008667ffff000000999ffffffffffffffffffe0000fc0003ffc0200100003ffe0000000003fffffffffffffffffc0000000007ff804002000000400000000007ffffffffffffffffffffffcf3ccffffffffffffffccfe4fe4fff0
  | 104 => 0xffffffffffffffffff03c0000001ffe010fcc88800100000000001fffffffffffffffffe0660fc0cc3ffc021cf60003ffe001cec4003fffffffffffffffffc0cc0000007ff80439ec00000400000000007fffffffffffffffff80f03f01e0fff0082f74440fff8002f69110
  | 105 => 0xffffffffffffffffff03f0000001ffe010fff88800100000000001fffffffffffffffffe07e0fc0fc3ffc021fff1103ffe001ffe4443fffffffffffffffffc0fc1e01e07ff8043ffe2207e64003f248887fffffffffffffffff81e03f03c0fff0087e64440fff8007e49110
  | 106 => 0xffffffffffffffffff03fffe07ffffe010fffeefffff000fffbbbffffffffffffffffffe07ff000003ffc021fffddfc0200000010003fffffffffffffffffc0fc7f81f9fff8043ffe227fffc003ffc88fffffffffffffffffff81f83f03f0fff0087ffc440fff8007ff9110
  | 107 => 0xffffffffffffffffff51427ea281ffe9914c8a1e1fff4c14c1e061fffffffffffffffffea284000003ffd32299143c00200000010003fffffffffffffffffc3fc7f87f9fff81dbffe227fffc0dbffc88fffffffffffffffffff8618ff0c33fff03b01d800ffff81b01b000f
  | 108 => 0xffffffffffffffffff71ca000001ffeb995ccbde00100000008001fffffffffffffffffee380fdc703ffd732b993303ffeb92b92ccc3fffffffffffffffffe1fd7fc3fbfffd0cbfff2a7fffe84bffcaafffffffffffffffffffa9f9000000fff4c8fffd4f00080000004000
  | 109 => 0xffffffffffffffffff78007ef001ffebdd0081101fff5ed0004441fffffffffffffffffee7e0fdcfc3ffd733fff3303ffeb93ffeccc3fffffffffffffffffdcf01fb9e07ffae67f326607ffd727f259987fffffffffffffffffb8e53f71c8fff5ccae65ef0fffae4ae4fbb0
  | 110 => 0xffffffffffffffffff7bfb7ef7f5ffebddfffbdf5fff5edffff775fffffffffffffffffef7f4fdefe3ffd7bbfff7bc3ffebdbfffeec3fffffffffffffffffdefc1fbdf87ffaf77ffe6607ffd7b7ffd9987fffffffffffffffffbdfdbf7bfafff5eefffdefafffaf6ffffbba
  | 111 => 0xffffffffffffffffff8fcc7f1f99fff476fccce81fffa36fc93ba1ffffffffffffffffff1c7bfe38ffffe8ed4768c3ffff46d46c333ffffffffffffffffffe3001fc6007ffd1d80200007ffe8d80000007fffffffffffffffffc1fe3f83fcfffa087ffe740fffd007ff9dd0
  | 112 => 0xffffffffffffffffffa3f07f47e1fff618fff9881fffb08fff2621ffffffffffffffffff4518fe8a33ffec31618bc03fff6116103f03fffffffffffffffffe3ff7fc7fffffd1dbfff3a7fffe8dbffceefffffffffffffffffffc7feff8ffffffa3b7ffe74ffffd1b7ff9ddf
  | 113 => 0xffffffffffffffffffaff07f5fe1fff67efff9881fffb3efff2621ffffffffffffffffff5d7bfebaffffecfd67ebc3ffff67d67c3f3ffffffffffffffffffeb001fd6007ffd9f80204007ffecf80001007fffffffffffffffffd1fe3fa3fcfffb0c7ffef40fffd847ff9fd0
  | 114 => 0xffffffffffffffffffc30e7f8619fffc90e486661fffe40e40f981ffffffffffffffffff861c000003fff921c90ccc00200000010003fffffffffffffffffebff7fd7fffffd9fbfff7a7fffecfbffcfefffffffffffffffffffd7feffaffffffb3f7ffef4ffffd9f7ff9fdf
  | 115 => 0xffffffffffffffffffcc007f9801fffcf60080001fffe760004001ffffffffffffffffff9800000003fff9ec01000000200000000003ffffffffffffffffff0ff9fe1fe7fff243fffbb87fff903fffee87fffffffffffffffffe1ff000000fffe487fff7700080000004000
  | 116 => 0xffffffffffffffffffcf3fff9e7ffffcf6e7b667ffffe76e76f99fffffffffffffffffff9e7f000003fff9edcf6ccfc0200000010003ffffffffffffffffff3cc1fe7987fff3db9ec0007fff9db9d98007fffffffffffffffffe75effcebffffe7b59fa70fffff3b59f2dcf
  | 117 => 0xffffffffffffffffffcfce000001fffcf6fcceee00100000008001ffffffffffffffffff9f80ff3f03fff9edf991103fffcedf92c443ffffffffffffffffff3efffe7dfffff3dbdfdb9fffff9dbdfbee7ffffffffffffffffffe7dfc00000fffe7b7bfb73f0080000004000
  | 118 => 0xffffffffffffffffffcfffff9ffffffcf6fffeefffffe76ffffbbfffffffffffffffffff9ffff00f03fff9edfffddfff32001f934443ffffffffffffffffff3ffe000007fff3dbfffbbf80400000020007fffffffffffffffffe7e73fcfccfffe7b7e67770ffff3b7e4fdd0
  | 119 => 0xffffffffffffffffffcffff80781fffcf6fffeefff99000fc9a221ffffffffffffffffff9fff000003fff9edfffddfc0200000010003ffffffffffffffffff3ff9f81f87fff3dbfffbb87ffc003ffe8887fffffffffffffffffe7f83fcff0fffe7b7ffc440ffff3b7ffb110
  | 120 => 0xffffffffffffffffffeffffe07e1fffefeffffefffff000fffa221ffffffffffffffffffdfffaebafffffdfdffffdfecfd67d67d3f3fffffffffffffffffff3ffffe7ffffff3dbfffbbfffff9dbfffeefffffffffffffffffffe7ffff03f0fffe7b7fff77ffff8007ffd110
  | 121 => 0xfffffffffffffffffff33e7fe679ffff99e7b7761ffffc9e76fdc1ffffffffffffffffffe660ffccc3ffff33cf62203ffff93cecc883ffffffffffffffffffcaf1ff95e7fffe66cfd7c07ffff26cf97f07ffffffffffffffffff8003ff000ffffcc8040880ffffe48002220
  | 122 => 0xfffffffffffffffffff3ce7e0001ffff99fccffe1fff0000008001ffffffffffffffffffe79cf3cf03ffff33f99ffc3f33f93f93ccc3ffffffffffffffffffcf38000007fffe67f33ff800400000020007ffffffffffffffffff9e03ff3c0ffffccfe64cc0ffffe4fe4b330
  | 123 => 0xfffffffffffffffffff3fe000001ffff99fffffe00100000008001ffffffffffffffffffe7f8ffcff3ffff33fffbf03ffff93ffeffc3ffffffffffffffffffcfc1ff9f87fffe67ffe6607ffff27ffd9987ffffffffffffffffff9e73ff3ccffffccfe67ff0ffffe4fe4fff0
  | 124 => 0xfffffffffffffffffffebdfffd7fffffffb3f5f1fffffffb3e5fdfffffffffffffffffffffe0ffffc3fffffffff3303ffffffffeccc3ffffffffffffffffffcff9ff9fe7fffe67fffff87ffff27fffff87ffffffffffffffffff9ff3c03c0ffffccffffff0fcc8007e4d110
  | 125 => 0xfffffffffffffffffffc007ff801ffffff0081101ffffff0004441fffffffffffffffffff800f3c003fffffe0102203f33f920008883fffffffffffffffffffffff81f87fffffffffffffffc003ffe8887fffffffffffffffffffffebaebffffffffffffffb3f59f59f4fcf
  | 126 => 0xfffffffffffffffffffff07fffe1fffffffff9981fffffffff6661fffffffffffffffffffffff3cf03ffffffffffffff33f93f93ccc3fffffffffffffffffffcfffff9ffffffff9edddffffffff9dbf77ffffffffffffffffffff9fc00000fffffff3dbbbf0080000004000
  | 127 => 0xffffffffffffffffffffff800001ffffffffffffe0100000008001fffffffffffffffffffffccf3003fffffffffffc39edcec0018003ffffffffffffffffffffffe79e07fffffffffffffe67f27f279987ffffffffffffffffffffffcf000ffffffffffffffccfe48006220
  | 128 => 0xfffffffffffffffffffc007ff801ffffff0081101ffffff0004441fffffffffffffffffff80079c003fffffe01022017bab920008883fffffffffffffffffff000000007fffffc02044000400000000007fffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 129 => 0xfffffffffffffffffffc31fff867ffffff03b111fffffff036445ffffffffffffffffffff81ffff03ffffffe010eefffffffe001bbbffffffffffffffffffff03e000007fffffc021ddf80400000020007ffffffffffffffffffe00fffc03ffffff804088fffffff800222f
  | 130 => 0xfffffffffffffffffffe14fffc2bffffffa19530bffffffa124ccbfffffffffffffffffffa84fff503fffffe99163c3fffffe983c8c3fffffffffffffffffff508000007fffffd322c7800400000020007ffffffffffffffffffe18fffc33ffffff81d888fffffff81b222f
  | 131 => 0xfffffffffffffffffffde07ffbc1ffffff5ee9981ffffff5ed6661fffffffffffffffffffbd6fff7abfffffebdd7bebfffffebdbeeebfffffffffffffffffff7ac000007fffffd7baf7d00400000020007fffffffffffffffffff0a7ffe15ffffffd0ca985ffffffd092665
  | 132 => 0xfffffffffffffffffffe0c7ffc19ffffffa085701ffffffa005dc1fffffffffffffffffffbd6fff7abfffffebdd7bebfffffebdbeeebfffffffffffffffffff7a9ffef47fffffd7baf787fffffd7b7dd87ffffffffffffffffffef5000000ffffffaf75ef00080000004000
  | 133 => 0xfffffffffffffffffffe8c7ffd19ffffffb0c5f01ffffffb085fc1fffffffffffffffffffd18fffa33ffffff618be03ffffff610bf83fffffffffffffffffffa01fff407fffffec306407fffffec211907fffffffffffffffffff1efffe3fffffffd1dab8fffffffd1b2eef
  | 134 => 0xffffffffffffffffffff0e000001ffffffe4877600100000008001fffffffffffffffffffd7bfffaffffffff67ebe3fffffff67cbfbffffffffffffffffffffaf7fff5fffffffecfd7c7ffffffecf97f7ffffffffffffffffffff583ffeb0ffffffd9f8c80ffffffd9f2320
  | 135 => 0xffffffffffffffffffff3ff9e001ffffffe7b777ff99fc9000c441fffffffffffffffffffe7f000003ffffffcf6eefc0200000010003fffffffffffffffffffcc1fff987ffffff9ec4407ffffff9d99107fffffffffffffffffff9ffffc00fffffff3dbbbfffffff8006220
  | 136 => 0xffffffffffffffffffffbfd75d7ffffffff7f7f7f67eb3eb3e9f9fffffffffffffffffffff7fa28a33ffffffefefefec316116113f03fffffffffffffffffffcfffff9ffffffff9edddffffffff9dbf77ffffffffffffffffffff9ffffc00fffffff3dbbbfffffff8006220
  | 137 => 0xffffffffffffffffffffce7ff801fffffffccffe1ffffff000c441ffffffffffffffffffff98ffff33fffffff99bf03fffffff92ffc3ffffffffffffffffffff01fffe07fffffff326607fffffff259987fffffffffffffffffffdffffc00fffffffbfbfbfffffff8006220
  | 138 => 0xffffffffffffffffffffce7fff99fffffffccffe1fffffffc9ffe1ffffffffffffffffffff9cf3cf03fffffff99ffc3f33f93f93ccc3ffffffffffffffffffff39e78007fffffff33ff87e67f240031107fffffffffffffffffffe7000000fffffffe67ff00080000004000
  | 139 => 0xfffffffffffffffffffff07fffe1fffffffff9981fffffffff6661ffffffffffffffffffffffaebaffffffffffffffecfd67d67d3f3fffffffffffffffffffffc1ffff87ffffffffe6607ffffffffd9987fffffffffffffffffffffe38e3ffffffffffffffa3b51b51b4ccf
  | 140 => 0xfffffffffffffffffffff07fffe1fffffffff9981fffffffff6661fffffffffffffffffffffff3cf33ffffffffffffff33f93f93ffc3ffffffffffffffffffffff9e79fffffffffffffff3db9db9dbe67ffffffffffffffffffffffc00000fffffffffffff0080000004000
  | 141 => 0xfffffffffffffffffffffffff801fffffffffffffffffff000c441fffffffffffffffffffffffc0fc3fffffffffffffffe001fff4443fffffffffffffffffffffe000007ffffffffffff80400000020007ffffffffffffffffffffefffffffffffffffefcffffffffffbfff
  | 142 => 0xfffffffffffffffffffffe7e07e1fffffffffffe1fff000fffa221fffffffffffffffffffffc000003fffffffffffc00200000010003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0fffffffffffffffffffffff330
  | 143 => 0xffffffffffffffffffffffc31c2ffffffffffffff432a36a12889fffffffffffffffffffffff30c303ffffffffffffc6323123130cc3fffffffffffffffffffffe000007ffffffffffff80400000020007fffffffffffffffffffff3ffffcffffffffffff0ffffffffffff0
  | 144 => 0xffffffffffffffffffffffd75d7ffffffffffffff67eb3eb3e9f9fffffffffffffffffffffffa28a33ffffffffffffec316116113f03ffffffffffffffffffffff1c71ffffffffffffffd1da8da8da667ffffffffffffffffffffffde79c8fffffffffffff5eeaf6ae4fbb0
  | 145 => 0xfffffffffffffffffffffff80781ffffffffffffff99000fc9a221ffffffffffffffffffffffcf3cfffffffffffffff9edcedcedf33fffffffffffffffffffffff9e6007fffffffffffff3db9d80030007fffffffffffffffffffffebaebffffffffffffffb3f59f59f4fcf
  | 146 => 0xfffffffffffffffffffffffff801fffffffffffffffffff000c441fffffffffffffffffffffffc0fc3fffffffffffffffe001fff4443ffffffffffffffffffffffe79e07fffffffffffffe67f27f279987ffffffffffffffffffffffcf000ffffffffffffffccfe48006220
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0x3f0d71e45f455cfc35c8246a13638ce0454cfc35c7a480dc13805c4851363806f4
  | 4, 0 => 0x8ccfc35c79185603704a31845c5749543f0d72855573f0cd27c7c58513628c6f1855a828c881845c555cfc35c9f1e16034dca31bc615879633f0d71855573f0d724c7856a1484d8a32556036a0e028c5c58f5603f0d718563d58cfc33461554cfc35c7b1e563355d2528ca157bcfc35c921856034f8fb354805894fc35c7d1855573f0d726473555cfc35c901f16033f0d71f45f555cfc35c991e55a849ca322061580da83f0e21855573f0d72487d54f8fc35c7d1e15a84b8a32206156a1644d8a318563d3f0d71ec5f57a5413f0d728563d54cfc300955
  | 4, 1 => 0x54cfc35c9f1ed5e93f0d726461580da8468a31b15d255cfc35c9b580d533f0d71fd5fa55cfc35ca1580da8470a31855ed55d2e28ca158ccfc2f09f1855a84d8e028c8856a13638ca31855b354cfc35ca157b1533f0d72815a8544fc35c97577cfc35c8818563d3f0bc26461575d533f0d72856036495728ca15878fc35c7c1855ef584fc35c6158f4fc3347c1856253f0d71d46153f0d71f4771755ef54cfc334a158f4fc35c781855a8594fc35c615695513f0d72856333f0d71cc61580da84e8a31715573f0bc27c9957a9533f0d728563d504fc35c7b5
  | 4, 2 => 0x54cfc35ca11e564954cfc35c7b57a0fc35c9f1855ec3f0d727c5f54d8a32206f1855d23f0d726461555ca32206f1715e93f0d72845f5779533f0d725560355cfc35c84580da837ca31855e855cfc35ca05729533f0d72855483f0d72506e555cfc35c791e16034f8fa358805894fc3009f18563d80cfc38461580da828c611696035093628c6f5
  | 5, 0 => 0x80d5728ca11bc5c6895d955cfc35ca1680cfc35c9f1842868f5a83f0cd2386168f5a83cccd24461680cfc35c6a190616779573f0d7284926895ef4f8fc35c80680dde3f0c01bc61680da855cfc3886b680da83f0bc27c6168f5b1520fc35c956815a83f0d722061680d573f0c027c99680da845cfc35c6168f5a43f0d72646167d9e055cfc35ca168f5a83f0b51ac6768fe034f8fc35c8068f62555d2828ca168f5573f0d71ec78680ded55d3628ca167b5573f0d728493686da83f0d72206168f5604f8fc35c8066a17e54cfc35ca167913e3f0d727c80680da83f0d727461691de855cfc35ca1680d3e454fc35c8068ea033f0d71bc6168f62154cfc35c806
  | 5, 1 => 0x8f5a83f0d72246168ce0355d2728ca168f62554cfc35c8068f53e450fc35c8066795754cfc35ca0680dde35ca31bc616895de3f0d728461680df13f0d727c5f68f62b3f0d71f06168f6033f0a81bc6168f4fc35cc81f06167b5574b8fc35ca168a1b655cfc35ca168a1a43f0d72845e68f6033f0b51bc6b68f5ba520fc35c6e67b5483f0d727c9568f603574fc35c8067b5483f0d72549368f6036a0fc2ac6168f59e54cfc35c7b67bd533f0d7320a16791573f0d727c7c680d3628ca11bc61682da855d3628ca168f5a83f0d72545f67c5573f0d727c9268f6144f8fc35c80680da855d1c28ca168f5a83f0d12206167793e3f0d722061680da83f0d71c4616
  | 5, 2 => 0x8f63355cfc314a1680de13b8d71d461680da83f0b51ac6a68f6033f0c02646168a5ed55cfc35ca168f61a3f0cd1bc616901a8520fc35c9368f6333f0d71d06168f6043f0d71bc6168f5ee55cfc334a168f62555cfc2f4a168f63355cfc2f0a1680dfd55cfc35ca168f6034f8fc39c5368f5573b8c02207668f5793f0a31bc6168f5483f0d71ec6f68f60354cfc35c7b68a1ed54cfc35ca168f6333f0bc284616911a8520fc3549568cda43f0d727c61687a036a15728c6b680da84bca327c6169260354cfc35c806895573f0d727c806895f13f0d727c61680da83f0d726861680da63f0d727c6167b1533f0d72849f68f5a8520fc390d76895de55cfc35ca16
  | 5, 3 => 0x80da83f0c01d46168f63355d2628ca1680dda55cfc35ca16689573f0d727c99680da83f0d327c61680db03f0d71bc61680da83f0d727c6068f5b655cfc35c7b6849a855d3628c88680dd23f0d71bc61655cfc35cb827c926691483f0d727c6168f5e43f0d71f06168f5573f0d72488068f56255cfc35ca1680da855d3028ca168f60154cfc35c80680da83f0d71946167a5573f0d72849968f53e3f0d72007868a1533f0d72846f683de955cfc35ca166798254cfc35ca167bd3e3f0d72208068f5573f0d72547868f5c13f0c022061680da852d3628ca167b5573f0d728490680da855d0328ca168cdef55cfc334a1687a035b95728ca1691da8520fc35c956
  | 5, 4 => 0x8f5a8520fc35895680da83f0d72286166a1083f0d72206168a1a354cfc35ca16851a83f0cd27c61680da855cf230ca168cde954cfc35ca168cdd955cfc35ca16894fc35cb827c6168ce033f0c027c616001a84d8a3220615855a83f0d727c6168f6253f0d7200616895de55cfc300a167b1573f0d727c996791a855d3628ca1680cfc35c931b861680da855d3c28c5c68cd9e55d3628ca168f5533f0d72208068f5e43f0d72005d68cdd755cfc35ca16895573f0c02849f68f60355cfc384a168f56b3f0d72206168f5b955cfc2f0a16921ed55cfc334a16851a83f0c827c61680da855ca32845a68f6034f8fc28c66680da8468fc35c6c68f5a83f0c7220616
  | 5, 5 => 0x7b5d255cfc35ca1680d3e3f0d71f461687a036a0a318455680dc93f0c027c6168f53e3f0c022061680d6e3f0a327c616879b655cfc35ca1680da83f0d71845a68f5a8520fc2ac9568e1d255cfc35ca168f5533f0d72847b68f5b255cfc35ca1687ded55cfc35ca16895de55cd728ca168f5573f0c0284926921ed55cfc35c9568cdd255cfc2f0a1680da84b8a32846166a1574d8a32206167796155cfc35ca1680da83f0d72586166a17e3f0d7220616826033f0d71bc6167bde43f0d71bc616679573f0d727c7c68f60354cfc35c66680cfc35c6f1844d6679533f0d727c616879a85e55728ca1680da835ca31d46168f5b655cfc334a168a1ed3f0d7284616
  | 5, 6 => 0x80da83f0a827c6168f53e3f0d720077690e036a0fc2d46b6895e13f0d727c61680da855d2d28ca1680da83f0b527c6b68cde93f0d7284616921483f0d72546e68f5cb54cfc35ca167b5573f0d725493655d3628ca12206f680d533f0d72007d686e033f0d71bc616749573f0d72849968a1483f0d72846e683dd255cfc35ca1680da865d5728ca168f62555cfc300a168f5ec3f0d726461680de055cfc35c8668f55754cfc2f0a168f59e54cfc35c6b680d533f0d72847d68f6253f0c02846166a1753f0d72206168f6204f8fc35c8067bde84f8fc35ca168f54a3f0d72546e680da84d8a31845c6785573f0d727c9268f5d854cfc35ca168f5a23f0d7264616
  | 5, 7 => 0x8f5483f0d71bc6868f5e13f0d724861655cfc35c7d1dc6f655cfc35cb627c996895ef520fc35ca168cdec3f0d727c616811a83f0d727c61680da055d3628ca166a1573f0d724c926879f154cfc35ca16916034f8fc35c8068f59e54ced35ca16925ec54cfc35ca1674d573f0d727c99680da83f0d71842366a1483f0d727c7b68f5573f0d72647b68cdde3f0d722061680da8444fc35c6167a1573f0d72849f68f63455cfc2f0a168cda23f0d727c616929a7520fc35c9568f5c9520fc2e09568a1a754cfc35ca1680da86695728ca167c53e3f0d727c9268f59e3f0d71f0616895b055cfc35ca1680da85c55728ca168f5f154cfc334a16906034f8fc35c806
  | 5, 8 => 0x8f5a83f0cd23061680d3e3f0d72007e680cfc35c6f1843068cd573f0d727c7b68f5a8520de35c95680da855cf0318a168ce283f0d71bc61686ded55cfc35ca168f5a83f0a319c6166a166520fc35c9568cdae55cfc35ca168f63354cfc35c7b68a1e154cfc35ca168c1a83f0d72206168a2033f0d71b86168f5a85211835c58690a034f8fc35c80680da84d8a31bc61680d3e3f0d719865680da83f0d723c61680d573f0d72647d68f4fc35c801dc5d68f5a83f0d719c6268f5483f0d71ec6e680da828ca11845c68f5a83f0bc2206167a5a854cfc35ca1680d5f55d3628ca16520fc35c9524c6e68f5eb54cfc35ca1680df14f93628ca168f5573f0d72447c6
  | 5, 9 => 0x8cdd23f0d72846168a1483f0d71bc616679573f0d727c5f6001e954cfc35ca1580d3e3f0d71d46168f4fc35cb62646166755654cfc35ca168cdca55cfc35ca1680da83f0d71844267913e3f0d72847d68bdde55cfc35ca168f5a84a0a32206168f5483f0e535c9566a1483f0d725493680d3e3f0e635c8068f5d33f0d72646168f5a84bca322061680d3e4d8fc35c8068a16355cfc35ca168f5a63f0d72206168f5fb55cfc334a1680def3f0d72646168f5e83f0d72846168f56155cfc300a1687a0335ca31bc61680de13b8c027c6168f56255cfc35c95680da855d3628c8068f5ec3f0d72845f68f5a85a4fc35c9566a1823f0a32206168f53e3f0d7248806
  | 5, 10 => 0x80da855d3428ca168f5a83f0d72346168ccfc35cb627c6168cdde55cfc35c9568f6024f8fc35c8067b5e43f0d727c616842034f8fc35c8068cdd33f0d727c6168f5a83f0d322061655cfc35c6a19c64680d3e3f0d727c6668f6333f0d71ec61687a033f0cd1bc6168f5a83f0d722060680d574ed3628ca16791a83f0d71f461680da855d2a28ca166a15749ca328488680da83f0a31a86166a1573f0d726490680da855cfc388a168f5483f0d71a06366a19655d3628ca166a19855cfc35ca166a1574b8a32848868f5e8520fc35c95680da83f0d71a86268f5533f0d72e09568cdd255cfc35ca168cdde55cfc334a167913e3f0d72007d6779a8520fc35c956
  | 5, 11 => 0x925e855cfc35ca166a1575212e28ca168f5533f0d71b46167a5a83f0d72206168f63355cfc3348067fda83f0d72206168f6036a0a31845b66a1533f0d727c9568f60355cfc3846b68d5a83f0d7220616785de3b8d722061680def3f0d72845f68a1483f0d72546e68f6034f93828c80680da83f0d71845966a1273f0d722061680de355d2228ca16791573f0d727c9968f6034f8fc33480680da83f0d127c6168f6034f8fb35c80680df154cfc35ca067c1e44f8fc35ca166a12e3f0d72206167bd573f0d728492691a034f8fa35c8068ce033f0d71f461680da8540fc35c97691de44f8fc35c8068a5a8520fc35c9568f6333f0c02206168f5b555cfc35ca16
  | 5, 12 => 0x879a83f0d726461680da859d3628c61680da83f0d71cc6167a59e54cfc35ca168f5573f0d72847866a16555cfc35ca1680da84e93628ca168f5a8520fc33469680da83f0d71e46168cd573f0d72847367b59e3f0d727c61680d6b3f0d727c6168f5e954cfc35ca168f5ed4f8fc35c95680da85793628ca1680d573f0d727c8368cd573f0d72847968cda83f0d72406160023d54cfc35c7b58a9a854cfc35ca168f5483f0d71b86167495754cfc35ca168cd57494fc35ca168f5e1520ee35c9568cdd255cd728ca166a0fc35c9524c5e68f5533f0d72546e68f6213cccd1bc61680da855d2528ca168f6253f0d71d861680da86711a28ca168cdde55cc828ca16
  | 5, 13 => 0x8cd573f0bc2849f680da855d3628c6c680da83f0d72686068f5b454cfc35ca168cd573f0d71ec79680da855ca31845c680da855d3928ca168a1a83f0d72545e66a1975e55728ca168f5573f0d72647468f4fc35c67190616002036a0a31845c58f5573f0bc2849968f5c13f0b82206166a1483f0d71ec7968bda83f0d727c6168f6033f0d720c61680d3e3f0c027c6168f5ed55cfc2f0a16
  | 6, 0 => 0x80de155cee300a127de3d895e855cfc35ca178f603725573f0b8255e3d691573f0d72845e780d573f0d71ac6a191e036b9a855cfc35ca1780da855d063f0d7285e3d8a1a8520fc35c9578f62155cfc35ca11f1e3d80d3e3f0d72000078f625735573f0d7285e0378da855d3628ca1780df16a1574d8a3285da8609573f0a32848878f6036a1573f0a8285e3d6a17f520fc28ca17871a8609573f0d7285e3d875a860cfc2c4a178f625785573f0d7285e287b557520fc35ca178f5a855cfc35c6819de3d7c53e3f0d72849278f5a855cfc334a1231e3d6a1a4520fc35c9578f5a85213e3f0d7255c008f5483f0d72541a680dde6a0d728ca1185e3d80dc155cfc2f0a17879e46a1573f0d7285e25779a855cfc35ca178f5ed74d573f0d7285e0355cfc35ca11bc307
  | 6, 1 => 0x8f6037b5573b4d7285e036a1573f0d72847078f6046a0fc35ca1185e2b7b5573f0d72849f77b5573f0d7320a127de3d74d573f0d72849978f603725573f0b8199e3d80d573f0c72846f78f603611573f0c0285e3d6a1574bca3284887791574f8fc35ca127de3d80d833f0b52846f780dc155cfc2e0a127de3d6a1793f0a32846178f5a8520fc35ca11ede037c53e4d8fc35ca178f5a655cfc35ca1221e037bd573f0d728499791e0355d3e3f0c0285e3d80d8555cfc2e0a1780df86a1573f0d7285e20749a855cfc35ca178f62b7b5533f0d7285e2b8a1483f0d72846f780da855cfc35c66195e3d8cda23f0d728461787a0355cd728ca11bde2c80da855cfc35ca178f6336a1573f0bc285e3d80d7255cee35ca1780da855d273f0c0285e3d791564f8fc35ca17
  | 6, 2 => 0x8f60355cfc35c7b1b9e3d80de160cee2c4a178f62b725483f0b8285e3d859a855cfc300a170023d6a1483f0d7141a338a1a355cfc35ca178f6034f8fc35c801f5e3d7b5e655cfc35ca1787a036a18355ca3285e0355cfc35c9524c6e70020355d3628ca11bda3d761a8520fc35ca1780da85dd573f0c0285e036a19155cfc35ca17886036a18255ca3285e33879a155cfc35ca178f6254f8fc35ca1201e3d80dbf55cfc35ca1780da855d2e35ca3285e2855d483f0d72846f788a036a1573f0d7285e036a9a83f0d728461780d574f8fc35ca11d5e3d55cfc35cb6284997896037bd573f0d7285e036a17555cfc28ca178f6337b0fc35ca1185e036a1573f0d72844278f61a6a0fc334a1185e036a0fc35ca11843378f5a855d2828ca1221e3d80d7455cfc35ca17
  | 6, 3 => 0x8f61a785573b8c8285e036c1a83f0d72846178f633805573f0c0285e3d7b5a8520fc35c95780da955cfc35ca127de036a1573f0e635c80700225779573f0d7285a3d6a1483f0d72c495780da855d363f0d7201e3d691483f0f735ca1780da855cfc35c98259e3d8ce0355cfc35c6678f60c6a1573f0d71ade03749a83f0d72846178f57355cfc35ca11bde3d895f14f8fc35c8078d6036a15735ca3285e3d5d93e3f0d72848878f5a855d483f0bc285e036a19c55d3628ca1780dca6a1573f0d7285e3d80da855d1835c58780d57420fc35ca11bde3d8cd573f0c02eca17002036a15728ca10d5a3d6a18b520fc35c95780da855cfc35ca10b5e496795754cfc35ca178f6036a1803f0af285c008f5a83f0d72842f68f60355d533f0c0285e3d8ad533f0d72846f7
  | 6, 4 => 0x8f6034f8fc35cc4201e3355cfc35cb62849f780dde6a157300a3285e3d80de13b8c02846178f6256a1573f0d7201e3d855c455cfc35ca178f625785573f0c0285ded791573f0d72849f78f5ec6a1533f0d7285de46a1573f0d72007d780da855cd728ca1241e2880de155cee35ca178f6034f8fc3a4d7201c008f63355cfc2f0a168cdd355cfc35ca127de3d6a1573f0d32848878f5f154cfc35cc8285e3d895573f0d7300a1780da8609533f0d7285e3d8cd573f0d72847b787a0355cfc334a11bdde46a1573f0d72847d78f6036a157378d7255e035f9573f0d72846f7851ef6a1573f0d7285c008f5a4520fc35c9568f5a86657955ca3285e03779a855cfc334a1780da855d3628ca1221e3d8cda855d2f28ca179023d6a1483f0d7255e036a1573f0a32846a7
  | 6, 5 => 0x80da855cfc35ca1215da8659574d8fc35ca1780d7555cfc35ca11bde3d6a1575212f28ca1780da855d1d3f0d7285e2880da855cf835ca176a1574b8fc35ca1221e3d7b5573f0d733ca178f6256a1833f0b1285e3d8cd9e55cfc35c6b780dfc6a1573f0d7285e478f6034f8fc35c8078ce0355cfc35ca11f5e3d869a863ce9320a178ce2855cfc35cb8285e3d80d573f0e535c9578f5a8520fc35cd5255e477c5e44f8fc35ca178f62b7b4fc35ca1185e3d846034f8fc35c8078f5ed3f0d7320a1185e3d6a17a55cfc334a178f63355cfc300a1221e37739a855cfc35ca178f628691483f0d7285c008f6034f8d72004168f5e44f8fc35ca1185e3d80dc13f0b82846178f6036a17255ca3285e3d8cdd855cfc35ca178f5a855cfc35ca1235e3d80d5744cfc35c957
  | 6, 6 => 0x8f6036a15728ca116de3d80ded5a8fc35ca178ce1e55cfc35ca11bde356a1573f0d7284887785de55cee35ca1221e3d6a17b520fc35c95791a3d6a1483f0d7255c008f5a855cfc284476842036a1573f0d7201e3d8cdcb55cfc35ca1780da855d2a3f0d7285e036a1573f0d72845978f6257855735ca3285e037d1a855cfc30ca176a15749cfc35ca1221e3d80df14f93828ca1780da855d363f0b5285e3d845a855cfc35c77780da855d293f0d7285def791a83f0d728461780da855cfc344a127de3380d573f0d72007d78a2036a1573f0c0285e036a0fc35ca11844d78f6037c53e3f0cd285e3d7b557520fc334a178f62b6a1693f0d7285e3d851ed55cfc35ca1780dde6a1573f0d7255e3380da855d3628ca178f59e55cfc35ca117de3d80da8638e935ca17
  | 6, 7 => 0x8f6034f8fc35ca1199e036a1574d0fc35ca178cda855d2e3f0d7285e3380def3f0d72846170023d7b1533f0d7285a03731a83f0d72846178f6035e13e3f0c0285e3d55d483f0cd2846f78f62576d573f0d7285e3d895573f0d72847678f5c955cfc300a1221e3d5b9573f0a32848878f5cf55cfc35ca1265e3a6a1573f0d728488780da855cfc334a1241e1e80df14f8fc35ca17879ed55d483f0d7285e3d8cde855cfc35ca178f55754cfc35ca11b5e3d80d573f0d71a0637836036a1573f0d71ade3d6a1573f0d721c81780da855d3628ca113de037bd573f0d72840977a5a855cfc35ca1221dff6a1573f0d72848878f6337c5573f0cd285e3d80d3e3f0f135c8078ada8520fc35ca124de036a1574d8fc300a178a203775573f0d7285c008f5ed520fc35c956
  | 6, 8 => 0x8f6034f9163f0d7201e3d8ccfc35cb628461790a036f1573f0d7285e03779a855cc828ca178f5a8520fc3a0d7255e3d8cdd355cfc35ca178f6036a1574e0a3201e03765a455cfc35ca178f5a255d533f0d7285e3d7b5e43f0d72846178f62b7a1483f0d7285e3d895a863ce935ca178f6036f1833f0b1285e3d7b557520fc35c9578f6036a157410a3285e3d80d3e3f0d72004178ce1e7c5573f0d7285e3d8cd9e55ced35ca178f6036a1573f0cd201e3d895a855cfc300a17895a855d363f0d7285e3d895cf55cfc35ca178f5c95cd573f0b8285e3d885573cccd2846f78f63374cfc35ca1185e3d886036a15728c6b70023d895573f0d7201a036a1833f0b12844d78f603759573f0d7285e036a1575213628ca1787a03695573f0d7285da855d483f0d7284937
  | 6, 9 => 0x8f5a8520fc35c95151e338a1e155cfc35ca178f5e455cfc35ca1265e3d6a1573f0a82848876a1575212e3f0d7285e3d80da83f0d128461780da855d2e320a3285e037793e3f0d72846178f59e60d533f0d7285e3d55d483f0d72846e78f6036a1533f0d71ade3d80d573f0bc2846f780dd26a15735ca3285c0080da855d2e28ca1680dc155cfc300a127de3d7a157520fc35ca178cde96a1573f0d7285e3d85da860cfc2b8a178f62180d6e55ca3285e3d80d3e4e0fc35c80780da855cfc35ca11c9e3d6a13e3f0d720077780de355d223f0d7285c008f6033f0d7200346875a8609573f0d7285e3d80da855cd728c9c78a1a8520fc35ca1255e1e55d483f0d72846f7002036a13628ca10a9a47895f155cfc35ca178f62b520fc35ca11b9c008a1ed55cfc35ca16
  | 6, 10 => 0x80d6b55cfc35ca127de3d80da455cfc2f4a178a2036a1574e0a3285e3d6d9573f0d72007778f6036a183484a2285e037858255cee35ca178f63355cfc334b8285e4380da860cfc2d4a178f5ed6a1573f0cd285e036a1833f0b52849f78f5ec4f8fc35ca1221e03779a855d0d35ca178f603554fc35ca11bde3d895e455cfc35ca178f6036e1573f0d7191e3d80da855cfc29ca178f5a85f1573f0d7285e3d6a1483f0d72e095780dc95d5573f0b8285e3d6a1533f0d728495780dde6a1573f0d71ade3d8ada754cfc35ca1787a036a1833f0b1285e036a157494fc35ca178a20355cfc35c951b9e3d80da855d2b28ca178f6035593e3f0d7201e3373d573f0d72849f78cda855cfc35ca1241e036a1574d8a32842a780da86711a3f0d7285e33779573f0d7320a17
  | 6, 11 => 0x8cde455cfc35ca127de0370d573f0d72849f78f5a869d483f0d7255e3b80da355cfc35ca178f62b785533f0d7285e3d895de55cfc35ca17885a855cf335ca1241e036a18255cfc300a178f60355d103f0d71adc008cde955cfc35ca1680da855cfc35ca11cde3380d7555cfc35ca17922217b5573f0d7285c008f53e3f0d72007768f62555cfc2e0a3285e3d80da854ced35ca178f603785573b8d7255e3d6a1573f0cd284997879ed6a1573f0d7285e3d80d573b8c02847678f6035d9533f0d7285df76a1573f0d72849f787a036a1573f0d725de3d829ed55cfc35ca1780dde5b9573f0d7285e037c53e3f0d72007d780df154cfc35ca127de3d885f14f8f335ca170023d895573f0c0285a036a1573f0d72847977b59e55cfc35ca127de3d80d6c55cfc334a17
  | 6, 12 => 0x80da855d36488a3285e03779a855ca32845578f63376d573f0d7285da85fd483f0d72849f78f60355d473b8c0285e036eda855d3628ca178f603721573f0b7285e3d55d3e3f0d720077780da8651573f0d7285c0080def54cfc35ca1680da855cfc35ca1129e448f6034f8fc35c8078c6036a1573d8d7285e27779a855cfc35ca17879a855cfc35ca1265db06a1573f0d72848878cdd3749573f0d7285e3d8cd9e5a8fc35ca178f603704fc300a1185e3d8cd573f0d72e095780da859d574d8a3285e3d80d573f0a32846478f6256a1574e0a3285e3d7b5a855cfc35c9578f6036a157448d7159dd26a1573f0d72848878f5a855cfc35c95249e3d895c455cfc35ca178f6216a17955ca3285e03779573f0d72845d780da855d113f0d71ade036a1573f0d72848b7
  | 6, 13 => 0x779a85e5573f0d7285e33749a855cfc35ca178f5a855cfc28c6b19de3d6a18f3f0d71ac677002036a15728ca1171a3d785a8520fc35c95780def55d533f0d7285e3d7b59e3f0d72846178f6035acfc35ca1185e336a1573f0cd2849f78f5c155cfc2e0a1221e3d8bde155cfc35ca17002486a1483f0d7255a3d8cd573f0d7304a178f5a85a5573f0c8285e4780df14f8fc35c8078f61d6a1573f0d71ade3d8cd9e55cfc2f0a1780dde55d3e3f0c0285e3d8cdd355cd728ca178bda855cfc35ca127de036a17d55cfc35ca178f6034f8fc35c80111e3d7a1a855cfc35ca178f5e855d533f0d7285e3d80d573f0d72848377bda855cfc35ca11ddc008f5a855cf435ca1680d574f8fc300a127de036a1573f0d7284227895a8609573f0d7285e3d725a8520fc35c957
  | 6, 14 => 0x8f633790fc35ca1185e3d80dc33f0d72846178f626705573f0d7285c008f6036a0fc2d46b6921a855d483f0d7255e3d851573f0cd2846f780dfe6a1573f0d7285e037c5ef3f0d72845d780da8420fc35ca1185e036a1574d8a32843578a2036a1573f0d0285e03779574f8d728ca1780df55b5573f0d7285e3d895f1520fc35ca178f59e605573f0d7285e096a1573f0d72848878f5a8520fc35c951b9e3d55d533f0d72d8a176a1573f0d728488135e3d7dda83f0d72846178f6036a1573f0aa201c0080da84d8a32846168f633785573f0cd285e3d80d3e3f0fa35c807875ef6a1573f0d7285e3d679573f0d72849278f5d355d533f0d7285e3d8cda755cfc35c957885ed55cfc35ca127de3d6a1483f0d72545878a1a8520fc35ca1185e3d80da855cfc334697
  | 6, 15 => 0x1a855d3628ca102da3d80d574f8fc300a1780da855cfc35c7b1e5e3d8bda83f0d72846178f5ec679533f0d7285e3d8a1ed55cfc35ca1780daa55d3e3f0d7285e3d80d3e3f0c02846178f633785573f0d7255e037fd573f0d72846f70023d6a1483f0d71eda3d875ed55cfc35ca17869ef6a1573f0c8285e337bd573f0d72848878f603701573f0d7285dcc6a1573f0d7284887001a8520fc35c9524d8008f5e855cfc35ca168f5a4520fc3a4d7285e3d691573f0d7284927749a855d483f0d7285e036a1574d91a28ca170023d80da83acd7285a1e80da83f0cd2846178f5a955cfc35ca1221e036a1574d8a32846178f6036a19955ca3285e3d8cda855cfc35c7b70023d6a1493f0d7285a036a17e3f0d72846178ce1e785573f0d7285e3d80de155cee35c6b7
  | 6, 16 => 0x8f62b520fc35c951b9e3d851f14f8fc35ca178f6256a1573f0d71ade3d80d6e55cfc300a1780da855cfc35ca10ade036c1574f8fc35ca1780d573f0d72849f0a1e3d6a1573f0cd2848e780da866d573b0d7285e3d885ed3f0d728461780da855cfc28c6b1a9e3d7b5574bcfc35ca1780da863cfc35c6b1a9e03779573f0c02846f780da855cfc2f0a127de257c5ef4f8fc35ca17815a855cfc35ca1221da855d483f0d72549378f6036a1574b8a3285e4280dc355cfc35ca178f6336a0fc334a1185e1b6a1573f0d72848878f63355cfc35c951b9da865d7955cfc35ca1700233749573f0d7285a3d80dc360cfc2c4a1780da855d083f0a8285e3d80da855cfc3006b78f603691573f0c0285e036a1573f0d72849d780da455d363f0d7285df17913e3f0d72849f7
  | 6, 17 => 0x8f6036a0fc2c4a1131e036a1573f0d72849a78f6034f8fc35c80145e3d8cdd155cfc35ca178f5a855cfc35ca1225e3d691483f0d72849578f5b76a1573f0d71ade037815749cfc35ca1780def5213e3f0d7285e3d80da855d3128ca1780dde55cd728ca11bde3d7a1e455cfc35ca178f60355cfc300a1175e4869157520fc35ca178f62b55cfc35ca11f1c008f59f55cfc35ca168f5573f0d7320a11f1e3d80dc155cfc35c95780dde55cfc35ca1025e3d80d9055cfc35ca17001ef7913e3f0d7285a257bda855cfc35ca178f63378557320a3285c008f63355cfc35c7b68f59e54cfc3a4d7285e036a157454fc35c80780da8554fc35ca127de036a1574d8fc35c6c792e3d80d3e3f0d7201e3280da8540fc35ca178ce1e6a0fc35ca1185e03779a855cbf28ca17
  | 6, 18 => 0x80da855cfc35ca1195e3d80da455d3828ca1780da855d2f4b8a3285e3d6a17955cfc300a178c2036a0fc35ca1185e3d80da855cfc2f0a1788e036a1573f0cc285e3d80da83f0d71ac3b780da855d0e3f0d7285e3d80cfc35ca11842878f6037bd533f0d7285e1b6a157520fc35ca170023d55cfc35ca106da3d80da83f0bc2846178f6036c5573f0d7255e337a59e55cfc35ca178f6257b5573f0d7285e3d8bda863ce935ca178a1a855cfc35ca1179e21879a83ccd72846178f6036a1574d4a3285e036a157420d728ca1787a036a157320a3285e3d6a1573f0cd2841978f6034f8fc35ca3201e3d8cd573f0d728474780dc955d273f0b8285e3d8cde955cfc35ca170023d80d3e3f080111a036a1574bca32849f78f5e15e5573b8d7285e4980df154cfc35ca17
  | 6, 19 => 0x80dd76a1573f0d7285e2b7b5483f0d72849f780da855cfc35c9c269e036a15740cfc35ca1780da855d3c4d8a3285e3d80da855d2628ca178f6036a12f28ca1185e3d895573f0d72848078f63355cfc2d8a3285e3d8cd9e60cfc2c4a17002286a1483f0d725580080d3e3f0d72000068f6036a1573f0e435de3d7c5e43f0d72845d780da855d3628ca1069e3d80df25a8fc35ca178f603771573f0d7255e036a1823f0a32846178f5a855cfc35c95065e3d80df13f0d72845f78f5a855cfc31ca1221e036a1573f0d32849f70023d80d3e3f0d7199a3e80da855cfc374a1780dd46a1573f0d7285e3d80da855cfc39c5378f6036a0fc35cb1199e3d7915754cfc35ca178f6036a1573f0c5285e036a13e3f0d72007d78f5a855d4c3f0cd285c0080da855d3628c4f6
  | 6, 20 => 0x8f6036a0fc35c6b189dec6a1483f0d72849f78f5ec55cfc35ca1265e3d8cdd355cf935ca178cdd2679573f0d7285e036a1574d8a32845c78f5a855d533f0d7255e3d80d3e3f0f335c8078f6036a0fc34ca1185e03749a855cfc2f0a178f6336798f3a4d7285e3d8cdaf55cfc35ca178f6036a0fc35ca1181e33679574d8fc35ca178f633749573f0d7285e3d7a19e55cfc35ca1780dc955cfc300a127de035b9573f0a32849f78f6034f8fc35c8002de1e6a15754cfc35ca1780da855cfc35ca1169e037798455cfc35ca1780da8655573f0d7285e3d8cd57498fc35ca170023d6a1533f0d72559ef791573f0d72846f78f6036a1573f0a3199d9e55d533f0d72849f78a1a8691483f0d7285e33879a855cd728ca1780da8679574d8a3285e3d6795654cfc35ca17
  | 6, 21 => 0x8f6036a0fc2a0a1185e3d8cdc255cfc35ca178f6036a0fc2d4a11ade336798255cfc35ca178f6336f9573f0d7285e3d8cd9e55d3828ca178f63374d573f0bc285e3d80da83f0d72706078cdec55cfc35ca127de036a1573f0d72789d78f6035ad573f0a3285e3d6755754cfc35ca178f6337b1533f0d7285e3a80da83f0d72846178f59e635573f0d7285e1a779a855cfc320a1780de96a0fc35ca1185e3d6a157538fc334a178f59e55d533f0d7285e3d55cfc35c6b19c6478f63355cfc35cbc285e3580da83f0d72846178f633679573f0d71ede3d679533f0d72846178f6036a15535ca3285e036a1573f0a82849f780da84b8fc35ca1185e21879ed55cfc35ca17
  | 7, 0 => 0x8f63380d5748cfc35ca188f6256a15754cfc35ca188f6036a1573f0e935c95887a03725a855cfc35ca1800203779a855cd728ca178f603785a855cfc334a188f6216a1a255cf335ca1880da855d36488fc35ca1887a036a157520fc35ca180023d6a1573f0d72840e70021e80da855cd72844178f6037c5e44f8fc35ca188f6176a1573f0d7320a188f63380d573f0d72842788a2036a1573f0d7338a180023d80da855cfc2a0a1780da860957520fc35ca1880dde6a157518fc35ca180023d895e155cfc35ca17002036a18255cd72844170023d80da84e0a32842a78f6036a16a5a0fc35ca188f6036a18f628e935ca188f60371d573f0d72e0a188f6256a17055cfc35ca188f6036a16a4f8fc35ca180023d80d6a3f0d72841a78f6036a1573f0d72004488f5a868957520fc35ca188f6066a157520fc35ca180023d80da8520fc35c9570023d80da83f0cd2842a7
  | 7, 1 => 0x23d6a0fc284440a80b78f603785a855cc028ca1880de16a18255cfc35ca188f603725a855cfc35c9580023d6a17955cfc28ca178f62173da855cfc35ca180023d80dad3f0d72842778f6036a157520fc35c9588f6216a157520fc334a188f6036a15747cfc35ca188f6036a1573f0cd2842a80023d80da855cd72544178f6256a18755cfc35ca188f62b80de155cee35ca180023d6a1573f0d72000b78f6036a1573f0d72844988f60370557520fc35ca188f6216a1573ccd72e0a180023d80d573f0d72840d70021e80da83f0d72842a70023d8cda255cfc35ca170023d80dec4f8fc35ca178f6036a1573f0d72843c88f6036a1573f0d72005788f6036a18b55ce935ca1880df56a18255cfc35ca18002036a1823f0d72842a78f6037b58f55cfc35ca188f6086a19e55cfc35ca188f6037b5573f0d7308a188f6216a1574b0fc35ca180023d6a157284441040b7
  | 7, 2 => 0x8ee2880da855cfc35ca180023d895f14f8fc35ca178f63355cfc35cc82e0a188f6337199e55cfc35ca188f62b7b5a855cfc35ca188f6146a1573f0d72c4a188f5ed6a1573f0d7320a180023d80da83f0d72542a70023d6a1833f0b12840b7002036a9a855cfc35ca178f6216a157538fc35ca188a2036a1573f0d7320a188f62b6a1483f0e935ca188f62f6a18f55cfc35ca188f6036a16a3f0d72840b88f6036a1573f0d7324a188f5e46a1574f8fc35ca188a2036a1573f0d733ca180023d8cdec55cfc35ca170023d791573f0d72841a70023d80dc13f0d72842a70023d869a855cfc334a17002036a1573f0d72843378f6036a1573fcfc35ca188f6036a18755cd728ca188f603771573f0d72e0a180023d811a855cfc35ca178f603785573b8d72844488f6036a18555cfc35ca1887a03785a855cfc35ca188f6036a1574e0a32842a88f6036a1573f0d7200538
  | 7, 3 => 0x203749a855cfc35ca178da1e80da855cfc35ca1880da8609573f0d72844188f60373da855cfc300a188f6036a15743cfc35ca18892036a1574d8fc35ca188f6036a157484d728ca188f62b725a8520fc35ca188f62d80d6e55cfc35ca188f6036a18f3a4d7320a188f6036a1574e0fc334a188f6036a16a3f0d72c4a180023d785573b8d72840b70023d8ada8520d72844178f62b80da855cfc300a188ae036a1574d8fc35ca188f6036a1573f0c8300a1800203779a855cfc2844470023d80da855cfc35c9c78f603785a855cfc35c9588f6036a1573f0d7344a188f6037855751cee35ca188a2036a1573f0d728444880da855d363f0d72843588861e6a157520fc35ca1887a036a1573f0d72842a8002036a1573f0d7284027002036a1573f0d71ac6a78f603791a855cfc35c8088f6036a1573f0c82d4a188f6036a1573f0d72841488f6338ad573f0d72e0a18
  | 7, 4 => 0x8f6036a1573f0d72cca188f6036a157428fc35ca188f6036a1573f0d72544188f6037257655cfc2e0a18001aa6a1573f0d72840b787a036a1574e0fc35ca188f62b785a8520fc35ca188f6036a15751cfc300a180023d819573f0d72841978f603711573f0d72b0a188f6256a1573f0d7320a188f6036a1573f0d72843688f6036a157500fc35ca188f621791a855cfc35ca188f6036a1573f0d72c8a188f59e55d484f8fc35ca18002286a1573f0d72840b78f6336798355cfc35ca188f6036a1573f0d72843d88f62180dc955cfc2e0a188f63380da855cfc35c6b88f603725573f0b82840b880da855d36468fc35ca188f6257c5574f8fc35ca18002036c1a855cfc35ca178f603725574a0fc2e0a188f6036a18f3a4d72844488f6036a19955cfc35ca188f6036a1573f0d72546e88f5f9791a855cfc35ca188f6036a1573f0c02844488f603705573f0d72842a8
  | 7, 5 => 0x8f6147c5a855cfc35ca188ae036a1573f0d72549388f6036a157434e935ca188f6036a1574e0fc35c9580023d791574f8fc35ca178f603785a855cc828ca180023d885a83ccd72842a70023d80df14f8fc2844470023d80dc155cfc2e0a1780da86096d55cfc35ca180023d80da855cfc35c7b70023d80d573f0d72841278f5a85cd573f0d72e0a188f5e46a1573f0d72c4a188f63380d6e55cfc35ca188f6036a1573f0e935c6b8002036a1573f0d72549378f603691573f0e935ca188f633679573f0d72c4a188f63374da855cfc35ca180023d80de155cee300a170023d6a18f3a4d72840b78f6036a157480fc35ca1880dde6a19e55cfc35ca180023d6a1573f0c02840b78f6256a1573f0d7284448001a855d363f0d72840b78f6036a157404fc35ca188f603725573f0f32e0a180023d55cd7284410680b78f621725a855cf335ca180023d679573f0d7284017
  | 7, 6 => 0x8f63380da855ced35ca188f62180da860d5728ca188f6036a1573f0c428ca188f63380d7655cfc35ca18001ef791a855cfc35ca178f6036a15742cfc35ca1880dde6a1573f0d72fca18002036a1573f0d72844d78f6035b9573f0e935ca188f6036a15751cd728ca188f62b6a1483f0d72844188f6036a18f46cfc35ca180023d80ddc3f0d72842a78f603705573f0d7300a188f603725a455cfc35ca188f6037c53e3f0d728ca188f6036a157520fc35c6b80023d55cfc35cb92840b70023d80da855cd71ac4178f6036a1573f0d72b4a1880def6a1573f0e935ca180023d80da455cd72844178f6036a1573f0d7328a188f6036a1573f8fc35ca188f6036a1573f0d72842588f63380d574a0fc35ca188f603711a860cfc2c4a180023d8aded55cfc35ca170023d7b5573f0d7320a170023d3f0d72842a0680b78f603705bd55cfc35ca188f60355d3e3f0d7310a18
  | 7, 7 => 0x8f603785a855d0d35ca1880de96a19e55cfc35ca18002037bda83f0d72842a78f6336798f55cfc35ca188f6037258f55cfc2e0a188f6036a1574c4fc35ca188f603771573f0d72842a80023d80da855cfc2004478f6036a1573f0d72843288f603741a855cfc35ca188f6036a157414fc35ca188f6036a1573f0d72005188f603785a855cfc35c6b88f603735574f8fc35ca188f62b80d573f0d72546e88f6035b957520fc35ca188f6036a157460fc35c9580023d80d6e55cd72844170023d875a855cfc2844478f5d36a157520fc35ca188f62b6a1484e0fc35ca188f6338ade155cfc35ca188f633785573f0d7320a1880def6a157520fc35ca188f6216a1573ccd72842a8002037bda855cd72844170023d80d573f0d72546e700203779573f0d72841a70023d80da83f0d71ac2a78f60e80da855cfc35c6b88f6036a1573f0d72843f80023d80da43f0d72842a7
  | 7, 8 => 0x23d80ded55cd728441787a036a1573f0d7320a188f603691573f0d72844188f6036a1573f0d71ac6480023d80da855cfc35c9878f6036a1833f0b12841a88f6037c5573f0d728409880dde6a1573f0d72840b880dde6a18355cfc35ca180023d8cd573f0d72d8a178f6036a1574fcfc35ca188f6036795754cfc35ca188f6036a157520ed35ca180023d7b5e455cfc35ca1780def6a1573f0f135ca188f6037856e55cfc35ca188f5f3791a855cfc35ca180023d6a1583f0d728408780da8609573f0d72841f88f6036a15741cfc35ca180023d8cdd355cfc35ca178f6036a1573f0ee35c8088f6037b5573f0e935ca188f6036a1573f0d728c8088f62b80da855d3828ca188f6256a1573f0f535ca180023380def55cfc35ca178f6036a18354cfc35ca1800203731a855cfc35ca170023d80d6e3f0d72842a78f6036a1573f0cd320a1880da85d5573f0d72e0a18
  | 7, 9 => 0x8ca1e80da855cfc35ca188f6036a1573f0d71ac5280023d80da855cfc344a170022880da855cfc2844470023d80da855cfc35c66700203779574f8fc35ca178f6036a1573f0d73209588f6036a1573f0c02b4a1887a036a1573f0d7334a188f6036a1573f0a32842488f6036a1573f0d733c95880def6a1573f0d72844188f603691574e0fc35ca1880dde6a1573f0d72c4a180023d6a1574e0a32840b780da855d2f4b8fc35ca180023d80ded3f0d72842a78f6036a157478fc35ca180023d80d57408d72841570023d6a1573f0cd2840b78f6146a1573f0d72e0a1887a036a1573f0d72844488f61a80da863ce935ca188f6036a19e55cfc35c8080023d80da83b4d72842a78f61a80da855cfc300a180023d80de155cee2844478f6036a1833f0ee2c4a18002036a1083f0d72842a78f6036a157490fc35ca188f6036a1574d4fc35ca188f6036a1573f0d71ac418
  | 7, 10 => 0x23d705573f0d72840b78f63380da85a8fc35ca188f6336a1573f0d7334a188f62b6a1483f0d733ca1880da855d363f0d72841a80023d80d573f0d72001a78f6217b557520fc35ca188f6037b5573f0d72842a88f6037c53e3f0d72840b88f6036a1573f0d7290a180023d80d573f0da2841370023d80da863ce92844470023d80da855cfc35c5278f6036a18855cfc35ca180023d875573f0d72841a78f61a71da855cfc320a188a2036a1573f0ee35ca188f6156a1573f0d72c4a188f6136a1573f0d72c4a188a2036a1573f0d728ca1880def6a1574e0fc35ca188a2036a1573f0d72841a8001a8609573f0d72840b78f60355d3e3f0d7300a1880da855d083f0d72842a88f6036a1573f0dd2843b88f6336a1573f0d733ca18001a855cfc360d72840b78f6036a16a3f0d72e0a188f6036a1573f0b628ca188f6036a19e60cfc2c4a188f6035b9573f0d7284418
  | 7, 11 => 0x8f6036bda855cfc35ca188f6256a1573f0d728ca188f6036a19e55cfc300a1880da8679574d8fc35ca188f6036a157514fc35ca188f6336a1573f0d72843e88f6036a157400fc35ca180023d6a1573ccd72840378f60379da855cfc35ca1880dde6a18f55cfc35ca188f62580de155cfc35ca188f5e46a1573f0d72e0a188f6337b19e55cfc35ca188f6037c53e3f0d72c4a188f6036a1834f8fc2c4a180023d80d573f0d71ac6470023d895a855cfc2844478f6036a1573f0d72841e80023d80da855cfc35c9e78f5e16a17955cfc35ca18002036a1573f0d72840470023d869a855cfc2844878f62b6a1483f0d72844488f6037e5a855cfc35ca188c62880da855cfc35ca18002036c1a855cfc2844478f6036a157498fc35ca188f6037c53e3f0f335ca188f6037b5573f0d72844188a2036a19e55cfc35ca188f6036a1573f0d72842c88f6036a18f3a4d72841a8
  | 7, 12 => 0x8f6036a1573f0d72844388f6036a1573f0d72c48088f603691573f0d733ca188f62180da860cfc2c4a188f603771573f0d72844488f6036a1573f0f335c8080023d6a1573f0d72842078f6216a1573ccd7334a188f63380dec55cfc35ca188a2036a1a455cfc35ca188f61d6a1573f0d72c4a180022880d573f0d72841a78f62b80ddc55cfc35ca1880de2779a855cfc35ca188f6036a1573f0d71ac56880dd26a19e55cfc35ca188f6036a17955cfc28ca18002037c5ef4f8fc35ca178f61d6a15753cfc35ca180023d80dc155cfc300a178f6036a1573f0d72000b88f633679573f0f935ca188f61a6a1574f8fc320a18000008f6034f8fc35c8060023d869573f0c82841a78f6036a1573f0d72844688f603785574f8d728ca188f61d6a18355cfc35ca188f6036a19e63ce935ca188f6037b5574e0fc35ca180022880da855cfc35c9578f6146a157520fc35ca18
  | 7, 13 => 0x8f6036a1573f0d72f0a188f6036a157448fc35c6b8002286a157520fc35ca170023d8cd9e55cd72844170023d80df154cfc35ca178f6036a19e55cfc35c7b80023d80dc955cb82844170023d7b59e55cfc35ca1780def6a1573f0d7320a188f603795a855cfc35ca188f6146a157530fc35ca180023d80d6b55cfc35ca178a2036a1573f0d72840288f6036a1573f0d72e8a188f603785573b8d72840b88f6037858355cee35ca188f6036a1573f0ea35ca188f6036a18f4f8e935ca188f603691573f0d72844488f6036a1833f0b12844e80023d80da860cfc2d4a178f6036a1574f8fc300a1880da855d3e4d8fc35ca188f633679573f0e935ca180023d80d574f8fc35c8078f603771573f0d72f8a188f603725573f0e92e0a188f6036a1574a0b828ca188f6036a18155cfc35ca180023d6a1573f0ef35ca170023d6a1573f0d72840578f62580df14f8fc35ca18
  | 7, 14 => 0x80da8609573f0d72841a8002036a17e55cfc35ca178a2036a1573f0d72c4a188f6037c55754cfc35ca188f6036a1573f0d72841180023d8cde455cfc35ca178a2036a1573f0f335ca18886036a1574d8fc35ca180023d80dc355cfc35ca178f6036a18355cfc300a188f6036a1574a0fc300a188f6036a18f51cfc35ca188f6036b1a855cfc35ca188f6036b5573f0d72e0a188f6036a1574e0a32841a8002036a157420fc35ca178f6036a1573a4d72d4a188f6036a18955cfc35ca180023d6a1573f0d71ac0b70023d8cd9e3f0d72842a78f6036a1573f0d7308a188f6036a1573f0cd2841a80023d80dc93f0b82842a78f603785573b8d72c4a188f6036a1573f0d73206888f6036a157424fc2a0a180023d895573f0d72841a78ba2880da855cfc35ca180023d7dda855cfc35ca170000080da855d3628ca160023d8ada83f0d72843178f6036a157534fc35ca18
  | 7, 15 => 0x8f6036a1533f0e935ca188f6036a1574c8fc35ca188f633679573f0d72844188f63374d9e55cfc35ca188f603725573f0b82844180023d80d573f0d72841870023d8bda855cfc35ca178f6036a1574bcd728ca188f6036f9a855cfc35ca188f6256a18355cfc35ca180023d80d574f8fc300a178f6036a1573f0d72842e88f6036a18f3a4d72c4a188f6036a16a3f0d72d4a188f6036a19e55d3828ca180023d6a17f520fc35ca178f60374da855cfc2f0a188f6036a1573f0c02c4a188f633679573f0d72842a88f6036a15b55cfc35ca180023d80dc155cfc2844478f603725573f0b82842a88f62b80ded55cfc35ca188f6036a157430fc35ca188f5a855d533f0d7320a180023d6a1573f0d72840a70023d5b9573f0d72840b78f603785573f0d728409880da8609573f0ee35ca180021e80da855cfc334a178f603791574f8fc35ca188f5e46a1573f0f135ca18
  | 7, 16 => 0x8f6036a18f55cfc300a1880dde6a157520fc35ca1880da863d574d8fc35ca180023d80da83f0d72842178f6036a1573f0f735c95800233879a855cfc35ca178f6036a157424d728ca188f61a80ddc55cfc35ca188f6036a1573f0d72844588f6036a1574f93828ca188f603711574f8fc35ca188f6037059e55cfc35ca188f6036a1574f8fc334a188f633679574e0fc35ca188f61a7c5a855cfc320a188f6036a17f3f0d72c4a188f6036a15750cfc35ca188f6036a1573f4fc35ca188f6036a18e55cfc35ca1880da855d273f0d72e0a188f6256a1573f0d72c4a188f6036a157484e935ca180023d6a0d7284410a80b70023d8cda855cfc334a178f6256a1573f0f335ca180023d6a1573b4d72840b78f60355d3e3f0b828ca188f603709a855cfc35ca188f6036a16955cfc35ca188a2036a1573f0f635ca1880da86798255cfc35ca188f60a6a157520fc35ca18
  | 7, 17 => 0x23d8ada8520fc35c9570023d7c5e44f8fc35ca178f6036a1573f0d72841788f6036a1573f0d72c0a188f62b6a1483f0f735ca188f6036a17f55cfc28ca188f6036a1573f0cd2844688f6036a1574f8fc35c9580023d6a1573f0d7294a178f6036a1573f0c02eca1886a037bda855cfc35ca188f6036a157464fc35ca188f6036a1833f0d72843b88f6036a1573f0d72d0a188f6036e9a855cfc35c95880da855cfc35cb12844d80023d81da83f0d72842a780dde6a1573f0d72841088f6146a1573f0d7320a188a2036a1a355cfc35ca180023d8cda855cfc35c95780da855cfc35ca11384d80023d55cfc284440680b70023d80da83f0d72a4a1787a036a1a155cfc35ca188f6036a1573f0d734ca188f633885e155cfc35ca180021e80d573f0d72841a70023d8cd573f0d72841c70023d80da855cfc2844678f60364d6e55cfc35ca188f6336795754cfc35ca18
  | 7, 18 => 0x8f61d6a157520fc35ca188f6036a157484d7288a188f633679573f0d72844488f63380de155cd728ca180023d791a855cfc35c8078f6036a19e55cfc35c6b80023d80da8554fc35ca178f6036a18655cfc35ca188f6037858455cfc35ca188f603755a855cfc35ca188f61a80ded55cfc35ca188f63380da860cfc2c4a188f603705573f0d72840b80023080da855cfc35ca1780da8671574d8fc35ca180023d8ad483f0d72841a70023d80d573f0d7284287002036a1573f0d72843578f6036a1573f0d228ca188f6036a1573f0ee35c6b80023d80da855cfc35c517002036a1573f0d72841f70023d80da855cfc2f0a178f603691573f0d728ca188f6036a1573f0d71ac1a88f61980da855cfc300a1800221879a855cf335ca178f6036a1833f0b12b8a188f6037c5484f8fc35ca188f63980da855cd728ca188f6036a1573f0d72a4a180023d80da455cfc284447
  | 7, 19 => 0x8f6336a1573f0c828ca188f6036a1573f0db35ca180023d80da83f0a82842a78f6036a1573f0d72a0a180023d80d5955cfc35ca178f62180da855cc828ca180023d80da8424d72842678f63380da863ce935ca188ce036a1574d8fc35ca188f6036a1573f0d72843988f5a855d484bcfc35ca188f62b6a18b520fc35ca180023d80da855cdd2844170023d80da860cb12844178f6036a157554fc35ca180023d80d3e3f0d72840c70023d80da855d2f28ca178f6037855754cfc35ca188f6036a1573b4d72841a88f6036a1574ccfc35ca180023d80d5735ca62841a78f6036a17255cfc35ca1887a036a157548fc35ca188f60372da855cfc35ca180023d80da8284441042a70023d80da83a4d72841d780da866d8255cfc35ca188f6216a1574f8f335ca188f6036a1833f0e92c4a18002036a18255cfc28ca1780da8609573f0ec35ca188f6036a14851cfc35ca18
  | 7, 20 => 0x23d80da855cfc28c6b78f6036a157510fc35ca180023d80da863cfc35c6b78f6036a1833f0b1288a180023d80da85a8fc284447002036a1574b8fc35ca178f6036a1573f0e835c9588f6036a1573f0d7350a188f6036a18d55cfc35ca188f61a6a1573f0d72843e88f6037b5574f8fc35ca1880dde73da855cfc35ca18002036a1363f0d72842a78f603691573f0f335ca1880dde6a1573f0d7320a188a203785a855cfc35ca188f6036a1833f0b12844188f6036a157410fc35ca180023d80da855cfc34ca170023d80da855cc0284417002036a1574d8d72844178f6036a1573f0a82842a88f5a85e5573f0ee35ca188f6036a16f55cfc35ca188f5a85e5573f0d72841a880de1779a855cd728ca188f6036a1573f0d72844088f6036a17855cfc300a188f6037c5704f8fc35ca1880def6a1574f8fc35ca1887a037c5a855cfc35ca188f6036a19e55ced35ca18
  | 7, 21 => 0x8f6036a1573f0d7304a180023d80da860cfc2844e780da8609573f0e935ca188f6036a19e55cfc2f0a188f60374da855cd728ca188f6036a18f3a4d72d4a188f6036a183484fc2c4a188f633679573f0d728ca1880dd3749a855cfc35ca1880da855d09420fc35ca188ce036a18255cfc35ca188f6036a19e5a8fc35ca188f633679573f0d7348a188f6036a1573f0d72e09580023d80da855cd72843c70023d8cd9e55cfc2844478f6036a1574e0fc2d4a180023a80da855cfc35ca178f6036a1573f0d72843888f6037c53e3f0d7320a18002037a5a855cfc35ca178f63380da855d3828ca188f6036a1573f0d72843788f6036a1573f0d72844b80023580da855cfc35ca178f625785a855cfc35ca188f6036a1573f0d732ca180023d6795754cfc35ca1780da855d363f0d72842a8
  | 8, 0 => 0x8f6036a1573f0ee35ca10aa4008f60355cfc3a4d72841a80023d6a1573f0d72844402e23d80da855cfc35ca32842a90023d80da860d573f0b128623d80da855cfc35ca10a81a90023d80da8678fc35ca10aa23d886036a1573f0d72e0a198f6036a1573f0d72e0a102e4008f62b6a1573f0d72840b88f6036a1574a0fc35cb82864008f5a855cfc35cc82840b80023d80da855cfc35ca10fa0000023d869a855cfc320a170023d80da855cfc284440aa0000023d80de155cee35ca178f603725a8679573f0d72864008f6036a15735ca11043b80023d80da86795735ca110623d886036a1a255cfc35ca198f63380da855d3e3f0d72864008f63380d573f0d72841a80023d80da855d473f0d72860008f6036a0fc3b8d72842a80023d80da83f0d728ca10aa23d86a036a1573f0d7284419000008f6036a1833f0b1285c008f6036a0fc35ca10a81a80023d80de16a1573f0a11120008f6036a157538fc35ca180023d80da83f0d72842a09e0008f6036a1573f0d7334a18
  | 8, 1 => 0x8f6033f0d72842a069c008f60355d023f0d72841a88f6036a1574e0fc35ca106a4008f6036a1573f0d72840180023d6a1573f0d935ca102e23d80da8679573f0d72842a9000008f6036a18f3a4d7285c008f60880da855cfc35ca188f603725a855d3e3f0d728663d80da855cfc35cb12b8a190023d80da855cfc35ca10a60000023d80da855cfc300a170023d80dc955cfc35ca106a000002036a1574d8fc35ca178f6036a1575213e3f0d72864008f6036a1574f8d72844180023d80d57520fc35ca106a0008f60355d3e3f0d72e0a18000008f60355cd728441069e3d8ce036a18355cfc35ca198f6036a1573f0d72844106a4008ae2880da855cfc35ca188f6036a1573f0d72e0b12864008f61880da855cfc35ca188f6036a1573f0f335cb82864008f603791a855cfc35ca188f603785a8679573f0d728663d80da85d9573f0d72e0a19000008a2036a1573f0d7285c008f63380d9e55cfc35ca180023d80da855cfc2844410623d80da855d3e3f0e935ca19
  | 8, 2 => 0x8f6037c5a855cfc35cb82864008f62180da83f0d72842a80023d80da860cfc35ca10aa23d80da862d57520fc35ca190023d82a036a1573f0d728623d80da863d573f0d72e0a190023d80da855cfc35ca107623d80da855d3e3f0d72842a90023d80d573f0d72842a06a23d88603725a855cfc35ca198f6036a1573f0e935cb128663d80dc96a1573f0d72840b90023d886036a15735ca110623d80da860d57520fc35ca190023d80da855cd72844102e0008f6036a18355cd72844188f6036a19e55d383f0d72864008f6036a18f55ce935ca180023d80dc46a1573f0d72860000023d895a855cfc35ca178f603785a855d3e3f0d72864008f5a855cfc35ca102c0780023d80de155cfc35ca106a23d80da855cfc3a4d72840b98f6036a18355cfc3a4d728663d80da8679573f0d72844190023d80d573f0d72841a06623d80dd36a19e55cfc35ca198f63380da855cfc35cb12864008f6036a1573f0b828ca180023d80da84f8fc35ca10aa23d8ce036a1573f0f335ca19
  | 8, 3 => 0x23d80da855d233f0d72860000023d80da855d3828ca178f6036a18355cfc35ca11064008f621869a855cfc35ca180023d8ae036a1573f0a11120008f6036a1573f0c82844480023d80e006a1573f0d72860008f603785574f8fc35ca188f6036a17055d3e3f0d728663d80de16a1573f0d72c4a190023d80da855cfc35cd22860008f6036a1093f0d72842a88f62180da855cfc35ca10aa4008f60355cfc35ca10681388f6036a1574f9383f0d72864008f60355d383f0d72841a80023d80da83f0d72c4a10aa0008f6036a1573f0d72843480023d80dc16a1573f0d728623d8ce036a18f55cfc35ca198f62180de16a1573f0d728663d80de16a1573f0d72840b98f603785a860d573f0d72864008f60355cfc35ca10681688f6037b5a855d483f0d72864008f6036a1573f0d72841c88f6036a1574f8fc35ca110663d80da855d483f0d72c4a190023d80da85fd573f0d72860008f6036a15735cb12844180023d80d573f0d72844106a23d80dc96a1573f0f335ca19
  | 8, 4 => 0x23d6a1573f0d72841a02e0008f6037c5a83f0d72842a88f603785a863d573f0d72864000023d80dc155cfc35ca178f62b80da8679573f0d72864000023d6a1573f0a11100b70023d80ded55d483f0d72860008f6036a18f3f0d72842a80023d80da855cfc35ca10ee23d80df16a157520fc35ca198f60371da855cfc35cc82864008f6037c5a855cd72844188f6036a1573f0d72c4a11064000021e80da855cfc35ca178f62180da855d383f0d72864008f6036a1573f0d72840f80000080da8609573f0d7285e3d80da855cfc3b8d72844498f6037c5a855cfc35cc428663d80da855d093f0d72842a90023d7c5e46a1573f0d728623d80da855cfc35ca11101a98f603725a863d573f0d728663d80da863d57520fc35ca190023d80da863d5735ca110623d8ae036a1573f0ee35ca198f62b80da855cfc35ca32864008f6036a0fc35ca10a82688f6036a1573f0d7320a328663d80df16a1573f0e935ca198f62b80da855cfc35ca106a63d80da855cfc35cb12842a9
  | 8, 5 => 0x8f6036a18f55cfc35cb52864008f6036a1574bcfc35ca188f6036a18f55d383f0d72864008f603715a855cfc35ca180023d80da85b9573f0d72860008f603569573f0d72841a88f6036a1573f0e935cb828663d8ce036a1573f0f935ca198f6037c5a855cfc35ca110663d80da863d8455cfc35ca190023d80da855cfc35ca103223d80da855d3e3f0d7284449000008f62b6a1483f0d7285e3d8ae036a1a455cfc35ca198f6036a1574f8fc35cc82864008f62b80d573f0d72841a80023d80d573f0d7320a106a0008f5a8679573f0d72840b88f63380da855cfc35cb82864008f6336a1573f0d7320a188f6036a1573f0d72c4a22864008f603771a855cfc35ca180023d80da855cfc35ca11220008f62b80da855cfc35c9580023d80da855cd7284410ea0008f63380df155cfc35ca180023d6a1573f0ee35ca102e23d8ae036a1573f0f735ca190023d80da8631573f0d72860008f5a855cfc35ca32840b88f6036a19e55cfc35ca11124000023d80da855cfc35c957
  | 8, 6 => 0x23d80da855cfc28ca11120008f5a855cfc3ccd72840b80023d80da855cfc2844406a0000023d80d6e55cfc35ca178f603725a855cfc3a4d728663d80da855cfc35cb82842a90023d6a18355cfc35ca102e0008f63380da83f0d72842a80023d80da855cfc35ca101a0008f6036a157424fc35ca188f62b80da855cfc35cb128663d886036a1573f0d7334a19000008f6036a1573f0d71adc000023d80da455cfc35ca170023d8ce036a15735ca110623d8ae036a1573f0f335ca190023d80ded6a1573f0d728623d886036a1573f0d72844490023d80da83f0d72e0a10aa0008f6036a1573f0d72844e8000008f603771573f0d7285c008f6036a18b55cfc35ca180023d82a036a1573f0a111223d886036a1573f0d7320a198f63380da855cfc3a4d72864008f6036a1574f4fc35ca180023d86a036a1573f0c82860000023d55cfc35ca10680b70023d80da855cd72e0a11060008f62b6a157520fc35ca188f6037c5a855d383f0d728663d80da855d213f0d72c4a19
  | 8, 7 => 0x8f6036b5a855cfc35ca10aa4008f62180da855cd728ca180023d8ce03785573f0d72860008f5a863d573f0d72840b88f603725a855cfc35ca10aa4008f6036a15735ca11042a80023d80da855cfc35ca10ea23d8ce036a1574e0fc35ca198f6037c5a855cfc35ca111263d80da8679573f0d728ca190023d80da83f0dc35ca10aa0008f6036a157434fc35ca188f6036a1573f0e935ca10aa63d80de16a157520fc35ca190023d86a0355cfc35ca106a0008f6036b5a83f0d72842a88f6037c5a855cfc35cc828663d80da863d573f0d72844498f63380da855cfc35ca11064008f6036a19e55cfc2844480023d80dc96a0fc35ca10aa0008f63980da855cfc35ca18000008f6036a0d7284410a9c000023d80da855ced35ca178f6036a1573f0d728ca106a63d8ce036a1573f0d72842a98f603725a855d483f0d72864008f603725a855cd72844180023d80da83f0e935ca10aa0008f5a855cfc35cb12840b80023d80da855cfc3b8a111223d80da855cfc35cb8284419
  | 8, 8 => 0x8f6036a1573f0d72c4a328663d80da855cfc35cb12841a90023d6a19e55d483f0d728623d80da855d383f0d72842a90023d80da8571573f0d72860008f6036a1573f0b1284448000008f6036a16a3f0d7285e3d80da855cfc3b8d72840b98f6036a18355cfc3b8d728640080de1779a855cfc35ca180023d886036a1573f0cd28623d80da855cfc35ca10680b98f6036a18355cfc35ca106a63d80da855cfc35ca11042a98f6036a1573f0d7320b828663d80dc66a19e55cfc35ca190023d80da855cfc35cae2860008f5ab6a1573f0d72840b80023d80da855cfc35ca10260008f6037b1a855cfc35ca180023d80da84e0fc35ca10aa23d86a036a1573f0f335ca190023d80da8689573f0d72860008f6036a0fc35ca10a82480023d80da855d3835ca11060008f6036a0fc35ca11042a88f6036a1574f8fc35ca328663d80dc46a1573f0d72c4a198f6036a1573f0dc35ca10aa4008f6036a1574f8fc2844480023d80dab6a1573f0d728623d8ce036a15754cfc35ca19
  | 8, 9 => 0x8f6036a1573f0d7284440aa63d80de16a15751cfc35ca190023d80dd36a1573f0d72860008f6036a15735ca11043e88f6036a19e63d573f0d728663d8ae03785a855cfc35ca190023d80da83f0d7284440aa0008f6036a157434fc2844488f6036a1574f8fc3ccd72864008f603735a855cfc35ca188f6036a18f55cfc35ca106a4008f6036a15735ca11104180023d80da855d023f0d728623d80da855d3e3f0d72840b90023d8860355cfc35ca106a0008f62180da855cf335ca188f62b80da855d483f0d72864008f6036a18f55cfc2844488f6036a1573f0e935ca111263d80da8679573f0d72c4a190023d80da855cfc35cc42860000023d8cd9e55cfc35ca170023d80da855d1b3f0d728623d86a037c5a855cfc35ca190023d8ae036a1483f0d72860008f6036a16a55cfc35ca180023d8f2036a1573f0d728623d8ce036a1573f0d72844490023d80da8561573f0d728623d80da86798355cfc35ca190023d80d574f8fc35ca106a23d80da855cfc3b8d72c4a19
  | 8, 10 => 0x8f6036a19e55cfc3a4d72864000023d80da83f0a11102a7000008f6036a15728444105e3d8ce036a19e55cfc35ca190023d80da855cfc3a4a111223d80da863d573f0d72c4a198f6037b1a8679573f0d72864008f6036a157484fc35ca188f63380da855cfc35ca32864008f6036a15c55cfc2844488f63380da855cfc35cd22864008f63380da855cfc2844480023d80da855d533f0d72860008f6036a18355cfc28ca180023d80da863d833f0d728623d80da855cfc35cb12844e90023d80da855cfc35cb528623d80da855cfc35ca11104190023d80da855cfc35cb62860008f6036a18455cfc35ca180023d80da855cfc35ca105a0008f6036a1573f0d7284248
  | 9, 0 => 0x8f6036a1573f0d72844488f6036a1574e0fc35ca188f6036a1573f0d72844188f6036a1573f0d72842a80023d80da83f0d72842a70023d80da855cd72844178f6036a1573f0e935ca188f63380da855cfc35ca188f6036a1573f0d72e0a188f6037c5a855cfc35ca188f6036a18f55cfc35ca188f6036a1573f0d72c4a188f62180da855cfc35ca188f6036a18355cfc35ca188f6036a1574f8fc35ca188f6036a19e55cfc35ca188f6036a1573f0ee35ca188f6036a1573f0d728ca188f6036a1573f0d72841a80023d80da855cfc2844478f61a80da855cfc35ca180023d6a1573f0d72840b7
  | 10, 0 => 0x23d80da855cfc35ca17
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xae94e0d68aa143fd666683994f788ecd36dfbf162d847ee5
  | 4, 0 => 0xa2b0836ba1bb0bb79642780895ed413b8d47efb48b0d2592867f110d78e1dcb3787677ce762389976c8a14b968522d6a67f29de46732f12563a4808763324d2d5f45549e5d9027b55d72c7bb567b78a15405e38f5387b39b4f191e904e85ca954c4046e34a8eb0db497ff4f64722270e4712713f4681a6be3fabfd8e3f6cc7453ec195cf3d0350363a04b3a137553d2033a81005323789152f8fa0742f86b4d72e8b02cf2cc2f8c428bd986d286e2ad628487195251e1ea321d867eb21d2a5611ba2c74d1a620556177f351f152d55fe1308e4b211a19ae30cccc4bf0c8b08720b5855570a66d6e1080de5690731c77b058daccd05892d9504553446020d2bc1
  | 4, 1 => 0xef5b4fe3eef25b62dc61387fd9580ea7d14d8e47cf3e6c4ecddd7550ca719a96c5d2cceabff38d8bb182896eb123cb77affeb59faf410dcdaeb784f4aeb6709bae9a254caddedeebab67dc41a7cdd144
  | 5, 0 => 0x18d0ec7517b926391784a9c61737548b161ab4711604be8615fedfac14e835fb14ce43af14a6e949146b709d145d593213f489f613d3193113997f8813174ab312a54d450fff2c9d0fd8a5950fbcb17b0faa060b0eeb57a30e58ae670df6bb450dec04760db7e55f0dad71f90d7854c80d6d83d50d58078f0d06c74d0c8cbbfd0a86a24e0a6301f70a52ca750a13e6b4090572b90904d00c08e6816e084a8c260838dda007ea5b3007d7f31807a96bd4078b5e4c06f46ef906f355df06a7956d0697dfed066a0d9a063693ce05b0230605abd1b3053e235704fc43f804cd482204b03c3d0445707302e58c5e0250e3dd01f60a6601f3da320110e6d0000cacae
  | 5, 1 => 0x310a381c30f7915630f342e830f11d923094e0852eb996682e92588a2dc8e10a2d1df3c12c3aa4e32c0344042bb0e5a32b0954d62b0103032a69ae2e29b3df5529661bb928c2830228a97e7f28a8118b286dcf71281c09a827fed32c271eeb74269f790d266b48642646a99e25f597a025827c3f24da834924c91b6124ad8ffd247e4f66244abf4b23f2306b23a515682301e43621607ee32076c40e206c51862030c4811fe442131f3ed7831f3d2cf81f300b5a1ea85f031e0d240d1daafdd01d6a1c2e1d4795ed1c8d9b901c1591051bf842e21bebc00e1bcfe0e71bb81abb1ba4f4d21b68bad21ac5d0371aac055c1a3a23401a1e7db41968f90419267b9f
  | 5, 2 => 0x4c8a13aa4b3049be4a66d19d494e60a7494126244937badd4731b19446e358c046c8b5c046920869464f9ca2463ba76f45bd44bb45831b1f4520e0454493e6f94426129843daf47943c1269f43bf32c2435c9e0242efcb10427a443442107d3a41fd78f841ee70894193b3054158217940e5cbaa3ed619023dc4cd683d22530b3d1d52793d1a05a73cf10e2d3b6a2fb23aec5c943ae9209d3a09981439f34c94391ba24238e9400938cf3dff388f7f2b3819614137b73a39378ff290375dac7d36d435cb367c2801365fcbe4365909143626b6c3359a0d523588981434cd51b334abbc6933c21701339c2bfd3379cda332564f093252fb3831bdf487317cc232
  | 5, 3 => 0x6c362efa6bb150066a6120bd6a5b1b726a3cd6816984c3a067da31d7677d2d1f675f713466adffdc66721f9c6668ff29666055ab6644e677657bdccf6513898463c1117e63a4cd6b63979e9c634fab476332b5ba62e5eea262e5deba62dc0845625dd62861f558435eb5e8815eae1f675e37f3015e28cd1a5d411bb05cf3071c5c50569f5c4a62af5c466a235c1907d55bc9299d5b42ecde5a9e4f8f5a071daf59a36cec586d035a583c010f56d8eb48562dee93562cdf1655bd25b4559f6a3f556eb2fe5560da76544098ff53fe018b53da5ce452d08114526809f052393e835201f4f750c4c2dc50317c9b4f94c3af4f8f69714f00a9974eb87f9b4da1c401
  | 5, 4 => 0x8821b02687993af287802534877132ce8738c83a870bc1e186b5900186536e538622a03185ea797385b0397884d11ffc84ba4426833a892e831f495d82f58ce682ae06f48259cadf823c4df981300f7981210ac481156f38800051b67ff991997f9447557f5d30fc7dda6d907d10e8487cf727de7c7f88fe7c62beb47c09798b7b4996447a4ea6097916cea579053c1f789c358b7811fa0377d4155d767d5d5a75c20e0e758f87fd7547ec1475212b1374c40fdc725775ea7221e0d172068a237177beb9716af4e070a24e867041b2a06fd97ecc6fb34ab26f9a6b756f917cc86ee0b6136ecddf516eac433e6dec317a6de03a106d5348946d29d68d6cdb09f9
  | 5, 5 => 0xaf91833eaea14b27ae824b91ad569ddbad4a4c37acad8f3eab6b5a86aadf3b35aa70e4c4aa531a95aa18be5ea9cbfe17a92de516a89e30dca8636c82a80684f1a7999460a72155eca6792d99a6621b56a64848cda382c538a37e72c7a2ad43faa2913a15a2162c13a1ce4fdca1c0f939a18beb7da140296c9fdf2c429f95ddb29eee2f599dfdf5af9c4fec829c27859e9ae2c3e39a56ee8d99cbc04e9839b787978accbe977b4a5996daf81d95b5e28e95b0ac3b958844c395824083952ea093945dd59e93797b3a934a30df930c9ca79246c81f91d4f3fc8ed9a29f8e6580a88e203a438e044f468d228e468c8ea8b78b494c198b2fcaa28a5b5acb8835d303
  | 5, 6 => 0xff64ea96fc13647afa43314df8737778f82d209ff60bc7def5e65efef22cda44f02830d2ee778076eb7cad3beb19df3eea20bff5e914a95be43b6e04e3ce34fbe3295cfbe24b39ebe07df489dd767fb0dbf04f5bd683a258d492730cd32eb9abd17d23a3d170fcfecf8c1262ce231119ce1099d6cdfbb91ecdb5d030cd8d1b55cc1a63f4c80f9622c678b68cc5b00897c5016db7c288c5cdc1a981cac117da98bfe67c05bd4e21e0b7b0b909b7a5eb99b6df2f3eb55d2e79b4ed51b5b13420abb083b51cb03f96c9b019db31
  | 6, 0 => 0xb9c0f500b7ca46a0b794b0e0b0a502e0aa77d1c09e3ffae09e2696c09cbdb6b09b648bf099c79bc096693a6090daa4f090d2fea08f3845d08b2a2bb08a5530c081e82410803e20007e00bd207ca307a07998441076f610c07263f2206d729a006d4e86e068507d90682ba1d067e4c5106783d68066c264206680c7c065a8189064ba3c406300852062f362a061c40dd0596d5e504a9675e04a8b42904a41cbb040b6f820404f719037ab2c3035e352f035c70750351317c03170bc90315f89202f68af102eb45ee02dfbcff02a779d90259eaf1025501b80238090c023181ff01d9d26801704db2014d45130088193a00656fe200618c0f004134420005416d
  | 6, 1 => 0x1a2f583b1a021cf519dab1af19b8a017197ad7b11951e34519267b9f18adfd51188c64c7187ce55f185220441843293d17bd07f317832b70177f249c1705dd4116808306164be86e163d62fd1610833b15b4e99d1559b80815402766150829eb14e9d3aa14dffd4114da85fc14886c381485df6e1460c246144d251f1306730312e4aaad12af6ad612acad6912a66546124bad8211bee86611b99dc51154368511440bae113367f5111e5738111b85b410fb3b9210bf93f610a867fe1011d77310104a910f493d8d0edaac6b0e87adba0e5d54880e28cb660e273b020dfa34a90d9004660d727ea10d23dcd70d1112f90ca905700c6e11430bbf92c40ba3fca5
  | 6, 2 => 0x2ac75eb02a551f1e2a510e302a1d8aa029f75ee429a93cc9299bb6c2298a4b3229276f96292539c828fe519228ea2e7728bcc2a42826e6d9281b62fd280d720b27ed344f27d773aa27baf69d279f6c5c2758238b26f27c9f26cd9f0a267cd598264a5ba826273a9926173a1525bdd659252f051d250d384f24ec687724cebdd223758f03233e5f4a23059fa022fc4a33227c0da42271232421707b99214561552131d086208df4b32072ead9203be8801f7fcdb31f3d2cf81f282a4f1e793f861da6a8be1d38f6751cd7737e1ca455561c9f1f031c1d135b1bef63701b3ee4491b3b25c21af6718f1ae551451a9145ec1a7c80e71a58650b1a5344571a38a3a7
  | 6, 3 => 0x3a7a11543a69abd83a57a21139f8b31039f6c0163979d35039668c9f3857f12c380fc82e377227e43732bfa8371c19de36bfb638369eb327368f4fbf363199f235e4a17735c052ef3570be59352821e134ea59f334d21b6d34ccf71934bec119344510a3339c02063395d46433187f6b330b2e5232ac420932a94e65327d8fa73259cd4e321af3da31ffafc331418d5d3107312630870c43307d0df1301d1ecf2ffe5a362ff825a02fd9521d2f51df4a2f3c5c7f2f1c35872ef4f7b92ee9b9092ec3267b2de487932d98d7582d5903c72d508e1e2d2da3fc2cfb61512cdc39922cc4b5c62c77bd4b2c502e222bd829bf2b8900e82b386c362b1f3e6b2b13a100
  | 6, 4 => 0x4b9057844b18c8904ac06f234a34b5a04a1cc7a64a01348d49e121e049aff44b4844abdb48064d6047a92166471cf88a470766e34702906c4663cef3458578844500fbf244f59715447350604419ad5b43a4406c4385731f431510df42ffe74442a0e7cd4293ab4c424f0b0941c4d55840d41497405aa21e4055c9464049eefe40306ee93fef05b93fe3f0473f7b567b3f295a8d3f006cb13ed0cac43e6bc62d3e49d3b83df607c43dd4f46a3dd400b33d889e0b3d6f78473d63219d3d4277d13d02b8903cbdb7dd3cabc7813c9beae63c64cdf83c4bd89e3bfd69593bdbc47d3bd8d0be3b7a15e63b40fd343b2018cf3afdb8d13afd91cb3abf2f3a3abbb26c
  | 6, 5 => 0x600499c45fba6ce75f88daaf5f680edb5f5cb36e5f4264265f38d9655f2485865e0303f85dc5eb825d7215205d3012be5cb345285c4a62af5b8218255b419f7b5b03e6ee5af80e4c5ac2270c5ab6510b5a6974a1598b486658722b6957e858dc56b50f11565a1ec355aea508556e3f6c5560da76551183e154ea2be654b5d0ba54a442f853479bb95308aa6052c5b3f6526e2e2a52650cb551eba66f51ba94ea515542e050b717a550980403508f6f86505e816f504c9189502b060f50241dda4f84a3c14ef1aed04ecf52ed4e7e546c4dbbd4974cf679ba4cc40d9f4caf9d2a4c8112fb4c35d5754c0dbd544c03e0d94befe07f4bc5fd374bbb13484b9557b0
  | 6, 6 => 0x72d1bf5a72845c89725413e77218c04d7208520671ef146371bd7eef719ad2557154e967703c38ed70031c236f697ad86f616ccd6f26af646f0727b16d8aaf756d7295b56c5e6d366b684ed86b5d0c316abca7c36a940d636a88d6186a62fe196a5d82db6a17cfc36a0d33a969b6ec056939acb3691479c368dd117568dcf924688c00c467c5bb9667a012cb679df577677d9702677089d6674f2322673c4b4f67195c5866cb964f667b955865ff3c4c65f01780657993c66464f278644762bf63e95251633c9c676314756262e3616b62dec22362bc026262a933f5624cfddc6237b7bb61c8713a613bf17d61261b1b609000a9604078416029a4756011e5bb
  | 6, 7 => 0x8915b9c08911ef15878e9be9876d4e32871800548665d785860fb61185ea532285e0c6fe84fca87784ebcbe6846d1f0b845f2adc843df8da83c7f23783bf191a833a892e8327eda9830556ad82e2306a8249821e82368d518136d3ab80f932c88070c3ea806a539d802bd37180188ef17fbbd9467f98f80e7e55f02e7d36ba9d7cb540337c6b13567c1a77997b1b2f407a53556d7a31620679ff5cee79b5b1cd799a3b2b795f5ddd7959ae5a79342fbe79177a1978f8279c78bebc307808108b77c0349277b3d19877217f5c763beed575813eb575786afd74e90c0274afb72173d01b0e73b161e9739d9c9d737a8d4a7359093972f3c03172e1c17f72df4047
  | 6, 8 => 0xa1ed45bea19a7824a16e553c9fc970109fbf5f3d9ebd48649ea6eec99e5364169dedeb209d8f55479cf3314e9ca463569c7ad7189bf9945a9bbcb6779b80c3009b59e3659b1c121d9b1408729b0f1def9a4e05d29a0c44b699d31c9198dd7e8198ac92839826741a9807eec5978ee0f9975052e496d626539659c38894baa6cd93c688a893c3dcf593aebf5d92ef6de89293db3791e907a091413d3d9102597c90f461a59009afa88fdc36b88fd998ab8fa0e31e8f2750688ec665e08e9614538e79d1148e2c71ce8d1e78f38d0a44cf8cecdf5c8bbbbaea8bb1e72d8ba3ad518b494c198aaef2938a17012489f6336e89699eac893f56a5893281be8931148b
  | 6, 9 => 0xc4fb889cc275f269c20fa22dc0fdf8bec0dab3c0c0590ca0bf5733f2bf07d409beb66265be9dea01be883434bde90e92bcbc26e9bc723ef0bb6bf1d2ba49bf0db953c5d8b90bebb2b8dc6f54b8874f32b86b34fab783534db6b33a7fb667ceedb4e1edf2b4daf8ebb4c275d8b47a0c12b3dfcab0b2d8c5aeb2be9815b1062044afb0f5caaf76e7bbaf3afb0daf0c1e31af00a2e8ae9ea842ae95f952ae488a8eae384da8adf1e3acace77ed6ac3ccbceac2b1e0dab770c4faafc99b9aae72bc0aaa948b3aa5dbe8ca9ae0382a9a2bc6ea947d226a91e769ea90adf4aa7e4b458a77805eba75ac44ea4d3e2e7a3e1d409a2b0ba19a2a68d83a24ca560a1f07cff
  | 6, 10 => 0xffef6fd6ff62552ffee20615fe538be0f9c7841af81fae60f7dd3330f2a69bcaf0733668f0276016f01c4613efb5cd07ec8f255cec596d5debd8c1dbeab47235e9ffcad9e83461c0e81ed6a3e80eb314e71548f7e6fc4793e5febebfe4f73ab0e43cd0a7e33ec967df5670f8df17342dddb5f701dc8183cddb2f0bc7d960def7d86a8c57d67ddc39d5a96637d56ca706d433f9bcd3878de2d34a7b1ed23597f9d23171c1d1db4863d16534a0d0492de7d03cd36fd0262da5cf34ac23ce1e8f67cdd1cb88cd7be9e8cd0bed8bcc730dd5cab77d97c8fef002c8859520c8469441c7698391c5ddfefbc5c1472ec53a8224
  | 7, 0 => 0xd1c33200cbee1000ca3680f0c3027090c1b20500c0eebf60bb679620b902c000b69be750b632e4e0b60dc700b59b28b0afa51d40ad48c120aa875eb0a85081d0a08dd9609f6ab5f09df96f909dbd7fc09aca3cc097a5a2c09560288094a89270926d30c090e538808c7d49308b653e907d9eea907bc5de6071491a9070f36df067323c60540c17e04b245a504a550390474e106044a874c0430ad2204077d430405553003e927ee03cedbbb03c8270d03b41e7b039c5ba70392065e03170bc902f151c702e9524302dfbcff02bad8520293f713024ee05601e080c801ca7aff017d15bd0177369b010db1e500bb700000acd9d100ab8968009e4360006ef3d0
  | 7, 1 => 0x1aaac7631a3f489319d6158a19ce5d1f19a76059197a614918c9d48c18ad9e4818a583a01869479e18546a51184b61841808da5c17d729ca179404e3175ce7f5173131d116c8d26c16370bcc154242481500ec7f14fc798b14f34f9c14dada5c14d6a2a114cdc09c1473b146143c75ff13af38c81348164312d4749c12b4068f12b207cd1294fbe91251337d123f9757121da3001208976911bacfee1166aecc1153d7dd11506759114b7aeb1149342b112fbce410eb3fe410b15a63108ff25c1079e6781053bfdf104b78ca101061c20fdf60620fd0a1630f95ad360f6caa4f0f0da6cb0ef542060ea0e7010e1bd4710dcb21590db76b780d85dfb30d31da11
  | 7, 2 => 0x29f676dd29cf1b9929b8b443294c254d293ed608293497db29187d7628fc424628e5724c28c5cb9d283ef9cb2815015728130fe4274e116126f7149426e51954268db71326588492265030c8263b7d212623e626260068fa2567e281253981c424c8532d2493d9312491363f24476710242af49b23ef806b23e1f5b3233c44a223084e8822a3bbcf2274efc3225d6d8421c61a2921c14e7d21bfb98721bbf25c217b8c6c216f4bd120e9bdc020a95d03202ba874200fa4e11f5d64501f412b741ee055871e99648f1e74a8ee1e4e94591dfdda1a1df2f9b81db209d01d86e4891d29b8e81d19fa711c13630f1ba74ff01b1362771ae52c4f1adb4d421ad14902
  | 7, 3 => 0x3a48b0e63a48a70a39f707d439d7fc763914cc87390ad1c63908fcbd38e3540138cf5dbe3846f15f37fc0b4137a0ef24377515f7372bc7623719b68d36bc3a2936983e863685c0b4367f938a3600a2b635c99c8c35b16c22354e991034208508340a661633ea0b9333d8520733a91bf83399827b33848e7833425447330cedb93196582f30ee40ad30d7084c30be2d5530809fba30570fee3036234c3003d5852fde53ce2f87d3422ef267022e5491ef2e17141d2e142d542dd665f62dc38e182dc2ffaf2db23ac82d8c863a2d742d402d429ead2cfff1782cb101c02c79d1ff2c06c3f12b7aba422b34244c2ae292902a7fbf7e29fc7cac29f9378229f6964b
  | 7, 4 => 0x4d8758834d818a6e4d28d0804d1b339d4ce5d4674cd7903e4c1132994c04ebda4bf8eaba4baaa2144b1bbe4d4b0548cb4af2643a4ae6cb974ad59c3c4ab6778c4a940bd149efe91c48bd04fe48b098f9484c48e84830773a47df4184475403594732009046a72bb74643b87244f6175b44f5e4c544ed915144c34ea544a7c37244870f9044865bc9441b2eb043fae52a43c8f13d43aa0fef437a1234434cc476432fff5e4316a1ac4306235742dda6c3415b7dc4411da3b740db5065406e50713fd24b983fd0c1133fa11a0a3f6197133f006cb13e4ab5693ddfa2aa3daa9fd33da14df23d5d7d3c3d204f033d1d4c2d3ca16f433c92bcf53b19779d3ae4f978
  | 7, 5 => 0x61971343618309046173e09b613cc3ad612c7bb7605427e35fa4f2c15f10e49f5efa57415e6e97455d9e8d1f5d91c2e05d6cb9085d1a3b715cd884355cbfd4ba5cbbbd325cbaca575ca9eb345c8b00ba5c5f38065c5685775c38c5495c2786c25c0c4dd55bda49ce5bd4891f5bb82f335ba24cc85b8be2f559f6695d5856a10c5821058b58153cb957ec974e5799358c56e76e5155c39d8d558ed6765585f471558034505500a5c35465838f543b4710541720885372b635535fdd16528f808e528295055224be66520720e851e27f6f51dc7e5551368d99510979bc50ea0b144fe7cd654fc2ab234f8494114f7b2c4f4e8f13034e17ddaf4dff654b4da0fdec
  | 7, 6 => 0x7676c4417645b8e776095d7275a8b81d7586e76a75603a0974e5882e74c26e4874a18ba1748161a2747c8f64747c855a73385ac1732e05e472c7aa7c72aae564727b95867185155271618cf771536bb0708f5a07704cff857015e2976f014b376ef211d36e67f9166e3e1b486db4247d6d975c826d6e61c36d6b64216d53cc096d28bf6b6d014d2c6cc1fd3a6c6e429e6c6bb35b6b9f40ee6b703ed36b3590346b0a48ea6abcb1766a9d8cb569fb7d2969246afc691bb01167dd1ac667cc07a166d9f070664cc9ca6641ea08663c11556567460b64fd56356458719a6400293363eeece463b1d08762ed711e62e6c07c62abf6686279825261db621961979833
  | 7, 7 => 0x8d8532d58d3d7b4d8cc3f5558c21acef8c00c5668b1141188a94ea258a56ebe48928ff648922ea248911ef1588f1a7ad8859403b87fc967e878129aa877637d9873eae7a87212a6e86a79cfe867ba6d0865be3a185e46d0f85a162b08586ec2f8517384984dfc9f184d4621e84cd49d284abb93a8420cebb83fda6288397dd88835fb1ce82c0940181392cc88078d00a800dadea7fdcdc267fd7208a7faba1007f92af497f6a5e357eae24067e8fa0e17d6a9eca7d3d78847d2bd44e7cc1d71e7ca608167c83a8c77bdb27a47bb5b45e7b1e417f7b06d10b7af2846f7a61b19d79e99e0b799d6f77799c06be79871f1c79638ac878a006f077d074d87759e2dc
  | 7, 8 => 0xa920d7c6a90956eda8932357a78ccd45a6a74b96a6692677a62ad4eda52d004da47b9945a469a535a4178587a413377da3bcb555a32c78aca2fc5deda2d25f96a293593ba248dc36a2189ecca12063b0a10c364ba0791c28a078ffeb9f774d219f7352bd9f33b1ae9e00252d9d38a4c79c6669719bd9b4889b146ec39ab73be99aa8f61c9a75cc619a71d92e9a2bd8829a29d45799815f7b98a4e4f1983791d097ee3ae2965a489494d72fba94cc92f994354551939b2adf931a7bf792a6072f921003c591e7480391a1225890e9897290d9b65d90d19c549092b3a090147b4f8f77aa1f8f73a5b98f332cc48ec3d0798ebf825c8e2e53158db5072a8da7c750
  | 7, 9 => 0xcc19c916cbc60c31cb4b1970caef27c8c965f962c8b51449c87a0f69c8231b70c6b3e8b5c62e748cc599071fc4b0a265c414be2fc3053673c2d219c7c283453dc27ecfe5c1cc07a8c1c9ddcbc121153ac0bcda65c0aa819cc07ee729bf59a0eabecd91b6be8e6a7dbda0da81bcdecef7bc5dc98dbc3387a5bbf058f8ba96d5fdba2c8d7fba2074f1ba0a539cb98b773cb8f068a8b886b512b7e03127b76247ecb7352b48b6055374b4b48984b3768a53b2dfd5abb2283edbb18bffbab140f2d6b1197f9fb0655029b03c3777af7d6722af6936f7aeb34c5aae9ea842ae50bccaae315fb6ad2a8c69acca5861acb075e2aca93c3baca5eaeaaa6935c1a98970f8
  | 7, 10 => 0xfe882aaefe84e19ffc136b6cfbbfe880fabe877bf80a7535f7897856f6f9836ff34acd9bf3483accf32c2c32f29e17b1f25c3bb2f244dcb5f23ac550f232379df08308f7ef810950ef703caaed2a42d4ed2766ccecf84eb2ec42f882eacc0840ea23e386ea1acd6fe9cd24a8e81ed6a3e74179b6e705358de702029de6c9e1f3e5aca22ae42d6859e27e0cebe27c8872e15b47f3e0b1622de0104df7de5a5d52dd93fe48dc4f9116dc455de5daf6d2fada7a43dada2073abd8de9e1cd75b95afd679b1c3d64294d5d63d0210d49351e5d3eab39dd3474a79d0848229cfdf2ec1cf992687cdbd9ad1cdbd5955cc6433dacc1f3327
  | 8, 0 => 0x1986c9dc18d5444418a750cd1814e4f417d9827216091848158ab62a15777e8b14b9c6cf1462bca9145468ef1452a05d14504219141b836f1419cbc613e3525113b0471013936c0b1379cd9b137204e111d01b4311ac073d11a2a764107e852410409b260f3e57700ef2c3240e73140f0e6aa2b70e4076d70db4c1470d3be56b0cffca580cd260b50cc041780c5fb4c20bd00dad0bb3c2ec0b172fa80a643ae40a08a0430978f919092fa0fc09162607087a92bd085e1272079868f00793278c05e0a7e505bdf183050a3367049e3ca70454a63103eb217b032b33c2020de1b8016dcc220158bbbb00de250d00c1da4c008213cc007a2d7a0073147800130228
  | 8, 1 => 0x3b15cef03a5fe96c3a1bee3938e7ba8e37b3d72f3751041d372c3fc83690d19e352e2a5c34a00cf7349c76be347c53183477f59b338d783631d5c513316c405d30c4797b30bbfefc2ee6632b2eb09cc82d61a0772d0605d62ce940be2ce5cc8a2bf899752bc7e4bb2afe8f892aedf6af2ac965be2ab77d3a2a950ad32a2be57a299086d829860cfb290dad42271ff69f26090c95252a7312251bebd524e237322478b27c244f85382410105423f3ea97237910ba23372a76231d76192300b10122fca629207c9eca2017e1021e0b2c4c1dcbe20e1d7e0a4a1d625d581c7609331c59441b1c25709f1bbb5a841b8328391b28d11a1a73de0c19f04e9219c6c4dc
  | 8, 2 => 0x5e97f68d5dfa4c645c31bbaa5b9baf7d5b99bfbe5a583a115a53c1d359d5f68759c099e658b6f05458b5df255844edd055b0186455555508549ad25f549420bb54314da95358d4d1516c8299507a085d4d5ee8f14d1e16e64c98e63c4c7405ab4c58b0ad4bdba01e4a4f86e149fa797b49b3d4d649af714b496bcee64932a12549037f7548b258ef4827d8a547ab52bb4624868744e8257944bd8905444c45294396e01d42dbd62342d1e15342a55cae41d2ba7241a7ca55416b837c415575114093c6ec406280f63ff3b1183f6e3bb83f3bf0d53f16798a3f15bd663e75c25d3e3f48e83d1b38973c7b23013c34df3a3c184fef3bfdefc83bcf312b3bb6621b
  | 8, 3 => 0x8e8c43ab8dae9ed48d2ed7bc8c8dea528be55dee8b0ee9708a319f478873cb318706f82d865afeb9864bd7ce85544cfb84677c8a842f0dc183a7478f839a5b0b835cdcbc82a0e467819c95a78193b2e780f3754e80494b6a801d00d07efdf2e97c05a95d7b803d507b1cf2827ae6790d797593ea79061ea4788a64f778166bf177ea4f6177a41266773e5d8b745eaf4e743f0c2771fa139a714f526b708e54b06e868f186c4845716bd1d05a6ba31fb96b6574d46ad8e0126a81586f6a6fc41c699b0e9a67daac3967082afa6637286665e3067664c26bc464b99d7b643090c863d9eb89636ca9f0631ce29261c86f0560fb2eb960a201046097cf705f3bbf1d
  | 8, 4 => 0xcf7084efcf3ad4e5ce61e7fbcaa1a423c93977c0c512e76cc47e9c4fc404dde1c328bebec26c78aabee42264be71a00ebd4469d2bcf0c3dbbce2d9c6bba33fefbb60d124bac8c868b7ca3328b5b1ac12b5374793b381a6b7b2f024d0b2d2d6a2b06ee884b06ec013b0354eefaee2f3eeae50bd08adfadfd9ad4d1b5daca85e22ac08488cab5c56b6aa81dcbca9015c32a8ec3f60a740fcbaa57cd773a50e5701a4f191e9a427e2a9a3cb03baa3c24f95a3a58a7da22a26a8a1b2aec7a1a112a1a1943298a01080109ff8b91f9facf4149e0f73929982eaf0990e1f16983eef029802775197383e0895341da392e66b13913dc06e906cd1d18f9acd408f8fdc3b
  | 8, 5 => 0xfe62c681fca68050f699840ff57b8747eff21729eee6c193ecce3452ec6d350cebd223c1e79cd046e734dc04e70ad7efdcf776f5dc796054dc3e0cbad905b277d841a0ced58cdd46d2781cf6d2609a95d154f218d00ae15b
  | 9, 0 => 0xfc4a8ea8d5db65ebcf043061c8e7d80abdf5ef6ab7e8f329b1418643a85a47099ed41d53807e4b487c18378268906bd46151ff5460d99f9b51bc40eb42e3220139d9d4113939be7b388dcca5347272a928166d1d06379493
  | 10, 0 => 0xf5c1e1c3
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xfda6283bc288c5cd877132ce7825bd62
  | 5, 0 => 0x662235b76514812e640029336170fe1f6055fb19602dcee15a04d08d59960d8d59791fdd58ec04bd57d8f36e55346e3954508aa752652803525ea172519d789c5120ee62504920bc4702906c43e5284d4049eefe3fc1e6583f6e94ad3d9c62e63b40fd343b25e33639f6c0163958c2aa3870fc363581573c3566a38c327d8fa7327afd4d31f68a95315c451f2e839a2d2cf0844528a1c4e723f62ee9220a9a5321c347b621258ab61ef096921d912b361be4cd791b807d9b1acf3b6417ebe718160097f314757c7511a721bf1189e84d10da7ca00f4e2ab50d146e680c3212bc0b93644d0b1790790a8dafd9075c84c206f0c8fb062f4384057b2fef02d7e797
  | 5, 1 => 0xfb965e0ef6bd861ce125fa68d7533d00d594adabd22cbdffcfd1e8f8ce755ca5cd7aae6dcab77d97c2060812bb2591c1b2ccb695ab252d49a57547e6a30612dda04dad859e45425b9df9dcc198ec01649873874b97e0455492631b6e8c99c0c784949b038327eda981c26a667fbec9497fabe9567dcbbbb57c3815e27af9aa4b78a006f076966c2a6f78a6776e38d6ac6c73d81e6c4baf4966cb964f
  | 6, 0 => 0xacc813e0a01d40109f8df3009d575b109c590f209b6d61109aca3cc09ab419909a0b222097a5a2c09307466091bab0d08dc6ffa08bf62ad08b0dd2e088b849f087a45e9085e12720852a5e408181a6307fec41907b0fdd307aa58a10793278c0700080b06f26619069e96fd06920ca00668f8480630db7005af7106056886fc0567494b054f06650546982a051435f5050dfe3904e7fde90474e1060457693d03e1e2f903ca70d203501b760339774903110ccd02f4725402f000af02c364bd02257abb01f45b6201edacc901c574ed01bcdfb601a59d96018766e6017184ff014e49a9012e1ae701255e5d00dfdf3500de250d009c844a00995a0400835ced
  | 6, 1 => 0x1963fb9519470454190c178218d45a8617eb74cc17aa7026177c956a174bf11316fe0a3516988e79168b59e5163c86541623349a15f2dadb159e50f3158ab62a150abd1214f3c14f14ea8ea21484533f1474ea17146840dd1452a05d141b836f1414544013ddf874138a3b6d1388338f137e98e812b49ab21294fbe91294de57128e2d2712312dd811d6258a11b260fd116f90d111506759112d4c481114da0c1113f63010f731181089795e1077c398104b78ca0fd0a1630f497c540eeb1c550eb22bcd0ea0e7010e6aa2b70e1cf89d0de4572e0d9b54e70d95671b0d1264c30c1b20500c0408e40bb8a2530b9ef0bb0b48d7db0b41683e0b25b6d20adf43e2
  | 6, 2 => 0x293ed60828e5724c289f9325285afca02822907f2807716427eb520227e5588326fdaf17268db71326609fb525ecc93825e85a2f25d11d5e25175dd8250a6f5724af45e5244af430244564ee23a5b53623a57df523661b2023133a6d23024bb0229c58c6228cdf68227f6ca92218328521ca35e321b19b3d21a1cb67218e51ee217defdd2106d366207d22b52074dc791fbe0f671eff5ffb1ee9eec41e8c841d1e73965f1e4cd8301e37d6151e0b2c4c1e097bd01df6d7571deb23281dbf5f851da990a21d29b8e81d197bfe1d087f831ceb7d141ce3422f1cb6492f1b39c06b1ab254971aaac7631a93d5c21a60612019fb978219c6f99619950d8a1986e601
  | 6, 3 => 0x3c6ea0fb3bece8c83bc894ff3b8fcd823b7a31e53aed43413ad646453a7f202a3a5fe96c3a59df043a48070a39ec3b1939b2c76f38eea685388e3f7f384127cb37261f7a36b3ed40351d96893519320b34e76e6134448cf73442e970341b74c433e457d633d852073382896a334da40d334ce54032f1d9e1329d7005326c5ac131c3a4b531b132bc310f101c30b0b614309bdcc5303e3b5b30170d812fea993d2fdc72152fb1204a2f82bf212ed6de372e76aed22e33771e2e16433a2df2a2642d98fa502d12fffa2c99489f2c35c8ff2bc0ebc22b82c1d22ae292902ac718a12a9f743a2a7fbf7e2a59fd3d2a3106a12a01b27e299c5fa02971d186294eda2e
  | 6, 4 => 0x4d28d0804cd7903e4c92a4724c7333964c2e84e94c25a8324c1c34134b3fc2064b20f96d4b03b4b14a74c1e14a5e292a4a0c2bf249e13ebb49be38744932a12548fa4e3148eabbd748e02c8648bf4666489a38ff487fec7647bbed3747ab52bb4768df5146c5f033469450f94647b4064633b5364612a3d0458e850f452c19dd45297b7a44e8a8b644afa813448d8f6043b4eb36434e916d433acf924316a1ac42f34b3f42c890d2424e36b942257f0e421ce6a841fecde441d4ae9641a7ca554191305b418697d240b4304d40a1554a4093c6ec405d69713f489c8c3ef511163e8614403e689e753dbc70c23da931b73d8d9dcb3cc332bb3caadff93c843a88
  | 6, 5 => 0x63a8f2066327adea62796c786269a2ac61709ebc615452ac6153ef526097eeed608430b2605c9b53602dcee15fef44715fc5760f5f215e0f5eb70e375eb3c6265e90f49f5e46ce055e1dcda45e0491485dc387c95d6e840d5d54b5a35d0341245cba84635ca8b2055c429fe85c14c1715bced1d45bb689f55ac9037e5a7b7a7a5a47836a59ff84f7599838c759824f4159791fdd591b30c758f6bee058c152aa586e113057b20ecd578041d157206d8956ebc49355b018645522e84154d847e454ca1bcb54c621875443fb04543b510f52c796055281f3f2527d0cd0520c1bc05110ce90505508654f6fe96f4f3c6dc54ea2f64d4e3282fe4dfc5b544dcb6f39
  | 6, 6 => 0x7947705378e0dac078cbbad4787f37257850759877d4849d777b4e3c776911367748fe0976d0a5b776b453e775f5235c7586e76a74c26e48747c855a745eaf4e73eb95857387c2867384842c736fdf46730458577239c595717c1c55717bebae71731ec07170c47e711914e770e56864708f5a076ff494a06fc3bb326f6fc4356e34fe086dd76b3d6dd1a5b46dab60ea6d4ad67b6d2113096d0890b66bfd21c76bee7d556bca75e06b99152a6b6574d46ad8e0126abdab226aa45dea691ec17f68fe2cab68fe0ec368bc06e56857c7fa67e9578867aa8c4566bcc2436666050a664cc9ca66079a3b65e306766578a20f652bfff364b65ded646b087d63cbbdfb
  | 6, 7 => 0x8f9735e88f089af48ee8533f8d2b429b8d1db64c8c69a2b78bf799dd8b699cd58b2e493b8af7d9588ae69b148aa7471c8aa1b4798a94ea258a5d5a8f896ea4138965798188c5dd4188c3fbda885c8b488849b772884876e9881e343f877637d9873e410b86fb6cf486a8125685c8322d85c12eb385052f3484d7fe2a84d7678983f02976838388ff8370550e826d0874826c618a825af9d681f91f59810b13ca807924f97fdcdc267fac41ca7f92af497f654dcd7efdf2e97e5351f27d4fe2dd7cd702a57cc1d71e7ca5c91b7c5964ac7c4070557c21c0347c1917707bf138417b7cb32f7af5fbde7af367227ac0c9cc79f7c8c279b3b30e798d30c379638ac8
  | 6, 8 => 0xbb613f30bb3374bfbb1adde9b7e2ce4cb7e03127b78af343b70902e6b5c8ccb5b5a9137cb4c78b3bb4894116b3def70db3cdaaedb381a6b7b3635b4ab2f46cf9b12a12d1b1216971b1197f9fb1178dc5aff0f8f4afeca896ae746c9daded0c9bac7484a0abcaeb8fab67abf8a9edb8cba920d7c6a90956eda813fd7ea57cd773a56a8738a53fee72a3c7950ba3754978a19600f6a0fd514f9fb965b79f35bc639df7dd639de49a589d8eb1839d1a21449ca1d9379bf4c57c9be1a42b9bcd11439a148b1f98cfc64e97a05b2f96c02b3d95d8067a94fc2ed994b426359462d74f9458d2e7942783b593e7abce936e637f9330e3af916318a690147b4f8fddb486
  | 6, 9 => 0xfef65caff9cb6b2df7772f79f6b5f10df5c1e1c3f4343a62f2bbfb8eee72d905ed4f3c82e632ed18e6111494e551e470e406ea0fe3dd999ae27e0cebe0998643dff81376dfeb3c4cdec76636dc1b4015db5b362cda5f4b94d9fc764dd7d1a625d75b95afd74611ecd6f1e82cd63332d3d4c98ac2d22bae80d2126551d20d0c24d18c405bd1152119cf08d1b5ce6875f8cc619e47cb256329caec1af4ca095660c97a1cd4c84a4186c650cd19c5d13d17c546f662c3f101b1c3b4bca8c27ecfe5c254c04bc2444f84c21455fec20654f6c1e108a3c1a5231fc150fc31c0f93c3dbf520e43bc551654bb71adce
  | 7, 0 => 0x3914cd003811410037b2e9203669189035bcd9e0349e9a80349275703413815032b33c2032af73b032323430311fc8702fb066602ec065502e0f54202dc089402d15a9002c0e9c602bbb808029f974b0289949e0283f73b027cf6d4026d50e50265d3a1025a929b02513c01024f702c023161f7021d153e02195ee202133459020fc632020c5a7801fd0fc801edacc901e7dd6a01c4b46b01b2d6af01a0c78e019c2fcb018269390171b4a40154ba2a0152d4f5011f7711010bb3f80104c48701026b2400fa8a5300f778c700f0450a00e93db500d38e6d00c4bf4d00b345ad00a45c680092989e007a2d7a004f0170003f9ea0001a517400130228000397cf
  | 7, 1 => 0x88649e60885d2af087e9092087a92bd0862c51b0849e77f08487daa0839dd5908353394081c841c07f72f9b07bf806d07892881078890ec077bc3f60763cfa2074baecf074a36db074829e90704df6006fc50bf06d1bb8e069dfb94069da78b0688667a0682591c067adbcf066f8a8f065c0091063794930630ca330618c06d061808bd05e7d45c05dee8ed05d1600005ae808905aa141a059049870579ba2c0552f6ca0543a9730536767f05366d1305117d0c0506c8be04f4586f04ec71b504d594b904c695b904a01f960478f851046dbf39046b8b99046213a9045b3910044071c2042a361f041f89930400208b03dfa7e603d842e403bcb68103a60e51
  | 7, 2 => 0xd1c67af0d1b31660d174edf0d08577a0cfd98db0cdbaf320cbe84380cb55a090ca75c270c872c600c7e17480c433e1a0c2924e70c16bb7d0befa2590be5653c0baeff2d0b9f76f80b95401d0b6a42ba0b69e5820b4c88ab0b4306c40b21ff070b1e17670b18dae40af1235c0ae251090addadf80aca2ae90aa8d89f0a9945ab0a84f76d0a84e51b0a6e90480a64c4540a51cb300a414a750a320d520a2c4c190a2b6deb0a22e84c09de831f09d2642109cd447d09ba5c6e09b1f09d09a0486d099de10009923aa5098a228109610c8a09543f00094c062a094847d209483bea0928b18f0912149808f9142408d70c9c08c0f8b908a98afc08a871ba08a68203
  | 7, 3 => 0x117d34c711484cb41140f4c4113841b6112cccfc112b046a11226cd9110cf50410f3e77c10e3bc9a10dcb8b310b5868c10a68b2b1094954b108f5785107e8524107e5ada106bd018105f47a4105231a810516a141039df411034c04f10285f1f10238590102082bc0fe65bfb0fda62450fc265a00fb7a5f30fadbc610f7c05df0f697bb30f5d74390f597fd30f5011c70f3e57700f32461b0f0e20c90f0a67c00f08d7740ef476040ecffef90eb8d5f00e846b4a0e686caf0e55ba930e3f82920e26a0940e03822b0dcd6dce0dcb321b0dc8cb180dc3304d0db81f880db8173c0da7baf50d9b85550d83ce850d6a8c160d5ef6960d5c5ad20d56e9310d37565d
  | 7, 4 => 0x16fa14e316e9554616d8446416d1b55616bf331b16b88f3c16a86202167b9ca31670cf4e1651b3761634ef641631114815fd097815d76d3b15c142a2157f91d215777e8b1574a7ef1570b34d151432b314f4ac6514ed490114c4345c14c3f2631477b06414637d3414620c1a145f7d22145468ef1452a05d1418ce2b1416c1ac14082ec213eb1ba213e964e313e77f8513baa86813b9bd3313af2a19139f742413898eb3137cd5151372cc3f1366bbf51361cb3b133d221213165e291315fa081313b65412fd313812c0d0ae128920a61283dbbc1271c3a61265f8501261a6de124fe298122ceb0d11dd088d11ac073d11aa797a118db2fb1185c307117d9d40
  | 7, 5 => 0x1be5d01c1bcb1e011b901e3e1b8da48c1b5d9b5a1b3e3a781b3d8c8e1b37c91c1b22f89a1b22cc601b18fa481affae621af64e0e1aea18f31ae42c681ae390591ad4b5c21aa9bdb01aa6428a1aa430541a8dd73e1a8dbaae1a87a70a1995c6cd19829f8b197e446c1947a3331936b38e192b6d5119234de3190f782c190da06018f1983d18cc1ab018c79bb218c3fe3f18a49b3818a46ba7189b511818984482187b6bbc1879c21918729bef1866c46f186538db1862a3c71814e4f417e053c417be069217ab32bc17a2db761789c943177c4331175eb5f41753fd6617538c74175095c1174c421917498ac617288b3217223371171d5860170cf7571700f7a2
  | 7, 6 => 0x2147ce67212c6ee421168d9e20f84db420eda15920e49d4220da6ce020ad4b1420a3efff2092f280208e2a83206aaf2f205fb82a205c60a3204b7c992048dbac20487a4a201b0d7d2017e102200a3f6520016bdf1ff7debd1fc70ef11fb7cc8b1fb40a401f9745281f8c6de51f7c6ebf1f65541a1f63ae731f5f4aa51f35eb5d1f3211f11f2e66891f2840701f11c4481f02c0cf1ef36e101eda787e1eb629a71eb4e75d1ea6e9b51e4d02301e12a8c91e0b2c4c1dd811911dd29d431db85f851da88fbb1d9bdb111d7145581d70eade1d6d7ce81d5502d71d115ff81d09052d1cf0450f1ce185ee1c58976c1c4e1a9b1c4268dd1c3033d41c1ced0a1c00901a
  | 7, 7 => 0x254846f72545ce992536382b2530ca93251bebd5250fe317250963ff25022e4b24ee248a24ec22c524e546a324e44c5424d30d2024cb115d249ea49f248e36cc24824781245b5f73243c7821243824ce241520cc23fb29a023e646a323e0bb8423be9dbb23abd4d423970a2b235bb69123583f62234b326e234866332341faaa232fabc7230eaaf623092fc42307bf3222f7f93322f3b19122e85f5c22e170a222c08d4b22bf424022b1cab422b1abea22afef8f227cffa82279a15c226d7d8d2264cc10226143fb225d68a022478b58223ca8f7222c8118222b77582215d846220ff69f21f44fe221ee2a8c21942258217d32af2162aaf6215d72e9214fd295
  | 7, 8 => 0x28e08c5a28d60eab28c009ae28b3289628a3b2cb28a15b0d28a048c8289b1e272899f57228893c1a2882ffa6287ea463287b48c82858b42728548799284791a42840915128312e53281f8559281f4cb028191d8828166d1d28102e79280a17dc27e3821e27dfa58f27d82a5a27d3105927d2c4ae27c4d6e327a1c9cb278f4a02278a9882277feb572750c8a3274e7a76274b457d2736a90d272863c62721cb32270ff1e3270ce06e2705d03b26fc540e26afb16626a4e7a9264d9ef02648cbfc2633b312262fe26b262cef1c26090c9525fc59e425f8477f25ec052325d578f925906317258d00d92585e6d3257e2bda257206d92564ec33255afdcf254c4d3e
  | 7, 9 => 0x2d8f2c692d8a3a452d82eccc2d6d59d32d68e3ff2d6550922d45d4842d2281f72d179c422cf410f22ce7ae9b2cc0a3da2c9e316c2c9d16b22c97379c2c8fe82a2c8a7e982c50f7382c4e73d52c3667592c2992f32c035dbc2be685882bd32d322bc7e4bb2bc464a22bc220c82bbec7382bb60f652b70af232b6c619c2b65001e2b5fe8d82b5640c62b1f2c552b06380c2ae6c01d2ad3f8e12ad2821f2ac965be2aa0af7a2a916ef02a8863862a64935e2a63cfbe2a5b99282a55eabb2a51b21c2a2e9bde2a23fa912a2282252a07838229db927429db2e1229d7a80929ceb12229c4a3c029c1277f29a64a152941aa55293556382932995c29306c5228f9afdf
  | 7, 10 => 0x3221189e3212656131f2a79931ea0dee31a29dca319540ff3192220f318c6f5e318b1ef5318770e73180aa8e3174dacb31695b373140354630fd9efa30c77cab30bbfefc30aeedac30a38d3930a1c5fb308b9f7730784d3b303fcc0d303940f830351bf830258b1e301a7224300fa30030056fd62ffdcc772ff8c49f2fc1e0a32fb8e6dc2f99833d2f86b09e2f6449d22f5b1e962f3534182f2416f22eff9d632efbce5d2ee6632b2ee50d122ee0ac662ed020992ebaba3a2eb8e8992eb535be2ea1b8972e6c63fe2e63a3ae2e62fab82e62d14c2e4465512e3f130a2e02babb2defea562dec35d42de9fe032de8b6342dd8b74f2dd6cdb12d9463092d8f7688
  | 7, 11 => 0x36e4691236bc3f9836b70fe636a8dcda3690d19e368d485f367bd5a136708d76362ff38e362d5bd2361509b935fd5d1135ebe1d335ea5c8235e4c03a35d7d60235c01e9b359cf1d73590079e358f67c6356e7aa235598b99354c2e66350c99a434f8637034c0801134b625d0349c76be349832b53479248b347272a9344e40c23432143b342e6c7f3428518934158cbc341048653404a3d533f2621c33d90c7d33d4db3a33d4337a339d168c338adee3336935ab3352c75533434f53333b076f33316ab7332c539b331d082732ee024532d2fa1d32cee42432bc1e1b32a15e1b329f7d79329a40b63277d780326895023257d98e324bb278323bae20323a3c3d
  | 7, 12 => 0x3c5b43d73c40272c3c38f9a83c1454e23c0965993be6f4f23bdcb6943bd5ffea3bce5c4f3bc36d1b3bc17d5c3bae3c233b9d21203b927b5e3b7c4aaf3b46df5c3b2ae3123b15cef03affc30e3ae3513d3ae14be13ad5dd0f3a9aed863a9646823a8905ab3a7d97693a66640f3a16d7b13a15047539d9d41139aad13939a3a92739939946398d9b273964f6fa395f77a439443e613939be7b3921503339120f7438dd9cc338d26c8a388dcca5386776063851c93f3847248e3846ca63382b445c37ee32fd37ebc45e37c5bd3a37b85da037a70ef837a386fc378d8464376cf19e37626377375c353237384d79372c3fc83726ca69371ff9233716f23a36f07188
  | 7, 13 => 0x41732c1e416a8fa8415575114120360c4116874f4112dc8441124111410c2d6d40fdf3f740fd1f3c40e9e11440c9bea240c42bc640b3acb9409cc176407822ef406f442a406c83d74066eb9040551eb93ff940e03feed3973f7b96ec3f4479fe3f3edb3e3f3bf0d53f2555143f1d22013ef237223ec8a8c23e96e5213e9009083e8cee533e8b6b1b3e802e623e3e103c3e3940c33e2dd91e3e220a023e1f41683e09105e3dfed6593dfb27bb3dd8c6a23dd29b503dbdac853db72de63d8cbf693d6c2af93d6994843d60ee0f3d5c11793d3f235e3d3e7ae03d0d04eb3d0bda083cfeadfd3cc4e8a73cc40c273cb73f7d3ca632f13c98cc443c71e1de3c5f43fb
  | 7, 14 => 0x46b914f546b15401468c38e34681b09c467aab8946700ec9465ee60446446628463eb32c463b6e9346141537460b0532460ac4144605622b45fc8a9e45f5332045edb74945e5097645d425d145b6382e459a310f4581a559455d840e453f3d3e45069d5f44f042e244ea296244e92edb44e8f07444e4c03c44bd89054499e0444483b6c844809b4a445601c5444ed271443496bf43e1ced543d52b7243c42a2743acd22d439d0d894396e01d4394678e43725860435d496a4344a03043016b1e43002d0442ee4d2542ee3b0a42e3220142d9e45c428228d342679ace4267051142390775422a361941fb78cd41f02ca341ea082f41ce63aa41c089864195ed12
  | 7, 15 => 0x4b38536b4b31b43e4b232b024b0d940c4b009db04adcc9e94ad9a8eb4aaf1ed44a96d7ad4a90c98d4a8fca6f4a5f126e4a4db7214a459a1e4a44f6704a1966064a0044d549f9b9a149f67af349eb745349e13ebb49c2cc3849b3d4d649aa65d44984bf59497bb45c497b066d4972170249714a49494c69b849442805493422db48fd859148f203f048ed105b48cc798848caeb5f48b93ad848b4042b48b39f37487e367b486b3353486260cd485eb4aa485e139947fbcee447eb310c47e443e447b5f4c747ab52bb47a8036447a2ca0e4797d7514784a595477cd607475cacb947516997474ea3174739482e4730abff471c73d146ec6e8d46d7323346d0bc0b
  | 7, 16 => 0x515b55fd5156c206511f940450c5ceda5082696e507a085d505ab7875054de8d504c81765021c1a94ffb8a1e4fb4f2b54fa23b074f983c944f759f684f5e36244f51cbd34ef33b8c4ee628864ebf294e4eb0d1634eae4cb64e9e10524e6f9f4d4e5293eb4e386ca34e33ffa04e19ba2f4e1471134e0baec04e02c3b34df4ceab4df42bd24df0cf7e4df09a974dd24d1e4dc417684d9cd7634d87da3a4d526c6a4d3faec24d1e16e64cfdd7984cf41fa44cb8b9b14c98e63c4c930a444c819cc34c7405ab4c73e2734c70030f4c66e74a4c42fd354bfe81104be1f7b74bd5ef2a4bc14c384bb8c0e94bb2494f4bb00a364b7ef8fc4b6e75184b3c05114b38cccc
  | 7, 17 => 0x56653935565c014755bcfe6255b195bd558e4332557f52b055636f3855179b4554e8147354d8b6d254d38bed54d3275b54c0bc3554be5dd954b467ca54b3895c54a982a8549af0bf54876a9a54866cec547fd263547833765471a31a5467f18e543737fa542e375454244a32541e7fd5541ba87a540501e054002fe953e49dac53d3ffc3538808a95386749d5378e57b53759118537308f55337b2905326bada531733ab52edb78452e6743352dd405d52dc31de52d8ea7252cc145552c344ae529814435293eaa6527e3fce525ae1b7525758435223e930521f4091521cf365520b899e51e19fcb51df15d151d2729e51bc40eb51b7e80351a9e4c2517efcf6
  | 7, 18 => 0x5b925e8d5b7faa2a5b7212c65b704a345b4339b45b392d465b162ddf5af822165adada455ad2b0715ac741955ac70a6c5ab115e25aa3f8dd5a9777725a585e865a2e80475a138f195a0cf21259d08e4e59a962f859a495c459648f335905498558fc416158f15d9058e374c758c9b11458b98b1858b5df2558a8d05a588f6a64588ea9d85876e96c5874138a587223cb586a92ab585ae0a958404187583375bd58126ab957f6798d57ddcd7357d1a23e57ca7d1557c1640457b4b5b457af2b7d57abe46557ab2853579c2efb57936027576c4fe05725804e571e8b3f5718964f570a204556f5142f56be094d56adb0c456a1f2d6568faf65568f65af567145a0
  | 7, 19 => 0x60fc7bf360e88cc760d99f9b60d7172e60c6afea60b1201b60a473b360a38f91609c40ea60937d13607109086068ee2e606602006065c2ba604f019c60450dfd6044be6e601bc03d60155a095ff5469f5fe633ab5fa668ea5f9c5ee75f8ea0105f70d72b5f3516eb5f33d6715f328ecb5f25b0875f2463485ee8150d5ee7a6795eceaff45ec255e25ea7f80e5ea0d3125e9d6a815e6133595e322ec55dfa4c645de1fef35dd26e145db824945daf0b485d7a65115d5f6dce5d4372655d26c07d5d1424495cc1f7da5ca860015c9d26665c93e2475c89c3025c6c436f5c56303f5c2f84695c01b5605bfff9e15bfd7eb85bb795ca5bae7f9c5b9baf7d5b99bfbe
  | 7, 20 => 0x66b60308669ade20667372a7665fa6526637286665e3067665c2503165b5717a65a92e6865a04a246585c91d657c0a99657a1de06556dc0e654dfa78654a80f365445a0e651d181764e6a23064c26bc46463af9c645f188d645dfdf3642b060c6425d45563f9043f63c3014363af62fd637b7199636deb84636d4a06636ca9f06352b048634b96046345a16f632f3234630f8c736303859463001c7c62f103e662ea13fc62d9978162bb6a83629fab2d6287bbc86237933c62276e4662231e9a61ffb59a61e2ff5661cfe43f61c700d661a9c79c619acfd1618349bd617c0ceb616f0a576151ff54614a4f2c613982bf613473ef6131918661295d7261051220
  | 7, 21 => 0x6ce87a7d6ce7195b6cd7f32b6cb0633a6ca99f9a6c67de376c63154d6c5c1e9c6c59726f6c4845716c44c9eb6c4356656c3995ac6c233abe6bbcbd7b6bb5284f6b5ef3256b5ec3386b49ae7b6b2c6c8a6b233c836b13e66e6b02623d6aec93f86ad8e0126acc0c626aa0a1f36a90b8c86a8f71836a595ce56a05121869f3ec3e69c59143699b0e9a698cf8b469859c63697855f8695df197694ca733693cae1c693b807769371e0d6920a97e68c197ea68bea3e868906bd4688a023b687a5d576858917e685616e068487f9868475fdf683dd8e1681263f067e2198f67b42e6167b1441f67a3e8d9679a48a167358ad96733a2f7672ce5d867134ee8670b870a
  | 7, 22 => 0x73aebdec73929562737b06fd732fc181732203e87315b47573044c9072e58e9272d4494a72caa26672c602c072be195a72acfa2f72a32cbf7267101e725bff9a7206be3471f958b871ee21b971e70f9571e304f171d65f9171bae99b7194e463713eb26a7137135b70a2071f709691ce70889f99707aee0c7051acd4705182ab70194d786fc28ade6fb8ea896fae96e06f8de9936f739b896f1f82ce6eeb66f16edb913f6ec994da6ec98f7d6ea6d95a6e868f186e3b85bc6e28eebf6e28e1806e25606a6df513e36deef8e06ddb3d356dd65c726dd03c456dce75cf6dc1aa0c6db021db6dad53236d6487ed6d56955a6d28c1a96d26b66c6d11837b6d056457
  | 7, 23 => 0x7ae75c337ae474c57ac57ed87ab42d8c7a5d3b0b7a4b933e7a47251e7a412b8879f776e479f4bb7d79ec23d379dcc3b379ca904579c0e9af799f25a77982608f79712931796eafdc795078827935dcb47918dfa578f9e04078e091c878c884c478a2cdba78622f15785f4fbd7848f56078407a2777f411ab77f13e537795d2f3777d0d34774a5a06770013e976ff64be76dd4c2976dd122b76d2ad4a76c513c476b453e7769c8841769b9c9b7681b81e767f2c9b765dc267761fbe0c76040d0275e1f3aa75cf682a75b663747527ed7175045eb374f6e4bc74e94c1174be613274ab4d2d745eaf4e744db3c3742b8d4674199c207400d19373fc55af73ee3003
  | 7, 24 => 0x809785c5808f2873808918da8086a14d807e4b4880697ac680494b6a803cd03a802076bd8015dc2f80116c0f7fea581d7fd4b1b27fbfb8df7fb96ea97f8378b97f820b2e7f7af2987f7535a47f5cb0a87f5890007f4457d27f3d38ba7f3341477efdf2e97efc88f07eeee9bf7ee89db17ec57cf17ebf26117eb0e9747e91e0847e682b717e6539b47e49e99f7e3f0ea97e2558637e14f8d07de427f97dd000b97d4e3ecd7d28d6c97d21af777c52d8777c40842a7c34e66d7c28fbfb7c1837827c1502c27bf323aa7bd656f67bba20957b886e007b872c7f7b8142a77b7598db7b60bef47b577d377b3734a07b2f57937b18ab657b0ca8117b014f6d7afb7c6c
  | 7, 25 => 0x8913fcfe88d6109988c79b5388731ee8884703d18804a3be87e09e0787b5e38e87b170c387b11ec3873d3ce587347acc8710f9b6870a035486ede72a86ea0d8086c83f9686c3058c86ac72ae86aabcaa86a17cbd86975992863ecae486181c7285d8e69b85b0e42d85a4951185965b9b85869fce85544cfb85412740853e8f9e8532f23085256cb7850e3d3c84d688f784d05dcc84a572ed84651a35840ba3a483f2c15883b87fff8395b5ac833c378a833b052983165e5d8303905b82bd57ca826c9d5582416134823378c7822cb108820157a181bbf036817d93438173a0be811ad3bb8114a60b8110c01d810f011980fd060280ddc79c80a2740280a1e6ee
  | 7, 26 => 0x90cf1e5f9096a62290967db1906923d8905d0c8d90504afc904d52ec9037e1ea90303d0790294f338fbb92a68fbb44288f9acd408f74b1fb8e9943f88e92525d8e787aa68e72d9db8de97d4b8de41fc28dceaa148dae9ed48d8a6b948d1a1a828d0c2c2d8cd383308c78fb818c73314d8c495a648c3456048c282b578c1c57d38c1221f48bbbce448bb5f4798ba6b0fc8b99eb798b7bbfbe8b537c738b2ae8978b232f738ab489f48ab0a6cc8aa99a5a8a8847bb8a8702e18a804f088a6cdb388a5a732f8a507f468a376db58a319f478a2a39a98a1a36338a073bc98a009dae89a1b27d89a0e89b898fcd08898980428954be74894af2288943616d893faf3c
  | 7, 27 => 0x985a58f797c6fb3c97a64dfb9798773997624a399745afe79726e6789712791d96d540fa96cc1c6b968e6b6396638f219660616c96462ca29629447e961930219601d6a195e6832395d346d895c7b1a995b338e3957c3716955f053195441b14954416e2951b8b32950c1ed394e0cc8394c0f876944d5a599448cecb944531af943bc0bd9422f0c1940c011593e0426b93d4e42793bcc41d93bbeecd93a964559397e6069338fb299317e26e92f949f592f378c592e63466927745de9272b39c9268207992660d19924c2c32921a913391fde03e91d6f01191cbf2bd91c1a8f5917e9658917a86ed9154b553913ac83791323048911c863791178e6990d76ec9
  | 7, 28 => 0xa2371ff7a194381aa1943298a18ef9aea1617d56a14d24f2a135736ba10046b6a0fd9989a0e2f2f3a0dc62baa0be7573a0a367c7a06b986b9ff8b91f9facf4149fa6d7439f87a5dd9ef03b0e9eda0a049ed5739f9ed41d539ed10ad89e98e2ee9e9415ea9e8f0f809e6c96a59e5677459e2eee1e9e2909c39df9cae89de1c3029dc061ea9d6c27709cfd31fb9cd11d2c9cc9c6289cab97ec9c8558219c6798e39c1971d69c18a2e59bcafd8d9ba9840a9ba210b39b8f3ad89b8e0b029b8cdd149b50f2079ad5db599acc0ae99aa255739a3791019a2e885999fde2a199e83bd199ce593299ab7c9b996b88309967ec4a993e8d1099319a59990e1f1698a48de0
  | 7, 29 => 0xaa3c03e7aa26e978aa1605baa9f4767ca9ed85a8a9d9aa0ea9b29714a98d048da9840955a96fa183a93c2cf9a8ec3f60a8e1d281a8bf4fb0a8866397a85a4709a83be8daa8000f10a7f74aa0a7f53318a7da12c0a7d0f710a7aed8ffa781b6c3a77bea8ca776f404a75a40c9a73d9141a73b0f43a736bed3a71e8cdea6e8f2ffa69c1dfba670b501a6432e94a62dd2dda5c4a36da5c205c6a5b40314a5a40c6fa57cd773a541990ea51dc122a517f63ba517de80a512ac50a4d99756a4504c9ba427e2a9a3f518cfa3e59097a3e151f7a3cb03baa33ef966a33de18ea33b7a59a2b95954a2b206fea2a868a0a2943648a2890a69a27b71dea26f773ea252299d
  | 7, 30 => 0xb30f4034b2f22e54b2f024d0b2d3dd7cb29fda94b2885833b236aaccb218d320b20faba0b20c73efb17cafb6b1786a13b1704e02b14f1c00b1418643b0bc8d3cb06ec013b05a0ac4b0471caeb0329ef9b00c1511afc888ddafb1efebaf37b5bbaf0bc81eaedd518caedcf880ae935fd8ae89a599ae60db45ae50bd08ae38b0eaade2dc5fadb4aaf1adac4067ad54d23dad546ae1ad472420ad2e737dad0db2fcaccb2861acc4c8a2acbdedd1ac80e19eac7e8256ac7055b4ac68b251ac4e05e3ac129092ac05d0a0ac058458abbf9656abbba034abab84c4ab988196ab79b9f2ab2952d6ab292115ab15f016aaded328aacc3d72aabc235eaa8a53c7aa7442c6
  | 7, 31 => 0xbebbef77beb91bc9be17ca27bdf5ef6abdae83cfbd4469d2bd1f3493bd0b1536bca11df2bc8abaa6bc65ca58bc5279fabbb15464bb4bf364bb189d1bba846311ba1ccddfba194a24ba132276b96cdbb1b9644c29b92610a7b917d08eb901198ab8cdea92b8b20691b89ab1cfb8831a24b87ba3fcb8695e6cb7ed31d0b7e8f329b7d68c06b7c0ebd6b7640c3db72a9a30b6e8cd53b6adcc7fb6897c94b6694f07b65b5283b62f1a54b62c6561b5d87d08b5d1dc8fb5ce50eab5b6b945b58f8410b580b9d0b573dd42b538bcb6b537ee6fb5374793b4c2beb6b4576e43b412c066b3fb3f8db3dc2a8ab36df24db36250fdb35e934bb3484041b3408f66b32c46a8
  | 7, 32 => 0xce575219ce4794adce2d5625ce220d1dcde2fdb2cdd549cdcdca19bfcd2bef0ecd2472c5cd1c3735cce34568ccc4ff6bcc94f2aacbc07d98cb6d84f0cb59ce73cb4b44d2cb3a4c08cb0b58bcca6f0effca375522c9c5c8c8c9657a82c8e7d80ac8dc7c88c82d31e3c78fc812c77dfdefc761b273c74db4fec72d905cc6eb05a3c6ea1cabc69af35bc5bb8095c582e392c5826d88c56088afc54e5a33c4fe6a90c48ab92fc43134a5c3ec09a1c3dea3c7c33a6a38c315e537c2ddbfa5c2b8a143c2a187fbc2853fd6c275cfa1c26c78aac1dab5f3c17fef8cc13c8efbc12d72bbc0b63f2bc073ff1ac067e5d3c04d27a4c018627dbff55ceebf44dcb7bf247a5a
  | 7, 33 => 0xd91c406dd9032069d8e6d848d841a0ced7adb87ad75b9be0d75716a5d720f6f2d6ed1ca6d6c75f7dd6c141add67d32acd65f6d90d65e5c37d630d475d60db10ad60d6302d5dc949bd5db65ebd5d4a9e8d56c3e3dd51a04dbd4c8cc0fd4c3dc9ed4b42ad0d4041b54d3ef0aaad3c8d23ad36bf809d36a7ed1d3421645d30339d4d2f78d71d2781cf6d2609a95d22a0c1cd2013166d1da67a5d1b7a653d1660ad6d154f218d0acab3cd0a5ce02d094ae8ad088adc0d07f9086d0487398d040a866d00ae15bcfd244ddcfb98e20cf9b27efcf508103cf4fbb7ecf4d1956cf497608cf38fea2cf044fc9cf043061cec80e00cea4c281ce7c2638ce61e7fbce608279
  | 7, 34 => 0xeafd86d0ea5122c5ea1adf1cea15b0c1e9fe6699e987a9afe9459919e8f4b42be8ebb92ee8b0ac71e8a2505be8470bc5e8242633e807f466e7b2ef8fe7752a62e77207b8e6a609a8e684754ee602a5fde5addb97e5a238eee435a3b9e4138e94e36b8892e3693906e341cc25e232251ee1de881ae1c8c852e17e72fae16d970ae117310fe105e2abe070c209e06c81e9e06792a5df9e9a11df9d4802df8b2068df766d26df4cc450df4bf7e3deaa9d46de7f01c8de33fee5dde2f0c7dcf776f5dcce3deedc7bc5e7dc2993d4db835df8db34783ddae4b893dabc7d19da905ee0da64b752da33ac4bda05e62fd9cfdb02d9c54cdcd99a0d1dd98f96bbd951c461
  | 7, 35 => 0xffc9715dff65bcd2ff586824fe5a3ea2fe2188bafde8dd16fd984a4bfd967952fcc0b715fc4a8ea8fb4c0d4afaac9a6ffa626008fa5a84f5fa593347fa4e21fbfa488ef3fa481972f9edf76cf9e4ca92f9def08cf9586b22f83ca292f819aa5af8110241f78e2c79f77cceacf7549ea1f6e5afc6f68cd995f6030f85f5d7b922f5c1e1c3f5b273c8f5a43a52f586c2f1f50cc7bcf4b58167f47284d5f460ab38f45e3484f4350797f4249bfdf3fec4e6f3dd8d31f371e81cf2cf32d9f1e1d5e3f1cc7cfaf1bbca93f10673ccf09f6ffbf057ec6eeff67d02efaea7f3efa057c3ef2d1629ed7335e3ed5dd20dec6d350cec4fcfcbebf7cb4bebe7c00beb1ce040
  | 8, 0 => 0xafc23a40af0fb1a0a6ce5cb09ebdb2b09b2d43709500125090ad98d08f7354708ef2cbd08b60375089539ba083e2abb0836a7ac082ff145076a49b50763cfa2075fa7be07332d7c06d4a10706b5d233068f62ed0617e63905e975340577d0a3055fc3d705495f9e0540acdc053e39f6051399410511463204cbdecd049d6dc8049046450414db5503e47f3b033be0eb03397749032e794b030ff8a002f66af402d2deaa02b61992028c0c5702545a1202432c680238056b01b0605f01a337ca0189e0420156cd3a014df15e0130edf9010ebc1c01045c7a00fb329900de6d8100cd92f600b899dd00b084d1006abfe40046e71f0037ac00001054b40002033f
  | 8, 1 => 0x18fc9b9018b58a431884d9661822065417ded4c917419b0116e7228116e6f00316a6462f1621da381586a714158359ff1567d7e414f566e3149a3047149687ca148bf6d1145f7d2214556bda143328651420dcfa141ef2651412badf140be64413ea649a138ec9f9135b70b1132c00b9131c22af12db873b12d11c2712a84d06127c0d1912552850120851fd11d1d888118ff68a11448ad51101c41e1024013e100581e10f2134290eacb4e20e417f3f0e01e1400de931140da7baf50d7fac5e0d77857f0d6516340d2c34290d08577a0cfa1c960cf4bbe50ce3a1940c9921440c859f6e0c7c5c2c0b7b83700b65a85a0b64fd180b4a6f780b2a6ba20b1be5f9
  | 8, 2 => 0x235b4fbf2353ef8e2342f58f230adf9f22d0bd6922cc87d822ae0416228e34cd225ac53f2239d34321e7683221d7fc3b21cbe9842147529c20e1de6220d7c705209b60c6208ecb162083192e20788fb41f995d341f6dcaa01f46ec6e1eeb40381ee4195c1eb12ddc1eae64c41e9935611e8d7e0b1e342a0d1e083b981e0782221dfa53131df4b1791d90ce5d1d7eef7d1d2354dc1d068fc41cf90fc21cd92ebb1cd1a3d41c8006ca1c1d05681c10c6ce1bcc21c51bba68451bb8f3dd1b4f4f561b2f53181afb66c31ad129241ac888a61a9fcc221a83070a1a68275a1a67b98d1a2beea61a0191af19f3583919853ff819678fbd19617c19195342a3193d86ec
  | 8, 3 => 0x32ce0f31322c9c643211652731e3fe8931e092cf31b3a4e7317a79d331695f9d31608b22314ad6b631068c8b30fae6fb2fe0b9ca2fc44b4a2e9f1a022d90117c2d4211c82d21dd342d17b1c32cfe8baa2ca5f3622c91b97a2c7b3ab82c536ffa2c2ea6ad2c2107d92bf09ce82b8df1b82b57d1a32b3a2f9d2b00ede02af4fe912af0b6222a6808182a15803629b7434b29b4e674298bea712971b804295570fc2954703928ed15c028aa56f7284791a42813a7c1280a416127baf41327738537275e4f8b27500a6a2625bb4825d63f4c25ca34cb25b927b0251dd74624eed12a24bd5bfd24407300242c3cd8242a97ea24188f4423d7257f23c969c6237879ae
  | 8, 4 => 0x3ed8eb393e9dade73e9009083e4fc0b33e3f71853daf50223d70ba303d43d3a53cab3b713c3cbf563c0c633c3bfafc1e3be6f4f23bdf20f43bd8e72a3b9177683b66303d3b38d1943af1b8743acd28b63a944df23a8cdfbe3a50f01e3a4ebc2a3a2d2dad3a27b2b73a17dd9039f6b43839c9d50c3987be443976f1273960505639126c7e38e726bc38c5fb0b388dcca53878c85f384527ab37d8cd5637a253e13797dc0237526d9b36eb919536b2381e367185c23612228835976d0c356630b234d0a83334ce7dfc34b0a7fc34831c41345b5df933ff95e233f2621c33bda9ef335fc523334f4752333e00b93316b08e32f7e1ba32e1b0b032e1276332ceb8d4
  | 8, 5 => 0x4c6f1d974c58ec8d4bbe377f4b9c8d104b90ba874b185ace4af599194aad6eae4a8961ff4a7a18654a76d9e449f9e12749e94c6949bfd68b495f937549555fd0493d5a9348e733bc48b8297248a9effc48a138c248938a1b485f14ef485649aa4804d5fc4798003a475c30d84726c7da46b914f5465818dd462b12df4618a1c045c1b3754522009744e2351a4493f36c4404551e43df43f54399162f4368387f435d025842e6806942e35aba42bd074f429b4c3942868dda4279d60441a420be4179ed884179bcf24156acdf4112dc8441040b2841015d3940f323c340d8975140b0974a408cc3d14058195240233f1b4003b0793fc26b603fbb860e3f1d96c2
  | 8, 6 => 0x59868d98595b672e58dd22bd58ca6a1f58c4358d58bb51985894d29f58808de4587d84c258243a84580f5fc2580dde4e57edc10f57e926fa5760eeba5704611556ba44635651ed8f563374075594c6a3555a86205539458554d6727354b93f2354868b3e547fd26353fd039a53f405c653bb540453a4418f5392afef538572bb533f63ac52ec2ba852df7c0652cf270752caad675289589652791923517b26a451465429513db7ef5111f170509dfff5509dbce650674371504dc2385022823a4faa22814f82f0914f82b7604f7777b04f3e2dc94ee2bc574ebd91194eac42e24e94a4f84e5a13424e476e524de870a04da8f4434cd27fc54cbc5d704c8dec6b
  | 8, 7 => 0x6669df0d6656f2b565c7801a65a7f1b46568cfe1655c985065266fab652528ee6502caa0648737326462b50a646224386437c9396425cba3641b04216409dedf63edbcfd63d4f62763c2292f63b6c33463adfcdd638bafba6373ede56351126d6332ef6762d8b2b462cdb435628916b8626d93cf626bced96264b51e6105122060a608e6607c86716079009c60658b22602079f2601d7a365fab27c35fa4d81e5f9b69385f7d64a05ee8150d5ed172ca5e2a63615dfabd505dd164a65db203a85ce442d45c68973c5c547b085c3ff5205b7e9ad65b6696ce5b010d7c5ab618ce5a9be19e5a4fd32e5a4409815a376bf659ffe03c59fbe69559b1ef3759a1cb12
  | 8, 8 => 0x74985931748ffe80748a949b7415e3527400d19373fb28e373dc2e1473971f03736897a9733dda067332229672903af67268cf16723fed65721f221d7212fac572018d4271c8d40d71a56517719fd7cf71892d89713dd40870f3e5f970de5ed77099da54705ab8816f8de9936f4ece2e6f1918b96f08fe476e0c18906e09454e6db0ea2f6d6e766c6d29fdc26cd88bfd6c9eb5a46c6a5c636c078e116bddf6566b8e49d56b57cced6b122f7b6ae8ba686ac4f2876abd067b6a8f7eed6a8dd1136a8d91556a0cf10a69edbb7d69a055ff6998abfb6941c9a769371e0d6926c826691c4c0168eca5f068a3ec48688bdf69678dbf0567624c8066ee380766c6fe03
  | 8, 9 => 0x86fb144f86ed76cd86e8295986e1b17486afaf7385f0f54b85cbfaf585af0ce38514c833850c6a9c84fd79cf84cf08ca848ab93c8427055183e2842f83bfafce827d5e6182703ded81a8ce8d81a1662b817e227c80f77de880d3927180697ac6805b32b8805768527fab767c7f2258ab7efbdaf17eeda17b7e584fb77e54807f7e174a9b7df999f07dec1d2a7d7f986b7d56af557d51b0c97ceecddf7ce5377a7ca5bef37c03ef607b901c807b8c35067b8a58867b7aea557b493b557ac89e087aa6ecf27a9692c77a22df93793ff9c278f09b8f78e924f978dbb97978bf78cd784884eb783cda6a77ffe71076d9ba57769b9c9b7608015a75e033d174ec57d0
  | 8, 10 => 0x9870660c984d4e839810b0c7979b58a3972ac9ef96a5c5129619302196100360960fd34d95df9cd9956fbdb79525ea329517c59f950f3b3b94c3cbe194a2290593c2b97093b96263934af00d9322a3da930dde619309a8f892dbf52d9299023c9276b204920856149205fc56918d9c9d91819691916943e1915b0a6b91341b44911ec37f90d52f4490a871e59067db2a903509b78ffb37228ed411f98e5b58088da4a0398cc7c5708cb65e248c7af5e38c02962a8bdcf9e08b31208a8b232f738a83d4e18a3401928a225a3f8a02fe108a00cbd8893a5f558912d88688abe5ba888204a7884555a28811fef187acb2818795a579877f784a87669892871d45c0
  | 8, 11 => 0xaf2bedffaf1db489ae4c096dae219d89ae19ea50accc3484acc67250abab84c4ab724194ab4651e4aab81ef7aa595a22a97efeaaa90f95a8a8667fefa834aa9da8140e8aa7f74972a7ed4b39a7a4a166a7412e11a73d9141a6b9760fa6aacc1fa670b501a63c6279a603838ba55cca38a532ab16a4517c53a36c5929a330d7a2a2a63d0ca25bdda7a227ae5ca219cce5a2197813a0f68528a0d3306ca05d76a8a01209299ff6874a9f8a30819f19213d9f161c089e1dad089d73e40d9d5b89a39d40370f9cfae44c9cd4a2cb9ccc07609c8a990b9c4f5c8e9bd9afbe9bac81609b99ca9f9b9120009b8041769b42428999b818a8994f1a64994468d6993fb8ef
  | 8, 12 => 0xc4285bd0c3e7cb06c3dcf01bc3d7592cc3a2b42bc32b6756c29c82b9c2795133c1f11431c094bd65c03029d0c01a211ebff50283bfe0fc02bfc24c01bfb33fd6bf90143abf100d5abe833bb1be17ca27bde8fa0cbdd4b347bd829587bd0f9ed7bc23e9e1bbe79520bb9df91bbb7ddf0abb477f8abb2052a9bafdfe12bad22a6dbac284faba9b8db4b9e80642b9788e31b942eb94b90bd2f0b909d4f7b8f31f33b8777ed1b7b85af0b711c482b68033b8b6032389b5b50a7ab5b01a52b4c15736b47e50d6b476c6dbb42bd361b3efe003b340995cb326933db1da5124b0f56c2bb08dea2eb02493b6affc86dbaff810b7afbc3e86afaa56f6afaa3173af74ec45
  | 8, 13 => 0xdc6412d0dbd8b98fdbb64e08db34783ddaad9165da905ee0da6a469cda41b0e6d9a671bad99765f8d98f96bbd93e8c61d90e440bd84e36bed7da7904d7ccae9dd7852c68d76a8646d6ce7d0ed6bd07fdd67d32acd6622fb0d63a1f08d6011ce1d477408fd3a829acd3833d98d2b3c9f8d279f976d1ab700dd103437ad0c31960d0b224b7d09d23cacffd0e34cf511c5ecf043061cea57d58ce9ded2ece4d24e7ce234b17cd80bcb2cbdc946ecb35c262cae6eb23caad4a3ac9657a82c95bff45c8f2feb0c8e7d80ac8b6410cc8988117c888a0d0c7dbda26c7cc73b7c78b1d3ec6c56eabc5c03c17c4f615b3c4f0e310c4c66b10c4abe8d1c4776ec2c476d9c7
  | 8, 14 => 0xf547d686f4b962fbf4350797f410ce99f3e69ccbf39e85fbf3833b80f36f638bf32e0685f2373414f1c76d4bf191ebe5f09f62d2f04f0c7defc77d4aef2c4ba9ef2b7e2feeb4bfaceea9ec6cee85de92ee85c37eedfdd747ed83200debb2ee0feb773a4ceb1b118eeb13f301ea9e2ce3ea43cb30ea3a9133ea15b0c1e9a79f97e91ee5f9e8f4b42be8ac9d5be89cf02be8696b27e7b2ef8fe7752a62e72ff55ae68af3d9e68949dbe4dc7b0ce478f815e45822c9e439958fe311e9b8e2e7efe7e2e760aae1f58345e1bce15be0c0605de0152f3adfb3be4fdf766d26dee2234fde69b789de2c994edda5b298dd9e25c3dd778287dd5649f5dc724c46dc6a7cd2
  | 8, 15 => 0xfffe3a8aff53bb8dff10122afe49a1c1fe25f891fd5bd256fc4a8ea8fc1f0c10fb60cfe1fa2d26f0f99bd50cf927f70af922f2b5f79cef54f6efe800f65c08bef5c1e1c3f566aea4f55cf908
  | 9, 0 => 0xfd8c2e70f7c0f4dcf5c1e1c3f29a45d0e49264a9e0009cf6ddcf75e4d5e99f61c1fff3ebb1eed1eca1649e5495c6afa98c85317c8aab6e5f805f7c7477cfa2d2757b427b51f7e0ff4faac7223cdf8b9a2e27fb172675dec520ead8521c0587e8154374e006716fb1
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x21a2080043441000868820010d104
  | 5, 0 => 0x18020f4440080c0000002000c01050018020e003004140060083800c01070018020a003004140060082801091010018020e0043441000a8084525002010018020a0030041f2882101800c51020021a2080030041c0086882611492010021a2080030041c008688200150108ca080406003004168840101800c01070018020f9410080c0086882651042030018020b9421480c0084880800c0107ca08040600300416884010180149101a21804079410080e8840101800c01070018020f9441080e8880101800c01070018020a004344100086882000c01050018020a003004140060082800c0107ca208406003004140060083e50c4203
  | 5, 1 => 0x30041728821018010d104ca9904039441080c0060082c24842010018020a004344100000004611092010018020b4420080c00a2081800c01050018020f093008072862101800c0105ca2084060043441000868820010d1040018020a004344100086882000c01050021a2094440080c0060082800c0107a6a98402000000080086882511002030021a208004344131a8410000000006
  | 6, 0 => 0x18020a000000200000003000000070021a2080000000400000028014d1010000000a000000100000004000000020000000c000000100000002800000080000000c000000080000004000000040000000c0043441300869008000000300212202000000200000004000000040000000c00000013204290180000005c6212400000000132a84100e4081200c810a4060000001000a60818000000742908402000000058a62100800000010000000600000010000000200000003649904000000001c000000100000008c229240200000020000000200000004ca10a407915308072a8610080000004000000040000001c00a68808014c103
  | 6, 1 => 0xc000000200040880314c42010018020f9420480000a8081800c0107caa1840200000018006208180000008000000100000001e12841000000000384a1040200000010000000460109200000000080041040c0000003000000020000000e0052440400600838000000500208207805348040000002a0480200c22924020000001800a808180000007000000100000001b2242100e508120000000010000000100062881000000080021a20800000023286290080000006ca192400000000100000002650852030021a208000000170a84100000c010500000004000000180000000800000070000000800000004000000100000008
  | 6, 2 => 0x8000000180000002001441030000000e000000180000001324c82010000000d94424800000000200144103000000080000001b128610000000004002922038d2108040000002800000060000000d944248000000002b24c8201ca10240000314408000000200144103c22124020000002000000030000000400000008000000232a86100e5085203001922000000001c0000002b14c420100000008005344040000002000000050021a2080051040f1a42100801501030018020a00000018000000380000006002a02060000001400a6081800000070000000d895408040000002001091010000000800000010000000380000004
  | 6, 3 => 0x10000000200000004000000080000000800000020000000380000004000000040000001c0000004515442010000000d8021480c00a2081800000050000000800000020000000263085203c018a402000000180060083800c4103002882078c42480000000026510d20100288206000000080000002000000030000000b9432480000000036310920000000008000000100000002800000020000000a004004080000003000000040018020e000000100086882001501030000001000434410000000080000004c021a403954308040086882631092000000000c0000001c0000000800000080000000d80534804000000400144103
  | 6, 4 => 0x90c424804006008280000004ca21240000000020000000300000008002922038d2148032a8610080000007002082060000000f12601000000000440880401844248040000000801051020000000d883148040060083800000030018020a0051040c0000001000000040000000e00000020000000300000007000000080043441000a20818010d104000000100000002000a6081800000050010a204004344131a841006014d2010000000c000000080000001000000080000000c0000001c0060082e4485200000000040043441000000030000000300000010000000140000002000000060021a20800000014000000300109100
  | 6, 5 => 0x2122014d530804004288160085203002a02060053040c0000002e508520300000010000000131840900000000040018020a0000001c00408806510920000200204000000072882101e4085203000000040051040f226290000000005c621240000434410008488080109101000000100000002000a8081800000060018a205913208071840900644c9200c62124000000001400000025354c2010000000e0031040c0000001651092000000000a0000001322421008000000100000010000000100000004000000060018a20400000014000000280000005a6a9840200000007288490000000006a6a98402000000180000002e3085203
  | 6, 6 => 0x18020a0000000c000000380000007c829a402000000140000003b24c82000000000d903148040000001800000040000000c00000018000000200000002c8a90402000000100060082c350c2000000000a0041040c000000300000008000000020000001000000020000000800000008004344100000001800000060021a20980314804000000165109200c829a40200000018000000400000005ca10a406c932080000820818000000200000008000000100000004000000040018020a0053040f2a42100e00c52010000000c000000180000001000000010000000800000010000000180149101000000040000001b18849006414d201
  | 6, 7 => 0x212200000000180000001000c51010000000a0000001c0000002600852030000000800300417224290042508200000000080000001400600838000000100292202003244000000004000000070000000a00000017288490080000004a6a98402004344131a42100800000038490840200000010000000180000006000000020000000400000030010410300288206c932080000000020000000300288206000000198a62100800000060000000c0000000800868820000000800288207890388071a849008000000782a084039421480c00a0081000c9100a62924038c4248000086880e014d2010000000d89104800000000400000004
  | 6, 8 => 0x9515408040000003800000080000000c0000001f08a4900e40c9200000000080000001000000028000000586a18402000000140000001634842010000000800300414000000280085102c22924038c21480c00820818014c103a8aa0402000000200000002000000040000000800000010000000280000003000000080000001322649000010910100000010c5210807184290180000005002982070d42480000620818000000400000002000000140060083800000040020a2040000000c0000003600852030000000c0000001c000000363085203649904020000001000a4880800000060000001000000014000000400000004
  | 6, 9 => 0x51040c0000002000000066499040200000000008688200000006000000080000001c0000002001441030000000800500409022010062544201c010a4078021480ea2a81008000000500000008000000200000001800000050018a202000000180000000e448420100102200000000140062881000000060018020e00434412128410080000004000000118021480c0000004000000060018020a000000100000002000000060000000e0000000400a2081e010d20100208206000000200000002000000070000000c0000000c000000265508201a8aa04020000000c00a208180104103
  | 7, 0 => 0x40000001800000038000000300210202000000080000000650c5200c418a4000000000c0000003635002000000000d941048000000002e014d201002182000000001c0042080800000020000000d8d0288000000004635042000000000a000000132a07100b148420100000006000000131a841006341220000024202000000100064880000000020000000e00000000000000180000007c62124000000001c00000026448420184a104000000001c00000010014c103000000000000000c000000280000004a4a904030d430800240310000000007429084000000000c0000001600c5201c69004000000000b0082900620c5200
  | 7, 1 => 0xca1924000000000c00000018000000300000007913208000000004000000056298840000000004000000300000007000000100000001c00000020000000200000008000000100000003e001220000000006120288010a4210080000005000000040000001800a688080000003000000100004840322011006550c2010028820391520804000000280000003000000020000001c0000002e00c5200c800c4001a21480202801000000000100000011915208040000002800000060000000785028800000000261149201c8a98402c53108030a07100214842000000001000000020000000200000000000000118d100800000000100000004
  | 7, 2 => 0xc0000001b108290000000003c8a984039132080200201006310920082a0840305410800000000000000006000000059032480034861000000000600000008000000200000001600c5201000000040000000f288490000000002000000050d43080312801006010d201c829a4020000000c000000300000006000000100000000c0000004000000060020a205943248000000000800000010000000600000010000000100000003649904000000001000000008000000300000003094208071a4210063151201000000080000001b08a4900e40c52010d21040000000008000000400000007c0192400000584050240100324c8200
  | 7, 3 => 0x20820791320800000708000000002c8014401803148031a4210000000003ca0824001a32080318a2900e40c92000000000600000011926410000000008ca18a400c8300800000000403806200000000000000001f2040900405002000000000800000018000000300000000000000010d43080000000028000000500000010c53108029aa6100800000060000000e000000231a201000000000700000000c1300803106090000000005ca212401944348058a621008000000700000008000000080000002e44c8200000000060041040f288490000000001000000040000000f2820900545502010000000c00000003226010000000004
  | 7, 4 => 0x40000000c00000010000000486992400c831480000000026310920000000009844248072884900001491010000000e0000001c00000016150c20000000010c9320800000000200000003c018a4001a4348030086900000000040000000590314804000000080000003000000098031480000000020000000500188206000000172242100e20c52010000000600000010000b080e50c920000292202000000200000001000c4103000000038d5208040000001000000020000000b8d1008000000003000000020000000a00000020000000464544201c88144000000000e12841000000000400190200c53108071a8210000000003
  | 7, 5 => 0xca0824000000001c00a60818000000586a004000043040718209000000000400000004000000032862900800000060000000e0054040c0000003644c82000002420200000018000000080000002a4a904020000000c8220100000000070000000d8c2148018a6210080000001000000038d4208020a8090051544201c40824000000001322629000000000200208206c93208001403100000000020000000c0000000b10071006300a20000000007804148000000003000000030000000e000000100000003324c8201c21024000000000f1a429000000000300000006c01008000000003e000a200c62a240200000010000000380000001
  | 7, 6 => 0xca908402000000160a82100800000060000000600048403084090000000002000000078c424804000000300000000409004000000000c00000014350c200c22924038d40080000000036550c201c6102401884348000000001800000020000000e0000001322a4100e50c920000014201903248030042900650c5200a6a984020000000c000000180000008c418a403911008000000002000000070000000d942048000000002644c4200c89904000000000b0a0110000104103000000070d43080400000040000000200192200852108020a8210000000001c6900400000000200000002000000030000000e0053040f006290000000003
  | 7, 7 => 0xe0000001712201000000000300000008120088000000003800c41030000000f845448071a841000000000786a12400002144048220100000000050000000a00000018000000380000003c421a4000041040c000000080000002c400c400000000190220100214812000000000951534807006290000000007000000020000001c000000280000002c898840000000016a2a2100e44022006288040189100801926410060105200c000c40000000013008290021484201c8a984020000002000000028580a2010000000200000000000000080000008c6a084001a2148000000002000851030d18a4000000000c000000380000008
  | 7, 8 => 0xc000000100000001800000070000000c0031440434861006300a201c4a884020000000b2a841008008010000000000000000182c07100800000030000000e00000014000000080000006c6824400000000080000001000000030000000501400800000000163440200000000020000000f128010000000006c6908403803148031a42100e3151201000000040000002000a8880a0480200000000080000001f1884900000000050000000800000018000000180000008000000040000001e0a201000000000209014400000000040000003e44c82000000000600000008000000441501200c61004000000001c000000180000004
  | 7, 9 => 0x1a42480300869008000000200000004000184071a82100525482010000000a0000000e12841000690020086a184020000001c0000001800000040000000400000008000000200000004c418a4010d3248032882900000000030000000a0000000f1a2010063440200000000095154080400868808000000700000004000000140000004000000060000000c00524404000000200000004c21024000053440400a28808000000300000004003144071a4010000000005002882034d530804000000180000002c4a08400000000180000001e14c8200c818a4020000001e1284100000000020000000e00000020822010064081200
  | 7, 10 => 0xc8a90402003104040000001e344020000000010000000058a62100800000050000000a000000080009080e010d20064990401805348061a86100000000050000000a00000018000000443500200c6102401944148032a8490080000004c89884000000000c0000001800c810184a1040395410804000000100000006c890840200000017284090065081200000000060000001c000000281802200000000100000000c00000000000000400000009954308040000001868c020080a00400005244040000002800000020010a207895308070886900e3508200ca192401944248000000001000000040000c202c53108003464100644c4201
  | 7, 11 => 0xc203854308000005080800000046418a40194434804000000300000005000000041a2008030a8410000105102629884000000000312621004250820082a02401954348040082881545502010000000e000000000000002028022000000000c0000001824071006010d20084a104000000001400000010014c103000000000041040c000000180000008c40244018d2148000000001000000040000000d803148032820900614802006418a4000000000f1aa810080000005000000058001880322a61008000000000000002000000218a62100644842000000000f913248040000002e254c2010000000e0000001b188490062412200
  | 7, 12 => 0x64990400002144080000001e40c9200c8a984020000000c00000028015010142908401903048031840900000000080000000980214800000000400000003c2102400000000080009080c250820100000004000000100000002e00c5200000000100000000f1a4210080000007000000100000000c000000180000006ca2124000000000800000018000000640900400000000080000001d15442010d1924018d10080000000028008510200000008000000180000002e250c200c608240000000018000b080e444020084908402000000100082880800000050000000600000008822010000000004000000060000001c000000200000003
  | 7, 13 => 0xca18a40189008800000000300000007c88804000000000c0000001c1504200000000060000001c00000024250820080a0040085210800000000200000002c400c400003244021080100000000036298840000000013006290000000002ca908402000000100000001e510d2010000000980424800000000180000002c6a10400000000132882900000000060000000c1a3148030a80100545502010000000c000000131220100000000030000000d4d5308040c01100644c8200ca1024000000000c0000003c150420100188206000000080000003800000040000000d844248040007080e40c9200ca18a40000000020000000400000002
  | 7, 14 => 0x6002104071282100324c820000000002000000083440100000000086499040200000018000000300109100c6a084000004840400000018000000700000001890388000000001e5105200001922038d2108040000003545502010000000c000000170a84100000000080000000800000010000000380000002c6880401094208000000001644c820086a184020000000800000020280220000000009943248000000001e40c82000000000400000022028010000000005862104000000000c822010000000005a8a0840200000000000000300000007000000064110080000000010480e2000000c20200000000240110063508200
  | 7, 15 => 0xcaa18403805348060a8210000000003c6212401911008032a421008010c101000000090921080400000028000000500000010000484061a86100000000060021a202c83148031a821006154c201000000078d4208000000001800c510200298206000000000000003e51052000d200400004244000000004644c82000000000d495208071220100000000010000000e000000161a64900644c9200000000060000001c000000000000001ca102400812008000000002524842010001c2020000000e0a82100e1109201c42024000000001000000030000000400210202000000200000002e0105200000000040000001c000000465109200
  | 7, 16 => 0x10000000171220100624022000500c4030d40080000a8080800000050000000d8d4108000000003c1504200ca81c4020000001f1a2010000000007000000041a54080400000036550c201629884018004880322a610080000006000000040000000400628813004020086a004000000000d024010000000005000000068521080322a41008000a1010000000a0000000c000000343500200000000080000000f206490000000005c018a4000000001c00428816504120000000008000000170a0510000000005c8a984020000000722a610080000002c2292403913108000000003800000020000000588104800000000200000001
  | 7, 17 => 0x60000001c00000030690c2010d1924000000001c0000002000000040000000200000010000000100000003c420a400000000100000002800000060010a202c130080000000046308120000000004000000098a62100c00402000500440000430404000000380000005c021a4020000000c00000006340a200000000020000000ea2a81008000000200000005803148040000001000000060000000c8120080320a690080000005000000040000001c000000141504201000000040000001c000000263402200002922020000001000000010000000200000010000000131a03100800000080000000b954208061a8290031440200
  | 7, 18 => 0xe000000180000003e00c5200000000059410480000000010000000600000009854008000000004314c420164180400000000181c03100600c5201c600c4000000000720409000010d101c621240000514404008488080000005000000080000001f2a42100e510920000000004000000132007100000000000000000e00000013206090063081200001882060000000c0000001801441038698a400000000140042881e50c5200001882060000000800000025354c2010000000212018803226010000000002c882c4020000000c000000300000007c6a084000000001000000020000000000000004000000041c03100e44c8200
  | 7, 19 => 0x60000001c000000100000005c4aa0402000000081c05100104402000000000c0000001b2262900000000020000000a000000100000001640c82000500c400000000172840900405002000000000d944148000000003800c4103000000080000001c00860808690d200c21024010d4308000000001000000040000000c0030040000000038480e20000000008c13008000000002e15002000000000f8504880024051000000000484a104019432480000648808000000440900400000000190a42100600c52010000000b900288072062900e504120000000000000000100000004000000060000000a00058404000000100000002
  | 7, 20 => 0x4812008031a841005354c2010d1004000000000c0000003000000020000000b0d430803184090061402200000000080000001a9aa6100800000040020a2040000000b1a20100615082000000000e0000000c00000000000000500000010000000100000003800000040000000a0000000800000028000000500000004003144072203100e30812000d10040000000020000000303802200ca1924000021440b1a8210000000006c6a10400004144080000004000000050000000800000018000000280000001c4880401854208000062080c25082018420a4000000000c0000001000000060000000e00000023288290000000002
  | 7, 21 => 0x100000000720a690080000006c029a4020000001400050808000000286a18403850288000000003e14022000d10a40191028800000000100000002c00244000000001c0000001800000056418a40085210804006208080000003c6212400811008032884900214812000000001180018800000000280000006c8990400000000180000001000000080000000600000014000000100000004000000060000000b0a0510000000007000000000000000b2264100000851020000000200410404008688000000001001022018910080322a410080000007c62124000000000d0a42100634802000000000a0000000f1a84100620c5201
  | 7, 22 => 0xd1884020000001c0000002800811000000000c0000000f122010000000007c6880400000000108220100069082000000000f8c4248000000002800000040000000b941048000000001625002000020820600414408000000200000004000000098c2048000000002650c520000188207800388000000001801441030000000f8d04880000000004350c20000000004c93208040000000304c0200ca18a400005244059264100000000040000001184424807288690080000005000000040000001b1a2010000000002828804000000001b084090000000006c682c4038d4108000000001434c5200c2a1040191008800000000180000001
  | 7, 23 => 0x50d43080320a6900b14c12000000000a000000080040080644c82000000000f943148000064880655082010000000e000000000000004000000040021a2020000000c0000001e310520000000001942048030062900640c9200000000080000001c0000003000000060000000b954308040000002634842010000000c00000004000000100000005000000000000001c00000028000000700000007944348040000001800000020000000c000000083462100e3440200000000080000001b2a86100e4548201000000080000000e1a86100800000040000000c000000080000003e140a200000000000000000c000000400000008
  | 7, 24 => 0x40900400000000180000002000c41010000000800000008000000300000007c6024400000000171a2010000000006c4a184015154080400000006010d201000000060000000800000046300a200c020a400000000080000001800000020000000505410804000000362406201000000060000000c000000180000004000000010d4308031a4290062416201000000060000000c0005080000851030900440000000013226290000104103c021a4020000000f184090000000003c018a4020000001308409006010d200c829a4020000002000000020000000300000011803148000000001614c82000000c20200000014000000264484201
  | 7, 25 => 0xc4804400000284000000000068c52000000000c00000020000000180016101ca1024000000000c000000300000004c6a0040180018800000000200000002c2102400000000118a20100624c420000000007014008000062080e51052000000000e0000000f1220100000000030000000400000008000000200000007c890a40085210803206290080000000c021a40200000012128410000000002c020a4019020480000000025450d20100000010000000040000001644c820100000006004144071820900614022000000000390200800822010000000002000000060000000b2040900324c8200000000040021440c000000200000006
  | 7, 26 => 0x309420803122010000000000c89924000042440322621000000000500000009804248000000002001441030000000c000000140000000644c4200c482440000324404000000180000006c628a4020000000f1a42100800000050000001000000018000000363412200000000060021440d92641000000000400000006000000000000002e3402200a8a92402c531080400848808000000200000007880188000000003431082000000000505100800000000080000002c62124010d430804000000380000003000000040000000a1a62900000000070d1804010942080400648808000000284a1040000000013004290000000008
  | 7, 27 => 0x2004104040000001b24c82010010a202000000140000000000000040000000c00000018000000100000008c221240200000004000000100000002c62124018c4148000000001b14c42010000000c00000013006490000000004429084000000002000000010000000700000009891008010a42100e50c5200c6a084000000001f006290063081200ca0824000000001320629004350c20000298206000000231020900434c920086212402c13008030864900d3149201000000080000000f1a8210000000006c8a98403804348000000001001091010000000a00000000000000080105102000000058c424800000000286904201
  | 7, 28 => 0x1191210804000000380000006ca908402005444040000001650c52000000000ec5310806028010000000006c020a400000000100000002800000040000000c0000000b08849008000000600000004000000082c03100e50812000000000e0000000b2040100314c42000000000c0000002000000000000000786a1840185038801826010063012200ca10240000000007128610000085103c018a402000000060a82100620c520000000001515408071a051006414d2010000000a0000001a0a82100e3081200c021a402120388032262900600c5200ca20a401913108031060900650c5200000000118c424800000000280000003
  | 7, 29 => 0x2000000080000001000000040000000a0000001000000018000000700000008c5310803088490080000002a2108402000000142403100000000060000000a0000000300a690080000003c41824000000000f2062900800000010010a20400000012188410000000003c29804000000001b0a40100651092000d20a4000000000c000000200000004c48044010d41480000000020000000500000007842048000000002615002000000000d903148040000000000000060000000c00000015826010000000003000000118c4248000000003000000010000000f912008000000003e3484200c899040000000020000000000000006
  | 7, 30 => 0x4c0100800000000100000005c81804018c214800000000000000007c019240000434407100710000000005000000050d300800000000180000003000000070d43080328849006000a200002a220388104803106290080000003ca1884020000000800000000480a200c2a184000000001c000000200000005000000020000001000000010688020000000003891008000000001644c92000000000d8c2048000000001a0480200c4980400000000021a86100a1484200000000098943080000428810000000600000008000000080000000314c42010000000d89048803006290000000002002a22038c4048000000003b24c8201
  | 7, 31 => 0x429084020032040400000010000a100000000040000001710869002048020040880401915308050a40900600c52000b0244030d430802a2a810080000002c281c4004110080318a8900e10c9201000000040000000c000000180000008000000020000001000000040280620082a084018021480000628810000000300000004000000130840900000000050001c203903248032264100000000050000000d80314800000000180000006002a2202000000080000002b24c8201a8aa0402000000100000001e3109200c01924000000002308849008000000400000009804348040000004000000020000000600000018000308080000004
  | 7, 32 => 0xb9031480710071000690c2000000000185300800000000280000002c229240200000013000510000000008c29004018910080000070808000e10100000009854308000000002e14022000000001000000008000000100000004c6a884020000001f224290000000004c22124020000001b100310000000006000000080000001c0000003000000044290240000028407006290080000003c4182401515408040062081800000030000000e0000000f12071008000000600000004005344040000001000000030001c202000000140000002a148420000000006000384040007080e5081200c8988403803148031a4210000000001
  | 7, 33 => 0x5803148031062900e00852000500c4000000000400000010380220000000002000000180c01100000000020001c203944248031a421008008510300000010000000100000001000000060010a207802148000000002001511010000000400000010000000200000000000000080000000800000014350c200000000060000001400000028000000400000008000000150a42100415012000000000d893008031220100630812000000000980314803282090000000005000000080031040c000b08080144103c8180400000000180000001a1484201c610a40000000018000000180000004000000000000000f0a8610000000002
  | 7, 34 => 0x80000000400000018000000200000004000000170a4010000000003629884020000001320031006100a201000000058c210804000000100000002c480c402000000080000002104402000000000b9442480000000030000000700000006000000140000002625042000000000a000000100000001000000056098040081200803226490000000004c621240000000022a2a4900b24c820100000004000000080000000c350c200000000080000000b12201006210d2000500440000028404348490000000004000000060000000800000038000000342908402000000201c05100e210d20086a184000041040c0000001a0440200
  | 7, 35 => 0x98d2108071842900e5041200c498840200000005926410080000004ca10240000000008000000300000001000000060000000c00000018000000300000004000000040000003624c4201000000020000000c348690000000004c60144020000000800000018000000100000008411008030062900800000040000000085210800000000180000003000000060000000c0000001000021000021a208000000080000001800000010000000206008800000000100000000000000040000001308649008000000600000002000000110240100000000060000000e0000000800a2081e14802000000000c812008021a8610000000004
  | 8, 0 => 0x24202000000100040080000000020029a202005104040000003800000000018a200003244000062080801011000002c2020000000800030800000000200000006005204040000002000c91010010a20200420404000000180084101000000020000000c00000038000000300014200000000080009080800000060021a2000000840000000010000000600000002004144000009080000000060000000e0020440000868808000a101002a22020000000800000010000000500000006005244040005080000000020010020000000008000b080800c510100212200000484000003080801001000000000400324400000000280000006
  | 8, 1 => 0x192200000384000084880001001000001c20200324400000b0808010110000218202000184000005080000000000021a20200304400000108000085100000000040000000c0084080000801000000000c0000000c00000018000000200000010000000200000002000c41010000000600214400008208000105101000000060040440000a60808000a10100000002000000080064880801451010001420000540404000000180041100000242000032040000000010000e10000000006000000180082080800000030000c202004144000000000000121000000000200204400000708000000005000000080042440400640808010d101
  | 8, 2 => 0x2082000000001c00010800010c1000001c2020003840000000018000210000192200003104040084080800000020000000600210404008208080148101000242020000001400868808000a1000000000a0000000000848800000000200200200000084000000001800000020000000a004244040000001800000030021820200214400000908080105100000242000020440000208800000000300000006000184040064880800000020000420000424404000000080000000000000040052440400a2880800000060002c2020031440400070800000000300014200003104000000001800000070000000600100400000000100000008
  | 8, 3 => 0x60000000c0000001800c8100000000000043040000070800010910000024200000084000080080000841000020220000214404000000100149101002882020043040000000020000610100000006000000080009080000000080002c2020032440000a208080000002000000100000000c006208000000002002a02020054440400000010014d1010001c2000000001c00820808000000300288202000284040062080000000030021a200001004000042880000000020000000c0000000400000010010d1000000000e00048400000508000101100001002000003840000848800010c1010018820000000008008008000040100
  | 8, 4 => 0x208202000484000000001000000010000000c0002840000000018015110100192200000084000000001000c8100000000060000000c00840808000e10000014200000000080000002000000020000000600048404000000100000005002982020043440400a88808000a10100218202000584040000000000121010001c2020000000c00a28808000e10000182200002144000084080000061000000000600300400000b080800c4100000000040010040000000010000e100000000020031040400010800000000800000006000000100000001001041010000000000320404000000180000006002a220200000018000000180000002
  | 8, 5 => 0x212202000000180000000800000020020a2000000001000070808010c1000000000600540404006008000000002000000060021040000a4880800000010002420200314404004008000000002000142000003840400a888080000004001082000040440000000018000000400000006000284000064080800c91010000000e0001840400a80808000000300000008004244040000001000021000020a2020020040000640800014c1010021a202000284040007080000c41000000000400414400000000200000003000802000020440000000010010d100001802000032040000070800000e1000001c2020000000800860800010d100
  | 8, 6 => 0x1902000000000c0000001001451010020a2020000000c0062880000021000000000a0053040400070800000000300014202000000080040080000121010000000a00000008000308080041100000000060042440000800800000a1000029a20200000008008688000002100002182020000001000a80808000e1010000000400534404000708080080100000000040051040400000040000000300190202003044000005080800c410100210200000184000000004001051000010220000000014000000100000007000000080042040000030800000610000190200004044000000003001051000020a20200028404000000200000006
  | 8, 7 => 0x40000001000030800000e10100100200002144000003080800c810000188200004344000020080000c11000000001000324404000000200000005000142020000001c00840800000e1000018a200000184000000001801491010000000600000008000000300000000000242000043040400860800000000200192200004044000042880800000020002c20200310400000508000000001000042000010040000000010000e1000020a20000038404000708080081100001082000000000400000018008510000000000000000200060080000021000018220000314400000000100085101000042000000001c000b08080000003
  | 8, 8 => 0x2a220200000004000508000006100000000060000000000000010015010100000006004344000000000000000020020a2020031040000000018000000000000006005304040064880000401000018a2020032040000070800000e1010001c2020020040000000010000000600000004000284040086080000000040000000200210400008408080002100000000040000001000000008001210100000004000000180082080800851000010a20200000010000000100108101000142020000001c004208080000003000142000000001800000018010c1000020a2000003840400408800010d1010000000400000008000000100000002
  | 8, 9 => 0xa0000001c0003080801041010018a20200048400000000180000005000142000043040400828808000000600000006000284040042880000000040021a2020043040400000018014c10100082200003104000082880000000020010220000100400000708000000003001802000000000800000010000000300192202003244000000001800c8101001922000000000c0000001800c81000000000a000084000001080000000050000000a004244040086080001511010000c200000000080005080000c41010010a20000000014000000180000002000000060000002000640800010010000000006003104040042880800c1100
  | 8, 10 => 0x1c200000000100003080000000050000000c0000000c0000001800000030000000600304400000000180000004000000020000000c0007080000000080021020200200400000000400084101000000040000000800000020010d100000242020010440000a4880800c5101002122000021040000000018000610100200200000584040001080001511010021820000300400004008000006101001802000000000c00000028010510000000004000000080003080000000030000000600038404006408000000002002182000000000c0060080000000030021a200000584040040080000000000020a20000544404000000280081100
  | 8, 11 => 0xc2000000000c0082080000000070010820000324404000508000000002000000080000000c000308080151101000000040002840000050808000a10000024200002044000001080000000020010a2000000000c00030800000000300000006000584040007080800000020021a2000000000800000000000000400000006002144000003080000000020010a202002004000000001000c4101001082000002840400000010010c1000000000400028400000000080000003000000060004840000030800015010100080200000184040000002000c01000010a2000000000800420800000a1010020a20000320404006208080081100
  | 8, 12 => 0xc0000000c00000030000000300000002000484040000002800c410100000006004044000000001800411000001c2020005840400648808000610000000006000184040000001000000020010a202000184000000002000811000018820200420404000000100000003001082020000000c0000003801501010018a202000484040005080801051000000c2000021040000a888080040100000042000002840000050808000610100082200002004000000000000061000010a2000000000c000108000000003001902020000001000090800000e1010000000a004344000000001800000020000000600430400000000180000002
  | 8, 13 => 0x4000000140062080000000030000c2000000000c00070800000000200218200000384040000001800841010000000c0000000c000000100000007001082000001840000030800000000700000004000000000064080000c91010000c202000000080086880000411000018020000000008000508080000003000142000031040000000010000e100000000060003840400868800008010000108202005404040003080000000020001c2020000001800000010000610100000002000284000000001000000030000c20200434400000000100000001000000060002840000a6080801501010010020000104400000000180000003
  | 8, 14 => 0xc2000000000c00000010000a100000000060000001000000028008410100188202000000140000001000000000000420000018400000000280081100000142000000000400070808010c10000000006000000080000000000851000018a202000084000000001000c41010021220200320400000000100084100000142000000000c00050800000a101000142000000000800000010000000400000006000084000020080000000060000c20200028400000308000150101000000040032040400000018010d100000042000000000c00000010000000100082200000184000020880000000030001420000000014000108000084100
  | 8, 15 => 0xc00000010010c1000000000400324404000000100000002000822000000000c00030800000e10100000006000084000000001000000020001420000000000002008000041100
  | 9, 0 => 0x1000000000000000000000000000000000000002000000000000000800000000000000000000004000000000000001000000020000000400000000000000000000002000000000000000000000010000000000000000000000000000001
  | _, _ => 0
def widthAt : Nat → Nat
  | 3 => 44
  | 4 => 54
  | 5 => 64
  | 6 => 74
  | 7 => 84
  | 8 => 94
  | 9 => 84
  | 10 => 74
  | _ => 0
def NN : Nat → Nat
  | 3 => 6
  | 4 => 84
  | 5 => 435
  | 6 => 700
  | 7 => 701
  | 8 => 342
  | 9 => 22
  | 10 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 4
  | 5 => 103
  | 6 => 635
  | 7 => 2304
  | 8 => 979
  | 9 => 26
  | _ => 0
def facts : List SliceFact := [(Restriction11.dom, Restriction11.roots, Restriction11.goal, 9), (Restriction23.dom, Restriction23.roots, Restriction23.goal, 9), (Restriction24.dom, Restriction24.roots, Restriction24.goal, 7), (Restriction25.dom, Restriction25.roots, Restriction25.goal, 7), (Restriction27.dom, Restriction27.roots, Restriction27.goal, 6), (Restriction28.dom, Restriction28.roots, Restriction28.goal, 6), (Restriction29.dom, Restriction29.roots, Restriction29.goal, 6), (Restriction30.dom, Restriction30.roots, Restriction30.goal, 6), (Restriction31.dom, Restriction31.roots, Restriction31.goal, 6)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 588, 10, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xffff000000000000ffff0000, 16)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction11.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction23.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction24.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction25.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction27.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction28.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction29.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction30.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction31.lower⟩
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
private theorem tagChecked_228 : ∀ i, 228 ≤ i → i < 240 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 228 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_240 : ∀ i, 240 ≤ i → i < 252 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_252 : ∀ i, 252 ≤ i → i < 264 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 252 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_264 : ∀ i, 264 ≤ i → i < 276 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_276 : ∀ i, 276 ≤ i → i < 288 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 276 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_288 : ∀ i, 288 ≤ i → i < 300 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_300 : ∀ i, 300 ≤ i → i < 312 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 300 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_312 : ∀ i, 312 ≤ i → i < 324 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_324 : ∀ i, 324 ≤ i → i < 336 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 324 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_336 : ∀ i, 336 ≤ i → i < 348 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_348 : ∀ i, 348 ≤ i → i < 360 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 348 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_360 : ∀ i, 360 ≤ i → i < 372 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_372 : ∀ i, 372 ≤ i → i < 384 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 372 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_384 : ∀ i, 384 ≤ i → i < 396 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_396 : ∀ i, 396 ≤ i → i < 408 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 396 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_408 : ∀ i, 408 ≤ i → i < 420 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_420 : ∀ i, 420 ≤ i → i < 432 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 420 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_432 : ∀ i, 432 ≤ i → i < 444 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_444 : ∀ i, 444 ≤ i → i < 456 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 444 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_456 : ∀ i, 456 ≤ i → i < 468 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_468 : ∀ i, 468 ≤ i → i < 480 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 468 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_480 : ∀ i, 480 ≤ i → i < 492 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_492 : ∀ i, 492 ≤ i → i < 504 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 492 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_504 : ∀ i, 504 ≤ i → i < 516 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_516 : ∀ i, 516 ≤ i → i < 528 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 516 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_528 : ∀ i, 528 ≤ i → i < 540 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_540 : ∀ i, 540 ≤ i → i < 552 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 540 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_552 : ∀ i, 552 ≤ i → i < 564 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_564 : ∀ i, 564 ≤ i → i < 576 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 564 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_576 : ∀ i, 576 ≤ i → i < 588 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 576 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 588 → dat.tagsOK i = true := (range_split (range_split (range_split (range_split (range_split tagChecked_0 (range_split tagChecked_12 tagChecked_24)) (range_split tagChecked_36 (range_split tagChecked_48 tagChecked_60))) (range_split (range_split tagChecked_72 (range_split tagChecked_84 tagChecked_96)) (range_split tagChecked_108 (range_split tagChecked_120 tagChecked_132)))) (range_split (range_split (range_split tagChecked_144 (range_split tagChecked_156 tagChecked_168)) (range_split tagChecked_180 (range_split tagChecked_192 tagChecked_204))) (range_split (range_split tagChecked_216 (range_split tagChecked_228 tagChecked_240)) (range_split tagChecked_252 (range_split tagChecked_264 tagChecked_276))))) (range_split (range_split (range_split (range_split tagChecked_288 (range_split tagChecked_300 tagChecked_312)) (range_split tagChecked_324 (range_split tagChecked_336 tagChecked_348))) (range_split (range_split tagChecked_360 (range_split tagChecked_372 tagChecked_384)) (range_split tagChecked_396 (range_split tagChecked_408 tagChecked_420)))) (range_split (range_split (range_split tagChecked_432 (range_split tagChecked_444 tagChecked_456)) (range_split tagChecked_468 (range_split tagChecked_480 tagChecked_492))) (range_split (range_split tagChecked_504 (range_split tagChecked_516 tagChecked_528)) (range_split (range_split tagChecked_540 tagChecked_552) (range_split tagChecked_564 tagChecked_576))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 6 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 6 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → dat.check 3 i = true := z3_0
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
private theorem z4_24 : ∀ i, 24 ≤ i → i < 36 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_36 : ∀ i, 36 ≤ i → i < 48 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 60 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_60 : ∀ i, 60 ≤ i → i < 72 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 60 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_72 : ∀ i, 72 ≤ i → i < 84 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 72 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 84 → dat.check 4 i = true := (range_split (range_split z4_0 (range_split z4_12 z4_24)) (range_split (range_split z4_36 z4_48) (range_split z4_60 z4_72)))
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
private theorem z5_60 : ∀ i, 60 ≤ i → i < 72 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 60 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_72 : ∀ i, 72 ≤ i → i < 84 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_84 : ∀ i, 84 ≤ i → i < 96 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 84 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 108 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_108 : ∀ i, 108 ≤ i → i < 120 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 108 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_120 : ∀ i, 120 ≤ i → i < 132 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_132 : ∀ i, 132 ≤ i → i < 144 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 132 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 156 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_156 : ∀ i, 156 ≤ i → i < 168 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 156 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_168 : ∀ i, 168 ≤ i → i < 180 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_180 : ∀ i, 180 ≤ i → i < 192 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 180 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 204 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_204 : ∀ i, 204 ≤ i → i < 216 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 204 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_216 : ∀ i, 216 ≤ i → i < 228 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_228 : ∀ i, 228 ≤ i → i < 240 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 228 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 252 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_252 : ∀ i, 252 ≤ i → i < 264 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 252 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_264 : ∀ i, 264 ≤ i → i < 276 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_276 : ∀ i, 276 ≤ i → i < 288 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 276 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 300 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_300 : ∀ i, 300 ≤ i → i < 312 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 300 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_312 : ∀ i, 312 ≤ i → i < 324 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_324 : ∀ i, 324 ≤ i → i < 336 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 324 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 348 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_348 : ∀ i, 348 ≤ i → i < 360 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 348 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_360 : ∀ i, 360 ≤ i → i < 372 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_372 : ∀ i, 372 ≤ i → i < 384 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 372 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 396 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_396 : ∀ i, 396 ≤ i → i < 408 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 396 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_408 : ∀ i, 408 ≤ i → i < 420 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_420 : ∀ i, 420 ≤ i → i < 432 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 420 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 435 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 3 432 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 435 → dat.check 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 z5_12) (range_split z5_24 z5_36)) (range_split (range_split z5_48 z5_60) (range_split z5_72 (range_split z5_84 z5_96)))) (range_split (range_split (range_split z5_108 z5_120) (range_split z5_132 z5_144)) (range_split (range_split z5_156 z5_168) (range_split z5_180 (range_split z5_192 z5_204))))) (range_split (range_split (range_split (range_split z5_216 z5_228) (range_split z5_240 z5_252)) (range_split (range_split z5_264 z5_276) (range_split z5_288 (range_split z5_300 z5_312)))) (range_split (range_split (range_split z5_324 z5_336) (range_split z5_348 (range_split z5_360 z5_372))) (range_split (range_split z5_384 z5_396) (range_split z5_408 (range_split z5_420 z5_432))))))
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
private theorem z6_144 : ∀ i, 144 ≤ i → i < 156 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_156 : ∀ i, 156 ≤ i → i < 168 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 156 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_168 : ∀ i, 168 ≤ i → i < 180 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_180 : ∀ i, 180 ≤ i → i < 192 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 180 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 204 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_204 : ∀ i, 204 ≤ i → i < 216 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 204 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_216 : ∀ i, 216 ≤ i → i < 228 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_228 : ∀ i, 228 ≤ i → i < 240 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 228 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 252 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_252 : ∀ i, 252 ≤ i → i < 264 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 252 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_264 : ∀ i, 264 ≤ i → i < 276 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_276 : ∀ i, 276 ≤ i → i < 288 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 276 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 300 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_300 : ∀ i, 300 ≤ i → i < 312 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 300 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_312 : ∀ i, 312 ≤ i → i < 324 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_324 : ∀ i, 324 ≤ i → i < 336 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 324 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 348 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_348 : ∀ i, 348 ≤ i → i < 360 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 348 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_360 : ∀ i, 360 ≤ i → i < 372 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_372 : ∀ i, 372 ≤ i → i < 384 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 372 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 396 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_396 : ∀ i, 396 ≤ i → i < 408 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 396 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_408 : ∀ i, 408 ≤ i → i < 420 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_420 : ∀ i, 420 ≤ i → i < 432 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 420 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 444 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_444 : ∀ i, 444 ≤ i → i < 456 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 444 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_456 : ∀ i, 456 ≤ i → i < 468 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_468 : ∀ i, 468 ≤ i → i < 480 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 468 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 492 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_492 : ∀ i, 492 ≤ i → i < 504 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 492 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_504 : ∀ i, 504 ≤ i → i < 516 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_516 : ∀ i, 516 ≤ i → i < 528 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 516 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_528 : ∀ i, 528 ≤ i → i < 540 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_540 : ∀ i, 540 ≤ i → i < 552 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 540 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_552 : ∀ i, 552 ≤ i → i < 564 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_564 : ∀ i, 564 ≤ i → i < 576 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 564 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_576 : ∀ i, 576 ≤ i → i < 588 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_588 : ∀ i, 588 ≤ i → i < 600 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 588 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_600 : ∀ i, 600 ≤ i → i < 612 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_612 : ∀ i, 612 ≤ i → i < 624 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 612 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_624 : ∀ i, 624 ≤ i → i < 636 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_636 : ∀ i, 636 ≤ i → i < 648 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 636 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_648 : ∀ i, 648 ≤ i → i < 660 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_660 : ∀ i, 660 ≤ i → i < 672 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 660 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_672 : ∀ i, 672 ≤ i → i < 684 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_684 : ∀ i, 684 ≤ i → i < 696 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 684 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_696 : ∀ i, 696 ≤ i → i < 700 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 4 696 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 700 → dat.check 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_12 z6_24)) (range_split (range_split z6_36 z6_48) (range_split z6_60 z6_72))) (range_split (range_split z6_84 (range_split z6_96 z6_108)) (range_split (range_split z6_120 z6_132) (range_split z6_144 z6_156)))) (range_split (range_split (range_split z6_168 (range_split z6_180 z6_192)) (range_split (range_split z6_204 z6_216) (range_split z6_228 z6_240))) (range_split (range_split (range_split z6_252 z6_264) (range_split z6_276 z6_288)) (range_split (range_split z6_300 z6_312) (range_split z6_324 z6_336))))) (range_split (range_split (range_split (range_split z6_348 (range_split z6_360 z6_372)) (range_split (range_split z6_384 z6_396) (range_split z6_408 z6_420))) (range_split (range_split (range_split z6_432 z6_444) (range_split z6_456 z6_468)) (range_split (range_split z6_480 z6_492) (range_split z6_504 z6_516)))) (range_split (range_split (range_split z6_528 (range_split z6_540 z6_552)) (range_split (range_split z6_564 z6_576) (range_split z6_588 z6_600))) (range_split (range_split (range_split z6_612 z6_624) (range_split z6_636 z6_648)) (range_split (range_split z6_660 z6_672) (range_split z6_684 z6_696))))))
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
private theorem z7_480 : ∀ i, 480 ≤ i → i < 492 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_492 : ∀ i, 492 ≤ i → i < 504 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 492 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_504 : ∀ i, 504 ≤ i → i < 516 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_516 : ∀ i, 516 ≤ i → i < 528 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 516 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_528 : ∀ i, 528 ≤ i → i < 540 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_540 : ∀ i, 540 ≤ i → i < 552 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 540 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_552 : ∀ i, 552 ≤ i → i < 564 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_564 : ∀ i, 564 ≤ i → i < 576 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 564 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 588 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_588 : ∀ i, 588 ≤ i → i < 600 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 588 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_600 : ∀ i, 600 ≤ i → i < 612 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_612 : ∀ i, 612 ≤ i → i < 624 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 612 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_624 : ∀ i, 624 ≤ i → i < 636 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_636 : ∀ i, 636 ≤ i → i < 648 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 636 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_648 : ∀ i, 648 ≤ i → i < 660 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_660 : ∀ i, 660 ≤ i → i < 672 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 660 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 684 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_684 : ∀ i, 684 ≤ i → i < 696 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 684 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_696 : ∀ i, 696 ≤ i → i < 701 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 5 696 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 701 → dat.check 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_12 z7_24)) (range_split (range_split z7_36 z7_48) (range_split z7_60 z7_72))) (range_split (range_split z7_84 (range_split z7_96 z7_108)) (range_split (range_split z7_120 z7_132) (range_split z7_144 z7_156)))) (range_split (range_split (range_split z7_168 (range_split z7_180 z7_192)) (range_split (range_split z7_204 z7_216) (range_split z7_228 z7_240))) (range_split (range_split (range_split z7_252 z7_264) (range_split z7_276 z7_288)) (range_split (range_split z7_300 z7_312) (range_split z7_324 z7_336))))) (range_split (range_split (range_split (range_split z7_348 (range_split z7_360 z7_372)) (range_split (range_split z7_384 z7_396) (range_split z7_408 z7_420))) (range_split (range_split (range_split z7_432 z7_444) (range_split z7_456 z7_468)) (range_split (range_split z7_480 z7_492) (range_split z7_504 z7_516)))) (range_split (range_split (range_split z7_528 (range_split z7_540 z7_552)) (range_split (range_split z7_564 z7_576) (range_split z7_588 z7_600))) (range_split (range_split (range_split z7_612 z7_624) (range_split z7_636 z7_648)) (range_split (range_split z7_660 z7_672) (range_split z7_684 z7_696))))))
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
private theorem z8_336 : ∀ i, 336 ≤ i → i < 342 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 6 336 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 342 → dat.check 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_12 z8_24)) (range_split (range_split z8_36 z8_48) (range_split z8_60 z8_72))) (range_split (range_split z8_84 (range_split z8_96 z8_108)) (range_split (range_split z8_120 z8_132) (range_split z8_144 z8_156)))) (range_split (range_split (range_split z8_168 (range_split z8_180 z8_192)) (range_split (range_split z8_204 z8_216) (range_split z8_228 z8_240))) (range_split (range_split (range_split z8_252 z8_264) (range_split z8_276 z8_288)) (range_split (range_split z8_300 z8_312) (range_split z8_324 z8_336)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_12 : ∀ i, 12 ≤ i → i < 22 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 10 12 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 22 → dat.check 9 i = true := (range_split z9_0 z9_12)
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
  · exact fun i hi => z3 i (Nat.zero_le i) hi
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
def target (x : Fin 7 → Bool) : Bool := (312082571753684404439172531139284877504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.and, [4, 6]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [12, 2]⟩, ⟨.and, [11, 3]⟩, ⟨.and, [14, 0]⟩, ⟨.and, [13, 1]⟩, ⟨.or, [16, 15]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_114442

theorem PEqualNP.Outside.L_meta_114442 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 312082571753684404439172531139284877504 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 312082571753684404439172531139284877504 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 312082571753684404439172531139284877504 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (312082571753684404439172531139284877504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_114442.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 6]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [12, 2]⟩, ⟨.and, [11, 3]⟩, ⟨.and, [14, 0]⟩, ⟨.and, [13, 1]⟩, ⟨.or, [16, 15]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
