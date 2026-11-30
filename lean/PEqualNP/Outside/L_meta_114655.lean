import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114655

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
def dom : Nat := 0xff00ff000000000000000000
def goal : Nat := 0xea00a8000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def pairs : List (Nat × Nat) := [
  (73, 75), (73, 77), (73, 89), (74, 75), (76, 77), (78, 79), (78, 94), (88, 89), (90, 91), (90, 94), (92, 93), (92, 94),
  (72, 75), (72, 77), (72, 79), (72, 89), (72, 91), (72, 93), (72, 94), (73, 95), (74, 95), (76, 95), (78, 95), (88, 95),
  (90, 95), (92, 95), (72, 95)]
def dictW : Nat → Nat
  | 0 => 0xaa00aa000000000000000000aa0000000000000000000000a000a00000000000000000008800880000000000000000005500550000000000000000003300330000000000000000000f000f0000000000000000000000ff000000000000000000
  | 1 => 0xee0000000000000000000000ec00ec000000000000000000e000e0000000000000000000cc00cc000000000000000000cc0088000000000000000000cc0000000000000000000000c800c8000000000000000000c000c0000000000000000000
  | 2 => 0xfa00f0000000000000000000fa0000000000000000000000f800f8000000000000000000f000f0000000000000000000f000a0000000000000000000f00000000000000000000000ee00ee000000000000000000ee00cc000000000000000000
  | 3 => 0xff00f0000000000000000000ff00cc000000000000000000ff00aa000000000000000000ff00a0000000000000000000ff0088000000000000000000ff0000000000000000000000fc00fc000000000000000000fa00fa000000000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xfeffff1abff25ecff9c7c7ff07f
  | 1 => 0x10000e00000000000000000000
  | 2 => 0x20006004000c002000300400060
  | 3 => 0x20006005400da02000301500368
  | 4 => 0x40018008003000ac01b79500368
  | 5 => 0x4c018e080030013006382600c70
  | 6 => 0x7001f00e003e01b807bc2680c77
  | 7 => 0x7c01fe0f403fa1c407c3b800f80
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x8148000a925800c8c6800703b
  | 1 => 0xff7eb7ffee1613fd32197f95129
  | 2 => 0xffab6d3ff42d03feadb4ffc4a60
  | 3 => 0xfff1f89ffdfdefff37397fd5b69
  | 4 => 0xffcdce5ff83903fffffffffdfed
  | 5 => 0xfffdfedffe3f13ffbfbdffe6e72
  | 6 => 0xfffbfdbffe3f13ffbfbdfffffff
  | 7 => 0xfffdfedfff7fb7fffffffffeff6
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0xdd1874b51874d51274d4d874d5d874f51474a3d874d52074d51674d55874d35874ed1864d51c74d51874d61854d65074fc9874d52244e51874
  | 4, 0 => 0xd51834d522c3aea8c51d41a61c29aa31075d668c3aea8c39975461c4bfd51875d51871af75461d754930ebac51875f6a8c3a828c38135461c2a0d5187406a87126a8c38175461c8baa30e55
  | 5, 0 => 0xd51874
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xf0412cb6ec332bd5dfc828dfdfba47dfad2cf2209fe11d6f9f4353058ab2639879c0f4fe76982d6a58784df85569d3204181c9e72522c6a6242bf2b418b573ea0c1a99af0b8719ae0aa4393b
  | 4, 0 => 0xf2e51e25c8bb0048b453ddd593ae1b028f65e7918d3249f9745c5a416c35f7a1657b42a857606f294c930f31455236b3419704b039aee184327ef3c62b56b5602522c6a6251e9b051466726e13818dac03dba00c
  | 5, 0 => 0x2522c6a6
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | _, _ => 0
def widthAt : Nat → Nat
  | 3 => 24
  | 4 => 29
  | 5 => 24
  | _ => 0
def NN : Nat → Nat
  | 3 => 19
  | 4 => 21
  | 5 => 1
  | _ => 0
def CN : Nat → Nat
  | _ => 0
def facts : List SliceFact := []
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 32, 5, 96, widthAt, 1, 32, 0,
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
private theorem tagChecked_24 : ∀ i, 24 ≤ i → i < 32 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 8 24 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 32 → dat.tagsOK i = true := (range_split tagChecked_0 (range_split tagChecked_12 tagChecked_24))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_12 : ∀ i, 12 ≤ i → i < 19 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 7 12 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 19 → dat.check 3 i = true := (range_split z3_0 z3_12)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_12 : ∀ i, 12 ≤ i → i < 21 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 9 12 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 21 → dat.check 4 i = true := (range_split z4_0 z4_12)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 1 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → dat.check 5 i = true := z5_0
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, dat.check s i = true := by
  interval_cases s
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_3 : ∀ i, 3 ≤ i → i < 6 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 3 3 = true)
private theorem rootChecked : ∀ i, 3 ≤ i → i < 6 → dat.root i = true := rootChecked_3
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 6 :=
  dat.lower 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Restriction0
namespace Restriction1
def dom : Nat := 0xff00ff00ff00ff000000000000000000
def goal : Nat := 0xea00e800ea00a8000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(338958310939602478766428906920565800960, 78, 110)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction1
namespace Restriction2
def dom : Nat := 0xffff00000000000000000000
def goal : Nat := 0xeaa800000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def moves : List (Nat × Nat) := [(0xff000000ff000000ff000000ff00, 8)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction0.lower
end Restriction2
namespace Restriction3
def dom : Nat := 0xffff0000ffff00000000000000000000
def goal : Nat := 0xeaaa0000eaa800000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(340277174624079928635746076935438991360, 81, 113)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction2.lower)
end Restriction3
namespace Restriction4
def dom : Nat := 0xffffffff0000000000000000
def goal : Nat := 0xeaa8a8a80000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(78919881707896124284348661760, 81, 89)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction4
namespace Restriction5
def dom : Nat := 0xff00000000000000000000000000
def goal : Nat := 0xe800000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (105, 107), (105, 109), (106, 107), (106, 110), (108, 109), (108, 110), (104, 107), (104, 109), (104, 110), (105, 111), (106, 111), (108, 111),
  (104, 111)]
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
end Restriction5
namespace Restriction6
def dom : Nat := 0xff000000ff000000000000000000
def goal : Nat := 0xe8000000a8000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(5172014448931175958106549077934080, 78, 110)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction5.lower)
end Restriction6
namespace Restriction7
def dom : Nat := 0xffff0000ffff0000000000000000
def goal : Nat := 0xe8a80000a8a80000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(5172014450135379411238308607426560, 102, 110)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction6.lower)
end Restriction7
namespace Restriction8
def dom : Nat := 0xff00ff00000000000000000000000000
def goal : Nat := 0xea00e800000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(338953138925153547590470800371487866880, 105, 121)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction5.lower)
end Restriction8
namespace Restriction9
def dom : Nat := 0xffffffff000000000000000000000000
def goal : Nat := 0xeaaae8a8000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(338958310939602478766428906920565800960, 102, 110)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction8.lower)
end Restriction9
namespace Restriction10
def dom : Nat := 0xffffffffffffffff0000000000000000
def goal : Nat := 0xeaaae8a8eaa8a8a80000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (65, 67), (65, 69), (66, 67), (68, 69), (70, 71), (73, 75), (73, 77), (73, 89), (74, 75), (76, 77), (78, 79), (78, 94),
  (78, 110), (81, 83), (81, 85), (81, 89), (81, 113), (82, 83), (84, 85), (86, 87), (86, 94), (88, 89), (90, 91), (90, 94),
  (92, 93), (92, 94), (97, 99), (97, 101), (97, 113), (98, 99), (100, 101), (102, 103), (102, 110), (105, 107), (105, 109), (105, 121),
  (106, 107), (106, 110), (108, 109), (108, 110), (112, 113), (114, 115), (116, 117), (118, 119), (118, 126), (120, 121), (122, 123), (122, 126),
  (124, 125), (124, 126), (64, 67), (64, 69), (64, 71), (64, 75), (64, 77), (64, 79), (64, 83), (64, 85), (64, 87), (64, 89),
  (64, 91), (64, 93), (64, 94), (64, 99), (64, 101), (64, 103), (64, 107), (64, 109), (64, 110), (64, 113), (64, 115), (64, 117),
  (64, 119), (64, 121), (64, 123), (64, 125), (64, 126), (65, 127), (66, 127), (68, 127), (70, 127), (73, 127), (74, 127), (76, 127),
  (78, 127), (81, 127), (82, 127), (84, 127), (86, 127), (88, 127), (90, 127), (92, 127), (97, 127), (98, 127), (100, 127), (102, 127),
  (105, 127), (106, 127), (108, 127), (112, 127), (114, 127), (116, 127), (118, 127), (120, 127), (122, 127), (124, 127), (64, 127)]
def dictW : Nat → Nat
  | 0 => 0x101010101010101000000000000000000ff00ff55ff55ff000000000000000000ff00ff0fff0fff000000000000000000ff00ff00ff00ff000000000000000000555555005555550000000000000000003333330033333300000000000000000000ffff0000ffff000000000000000000000000ffffffff0000000000000000
  | 1 => 0x50005000500050000000000000000000404040404040404000000000000000003ff03ff03ff03ff0000000000000000030f030f030f030f000000000000000003033333030333330000000000000000030303030303030300000000000000000300030003000300000000000000000002020202020202020000000000000000
  | 2 => 0xccc0ccc0ccc0ccc00000000000000000c0c0c0c0c0c0c0c00000000000000000c000c000c000c0000000000000000000a0a0a0a0a0a0a0a00000000000000000a000a000a000a0000000000000000000808080808080808000000000000000005ff05ff05ff05ff000000000000000005050505050505050000000000000000
  | 3 => 0x113311331133113300000000000000001111555511115555000000000000000011113333111133330000000000000000111111111111111100000000000000000f0f0f0f0f0f0f0f00000000000000000f0f0f0f0a0a0a0a00000000000000000f000f000f000f0000000000000000000e0e0e0e0e0e0e0e0000000000000000
  | 4 => 0x2a2a2a2a2a2a2a2a000000000000000022aa22aa22aa22aa0000000000000000222222222222222200000000000000001f1f1f1f1f1f1f1f0000000000000000151515151515151500000000000000001313131313131313000000000000000011ff11ff11ff11ff000000000000000011551155115511550000000000000000
  | 5 => 0x33ff33ff33ff33ff000000000000000033333333777777770000000000000000333333333f3f3f3f00000000000000003333333333333333000000000000000033333333303030300000000000000000333300003333000000000000000000003300330033003300000000000000000030303030303030300000000000000000
  | 6 => 0x4444444444444444000000000000000044004400440044000000000000000000404040404040404000000000000000003fff3fff3fff3fff00000000000000003f3f3f3f3f3f3f3f00000000000000003f003f003f003f0000000000000000003c3c3c3c3c3c3c3c000000000000000037373737373737370000000000000000
  | 7 => 0x5555555550505050000000000000000055550000555500000000000000000000550055005f005f000000000000000000550055005500550000000000000000005454545454545454000000000000000050f050f050f050f00000000000000000505050505050505000000000000000004c4c4c4c4c4c4c4c0000000000000000
  | 8 => 0x5f005f005f005f0000000000000000005a5a5a5a5a5a5a5a0000000000000000575757575757575700000000000000005700570057005700000000000000000055ff55ff55ff55ff000000000000000055ff55ff0000000000000000000000005555555577777777000000000000000055555555555555550000000000000000
  | 9 => 0x77777777000000000000000000000000777700007777000000000000000000007700770077007700000000000000000070f070f070f070f00000000000000000707070707070707000000000000000005f5f5f5f5f5f5f5f00000000000000005f5f5f5f0000000000000000000000005f5f00005f5f00000000000000000000
  | 10 => 0x888800008888000000000000000000008800880088008800000000000000000080808080808080800000000000000000800080008000800000000000000000007f7f7f7f7f7f7f7f00000000000000007f007f007f007f00000000000000000077ff77ff77ff77ff000000000000000077777777777777770000000000000000
  | 11 => 0xa5a5a5a5a5a5a5a50000000000000000a2a2a2a2a2a2a2a20000000000000000a0a0a0a0a0a0a0a00000000000000000a0a0a0a0808080800000000000000000a000a000a000a00000000000000000008c8c8c8c8c8c8c8c000000000000000088ff88ff88ff88ff000000000000000088888888888888880000000000000000
  | 12 => 0xaa00aa00880088000000000000000000aa000000aa0000000000000000000000a8a8a8a8a8a8a8a80000000000000000a8a8a0a0a8a8a0a00000000000000000a8a88888a8a888880000000000000000a8a0a8a0a8a0a8a00000000000000000a888a888a888a8880000000000000000a800a800a800a8000000000000000000
  | 13 => 0xaaaaaaaaa0a0a0a00000000000000000aaaaaaaa888888880000000000000000aaaaa8a8aaaaa8a80000000000000000aaaa8888aaaa88880000000000000000aaaa0000aaaa00000000000000000000aaa0a0a0aaa0a0a00000000000000000aa888888aa8888880000000000000000aa00aa00aa00aa000000000000000000
  | 14 => 0xb3b3b3b3b3b3b3b30000000000000000afafafafafafafaf0000000000000000afaaafaaafaaafaa0000000000000000af0faf0faf0faf0f0000000000000000af00af00af00af000000000000000000aeaeaeaeaeaeaeae0000000000000000abababababababab0000000000000000aaaaaaaaaaaaaaaa0000000000000000
  | 15 => 0xc0c0c0c0c0c0c0c00000000000000000c0c0c0c0808080800000000000000000c0c00000c0c000000000000000000000c000c000c000c0000000000000000000bfbfbfbfbfbfbfbf0000000000000000bbffbbffbbffbbff0000000000000000bbbbbbbbbbbbbbbb0000000000000000bbbb3333bbbb33330000000000000000
  | 16 => 0xcc00cc00880088000000000000000000cc000000cc0000000000000000000000c8c8c8c8c8c8c8c80000000000000000c8c8c0c0c8c8c0c00000000000000000c888c888c888c8880000000000000000c800c800c800c8000000000000000000c3c3c3c3c3c3c3c30000000000000000c300c300c300c3000000000000000000
  | 17 => 0xccccccccc8c8c8c80000000000000000ccccccccc0c0c0c00000000000000000cccccccc888888880000000000000000cccc0000cccc00000000000000000000ccc8c8c8ccc8c8c80000000000000000ccc0c0c0ccc0c0c00000000000000000cc888888cc8888880000000000000000cc00cc00cc00cc000000000000000000
  | 18 => 0xcfcf0000cfcf00000000000000000000cfcccfcccfcccfcc0000000000000000cf0fcf0fcf0fcf0f0000000000000000cf00cf00cf00cf000000000000000000ce00ce00ce00ce000000000000000000cdcdcdcdcdcdcdcd0000000000000000cdcccdcccdcccdcc0000000000000000cccccccccccccccc0000000000000000
  | 19 => 0xdd55dd55dd55dd550000000000000000dcdcdcdcdcdcdcdc0000000000000000d5d5d5d5d5d5d5d50000000000000000d0d0d0d0d0d0d0d00000000000000000cfffcfffcfffcfff0000000000000000cfcfcfcfcfcfcfcf0000000000000000cfcfcfcf000000000000000000000000cfcf0f0fcfcf0f0f0000000000000000
  | 20 => 0xe0e0e0e0e0e0e0e00000000000000000e0e0a0a0e0e0a0a00000000000000000e0e00000e0e000000000000000000000e0c0e0c0e0c0e0c00000000000000000e0a0e0a0e0a0e0a00000000000000000e000e000e000e0000000000000000000df00df00df00df000000000000000000dddddddddddddddd0000000000000000
  | 21 => 0xeaeac0c0eaeac0c00000000000000000eaea0000eaea00000000000000000000eac0eac0eac0eac00000000000000000eaaaeaaaeaaaeaaa0000000000000000ea00ea00ea00ea000000000000000000ea00c000ea00c0000000000000000000e8e8e8e8e8e8e8e80000000000000000e8a8e8a8e8a8e8a80000000000000000
  | 22 => 0xee00cc00ee00cc000000000000000000ecececececececec0000000000000000ececccccececcccc0000000000000000ececa0a0ececa0a00000000000000000eccceccceccceccc0000000000000000ec00ec00ec00ec000000000000000000eaeaeaeaeaeaeaea0000000000000000eaeaeaea000000000000000000000000
  | 23 => 0xeeccaa00eeccaa000000000000000000eeaaeeaaeeaaeeaa0000000000000000eeaaeeaa000000000000000000000000eeaacc00eeaacc000000000000000000eeaa0000eeaa00000000000000000000ee88ee88ee88ee880000000000000000ee00ee00ee00ee000000000000000000ee00ee00000000000000000000000000
  | 24 => 0xeeeeeeee000000000000000000000000eeeecccceeeecccc0000000000000000eeeecccc000000000000000000000000eeeeaaaaeeeeaaaa0000000000000000eeee8888eeee88880000000000000000eeee0000eeee00000000000000000000eecceecceecceecc0000000000000000eecccccceecccccc0000000000000000
  | 25 => 0xf0a0f0a0e0a0e0a00000000000000000f000f000f000f0000000000000000000f000f000c000c0000000000000000000efefefefefefefef0000000000000000ef00ef00ef00ef000000000000000000eeeeeeeeeeeeeeee0000000000000000eeeeeeeeeaeaeaea0000000000000000eeeeeeee888888880000000000000000
  | 26 => 0xf2f2f2f2f2f2f2f20000000000000000f1f5f1f5f1f5f1f50000000000000000f1f1f1f1f1f1f1f10000000000000000f0f0f0f0f0f0f0f00000000000000000f0f0f0f0e0e0e0e00000000000000000f0f0f0f0c0c0c0c00000000000000000f0f0f0f0a0a0a0a00000000000000000f0f00000f0f000000000000000000000
  | 27 => 0xf5f55555f5f555550000000000000000f5f0f5f0f5f0f5f00000000000000000f500f500f500f5000000000000000000f3f3f3f3f3f3f3f30000000000000000f3f3f3f3000000000000000000000000f3f30000f3f300000000000000000000f3f0f3f0f3f0f3f00000000000000000f300f300f300f3000000000000000000
  | 28 => 0xf8f8f0f0f8f8f0f00000000000000000f8f80000f8f800000000000000000000f8f0f8f0f8f0f8f00000000000000000f888f888f888f8880000000000000000f800f800f800f8000000000000000000f7f7f7f7f7f7f7f70000000000000000f5fff5fff5fff5ff0000000000000000f5f5f5f5f5f5f5f50000000000000000
  | 29 => 0xfaaa0000faaa00000000000000000000faa0faa0faa0faa00000000000000000fa00fa00fa00fa000000000000000000fa00fa00ea00ea000000000000000000fa00f000fa00f0000000000000000000fa00aa00fa00aa000000000000000000fa000000fa0000000000000000000000f8f8f8f8f8f8f8f80000000000000000
  | 30 => 0xfafaa0a0fafaa0a00000000000000000fafa0000fafa00000000000000000000faf8f8f8faf8f8f80000000000000000faf0faf0faf0faf00000000000000000faf0f0f0faf0f0f00000000000000000faaafaaafaaafaaa0000000000000000faaafaaafa0000000000000000000000faaafaaa000000000000000000000000
  | 31 => 0xfafafafafafafafa0000000000000000fafafafafa0000000000000000000000fafafafaf8f8f8f80000000000000000fafafafac8c8c8c80000000000000000fafafafac8c800000000000000000000fafafafa000000000000000000000000fafaf0f0fafaf0f00000000000000000fafaf0f0000000000000000000000000
  | 32 => 0xfcfcf0f0fcfcf0f00000000000000000fcfcccccfcfccccc0000000000000000fcfc0000fcfc00000000000000000000fcf0fcf0fcf0fcf00000000000000000fcccfcccfcccfccc0000000000000000fcccf000fcccf0000000000000000000fc00fc00fc00fc000000000000000000fc00f000fc00f0000000000000000000
  | 33 => 0xfeaafeaafeaafeaa0000000000000000fe00fe00fe00fe000000000000000000fe00fc00fe00fc000000000000000000fe00ee00fe00ee000000000000000000fdfdfdfdfdfdfdfd0000000000000000fcfcfcfcfcfcfcfc0000000000000000fcfcfcfcf8f8f8f80000000000000000fcfcfcfca8a8a8a80000000000000000
  | 34 => 0xfefefefe000000000000000000000000fefefcfcfefefcfc0000000000000000fefefafafefefafa0000000000000000fefe0000fefe00000000000000000000fefcfefcfefcfefc0000000000000000fef0fef0fef0fef00000000000000000feeefeeefeeefeee0000000000000000feccfeccfeccfecc0000000000000000
  | 35 => 0xff00ff00ff00ff000000000000000000ff00ff00fa00fa000000000000000000ff00ff00f000f0000000000000000000ff00ff00ee00ee000000000000000000ff00ff00cc00cc000000000000000000ff00ff00aa00aa000000000000000000ff000000ff0000000000000000000000fefefefefefefefe0000000000000000
  | 36 => 0xff88ff88ff88ff880000000000000000ff80ff80ff80ff800000000000000000ff555555ff5555550000000000000000ff30ff30ff30ff300000000000000000ff11ff11ff11ff110000000000000000ff0f0f0fff0f0f0f0000000000000000ff0cff0cff0cff0c0000000000000000ff05ff05ff05ff050000000000000000
  | 37 => 0xffccccccffcccccc0000000000000000ffc0c0c0ffc0c0c00000000000000000ffaaffaaffa0ffa00000000000000000ffaaffaafaaafaaa0000000000000000ffaaaaaaffaaaaaa0000000000000000ffa8ffa8ffa8ffa80000000000000000ffa0ffa0ffa0ffa00000000000000000ffa0a0a0ffa0a0a00000000000000000
  | 38 => 0xffff0000eeee00000000000000000000ffff0000ee0000000000000000000000fffcfcfcfffcfcfc0000000000000000fff0fff0faf0faf00000000000000000fff0f0f0fff0f0f00000000000000000ffeeeeeeffeeeeee0000000000000000ffccffccfcccfccc0000000000000000ffccffcceecceecc0000000000000000
  | 39 => 0xffff8800ffff88000000000000000000ffff8080ffff80800000000000000000ffff3030ffff30300000000000000000ffff1111ffff11110000000000000000ffff0c0cffff0c0c0000000000000000ffff0505ffff05050000000000000000ffff0000ffff00000000000000000000ffff0000fafa00000000000000000000
  | 40 => 0xffffffff000000000000000000000000fffffcfcfffffcfc0000000000000000fffff0f0fffff0f00000000000000000ffffccccffffcccc0000000000000000ffffccccffff88880000000000000000ffffa8a8ffffa8a80000000000000000ffffa0a0ffffa0a00000000000000000ffff8888ffff88880000000000000000
  | 41 => 0xffffffff555555550000000000000000ffffffff555500000000000000000000ffffffff333333330000000000000000ffffffff330033000000000000000000ffffffff303030300000000000000000ffffffff111111110000000000000000ffffffff0c0c0c0c0000000000000000ffffffff050505050000000000000000
  | 42 => 0xffffffffaa0000000000000000000000ffffffffa8a8a8a80000000000000000ffffffffa0a0a0a00000000000000000ffffffffa000a0000000000000000000ffffffff888888880000000000000000ffffffff888800000000000000000000ffffffff880088000000000000000000ffffffff808080800000000000000000
  | 43 => 0xffffffffcccccccc0000000000000000ffffffffcccc00000000000000000000ffffffffcc0000000000000000000000ffffffffc8c800000000000000000000ffffffffc0c0c0c00000000000000000ffffffffc0c000000000000000000000ffffffffaaaaaaaa0000000000000000ffffffffaa00aa000000000000000000
  | 44 => 0xfffffffffa0000000000000000000000fffffffff8f8f8f80000000000000000fffffffff0f0f0f00000000000000000fffffffff0f000000000000000000000fffffffff000f0000000000000000000ffffffffeeeeeeee0000000000000000ffffffffecec00000000000000000000ffffffffe0e0e0e00000000000000000
  | 45 => 0xffffffffff0000000000000000000000fffffffffcfcfcfc0000000000000000fffffffffcfc00000000000000000000fffffffffafafafa0000000000000000fffffffffa00fa000000000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x8fdc3bbbffffff83fe3c03c3e390b542aafffffff0173970178bae03f80ffffffffe007ffe000fffc000ffffffffffc000003ffffff
  | 1 => 0x91004003ffffff84200004000011e3fff7fffffff07c07fffffc7e3c7bf3fffffffe0f80fe7ff0ffc78f1e1fffffffc1f01fc1fe01f
  | 2 => 0x91aa4557ffffff8439cb843c5d72244888fffffff084387087838c40810100000000100700100070001102220000000000e1c01e0e3
  | 3 => 0x3040c0800000001c06001c0020044891110000000308c0830804127cf9f1fffffffe1f87fe1ff07fc9932627ffffffc230e3c23e0e7
  | 4 => 0x2000400000000001c000001c0000000000000000000000000002fd7bf2fffffffe7f98fe7ff08fd9a26445ffffffce33020e20104
  | 5 => 0x2a54a8a80000001b46341b4022844891110000000308c08308041081020200000000601800600080001102220000000000e1c01e0e3
  | 6 => 0xb366cccfffffff9c67c79c7c3ce66cc088800000038cf8f007838cc1830300000000701f007000f0113346660000000c23e3cc3e1e7
  | 7 => 0xd58b5517ffffffe4b80be4bc417abbaa777ffffffc97c78c907c7356ad455fffffff92e72f920175eac4a889fffffff25c043240208
  | 8 => 0xf7cdd99bfffffffcfe0c7cc0619ab56aaafffffffc97397c978baf7e7df4ffffffff9fe0ff9ff10fefcebc9dfffffff3fc1e33e021c
  | 9 => 0x2204440000000001c3803c1c600440888000000000387007838c0088111000000000070e00f071fbf7eeeffffffffe7fe7fe7e3ef
  | 10 => 0x55ab111000000064b9cbe080410aa02a800000000c94000c9780014285050000000190670190017022448888000000304c043040208
  | 11 => 0xdfbf7d7fffffffe7f9ffe7fc5ffab57ffffffffffc97397fffffff56af777fffffff92e72ff3f1f7ead5aaabfffffff25ce5f25e2eb
  | 12 => 0xf7efdddffffffffcffcffcfc7dee1c38380000000f83f80f800f819b366660000001e37831e301867bf7eeeffffffffe7fe7fe7e3ef
  | 13 => 0x2a54aaa80000001b46341b43a2840810500000000300c003007400204088800000000c00c00c0e087ffffefffffffffffffffffe3ff
  | 14 => 0x6eddbbb80000007bde3c7bc3e3899326660000000c73070c7078613264ccc00000018e60e18e0f0c152a55540000000da31a0da1d14
  | 15 => 0x7fdd33300000007ffe3c6383c30fe03f000000000ffc000ff80001c3070f00000001f07801f00ff03860e1c00000003e0f003e01f00
  | 16 => 0xffdfffbffffffffffe3fffffe3effbc0000000000fffc7f0000003ff77fffffffffffff8f1ffffffffeefdddffffffffff1e3fe1f1c
  | 17 => 0x70e1c3c00000007c1fc07c03fc099766ee8000000c733f7c77fbefffffffffffffffffffffffffffb870e1e00000003e0fe03e01fe0
  | 18 => 0x4c9933300000006398386383c31ffffffffffffffffffffffffffdfff80000000001fffffe0000003f80fe000000003ff0003ffe000
  | 19 => 0x7ffe00000000007fffff8000000fe03f800000000ffc000fff8001c3870f00000001f07f01f00ff0264c999800000031cc1c31c1e18
  | 20 => 0xffffffffffffffffffffffffffee1c38780000000f83f80f807f83fffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 21 => 0x0
  | 22 => 0x44891110000000308c0830804123c78f0fffffffe0f80fe0ff00f800000000000000000000000000
  | 23 => 0xb344c88bffffff9c66041c4020800440888000000000387007838c00000000000000000000000000000000000000000000000000000
  | 24 => 0x0
  | 25 => 0x2000000000000001c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 26 => 0x400000000000000003c00000000000000000000000000000000000000000000000000000000001000200000000000e000000e0
  | 27 => 0x2200000000000001c380000000044000000000000038700000000000100000000000000000f00000000200000000000000001e000
  | 28 => 0x3060c0c00000001c07c01c003c044cd1998000000308f8f30f879e4489111ffffffe10870e10f071801102220000000000e1c01e0e3
  | 29 => 0xd5ab5557ffffffe4b9cbe4bc5d766cd999fffffff38cf8f38f879cc18b1310000000701f0e70f0f1d9b36667ffffffce33e3ce3e1e7
  | 30 => 0xf7efdddffffffffcffcffcfc7dfbf7efaffffffffcff3ffcff8bff56ad555fffffff92e72f92f175ead5aaabfffffff25ce5f25e2eb
  | 31 => 0x81022200000000300300303820102000000000000600600000000200080000000000c00000c0000000001000000000000000001c00
  | 32 => 0x200000000000000000380000000400000000000000000700264c9999ffffffe1c87ce1cfe79881021200000000200e00201ce0
  | 33 => 0x204000000000001806000000000400100000000003000003000000204088800000000c00c00c0e08040811100000000180180181c10
  | 34 => 0x2810a2200000001b00301b0382050214440000000360060360704080020000000000600000600000102041400000000c03000c01d00
  | 35 => 0x2a5422200000001b4634030382054a84440000000368c680607040a95000000000006d18d0000000150054000000000da0000da0000
  | 36 => 0x206082c00000001807c01803bc176a9d557ffffff3ecc683e87450e953aaa00000007d18d07d0e8a152a55540000000da31a0da1d14
  | 37 => 0x3b00ec000000001f60001f7c00074e9d5d00000003e8fe83e877d2cd9b3b3ffffffe719f1e71fef3983061600000000e03e00e01de0
  | 38 => 0xbf7efeffffffff9fe7ff9fffbff76eddddfffffff3ecfef3eff7dcedd800000000007d9fde0000005db37667ffffffcfb3e3cfbe1e7
  | 39 => 0xffddfbbbfffffffffe3c7fc3e38ddbb7770000000f7bc78f787c73ff77eeeffffffffff8f1ff0f8e264c999800000031cc1c31c1e18
  | 40 => 0x2000000000000000003800000004000000000000000007001c3870f00000001f07f01f00ff07feefdddffffffffff1e3fe1f1c
  | 41 => 0x81022200000000300300303820100040000000000600000600000200080000000000c00000c0000040811100000000180180181c10
  | 42 => 0x2002400000000001c000039c0000004000000000000000007000204088800000000c00c00c0e08000001000000000000000001c00
  | 43 => 0x8102620000000030030033f82010004800000000060000067800020c089800000000c07c00c0e78001103220000000000e1c01fce3
  | 44 => 0x2a54aaa80000001b46341b43a2840810500000000300c00300740020c899900000000c07ce0cfe79841900000000000180f9c000000
  | 45 => 0x204082800000001806001803a0054a95550000000368c683687450a952aaa00000006d18d06d0e8a150054000000000da0000da0000
  | 46 => 0x20008400000000180000183c00040c10580000000300f80300778081820b00000000601f00600ef0103000000000000c03e00000000
  | 47 => 0x2a20a8400000001b41c01b401c040c50d88000000300f87307f78c81880000000000601f0e000000102043400000000c03000c1fd00
  | 48 => 0x2a00ac000000001b40001b7c0005401580000000036800036f8000a9d2aba00000006d1fd06d0efa152a55540000000da31a0da1d14
  | 49 => 0x2a7600000000001b47f7800000054a95d50000000368c6836ff450a95000000000006d18d0000000151156220000000da0e1cdbe0e3
  | 50 => 0x3060c2c00000001c07c01c03bc054ed5dd8000000368fef36ff7dca9d899900000006d1fde0cfe79953b00000000000da3fbc000000
  | 51 => 0x40800200000000601800000380081020600000000c03000c00780102000800000001806000000e005dbb7777ffffffcfb3fbcfbfdf7
  | 52 => 0x4c982220000000639838030382099304440000000c730700607041326000000000018e60e00000002600980000000031c00031c0000
  | 53 => 0x4cbb37740000006399fbe3bfdf7bf3af677ffffffcff078cf878737665cccfffffff9ee0e19e0f0c264c999800000031cc1c31c1e18
  | 54 => 0x5dba000000000067b9fb8000000ba02e800000000cf4000cf7800172e5cdc00000019e67e19e0f7c2850a1a0000000320ce03201ee0
  | 55 => 0xffddfbbbfffffffffe3c7fc3e38f9b3e760000000ff3c70ff07c61c3070e00000001f07801f00f806eddbbbbfffffff3dcfdf3dfefb
  | 56 => 0x408103000000006018006003c01fffffffffffffffffffffffffffff7ffefffffffffff8ffffff8fffeefdddffffffffff1e3fe1f1c
  | 57 => 0x4c9933300000006398386383c3098026000000000c70000c7000013264ccc00000018e60e18e0f0c20408180000000300c003001e00
  | 58 => 0x408103000000006018006003c0080420080000000c00380c00038100040000000001800001800000264c999800000031cc1c31c1e18
  | 59 => 0x40010400000000600000603c00081420680000000c03380c007b8102840d00000001806701800f7020500120000000300ce00001ce0
  | 60 => 0x4c9933300000006398386383c3081460e88000000c03387c07fb8d028c000000000180670f80000020510000000000300ce1c000000
  | 61 => 0x4c01340000000063800063bc00098026800000000c70000c7780013264ccc00000018e60e18e0f0c265c99b800000031ccfc31c1ef8
  | 62 => 0x4cba20000000006399fb830000099740000000000c733f700000013264dcc00000018e60e18eff0c264c000000000031cc1c0000000
  | 63 => 0x4cbb37740000006399fbe3bfdf699760000000000c733f7c00000132ecccc00000018e67ef8e0f0c265d111000000031ccfdc181c10
  | 64 => 0x6ad5aba80000007b5e347b43e28d5035600000000f6b000f68780183060e00000001e07801e00f803040c1800000003c0c003c01e00
  | 65 => 0x6e99bb300000007bd8387bc3c30dcab7550000000f78c68f787451b806e000000001ef0001ef0000366cd9d80000003dcf1c3dc1f18
  | 66 => 0xffddfbbbfffffffffe3c7fc3e38ddbb7770000000f7bc78f787c71bb74ccc0000001ef78f18e0f0c376e00000000003def1e0000000
  | 67 => 0x60e387c4000000781fc3f83ffc6c1c30780000000f03f80f007f8183060e00000001e07801e00f803030c1600000003c03e03c01de0
  | 68 => 0x6efdbbf80000007bdffc7bc3ff8d9f367e0000000f73ff0f707fe1abdebfb0000001ed7fdfedfffbb57ad5f40000003daffa3da1ff4
  | 69 => 0x6efe00000000007bdfff8000000ddbb7f70000000f7bc78f7ffc71baeefdd0000001ef67efefff7db700de000000003de0003dfe000
  | 70 => 0x70e082800000007c1fc01803a00e1c00080000000f83f800000381c0070000000001f00001f00000377fdffe0000003deffffdfffff
  | 71 => 0x70e1c3c00000007c1fc07c03fc0e1c20680000000f83f80c007b81c3840c00000001f07f01800f00387041600000003e0fe00c01de0
  | 72 => 0xf5e9d3d3fffffffcbfc87c83fd1e6cf999ffffffff8cf8ff8f879dcb972f20000001f17f11f10ff279f2e5e5fffffffe3fe23e21fe4
  | 73 => 0x70e1c3c00000007c1fc07c03fc0e1c38780000000f83f80f807f83ff77eeeffffffffff8f1ff0f8e3a74e9e80000003e4fe43e41fe8
  | 74 => 0x7023c4440000007c01c3fc3c1c6e1c38780000000f83f80f807f81c3870f00000001f07f01f00ff03800e0000000003e00003e00000
  | 75 => 0x7a55eaa80000007f46347f43a28f023c440000000fe0060fe07041c38f0f00000001f07f0ff00ff0387183a20000003e0fe1f01fee3
  | 76 => 0x7c99f3300000007f98387f83c30f4efddd8000000fe8feffeff7ddebd6aea0000001fd7fd1ed0f8a3d7a55740000003faffa0da1df4
  | 77 => 0x7f00ac000000007fe0001b7c000fe010000000000ffc0003000001fb77eee0000001ff78f1ff0f8e3e7c99b80000003fcffc31c1ef8
  | 78 => 0x7f45fc880000007fe6047ffc209fe8bf917ffffffffcc08fff8411fc07f000000001ff8001fff0003f809a000000003ff00031de000
  | 79 => 0x7f01fc000000007fe0007ffc000fe03f800000000ffc000fff8001fe27f440000001ffe021fff1047fc4fe89fffffffffc043ffe208
  | 80 => 0x7f55fc000000007fe6347ffc000fe03f800000000ffc000fff8001fc07f000000001ff8001fff0003f80fe000000003ff0003ffe000
  | 81 => 0x7ffe00000000007fffff8000000ffbbff70000000fffc78ffffc71fe67fcc0000001ffe0e1ffff0c3faaff540000003ff31a3fffd14
  | 82 => 0x7fff11100000007fffffe080411fffea227ffffffffffffc900821fffa2220000001fffffe6100827fff6445ffffffffffffce20104
  | 83 => 0xfffffbbbffffffffffffffc3e38fffff000000000ffffffff80003fffd555fffffffffffff92f175bfffa0a00000003ffffff2002e0
  | 84 => 0x7ffe00000000007fffff8000000fffc0000000000ffffff0000001fff80000000001fffffe0000003fff00000000003fffffc000000
  | 85 => 0x7ffe00000000007fffff8000000fffc0000000000ffffff0000001fff80000000001fffffe0000003fff00000000003fffffc000000
  | 86 => 0x7ffe22200000007fffff8303820fffc4000000000ffffff0600001fff81110000001fffffe00f071bfff00200000003fffffc0000e0
  | 87 => 0x7ffeaaa80000007fffff9b43a28fffd5000000000ffffff3680001fffa0000000001fffffe6000003fff10000000003fffffc180000
  | 88 => 0x7fff03000000007fffffe003c00fffd5dd8000000ffffff36ff7ddfffaa000000001fffffe6d00003fff11100000003fffffc181c10
  | 89 => 0x7fff00000000007fffffe000000fffe6660000000ffffffc707861fffcccc0000001ffffff8e0f0c3fff98000000003ffffff1c0000
  | 90 => 0x7fffbbb80000007ffffffbc3e38ffff7000000000fffffff780001fffcddd0000001ffffff8eff7dbfff81a00000003ffffff001ee0
  | 91 => 0x3fffe0000000003ffffffe00000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x200000014200002000000000002a40920151160150928000000000fc07e007bf6000bbf800000000007ffc000003feefff
  | 1 => 0x78f1c703c03fa7da07c00000000f1cf9e07807e37f0df800000001e3871c0f00fc0f601f
  | 2 => 0x45210904298b043059400000000880200084204086020000000001000400100400104040000000002200800210810218080
  | 3 => 0x1f1c78e17847e17f04f80000000260890423083423a085
  | 4 => 0xc083040c03400c1034000000001112449108489108849400000000f1c38e07807e07b00f800000000000000000000000000
  | 5 => 0xa8d2a6894254894426a00000001112449108489108849400000002020810200900200090000000006649924631a3463a1a5
  | 6 => 0xcc93248c63468c7434a0000000199264918c68d18e869400000003020c10300d003040d0000000006649924631a3463a1a5
  | 7 => 0x14204100a00b00a801400000000040000002840000400000000000048024002224000125000000000000000000000000000
  | 8 => 0x880200084204086020000000000f1c38e07807e07b00f800000000000000000000000000
  | 9 => 0x1ddb76dacebcfacfc7de00000002faebd74bd33f4bf8b7c0000000554952492a62c92e165000000006649924631a3463a1a5
  | 10 => 0x155244924a98b20a849400000002a80a8049420449702000000000504142090260090416000000000889224904444904424a
  | 11 => 0x17d75eba5e99fa5fc5be00000002aa5a92495316ed72b2800000005549db692a62cb3f1f780000000aa92a49254c5925c2ca
  | 12 => 0x1ddb76dacebcfacfc7de00000003830e185817805820f800000000666d9b6a32b36a331b780000000aa92a49254c5925c2ca
  | 13 => 0x2020800521420520300000000004041000a42840a40600000000008082001485081480c0000000000fefbf7d6f5efd6fe3ff
  | 14 => 0x202080052142052030000000000464d186a72872a71606800000008082001485081480c0000000001454d126d2b326d23925
  | 15 => 0x2020800521420520300000000004001000a40000a40200000000008082c11485081784cd000000001010400290a102901800
  | 16 => 0x23e78e3d3f43fd3ef03e000000047ce000a7e87f004400000000008083525485081da6d6500000001010400290a102901800
  | 17 => 0x2c28b045e17605e13340000000059d3649bceecdbcee6940000000918240158d48958cc40000000012104802b0a902b09880
  | 18 => 0x3132c49729ca9728b494000000059d3649bceecdbcee6940000000b3a400179dd9a008800000000016605902f30812f3a880
  | 19 => 0x357200076bdab002200000000006a81a80ed4204ed722000000000d0c3421d87681d84d600000000199b665b9ce5cb9c5a5a
  | 20 => 0x3dfbf6dfeffeffeff7de00000007871e18fc3fc0fc26f800000000dfdf7afdff6ffdffd6f80000001ab96a4bb5ed5bb5daca
  | 21 => 0xfffffffca802a00940000944001fffffff90104281004801001483fffffff08102480400400402087ffffffe0000080000000000400
  | 22 => 0xfffffffd0104182008802000c81fffffff951a56d1284a912894d7fffffff2f3cbde27897e27b29ffffffffe54695b44a12a44a2535
  | 23 => 0xfffffffd3164db2188992188cb5fffffffaeacbb64b53364b71b6bfffffff4c5936c86226486232d7ffffffe98b04910c44c8080410
  | 24 => 0xfffffffdb8d6f6a9c254a9cca6bfffffffb63cdbe5315b25311debfffffff6a75afaa52b52a513bafffffffec0c30e1405601400760
  | 25 => 0xfffffffdc182142c0bc00800a41fffffffb800e005802005820203fffffff6e7dbfea72b76a733bffffffffedcb37d94e44c94e665a
  | 26 => 0xfffffffdfc07e02de1022dfc101fffffffbe2cfb65b13325b31b6bfffffff7a35edab50d52b552dafffffffee0c38e1605e016087e0
  | 27 => 0xfffffffdfdf4db2debdfa1a8cb5fffffffbfbe56d5bd7bf12c94d7fffffff7f7dffeb7af7eb7f3fffffffffefe6bfb56f1ab56fe5b5
  | 28 => 0xfffffffdc1871c2c0bc02c10fc1fffffffbfbefff5bd7bf5bf9ffffffffff7f7dffeb7af7eb7f3fffffffffefefbffd6f5efd6fe7ff
  | 29 => 0xfffffffd7565db25a99b25b8db5fffffffbfbefff5bd7bf5bf9ffffffffff7f7dffeb7af7eb7f3fffffffffee6cb9e5635e3563a7e5
  | 30 => 0xfffffffdfdf7ffadebdfadfcffffffffffbfbefff5bd7bf5bf9ffffffffff7f7dffeb7af7eb7f3fffffffffefe93f496f4c596fe2ca
  | 31 => 0xfffffffe2248925314305303821fffffffc448124a628600205043fffffff88022014c00014c04007fffffff010408290a102901c00
  | 32 => 0xfffffffeaadab6db5674db47a6bfffffffd051428b42cc0b407483fffffff99926495cd4c95cce487fffffff2104882b0a902b09c80
  | 33 => 0xfffffffe8282145a16600802a41fffffffd001400b40000b402003fffffffaab6adb6d59d36d1e9affffffff5525592daa182da3c10
  | 34 => 0xfffffffeaadab6db5674db47a6bfffffffd449524b62860b607043fffffffaa36adb6d09536d169affffffff41450a2d0b302d01d20
  | 35 => 0xfffffffeaadab6db5674db47a6bfffffffd55b124b6ace9a607043fffffffaab4adb6d59d2251a9affffffff5405502da0002da2800
  | 36 => 0xfffffffec28b145e17605e13b41fffffffd55b56db6ace9b68f4d7fffffffaab6adb6d59d36d1e9affffffff556d5b6dab3a6da3d35
  | 37 => 0xfffffffeec0ba05f61025f75101fffffffdd5b76dbeaee9beaf6d7fffffffb3a6cd379dd9b79ded2ffffffff61458a2f0bb02f09da0
  | 38 => 0xfffffffefefbf7dff77fdfffb7ffffffffdddb76dbeeeedbeef6d7fffffffbbb40017dddda0088007fffffff764dd26fb1a36fba9a5
  | 39 => 0xfffffffe828a145a16605a03a41fffffffd55b56db6ace9b68f4d7fffffff88922494c50c14c0e087fffffff112449298a182981c10
  | 40 => 0xffffffff336cdb739cb9738bcb5fffffffe061830e43940e407903fffffffb0a2c51785d81784ed07fffffff556d5b6dab3a6da3d35
  | 41 => 0xffffffff336cdb739cb9738bcb5fffffffe62d9b6e71132e71396bfffffffcc03301ce0001ce24007fffffff91a64d398e583981e50
  | 42 => 0xffffffffc38f1c7e1fe07e13fc1ffffffff841e20fc2a40fc27203fffffffeeffbffef7bf7ef3fbfffffffffddff7ffdef7efde7f7f
  | 43 => 0xfffffffffe4ff27ff5327fff921fffffffff81fc0ffc204fffa203ffffffff8f3e79fc7fc1fc4ff87ffffffffffffffffffffffffff
  | 44 => 0xffffffffabdebefb5ef4fb47eebffffffff071c38f43dc0f407d83fffffffffffffffffffffffffffffffffffff8003fffffc011000
  | 45 => 0xffffffffc28f147e17607e13b41ffffffff77fdfff7bdfbf79fdfffffffffeeb7bdbef59d3ef3e9affffffffdcb77dbde44cbde6e5a
  | 46 => 0xfffffffffc0fe07fe1027ffd101ffffffffd7bf7dfebfe9feaffd7ffffffff0e3c71f87f81f84ff07fffffffe1c0003f0ff00001000
  | 47 => 0xffffffffe98fbc7f4bc07f55fc1fffffffffffffffffffffffffffffffffffffc001fffffe0088007fffffffff47fa3ffbb13fffda0
  | 48 => 0xfffffffffcdff6ffe356fffdb6bfffffffff81fc0ffc204fffa203ffffffffaf7efbfd7fd3fd5ffafffffffff56fdb7fabba7fabdb5
  | 49 => 0xfffffffffff0007fffff8022001fffffffffdbfedffeeedffff6d7fffffffffb4001ffddda0088007ffffffffefffffff5effffefff
  | 50 => 0xffffffffc38f1c7e1fe07e13fc1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff95b7fffffc4b3535
  | 51 => 0xffffffff336cdb739cb9738bcb5fffffffe061830e43940e407903fffffffc0c2041c87281480e007ffffffffffffffffffffffffff
  | 52 => 0xffffffff336cdb739cb9738bcb5fffffffe66d124e73972a607043fffffffccd936dce72e4862b2d7fffffff98066039c00039c4800
  | 53 => 0xffffffff776ddb77bdbb77bbdb5fffffffe66d9b6e73972e71796bfffffffccdb36dce72e5ce2f2d7fffffff99b66db9ce5cb9c5e5a
  | 54 => 0xffffffff77600077bdbb0022001fffffffee81b80ef4204ef72203fffffffdcdb76dde76e5de6f6d7fffffffa1868c3b0ed03b09ec0
  | 55 => 0xffffffff320cc0739420738b001fffffffe66d9b6e73972e71796bfffffffc0c3061c87281c80f207fffffffbbb6edbbdeddbbddeda
  | 56 => 0xffffffff838e1c7a1ee07a03ec1fffffffeeedbb6ef7b76ef77b6bfffffffcfdf3efcff2ffcfbf2fffffffff99b66db9ce5cb9c5e5a
  | 57 => 0xffffffffbb6efb7bdcb97bcfcb5ffffffff701dc0f78000f79a003fffffffecfbb7dee7be5ee2fbd7fffffffd5ef5f7daf7a7da3f75
  | 58 => 0xffffffffc30f187e1da07e13d81ffffffff831e38fc1780fc23f83ffffffff003c01f80401f844407fffffffddff7ffdef7efde7f7f
  | 59 => 0xfffffffffc0fe07fe1027ffd101ffffffffe7dfbeff3ff2ff37febffffffff0e3c71f87f81f84ff07fffffffe1c78e3f0ff03f09fe0
  | 60 => 0xfffffffff36fdb7f9db97f9bdb5ffffffffffffffffffffffffffffffffffffffc01fffffff8cc407ffffffffff8003fffffc011000
  | 61 => 0xfffffffffd6ffb7fe99b7ffddb5fffffffff81fc0ffc204fffa203ffffffffefffffff7ff7ff7ffffffffffff9f7efbfcffcbfcdffa
  | 62 => 0xfffffffffffaa07fffffdb67001ffffffffffe000ffffff0044003fffffffffdbfedfff6edffff6d7fffffffffb0003ffedd8011000
  | 63 => 0xffffffffffffffffffffffffffffffffffffffe00fffffffc66203fffffffffffbffffffffefbfbffffffffffffd5b7fffffedb3d35
  | 64 => 0xffffffffabdebefb5ef4fb47eebffffffff561d70f6b940f68f903fffffffe0e3871e87b81e80fb07fffffffc1870c3d0e503d01e40
  | 65 => 0xffffffffbb6efb7bdcb97bcfcb5ffffffff75bdedf7ace9f79f4d7fffffffee03b81ef0001ef34007fffffffd9f76fbdcf7cbdc5f7a
  | 66 => 0xffffffffbbfefffbdefdfbcfeffffffffff77fdfff7bdfbf79fdfffffffffeeffbffef7bf7ef3fbfffffffffddfb7ffdef7ed4e777f
  | 67 => 0xfffffffffffffffffffffffffffffffffff871e38fc3fc0fc27f83ffffffff0e3c71f87f81f84ff07fffffffe1c78e3f0ff03f09fe0
  | 68 => 0xfffffffffbffffffdffdffdffffffffffffe7dfbeff3ff2ff37febfffffffffffffffffffffffffffffffffff5efdf7faffa7fabff5
  | 69 => 0xfffffffffff0007fffff8022001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe07f03ff0813ffe880
  | 70 => 0xffffffffc38a147e1fe05a03a41ffffffff870e38fc3fc05825f83ffffffff003c01f80401f844407ffffffffffffffffffffffffff
  | 71 => 0xffffffffc38f1c7e1fe07e13fc1ffffffff871e38fc3fc0fc27f83ffffffff0e3061f87f81c80f207fffffffe1c78e3f0ff03f09fe0
  | 72 => 0xffffffffc38f1c7e1fe07e13fc1ffffffff993e49fcc68dfcea697ffffffff2e7cf3f97f93f95ff2ffffffffe1c78e3f0ff03f09fe0
  | 73 => 0xffffffffebdfbeff5ff4ff57febffffffffc79f3cfe3fe0fe27fc3ffffffff083c01f85481f84c407fffffffe9d7aebf4ff4bf4dfea
  | 74 => 0xfffffffffdffffffebdffffdffffffffffff7ffffffbffbffbffffffffffffcfbf7dfe7fe5fe6ffd7ffffffff8b7edbfc4ccbfcceda
  | 75 => 0xffffffffeadfb6ff5774ff57b6bffffffffc49f24fe2a60fe27243ffffffffffff7dfffffffeeffd7ffffffffffffffffffffffffff
  | 76 => 0xfffffffff36fdb7f9db97f9bdb5fffffffffffffffffffffffffffffffffffaf7afbfd7fd3ed1fbafffffffff5efdf7faffa7fabff5
  | 77 => 0xfffffffffc0fe07fe1027ffd101fffffffff81e00ffc204fc62203ffffffffefffffff7ff7ff7ffffffffffff9f7efbfcffcbfcdffa
  | 78 => 0xfffffffffc9fe4ffe346fffd34bfffffffff81fc0ffc204fffa203fffffffff03f81ff8409fff4407ffffffffe07f03ff0813ffe880
  | 79 => 0xfffffffffc8ff47fe3427ffdb41fffffffff89fe4ffc224fffb243fffffffff4bfa5ffa62dfff5657ffffffffe07f03ff0813ffe880
  | 80 => 0xfffffffffedff6fff776ffffb6bfffffffffbffffffd7bffffbffffffffffff5bfedffa66dfff76d7ffffffffe6ffb7ff1ab7ffedb5
  | 81 => 0xfffffffffff0007fffff8022001ffffffffffffffffffffffffffffffffffffdbfedfff6edffff6d7fffffffff6ffb7ffbbb7fffdb5
  | 82 => 0xfffffffffff4497fffffa0aa495ffffffffffe000ffffff0044003ffffffffffc893fffffe219892fffffffffff8003fffffc011000
  | 83 => 0xfffffffffff8007fffffd223001fffffffffff000ffffffa446003ffffffffffd525fffffe92e9657ffffffffffa843fffffd2192c0
  | 84 => 0xfffffffffff2b6ffffff8966a6bffffffffffe540ffffff12cc003ffffffffffc851fffffe208a907ffffffffff8493fffffc091410
  | 85 => 0xfffffffffff7007fffffac32101ffffffffffedffffffff53dddffffffffffffd36dfffffe86ab2d7ffffffffffa0c3fffffd011640
  | 86 => 0xfffffffffff8927fffffd323821fffffffffff100ffffffa646003ffffffffffdffffffffeb7fbfffffffffffffb8e3fffffd6197e0
  | 87 => 0xfffffffffffab6ffffffdb67a6bfffffffffff540ffffffb6ce003ffffffffffe801ffffff688c007ffffffffffd503fffffedb3800
  | 88 => 0xfffffffffffc187ffffff223c81ffffffffffffffffffffffffffffffffffffffb81ffffffefbc007ffffffffffe6dbffffff9d5e5a
  | 89 => 0xffffffffffff007ffffffe33101fffffffffffdfffffffff7dfdfffffffffffff36dffffffceaf2d7ffffffffffe603ffffff9d5800
  | 90 => 0xfffffffffffefffffffffbefefffffffffffffdc0fffffff7de003ffffffffffffffffffffffffffffffffffffff8e3fffffff19fe0
  | 91 => 0x7fffffffffff803fffffff19880
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0xa3d0a54b148fac15c654af47d4e6c4a3ab9566549cac156654b547cfe6d4ac4e614ac4ac4e5e4b64
  | 4, 0 => 0xa3ce63eb132ad6272d45624166cd45c240e0b47a147d52705a3ca5ec852eac7df4f64819568f3958aaccab6c9cb517c585a3ce5a8be34ad1e8127539c16ab3994bfd6cb478fbd8fe655ab50a3e7f382d1e83297fad968f4194ac520b478fab8fe655a3ce61480382d1deced5b1c16ab3976ad8e0b47a147d62655a3ce652a9382d5a731f549c168f3999a0ce0b396a31d72655af511a8b9382d6272d45f161672f16a240e0b479cba174705a3d05dab6382ce58eb95396168f1f7b214cab479ccd4f8705
  | 4, 1 => 0xb64e5a883382d1e3ec25396168f398faa4e0b1f63b094e585a3ce5d094382ce63ec7549c16d939851f0e0b47a035174705a3bd9da9032ad6272ce5b1c168f1f61214bab478fb0d4e585aace63ef25b2d6272d4419c168f418fbc96cb478faed46585a3c7d62ae32ad1e72ab549c168f3976b28cab479cc7d5e655a3c7d84a9382d1e732a5899568f397aa20e0b479cc7d58655a3ce5d0ab382ce63eb15819568f1f612a4b0b589cc28f87058fba18ec2382d5682ed481c16c9458fa14e0b478fc50fe655
  | 4, 2 => 0x51d84b95396163f0a582b8e0b479cba172705a3ce63ea8382d5a731f58995672e863ae4e0b478fc510a5d5a3ce614ac342d563ef64297568f3976aa4e0b47852b9567059cc2960ab382daa8d1f3f9c168f39742f8d0b478fab90a5d5a3ce614aa382d1e730a559c168f42951fce0b479caace0655aace63ea9382db272ce5b1c168f1f572a4e0b53a047d4e705a3d063ea9382d1e732a549c168f3975ad8e0b398fac152705
  | 5, 0 => 0xa3ce63eff4817daa3408fb5120706a44e63ed4491c1a8f3997b517c706a3c7da8c248195a8f396c240e05d6a3cf648d4481c1a8f3976b516c706a3ce63ea738195a8f1f7fa40ba486a3ce614ed411c1a8f3f8fb9520706a3ce63eff47975a8f398fc2906706a3ce618d4481c1a8f398fad90a706ac4e614ce481c1a8f3999c7d0a706a3ce63ee8651c1a8f39853517c686a3ce5a8b155961a8f1f6129d20586a3ce5dad4429c1a8f398fb2952586a3ce63ea9481c1a8f417fbb5205d6a3ce63ef948195a8f398fbfd206569cc7dd0ca639c1aa7408fb5110706a3ce64ee865161a8f39742e4e0586
  | 5, 1 => 0xa3ce5b0d4481c1a8f398fb496c706a3c7e14c23f9c1a8f396a220e0696a3ce556a7481c1a3efa7b240e05d6a3ce5dae8429c1a8f3994bfd0a5d6a3c7e28d4429c1a8eff7b3b5205d6a3ce652b148175a8ed45f2ed20686aace5feed48175a8f398fc294e706a3c7decd465161aab398fb5194586a3c39ecd4481c1a933990b5120706a3c7d94c253961a8f1f6129d20706a3ce63eff48189a72fa76b510a706ac4e63ef3481c1a8f398fb29527069cc7dfefa48195a8f1c6a309207069cc7e14c7539c1a8f398fbfd94656a3ce6147c381a1a731f7f35120706a3ce64ee8651c1a3ec76129d20706
  | 5, 2 => 0x9cc7da8be5e961aab398fad94e706a3c29a8c25c9c1a8f398fbfcba386b64e5a8b9481c1a8f398fb290a5d6a3c7da8c2469c1ab1396a30510706a3ce5a883381a1a8f396a2e8e05869cc7df6d4481c1a8f398fb95827069cc7da8ca64161a8f1f7b3a120706aace63ee8481c1a8f398fb5194636b54e63f0a3f9c1a8f398fac4ba586a3ce614ff5c9c1a8f397fae5205d6a3ce63eb6380e5a8eed6a30920706a3ce63f0a521c1a8f39953fd20656a3ce61ad4481c1a8f39852acfe7068fb5160ae481c1a8f398fc20fe706a3d063eb6539c1a8f396a24d20706a3c7da8ca61195ad9396a220e0586
  | 5, 3 => 0xaac7decd4481c1a8f398729d20706a3ce606d45c9c1a8f398e35194586a3ce63ece65195a8f398fb5920706a3ce5a8b9429c1a8f398fa14d65d69cc7d94c753961ad9398533920706a3ce63e7f38195a8f39852ad20706a3ce5d8d4481c1a3f178a35120706a3ce59cb6381a1aa1408fb5120706b24e63ed465161a8f397fa40ba476a3c7d20702712d801479cc7d02705a3ce63ef5481c1a8f398fad8fe706a3bd9dad4429c1a8f3a9035120706a3ce63f0b3f9c1a8f398ca8d20706ae4e63ed4429c1a8f398fb5162586a3ce614eb481c1a8f398fba134706a3ce63ee5429c1a8f1f6a2d8e0486
  | 5, 4 => 0xa44e63eff48175a8f398fb5122706a54e63ea7481c1a8f395f28d20686a3c7da8b157161a8f398fba1627069cbe9da9038175a8f398fb4d6c706a3d063eb63f9c1a8f398fb5192586a3cde3ed465161a8f396a240e03d6a3ce5a896441c1a8f1f853d90a706a3c7dec9042975a731f481c09e4b6a3ce572a738161a8f398533982706a3ce63ee8631c1ac9398fba120706a3b51207027135aa71f6a240e04e6a3ce63ed456161a8f3987428fe706a9ce63ed4429c1a8f396a2e56c7069cc7da8b158161a8f3999a40f8706a3ce5a8b9599c1a8f398fba162586a3ce63eca53961a8f3976a40e05d6
  | 5, 5 => 0xa3cd9a8b9481c1a8f1f5729d20706a3c7da8be5d961a8f1f69b0920706a9c7da8ca61161a8f398fb450a706a3c7e28d465161a8f396a32d20706aace63eb63f9c1a8f148735120706a3ce63eff49175a8f396a240e0526a3d05da9038175a72d4481c09e4d6a3ce63f0a569c1a3f146a31d20706a3ce63ee865195a8f398535172706a3ce63eb1549c1a933b8fb5120706a84e652d4481c1a8f398fb094e586a3b5184b9481c1a8f396a2d8e0476a3cfa4cd4481c1a8f39951fce06569cc29a8c75c9c19a8c7612e520706a3ce620d4441c1a8f398533972706a9ce63ea738161a8f396a2e4e0656
  | 5, 6 => 0xab4e63ed45b1c1a8eda6c35120706a3ce63e903812da8f398f3510a706a3d0652ff48175aab3976b5120706a94e63ee8481c1801479cc7d62655ac4e5a890380f1a8f398fb9594586aace63f0a3f9c1a8f398fac50a5d6ac4e63eff48175a8f398fbc9065d6a94e64ed4481c1a8f1f7b29d20706a3ce6528538175a8ef676a40e05d6a3ce1dad4481c1aab3976a40e05d69cca5fefa48175a8ed45dae520706a8cfe3ed4481c1a8f397fbb520656ab50a3ed4481c1aa5398fb5194586b3ce5dad4481c1a8f1f852b8fe706b0ce63ed45b1c1a8f3994b516a706a3d023ea738161a8f398cba110706
  | 5, 7 => 0xa3ce5d0ca5c961a8f396a250e0166a3ce614d8481c1a95396a2e520706b24e63f0a3f9c1a8f398fa14e0286ac4e63ed45b1c1a91399035120706ac4e63ed4599c1801479cc7ce0315a3ce5feee48175a8f39852c556706a3ce63ed458995ac9398fa9d20706a3ce63f0a58975a8f396a240e04d6ac4e63ed4429c1aa7398fb5194586a3ce5aab9481c1a8f398fbc96c5d6a3ca5fef648175aab3994bfd205d6a3d024ed43f9c1a8f3983bb520706a3ce650ce481c1a8f396a32972586a3ce63ee83e1c1a8f3993a40e04b6a3ce63f06539c1a72d46531d72586a3ce614ed429c1a8f398fb9d0a706
  | 5, 8 => 0xa3ce63f0a58955aa7398fba194706a3ce5a8a1481c1ad9396a240e03c6a3ce614ed3f9c1a8f418fb50e0386a3ce63f0a421c1a8f398cb517c586a9ce64ee8481c1ab11f6a309207069cc7de0d4419c1ad9398fbfd205d6a3ce5a8ab38161a8f4194bfd20706a3ce5d0ca5c9c1a8f378fa9d20706ac4e5e4d4481c1a8f398fbfd6a5d6a3ce572a3481c1a8f396a240e0446a3ce63eca53995a8f3997b5172706a3ce640d4491c1a3f0a7d3d920706a9ce63ee865161aa7398fba120706a3ce63ee85f1c1a811f6a3298e586a3d0652d45b1c1ac93976b5120706a84e63eff48175a8f398fbfd206a6
  | 5, 9 => 0xad4e63f0a3f9c1a8f398faa4e05d6a3ce63f0a409c1ab1396a240f8706b64e63ed45b1c1aab396a240e0476b64e63ed4429c1a8f1476b51207060051e3ec25396168f398fbfd6c5d60051e731f549c168f398fb5124706a3d023ee8651c1aa1398fb516c706a3c7e290a3f9c1aab398fb50e0386a3ce63f0a589c1aa71f7b35120706aad063e903f9c1a8f398fba104706a3ce63ee0429c1aa9398fbfd205d6a3ce5dab6481c1a8f416a240e0476a3ce66b1f3f9c1aab396a2e5207069cb6db0d4481c1a8f398fc610a5d6a3d023ee865161a8f1f8a35120656a3ce63eb138195a8f396a30172706
  | 5, 10 => 0xa3ce63eff5b155a8f398fbfd6c586a447decd4481c1a8f39652e54e586af4e63ed465161a3ed4481c092486a3ce63ed45f195aad398fbfd20656a9ce63ed4631c1aa7398fba110706ab4e654d4481c1a8f1f852c55c706a3ce652b6539c1a8f398fa40ba466b64e5e4d4481c1aa9398fb516c706aa4e63ed4599c1a8f398fc295e706a3ce620d4411c1a8f418fbfd0a5d6a3d063eb148175aa7398fb5162586a3ce63e9038131ac9396a2e520706a3ce63f0a559c1a8f3987b5120686a3ce63eca3f995a8f3976b511e706a3ce63f0a561c1a731f7fbe96c5d69cc7e14b1581c1a731f7d35124706
  | 5, 11 => 0xa3ce63ed4459c1a8f3994ad8fe706aad0652d4481c1ab13980b5120706a3ce66ace481c1a8f3989b3920706a3ce61cff48175a8f398fbd16c706a3ce63ecf481c1ad9396a240f8706ac4e59c9038175a953c8fb5120706a3c7d84a738161a3ed45eaed20706aace63ef248175801479cc2956705a3ce5a8b9469c1a8f3c8fb5520706a3ce63f093f9c1abd398fba120706a3c7dfef65b175a8f408fba110706a3ce63ea338161a8f1f7b35124706a3ce63ee8549c1a8f398f9f0e06568fb6db4d4481c1a8f418fbc9205d6a9ce63eca53961aa7398fa9d20706a3ce63e7f35995ab1397935120686
  | 5, 12 => 0x8fb5194c761161ab1398fc28fe706aace63ed45a9c1a8f398faa54e706a3ce63ee85c9c1a8f398fba10a706a3c7dfef648175a8f396a2e4e0166a3d023ee5481c1a8f276a240e04e6a3d0a3eff48195a8f429535120706a3ce5d69038175a8f398fc2904706a3ce520702692daa13e8fb51207069cc7df48538175aad398fc28fe706a3ce63ee8419c1a8f398cc28f8706a9ce63ee5481c1a8f396a2f972586a3ce63eb13f995a8f1f7fbdd205d6a3ce5a8be34161a8f1f7fbd96c706ab4e63e7f38195a8f396a2e540706a3ce63e8538175a8f398fc110a7069cbc9e0d4481a1a8f398fc2962656
  | 5, 13 => 0xa3ce61cd4481c1a8f398faa4fe7069cc39a8c7481c1a8f428f9fce0656a84e63f0a3f9c1a8ed4572ad20706a3ce63f183f995a8f398fc2952706a9d023ee8481c1801479cba172705a9d023ed4651c1a72d4582ad20706a3c7d84b6539c1a8f1f77b5106706a3ce63ea938195a8f399a33920706a3c7dd0c2481c1aa1399335120706a3ce602d4609c1aa7408fb51945869cc5e1cd4481c1a8f399635120686a3ce5a8aa481c1a731f7d3a10a706b64e602d4481c1a8f396a2ad207069cbe1d6d4481c1ab13976b5120706af4e63ea7481c1a8f398fc28e0356a3ce63ee85b1c1a8f398f9fce0316
  | 5, 14 => 0x28f396a2b120686a3ce63ea7429c1ad9398fc28fe706
  | 6, 0 => 0xa3ce63ed44d1c02cf479cc7dbad4481c1ec1479cc7d4e903838028f398fba194706a3ce5a8b948220e0f479cc7dd07f38161ea7398fb512070163d1e731f74240e05d7a3d063ece481c0baf479cbc9a8ce481a1e8f398fb512470083d1e731f7fad9205d70051e731f51a40e0c00a3ce63edc380a1801479cbb5a88538351e731f83bfd20707a3ce63ed449240e0f5e9cc7da8903f9c1e3eff7d3d9a890383d6272d467240e06870051e731f7fa40cac009cbb5a89038001a8f396e361a890383802bd398fb5120406a3ce5a890381a078e00a3ce64ee8481c1801478f9c0581b00b51e72ff76b51205d7a3ce6651f6a240e0f479cc7d207f380a1e8f398fc65d090383802a7398fa40e01b6
  | 6, 1 => 0xa3ce632ce481c0baf479cc7e147f3e1c1e8f398fb512070093d1e731f70240e0397a3ce63ed468214e0e00a3ce63f0a539c1a8f398fb512070323d52731f6a240e06870051e72d4481c042d479cc7da890439c1eb3479cb517290383d1e731f6a328b0557a3ce63ed4481c0aae00a3c7d84a7481c1a8f398fc61a89032bd1e72d45ca40e01b7a3ce63ee86a240e0e00a3c7da88538005a8f397a3519c90383d1e731f6a220e0167a3ce5eced6a240e0f479cc7e14f2481c1e8f1f6a2692e90383d1e731f851fce0337a9ce63ed448220e0f479cc7da8903808de8f398fad94e702ebd1e73336a241107070051e731f6a1dce0d479cc7da8c448161c01478fa5d20700db51e731f7433920707
  | 6, 2 => 0xa3ce63ed4651c0b0f559cc7da89038175e8f398fb516c70343d1e731f7435194707afd1e731f6a328b0f479cc7e310a3f9c1e8f398fb516670343d1e731f6a28d207079cc7da8ca639c0b0e00a3ce5a84016011a8f398fbb520702ebd1e73276a240e0557a3ce63eff6a240caf479cc7da89b481c1e8f398fb51a0b6383d1e73277435120707aace63f196a240e0f479cc7e14ff48175e8f428fb51207032bd1e73236a240e01c7a9ce63ed4481c036f479cc7e30a7481c1e8f398fb510a70343d62731f6a24118707a3ce63ed45b29ce0f479cc7da89038181c01479cb61a8903830028f1f6a2d8e0016b24e63eff6a240e0f559cc7d9c9038175e8f398fb5194582b3d1e731f6a240e0347
  | 6, 3 => 0xa3ce63f0a6a29ce0f479cc7da89038081e731f6a2693290383d1e3ed46129d20707a3ce63ed465160aef479cc7da89038015e8f3993b5194702c3d1e731f74240e0567b4d1e3ef66a240e0f479cc7da89038075e8f398fc29fe7f383d1e731f7fa40fe5d7ac4e63ed465240e0f479cc7da8903c9c1e8f398fb512070013d1e731f6a240e0067a3ce63ee8481c0aaf479cc7dd09038161c01479cb5120702cb51e731f8b35120707a3ce630ed6a240e0f479cc7dc0903f9c1e8f1f7b3519c90383d1e3ed44ba40e01b7a84e63ed4481fce0f479cc7dfea7481c1ed9398fc29a89038380299398fb50e02c6a3ce5feed481c0bae008fbe9ecd4481c1a8f398cc05a890383d1e3ef66a240e05d7
  | 6, 4 => 0xa3ce63f0a481f0e0f479cc9da8903815de8f398fb5120760a3d1e731f6a240e0547a3c7da8c25ca40e0f478fb518490381a1c01479cc7c802c0db51e731f6a240e0277ac4e63ed4481c080f479cc7da8b638195e8f398fba194702c3d1e731f6a240e05170051e72d45f240d0d479cc7e0ece481c1c01479cc7d20701230028f398fad8fe706afd1e731f74240e0f479ccce3eff481c1e8f39652e54e90383d1e731f6cb5120707a3ce5e4d4481c0d0e00a3ce63ed458961ad9398fb51207f383802d9398fb512040600556831f6a240e0c00a3ce63ee8380b1a8f418fb5120702abd1e732774240e0587a3ce63f0a6a304e0f479cbfddad4481c1e8f398fc2a0a7f383d1e72ed74b5120707
  | 6, 5 => 0xaace63ed4481c0aaf559cc7da89038161e8f1f8a3fda890383d1e731f6a2d8e0227a3ce63ee8481c0aee009cc7d8ea7481c1a8f398fbfd207032bd1e731f853516c7070051e731f3f9c0cad5e9cc7da89038101e8f398fbf1a890383802bd396a240e00469cbfdf4ed6a240e0f55a0c7da89038175e8f3d8fb512070143d1e3ed461240e01c7a3ce63ed4481c0a6f479cc6e32d4481c1e8f1f77b519c90383d62731f6a240e06b7a3ce63ed459240e0f478fb51207028139e8f3e8fb5120702abd1e731f6f351207079cc7df4ed6a240e0f478fc6228d4481c1e8f398fc29a8b93838028f398fba110706a3ce63f0a6a214e0f479cc7e00d4481c1e8f398fb512070253d1e731f6a240e00a7
  | 6, 6 => 0x51e72ed6a240e0d5fa3c7decd4481c1e99398fb51207014bd1e731f6a240e0137a3ce63efd6a240e0f479cc7da8bc481c1e8f398fb516c7f3838028f1f7b350e02c60051e731f6a2d880c00ac4e63e903806da8f398fc654e90383d1e731f7fa40ba107a3ce63ed44d1c0b0f479cc7e14f9481c1e93398fb5120700b3d1e731f853fd207070051e731f851fce0d479cc7dfe9046175c011f6a1c05801003592731f6a33920707a3ce63f036a1fce0f479cc7da8853f9c1e8f398fb512070183d92731f6a240e05d70051e731f6a21480d479cbd1dad4481c1e8f398fb516e903838028f398fb294e5860051e731f53a40e0c00a3ce5da9038175a8f1f7b35120702c3d1e731f6a24112707
  | 6, 7 => 0xa8ce63ed448220e0f479cc7da890451c1e8f398fc2a027f383ce63f0a7fbe920707a3ce63ea751240e0f479cc7da8a6481c1e8f398cbb5a890383d1e731f853fd94707a3ce63eff65240baf479cc91a890380a1c01479cc7da8ca28351e731f851fce05d7a3ce64b1f6a240e0f479cc7e10d4481c1c015e9cc7d20700db51e731f79351205b7a3d063ed4481c094f479cc7d9ca7481c1e8f1f853518490383d62731f6a240e05b7a3ce5dad448208e0f479cc7e14dc481c1e8f398fbfda88f383d1e731f7435110707ac4e63ed4481c058f62a3ce63ea7481c1e8f398fa9d20702eb8028f396c350e02c6a3ce63f19851fce0f55a3ce652d4481c1e731f6a240e05027b8028f398fa40e0186
  | 6, 8 => 0xa3ce64cd4481c0aaf398fb518cc5481c1e8f398fc29a87f383d1e731d6a240e0687a3ce63ed4481c012e00a3ce652ff48175a8f1f8535194c2383d1e3ed461240fe7070051e3ed46124080d6a9cc7e14d4481c1ed9398fb519490383d1dfef676b5120707004e5f4ed6a240e0d479cc7da8ca53961e8f398fb514e90383d1e731f75351207070051e730a6a2e4e0d479cbb5a89038175c01478fb51945800b0028ed44810008016aece63ed448220e0f479cc7da89038185e8f399147da8903838028ed4612e520706af4e63ed4481c058f479cc7da8903a1c1e8f39883b5a890383ce63ed463a9d20707a3ce63e90429c0baf479cc7e14ce3f9c1e8f396a240f870343d1e731f6a1fce0657
  | 6, 9 => 0xa3ce65ed448220e0f479cc7da8b138161e8f398fb513890383d1e731f85b5120707a3ce63ed45b230e0f479cc7da8903803ded9398fb512070203d1e72ff6a2e520707a3ce63eff481acbaf479cc7da8b3481c1c01479cc7d205d08351e72d467240e0197a3ce63ed2481c0baf479cc7da8903805de731f6a31d20700e3d1e731f6a240e0187a3ce63ed4481c056e00a3ce5a8b7481c1a8f398fb510a70083d1e731f6a29120707a3ce63ed466a40e0f479cc7da8ca5c961e8f398fb518c702c3d56731f6a240e04a7a3ce63ee8441c0b0f649cc7da89038161e8f396a2ad207f383d1e731f6a2310a707a3ce63ed4651a0b0f69a3ce5dad4481c1e8f398fbfd205d2038028f397fa40ba046
  | 6, 10 => 0xa54e63ed4481c038f479cc69a8ce481c1e8f3994bfda8902eb802731f6a100580060051e731f539c058c00a3ce63ee5481c1a8f398fb5194b6383d1e731f6a240e4707a3ce63ed4481ece0f479cc7da89038195e8f398fb512070133d1e731f6a26120707a3ce63f0a3f9c0aaf479cc7e14883e1c1e8f398fc0da8ca383d1e72f467240e0687a3ce63e903817472f479cc6a32d4481c1c01478fa40801b00b51e731f87b5120707a9ce63eff6a240e0f5fa3ce63ed4631c1e8f398fa9d20702c3d1e73288fb5120707a3ce5a8be5ca40e0e00a3ce4e02c0d811a8f398fb51207a383d7a731f6a240e01b7a3ce63ed4481c08af479cc7d9c9038195e8f398fb51207026bd1e731f6a240e01c7
  | 6, 11 => 0xa3ce63eff48220baf479cc7da885381ade8f398fb516c702038028f3999b39207060051e72d45b1c008c00a3ce5dad4380b1a8f398fc299cca383d1e731f6a240e0227a3ce63ed45a240e0f479cc7d207f38175e8f398fb519458283d1e731f7439920707005b2731f481c036d5fa3ce63f0a3f9c1e8f3987429a8903838028f398fb517c586a3ce63ed76a240e0f479cc7da890380e5e8f1f6a32984902c3d1e731f7fa40ba2c70051e731f481c096d479cc7da88538101e8f398fb513c903838028f396a214e0046a3c7da8903817490f479cc7d94a738161e8f398fc55a890383802b1396a24110706a3ce63ee46a240e0f479cb519c90380a5ebf479cc7d4e90383d1e72ed6a240e0587
  | 6, 12 => 0xa3ce63ee871a40e0f479cc7e147f38029e8f3980b512070343d1e731f6a240e0117a94e63ed4481c0b0f479cc7dd09038141eb3479cc7dfe902ebd1e731f7fa40ba1b7a3ce5a8b9481c042f55a3ce63eff48175e8f3995351207032b8028f396a240e04d6a3ce5a8ce60a40e0f559cc7da890381a1e8f398fb5120702f3d1e731f6a240e00c70054e731f6a328b0c00a5ce63ed4380b1a8f398fb518070343d56731f6a34120707a3c7da8ca61240e0f479cc7da8b6381ade8f398fb5120702d3d1e731f7fb4520707a3ce59c90381a0baf479cc9da89038141c01479cb5194b92c3002ab1f6a240e0016b64e63ed4481c058f5fa3ce5dad4481c1e8f418fb516c90383d1e731f7135120707
  | 6, 13 => 0xa3ce63ed4481c0cef479cc79fed4481c1e8f398fa9d2070123d1e731f72a40e0587a3ce63eff6a248e0f479cc7da890380ede8f398fb515a90383d1e731f6a1f0e0587a3ce63ed4481c006e00a3d023ed465161a8f398cc299c90383802a7398fba120706a3ce63f026a240e0f479cc7da8b6380b1e8f398fb51207005bd1e731f6a2cce05b7a9ce63ed467240e0f479cc7da8702e8e1e8f418fa40fe702ebd4e731f6a1fce0587a3ce63f0a7fa40caf479cc7da885380b1e8f398fbfda8903b3802a73993b5120706a3c7da8c2481c080e00a3b51849038011a8f396a3397290383d62731f6a240e0437a44e63eff6a240e0f559cc7da8b6481c1e8f398fb51207025bd52731f6a240e05b7
  | 6, 14 => 0x51e3f0a3f9c002d559cc7da8903f9c1e8f398fb516285383d1e730e6a3292070700556731f6a24080d479cc7da2ce481c1e8f398fb517c702c3d1e731f79351067070047da8902000400d59a3ce63ed45b1c1e8f1f6a3092070163d1e731f6a2d8e01b70051e811f74240e0d55a3ce63ed45b1c1c01396a1c05804003592731f6a240e0687005b272d448220e0d398fbc9e0d4481c1eb3479cc7da885383d1e730a7fbb520707a3c7da8ae481fce0f479cc7da8853806de8f398fb5194902c3d56731f8535120707a3ce63ed465230b0e00a3a40e01b0200580147a049da89038351e732f8fb50fe7079cc7da8ca63a40b0f479cb5120702e91de8f398fb7da890383d4e8f408fb5120707
  | 6, 15 => 0xa3ce63eff7b240bae009cc7ce02c0d801a8f1f6a30920700db802a7398fb50e02c6a3ce5dad468240e0f479cc7d6ca7481c1ecb479cc7da8ca2c3d4e73276a240e05870051e731f7fad8bad5e9cc7dfed4481c1c01479cc7da8923830028f398fb50802c6a3ce63f0a3f9c0d0f479cc7da890380d9e8f398fb5120733838028eed6a240e0016a3ce63ed4481c01cf479cc7dfe90380a1ebf479cb517290383d1e731f7a240e05b7a3ce63ed4481c010f539cc7da89038159e8f398fc29a07f383d1e731f7432920587a3ce63eb953a40e0f479cc7da890380b9c01479cb5172701630028f396a305107060051e731f852c4e0d479cc7da89038055c01398fbfd205d00351e731f6a240ba147
  | 6, 16 => 0xa3ce63f126a240e0f479cb5162ab481c1eab398fb51208c383802731f6a214e0006a3d024ed4481c0b0f65a3ce63ee8481c1e8f398fbfda8852ebd1e871f6a2411a707a3ce63ed4589fcb0f479cc7e14d4589c1e8f398fb5162902ebd1e731f6a240e01f7a3ce63f0a3f9c0caf479cc7da8bf481c1c014e9cc7da89020351e731f6a240ea707a9ce63ed4481c0aef479cc7d94b6539c1e8f408fb5120702b3d1e731f6a240ee707b24e63f0a6a240e0f398fb518ec2481c1eb1398fbd1a890383d4e731f74240e0587a3ce63ed4481c082f479cc7dd0ca481c1e8f399747da890383d1e72ed6a2410a707a9ce63ed4651c0b0f479cc7e0e903f9c1eb3478fb518490383d1e72ed6a240e0687
  | 6, 17 => 0x51e731f851c066d479cc7e26d4481c1e8f396a240e04a23bd1e731f6a240e05c7a3ce63ed465220b0f479cc7da89038051e8f398fbc9a8902ebd1e731f853294e707a64e63ed4481c058f479cc7dc2d4481c1e8f1f7b3519490383d1e731f88b5120707a3c7d94c253a40e0f479cc29dad4481c1e8f398fb5120701d3d62731f6a240e05d7a3ce63ef66a214e0f479cc7dfee0481c1e8f398fb5120700d3d1e731f6a26920707a3ce63ed43812870f47a047dd09038161e8f399647da890383d1e731f6a240e01e7004e63ed45b1c000d479cc7de4ce48175e8f398fc61fe902ebd1e732d6a240e06f7a3ce63ed4481c07ee00a3ce63eca2c06da8f408fb5194702c3d1e731f6a240f0707
  | 6, 18 => 0xa8ce63ed4481c0b0f479cc7dfed4429c1e8f398fb516290383d1e72d4682e520707a3ce63ed4469fce0f479cb5128903806de8f398fc2920701cbd1e731f7424110707a3ce6611f6a240e0f559cc7da890381aded1479cbb5a890383d1e731f73a40e0587a3ce63ed4481c050f479cc7da8903f1c1e8f1f8a429a890383d1e731f5b240fe707a3ce63ed458a40aae00a3ce63f0a3e1c1a8f3976b51207f383d1e731f81b50f8707a3ce63f0a69240e0f559cc7da89038101c01559cb51207002351e731f6a241087070051e72ed6a24080c008fb51849038001acb478fbd9a890383d7a731f6a33920707a3ce63ed465240dce006a240e00400801a8f399ac7da8903838028f398fc28fe406
  | 6, 19 => 0xa3ce63ed446a30e0f479cc7da8cc481c1e8f398fb515690383d1e731f7035120707b64e63ed4481c0baf69a3ce63eff48175e8f398fb515890383d1e751f6a240e01070057a731f6a1c058d398fb5162b0481c1e8f1f7b3512088383d6a731f6a240fe707a3ce5f2eb6a240e0e00a3ce63e8538175a8f39853392070343d1e3f186a30920707004e63eff7d240bad479ccc63ed4481c1c01479cc7ce02c0db51e73196a240e03c7a3ce63ee067240e0f398fb298ea7481c1eb1398fb512070333d3a731f6a240e0407a84e63ed4481c0baf479cc7d4ea5481c1e8f398fc65fe902ebd1e731f6a240e06a7a3ce5a8b9481c038e00a3c7dec903806da8f398fa8d20883838028f398fbfd205d6
  | 6, 20 => 0x9cc7e30d463a40e0f47a0c7dfed448175e8f398fb519cb33838028f398fba10a706a3c7da8be5da40e0f479cbb5a890381adc01478fbfdec902eb51e731f7fa40ba587a3ce63ed4481c066f479cc7da8ce429c1e8f398fb513e90383d1e731f6a27520707a84e63ed4481c0aaf479fc7da89038159e8f398fc28fe7035bd1e731f84b5120707a3ce5dad4481c080f479cc7da890380c9e731f6a240e0432138028f398fb516c706abce63ed4481c0d0f479cc7e147f38101c01479cc28fe7002351e3ed458ab920707a3ce63ed4481accae009cb51204002001acb479cc7d4e90383d1e731f6a32520707a3ce63ed457a40e0f398fc622ed4481c1e8f378fb519490383d1e731f851fcfa707
  | 6, 21 => 0x562731f6a24080d479cc7da890380b5eb1398fc29a890383d1e731f6a24104707a3c7dfef6481c0baf479cc7cfe702e961c01479cc39a89038351e73196a240f8707a3ce63f0a589fce0f539cc7da8ca481c1e8f3994a40fe702ebd1e72ed6a240e01b7ab4e63f0a6a240e0f59a3ce63f0a3f9c1ed7479cc7e147f383d2e731f6a240e02c7ab4e63ed4481c0caf479cc7da894481c1eab398fbfda8902eb802b11f6a240e0016add1e731f851fce0f479cc7da895481c1e8f398fb51207006bd1e731f6a304e0587a3ce63f0e6a240e0f479cc7e30d4481c1e8f398fc28fe70163d1e731887351207070051e72d455a40e0c00a3ce63ed438089a8f398cbc9a890383d9a8f398fba120707
  | 6, 22 => 0x28f398fb51207003bd1e731f6a240e03570051e731f3f9c014c009cc7e147f38001a8f398fb512071383d62731f6a240fe707
  | 7, 0 => 0x4e63ed4481c0d00070051e731f6a311207070051e731f6a240e0567a3ce63ed465240e04080051e72d465240e0047004e63ed468240e0007000028f1f7b3512070600002ab398fb51207060051e731f6a240e05570051e731f6a240e05870051e731f74351207070051e731f8db5120707000023ed4481c0020060051e831f6a240e05d7add1e731f6a240fe708acd1e731f8535120708a3ce63ed448220fe7080051e731f6a24110407a3ce63eff76b5120708a3ce63f0a6a240e01b8b5d1e731f85351207080051e731f6a240803c70051e731f6e350e02c7a3ce63ed448230e04080051e72d448230e00470051e72d448220e0687b2d1e731f6a241187080051e731f6a2411c707a3ce63ed4481fce02c8a3ce63ed467240e05d80051e731f6a240802c7afd1e731f7fb5120708
  | 7, 1 => 0xa3ce63ed448231107080051e731f76b5120707a3ce63ed4481c0d6408a3ce63ed448220e02f80051e72d4481c0d6047afd1e731f8cb51207080051e731f6a240f2707b2d1e731f6a240e06b80051e731f74240e05870051e731f8cb50e02c7a3ce63ed458a40fe708a3ce63ed467240e0588a3ce63ed448230e02c80051e73196a33920707a6d1e731f6a240e02c80051e731f6a328e0587a3ce63ed4481c0d04380051e72d4481c08004700556731f6a240e05d7a3ce63ed4481c0ba558a3ce63ed4481c0ba588a3ce63ed46530920708b2d1e731f6a240e0408005968f396a240e0047000028f398fb50e02c60051e731f48230e01b70051e73276a240e0587a3ce63ed465240e06b8a3ce63f196a240e0588acd1e731f6a240fe708a9d1e731f6a240e0588005668f398fb5120407
  | 7, 2 => 0xa3ce63ed4481c0ba4a8004e63ed4481fce000700002731f6a24080006000028f398fa9d20706a3ce63ed4481c0803c8a3ce63eff6a341207080051e731f481c0d61b7a3ce63ee86a240e0588a3ce63ed4481c0802c80051e731f70351204070051e72d4481c0580470051e731f83b5120707b2d1e731f6a240e02c80051e3eff6a240e0017a3ce63ed46524110708acd1e731f6a241187080051e731f481c0801b7000028f39481c036046a3ce63ed448230e01b800002c9398fb51207060051e731f6a240e04a7005968f398fa40e01b70051e731f6a240e00a7004e63f0a6a240e00070051e731f6a240e0197a3ce63ed465240e02c8afd1e731f6a339207080051e72ff76b51207070051e731f6a338e02c7afd1e731f6a240e05d80051e731f65240e01b70051e731f6a1c0ba2c7
  | 7, 3 => 0x51e731f6a1e4e02c7a3ce63ed4481fcf87080051e731f6a305207070051e731f6a29d207070051e731f481c036147acd1e731f6a240e06b8a3ce63ed4481c0b0578a3ce63ef46a240e0688a3ce63f188535120708a3ce63ed4482210c7080051e731f481c0581b7a3ce63ed4481fce03380051e731f6a1c0582a7acd1e731f6a240e0408005668f396a240e00470051e731f6a220e0587b2d1e731f6a240e01b80051e731f6a240e06f7000028f3976b5120706a3ce63ed448220e06b8afd1e731f6a240e05880051e731f6a1c0b02c70051e731f853fd20707000028f398fc28fe706acd1e731f6a329207080051e731f8d35120707a3ce63ed448220e0408a3ce63ed465240e01b8a3ce63ed4481c0d62c8a3ce63eff6a2410a708a3ce63eff6a240e0688a3ce63ed4481c0b0568
  | 7, 4 => 0x51e731f6a240e03970051e731f6a1c058297a3ce63ed4481d8e01b8004e63ed4481c0800070000272d4481c008006a3ce63ee06a240e0408acd1e731f6a241107080051e731f85339207070051e731f6a240e0657a3ce63ed448220e01b8a3ce63f036a33920708a3ce63ed4481c058288004e63ed465240e0007a3ce63ed4481c0d05d8acd1e731f6a240e02c8a3ce63eff6a240fe7080051e731f7fb5120407a3ce63ed4481c0581b8a3ce63ed44d240e01b8a3ce63ed468240e05d80051e731f6a240e01c70051e731f6a240803770051e3ed467240e00170051e73338fb5120707005668f398fa40e01b70051e3ed4481c0ba017a3ce63f0a82b5120708a3ce63ed4481c0582580051e731f81b5120707a3ce63ed448220e02c8a3ce63f0a7fb51207080051e731f85350fe707
  | 7, 5 => 0x51e731f6a240e02f70051e732b8fb5120707b2d1e731f7fb5120708a3ce63ed4481c080378004e63ed448220e0007a3ce63eff6a32920708a3ce63ed4481c0d0668afd1e731f6a240e0688a3ce63ed4481fce05d80051e731f6a240ba4070051e731f6a1c0d02c7004e63ed4481c058007a3ce63f196a240fe7080051e731f8cb51204070057e8f1f6a240e0017a3ce63ed4481c0d056800002731f481c036006a3ce63f186a32920708000028f1f6a1c058016a3ce63eff6a240e0108a3ce63f0a6a33920708a3ce63f0a80b51207080051e731f6a240fe707a3ce63eff6a24118708a3ce63f0a6a240e05d8000028f398fb51204060051e3ed46530920707a3ce63ed468240e0588a3ce63f198535120708004e63ed4481c0d60070051e731f481fce05d70051e731f8535120707
  | 7, 6 => 0xa3ce63ed4481c0d65d8a3ce63ed468240e0688b1d1e731f6a3392070800002b1398fb51207060051e3ed4481c0d0017b2d1e731f6a33920708a3ce63ed4481c0ba4080051e72d4481c0ba047a3ce63ed45f24110708a3ce63f0a6a240e00a8a3ce63f196a240e0408a3ce63ed467329207080051e731f481c036167b151e731f6a32920708a3ce63ed465240e05d80051e731f6a240e0407afd1e731f6a240fe7080057e8f398fb51204070051e731f6a1fce02c70051e731f6a34520707000028f398fb50802c6a3ce63f196a329207080051e731f7fa40e01b7a3ce63ed467241187080051e731f6a32920707a3ce63ed4481fce0558a3ce63ed448220f8708afd1e731f8535120708004e63ed46531d207070051e731f85350e02c7ac51e731f6a240e06880051e731f6a32920587
  | 7, 7 => 0xa3ce63f0a6a240e0658a3ce63ed4481fce06880051e731f6a240d0407000028f398fbfd205d60053e8f398fb5120407acd1e731f6a240e05d8a3ce63ed468240fe7080051e731f6a341204070051e731f7fb510a707a3ce63ed4481c0ba1b80051e731f6a2c5207070051e3ed4481fce0017000028f1f6a24080016acd1e731f8cb51207080051e731f6a31920707a3ce63f0a6a240e0688005968f398fb50e02c70051e731f6a240e0287a3ce63f0a6a34120708a3ce63ed467240e05b80051e3f0a6a240e0017a3ce63ed4481c0ba2c80051e731f67240e01b7a3ce63f196a240e02c80051e731f6a240e01470051e731f6a240e03c7a3ce63ed465240e0588afd1e731f6a241187080051e731f6a240e02c70051e731f6a269207070051e731f6a230e02c7005368f398fb50e02c7
  | 7, 8 => 0x28f396a24080046005668f1f6a240e0017a3ce63f0a6a240e06b8a3ce63ed4481fcfa708a3ce63f0a6a240e04080051e730a6a240e0047a3ce63ed4481c0d02c80051e3ed4481c058017a3ce63ed4481c0803e800562731f6a240e0687a3ce63ed4481c0d66880051e731f8c35120707a3ce63ed4481c058298a3ce63ed4481c0d0408a7d1e731f6a240e04080051e731f6a240f87070051e3ed4481c080017000028ed4481c0080160051e731f6a240fe4070051e731f6a240e0337004e63ed4481c0ba0070051e731f6a240e0437000028f398fb516c706004e63f196a240e0007a3ce63f0a6a240fe7080051e731f85351204070051e731f70351207070051e731f6a240803e7a3ce63ed4481c0582a80051e731f7935120707000028f398f9c0581b600002d9398fb5120706
  | 7, 9 => 0x51e731f80b5120707a3ce63ed4481fce06b8acd1e731f6a240e06880051e731f6a240d6407a3ce63ed4481fce04080051e72d4481fce0047
  | 8, 0 => 0x1479cc7e32d4481c1c01479cc7da890383002731f6a240e0006acd1e731f6a240e0f479cc7da890441c1e8f398fb512070163d1e731f6a240e06b7a3ce63ed4481c080e00a3ce5a89038011a8f398fb519490383d1e731f6a240fe7070051e731f6a24080d479cc7e14d4481c1e8f398fb512070343d1e731f6a341207070051e3ed4481c002d5fa3ce63ed4481c1c01479cc7da87016351e731f6a240e0587
  | 9, 0 => 0x28f398fb5120706
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xc75925c1b758c24f9a8c1dc08db933158657268d776982381c793b260ae949d8
  | 4, 0 => 0x8d4908a481b3375480a0340c7f21ee567e3e18687e0eeb0e7c0bd2c57923f0c177d5560c7477d094724f5c3371c32be5716289f1699ec51465f507f464e1538b64d422cb64bcd0fb6305a5b66237b9e161dec7a16154c82e61487ce15ed7b3615d79c61e5d72164358e98df758618f35580a73c65204b3ab51bfc70150ed22994fb5ea1a4ac0fff047fe3afd448266e84091af6b3d91c19033d287092e2d34c32dcfebed2a75b6a927cb24af1fbe82411f8ce8001c5da2b217ad367c170da3ca1569adde147adc7a142ed84613981cf6125203b111f5ad3b0fb6122c0c8995600c1a9e9b0a82f1330a54374309f43da008c1564907d04dbc0413050c020ea3ff
  | 4, 1 => 0xeba02a4fe4341d5ee34a1c2ae20b8c9de10b6349e0b8d32ce00e801ecec82f64cc62f2bac41a546cba948e24b332819cb29ce6ccab4ce5e6a62f014fa625631aa57655739fd64ce59edea0899e2347009822142495be6cbd930b4e1092b5c503923f12208f475f678e5c6035
  | 5, 0 => 0x102c3fb71014cc6f100959bd0fd48b340f943b670ea2426f0e9cd9fe0e6adb8c0e57042e0e4a740f0e4255880e27d3a90dfe6fdb0ddf679c0d7ac19e0d2ebd6a0ce3baef0cc8f5ab0cc05f350cb6320d0c6d84f40c09f8f20bedbd500bad5bed0b6aedb10b501a060b4e1e9e0b33c89f0ab083730a863fd50a7d0a3f0a24e90f09ba033e090397de08c3774608c240f3087a4007082761cc076d461e075b53400747b2b2071bd66c06e80cba06cdaea60670690c065aee7e0635e3f504f7356104ada535048800c2046a511003f9032903f2ac2903c0f86302d36d0e02b8224302adf51b0290edde0259b807023461cd01d9081201d0c1cb0187d095009888a5
  | 5, 1 => 0x2af3a76a2aeac4f12a73b0132a1bb39929c7de1d29aae32929463fa928f2366a28f082a22857e8c52833113e2784168226f5e20726d1c64226c6c4d224b65c3823f8d1dc23a488e32356a2cb228d5a6420c83d2c20a2b29620a28436208bd86d2053df7f203e23f71fe4a6891fd60f3a1f7d34081edec7481eb44e311dfbccc51d49aa091d3a66fe1d34cd021d2dda9c1c501ad51c1df07f1bfb19dc1bf949dd1bedb9521b793d2b19bc1a8f19aee3a0198ba658193a016618edfd32189e1aed184c1a1f17d1314f16eeeec816ee2f821697e2e3145a3143141898e413d33fe1135bb8ba12e76317127be22811f3e8d511cce50111b294101179a6d91031d40a
  | 5, 2 => 0x40ce75664095d729400fb7fc3fcac2b33f928ea13f51bb923ea961f63e755be73e25c58a3e125b473dd5cfa83d872ae23d2c50ba3d128c023cb20fd83c0debd03c0480343bf6396d3bd7c0b13bc5cfc53b6f0bcc3b5c9ec33acd03de3a847f3c39e4713c39d1ef523964f06f383bbae03781e4de3583044635609a7a355e8483354ea35e354d49493540edbf353d715734f447eb3494b5d4344d4ba732cbe4b032b8438d32636706321fa0f4316bebc7314fb8a730ee601b30eda0d530ca5b6a30a53cdf3048a3082fd95d252fb811a42f9ed3632f1960be2ef7d8812e3deca12e019d442dce25db2d923b632cc0a1172caaf6f42b9f7c2a2b81cba02b16bfc3
  | 5, 3 => 0x65620a6164f9d57a63f23bfc6357bf906317ed8e6302127862f899dc622992ff61d56af561b63ead60e6c6e860ade218606578085fc4c5de5ef84f075ecf40895e70b3aa5e53fb0c5cb46e605c8a27005c8223545c361f205c10a3235a9d64665a021d5059989d71595b2d055899c920571fb5675707547356996953566b884c5536ac0f545bd28152870ff15206cb2550c89d23509eb0a250552d694fb5ea1a4f5e7dc64f06abf94c4dd91c4c4855434c18a3834b3de6594a9e79a84946b5a049063e6848e5d6eb48c6e0024899d2b747e99810462509ed45dba7a245ae822d44d929594495eda1441b965543e8fed9432d234741d4805041b169f540e92d6b
  | 5, 4 => 0x89abb080894ae40f8702e49786a953ff86a2dd6c83c7dc9e821af73a8219552e81b337548140f21980a0340c8076106f7f6371217dfcf1b97dc87da87d512e577c9145297c18e50c7bfba0ef7b715d057abb3b3779a3429c78b98661785a5aa1778f41ee7711833d76ca8ab476778545766e3777763963f275f9903f74fe6e0473aa71a47312a1a6730eb5ba7308c1567244e68871e3ac5a71ddfdfd70698daf7025f4036ff777df6fddc7e06fc2e7136efec5a96e6193456e57440b6deb94f66d9cc8596d826fe46d3aa79b6c92fe5a6c11346e6be22c4c6ab0bf496a6d1c9f6a1d67fc6a133ad46837c4f26813818967a8937c6768c514671cfb6065da3005
  | 5, 5 => 0xb327e4dfb254823bb0ebf0deb041d68aae5ab9ffac833816ac746300ac397d8fac026b30aa53978fa8e2cb05a872fe55a7f6dd79a608a2a3a5cd8462a5765573a4a97942a1cfad25a141c63da0bd48569f1009419ef1de259e8e600c9e4527979d192eea9ac007709a6f5b159a6002659a2a1c369a1fef0e99d0d8e598bf7d6e95f314b695e4ae9195bdfb4d956ebe9b94fe088e941d73f2940887269389dafc92b840cb92a10eaa9295d49191af7dda916923af916646b791470be9908338f58f600a0e8f1314f08efa83cf8ece9cde8ea616da8e7e5fd08e78a6788ddb97af8d83e9948d431ba58cfc92fa8c8aca338bb30e708a777dfd8a4d715289ac9c53
  | 5, 6 => 0xef14a3c7ee1141b0ec835ac9ec15441ae8e68501e8dc52eee75627c0e515be3fe50c5ae5e34a1c2ae24254c7e17a4666e0f5e79fe0417b81de7e0955ddd54ef4dca97dd3dc9bf087dbdcd45dd94d1b1dd747353bd6c321e4d46d27e4d4594582d3ec1a1ad3be1a3dd2b4c595d23304aad0c9fc90d00821d4cfaa9fd0cf274c51ce58f50dcde22d24cda5c39fcd25e324cb57b04bcb22b99ecad053afca05d93cc9f59ee2c683c957c61694a9c5228e3ec3b259d8c36dec5ac1b4d32cc1217bb5c08afaa7c0203f57be5e5f29be482bb1bda4cf67bd661153bd26f7bebd236a1abcd1e571bca8ff63b9888a6db7866bdeb7546ec3b70965b7b6f0ec19b42b744d
  | 5, 7 => 0xfd0ff42efb2f6dd8f18c70b4
  | 6, 0 => 0xec967810ec8c9fe0e8bbc980e69a9c80e2b5e570ddf679c0dcd4f9a0da9de9d0d78a3690d6fa76b0d30742d0d087d160cfe4fee0cb6320d0ca269190c330e750c1a782c0b618a1f0ad81a910ab47b260a941c450a58f1c30a4001c70911dc9c08e562c908de16180862040d080dc014077c230206e31f8906b373ec05a74305059a845a04f0994204efa473046a5110042a052e041ca34e04190c2104159a4103ee892103e46f3903dc6d96034eb328034db4a002eca7fe02d36d0e02cb874f0283d17e0264e90a024f63a3024e042a023461cd02221e8601dc65ac01d2085401ad7204017da36d0160482b012aead5010a9a2500bb50bc0068edb6003ede22
  | 6, 1 => 0x1e8ef58a1e570a2c1e4521571d65bffb1d4950221d29873f1c0209ca1b1222dc1a9a28ef1a8bbcfc1a7309711a724a2b19c60c2b19992de319322f0318e70bdb18c7bcde18b956b918af6f32189c749f18825a551874797b17aced3d176301da172e49cb171fe1c116d8b20d16caa96316bf030c16a7205a16287306161b447915ef509b15cf404515478e1a1519defe14baf1d7143182cf14245f3313fd428e135e079d1350105d132453e41311091d12e3efbb12b4bd8912b34489122d315b122293ba1176c6ba11618573113a8be710ee6c1010de5b1f10bfa7e81073920d1066e1f8104e4308102c3fb70fe970510f96e7fd0f5c0b1e0f52e3140f4a6224
  | 6, 2 => 0x2a8162e22a72fcbd2a47781729f5246e29088fea28e6557a287807f22856bd132833113e2815ae792809e1042802c45927fa6cdb27e4d13c27dea23927d31b7e27bd888d27acc395278a5f5d269a521626270dfc25bf9bf824628f7c246042c0245fbdb32405f1752403cd8e23f8be1423ced6e123c95c9f23c45027237f80f323657d692351dc2922e2704722df86fa22da97ff22466c1d223637a8221aaee521dab75d21bf082921b8bd8b21a542d921913a05215f9ccd20b4c33420a2b296207a319f207874ab2071b954205c41ba1febbc971fd60f3a1fd4357e1f4154c81f3a21391f2c676c1f13e0e51ecc0fe81ec96c501ec3e0f71eb6bffc1eabf5b0
  | 6, 3 => 0x38a60cb238a067a738614c89384648c0382e9f87382d4b5a3819a126380f23ae380e646837e0c8a337abc9cb3775762b37419e8b37402a2e36e8eba436e6560835d9e11e35b3f73f35559b16354feaf9352fd18435179f8834b8ed1c34a84c02348822873480c61434224e7b33edbce533c8c9a033bfec833333549733254bcf331b9dae327fdbd7321dd7853201f8bf31b0c17b317a9f4631524084313211a430bf5fce30adf4883075a1f0306799ae3063c6d32f3513162f28d2162f0fbcdc2ecac6282ebbea4a2e71b8c52e2afd7b2df7cabc2cca5a522cb94dc72c9954b72c37799c2c23764b2bb9f9d62b81cba02b779e782b16bfc32abf00f12ab2f885
  | 6, 4 => 0x4690fb244619b55f46082ea845a020d8459be0a3459370f64584faed4536b39244e2aa5344cbc50844bf566544a97e58447fc6e0445f385744033eeb43d4d9bd43d3e36043ac65b542bfa9d542605dae42138a0241a63192415e5cb04147631b41472a8f413d112f412f27e14113fa71411205b04045322740230f9a4010257a3fdd044e3f8b428f3f7a54163f3ccbf03ecbe3073eb30c2c3e5501e83e511e873dbe3dd13d985b783d704fbb3c92f81f3c5229923c31598e3c272c663c18bdb83bf6396d3bc64db13bb3e7e73b96d0a03b81b2ff3b2a6fdf3ad84cb83acd03de3ac319a33a9d6e1a3a7bc5893995e36839622fd239071eef38f8483d38e29f2c
  | 6, 5 => 0x579cd16c573aba7a570305f356fef60856f01bd356dd1adc56a3392c55b56edc55782f8e550dad0754fa364654ea93ca5458381853da0d89538a2dfa53791e585329c0865307bb3f52f7ff1a52d07ac452870ff1527b1fc1526fec65526835a15266c73651c571c5519b2e9a5146e50e51356ae650e4ed445086e5d9506a0a29505dd7304fce79e64f629a1a4f47a8424f391ba64efc7ed14eee5ac14e597bbe4dac5d2e4d7f52974d0c970b4c9f51664c2798c84bf3513f4b93e4f94b8ee7dd4b02dd544a9024974a7cf7eb4a2dfab149f2112d491f379648c60af34882e69848690c0c4866f3ad4803610847987992476d10b2470c1d7046dcd4aa469487e9
  | 6, 6 => 0x6e11b9c16df73f0e6d3a724c6c4aeb4c6c1e53b86b790b236af9d4a26ae02c906ac4630a6aa4ca876a9441b16a133ad469f2e2f669b0711d69a904b669550aa8688626ab6878cb6667233dfe66fb86f466a9ec0065288aeb649ec6e4645c87136401e3f663eef9d663cac91063985f326397276e637206e363369ddf62da8a1262cdc10a62a8c9cd6290cac8624bef7f61da2cf460b9760e60a3406b5fa5dab35f732a855f6ddc175f1e30ab5ecf40895e9067d25e8aeb7c5e8665645e6bd0465e53fb0c5cc78c085c77d6435bf6a1eb5bed38c45bc2a0ac5b74c1c35b422f7b5b31bf435b02c24d59989d71592ccdb358326617582ae50f580484e6580234eb
  | 6, 7 => 0x8479bb1e845e8b928384af0f820b4b1281edaf5781c5151981ad7b8f81aaf38e8140f219809c1eaf8076106f8041276a803121627ff46b2d7f60c4257f23db1f7f169cf27ef286617e9db7aa7e90ceac7e1d04eb7df106827d9cd7d17d82d8757d7225947d62109c7d4fed777ce1e2e17c9145297c3012557c07bd5f7bf473d87ad303997a959de67a90d9537a21cba87a02bd3079d644f979bcc47d79866a69778e6885778336c476af4f207685d10c76640a4f764dd270757864477554ffee74f1289e73dbcb2572fb50927289dd3c7230c3a371fdeada71b96b85719a1a757166583970adb3f070ad568e6f6646f56f2822876eef79ad6ea5a4fd6e2c7a91
  | 6, 8 => 0x9ba0cef89b04015e9a679c839a5767fe9a473f5b998d69fa98f9ff5c98ec8f7d98d86a7298c90697987dbc5797e1eda197c359ee979127e1977429b59763944d96d1cb4596abaf2095ee9d3c95231b6793f0ee3c93b276ca93ae00f09381cd9792e7b3b89286ca359267f92e92463d7a91d9a65c91a0bab490e870ac906d7d418fb55f1a8ef5a6e28edf3e058e5fcd868dfbc3098d6cbb578d6899d58d6874af8d471cde8d40d3178d4013d18cd3bbd08ca89b718c9be5568c8a023b8c1ae9a28be773908ac47beb8a41d5fd8989e41188642ee787f82f5487c0bce78761a74f86c87de08678121f855300f084e12e1d8497a131849451aa848214c78481f8e8
  | 6, 9 => 0xbc77340abbd019babbcbae5ebbb2f9c5bb0dd7ddba2ad100b9fad33ab9b786bab8b55894b895361cb80c295bb7f3754ab784d146b7546ec3b6fc9973b646cd8ab637c86bb5d7be42b5580abab5451a42b53fc49eb3f37d5bb3f2c92cb2cda860b267ec2ab2371fa9b1ff3fffb12520cfb0817ae4af65a4b4ade94985ad013c87ab58e448ab018ff7aad909f3a86081f2a82d93eba7270ab3a6cdb784a6067f23a5a2f085a505fe0ea4027b40a4022567a3f9d106a3ed2a15a314bf01a2b073a5a1f2366ea157bc5aa08cab52a084c0eea04aa110a0466355a0337935a025c2c79ff9ca9c9fe691bb9f72658f9f30342d9ec2003c9dbf248a9cdb83479ba8f316
  | 6, 10 => 0xfb971138fafc3186f32e6e7df1b5b124f113f9d4f04e5873ef14a3c7ec8ff07bea0252cde956f5c5e6bf7cace5c03bdae56c80b0e26cca0ce022f78eded54d17ded4cbc6dc9000a8db33dd69dac121bbda6a61bbda1ad529da15b671d7a24e98d72237e8d50839f5d49a0465d47b606ed3be1a3dd3a7adcdd38364d5d311777bd276f0f7cfc65b6cccfa5cc0cb22b99ecb12b2b5cafd0b7acad053afca4fa902c9e893c2c995a575c941668cc756a4f8c71a0ec7c719e5c1c6ac33f4c68e0796c63d70c1c50857edc3e50816c3e132e0c34f8468c1ec993bc1d9af1bbff742a4bf1d1a3ebe951407bd796f91bd6661bfbd5ad9babd3acb69bd229badbc8ea691
  | 6, 11 => 0xffa5e50dfe4fe69efe333f9afdd14700fdb43bc6fc29f1ee
  | 7, 0 => 0x1bf7bff61b2931cf1aa4be2d1a9aee7c1a91d40d19aec82719992de31984bc3318b956b91860fdf4184a1797172c4290172b694e16ce456c16b5290315ef509b15e7537015d2395415cf404515a8fff1159a99cc1596a03314c5217a14b2375a1362fa7c13513b4f1302a2f8129012fb11eded4110b48ed61081c6fb1021ae20100e59600fd859330f48b5ec0dd078420dbd8e220d7a0fcf0d7094760d2490420cfe4fee0cefe9c90c1a782c0abc543e0ab03b970a61be4808b2268507b90b6507ae1fd7071b3f2106d1751806bba5ad056f38e70532d7d905132071047dfe24046b14040395d94c035dfc2a0327e35d02e1c92f02888618024ee879005907f8
  | 7, 1 => 0x3d5aab113d108ec83c61a32c3c272c663b827a383b24eefe3a8d8f753a0fb125397dc428382f77c73765cbc93759a1663676b51d3665544536526a25357dbd9f3447ec933411cf6b331b9dae321e7fff31ff312a30b166f72f0fbcdc2ecac6282e50a9132d9fb5402d5ee5462d53435b2d5229572d0f51062cb01bd12c9722672c6f002a2c190bca2b862b142b779e782b767dfe2a1bd2402977fb582968e4a728928e9e289126b3287fa47e27d2d1f427728ca42751fe08254a3a1424fe2ef524b8609f24a5767f2400c93d23eea4b423c4502723985ea5237f80f3231d8859227ab9b2207de36c1eed1d761ec3e0f71d9f53431d5b74b21ca3b56d1c0daa7f
  | 7, 2 => 0x6fff59976fdb358a6d4b91b06c57e2ae6943930b6656e8786641bd6a66171fe965bd3af5652a5a3f64c955b664773c6362108e6a617dadb460b9022060af1126609d0e64601561d65f6b37ed5eb01dbe5e5360485dad8de25d128af25d046e5a5cc1b7845c7faa3c5bed38c45bc1fb7259150af956896bf2550dad07541707815307bb3f5277a5cc51dec7ec51c9d13951b6e7194ed4ccd84ddf16174da3d25a4d7f52974ce1b05f4cd0d6ee49c90f4349b5260749b2888b4912bf6f48bace3b4827ed85481559b747c7b993471e3efa469487e946143c8945e61386457fbf504538917044546ac2440301554356d0bf42947e27400c50703fbf4aca3f7a5416
  | 7, 3 => 0xb1f4dccaae78e62cade60576ad013c87ac55a121abee3135abe49c9bab51bbe5ab018ff7aaf0cb7daad909f3a91ac863a887e7ada84184aaa61db144a57d62bba564cb95a3f9d106a2e9192aa074dcc4a01f44f29e1b6b8e9bd2e6539a6ebf03998d69fa9854aaeb97fd11aa966b72729570bb8b95231b67951da83f94a767f4902d9b1d8fd9ea318ed5edec8eb8e44a8d1015f98bdfa72e8b6e00648b5b16448917adf687f50b2687c153d984eafdf6841bb78e83b7cccb8359553282c350618221d253818ef19d80d4082080497a208041276a7faca8a77d3ed0d57b9883d87aaea52f7a6f5d927a3b160979264ee2781d5c3177d884af7508cc2071b96b85
  | 7, 4 => 0xf93803aff4f3f8bef4a9dc6cf4611808f0345e05f02173e5ef8e932fef4bbea3ebf8754dead66b5be738da94e725f074e6d716c5e178f8fce16ae4f7e01f3f84d8e94654d50839f5d48566dbd429ab9bd2994746cf9f8124cecb8dd2ceb8a3b2c9f0b7e0c9e893c2c752ae29c480f836c3e132e0c3a6019ec1881525c0f5346fbbb2f9c5bb273ed2b884762cb692f57eb5580abab26327da
  | 8, 0 => 0xf49f80c6efa17d4ebea7fe26a34381329a3d12339570bb8b8782eb1a82c3506182b066417aaea52f5d128af25c7faa3c541707814107d8883e738ef73ba9babf14b0c4af1362fa7c0cefe9c9
  | 9, 0 => 0xefa17d4e
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xa009d7788b54bae37c5f93e8
  | 5, 0 => 0xe428f9f0e0f60b40ddba9d20dcc68880d807b350d7094760d450e360d2490420d18760b0d09c8520c2d213c0bbf3ddd0ba4bb800b64af990b5b14860b46fcbd0b35327a0b26fc1a0b117b090adf4b780ad7b58c09f1e68609b2045b08cfe16d0896a2090853cbab08299e3707136a91070fea040705bcdc0705a97506f5642206e539460679d4df0608f8f305eb9431052d384905284b42050f5a180502392f04fa7a4004df5bc604bfb5ff04a176220438b9e70416188803acc010034db4a00301bfb002fe3d7202f2468802dd637502c884370295e7980268ecc2025050d3021e1fd001c13b6d01b70e4501acd8fd017da36d01405b62010cd27c01021b48
  | 5, 1 => 0x249d87752488cfd0241a80c423f8be1423f686b923f25cd523eea4b423e3a3f6235efbfa22b4fb94228a5ed6228031ae227ea68c2278b315222e04232228179b21913a052109be7620dcb0e720cef31720ab8fe520a35f09206ab3ef206a8c361fabd54d1f3a21391f14a6b51f074bd81dad62471d4e06961d373aa51d0d27601cf6bb761c6abfda1bcd7b0c1b9721d11b4e2f2219fc411319a3834e188829a41881e4c4181264d8180ed1b4172cbba61724817616fd579c16a7205a16783a9e161afdb91537f0db150fb34f14d54bcf146e2248145f3ea3141cefc313aa2fec13834da51337497112cf29cc10f95a7f0fecfb770f9eb9440f148f550e834b86
  | 5, 2 => 0x39c96eda3960cb343933caa139060eda3900d63038c73e993865d29137ef7c15378e803c36596bc336512993354d022e34f25b2e34dd7f5734ae2a5c349bbdff3495c2a53425131333ed536d33d11018331b9dae330318483288991b31f34f85318a57a7312aaafd30b48bab308a54b02fb7db492ee7fb3d2ecac6282ec212c32eae88262e499e9e2d76c6df2d5c47eb2d3ad3812c70adca2c397d2a2c1094eb2b779e782b021ef32a22a9642a1186712a0b774329ce2f38295a8dc0294c07932927144928e6557a286101a5284b83dd28479c4928475e3f27803d7326f2a83326a845ab26a5ab0b2672c7c7261632962598719c252177d124eaf94a24d2a78e
  | 5, 3 => 0x53ea4c8153791e5853292efb52aaed6f529f488a528c7256524735b75172953e5146e50e50dba75150b5672e508318ab5064b9c65063713c4f2506604efc7ed14e73e5ba4dfd82284df553084cc940854b509e624a55dc264a37f5e949bc17334910a9d348ec10c948dde8d848308622475094e2468a141f462f05b64621217b45a0ac5a45312ea5444cbcbe4414f77f43ac65b5425f7622425bafdf42550de341bdbbdc40e0571f4069a43c400344a23f87b5773f6a26863eb30c2c3e9f34ce3e9357713e3f3d863e2cc2f43dc07e983d4ad13d3cc415f23c86f2513c5229923bff8b663bfded923bf98f0e3bf5ba843bceb96f3b1e19693a526cbf3a02da0d
  | 5, 4 => 0x7a167c0c7a03651c78b3c76977eee42576e21c1876640a4f75916065748aa3a673864e8173323e2371c8091d70cc977670737c5c705f5edb6fa8776d6cddd7096c84bfdb6c44b1446bc2c5bd6ba401406b58fe516b58f8946b1661336aa4ca876a58be586a3d478b6a14561b69f09caa691d21a968f9c5dc68e8ebf967c3d7e96718cc2266e5c0ef6661e8cb663c058d65f9855165bc471b64bdcf4164b63b6c645c87136424cfb163f25c4263d97dc962542b7f621b3cc561a97a88606448815f7885325cb0314b5bfe8ff05ba3cdb75b752bc8595829d1584d17c657b4bf3456e85a0d564305f4563fc84b562133f95525055654fb4620546fd39e542ecf01
  | 5, 5 => 0xa097486a9f60d3d69f22641b9ee7c4c59ed145b19eb3dc369d8c03629d22a3699ce0d16c9b8614e19b806e659b52d3e09b0694959ad8eda49971a4719894f88e973beb61961427a99533cdfb94ff84459487c85693cd25bd93a1bb6f92e7c5c791d267ae903798688fc753ff8eb8e44a8e14932f8e0a77cd8d4a817c8d1cb9e38cf5a8c38cedd7b28cea5ae98c49da128bd490958abb0e9d8a724912889a31de87c365bc8771663c8735cf9286b3b8ec86543497859e41e983e4a4db838874eb829e96b48221713b815d7a1b81534cf380f6f67d803891bf800527f07f98546e7ea9432a7e6f49ec7d153fc47ce1e2e17c85e2f97be8f3fe7b43d4df7ace701d
  | 5, 6 => 0xdc9f62d8dc8343a8dc08ed3ed7e92825d7d40ec2ce648cb9ce1bc55ccdeef5efcd17bec4cc819c1bcbb4a9b2ca3033b2c9dac24cc795e54ec7609bdfc7453b3ac65f8694c435ce34c3e132e0c10f8ab3c0f00574c00e2606bf84e08abf4ae296bd296e1dbad94087ba47814cba0ff4d8b912a257b90cf371b9078ca9b8f5c7fbb7b6384eb637c86bb3d874a1b383b02ab33c1a13b26327dab1eed341b136d98bb1297ebab0981b42af5a58f1ae1bbc5cada62457ad013c87ac5fb1d9aa6ff389aa42bfc3a9bd3c27a993fb88a9656b6aa77cda4ba670be89a5a13ecca5a0f4b1a5377745a3e71398a25b7aeea24e1e48a231da67a165aa81a157bc5aa0f7d499
  | 5, 7 => 0xfd5da977fcbbfaf6fc6aaf31f9c794b1f3024a55f2dea15bf2acf904f0078d82efa17d4eef058d2eed103450ea4dcb48e2857fd9e10940d8e0070244e0015ddfddb765dd
  | 6, 0 => 0xbf3670c0bc5e6020bae98a50b7dd60a0b5b14860b2a332b0a8dc5cf0a61be480a380fc30a35dc860a25075a09fdef8809dc854009dab53a09d5615e09a3232c09a12c78099ece26099aef8d096b0ed2095a44c808980159088ebb0d086040e8084a4566082031f507bf765a07b8f21a0705bcdc06da2e1a06b511bd064f9e7406019dab05fcac1305f5717904bfb5ff044729d303c9831403bcbc4103a35d590392a8d903657ea2031461f9030dfab6027c0b2b024fd19e02497a6d02306dac0226ab11021cb8f4021baa5a01b9732901b70e45019bbd4b0182b93501405b6201353983011c8f1e01189339010ba58b01026c1700f4022300adc970006c1047
  | 6, 1 => 0x17f93a5d17e6bf4517876835177093bc16ae8929162675ad15e08319155b6f1b150ddaea14f8882514db623014ce223c14b0c4af147520061462630014528793141183501405f3fe13b036381362fa7c13551e0c1302a2f812f2d58512d6352212b8c9db12b537ef12a72da9126e97ee121f7bb111ebd1c811c59d8f11b7ce5e11a4e43e119b0b5d1167d7891127d15510f4278d10f149fb10d1b17e1097cc64106f34e51069db9c1053e9c71044223e1010587a0fe19c5c0fb06cdf0f9a0ca10f6d3dfe0f48b5ec0f0bc0450ef90d560e02cc7d0dad0fda0d8b24590d7094760d2490420d17c8240cefe9c90cd870c10cd22b980c8fad9d0c64c3c50c6074d4
  | 6, 2 => 0x22ceb16b22a5dc5b228031ae227ab9b2227990fd22083c4f21f96cdc21c7cd3d21bfff57212c08b520e1ea5220bab56320b8077c209ce8d1208b0b892066ced51fcb35da1fb2228c1fa6b1fa1f057ac01e67cb1d1e420a531e3ca1431e1f96351e1df6291e141f1d1df89b351de750931db0362a1d8712331d4e06961d3f3b8b1d3f22fa1d3f05f01cedd7051cbe20081c9986601bdd03901bab713a1b7e503b1b5e6d211b2931cf1adbeb3a1ab8937c1a728e0b1a2402cd19f32fed19d1ffd519ab937d19919a8c198c49b21975b3ab196e94541966636f19558cbe1934babf1930601818cbcb9c18996982185a9a641838e720181df2c01813c59817fe38e0
  | 6, 3 => 0x2cd8dda72cd549322c86a08e2c8118412c48308d2beee1d82ba50c132b862b142b79616e2b7297ec2b68216a2b4fcd662b2ae1b12b03bfc02ab7f9bd2a5e44bd2a56bdfd2a1e0b6429abaa2e29a049942957b328293190302906c2e628eca82c28e6193128d4311d28bc6b5028a98101284a38222825de5b281eae95281db99b281bb13327d1405427cf95c2279a09c527228b302722518d2721ad5326f5ac7f26c655a626c3b2da26c0a04d26b171ed264e2d2f2611e0d825f6626525e1a916258a6835258514e62533b65c24a5767f2490b5af2465398824539060244e31f6244404ce243b6caf23f25cd523a270e6238eda8723495a2222f4046922f24b18
  | 6, 4 => 0x3a75c9c23a37aa813a14cd883a02da0d39a11e37395a886f3954792f391871c139060eda38f06e3f38cd428e38cba3a738c70355389ca32e3869f0ff384ee1943762fd62375a8d59370a26d636eb7593365129933633991935f05b2135e37f7e35c20d253599d5943596d88c357dbd9f34f550d734de9a2e34d01e57347c6b08345eb40e34036f4233f7eb1f33d1101833a14da632eb1a4332914f8f3264f9ea3254b0b13237ff2f3233d7a331b1a5e9313a99773132262831294358311f612830e5d95630cfc63a30590280303c11f7300d71be2fac9ed52fa4ba5e2ebc3a302e8eb2fd2e8098572dedb7a12d7fa4ee2d4a0ad82d2fb5f02d0b0a322ce30acf
  | 6, 5 => 0x4554a92d452ebb524518e8d344f0c47b44ae39a94481cf1d4474e55e4464f8f3445be2f64420be6143a281ee4350f58a42ce64bb42ad8a1042947e27426a3500425ae82e4222a7884210774341fdbd3341d3df9141bc73ee41874608416d66fc4134e47a4111efac41112cfa4107d88840c31b77406be868401824263fe2ba6f3fad0a693f7774333f75ffd03f7243763f5f64b53f28c5b23f0c8a293efdaff43ed83b4e3ebed30e3ea6c8c33e9f34ce3e90d9853e768f8a3e738ef73def0a373de4570c3da096a63d39e5d73ca152b13c61a32c3c4998f53be245f93bca2aff3ba9babf3b9076ce3b8cd3003b5d43573b542e083b51cf553b465b7e3b28b587
  | 6, 6 => 0x54cf0090547a4e99545510d054315dc654170781531d697f53115bcc52ca46b3529abea652881384523e4b83523c50bd5194e50a5194e25f518f2dad5185be835116e33550d5e53b50cea94f50b4852f50a19b0f50891fee5059cdcb50471a5e4f47d5b04ea4a9434e97d1ab4e55ba4c4e4911e44e133be74dd5eb5d4dc84ef44da3d25a4d9c7c234cf0021b4cd1060d4c9b1a314c6a1b344c60ecfe4c1cb2944bfc8df74bc312f14b27d8d04b2155074a5bf09b4a4495a64a2496ff49bc17334974ce894942c812492126da48abf1ff489fd9fd4895df4a486663a147aa1adb47a24998479fc6c4472876c9471a91b7467512d34656967e45d1358c457210cd
  | 6, 7 => 0x613b883b6126050d611c1492609d0e6460885ae0601d96756019361b5fe8331d5f87c25a5f7949695f732f0d5f6b37ed5f5730f55f4659fa5f01f0475ef445a45e97b1745e2feb7b5e09d3f85d906ae85d8093fb5d79652e5d780a6b5d22ef5d5d128af25cfebcbf5cdac1955cb980f75caf5eaf5c7faa3c5c6c07d35c515ba95c4fb9535c21b93e5bfcf9805bfc5c655b9d64145b8de5f85abe73c85a8141f45a29c0b059ee613e5928ed3d590f626c58f0f87f58baeaaf58ae60ad587989455853167d57f1ab2f57f1a3ee5792389f573d0e725710dc575642e0a8563fc84b562e4625561588fa560005c855c6c957559ec96755741fe85548c8865540c079
  | 6, 8 => 0x6dbdf35b6d332c586d2d17996cfb903c6ce6ec666cdf9d6c6ccd19e46cbd9b5e6cb230af6c7137b36c4537fd6c0226816bebdb5a6bcbe93f6bc7c92c6b96090c6b2251fd6afe0f5a6aceb71b6a9bcdb36965de336960e11468c17eaf68bc4ec768aefed168900d84682e47016814ce7e67b97e6d6744bfcd66dec8f0664af62d662c987866052bbe65fd332865fac0c465f555af65babad365b5e5956566a455654d85fc652d12fb64ef770264baff786460b04f644edd66644dc32a640d9de463b8833d6361f059633854816325442163049af162e136a362ce55636292636b626bf73c623eb3b061e0f83561d90a4d61cdde9361bbdb2361b1053c613d986f
  | 6, 9 => 0x8141e47a80f6f67d808f4afe80320763801f1d437ef781747ecadd757ec43e667ea13a0e7e832c367e31e05c7e25e6c67d655db77c3570777c2fe8507c0c96667acf4fc07aaea52f7a7b182f7a6fad2979ef832879ef2c16797b105a78dc555c787fbab3781d5c3177ef10f277eee42577dc26d2776ee4407701a6c57631a63074d6f62674b2cc0b74b18e97748028cb747b8e8f747732b77476ca8074689730745dd68a74350ca573eb039973864e8171b824f371756e7e70f05c8170a374a97052fe07702a77f87010d59a6ff6e2256fef19096fda65c06f5bea4b6f4eae596f281be96f1e3d786e953b336e5c76bf6e328c4f6e2ef7986e1401c26dfe2f43
  | 6, 10 => 0x8f68d2c48eb8e44a8e8d809e8e5c1a8d8e0a77cd8d93e2e28d8f6fa38d68d5958d5ac9078cc6b0ab8c58b7ee8c4b12318c47393d8c00885b8bdfa0a38bb600a78b8fa5ba8b6f81648b06a4688a9c7c1c8a8978528959b6ec890f0e9988410d5687f2b8d187d3d45087b607968782eb1a875c52a0875c44d98740ab4e86a002438651506b862e81a185fe33d185a1f636854b37038507146b84f1a21c84999525847b4b0a840bb8b2840256de83ef19ca83e5311383a2430b838874eb8382fcca837cee958371bc08835915458351229c82c3506182b06641827da032827693cb81f9c0ec81e3b31581ddf74e81bdc94081764d9f817620da8174b8eb81534cf3
  | 6, 11 => 0xa20e1cdea1c0ef4da181e5cda10d8e89a0f9aeb4a0d0a890a0b23834a0351bc7a01444d39fc60e359f1fea7c9ea7476f9ea1b96e9d5af1e09d33df919d2246349c88fbaf9c00e8e49be467c69b624acc9b4118e19afdea9f9aea66809ae07b219a3d123399af313c998d62ac995d968b9923a749989461aa986f41c39854af449854aaeb9838430b9820ea7197a946bb978fb281970bab229677cce795e17e619570bb8b956587e795604f8194d8e15894c5f73894bff321946a892a93b6e7c29376d27d931566d092ec556492df728d92bad39c9247361392129674920b6f519208a42e91e04729910ea04e90b8b53d909b2e3790160b8b8ff13f528fa9e4c0
  | 6, 12 => 0xbe3e8ac2bdc57d7fbad4c464ba47814cb9f99029b84c6e60b848045eb814ccbab7612b52b72b2c94b6f954ccb692f57eb5f6a96bb5f075cdb53eab7bb4b1c3b1b3d3beb7b39c8dcdb383b02ab2cce52bb2b2e167b22fe2bfb1469040b09eb758b037a77cb00410ddafa0822eaf8be352af208fd0af18766daf11787aae8f0da9ae66c741ae62089bae381ac2acea52f5acae7fa0aae14ca8aab89657a9e7433ca9bd3c27a889b75ca887e7ada85eca22a827593aa8113b9da73e1758a721e59ba65c748ea62969afa61f418ea5a95277a4a33323a48842c9a456ca9aa3ece9d7a3739e17a3438132a2fb4044a2aab4ada29e7211a255156da2183d3ea217d3f7
  | 6, 13 => 0xdea41665de53ce02ddbe0f3edbb24489dad57024dac67e43d9491aa8d80c3aa0d7d40ec2d7d381ffd724fa80d71f0508d6c6755fd63a014bd5d24cabd5af0ae0d44fa7bcd3cbce47d3afe6cdd25d16e4d13bb62ecffc5685cf9f8124ce80c4c8ce3371ffcdef9b76cd59d6a9cd1b14d5ccb71c3ccbf044a3cb1c891dcafa9e0fca2fed42c9ba3ab6c9a1bb8cc8a78a0bc85b7a1cc8488ffcc8285d58c7da9ad5c7ccb96bc6ab250cc63d621fc5b2c562c51de0f9c4d93435c45ae7b4c431cc68c414f9b2c3244705c2b50f54c2ad6318c290b594c1702d2ac0dc512fc0af244bc0885cafbfb893d8bfb225fcbed5b13ebea7fe26be9b135fbe691d6ebe649096
  | 6, 14 => 0xfe6b654bfdfefa18fd849c55fd5da977fbe22c6cf93803aff8aaa4eaf8489c3df8341dddf77ad21ff6b9ebf4f4ffb4f6f49f80c6f365d7a6f355aa3ef32b67d7f20e37c8f1f1b833f0e7c719efa17d4eef9a8833ef8e932fef058d2eeedf47b6ed7d8dc5ed6e5f46ed5f518eed103450ebfd6c79eb639aefea7c3df9e94def83e7de4535e7dd97b8e73a8477e63c47abe5f1122ae40c06ffe3efc08de3d394ace29f5ff6e268ddb6e178fd31e0f74839e08a368ce01f3f84df8d7722
  | 7, 0 => 0x19149f5c188120f01870b8ca1813c59816ae892916843c33163408721613cc4915598f471505862714db623014c4ee5e14b0c4af1480e6e8146dfcc813eff2a213b11e111360e4ee134db68412c9f09c12b537ef12a18ea912911c1711a4ff491184ce9a11261e6a10f4278d108d389f103c0c780f4e90a50e815fdc0da7c2e70d06e8cd0cc1522b0cb30aa00c86c5d00c71b8170c6c3bb60bae98a50b9c72df0b10e4040b0842c60addeeaf0aa731dd09fa0953093d98dd07aa42f90798f6de07338ea6063628ee05c3837705aa24fd03bc08e10324d9790319c19802f47b37029f682e0249f8c102082aad01b70e45010ac4f500a3bc5a00938f6b00908fe8
  | 7, 1 => 0x3539a709350117b934314ee233eb7e0433693bf73333e92a32fb7fcd328eee9d31fc0de731d6e11f30d5e2a53001f7392fcc5d562fcb9b9f2e7bce1e2d4bfb262cfbb4a62cd8dda72c46bee22c1fb0cb2bfaa8ba2bb3de2c2b2adfe32a1f679829dd680229936b2c281bb13327ddff6e272e52122721ad532712f5302680147a265e893b244404ce243ab94f2439f1d023a270e623542413234b3b7122f649eb22f24b1822e8123422845b3c22501e5f20be759b206ae64420526c431f7b8d121f2f8be31e9cab2d1e5ffe461e28777b1e1771bf1db9ec4b1d3f22fa1d11c9101d0875811cab95541c5425831b56bfcb1a62698f19d965a81966636f194081a1
  | 7, 2 => 0x4f9131484efb6c034e960cb74e6626c94e4911e44d6d05b64d0463f34c4ab7ee4c30f4b44ba3b8a54b860d684b44314f4a80d81f4a7dc2c849e2d91f499fec0b4957b76848d79e6747f8e9b7474cb47647252b0c46d9ab2e46b97d684605dc0044e0515244af0f6d4474e55e447019ce4459b3f0442533d743fd31f643c04f584387f8fa4371926f431d4bc242cececd426261c0419271494111efac4107d88840a7be373f7774333f39ce0b3ea8a84c3e738ef73dff1f103d230cf93ccba6203bd542c63ba9babf3b5c954f3b51cf553aa619803a0e6a1239c47b3a39aeb8e8383f62ba3715366e36963e3e35a2394d35838daa356fbc12356232133545524b
  | 7, 3 => 0x6abdfa626a40d81b697a20d2697146236968fb516960e1146836628c681b311e6814ce7e6712f13766e5d74166becfc065ca661c6560822364b47ff664a4ef7b649392ed643d7c71636861a163122b3862c42fd262314f1c60cac17c5f971a325f07c5e15e5aa8e95dcde3895da1bd675d78d1685cff4ec55c5a13245c53f3345c3c3ac55c2670d65b96f7ca5a70db745a0d254059c8ac61596f167a58a27f90588f8e3a583fb40c582cc9ec57a0f20a578dbc7c571fb2125710d6cc56b71f0a56663dab56421795548f34c0545a64e853b38e7d53918ac253642a41527c3eb851f7845151e8250850d7825750a9cf3f509a5ad5502b08da4fcc44234f95cbd6
  | 7, 4 => 0x8a8978528a7bcc688a09c3d88939fb0188f4a5b088e695af8874f54188620b2187ae69b98782eb1a876487af865d174d8644905d863adb15858d4e768584d33c84f1f286849995258425940683e0393982b0664181f9c0ec815f13d581534cf380e6ba2880c4ff17808f4afe80604a0f7e95fb4b7e832c367e3f38e17d655db77ce380927c9cf3557c894fcb7c2fe8507baaef5079a122cf7969d0d578bfe4dd78a0d2237888088d776947df775307f075f3befc75dd03c174d9390273756e2a7368aa657329eac472ee7a667277b522724a020a7227a3f7720b91177193ec2c71756e7e70df00496fbbfdda6fb975de6f802e8a6f7531746d1e9e116aed1f36
  | 7, 5 => 0xaff53364af11787aacbccffcac883682ac4ca8ceab3598abab22ae8ba98d7fb7a91d1ed4a8f52612a8dc5b16a8cf3e23a8113b9da7f713bfa6b295c8a693548da4f7e5fca4796afaa3438132a320f671a2639c6ba20e1cdea0f9aeb49feeb7139fcc82039fc759889f99c8339f3b15ab9ef9d0bd9e76a54e9dddb7799d3838729c88fbaf9b4118e19b22606b9a6e643a9a49eb4b9a3d123399b70a95990b950698400668978b969d95c00f2a95359a8394ee54349492baf793ffda4193b1546b932bc5999291e65a914e67da9004a7e08fcd41c38fae4ff98f3fc07f8dc169008d93e2e28d348ffa8c80ee928c739ecd8bfbee338b9737868b06a4688ab70a54
  | 7, 6 => 0xd82f0806d79c2750d793c3a8d77b8703d7689ce3d71f0508d70ee1d9d596e944d585dc22d416c17bd3cbf8bed38b288bd35fe8c0d2d78723d2c56f0fd2a81be4d1ce41facf3b72c2cf338495ceaeed96ce1bc55ccdc890fccdbb2040ccbfa9b5cc376f60cbb5c97ccab863c4ca2333a5ca1be471c7806141c51de0f9c4ba4b73c459a306c414f9b2c3d3b4b6c10f8ab3c1029866c06fb7b0c02e3cbabffab0babfe7c69abed5b13ebea7fe26bde303d5bd92b21cbc24559cbbd7346dbb4453b7ba692e42ba438066ba309646b9900c0bb80714f5b7612b52b6c637d3b6bc81b7b629597db49b410eb3a49f9cb2dbb0fcb2983c36b1cac194b1be7e3fb137e0de
  | 7, 7 => 0xfddfcd75fd131a48fbdf5e7ffa5125a6f8aaa4eaf877b20cf7fbb7d4f7e4d156f553222ef49f80c6f45f6b81f32b67d7efa17d4eef7c2e9beed02179ee596d49ee3d40c3ed50bccced103450eb72f88eeb615924ea28f22de911bff6e6b35dd5e6a073b5e6479495e5d49e08e4cd3ddfe3d65841e187f9dce141b924e07ae18bdf8d7722dee67c22dd4d5431dc6cffa2dc3b21bcdbc62095db800352
  | 8, 0 => 0xf553222ec51de0f9bed5b13eb1be7e3f8b06a468815f13d5808f4afe6abdfa6253918ac24e6626c94459b3f02cd8dda72721ad531813c598
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x434402926010000101100
  | 5, 0 => 0xa2900404000000100000001d20c1201a48804020000000d0a4210000000004a6880403491008000000000800801024090040000000010000000000000002a8880403493008040000001d40812020000000748104802a26010080081100a6082402000000110240100524c02012088040200000004822010000000000000000034c1048068840900d2440200000000074910080800828808004110042908400000000000000001d24402028698840200000006982090152041200a4980402000000080000000524402000020220000000012a2641005448020100000006411008040000000d2440201a488040000000002984090100000003
  | 5, 1 => 0x20880403512008040000001524402004290840200000010000000180000004a6082404004244048220100000000000021a2034910080082201010000000100082201481048080000001d244020000000001481048040080880524402000000000751200804000000052041200a89804020000000e922010000000001000000014c104804000000180000004a61024048120080292201005108120000000000000000090a4210000109101a48804008521080aa04090154041202a88804020032041082201000000000000210206000000088220100d2041202a6102401512008029220100800000010020a20305210804000000254081202
  | 5, 2 => 0xa88804000000000e902090100000004000000080000000000000018000000442908401501048080000000d14c02010000000685210802902090100109101a690040145200800008088000000003001022000000000ea24010000000000a4082400812008010240100d3081202a8880400004144110a4210000000003000000014910080292201000010d10182882402000000010a4210100000002a40824000000000e8a6010000000004a4880400000000028a40101510812000019020748104808000000000000000a48804014c204806982090100000001000000055131080000868800000000200000002000000040062081d1081202
  | 5, 3 => 0x24110080000620818000000300000007453008028840901000000040020220148104802186010121484202a2102403513008000000002524402000000000000434402a240100414c4201a4980401442048090a4210000000003000000080032040ea2201015108120000000007513008050a42100800c8104000000094c20480400000020010d10000188206000000050a421008000000100000006852108050a4210054480200a810240200000009024010000000003000000040000000000000025448420100082201511008010a4210153081202a48804000032040c0000000a04802010000000485210802884090080000002
  | 5, 4 => 0x951100802984090100000004409004034910080502401015448020000000002812008010a4210051480201a898840151100804000000200000001a8880401442048040000001d3041201001822080000000c8220101104402010000000881200800000000110440200a6900400000000129a4010000000003a880c4000042040ea262100000000040000000151100800000000010440200a8880400000000100000000c34c8201a8988401513208050a4210052440200a8880400004204080000000000c8104a2102400000000128a6010000000004000000020000000800000010008010220880405491008068a4010021484200
  | 5, 5 => 0x145200802984090000109101a808240441100804000000000000004000000054c104800008288200000004a8988401442048000000000d30812024090040000000005024010152041200a2102400000000080000001800c0102a29004040000000aa20110080000004a210240000000012884090152440200a690040000000012a220100414412010000000000304410000000080000001a290040200000008000000080000003a68804010d310806a26010080000000a81024000000001082201000000000000000008001044000000000800000020000000681200800000000000041100a290040400000004000000080000001
  | 5, 6 => 0x40900400000000000000001544852010000000400000008000000010440202a2900404000000069a4010110440200002182040000000400000018000000400000002003104128a40100000000000008220200000006a22010090440202a408240000000004000000054480201a8082405452008050a42100d1480201a808240081200808000000200000001a48804020000000c0000000510812010021a20200000012982090000000004a6082400812008029820900204802020000000800000012884090000000001208804034810480400868808010510100190208000000128a401005304120000000002000000090a4210000081101
  | 5, 7 => 0x242908404000000040000001d3081200000000048521080400000008000000000000004000000090a4210100000004000000094c204804000000080000004
  | 6, 0 => 0x190202812008000000000800000030000000000000008000000000080101a4082402000000100000001800841010020a202003104100080880000411010000000200104400000908100002101a60824014c2048080003080d4041202a210240200000008000508100000004000000034810480000000008000000000102204000000000000002000000034290840400434400008288080000002000000060000000c0064081000c4100000000034c20480800000018000000400000006004044000020080a0480202000000020000001000400810000000000000007491008068a40100800000040010a203481048080040880524c0201
  | 6, 1 => 0x10a20200000004000000080040100000000060010040800000020004010000000004000000040000001800000030000000400008400002008000000000a2102404000000080000000800061000021220000100400000000254480201000000000000000c00000010000000300000004000000100000000800021010001c2020000000400000018000000400000000812008080003081001091010000000800018404000000180000003a89884000032040000400808008510200000008001004000001080000c0102000000000000000a9820900800000030000000800038400002008000000004a290040200028404008408100041100
  | 6, 2 => 0x34520080000000000000a100000000040021440800408808010110000000002004344040040881000000040000c200000000040005080d4440200000000020000000c0080880000401010000000600000000008088080040102a210240000214400000000100000002001002000000000400000018000a10100000006000000040064080000000010000c20400000010002088000000000000000020020440000208800000a1020000000200038400006408000000004000000080000000c00000020000610000000000000000040003080800c010000000000000000128a40101000000030010020441100804000000080000002
  | 6, 3 => 0x20000000c000000200000003000000040000000000000018000210200100202000000100005081000000020010020000210408000000200000003a6880402004044000020880800000030000c200003104040000000000000030000000400000004000000200040100a88804004110080000000002048020000000001452008080000001800411010000c200000000100000001000000040020a2020000000d02401000000000300000008812008080062080d44c4200a80824000021440000000008000a100000000060001840400000019044020100000002004144040000002000000040008220144204808000000200000000
  | 6, 4 => 0xa210240000430408008288000000002000242020000001000808800001210200000008000000129840900800000030000c20041100806884090153041201000000020031440000640818000000000000002003004040000002000000000000000000000002a240100800401000020220000000002a020901214842010000000600000000000508000000003000000054910080800428800000000142908404004044040000002000000010001420200000006902090080000000000000080001840aa26210051480202a488040200404402982090000040100002122020021040000010800010d1000010220000000004006408090440201
  | 6, 5 => 0x82200000000100000001d40812020000000200018404000000100000004a48804020000000c00000018010d1000000000200200408004288051081200000000080000000c00808800000000400000004000384000000001800061000000420000000010000000000000000001022040030040800400810000000000000008000000100064081000401020000000800008400006488051480200000000008120080400000020000000300000008003004080000000a048020000100205452008000000000800c8101000822000021440800840810000000400000002001004000042080000000010000000800000000000000180000002
  | 6, 6 => 0xa2900400000000000000002000021000010a2000030040400848800000000400000006001004080042080800c41030000420000000010000000200085102a2102402004044029020900800021020001c20400000004000908051081200000000000000000a922010080000002000000060000000c00000000010d1000010a200000484040000002000000000000000951100800000000180041100a6082401511008080000001a0480202a89004020000000c00000020000000300000008002144040000001800000010008220400000011024010000108102a608240400000000006208080000000001882020021040000640820010d100
  | 6, 7 => 0x40000000c00000008000a1020000000800424400008488000000003000142040000000000408800000610100190205452008000062080544c42000010a200000000100000001800000030000000144204808000000080109100001082000043440000428800000000400212202000084000000001800000020000000400000008006408180000002000000074c2048068840900000841020010a20000008408002088000000000001802014d100800000000200000004000000020000000c000000080000001429084020000000c00408808000000200082201512008040000001d3480202a290040200400408000000100101100
  | 6, 8 => 0x1420000404400000000080081100000000020000000c0000001800000020000000881200806982090021484201002182040000000c0001081000000000010a200000000000042081530812020010820000000000000000190440202a40824020020040000620810000000200000008000000080003080214842020010a2020000001000600800000000400000006004344000042880000c8101000000060000000800208800000000100000002000000040000002000c4102000000080001840aa0209010008410000014200001044080000001000021000000000200000008000000080000001a608240000028400000000000002100
  | 6, 9 => 0x24204000000100000000000021020001c204000000100042081001091000008220200000000002088080000000000000068120080800000005308120100000000001044010a4210000000003000000020031040c00428800000610200108200001044080001080800000040001c202003104010240100000851000019020200200400008088000000003a4880404000000100042080d204120100000008003004040003080000000010010020000000000000308000084101a6102402003144040005080000000030010a200001044040005080000000030010820281200800000108080080102001802040000000c000000180000004
  | 6, 10 => 0x18820200000012884090100006101000000080000000d0a421000000000000000000000000129220100000000000010220000000004000000080000004000000000000000c0000000000061010000000744204800000000154480200000000094c204808008488000000001000822000000000c0040080800c010200000000000000128a4010000000003000000080000000c0080081000000040000000600420408000000200000002000822040000000c000000021484202000000060000000400000020000000200004200000000010240101000841000000000400008400000000080101100a21024000000000d024010100000000
  | 6, 11 => 0x80000000c0000001000841000000000800430408000000100000000a80824040002840800208808000610200080200000000000000001800121000000000200204400002008080000002000000080030440000000025304120000000000002144080000000d1480202000000020000000c0080880d1480202000042000010040400010808000a100000000054c2048080000002000000030000c2000031040c0000001000021010001c20349300802a26010080101100002022014520080aa220100800061024290840400000008004088000002102000822000020440298209010000a1010000000600048400004208000105101
  | 6, 12 => 0x1902040000000c000308000000000000000080000000aa04090080000003000000075130080400000010008110000000000000000100000002000000000002420200414400000000080000003409004020000001000428802148420000000000000000080020880800000040001420200300404000000080000001002182040000000000408800000000200000008000000080000000a1484200000000095120080000010808000000400004200000000050a4210100000000a808240400000010000000100000003000000054810480800000020010810200188204000000080001080000841020000000800000000004288000002102
  | 6, 13 => 0x182202002144040000001a1484201000000060000000c0000001800000010000000400000002a24010000000002001002000000000c0005080000000040000000800200400000000000000002a61024040030040400420800008110000000002000000100000000001001020000000951300804000000000000002429084000020040000000020010110000004204000384080000002000c4101000000060000000c004008151480200000000054c204804004288000000004000000040000000000000010000000400218204000000100040081000000014290840285210800000000200000000000000040000000c000000180002101
  | 6, 14 => 0xd0a42101000000010000000400000010004288000000004000000060000000800000020000000400000008000000000000000800c01000000000400430408000000121484200000000000000000c0001080000000020000000800000010006008100081101000000040000000800000018004110000000000000284080000000a14842010000000000300408000908000000004a408240551300804000000180000003002022000000000c008088000000003
  | 7, 0 => 0xc20200204404006008000000001000000060030040800428800004110000000000000000000000001800000030000000400008404000708080108102000042000000000800620810008110200000006001004040084880000021000000000800048408000000000006100000000000000000c00030810010810200082204003104000005080000851010000000600104404000000080041100000000020000000000090810000a1020010820200000004000000180012101000000040002840800000010000e100001022020000000000000008000610100180200003104000000001000000010001420000000004008008100000001
  | 7, 1 => 0x400000008008088000000004000000080002840000000020008410200004204000000040003080000811020010020400000010006208100000000000142000000000400420810010c102001882020000840800000000000000100000008002144080000000000000000000c202000000080042080000021000000c20000000004004088080000002000000080002840400428810000000100000000003004000005080000c8101001002020000000400000010000000100108200000084000080880000021000010a20000000010000000180000001002122000000000c00000010000a1020020a2020000000c000000080000001
  | 7, 2 => 0x600000008006408100000000000000060000000c0040081000000030000000400424400000000180000000000000040000000c002088100000001000000020000001000000018000000400000004000000080060080800000000000420000104400000000100040102000000020000000400010810010910000000002000000040000000000c810100000000001004040000002000000000000000200000010004088100101100000000020000000c0082880800411000000c20200000004006208000000000000000060020440000090800000000100000002003204040000001000000000010020200000010002008080000002
  | 7, 3 => 0x840800600808000000000000004000000000003081000061020000000400028408000000080000000000000040040440000000000000610200188202000000000000000800000020010820200008404000508100000001000000080020440000640810010510100000006004004080000000000061010010020400000010000508000000002000242000021440400208808000000000218204000084080007081000851020000c200000000080040080001001020010220000000010000000180081102000142000000000800000000000000200004204004144040000001000000020000c20200104408000000000012100
  | 7, 4 => 0x600000004004008080080100000000060000000000010808000e1010000000000000004000000080000001000042020000000c000000000084101000042020000001000000020000000200000000000000080000000800000000000c202000484000000000000411010000000200000000006008080000003000000000000000400428808000000000000002000000100000001000000020000000400300408000000000006102002102040000000c0000001800000020010020000048408006408100000002000000040001840000400800000000400000000000000080000000000c41020000c2000000000c000000200006102
  | 7, 5 => 0x20000000400000018000210100000008000084040007080800000030000000000404404008208100085102000000020000000000000010000a102001802040000000000000010000000200210204000000100000002000c4101000000000021440000090810000000000000006000000040020080000c8100000000020000001000030808000e100001082020000000000010808000000000180204000000040060081000000030018020200210408000108100080100000000020000000c0042880800000000020a2000000000c00000000000000200000006000000040000000800061020000000200214408000000000000003
  | 7, 6 => 0x108200000084000000002000021020001c2040000000800070800000a1000010820400000000000000080000001000000020000000c0060080800061010000000000000000004288000000000000000000020040800000008008010200000006004044040005080800000020021820400200408000000100000001000242020000000800000000000000000108204000084080000000800021010001c20200000000000000100006101000000040000000000420800000210000100200000084080007081000c81000010a2040000000c00070800000000000000000000000080000001000851000000000200210408000000000002102
  | 7, 7 => 0x84000000000000121010000000200000010004208000000002000042000000000400000000000000000000004000000000042880000841010000000600008404000000200000002002002040000840000030810000000400004204000384080060080000851010000000200000008000108000000004002022020000000c0042080000000040000000000000004008608100000004
  | 8, 0 => 0x80000002000000040000000000000000000000100000000000000000000001000000000000000400000004000000100000001
  | _, _ => 0
def widthAt : Nat → Nat
  | 3 => 40
  | 4 => 49
  | 5 => 58
  | 6 => 67
  | 7 => 76
  | 8 => 67
  | 9 => 58
  | _ => 0
def NN : Nat → Nat
  | 3 => 8
  | 4 => 91
  | 5 => 451
  | 6 => 710
  | 7 => 294
  | 8 => 19
  | 9 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 3
  | 5 => 465
  | 6 => 943
  | 7 => 487
  | 8 => 14
  | _ => 0
def facts : List SliceFact := [(Restriction1.dom, Restriction1.roots, Restriction1.goal, 7), (Restriction3.dom, Restriction3.roots, Restriction3.goal, 7), (Restriction4.dom, Restriction4.roots, Restriction4.goal, 7), (Restriction7.dom, Restriction7.roots, Restriction7.goal, 6), (Restriction9.dom, Restriction9.roots, Restriction9.goal, 6)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 365, 9, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction1.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction3.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction4.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction7.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction9.lower⟩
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
private theorem tagChecked_360 : ∀ i, 360 ≤ i → i < 365 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 5 360 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 365 → dat.tagsOK i = true := (range_split (range_split (range_split (range_split tagChecked_0 (range_split tagChecked_12 tagChecked_24)) (range_split (range_split tagChecked_36 tagChecked_48) (range_split tagChecked_60 tagChecked_72))) (range_split (range_split (range_split tagChecked_84 tagChecked_96) (range_split tagChecked_108 tagChecked_120)) (range_split (range_split tagChecked_132 tagChecked_144) (range_split tagChecked_156 tagChecked_168)))) (range_split (range_split (range_split (range_split tagChecked_180 tagChecked_192) (range_split tagChecked_204 tagChecked_216)) (range_split (range_split tagChecked_228 tagChecked_240) (range_split tagChecked_252 tagChecked_264))) (range_split (range_split (range_split tagChecked_276 tagChecked_288) (range_split tagChecked_300 tagChecked_312)) (range_split (range_split tagChecked_324 tagChecked_336) (range_split tagChecked_348 tagChecked_360)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 8 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 8 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 8 → dat.check 3 i = true := z3_0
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_84 : ∀ i, 84 ≤ i → i < 91 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 7 84 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 91 → dat.check 4 i = true := (range_split (range_split (range_split z4_0 z4_12) (range_split z4_24 z4_36)) (range_split (range_split z4_48 z4_60) (range_split z4_72 z4_84)))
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
private theorem z5_432 : ∀ i, 432 ≤ i → i < 444 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_444 : ∀ i, 444 ≤ i → i < 451 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 7 444 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 451 → dat.check 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 z5_12) (range_split z5_24 z5_36)) (range_split (range_split z5_48 z5_60) (range_split z5_72 (range_split z5_84 z5_96)))) (range_split (range_split (range_split z5_108 z5_120) (range_split z5_132 (range_split z5_144 z5_156))) (range_split (range_split z5_168 z5_180) (range_split z5_192 (range_split z5_204 z5_216))))) (range_split (range_split (range_split (range_split z5_228 z5_240) (range_split z5_252 z5_264)) (range_split (range_split z5_276 z5_288) (range_split z5_300 (range_split z5_312 z5_324)))) (range_split (range_split (range_split z5_336 z5_348) (range_split z5_360 (range_split z5_372 z5_384))) (range_split (range_split z5_396 z5_408) (range_split z5_420 (range_split z5_432 z5_444))))))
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
private theorem z6_696 : ∀ i, 696 ≤ i → i < 708 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_708 : ∀ i, 708 ≤ i → i < 710 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 2 708 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 710 → dat.check 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_12 z6_24)) (range_split (range_split z6_36 z6_48) (range_split z6_60 z6_72))) (range_split (range_split (range_split z6_84 z6_96) (range_split z6_108 z6_120)) (range_split (range_split z6_132 z6_144) (range_split z6_156 z6_168)))) (range_split (range_split (range_split z6_180 (range_split z6_192 z6_204)) (range_split (range_split z6_216 z6_228) (range_split z6_240 z6_252))) (range_split (range_split (range_split z6_264 z6_276) (range_split z6_288 z6_300)) (range_split (range_split z6_312 z6_324) (range_split z6_336 z6_348))))) (range_split (range_split (range_split (range_split z6_360 (range_split z6_372 z6_384)) (range_split (range_split z6_396 z6_408) (range_split z6_420 z6_432))) (range_split (range_split (range_split z6_444 z6_456) (range_split z6_468 z6_480)) (range_split (range_split z6_492 z6_504) (range_split z6_516 z6_528)))) (range_split (range_split (range_split z6_540 (range_split z6_552 z6_564)) (range_split (range_split z6_576 z6_588) (range_split z6_600 z6_612))) (range_split (range_split (range_split z6_624 z6_636) (range_split z6_648 z6_660)) (range_split (range_split z6_672 z6_684) (range_split z6_696 z6_708))))))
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
private theorem z7_288 : ∀ i, 288 ≤ i → i < 294 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 6 288 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 294 → dat.check 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_12 z7_24)) (range_split z7_36 (range_split z7_48 z7_60))) (range_split (range_split z7_72 (range_split z7_84 z7_96)) (range_split z7_108 (range_split z7_120 z7_132)))) (range_split (range_split (range_split z7_144 (range_split z7_156 z7_168)) (range_split z7_180 (range_split z7_192 z7_204))) (range_split (range_split z7_216 (range_split z7_228 z7_240)) (range_split (range_split z7_252 z7_264) (range_split z7_276 z7_288)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_12 : ∀ i, 12 ≤ i → i < 19 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 7 12 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 19 → dat.check 8 i = true := (range_split z8_0 z8_12)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 1 0 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → dat.check 9 i = true := z9_0
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, dat.check s i = true := by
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_5 : ∀ i, 5 ≤ i → i < 10 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 5 5 = true)
private theorem rootChecked : ∀ i, 5 ≤ i → i < 10 → dat.root i = true := rootChecked_5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 10 :=
  dat.lower 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Restriction10
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xeaaae8a8eaa8a8a8eaaae8a8e8a8a8a8
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(340282366920938463444927863358058659840, 25, 89)]
theorem lower : Lower dom roots goal 11 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction10.lower)
end Top
def target (x : Fin 7 → Bool) : Bool := (311926760381603972849709821788871501992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [9, 4]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [10, 2]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [13, 1]⟩, ⟨.or, [14, 0]⟩, ⟨.and, [16, 15]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_114655

theorem PEqualNP.Outside.L_meta_114655 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 311926760381603972849709821788871501992 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 311926760381603972849709821788871501992 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 311926760381603972849709821788871501992 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (311926760381603972849709821788871501992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_114655.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [9, 4]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [10, 2]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [13, 1]⟩, ⟨.or, [14, 0]⟩, ⟨.and, [16, 15]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
