import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114998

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
def dom : Nat := 0xf000f00000000000f000f000
def goal : Nat := 0xe000a00000000000a0008000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (13, 15), (13, 29), (13, 77), (14, 15), (28, 29), (30, 31), (30, 94), (76, 77), (78, 79), (78, 94), (92, 93), (92, 94),
  (12, 15), (12, 29), (12, 31), (12, 77), (12, 79), (12, 93), (12, 94), (13, 95), (14, 95), (28, 95), (30, 95), (76, 95),
  (78, 95), (92, 95), (12, 95)]
def dictW : Nat → Nat
  | 0 => 0xa000a00000000000a000a000a000a0000000000000000000a000000000000000a00000008000800000000000800080005000500000000000500050003000300000000000300030000000f000000000000000f0000000000000000000f000f000
  | 1 => 0xe000e0000000000000000000e000c00000000000e000c000e000000000000000e0000000c000c00000000000c000c000c000c0000000000080008000c000c0000000000000000000c000800000000000c0008000c000000000000000c0000000
  | 2 => 0xf000a00000000000f0000000f000a0000000000000000000f000800000000000f0008000f000000000000000f0000000f000000000000000a0000000f00000000000000000000000e000e00000000000e000e000e000e00000000000c000c000
  | 3 => 0xf000f00000000000f0000000f000f00000000000c000c000f000f00000000000a000a000f000f00000000000a0000000f000f0000000000080008000f000f0000000000000000000f000c00000000000f000c000f000a00000000000f000a000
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
  | 3, 0 => 0xd5d874e51874f51474d51874ed1864b51874d51274d52244d51674d65074d35874d51c74d52074d55874d4d874fc9874d61854a3d874dd1874
  | 4, 0 => 0x1aa49875d51872a835461d01aa3069aa30e05d628c3af75461d75461ccbaa30e15d668c3a8354389354620ebaa45875f6a8c3aea8c391754628ea0a30e04069870a7f5461d75461c6baa30e25
  | 5, 0 => 0xd51874
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xe33ab222e2690e0fdf198aa6d14fb86cced34b128be739a5762f632f74b503e67005ddcd68cd62fd664e5d8e652a8d2052d6c14b515fd78850c24c0f121678390acc03af04a53fbe018756a5
  | 4, 0 => 0xf17f2879e3cb7005d14fb86cd1312698d0800d86c5ff406bc2e733f0b00891d2af0d8899a8a1b3049a61ff798ffe5e8d7ef0b14078772dd26e305cb13b92d95738d773281c82bc2a1c1a6ef90c554e7e065a2932
  | 5, 0 => 0xd14fb86c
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
def dom : Nat := 0xf0f0f0f000000000f0f0f0f0
def goal : Nat := 0xe0e0a08000000000a0a08080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(74277535725078705212825333760, 69, 77)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction1
namespace Restriction2
def dom : Nat := 0xff00ff0000000000ff00ff00
def goal : Nat := 0xea00aa0000000000aa008800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(74277535725078705212825333760, 90, 94)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction2
namespace Restriction3
def dom : Nat := 0xf000f00000000000000000
def goal : Nat := 0xe000800000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (69, 71), (69, 85), (70, 71), (70, 86), (84, 85), (84, 86), (68, 71), (68, 85), (68, 86), (69, 87), (70, 87), (84, 87),
  (68, 87)]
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
end Restriction3
namespace Restriction4
def dom : Nat := 0xf000f00000000000f000f0
def goal : Nat := 0xe000800000000000a00080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(290146623926088692221870080, 22, 86)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction3.lower)
end Restriction4
namespace Restriction5
def dom : Nat := 0xff00ff0000000000ff00ff
def goal : Nat := 0xe800880000000000a80088
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(290146623926088692237598960, 17, 21)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction4.lower)
end Restriction5
namespace Restriction6
def dom : Nat := 0xff00000000000000ff0000
def goal : Nat := 0xe800000000000000a80000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xf0f00000f0f00000f0f00000f0f0, 12)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction4.lower
end Restriction6
namespace Restriction7
def dom : Nat := 0xffff000000000000ffff0000
def goal : Nat := 0xeae8000000000000aaa80000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(78918677504442992529097359360, 17, 25)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction6.lower)
end Restriction7
namespace Restriction8
def dom : Nat := 0xf000f000f000f00000000000000000
def goal : Nat := 0xe000c000e000800000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(1246170260807362054288341569560903680, 70, 102)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction3.lower)
end Restriction8
namespace Restriction9
def dom : Nat := 0xf0f0f0f00000000000000000
def goal : Nat := 0xe0e0a0800000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xff00ff0000000000ff00ff00, 24)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction8.lower
end Restriction9
namespace Restriction10
def dom : Nat := 0xffffffff0000000000000000
def goal : Nat := 0xeae8aa880000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(74567682349004793901020610560, 81, 85)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction9.lower)
end Restriction10
namespace Restriction11
def dom : Nat := 0x222222220000000022222222
def goal : Nat := 0x222022000000000022200000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (5, 21), (9, 25), (9, 73), (13, 29), (13, 77), (17, 21), (17, 25), (65, 73), (69, 77), (69, 85), (81, 85), (81, 89),
  (1, 21), (1, 25), (1, 29), (1, 73), (1, 77), (1, 85), (1, 89), (5, 93), (9, 93), (13, 93), (17, 93), (65, 93),
  (69, 93), (81, 93), (1, 93)]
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
end Restriction11
namespace Restriction12
def dom : Nat := 0xaaaaaaaa00000000aaaaaaaa
def goal : Nat := 0xaaa8aa8800000000aaa88888
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(42255019997769383212868995208, 1, 3)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction11.lower)
end Restriction12
namespace Restriction13
def dom : Nat := 0x333333330000000033333333
def goal : Nat := 0x222022000000000022200000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(10563754999442345803217248802, 20, 21)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction11.lower)
end Restriction13
namespace Restriction14
def dom : Nat := 0xffffffff00000000ffffffff
def goal : Nat := 0xeae8aa8800000000aaa88888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (1, 3), (2, 3), (5, 7), (5, 21), (6, 7), (9, 11), (9, 25), (9, 73), (10, 11), (13, 15), (13, 29), (13, 77),
  (14, 15), (17, 19), (17, 21), (17, 25), (18, 19), (20, 21), (22, 23), (22, 86), (24, 25), (26, 27), (28, 29), (30, 31),
  (30, 94), (65, 67), (65, 73), (66, 67), (69, 71), (69, 77), (69, 85), (70, 71), (70, 86), (72, 73), (74, 75), (76, 77),
  (78, 79), (78, 94), (81, 83), (81, 85), (81, 89), (82, 83), (82, 86), (84, 85), (84, 86), (88, 89), (90, 91), (90, 94),
  (92, 93), (92, 94), (0, 3), (0, 7), (0, 11), (0, 15), (0, 19), (0, 21), (0, 23), (0, 25), (0, 27), (0, 29),
  (0, 31), (0, 67), (0, 71), (0, 73), (0, 75), (0, 77), (0, 79), (0, 83), (0, 85), (0, 86), (0, 89), (0, 91),
  (0, 93), (0, 94), (1, 95), (2, 95), (5, 95), (6, 95), (9, 95), (10, 95), (13, 95), (14, 95), (17, 95), (18, 95),
  (20, 95), (22, 95), (24, 95), (26, 95), (28, 95), (30, 95), (65, 95), (66, 95), (69, 95), (70, 95), (72, 95), (74, 95),
  (76, 95), (78, 95), (81, 95), (82, 95), (84, 95), (88, 95), (90, 95), (92, 95), (0, 95)]
def dictW : Nat → Nat
  | 0 => 0x3333333300000000000000003333000000000000333300003300330000000000330033002222222200000000222222220f0fffff000000000f0fffff0000ffff00000000ffffffff0000ffff000000000000ffff0000000000000000ffffffff
  | 1 => 0xaa00aa0000000000aa00aa00a0a0000000000000a0a000008888888800000000888888885555ffff000000005555ffff5555ffff00000000000000005555555500000000ffffffff555555550000000055555555333333330000000033333333
  | 2 => 0xc8c8888800000000c8c88888c0c0000000000000c0c00000aaaaaaaa00000000aaaaaaaaaaaaaaaa0000000000000000aaaa000000000000aaaa0000aaaa00000000000000000000aaa0aa0000000000aaa0aa00aa88aa8800000000aa88aa88
  | 3 => 0xececcccc00000000ececcccce0e0e0e000000000e0e0e0e0e0e0c0c000000000e0e0c0c0e0e0000000000000e0e00000dddddddd00000000ddddddddcccccccc00000000cccccccccccccccc0000000000000000cccc000000000000cccc0000
  | 4 => 0xeeeeeeee00000000cccccccceeeeeeee0000000000000000eeeecccc00000000eeeecccceeee000000000000eeee0000eecceecc00000000eecceecceecceecc00000000aa00aa00eecceecc0000000000000000eeccaa0000000000eeccaa00
  | 5 => 0xfaf0aa0000000000faf0aa00faf0aa0000000000aaa00000faf0aa000000000000000000f8f8888800000000f8f88888f0f0f0f000000000f0f0f0f0f0f0000000000000f0f00000f0f000000000000000000000eeeeeeee00000000eeeeeeee
  | 6 => 0xffff000000000000ffff0000ffff00000000000000000000fff0ff0000000000fff0ff00ffccffcc00000000ffccffccff00ff0000000000ff00ff00fcfccccc00000000fcfcccccfafaaaaa00000000fafaaaaafafaaaaa0000000000000000
  | 7 => 0xffffffff00000000aaaa0000ffffffff0000000000000000ffffcccc00000000cccccccc
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xb7fe67fffffffe73ffff18ffffc0ffffffffffff000fffffffffe07f807fffffff8007ffc003fff0003fffffffffc000001ffffff
  | 1 => 0x5aaa00000000019ce53b0000002d005500000000ce700014b800142828280000006401400a01dc00414055400000001c07600eeed
  | 2 => 0x7dfe0000000001ff1fff0000007efaffffffffffff8fe27fffffff7d7f557fffffffc7f13fe2225b5555557ffffff39ca7652eeed
  | 3 => 0xa000000000000000077000000000000000000000000000000000000000000000000000001fbfffbfffffffffe3fffff1fff
  | 4 => 0x200020000000000e00000700001000000000000007000000000000000280000000000000001dc000000140000000000000000ee0
  | 5 => 0x11000000000000000c6000000008800000000000000630000008280aa80000000380ec01ddda0414000000000001c076000000
  | 6 => 0xfdf5fd55ffffffff1fc4ff888912aaaaaa000000318d626b44448955000000000018c6b100000004802a800000000c60001ad0000
  | 7 => 0x25555554000000631ac4d68889008c88cc000000000c7c630787004444440000000006303182020000220000000000000018c0000
  | 8 => 0x255555f4000000631ac4d68ff912aa0050000000318d620003b80955000000000018c6b100000004802a940000000c60001ad0ee0
  | 9 => 0x275f555400000063faffd6888913af000000000031fd7f80000009d555d500000018feb135be2244c02ac00000000c7c001ade000
  | 10 => 0x499999980000018c1cf8e70f0e2400cc00000000c600007380001200000000000063000000000004ebeaffc000000c7f5ffadffff
  | 11 => 0x480198a00000018c0000e7077024000000000000c6000000000012000000000000630000000000090033000000003180001ce0000
  | 12 => 0x71e1e1e0000001f01f00f80ff036aaeeaa000000f78d627bc4449282e6aa80000063380ef9dddda9414000000000319c076000000
  | 13 => 0x7e01fe00000001ffe000fff0003f000000000000fff0000000001e787e780000007f07c03fc3fc0ebebebe8000003e63f89fd1ff2
  | 14 => 0x3fff0100000000ffffff8038001fff80000000007fffffc000000feaaaaa8000003fff589ad1112
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x67f33e31af5f18ddfb8000000001ffff0007afbdffffc000000000fc078003d7c00376e00000000001ffc000000f7f77f
  | 1 => 0xa9400094c532000440000000005402a04a601014b112000000002851402421448a1198000000001528a81298a6452ccc8
  | 2 => 0x113f0014a1fdf840440000000008807ffa508407ffddfc0000000440000528420210000000000001528a81298a6452ccc8
  | 3 => 0xfffffffee3cf18b08f12784ff07fffffff4406604220103191023fffffff91aeaf884a9354a666e0000000227e03e943fbf081bb7
  | 4 => 0xfffffffeec0fe0b5e0207bf2247fffffff7600005af0100000003fffffffbaf3f62d33cc9edbfd1fffffffdcfff7d635ebef5bff7
  | 5 => 0xffffffff56babf6b3acdd6999bffffffff880440a508406300003fffffffbbffffad7bdfdeffffffffffffddfe0016bdefe000880
  | 6 => 0xffffffff56babf6b3acdd6999bffffffffab5d5fb59d66eb4ccdffffffffd5ac005aceb36100001fffffffea81542d66101ad2000
  | 7 => 0xffffffffdebeffef7aedf7bb9fffffffffcd966ae72e7c7397873fffffffe68b3573963a39cac39ffffffff3019839ca141ce4408
  | 8 => 0xfffffffff7ffbffbbfdffedffbfffffffffbff8cfddfeffe27f83ffffffffdfc007eeff7e101101ffffffffef9f73f77f25fdbfe0
  | 9 => 0xfffffffffffabfffffffd69ddbfffffffffff800ffffffc202203fffffffffaffffffebb7ffeefffffffffff81fc3ffe141ffe448
  | 10 => 0xffffffff9b2cd5ce5cf8e72f0e7fffffffcc0660e728507391023fffffffe600007394282100001ffffffffffffffffffffffffff
  | 11 => 0xfffffffffbcfd9fedfb2ff6ff47ffffffffde7e0ff6fd97fb3323ffffffffef0007fb7eca101101ffffffffbd7dffdef5dbef773f
  | 12 => 0xffffffffe3cf19f09f12f84ff07fffffffef5f7ff7bd76fbddcffffffffffffffffffffffffffffffffffffffe003ffffff080880
  | 13 => 0xfffffffffc0fe1fff0a0fff2247ffffffffe0000fff8504200003ffffffffef3f67fb7ecbfdbfd1ffffffffefff7ff77fbffdbff7
  | 14 => 0x7ffffffffffff0fffffffffb323ffffffffffc007fffffe101101fffffffffd757ffff5dbad3337
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0x2e6953
  | 3, 0 => 0xe775d14eaf6954e6a9504
  | 4, 0 => 0xe75c5a4d77bed6955df5c1a5579d2a9555e6f6954d79df55d55
  | 5, 0 => 0xe77ae354d6eb3a9a5536e77ceaa0d6df3c2a6956e77cf168e6deb8e16956e73aa46956e73a9a5466e77cea5d56df3aa66956df3ae76556e77cec6956e77ae26956e73ae56156e73aa56956e73c6a6936e77cea7d56e77cdd6956e7391c6956e77ae06956df3ada54b6e77cf25956e77bea6956039def6955e77cdc6956e77aa36956e6a6954cf6
  | 6, 0 => 0xe77cea69955f9df3a9a5487e77dab6953dc0df3a9a5406df3ada65551c0e77ad52056e77ceb91a55f9df3ada5467039deb54f2180e6b6953c16039df379a55b9df3ada54a7e77ada6153df9df3a9a5437e77ceb9da55c0e77cda5436e77ceb69531f9db3ada5537e77ada54f35f9deb69550f7039df3ac92180e73ada2416e77cea69539f9df3c6a6957e73ada6154df9e37ceb6957e77ceb69549f9df3ada5477e77ceb69511c0e77ae36956039deb68f25b9df3ae56957
  | 6, 1 => 0x39df3aa86957df6ceb69551c0e77cea5486e77ceb99a55c0df3ad52006e77ceb69509c0ceb6950406039df3ae835b9deb69954f7e77ada54f21c0e77a9a54f6037ada54f01b9df3a9a54d7e77cea69551c0e73ae46956e77ada5533dc0e77cea6896039cea6954db9df3caa6957037ceb68901b9df3a9a5497e77ceb6da55fadf3ada5537037ceb99a55b9df3aa96957039ceb54805b9df3a9a5957
  | 7, 0 => 0xe77ada54f6e77ceb69535f9df3ada5547039df3ada25b9df3ada5497e77ceb69955f9df3ada5487039df3a9a5580df3ada5406e77ceb6954df9df6ceb6957e77ceba1a55c0e77ceb5486039ceb69505b9df3ada6157
  | 8, 0 => 0xe77ceb6956
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0x55c197ca
  | 3, 0 => 0xededcc71a5b9722472c0768f
  | 4, 0 => 0xf1786057925d61cf703da55e3836844236ce63032f93ef3e
  | 5, 0 => 0xee76aa43e4caaf60ddbbb535cecfb4c9cab8cfd6ca4217ecb38d9950b37a62958e25fea98cee6a477148c7bd607bd5585dab035d587616e653a01904500a6fc24e8024ec4c4a51243db6970d3065ae63227cd5d41fa43d871d81baf712b1041c0d9708d20938d76800dd3196
  | 6, 0 => 0xff74a680fee81bc7fea3b771fd543697fc809fbffbe7559ff9671f38ea317411e2863e0cdd2feb3cdcbfd2afda9cbafdd4facc69ca899066c003582cb789c7cea88a5fd6a78b69fca707ef41a6674824a30b65209fc31a359b774598996429239889e9fe8335a2227f9fbd8b7cbeb796776864c6750e6b8474d534876c5fee4f6abb63466a3a2f886a26f8cd646b3de76151bd605f3fc83e5e4e92135a5a7de655d65d9354acd6054b05a6b84ac4e4943fda02d13ac252df305116dc3035cb0e2d1c4a872d0a80eb266e1625252615332364cd881e14acbc19e36f7215c7d79e15ae96440e51e64c0a4caf3c
  | 7, 0 => 0xe935918be1708b45d6ff4f42b5001eb2af8123fc8934767283de23a2836e0b15814af3635e3800341bbca3ea0bea655c0b19764d07fff5c60108b64c
  | 8, 0 => 0x8fe3c9f1
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 3, 0 => 0x3ec229fa
  | 4, 0 => 0xffc4772af5167b4be7468399a4b4741c7d879d2171fb347770b3e2676fc840b763a6ae61505a38f4
  | 5, 0 => 0xbd91033bbcf3f31cbc9ae0d1ba629419b98d725eb8918fd8b43260dfb37e5d96b283f7b4aec511f2abc311839bb77afb99642923991b0ee498cb6c2b929cbad58ff90fa48fe3c9f18c4e1594893277da836e0b1582ba629a806c8d457f9a4ebc7a66869176d1886d722c3d22719210aa70817e236f213c5b698af9d163338881587f569d53ca116c4e6ada694cbaf49a4c0f4d0d4b136a874a684cf9499021c143833bab3fc9474a3b39dc3b3ac2b0fa39f7da93394341433807dc3d348e0ebb3434335933922c3527f6759c2674d6ef2249da1b210dae201e1362ab1d5e70bf1a51024c19551fc61676791d11b98f690b2a33d0066903870667681304e6828f
  | 5, 1 => 0xf6bf41b6f5a70d33f3b1d343f2b5f0bdf2a87cf2ef85b6eaeee31a7ae935918be90973c6e8ddcc75e8a70f95e881e910e72ff641e30ff80eda8e6cefd6e36424cea9439fcdcaa5bfc9d345bdc7dc06bac003582cbf42bf99be46dd13
  | 6, 0 => 0x5334c04652f223ec523695e351c24158506170414fc7a51c4fc696124f5e657e4db0e28f4d369d684c4d625848c495e04845d85546a5a5dc460529e44380ec3c434e644140f53a2d3fdf0e123ecba3d83e8cc8713e2fddc43c1ff3153c09f3973babae353ac70fb539803fc7345a67d5336588f432bdd67b31131cc92facb2852d7e1ea52bcd25ef2b87568429643ed226dd6f502459b97122cece5e22b8134f217b95881f8e53611ab8557f15f8d78415cf74c1156ac48e125b374511d9d8ed105535b60f46e50e0ed81f1c0cdc3c8f0b8894bc0a47d0d6090818a408e8e78c08d2eb9608d016f807f4cecb07763b5c03d2f76c0296d77801b4117e007b2cb5
  | 6, 1 => 0xa4b42544a2451ac39c853c519a7cfc439a30e5c8959f6db68fe3c9f18f3021768ce24c218c157c678bf615da8ba7c0bc88e79e1784fe6ed984f195f584773bf7841308ec83de23a282f8a4638255af5681e025bb807fdbf57b22355e79bf8235796790f57917bc7d76863df575d26d3a75a33aa875577c0574afa02373fb5a2b73a08954728e692571cb489970817e23706071dc7021fdba6d4ac3636d2ff7e26a7ee30f69457def6875c28168748ee067dac51566311aa9661e70e265c067d6655b0e59653c2cf664f5157962f62166629e9f2b61fc8a715fa67f4c5e63cedf5d8f92f75d196a215ae099455a7612705a2a4f525930b3765605e09d55619e8f
  | 6, 2 => 0xf45f1af5f45a698cf4064866f3202eeaf1c1a2edf16f4732f0a36d64ef85b6eaeecfdf23ee1c295aecafef6de81d35cce6b673b5e68f8f05e53b00d7e4b2795be4375167e3bc7fc5e380109be170e960e1393c35e0c923a8e0063baddea60bf6db4663a9db06189bda40649bd9d0ca4bd99aaedcd8c541fbd7f9e073d6fb268dd5b208b5d404eaeed3f08f7ad3c1100dd1b82186cd230f55ccb4e381cbe5f758cb87ee4cca44f596c973c554c8e522edc8d9ae7dc354818ac0064c1dbf4c2f47bf0ab5f8bed1dfb3bed0a6b9be66cc76bb9318c7b867c7cfb681d6cdb332c1bcb2e8cd19b236cd22b0194135af8123fcaabd74caa5c10e46a58fbeb6a4ffa8da
  | 6, 3 => 0xfd7e3b69fb8a36eafa3be9eaf675dd82f57f32a2f492f770
  | 7, 0 => 0xf9a05c52ed3ee284e53b00d7e46f9f4fe259e69be0664e56d6bab472cadc8b52c97d06c4b7036e1cb236cd22aa812fd29b08a1f29ab480cc981d7f988fe3c9f18ecb6e328c39ac3379c0823f72942fbe723626b25c3c54ee4aa59ca04a4209c13f33955737fd15602f2dd22b2baca73f29a6dcc9272e145b1aa99291
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 3, 0 => 0x540c8202
  | 4, 0 => 0x2926010180108104a29804074530080e8a60101d14c0204a4980407083008128a60102000c8102
  | 5, 0 => 0x60000000e9020900800000050000000a000000140000002800000060000000a000000100000002000000000000000a00320408000000280108103000000060000000000640808000000300000000004204100064081514c0204002102080041040c000000280000005000000060030040c0064081000c810200210208c83008040084082000c81010000000c002004000000001800c81010000000a003204080064081000c0103a819040345400804000000280000006a29804060030040c0064080800c0104000000034c2108040064080d30412010000000a0000001400840820000000500190202000000000084082320c0201
  | 5, 1 => 0x1501048040080881800000050000000a004204100000001514c020100000002003204040000000800000050018020800000014006408100000004000000040030040c0000001800c0103a0990402000000140000003000c0104
  | 6, 0 => 0xc0020040000000010000000300000002000000080000001800000020000000400000004008408200000006000000080000000c0000001000000050000000c000000040000001800000060018020800320404000000280000005001002000000000400600800010010100000000003204040000002000c8101000000080000001800640808001210100190202000000080040080000c8101000000080000000c0000001800c81010000000600000014000108080000000001002000000000c00800800000210100180206000000000000000000000050000000a0000000c0000002000021000010020000000014000000100000001
  | 6, 1 => 0x18000000300000004000000000000000000000000000000400000004000000180000001000000030000000a0020040000000008000000300000004000000180000002800000030000c2000030040c00010808000000300000008004304040020880000000020000000a0000000c00000010008010000000006004304040000001000000030000000c000000080000001800000000000000c0010440400000008000610100000006000000080084082001081040001c2020000001400000020000000600000006000000180000000800000060000c2000000840400000020000e1000000000600000004000000080000004
  | 6, 2 => 0x400200400004008000000004000000000030040c0080080000000020000000c0000000c000000080000005000000040000001800000020000000500000008000000140000003000000030000000c003204040082080800121010000000a000000180000001800000060000000c004204100064080800000020000000a000000000064080800121000000000a000000100000001800c01040000000a0032040400000010000000400000004000000180000001800000050000000a003004000000002000c8101001802020000000c000000300006101000000060000000c0007080800000050000000c0000000c00640808010c100
  | 6, 3 => 0x3000000030000000200000008000000080000003
  | 7, 0 => 0x80000004000000020000000000000008000000100000002000000000000000000000030000000000000000000000000000003000000000000000c000000000000001000000080000001000000008000000100000000000000040000000800000010000000000000000000000180000000
  | _, _ => 0
def widthAt : Nat → Nat
  | 2 => 22
  | 3 => 28
  | 4 => 34
  | 5 => 40
  | 6 => 46
  | 7 => 46
  | 8 => 40
  | _ => 0
def NN : Nat → Nat
  | 2 => 1
  | 3 => 3
  | 4 => 6
  | 5 => 27
  | 6 => 59
  | 7 => 15
  | 8 => 1
  | _ => 0
def CN : Nat → Nat
  | 3 => 1
  | 4 => 10
  | 5 => 87
  | 6 => 198
  | 7 => 31
  | _ => 0
def facts : List SliceFact := [(Restriction1.dom, Restriction1.roots, Restriction1.goal, 7), (Restriction2.dom, Restriction2.roots, Restriction2.goal, 7), (Restriction5.dom, Restriction5.roots, Restriction5.goal, 6), (Restriction7.dom, Restriction7.roots, Restriction7.goal, 6), (Restriction10.dom, Restriction10.roots, Restriction10.goal, 6), (Restriction12.dom, Restriction12.roots, Restriction12.goal, 5), (Restriction13.dom, Restriction13.roots, Restriction13.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 59, 6, 96, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction1.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction2.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction5.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction7.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction10.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction12.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction13.lower⟩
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
private theorem tagChecked_48 : ∀ i, 48 ≤ i → i < 59 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 11 48 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 59 → dat.tagsOK i = true := (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 (range_split tagChecked_36 tagChecked_48)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 2 i = true :=
  span_ok (by decide +kernel : span (dat.check 2) 1 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → dat.check 2 i = true := z2_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 3 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 3 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → dat.check 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 6 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 6 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → dat.check 4 i = true := z4_0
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
private theorem z5_24 : ∀ i, 24 ≤ i → i < 27 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 3 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 27 → dat.check 5 i = true := (range_split z5_0 (range_split z5_12 z5_24))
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 59 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 11 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 59 → dat.check 6 i = true := (range_split (range_split z6_0 z6_12) (range_split z6_24 (range_split z6_36 z6_48)))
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
  · exact fun i hi => z2 i (Nat.zero_le i) hi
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
end Restriction14
namespace Restriction15
def dom : Nat := 0xf000f000f000f000f000f000f000f000
def goal : Nat := 0xe000e000e000a000e000c000a0008000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(319019586766684685915109528259484712960, 14, 46)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction15
namespace Restriction16
def dom : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def goal : Nat := 0xe0e0e0c0e0e0a080e0e0c0c0a0a08080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(319019586840962221640188233472310046720, 69, 77)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction15.lower)
end Restriction16
namespace Restriction17
def dom : Nat := 0xff00ff0000000000000000
def goal : Nat := 0xe800880000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(290146623926088692221870080, 81, 85)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction3.lower)
end Restriction17
namespace Restriction18
def dom : Nat := 0xff0000000000000000000000000000
def goal : Nat := 0xe80000000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (113, 115), (113, 117), (114, 115), (114, 118), (116, 117), (116, 118), (112, 115), (112, 117), (112, 118), (113, 119), (114, 119), (116, 119),
  (112, 119)]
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
end Restriction18
namespace Restriction19
def dom : Nat := 0xff00ff000000000000000000000000
def goal : Nat := 0xe800c8000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(1324035698926381045275276563951124480, 101, 117)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction18.lower)
end Restriction19
namespace Restriction20
def dom : Nat := 0xff00000000000000000000
def goal : Nat := 0xe800000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840]
def moves : List (Nat × Nat) := [(0xf0f00000f0f00000f0f00000f0f0, 12)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction3.lower
end Restriction20
namespace Restriction21
def dom : Nat := 0xff00ff00ff00ff0000000000000000
def goal : Nat := 0xe800c800e800880000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (65, 67), (66, 67), (69, 71), (69, 85), (70, 71), (70, 86), (70, 102), (81, 83), (81, 85), (82, 83), (82, 86), (84, 85),
  (84, 86), (97, 99), (98, 99), (98, 102), (100, 102), (101, 103), (101, 117), (113, 115), (113, 117), (114, 115), (114, 118), (116, 117),
  (116, 118), (64, 67), (64, 71), (64, 83), (64, 85), (64, 86), (64, 99), (64, 102), (64, 103), (64, 115), (64, 117), (64, 118),
  (65, 119), (66, 119), (69, 119), (70, 119), (81, 119), (82, 119), (84, 119), (97, 119), (98, 119), (100, 119), (101, 119), (113, 119),
  (114, 119), (116, 119), (64, 119)]
def dictW : Nat → Nat
  | 0 => 0xee00ee00ee00ee0000000000000000ee000000ee00000000000000000000e000e000e000e00000000000000000cc00cc00cc00cc0000000000000000aa00aa00aa00aa0000000000000000880088008800880000000000000000550055005500550000000000000000330033003300330000000000000000
  | 1 => 0xff00ff000000000000000000000000ff000000ff00000000000000000000f000f000f000f00000000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x192a0003c431a00000000000039b57fff0ef396ed5fff9f398d
  | 1 => 0x3b7e000fdcffe60c0001e01e0020600003003e112a00060c672
  | 2 => 0xfe00007ff8001c38000fc0fc0264c00187187c
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xfffeebd7cd73ffffcd38a98a5c000450a0ca300000410940908
  | 1 => 0xfffffffffffffffff8e7f07ea3fffedaebcebe7fffbef6bf6f7
  | 2 => 0x1fffff07ff8103ffff1cfe0fd47fffdb5d79d7c
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0xa9524
  | 4, 0 => 0xa95435a86435a98725
  | 5, 0 => 0xa987436a984306a9843160a984150a98305a984326
  | 6, 0 => 0xa98435
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xe72790ec
  | 4, 0 => 0xf25a85abd1fef188b5ddbe05
  | 5, 0 => 0xc110b2c4b8118edb96ff262880a3f76370c796966ab865e0
  | 6, 0 => 0x18463395
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0x57ee70594ec063de30c93ebc2640ae4523ee5ccc184633950ce2b91d
  | 5, 0 => 0xf20c8371ebef81c0e907a044e7317389d68c272cc01f9c76bf02a054b8cc70e6b7d43003b1be7ef0a70cb42d8a45dd9289b26cad811f58837fd197f56eec53f1691ebb1966beafac5436e9fc4e00ba8e4aa60e6a4964682c41b8606c40d154021e034e201ce0c4e41b24025b18463395110d3c5905c61df7
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x1e60
  | 5, 0 => 0x4f001991df11d00
  | _, _ => 0
def widthAt : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 28
  | 6 => 24
  | _ => 0
def NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 6
  | 6 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 7
  | 5 => 30
  | _ => 0
def facts : List SliceFact := [(Restriction8.dom, Restriction8.roots, Restriction8.goal, 5), (Restriction17.dom, Restriction17.roots, Restriction17.goal, 5), (Restriction19.dom, Restriction19.roots, Restriction19.goal, 5), (Restriction20.dom, Restriction20.roots, Restriction20.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 11, 4, 120, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction8.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction17.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction19.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction20.lower⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_0 : ∀ i, 0 ≤ i → i < 11 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 11 0 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 11 → dat.tagsOK i = true := tagChecked_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → dat.check 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 3 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 3 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → dat.check 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 6 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 6 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → dat.check 5 i = true := z5_0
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
end Restriction21
namespace Restriction22
def dom : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal : Nat := 0xe800c800e8008800e800c800a80088
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(1324055902416102970602832153144197120, 22, 86)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction21.lower)
end Restriction22
namespace Restriction23
def dom : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def goal : Nat := 0xea00ea00ea00aa00ea00c800aa008800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(319019586840962221640188233472310046720, 42, 46)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction15.lower)
end Restriction23
namespace Restriction24
def dom : Nat := 0xff00ff00000000
def goal : Nat := 0xe800c800000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xf0f0f0f000000000f0f0f0f0, 28), (0xffff000000000000ffff0000, 16), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction4.lower
end Restriction24
namespace Restriction25
def dom : Nat := 0xffffffff00000000
def goal : Nat := 0xeae8c8c800000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(18374966855136706560, 49, 57)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction24.lower)
end Restriction25
namespace Restriction26
def dom : Nat := 0xffffffff000000000000000000000000
def goal : Nat := 0xeae8eac8000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(338958310939602478766428906920565800960, 97, 105)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction19.lower)
end Restriction26
namespace Restriction27
def dom : Nat := 0xf0000000f0000000f0000000f000
def goal : Nat := 0xe0000000a0000000c00000008000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (13, 15), (13, 77), (14, 15), (14, 46), (44, 46), (45, 47), (45, 109), (76, 77), (78, 79), (78, 110), (108, 109), (108, 110),
  (12, 15), (12, 46), (12, 47), (12, 77), (12, 79), (12, 109), (12, 110), (13, 111), (14, 111), (44, 111), (45, 111), (76, 111),
  (78, 111), (108, 111), (12, 111)]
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
end Restriction27
namespace Restriction28
def dom : Nat := 0x22222222000000002222222200000000
def goal : Nat := 0x22202200000000002220000000000000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xaa00aa00aa00aa00aa00aa00aa00aa, 7), (0xcccc0000cccc0000cccc0000cccc, 14), (0xf000f000f000f000f000f000f000f0, 4), (0xff00ff0000000000ff00ff00, 24)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction27.lower
end Restriction28
namespace Restriction29
def dom : Nat := 0xaaaaaaaa00000000aaaaaaaa00000000
def goal : Nat := 0xaaa8aa8800000000aaa8888800000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(181483928982245493849363740750740717568, 33, 35)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction28.lower)
end Restriction29
namespace Restriction30
def dom : Nat := 0x33333333000000003333333300000000
def goal : Nat := 0x22202200000000002220000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(45370982245561373462340935187685179392, 52, 53)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction28.lower)
end Restriction30
namespace Restriction31
def dom : Nat := 0xf0f00000f0f00000f0f00000f0f0
def goal : Nat := 0xe0c00000a0800000c0c000008080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(4867778306009768857899937950658560, 69, 77)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction27.lower)
end Restriction31
namespace Restriction32
def dom : Nat := 0xffff000000000000ffff00000000
def goal : Nat := 0xeac8000000000000c8c800000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xf0f0f0f000000000f0f0f0f0, 28)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction31.lower
end Restriction32
namespace Restriction33
def dom : Nat := 0xffff000000000000
def goal : Nat := 0xeae8000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xf0f00000f0f00000f0f00000f0f0, 12), (0xff00ff00ff00ff00, 56), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction8.lower
end Restriction33
namespace Restriction34
def dom : Nat := 0xffffffff00000000ffffffff00000000
def goal : Nat := 0xeae8eac800000000eae8c8c800000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (33, 35), (34, 35), (34, 38), (36, 38), (37, 39), (37, 53), (41, 43), (41, 57), (41, 105), (42, 43), (42, 46), (44, 46),
  (45, 47), (45, 61), (45, 109), (49, 51), (49, 53), (49, 57), (50, 51), (50, 54), (52, 53), (52, 54), (56, 57), (58, 59),
  (58, 62), (60, 61), (60, 62), (97, 99), (97, 105), (98, 99), (98, 102), (100, 102), (101, 103), (101, 109), (101, 117), (104, 105),
  (106, 107), (106, 110), (108, 109), (108, 110), (113, 115), (113, 117), (113, 121), (114, 115), (114, 118), (116, 117), (116, 118), (120, 121),
  (122, 123), (122, 126), (124, 125), (124, 126), (32, 35), (32, 38), (32, 39), (32, 43), (32, 46), (32, 47), (32, 51), (32, 53),
  (32, 54), (32, 57), (32, 59), (32, 61), (32, 62), (32, 99), (32, 102), (32, 103), (32, 105), (32, 107), (32, 109), (32, 110),
  (32, 115), (32, 117), (32, 118), (32, 121), (32, 123), (32, 125), (32, 126), (33, 127), (34, 127), (36, 127), (37, 127), (41, 127),
  (42, 127), (44, 127), (45, 127), (49, 127), (50, 127), (52, 127), (56, 127), (58, 127), (60, 127), (97, 127), (98, 127), (100, 127),
  (101, 127), (104, 127), (106, 127), (108, 127), (113, 127), (114, 127), (116, 127), (120, 127), (122, 127), (124, 127), (32, 127)]
def dictW : Nat → Nat
  | 0 => 0xcccccccc00000000cccccccc00000000aaaaaaaa00000000aaaaaaaa00000000aaaa000000000000aaaa000000000000aa88aa8800000000aa88aa8800000000a0a0a0a000000000a0a0a0a00000000055555555000000005555555500000000333333330000000033333333000000000f0f0f0f000000000f0f0f0f00000000
  | 1 => 0xffffffff000000000000000000000000ffff000000000000ffff000000000000ffccffcc00000000ffccffcc00000000ff00ff0000000000ff00ff0000000000fcfcfcfc00000000fcfcfcfc00000000f0f0f0f000000000f0f0f0f000000000eeeecccc00000000eeeecccc00000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x2008800000000000e0000e061fbb7ccdffffffffe3e39ff0383b6ddb777ffffffe73e7cf39fcfcdb66d99fffffff39f3879cf87c7
  | 1 => 0x2489222000000063060c3180c0c0448332000000001c1c600fc7c40800400000000003800001c0000000048000000000000000071c0
  | 2 => 0x71c38f00000001f01f00f80ff80db76ddc0000003de3df9ef1f8f924c933000000063063c3183c1c1344991000000031f30618f8606
  | 3 => 0xfff80000000003fffffe0000001f80fc000000007ff8003ffc0003ae5d790000000f98f867cc7fc6
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xfffffff44911488448e0422e0600000001121444a9428314a030300000001528540253270929b0d00000000193264918d1838c683c3
  | 1 => 0xfffffffab5eaff6b363db593cbfffffffeedebbb56bd7ceb5fcfcfffffffdd807602d782016bd0507ffffffb97ae6d58d5b3ac6f3d3
  | 2 => 0xffffffff1e3c71f09f42f84ff81fffffffdfbf7ffdefdfbef7f9fffffffff366cdb73973e39cbe1e7ffffffffafffffffb5efffbeff
  | 3 => 0x1ffffffffff8003fffffe0010403ffffffff80fe07ff8203ffd0507fffffffdfff7ffddfbffeeffdf
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0xe9844
  | 4, 0 => 0xec9865e97545
  | 5, 0 => 0xed97646eb98766ec97656
  | 6, 0 => 0xedc9766edb97607edba9767edb976370edb76060edb96160eb976560edb9726
  | 7, 0 => 0xedb9766
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0x139e5b71
  | 4, 0 => 0xc4e574e289b57251
  | 5, 0 => 0xde40049294a9433d3afc8bc2
  | 6, 0 => 0xedaaa40ccd4891edbb114368620e363f5bdc141a22f47fdc07e1c8a905c3d06c
  | 7, 0 => 0xba8fe0f3
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 5, 0 => 0xf7b5afaee33c05e7e0ddd3f0ba8fe0f39480f23e80884b58665126bb48749fb8422c6ffd3b866eb92e3d7b1b26f4056306633188
  | 6, 0 => 0xfb22b802f4da8847f21010f8ee348703d92d7c52d922681fd40c56a0d3486e6fd00fc450c822d3a3c81ff03ec49aec95c00b9db5bb08db1dba8fe0f3b09211deb0082ee7a7a04a63a6e5ab919abdb23597461c2691144770900c449e89c414e38920ad4484f87f4267743c3c666231c85d0c603f5bb345d659847931550308e737d73f0433a08544333663a232e3d0e3292ac9b8283aa92025d311502069aead16c4dd440f481795004b94bc
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 5, 0 => 0xc51010000200001400000000028008080000c0000400006000010000100000600003
  | 6, 0 => 0x200001000008000040000300000000000000000000080001800006000000000200001000004000040000180000c0000400000000000000000000a00005000018000000000400000000028000180000000001000000000080000800003000030000100000000002
  | _, _ => 0
def widthAt : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 28
  | 6 => 32
  | 7 => 28
  | _ => 0
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 3
  | 6 => 8
  | 7 => 1
  | _ => 0
def CN : Nat → Nat
  | 5 => 13
  | 6 => 43
  | _ => 0
def facts : List SliceFact := [(Restriction25.dom, Restriction25.roots, Restriction25.goal, 6), (Restriction26.dom, Restriction26.roots, Restriction26.goal, 6), (Restriction29.dom, Restriction29.roots, Restriction29.goal, 5), (Restriction30.dom, Restriction30.roots, Restriction30.goal, 5), (Restriction24.dom, Restriction24.roots, Restriction24.goal, 5), (Restriction32.dom, Restriction32.roots, Restriction32.goal, 5), (Restriction33.dom, Restriction33.roots, Restriction33.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 15, 4, 128, widthAt, 21, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction25.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction26.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction29.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction30.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction24.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction32.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction33.lower⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_0 : ∀ i, 0 ≤ i → i < 12 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_12 : ∀ i, 12 ≤ i → i < 15 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 3 12 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 15 → dat.tagsOK i = true := (range_split tagChecked_0 tagChecked_12)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → dat.check 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 2 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 2 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → dat.check 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 3 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 3 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → dat.check 5 i = true := z5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 8 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 8 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 8 → dat.check 6 i = true := z6_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 1 0 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → dat.check 7 i = true := z7_0
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, dat.check s i = true := by
  interval_cases s
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_5 : ∀ i, 5 ≤ i → i < 8 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 3 5 = true)
private theorem rootChecked : ∀ i, 5 ≤ i → i < 8 → dat.root i = true := rootChecked_5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 8 :=
  dat.lower 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Restriction34
namespace Restriction35
def dom : Nat := 0xffffffffffffffff0000000000000000
def goal : Nat := 0xeae8eac8eae8aa880000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(338958311018522360474325031204914462720, 65, 73)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction21.lower)
end Restriction35
namespace Restriction36
def dom : Nat := 0xff000000ff000000ff000000ff0000
def goal : Nat := 0xe8000000e8000000e8000000a80000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(1324035698926381045347052683012341760, 22, 54)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction6.lower)
end Restriction36
namespace Restriction37
def dom : Nat := 0xffff0000ffff0000ffff0000ffff0000
def goal : Nat := 0xeae80000eae80000eae80000aaa80000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(338953139004072225113288479380256849920, 17, 25)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction36.lower)
end Restriction37
namespace Restriction38
def dom : Nat := 0xff000000ff0000
def goal : Nat := 0xe8000000a80000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xf0f00000f0f00000f0f00000f0f0, 12), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction4.lower
end Restriction38
namespace Restriction39
def dom : Nat := 0xff00ff00ff00ff
def goal : Nat := 0xe800c800a80088
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(71776119077928960, 5, 21)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction38.lower)
end Restriction39
namespace Restriction40
def dom : Nat := 0xffffffffffffffff
def goal : Nat := 0xeae8c8c8aaa88888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(18374966859414961920, 17, 25)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction39.lower)
end Restriction40
namespace Restriction41
def dom : Nat := 0xffff0000ffff0000ffff0000ffff
def goal : Nat := 0xeac80000aa880000c8c800008888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(4886793065017619517501109583278320, 34, 38)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction31.lower)
end Restriction41
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xeae8eac8eae8aa88eae8c8c8aaa88888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (1, 3), (2, 3), (5, 7), (5, 21), (6, 7), (6, 38), (9, 11), (9, 25), (9, 73), (10, 11), (13, 15), (13, 29),
  (13, 77), (14, 15), (14, 46), (17, 19), (17, 21), (17, 25), (18, 19), (20, 21), (22, 23), (22, 54), (22, 86), (24, 25),
  (26, 27), (28, 29), (30, 31), (30, 62), (30, 94), (33, 35), (34, 35), (34, 38), (36, 38), (37, 39), (37, 53), (41, 43),
  (41, 57), (41, 105), (42, 43), (42, 46), (44, 46), (45, 47), (45, 61), (45, 109), (49, 51), (49, 53), (49, 57), (50, 51),
  (50, 54), (52, 53), (52, 54), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62), (65, 67), (65, 73), (66, 67), (69, 71),
  (69, 77), (69, 85), (70, 71), (70, 86), (70, 102), (72, 73), (74, 75), (76, 77), (78, 79), (78, 94), (78, 110), (81, 83),
  (81, 85), (81, 89), (82, 83), (82, 86), (84, 85), (84, 86), (88, 89), (90, 91), (90, 94), (92, 93), (92, 94), (97, 99),
  (97, 105), (98, 99), (98, 102), (100, 102), (101, 103), (101, 109), (101, 117), (104, 105), (106, 107), (106, 110), (108, 109), (108, 110),
  (113, 115), (113, 117), (113, 121), (114, 115), (114, 118), (116, 117), (116, 118), (120, 121), (122, 123), (122, 126), (124, 125), (124, 126),
  (0, 3), (0, 7), (0, 11), (0, 15), (0, 19), (0, 21), (0, 23), (0, 25), (0, 27), (0, 29), (0, 31), (0, 35),
  (0, 38), (0, 39), (0, 43), (0, 46), (0, 47), (0, 51), (0, 53), (0, 54), (0, 57), (0, 59), (0, 61), (0, 62),
  (0, 67), (0, 71), (0, 73), (0, 75), (0, 77), (0, 79), (0, 83), (0, 85), (0, 86), (0, 89), (0, 91), (0, 93),
  (0, 94), (0, 99), (0, 102), (0, 103), (0, 105), (0, 107), (0, 109), (0, 110), (0, 115), (0, 117), (0, 118), (0, 121),
  (0, 123), (0, 125), (0, 126), (1, 127), (2, 127), (5, 127), (6, 127), (9, 127), (10, 127), (13, 127), (14, 127), (17, 127),
  (18, 127), (20, 127), (22, 127), (24, 127), (26, 127), (28, 127), (30, 127), (33, 127), (34, 127), (36, 127), (37, 127), (41, 127),
  (42, 127), (44, 127), (45, 127), (49, 127), (50, 127), (52, 127), (56, 127), (58, 127), (60, 127), (65, 127), (66, 127), (69, 127),
  (70, 127), (72, 127), (74, 127), (76, 127), (78, 127), (81, 127), (82, 127), (84, 127), (88, 127), (90, 127), (92, 127), (97, 127),
  (98, 127), (100, 127), (101, 127), (104, 127), (106, 127), (108, 127), (113, 127), (114, 127), (116, 127), (120, 127), (122, 127), (124, 127),
  (0, 127)]
def dictW : Nat → Nat
  | 0 => 0xa0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa030333330303333303033333030333330303030303030303333333333333333300ff00ff00ff00ff00ff00ff00ff00ff003300335577557700330033557755770000ffff0000ffff0000ffff0000ffff000033330000333333333333333333330000000000000000ffffffffffffffff
  | 1 => 0x11111111111111113333333333333333111111111111111111111111111111110f0fffff0f0fffff0f0fffff0f0fffff0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cffcc0f0cffcc0f0cffcc0f0cffcc
  | 2 => 0x2222222222222222222222222222222222002200220022002200220022002200202020202020202020202020202020201f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f13131313131313131313131313131313113311331133113311331133113311331111ffff1111ffff1111ffff1111ffff11113333111133331111333311113333
  | 3 => 0x333333333333333300000000000000003333222233332222333322223333222233330000333300003333000033330000330033003300330033003300330033003030f0f03030f0f03030f0f03030f0f0303030303030303030303030303030302a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2222aaaa2222aaaa2222aaaa2222aaaa
  | 4 => 0x5050f0f05050f0f05050f0f05050f0f050505050505050505050505050505050444444444444444444444444444444443f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3333ffff3333ffff3333ffff3333ffff3333cccc3333cccc3333cccc3333cccc3333333377777777333333337777777733333333333333333333333333333333
  | 5 => 0x5555ffff5555ffff5555ffff5555ffff5555aaaa5555aaaa5555aaaa5555aaaa555577775555777755557777555577775555555555555555555555555555555555555555555555550000000000000000555555550000000055555555000000005555000055550000555500005555000050705070507050705070507050705070
  | 6 => 0x8888888888888888888888888888888888880000888800008888000088880000808080808080808080808080808080807777777777777777777777777777777777770000777700007777000077770000707070707070707070707070707070705f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f55775577557755775577557755775577
  | 7 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a00000000000000000a0a08080a0a08080a0a08080a0a08080a0a00000a0a00000a0a00000a0a00000a080a080a080a080a080a080a080a0808f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8888ffff8888ffff8888ffff8888ffff8888aaaa8888aaaa8888aaaa8888aaaa
  | 8 => 0xaa88aa88aa88aa880000000000000000aa88aa00aa88aa00aa88aa00aa88aa00aa880000aa880000aa880000aa880000aa80aa80aa80aa80aa80aa80aa80aa80aa00aa00aa00aa00aa00aa00aa00aa00a8a8a8a8a8a8a8a88888888888888888a8a88888a8a88888a8a88888a8a88888a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0
  | 9 => 0xaaaa8888aaaa8888aaaa8888aaaa8888aaaa8888aaaa88888888888888888888aaaa0000aaaa0000aaaa0000aaaa0000aaa8aa88aaa8aa88aaa8aa88aaa8aa88aaa0aa80aaa0aa80aaa0aa80aaa0aa80aaa0aa00aaa0aa00aaa0aa00aaa0aa00aa88ffccaa88ffccaa88ffccaa88ffccaa88aa88aa88aa88aa88aa88aa88aa88
  | 10 => 0xc0c0c0c080808080c0c0c0c080808080c0c0c0c000000000c0c0c0c000000000c0c00000c0c00000c0c00000c0c00000bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0aaaaffffaaaaffffaaaaffffaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000000000
  | 11 => 0xcccccccc88880000cccccccc88880000cccccccc80808080cccccccc80808080cccccccc00000000cccccccc00000000cccc8888cccc8888cccc8888cccc8888cccc0000cccc0000cccc0000cccc0000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
  | 12 => 0xd5d5d5d5d5d5d5d5d5d5d5d5d5d5d5d5d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0ccccffffccccffffccccffffccccffffccccffffccccffff0000000000000000ccccffff8888aaaaccccffff8888aaaacccccccccccccccccccccccccccccccccccccccccccccccc0000000000000000cccccccc88888888cccccccc88888888
  | 13 => 0xe0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c0dfdfdfdfdfdfdfdfdfdfdfdfdfdfdfdfdddddddddddddddddddddddddddddddddddddddddddddddd5555555555555555dddddddd00000000dddddddd00000000ddddccccddddccccddddccccddddccccdddd5555dddd5555dddd5555dddd5555dcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
  | 14 => 0xe0e0e0e0e0e0e0e0a0a0a0a0a0a0a0a0e0e0e0e0e0e0e0e00000000000000000e0e0e0e0a0a0a0a0e0e0e0e0a0a0a0a0e0e0e0e000000000e0e0e0e000000000e0e0c0c0e0e0c0c0e0e0c0c0e0e0c0c0e0e0c0c000000000e0e0c0c000000000e0e0a0a0e0e0a0a0e0e0a0a0e0e0a0a0e0e00000e0e00000e0e00000e0e00000
  | 15 => 0xeac0eac0eac0eac0eac0eac0eac0eac0eac0eac0eac0eac00000000000000000eac0eac0aa80aa80eac0eac0aa80aa80eac0eac000000000eac0eac000000000eac0aa00eac0aa00eac0aa00eac0aa00e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0
  | 16 => 0xeaeaeaeaeaeaeaea0000000000000000eaeaeaeaaaaaaaaaeaeaeaeaaaaaaaaaeaeac0c0eaeac0c0eaeac0c0eaeac0c0eaea0000eaea0000eaea0000eaea0000eae8c8c8eae8c8c8eae8c8c8eae8c8c8eae0eae0eae0eae0eae0eae0eae0eae0eae0eac0eae0eac0eae0eac0eae0eac0eac8eac8aa88aa88eac8eac8aa88aa88
  | 17 => 0xececececececececa0a0a0a0a0a0a0a0ececececa0a0a0a0ececececa0a0a0a0ecececec00000000ecececec00000000ececccccececccccececccccececccccececcccc00000000ececcccc00000000ececa0a0ececa0a0ececa0a0ececa0a0eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeac0c0c0c0c0c0c0c0
  | 18 => 0xeecceecc00000000eecceecc00000000eeccaa88eeccaa88eeccaa88eeccaa88eeccaa00eeccaa00eeccaa00eeccaa00eeccaa00eeccaa000000000000000000eecc0000eecc0000eecc0000eecc0000ee88ee88ee88ee88ee88ee88ee88ee88ee00ee00ee00ee00ee00ee00ee00ee00ecececececececececececececececec
  | 19 => 0xeeee8888eeee8888eeee8888eeee8888eeee0000eeee0000eeee0000eeee0000eeee0000eeee0000aaaa0000aaaa0000eecceecceecceecceecceecceecceecceecceecceecceeccaa00aa00aa00aa00eecceecceecceecc0000000000000000eecceeccaa88aa88eecceeccaa88aa88eecceeccaa00aa00eecceeccaa00aa00
  | 20 => 0xeeeecccceeeecccceeeecccceeeecccceeeecccceeeeccccaaaa0000aaaa0000eeeeccccaaaa8888eeeeccccaaaa8888eeeeccccaaaa0000eeeeccccaaaa0000eeeecccc00000000eeeecccc00000000eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaacccc0000cccc0000eeeeaaaaeeeeaaaa0000000000000000
  | 21 => 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeecccccccccccccccceeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeee8888888888888888eeeeeeeeeeeeeeee0000000000000000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee00000000eeeeeeee00000000eeeeeeee00000000cccccccc00000000
  | 22 => 0xf0f0c0c0a0a08080f0f0c0c0a0a08080f0f0c0c000000000f0f0c0c000000000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0a0a0a0a0a0a0a0a0f0f05050f0f05050f0f05050f0f05050f0f00000f0f00000f0f00000f0f00000f0f00000a0a00000f0f00000a0a00000f0c0f0c0a080a080f0c0f0c0a080a080
  | 23 => 0xf0f0f0f030303030f0f0f0f030303030f0f0f0f000000000f0f0f0f000000000f0f0f0c0f0f0a080f0f0f0c0f0f0a080f0f0e0c0f0f0e0c0f0f0e0c0f0f0e0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0c0c0c0c0c0c0c0c0f0f0c0c0f0f0c0c00000000000000000f0f0c0c0f0f08080f0f0c0c0f0f08080
  | 24 => 0xf5f55555f5f55555f5f55555f5f55555f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f00000f0f0f0f0f0f00000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a00000000000000000f0f0f0f0a0a00000f0f0f0f0a0a00000f0f0f0f0a080a080f0f0f0f0a080a080
  | 25 => 0xfaf00000faf00000faf00000faf00000fac8fac8fac8fac8aa88aa88aa88aa88fac8fac8aa88aa88fac8fac8aa88aa88fac8aa88fac8aa88fac8aa88fac8aa88f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f88888888888888888f8f88888f8f88888f8f88888f8f88888f5f5f5f5f5f5f5f55555555555555555
  | 26 => 0xfaf8aa88faf8aa88faf8aa88faf8aa88faf0eac0faf0eac0faf0eac0faf0eac0faf0eac0faf0eac00000000000000000faf0eac0aa00aa00faf0eac0aa00aa00faf0eac000000000faf0eac000000000faf0aa00faf0aa00faf0aa00faf0aa00faf0aa00faf0aa00aaa00000aaa00000faf0aa00faf0aa000000000000000000
  | 27 => 0xfafaeaeafafaeaea0000000000000000fafaaaaafafaaaaafafaaaaafafaaaaafafaaaaafafaaaaaf0f00000f0f00000fafaaaaafafaaaaa0000000000000000fafa0000fafa0000fafa0000fafa0000fafa0000fafa0000aaaa0000aaaa0000faf8faf8faf8faf8faf8faf8faf8faf8faf8eac8faf8eac8faf8eac8faf8eac8
  | 28 => 0xfafafafafafafafafafafafafafafafafafafafafafafafaaaaaaaaaaaaaaaaafafafafafafafafa0000000000000000fafafafaaaaaaaaafafafafaaaaaaaaafafaf8f8aaaa8888fafaf8f8aaaa8888fafaf0f0fafaf0f0aaaa0000aaaa0000fafaf0f0aaaa0000fafaf0f0aaaa0000fafaeaeafafaeaeafafaeaeafafaeaea
  | 29 => 0xfcfcfcfcececececfcfcfcfcececececfcfcfcfca8a8a8a8cccccccc88888888fcfcf0f0fcfcf0f0cccc0000cccc0000fcfcececfcfcececfcfcececfcfcececfcfcccccfcfcccccfcfcccccfcfcccccfcfcccccfcfcccccf0f00000f0f00000fcfccccca8a88888fcfccccca8a88888fcfccccc00000000fcfccccc00000000
  | 30 => 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff000000ff000000ff000000ff000000ff000000ff000000fefcfefcfefcfefcfefcfefcfefcfefcfefceeccfefceeccfefceeccfefceeccfefc0000fefc0000fefc0000fefc0000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfccccccccccccccccc
  | 31 => 0xffccaa88ffccaa88ffccaa88ffccaa88ffccaa88ffccaa88aa88aa88aa88aa88ffccaa88ffccaa880000000000000000ffcc0000aa880000ffcc0000aa880000ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0aa80aa80ffc0ffc0aa80aa80ff88ff88ff88ff88ff88ff88ff88ff88ff55ff55ff55ff55ff55ff55ff55ff55
  | 32 => 0xffe0ffc0ffe0ffc0ffe0ffc0ffe0ffc0ffddffddffddffddffddffddffddffddffccffccffccffccffccffccffccffccffccffccffccffccaa880000aa880000ffccffccff88ff88ffccffccff88ff88ffccffccaa88aa88ffccffccaa88aa88ffccffccaa88aa880000000000000000ffccff00ffccff00ffccff00ffccff00
  | 33 => 0xfffcffccfffcffccfffcffccfffcffccfffc0000faf80000fffc0000faf80000fff0fff0fff0fff0fff0fff0fff0fff0fff0ffc0fff0ffc0fff0ffc0fff0ffc0fff0ffc0aaa0aa80fff0ffc0aaa0aa80fff0ff00fff0ff00fff0ff00fff0ff00fff00000fff00000fff00000fff00000ffecffccffecffccffecffccffecffcc
  | 34 => 0xffff5555ffff55555555555555555555ffff3333ffff3333ffff3333ffff3333ffff3333ffff33330000000000000000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000aaaa0000aaaa0000ffff0000ffff00000000000000000000fffcfffcfaf8faf8fffcfffcfaf8faf8fffcfffcfaf8faf80000000000000000
  | 35 => 0xffffaa88ffffaa88ffff0000ffff0000ffffaa88ffffaa880000000000000000ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffffa0a0a0a0a0a0a0a0a0a0ffff8888ffff8888ffff8888ffff8888ffff8888ffff88888888888888888888ffff8080ffff8080ffff8080ffff8080ffff5555ffff5555ffff5555ffff5555
  | 36 => 0xffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffc0c0c0c0c0c0c0c0c0c0ffffc0c0ffff8080ffffc0c0ffff8080ffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaaaaaa0000aaaa0000ffffaaaaffffaaaa0000000000000000ffffaa88ffffaa88ffffaa88ffffaa88
  | 37 => 0xffffeeccffffeecc0000000000000000ffffe0e0ffffe0e0ffffe0e0ffffe0e0ffffccccffffccccffffccccffffccccffffccccffffccccccccccccccccccccffffccccffff8888ffffccccffff8888ffffccccffff8888cccccccc88888888ffffccccaaaa8888ffffccccaaaa8888ffffccccaaaa8888cccccccc88888888
  | 38 => 0xffffffccffffaa88ffff0000ffff0000ffffffccffffaa880000000000000000fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0ffffa0a0fffff0f0ffffa0a0fffff0f0ffffa0a0f0f0f0f0a0a0a0a0ffffeeeeffffaaaacccccccc88888888ffffeeeeffffaaaacccccccc00000000ffffeeccffffeeccffffeeccffffeecc
  | 39 => 0xffffffffaa00aa00ffffffffaa00aa00ffffffffa0a0a0a0ffffffffa0a0a0a0ffffffff88888888ffffffff88888888ffffffff33333333ffffffff33333333ffffffff30303030ffffffff30303030ffffffff22222222ffffffff22222222ffffffff00000000ffffffff00000000ffffffccffffaa88ffffffccffffaa88
  | 40 => 0xffffffffffffffff0000000000000000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffff00000000ffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaacccccccc88888888ffffffffaaaa8888ffffffffaaaa8888ffffffffaaaa0000ffffffffaaaa0000ffffffffaa88aa88ffffffffaa88aa88
  | 41 => 0xffffffffffffffffffcc0000aa880000fffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffffccccccccccccccccffffffffffffffffcccccccc88888888ffffffffffffffffaaaaaaaaaaaaaaaaffffffffffffffffaaaa8888aaaa8888ffffffffffffffffaaaa0000aaaa0000ffffffffffffffff8888888888888888
  | 42 => 0xffffffffffffffffffffccccaaaa8888ffffffffffffffffffff0000ffff0000ffffffffffffffffffccffccaa88aa88
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x8a37fff1437febfffffffffffff83383cfffffff8338039ffff11fc0fe07f81fe01ffffffffffffffc003ffe001fffc003fff8001fffe05d0156ddd5555ffffffffffffe0019f300014779cfe7e45173b9b0000001ffffffffffffffffffff0000000000000ffffffffffffff
  | 1 => 0x22410506640554000000000000003838c01c01d803f1f1001cee6c9ba4aa93ba22abffffffffffffc21f3e610e28ec21fcfc820e77364912446ddd5555ffffffffffffe10e10308704079cfe7e45173b9b1c78e1e3878787fffffffffffff07f07f83f81ff07f007e07f803f
  | 2 => 0xb7fdb776ffccddfffffffffffff9cffffce7c71f9cfffff0c3cfe7db67ffdb667ff77ffffffffffffce7ce1ffffff1ce7c3e3ffff8fcedb36ccdb333333ffffffffffffe73e70f39f0c0e73e1f1c30f07866b935f4d79197d0000000000000398f861cc7fc4398ff8c1847ff2
  | 3 => 0xd952c50b7755557ffffffffffffe706443380500673f9f9145cee6eca96285888a801fffffffffffff3832219c028033804040a200002dff6ffdbff33ffffffffffffffe73ffff39ffffe73ffffc30fffff6fbb7f6dbb99ddfffffffffffff39ff8f9cfffc739f1f9e187e3f3
  | 4 => 0xdb56d51b5555447ffffffffffffe73e44f39c501e7389c9145c0e0edbb6aada9aaa0bfffffffffffff39f3e79ce28ef39c41c8a2e003767fb3fecff54fffffffffffffff9c1fffce0ffff9c1fffc510ffffb2ed8ab66eaa2afffffffffffffce0cf9e700a3bce0f3f22881dcd
  | 5 => 0x22410506640554000000000000003838c01c01d803f1f1001cee68000000012000a0000000000000000000000000000038e0000077000080010088004400000000000000000e00000070001c0c00003819ffbfee7fbbbb99fffffffffffffffff8ffff8e07fff1f9e38f83c3
  | 6 => 0x49324cc9331133000000000000063063c3183cfc63078381043e1e24992224998888800000000000031831e18c020e3183c1c0820703008904141990155000000000000000e0e3007007600fc7c40073b9a044820a0cc80aa8000000000000007071803803b007e3e20039dcd
  | 7 => 0x5b76d5500000000000000000000673e7cf39c51d800000000000002d13682db32aaaa000000000000339c1c79ce00ef39f8f88a2e7735680b402d00550000000000000019ce000ce700019ce00005170000a2850a146828280000000000000c80c806400a00c80f3802801dc0
  | 8 => 0xdbfedffb7fd57ffffffffffffffe73ffff39ffffe73ffff145ffffad456d55a44ab54000000000000339cc199cfd71339c3030a2f88cb6ddfffedddfffffffffffffffff9cf9f3fffffff9cfe7e7fffffffb6edaab6eeaaaafffffffffffffce7cf9e738a3bce7f3f228b9dcd
  | 9 => 0x49324cc9333333000000000000063063c3183cfc6307838f3c3e1e24892644889991000000000000031830218c1e70318040479e180c09224aa9222aaaa000000000000063060c318eb88630181bae8c465ffffeeffffbbbbffffffffffffffffffffff8e3fffffffe38f9fcf
  | 10 => 0x7ddbefa000000000000000000007fc7c73fe3fe2000000000000003eec0007ccc00000000000000003fe3e380000003fe070700000001f00f803e00fe000000000000001ff0000ff80001ff00003ff80000926499922666460000000000000c60c7863079f8c601071e78603c
  | 11 => 0xfdffefffbfffbffffffffffffffffc7ffffe3fffffc7fffffe3fffbe13f02fd33fcaa0000000000003fe01c7ff000effe38f8fff07737f7ffbffefffefffffffffffffffff1fffff8ffffff1ffffff8fffffbb7df5f337f557ffffffffffffff8f8e7fc7fc4ff81c1dffc6232
  | 12 => 0x7e03f00fc03fc000000000000007ff8003ffc0007ff8000fffc00024992664999999800000000000031831e18c1e7e3183c1c79e1f0f3ff7ffeff77ffbbfffffffffffffffff1ffffff8fffe3f3ffffc7e7ffffffffb7ffd7fffffffffffffffffffffffffffff1c7ffffe23f
  | 13 => 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 14 => 0x2000100000000000000000000000000000070000000e005b66d99b6666667ffffffffffffce7ce1e73e181ce7c3e3861e0f0e07f03fc0ff00ffffffffffffffe001fff000fffe001fffc000fffe004800a04c802a8000000000000000071800003b000e3e20001dcd
  | 15 => 0x2000402200110000000000000000038000001c00070300000e0600100020000000000000000000000001c000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 16 => 0x2400140000000000000000000000000000071c00000ee000100020000000000000000000000001c000000e000000000000000000000000000000000000000000000000000000000000000000000026019806600660000000000000000c7800079f8000f0700007c3c
  | 17 => 0x12000a0000000000000000000000000000038e0000077000000000000000000000000000000000000000000000000000000000000000048002800000000000000000000000000000e3800001dc0
  | 18 => 0x2400140000000000000000000000000000071c00000ee00000000012000a0000000000000000000000000000038e00000770007203e80f200fa0000000000000001f0c000ff88001ff18000ffe40000000048002800000000000000000000000000000e3800001dc0
  | 19 => 0x20010004000400000000000000003800001c0000038000001c000010008000000000000000000000001c00000e00000000000000000008004001000100000000000000000e000007000000e000000700000000000048002800000000000000000000000000000e3800001dc0
  | 20 => 0x49324449331111000000000000063063c318041c63078381040e0641fe0ff83fe03ffffffffffffffc01fffe00ffffc01ffff800ffffc08904141990155000000000000000e0e3007007600fc7c40073b9a044820a00000000000000000000007071803803b00000000000000
  | 21 => 0x88000000000000000000000000000000000038e00001b6edaab6eeaaaafffffffffffffce7cf9e738a3bce7f3f228b9dcd
  | 22 => 0x24012004802a80000000000000018c0000c6000018c0000eba00000000044000111100000000000000000000001c70000000071c180c004c03300cc88cc00000000000000018f0000f3f0001e0e38e0f87800001100004444000000000000000000000071c00000001c706030
  | 23 => 0x24880004888000000000000000018c183000000018c060600000001244000244400000000000000000c60c180000000c603030000000092200012220000000000000000063060c00000006301818000000048024009005500000000000000031800018c00003180001d740000
  | 24 => 0x25fc0054bfc015400000000000018c7ffc00001d98c7fff0000ee69244955244555540000000000000c60c18631d710c6030375d188c89224aa80000000000000000000063060c318eb880000000000000049100009110000000000000000031830600000003180c0c0000000
  | 25 => 0xfddbefaf99bfaabffffffffffffffc7c73fe3fe27fc0e0effe311924892644889991000000000000031830218c1e70318040479e180c297f4bfd2ffaaffffffffffffffe631fff318fffe631ffffae8fffe4bfa5fe00000000000000000000318fff98c7fff00000000000000
  | 26 => 0x7dd8000f99800000000000000007fc7c700000007fc0e0e00000003e45f557c45fd540000000000003fe0c19ff1d713fe03037ff188cbf76fbebe66feaafffffffffffffff1f1cff8ff89ff0383bff8c464db36dd5b3377550000000000000f78f0e7bc7dc4f781c1df7c6232
  | 27 => 0x880202232000000000000000000000038e00007000e383e187fefffdfeefff77ffffffffffffffffe3ffffff1fffc7e7ffff8fcff76fbebe66feaafffffffffffffff1f1cff8ff89ff0383bff8c465fbb7df5f337f557ffffffffffffff8f8e7fc7fc4ff81c1dffc6232
  | 28 => 0x880002222000000000000000000000038e00000000e38301800000000000000000000000000000000000000000000000000000000080010088884400000000000000000e00000070001c0c38e0381800000000004400000000000000000000000000000000001c700000
  | 29 => 0x2008c0220011000000000000000003800038fc00070300000e0600100460000000000000000000000001c0001c7e0000000000000000080010088004400000000000000000e00000070001c0c000038180040000044000000000000000000000700000000000e0600000000
  | 30 => 0x2422140000000000000000000000000000071c0e380ee000100460111119800000000000000001c0001c7e000381871c1f0f0008023008888cc00000000000000000e0000e3f0001c0c38e0f87800401180004444000000000000000007000071f80000001c706030
  | 31 => 0x880242236000000000000000000000038e000071c0e383ef80000044000000000000000000000000000001c700000000000000000000000090005000000000000000000000000000001c7000003b800000000048000000000000000000000000000000000e3800000000
  | 32 => 0x880002222000000000000000000000038e00000000e3830180010046013111b800000000000000001c0001c7e00038f871c1f7f0000022009088d80000000000000000000000e380001c7038e0fbe00000000048002800000000000000000000000000000e3800001dc0
  | 33 => 0x22418d00000000000000000000003838c01f8fd800000000000000112082833202aa000000000000001c1c600e00ec01f8f8800e773408006201008988000000000000000e000007e38000e00038e7c06004002000804480000000000000000700000380000070001c738000
  | 34 => 0x24880004888000000000000000018c183000000018c060600000001210902251154880000000000000c601c063000e0c6381875d07030089063419989dd000000000000000e0e3007e3f600fc7c78e7fbfa044831a00044440000000000000007071803f1fb0000001c706030
  | 35 => 0x24a92ae0220011000000000000018c1bb0c63afe00070300000e061254002255400880000000000000c60dd800000e0c63b1b0000703092a00012aa000000000000000006306ec0000000631d8d8000000049125549115555000000000000031830618c75c43180c0dd746232
  | 36 => 0x24012004802a80000000000000018c0000c6000018c0000eba00001040850216141e00000000000000c00c00601d000c03be07401ff0082042810b0a0f00000000000000600600300e800601df03a00ff80495255c9555577000000000000031837618c75fc318ec6dd747e3e
  | 37 => 0x24880004ac8000000000000000018c183000000018c77c600000001200900252154a00000000000000c600006300000c638e075d077009004801290aa5000000000000006300003180000631c703ae83b8048024000000000000000000000031800018c000000000000000000
  | 38 => 0x24892aa0240014000000000000018c1830c63ae200071c00000ee01244955000000000000000000000c60c18631d7100000000000000092200012b20050000000000000063060c0000000631df180003b804910000959002800000000000003183060000000318ef8c0001dc0
  | 39 => 0x26013004c02ac0000000000000018f8000c7c00018f8000ebbc0001300980260156000000000000000c7c00063e0000c7c00075de00009804c001000100000000000000063e00031f000000e000000700004912554959557d000000000000031830618c75c4318ef8dd747ff2
  | 40 => 0x26880004c88000000000000000018f983000000018f860600000001312982a73356aa0000000000000c7c1c663e00ecc7f8f8f5de77349894c15200aa00000000000000063e0e331f00766300003ae800004c4a60a0000000000000000000031f07198f803b00000000000000
  | 41 => 0x26893aa4c8aaea800000000000018f9830c7fae218f8606ebbf11913449d5020002000000000000000c7cc1863fd71001c000000e00009a204013220100000000000000063e60c007000063e181800700004d102009910080000000000000031f306003800031f0c0c0038000
  | 42 => 0x26ad3af0000000000000000000018f9bbcc7faff800000000000001356082a77602aa0000000000000c7cdde00e00ecc7fbfb800e77349ab00013bb0000000000000000063e6ef000000063fdfdc00000004d580009110000000000000000031f37780000003180c0c0000000
  | 43 => 0x26ad3af4eeeaffc00000000000018f9bbcc7faff98ff7f7ebbffff93569d7a44555540000000000000c7cdde63fd7fcc6030375d188c89ab4ebc1990155000000000000063e6ef31febfe00fc7c40073b9a4d5a75e0000000000000000000031f37798ff5ff00000000000000
  | 44 => 0x49124c8911332200000000000006306043183ce06300808f3c301824012004801980000000000000031800018c0000318000079e000012000002400000000000000000018c000000000018c000000000000820000106000200000000000000c00c000000000c00f0000001c00
  | 45 => 0x48000009000000000000000000063000000000006300000000000024000004800000000000000000031800000000003180000000000012089012488cc4400000000000018c00e0c6000718c1c0c3cf03818904480804400220000000000000c600706300038000e0600001c0c
  | 46 => 0x48024889003322000000000000063000031838e06300000f3c301824012440001111000000000000031800018c1c70000000071c180c12009220000000000000000000018c0000c60e38000000000000000900480120066000000000000000c600006300000c600001e780000
  | 47 => 0x49324449331111000000000000063063c318041c63078381040e0624980004998000000000000000031831e00000003183c1c0000000124090024c0cc4000000000000018c1800c6000018c1e003cf03800900491124066640000000000000c6000063071c0c60e001e787c30
  | 48 => 0x49300049330011000000000000063063c000001c63078380000e0624980020000000000000000000031831e000000e00000000000000124c00024cc000000000000000018c18f000000018c1e0e00000000926000126600200000000000000c60c780000000c60f0700001c00
  | 49 => 0xfddbefaf99bfaabffffffffffffffc7c73fe3fe27fc0e0effe311924992664999999800000000000031831e18c1e7e3183c1c79e1f0f124c9330000000000000000000018c18f0c60f3f000000000000000926480126666000000000000000c60c786300000c60f071e780000
  | 50 => 0x49324cc9333333000000000000063063c3183cfc6307838f3c3e1e24992660000000000000000000031831e18c1e7e0000000000000012009002400cc0000000000000018c0000c6000018c00003cf00001fbf7dfdf337f557ffffffffffffff8ffe7fc7ffcff81c1dffc6232
  | 51 => 0x48024009003300000000000000063000031800006300000f3c00002081064012000a00000000000003003001801e7000038e00000770104000020d0005000000000000018018000000001801e7000003b80800400104864280000000000000c000006000000c00e381e701dc0
  | 52 => 0x480000092400000000000000000630000000000063071c000000002401200492198a000000000000031800018c000031838e079e077012009000000000000000000000018c0000c60000000000000000000900480000000000000000000000c60000630000000000000000000
  | 53 => 0x480240092433140000000000000630000318000063071c0f3c0ee02401244492199b000000000000031800018c1c7031838e079e1f7c12009220000000000000000000018c0000c60e38000000000000000900000124800280000000000000c600000000000c60e3800001dc0
  | 54 => 0x4a0250094033400000000000000633800319c0006338000f3dc000250128002000200000000000000319c0018ce000001c000000e000124c93324dcccdc00000000000018c18f0c60f3f18c1e7e3cf0fbf89004911248666c0000000000000c6000063071c0c60e381e787df0
  | 55 => 0x4a2658d00000000000000000000633838f19f8fd800000000000002513282cb339aaa000000000000319c1c78ce00ef19f8f8f9ee77352899416400cc0000000000000018ce0e3c6700778c00003cf00000944ca0a00000000000000000000c67071e33803b00000000000000
  | 56 => 0x4b3010097300400000000000000633e3c001c000633f838001c00025992e602000200000000000000319f1e18cfe7e001c000000e00012cc04025cc010000000000000018cf8f000700018cfe0e00070000944cb1b2cce6ee8000000000000c67071e33f1fbc67e3e3e7bfdfd
  | 57 => 0x4b365cd97773774000000000000633e3cf19fcfde33f9f9f3dfefea59b2e6833202aa000000000000319f1e78cfe7ec01f8f8800e77352cd9734000000000000000000018cf8f3c67f3f600000000000000966820b2ee80aa8000000000000c67c79803803bc67f3f20039dcd
  | 58 => 0x6c8b6aad88bbaa80000000000007bc1833de3ae27bc0606fbe31193645b55480198000000000000003de0c19ef1d71318000079e00001b22000362200000000000000001ef060c0000001ef018180000000d910001b1100000000000000000f783060000000f780c0c0000000
  | 59 => 0x6db92aedbbaabb80000000000007bc7bf0c63afe7bc7e3eeba3f1f36dc002244400000000000000003de3df800000e0c6030300000001b4cdb31200aa000000000000001ef18f0f78f3f06300003ae80000d956d5db5577770000000000000f783767bc75fcf78ec6df7c7e3e
  | 60 => 0x6c8b6aadacbbbe80000000000007bc1833de3ae27bc77c6fbe3ff93601b006c01dc000000000000003de0001ef00003de00007df00001b6edbbb6eeeeee0000000000001ef1efcf78fbf9ef1f8fbef8fc7cdb76ddc91155550000000000000f78f7e7bc7dfc3180c0dd746232
  | 61 => 0x71c38f0e3c3c3c00000000000007c07c03e03f007c07fc0fc03fe038e1c787001e0000000000000003e03e01f01f803e000007e000001c00e003800f0000000000000001f00000f800001f000003f000000db76dddb7f777f0000000000000f78f7e7bc7dfcf78fffdf7c7ffe
  | 62 => 0x71c38f8e3c3e3e00000000000007c07c03e03fe07c07fc0ff83ff838e000071e000a00000000000003e03e000000003e03fe000007701c70e3c38f0f0f00000000000001f01f00f80fc01f01ff03f00ff81fbb7df5f7b7f7d7ffffffffffffff8f8e7fc7fc4ff8ff9dffc7ff2
  | 63 => 0x7403a00ea43e9400000000000007cc0003e600007cc71c0ffa0ee03a01d00012000a00000000000003e60001f3000000038e000007701d00e80000000000000000000001f30000f98000000000000000000e800001d0000000000000000000f980000000000f9800000000000
  | 64 => 0x75cb8f0ebcbc3c00000000000007cc7c33e03f007cc7fc6fc03fe03ae400075e400a00000000000003e63e180000003e63fe300007701d72000000000000000000000001f31f0c000000000000000000000eb875e1d787d780000000000000f98f807cc7e00f98ff81ff47fc0
  | 65 => 0x71c38f8e3c3e3e00000000000007c07c03e03fe07c07fc0ff83ff87eedf7d7dedfdf5ffffffffffffffe3e39ff1ff13fe3fe77ff1ffc9d72ebebaf2fafa0000000000001f31f0cf98ff89f31ff1bfe8ffe4eb975f400000000000000000000f98f867cc7fc400000000000000
  | 66 => 0x79c0000f3c001400000000000007f07c000000007f07fc00000ee03ce1e7879e1f9e00000000000003f83e01fc1f803f83fe07fe1ff01e00f003c00fc000000000000001fc0000fe00001fc00003ff00000eb975f5d797d7d0000000000000f98f867cc7fc4f98ff8dff47ff2
  | 67 => 0x7dcbefafbcbfbe80000000000007fc7c33fe3fe27fc7fc6ffe3ff93e012007c0198000000000000003fe00018c00003fe000079e00001e7cf3f3cfcfcfc0000000000001fc1ff0fe0fff1fc1ffe3ff0fff8f3879f1e787e7c0000000000000fe0f807f07fc0fe0ff81ff87ff0
  | 68 => 0x7e03f00040004000000000000007ff8003ffc0000038000001c0003f01f80000000000000000000003ffc001ffe000000000000000001f7e9333efeccdc0000000000001ff1ffcc60f3f1ff1fffbcf0fbf8fbf499800000000000000000000ff8ffe63079f800000000000000
  | 69 => 0xffdbffaf99bfaabffffffffffffffffc73ffffe27fc0e0effe31197fbbfaaffbbfeabffffffffffffffff3e7ffe28effffcfcfffe7735fddfd5400000000000000000001fff9f3fff147600000000000000fc07e01f807f800000000000000fff0007ff8000fff0001fff8000
  | 70 => 0x7e03f00fc03fc000000000000007ff8003ffc0007ff8000fffc0003f01f80000000000000000000003ffc001ffe000000000000000001f80fc03f00ff000000000000001ffe000fff0001ffe0003fff0001ffb7ff5fb37fd57ffffffffffffffff8e7ffffc4fff1c1dfffe232
  | 71 => 0x7e03f00fc03fc000000000000007ff8003ffc0007ff8000fffc0003f01f80000000000000000000003ffc001ffe000000000000000001f88fc13f88ff440000000000001ffe0e0fff0071fffc0c3fff3818fc47e0804400220000000000000fff0707ff8038000e0600001c0c
  | 72 => 0x7e27f05066405540000000000007ff838fffc01d803f1f1001cee6bf13f82820002000000000000003ffc1c7ffe00ec01c000000e0001f89fc1400000000000000000001ffe0e3fff007600000000000000fc07e01fc87fa80000000000000fff0007ff8000fffe381fff9dc0
  | 73 => 0x7e03f88fc03fe200000000000007ff8003fff8e07ff8000ffff0183f01fc4000111100000000000003ffc001fffc70000000071c180c1f80fc03f00ff000000000000001ffe000fff0001ffe0003fff0000fc4fe0bfccffaa8000000000000fff071fff803bfffe3e3fff9dcd
  | 74 => 0x7e8bf00fc8bfc000000000000007ff9833ffc0007ff8606fffc0003f45f80244400000000000000003ffcc19ffe0000c6030300000001fa20403f2201000000000000001ffe60c0070001ffe18180070000fd1020091100000000000000000fff30600380003180c0c0000000
  | 75 => 0x7e8bfaa000000000000000000007ff9833fffae2000000000000003f11fc67f11ff980000000000003ffc1c1fffc7e3fff8187ffff0f1fa2feabf22ffaa0000000000001ffe60cfffeb89ffe181bfffc464fd17f5491155550000000000000fff3067fff5c43180c0dd746232
  | 76 => 0x7f33f04933001100000000000007ffe3c3ffc01c63078380000e063f57f82a44400000000000000003ffcddfffe00ecc6030300000001fabfc1522200000000000000001ffe6effff007663018180000000fd17f55fd97ffd0000000000000fff3067fff5c4fffef8dffffff2
  | 77 => 0x7fcbf00fc03fc000000000000007fffc33ffc0007ff8000fffc0003fe5f80000000000000000000003fffe19ffe000000000000000001fccff33fccffcc0000000000001fff8f0ffff3f1fffe0e3ffff878fe67e09fe67fa20000000000000fffc787ff8038ffff071fff9c0c
  | 78 => 0x7ffe444fffd11100000000000007ffffff18041c7ffffff1040e063ffe082fffe02aa0000000000003fffffe00e00efffffff800e7735fff0003fff00000000000000001ffffff0000001ffffffc0000000ff97e01ff97fa80000000000000ffff867ff8000fffff8dfff9dc0
  | 79 => 0x7ffc000fffc01400000000000007fffffc0000007ffffff0000ee03ffe0027ffe00880000000000003fffffe00000e3ffffff80007031fff0003fff00000000000000001ffffff0000001ffffffc0000001fffdaabfffaaaafffffffffffffffffffe738a3bffffffe28b9dcd
  | 80 => 0x7ffc105488800000000000000007fffffc01c01d98c060600000003ffe0807ffe02000000000000003fffffe00e0003ffffff800e0001fff0403fff01000000000000001ffffff0070001ffffffc0070000fff8001fff80280000000000000ffffff8000000ffffffe0001dc0
  | 81 => 0x7ffffff000000000000000000007ffffffffffff800000000000003ffff807ffffe000000000000003ffffffffe0003fffffffffe0001ffffc03fff00000000000000001fffffffff0001ffffffc0000000fff820bfff80aa8000000000000ffffff803803bffffffe0039dcd
  | 82 => 0x7ffffff066405540000000000007ffffffffffff803f1f1001cee6bffffff820002000000000000003ffffffffffffc01c000000e0001ffffffc10001000000000000001ffffffffffffe00e00000070000ffffffe00000000000000000000fffffffffffff00000000000000
  | 83 => 0x7ffffffe80000000000000000007fffffffffffffcc000000000003ffffffc99999980000000000003fffffffffffff183c1c79e1f0f1ffffffd222aaaa0000000000001ffffffffffffe630181bae8c464ffffffe91100000000000000000fffffffffffff3180c0c0000000
  | 84 => 0x3fffffffe4402000000000000003fffffffffffffffc303000e0001ffffffff00ff000000000000001fffffffffffffffe0003fff0000fffffffd7900280000000000000ffffffffffffff98ff8c0001dc0
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x1008c002001001102029c90500110020824800400000000000000003f80fc07e03c003efe0017d7c002faf8001dddc0000000000000000a0028a80540000942000142494d86805163310000000000000000000000ffffff0000000000000fff7dfefbfeeff
  | 1 => 0xcbd33f99b4cf8c6ad9c634f2f8c6d3d30c35beb800000000000000214085040020021128410828482120c002084600000000000000001020408a80540108102084040494c8680516131000000000000000070e1c30e387307b05e83d81ed07b007e07d803f
  | 2 => 0xcb932e9924ca8c6ad1c63470b8c6c3c30c349e180000000000000064cdd34c9265463460f7ba9a1c6341e1c71a0f0c000000000000003264c9a64932a31a30718d0c0e31a0f0c30d07860000000000000019fe67f33f99f18dfbf8c6df5f18dbfbe186f7f7
  | 3 => 0x2a0150000000000000025320a0145844400000000000000000000000000000000000000000000000000000000000000000000033fccfe67f33e31bf7f18dbebe31b7f7c30defee0000000000000019b664d32d99518db8f8c6c70718d1f9e186c3e3
  | 4 => 0x4081020800400420408210101042018004100c000000000000000008002001000800881000440080088010002400200000000000000001fc07e03f01e001f7f000bebe0017d7c000eeee0000000000000000500140000000004a10000a1200082000001100
  | 5 => 0x152854a2a0150253270929851925361a01458cc4000000000000000a142851400a0121128490828492130c00a0866000000000000000044811208804408448c042210608458080412301000000000000000193264d32499518d1838c6860718d078618683c3
  | 6 => 0x116645922d91521173e108acbc2117c3c104be1e000000000000000890224110088108918084420c108b010082460200000000000000076e5dbaec976ab5ebc75af1c6eb5f8f8c71f3796000000000000002a7aabf556aaf4a65f3a531e7f4a6e7e628b3fdf
  | 7 => 0x152854a000000253270929851900041000000880000000000000000a942a51500a8129938494c28c929b0d00a2c6620000000000000005401500a8054094c0804a6004094c82805161110000000000000002850a145002804844a12420a12484c3002821980
  | 8 => 0x157f55faafd57a537ffd29afbfa537fff145bfff800000000000000aabaaad57eabd29ad7a94d55b5299f7f8a2dbbfc0000000000000054a3728a8054094c9c2ef6556494d86825963310000000000000002a50a945402a04a64e12530a324a6c34028b1988
  | 9 => 0x226689944d80552871e2943cec5285c1cc303a1a00000000000000112144022240029428314a186029406066181008000000000000000890a2011120014a1418a50c3014a030330c08040000000000000003b72edd764bb55af5e3ad78e375afc7c638f9bcb
  | 10 => 0x224288000000052850629430c00000000820000000000000000000112100022240029428300010402940606208100800000000000000088022011000014a0000a5041014a000030c000000000000000000046851808c9020a72a4c53961a0a7218598694028
  | 11 => 0x227f89fc4fc07d287dfe943fefd285f5fc303bbb80000000000000111ec4fe25a03e9416cf4a0fb7e9429a9e180dd5c0000000000000089aa2291120014a1d5aa50d7254a134330c0a240000000000000004485100889000a50a0c5286180a5018198604020
  | 12 => 0x3700dc06e015077b0203bd905077b20a0d7584440000000000000019b166433248839cb9b1ce5a6c39cb61669a560a000000000000000bb6ee9b75b32b7bb71fbddcf0f7ba3f3f3cd87c60000000000000046851808c9020a72a4c53961a0a7218598694028
  | 13 => 0xffffffffffffffc89523591b6af8848894424a26884925328a532bffffffffffffffe4401100881540424000212000042400014520003ffffffffffffff0010044024894000020000209000040408204828000000000000006ed5b94dc92a0ef6eed77b6bb2ef6db59aeb59a8
  | 14 => 0xffffffffffffffd0244192093252002181000c2c20070103081e0a7fffffffffffffe64e99bccdb77c63464e31a593c6349e9965a9f5fffffffffffffff23fc8fe47fabe213f7f109bebe2137d7ca29eeefffffffffffffff917a47f236d5f1095b38849e5f109a6a6514b757
  | 15 => 0xffffffffffffffd1244592293352112381088c3c211703030c9e0e7fffffffffffffe89222c80000010891c084461e000200000004003ffffffffffffff44111448a4cd48440a042220d0844c0c0c325839ffffffffffffffa200880440660422040211002042240406190808
  | 16 => 0xffffffffffffffdc3871e38a3c62c22d09610f092c273c03c11fe07fffffffffffffecdab3ec8db57d4ad5caa5671f44269299452d95fffffffffffffff66559d6cedefea562a552b28daa56c9cce3b5cbfffffffffffffffa2cc8b245b66a422e7c2115978422f8786197c3c
  | 17 => 0xffffffffffffffdcbd73f8000002c6ad9d634f2f800410000008807fffffffffffffee5c39f1cd1f71635684b1a78496379e01e5aff03ffffffffffffff7201c80e40fa0b1a00058d0000b1a8200f2d1101ffffffffffffffb878e3e7167ce5845b12c21e5a584e7a07923fd4
  | 18 => 0xffffffffffffffdd3c75f3ab3f72d32f89698f3d2d373f03cd9fee7fffffffffffffee9c3af1d51fb1699784b4c78c969b9f01e6cff23ffffffffffffff73fdcfee7ffbeb1bf7f58dbebeb1bff7cf2dffefffffffffffffffb97ae7f736fdf58d5b3ac69e5f58de7a6796bfd7
  | 19 => 0xffffffffffffffdd95775bbb7ffad78a956bca36ad7b2f33cfd76fffffffffffffffeecabbac8db57d6bc54ab5e51b44249299452995fffffffffffffff7601d80ec0fe0b5e0805af0040b5e8280f3f1111ffffffffffffffbb7aeff776fff5af5f3ad79e7f5afe7e679fbfdf
  | 20 => 0xffffffffffffffd1244592293352112381088c3c211703030c9e0e7fffffffffffffeeffbbfddffffd6bfffeb5f7dfd6bffff9e7fffffffffffffffffff76f5dfeeedffeb5ebe75af3cfeb5fcfccf3f7fbfffffffffffffffbb7aeff0000005af5f3ad79e7f00082000001100
  | 21 => 0xffffffffffffffe24601144da2552850e00028a45281c1c618321a7ffffffffffffff123000226c0029428700010402940e0e20810083ffffffffffffff88022011008814a0000a5041014a000038e00001ffffffffffffffbb7aeff776fff5af5f3ad79e7f5afe7e679fbfdf
  | 22 => 0xffffffffffffffea80aa05502a85ac8002d650405ac8000eba40007ffffffffffffff56bd5aeaff57ed66c7b6b3d736d64f2ff5d399dfffffffffffffff899a2651368954a1c78a50f3b14a170738e0e869ffffffffffffffc48d12289b44aa50a1c52871c8a503839c706434
  | 23 => 0xffffffffffffffead722055fea85acd8f44260805ac9e5f69a60107ffffffffffffff56b808aaff12ad66c7a0014522d64f2fb0c190d3ffffffffffffffab5c00157f0016b363d00082016b2797d0408041ffffffffffffffd52b56bab6d5fb59112dacb4cdb5924a7d74a657
  | 24 => 0xffffffffffffffeaff23fd5feafdacfdfc426fafdacdf5f69a7bbbfffffffffffffff56bd5aeaff57ed66c7b6b3d736d64f2ff5d399dfffffffffffffffab5ead60000016b363db59eb9a00000020800001ffffffffffffffd5ae46babfd5fb59b1e884d54db593cbed34e677
  | 25 => 0xffffffffffffffe24689144da2552850e29438e45281c1ce38321a7ffffffffffffff123448a26d12a9428714a1c722940e0e71c190d3ffffffffffffffabfeaff57fabf6b3f7fb59ffbf6b37d7fae9eeefffffffffffffffd5ff57f000000b59fbfdacffdf00082010401100
  | 26 => 0xffffffffffffffead700055fc005acd8f40020805ac9e5f41020107ffffffffffffff56bd5aeaff57ed66c7b6b3d736d64f2ff5d399dfffffffffffffffab0aa81552aa16b3418b59c3016b23033ae98041ffffffffffffffd5af56babfd5fb59b1edacf5cdb593cbfd74e677
  | 27 => 0xfffffffffffffff266c9964db2572871e3943cec7287c1cf383e1a7ffffffffffffff76fddbeeff77ef76e7f7bbdf3ef74feff7db9fdfffffffffffffffab5ead757fabf6b363db59eb9b6b2797fae9ccefffffffffffffffd5af56b889000b59b1edacf5cda5018198604020
  | 28 => 0xfffffffffffffff346cd166db3573952e39cb8f47393c3cf3cb61e7ffffffffffffff9a3000336c0039ca97000104039c9e1e20810083ffffffffffffffcc933659a4cd5ce48e0e7271f1ce5c0c3cf27839ffffffffffffffe601980cc0660e7204073920a0e724041e790808
  | 29 => 0xfffffffffffffff366cd922933573973e39cbcfc2117030b2c9e0e7ffffffffffffff9b366c80000039cb9f1ce5e7e000200041004003ffffffffffffffcd991659b6cd5ce5cf8422b2f1ce5f0f1c72f879ffffffffffffffe6cc000cdb000e72e7c0004100e72f8788204020
  | 30 => 0xfffffffffffffffe38f9e7ca3e67ea2d0bf51f497ea73c0ff91fe07ffffffffffffffdfbf7efbffdffdefdfbef7f7f7deff3ffdf7f9ffffffffffffffffcd9b3659b6cd5ce5cf8e72f3f1ce5f0f3cf2f879ffffffffffffffe6cd9b289b44ae72e7c73979f8a50b839c707434
  | 31 => 0xfffffffffffffffe7ef9f7cfbe77ea7debf53fed7ea7fdcff93ffa7fffffffffffffff3f7cf8000003f53ef5fa9ff6800208041004403fffffffffffffff9f9c7df3ef9dfa9f7a584beb5fa9ff71f64ffe9fffffffffffffffcfc000f9f000fd4fbd0004100fd4ffb88204020
  | 32 => 0xffffffffffffffffd7ff5fffffffffdaf7fffaf6fffbeffffff77fffffffffffffffffbf7efbf7dfbbfdbff5fedffebfdbffe7fedfff3fffffffffffffffdfbf7dfbefddfedffaff6fff5fedfff3ff6fff9fffffffffffffffdfee7ffbffdffddfbfac6df5ffddffbefb6fff7
  | 33 => 0xfffffffffffffffffffff8000007ffffffffffff800410082008807fffffffffffffffffbbfffffffffffffeb5f7dffffffffbeffffffffffffffffffffff1bfc5ff6ff5fff4b8fffe3d1ffef2f3fffd979ffffffffffffffff01fc0fe07f0fff0407ffa0a0fff4141fff8888
  | 34 => 0xfffffffffffffffbd700077fc007bddaf40020807bdbe7f41020107ffffffffffffffdd277cbbc9debded1c1ef6e3e3def8187df6f073fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff89b44afffffffffffffa50ba39c707534
  | 35 => 0xfffffffffffffffbf7efda293357bdfbf7defefea117030b2c9e0e7ffffffffffffffdfba2cbbff9abdefdfa84565e3deff3fb8e5f0f3ffffffffffffffefdc001dff001ef7efd0008201ef7f9fd0408041fffffffffffffff7afdebefff7ff7bb5efbdf5edf7b7cfff7dee7f
  | 36 => 0xfffffffffffffffe80fa07d03e87ee8003f750407eea080ffb44407ffffffffffffffe7ef9ffcfbf7fe37ecff1bf97fe37fe9fe5bff5ffffffffffffffff1e3c79e38f19f09f42f84fc25f09ff03f04ff81fffffffffffffff7efdfbefff7ff7bf7efbdfdfdf7bfcfff7dfe7f
  | 37 => 0xfffffffffffffffeff0007dfc007eefdfc0020807eeffdf41020107fffffffffffffff5efdffedbf7ff756cffbafb7ff779e9ffdaff5ffffffffffffffffae3ef9f68fb9fbab42fdd7d25fbbcf03fed7f81fffffffffffffffd71f7c000000fdd5a17eebe9200082010401100
  | 38 => 0xfffffffffffffffefffbfb8a3c67eefdfff77fefac273c0be11fe07fffffffffffffff7ffdfc000003f77efffbbff7c00208041004403fffffffffffffffbfdcfff7ffbffbbf7f58dbebffbbff7df6dffeffffffffffffffffdfee3cfbff8cfddfbfac25f12fddffbefa27fe0
  | 39 => 0xffffffffffffffff95ff5ffb7fffff8a97ffda76fffb2f3fffd76fffffffffffffffffc07f03f81fc3ffc101ffe8283ffd0507ffe2223fffffffffffffffe03f80ec0fe1ffe080fff4140b5e8282fbf1111fffffffffffffffdfff7ffbffdffddfbffeeffdffddffbfff6fff7
  | 40 => 0xffffffffffffffffd70007ffc007ffdaf40020807ffbeff41020107fffffffffffffffdefffffdbfffffd7cfffefbfffff9f9fffeff7ffffffffffffffffef7fff540aa1ffebe7fff7dff6b30403ae92201ffffffffffffffff7bfff000000fff5f3fffbeff00082010401100
  | 41 => 0xffffffffffffffffd7ff5fffffffffdaf7fffaf6fffbeffffff77fffffffffffffffffebffadd81fc3ffed7bfffd7b56bd0505f7e2223ffffffffffffffff5ddd7fffffffff6bd5afaadbffefbfdf7fddffffffffffffffffffaeec0fffff0fffb5ead7c120fff7dfefbfc8a8
  | 42 => 0xfffffffffffffffffffff8000007ffffffffffff800410082008807fffffffffffffffffbbfffffffffffffeb5f7dffffffffbefffffffffffffffffffffffc001fff001ffffff0008201ffffffd0408041fffffffffffffffffe000abf800ffffff8004100b59bebe8204020
  | 43 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeaff57fffffffffffffed66faff5d3dddfffffffffffffffffffffeeedfffffffffffffffeb5fcfcefbf7fbffffffffffffffffffffff236d5ffffffffffffff109a6a7554b757
  | 44 => 0xfffffffffffffff342cc0664b3073952639cb0d07392c2cf3ca4147ffffffffffffff98066033019839c8101ce482839c901079e42023ffffffffffffffcc01101980cc1ce40804220041ce48081c721011ffffffffffffffe4cc832c9b64ae50e3c2005958e50f838e307c34
  | 45 => 0xfffffffffffffff34645166db3573952e108a8b47393c3c71cb61e7ffffffffffffff9a3000336c0039ca97000104039c9e1e20810083ffffffffffffffcc933659a4cd5ce48e0e7271f1ce5c0c3cf27839ffffffffffffffe6499b245266ae7247073938f8422e0616593c1c
  | 46 => 0xfffffffffffffff346cd166db3573952e39cb8f47393c3cf3cb61e7ffffffffffffff9a3668a26d12b9ca971ce5c7a2940e0e71c190d3ffffffffffffffcd1b344000001ce54b8e72e3d000000020800001ffffffffffffffe68d9a2cdb66ae72a5c73971e8e727879e796c3c
  | 47 => 0xfffffffffffffff36644866d91073973e108a4987397c3c514ac147ffffffffffffff9b3000336c0039cb9f000104039cbe1e20810083ffffffffffffffcd9b3659b6cd5ce5cf8e72f3f1ce5f0f3cf2f879ffffffffffffffe6cd9b2cdb66ae72e7c73979f8e72f879e797c3c
  | 48 => 0xfffffffffffffff36645966db3573973e108acbc7397c3c71cbe1e7ffffffffffffff9b322c80000039cb9f084565e000200000004003ffffffffffffffcd991019b6cc1ce5cf84228241ce5f0f1c729051ffffffffffffffe6cc832cdb64ae72e7c2005958e72f878e307c34
  | 49 => 0xfffffffffffffff342cc0664b3073952639cb0d07392c2cf3ca4147ffffffffffffff9b366cb36d9ab9cb9f1ce5e7e39cbe1e79e5f0f3ffffffffffffffcd9b364000001ce5cf8e72f3f000100020802001ffffffffffffffe6cd980cdb660e72e7c73961a0e72f879e794828
  | 50 => 0xfffffffffffffffbf7efdf7ffbffbdfbf7defefefbdfe7ffbeff3ffffffffffffffffdfbf7ec8db57fdefdfbef7f7f4426929d552d95fffffffffffffffee57bd7dedeffef62a5f7b69dbef6c9cfefb5cbfffffffffffffffe6cd9b2889000e72e7c73979f8a5098198605020
  | 51 => 0xffffffffffffffff00fc07e03f07fb0203fd90507fb20a0ffd84447fffffffffffffff7ffdfdcdbf7ff77efffbbff7d6379e9df5aff5ffffffffffffffffbfdcfff7ffbffbbf7f58dbebffbbff7df6dffeffffffffffffffffd7bf7ffb6fdffdd5b3feebedffdde7a7ff6bfd7
  | 52 => 0xffffffffffffffff7e0007ef8007fb7fe80020807fb7ffc41020107fffffffffffffff9c7ef3f51fb3fd9785fecfacbfdb9f07fecff23fffffffffffffffce3f78e80fc1fecbc2ff67d64b4d8682fb63311fffffffffffffffe71fbc000000ff65e17fb3eb200082010401100
  | 53 => 0xffffffffffffffffbdfffffb7fffffaf9fffdf7fffff3f3fffdfefffffffffffffffffbf7efbf7dfbbfdbff5fedffebfdbffe7fedfff3fffffffffffffffdfbf7c000001fedffaff6fff400104020802201fffffffffffffffefce3cfdf78cff6ffd2c25f12ff6fff8fa27fe0
  | 54 => 0xffffffffffffffff80fe07f03f87ff8203ffd0507ffa0a0fffc4447fffffffffffffffc07f01d81fc3ffc101ffe82816bd0505f7e2223ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 55 => 0xfffffffffffffffffffff8000007ffffffffffff800410082008807fffffffffffffffdefffffdbfffffd7cfffefbfffff9f9fffeff7ffffffffffffffffef7fff980cc1ffebe7fff7dffce58483cf23211ffffffffffffffff7bfff000000fff5f3fffbeff00082010401100
  | 56 => 0xfffffffffffffffff7775ffffffffffbf56beab6ffffeff7dff77ffffffffffffffffff37fc9d81fc3fff9f1fffe7e16bf0505f7e6223ffffffffffffffff99d81ff6fe1fffcf85af8241ffff2f1f7f9151ffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 57 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdddbfffffffffffffffd6bf9f9df7eff7fffffffffffffffffffffe000001ffffffffffffe00104020802201fffffffffffffffffeeffffffffffffffad7df7fffffffefbfffff
  | 58 => 0xfffffffffffffffbd7ef5f7ffbffbddaf7defaf6fbdbe7ffbef73ffffffffffffffffdebf7af301983deed7bef7d7b79c901079e42023ffffffffffffffef5d9d7dffeffef76bd52baadbef6f9fde7bdcfffffffffffffffff7ae000eff800f7bb5e8004100f7b7cfe8204020
  | 59 => 0xfffffffffffffffbf7efdf7ffbffbdfbf7defefefbdfe7ffbeff3ffffffffffffffffdfbb3eeaff57fdefdfaa5775f6d66f2fb4d3d9dfffffffffffffffef9bbe5540aa1ef7cf8f7bf3f16b30003ae92001fffffffffffffff7efdfbefff7ff7bf7efbdfdfdf7bfcfff7dfe7f
  | 60 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc07f03f81fc3ffc101ffe8283ffd0507ffe2223ffffffffffffffefdfbf7dffeffef7efdf7bfbfbef7f9ffefbfcfffffffffffffffff7efdfbabfd5ff7bf7efbdfdfdb59bcbfd74f677
  | 61 => 0xfffffffffffffffc78f1e78e3c67c27d0be13f097c27fc0fc13fe07ffffffffffffffe3c78f3c01e03e13e85f09f84be130c07e086603fffffffffffffff003c01e00f01f08000f844001f088203f041101ffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 62 => 0xfffffffffffffffe7ef9f7cfbe77ea7debf53fed7ea7fdcff93ffa7fffffffffffffff3f38fbe7df3bf53ef4b097d6bf53fee3ec9ffd3fffffffffffffff3f7cffe7dfbff1bf67f8dfcbff1bff4ff2dffaffffffffffffffffcf5f3cf9d78cfd4fad7ea7f92fd4ff99fe27fe0
  | 63 => 0xfffffffffffffffebdfbffdb7effeead9ff75f6ffeef3d3ffb5febffffffffffffffff5efdfdcdbf7ff756cffbafb7d6379e9df5aff5ffffffffffffffffaf7efe000001fbab67fdd7dbe00104020802201fffffffffffffffd00e40fa07d0fdd0002c68000fdd4100fb68880
  | 64 => 0xfffffffffffffffefff3ffdffeffeefdffe37faffeeffdffdb7ffbffffffffffffffff7fb9ffefff7ff77efeb1b7d7ff77fefbedbffdffffffffffffffffbfdcfe000001fbbf7f58dbebe00104000002201fffffffffffffffdf1f7cfbc7dcfddfa17eefe92fddff81ff6ffc0
  | 65 => 0xffffffffffffffff7efdf7efbf77fb7febfdbffd7fb7ffcffdbffe7fffffffffffffff7ffdffefff7ff77efffbbff7ff77fefffdbffdffffffffffffffffbffefff7ffbffbbf7ffddffbffbbff7ffedffeffffffffffffffffdfff7f7207d0fddfbffeeffdf58dc3017d69980
  | 66 => 0xffffffffffffffff7e75f7efbf77fb7fe969afbd7fb7ffc7ddbffe7fffffffffffffffbc7ef3f71fb3fdbf85fedfacbfdbff07fedff23fffffffffffffffc03f01f80fc1fec080ff64141fec8283ff61111ffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 67 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc07f03f81fc3ffc101ffe8283ffd0507ffe2223fffffffffffffffdfbf7dfbefddfedffaff6fff5fedfff3ff6fff9fffffffffffffffefdfbefdf7eeff6ffd7fb7ffaff6fff9ffb7ffc
  | 68 => 0xffffffffffffffff80fe03b03f87ff8203ffd0502d7a0a0befc4447fffffffffffffffc07f00000003ffc101ffe828000000041000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000fffffffffffff00082010401100
  | 69 => 0xffffffffffffffffc2fe04448007ffd263fff0d05280c0cc3020107fffffffffffffffd47f53f81fc3ffd385ffeaacbfff0d07ffe6623fffffffffffffffea3fa8000001ffe9c2fff556400104020802201ffffffffffffffff01fc0fe07f0fff0407ffa0a0fff4141fff8888
  | 70 => 0xffffffffffffffff95ff5ffb7fffff8a97ffda76fffb2f3fffd76fffffffffffffffffcaffac8db57fffc54bffed3b4424929d552995ffffffffffffffffe13fc5fe4ff5ffe0a0fff61d1ffec2c3fff5939ffffffffffffffff85fc0fe97f0fffa4c7ffe1a0fff5959fffc8a8
  | 71 => 0xffffffffffffffffbdfffff03f87ffaf9fffdf7ffffe1a0fffccc47fffffffffffffffdefffc000003ffd7cfffefbfc00208041004403fffffffffffffffe93fe5fe4ff5ffe8e0fff71f1fffc2c3fff7939ffffffffffffffff49ff245266afff4707ffb8f8422e0616593c1c
  | 72 => 0xffffffffffffffffbdfffbbb7fffffaf9fffdf7fad7f3f3befdfefffffffffffffffffdefffdd81fc3ffd7cfffefbfd6bf0d05f7e6623fffffffffffffffef7ffe000001ffebe7fff7dfe00104020802201ffffffffffffffff7bfffff6ffffff5f3fffbefffffe7e7fffbfdf
  | 73 => 0xffffffffffffffffc6ff17fdbfd7ffd2e3fff8f47ffbcbcffff65e7fffffffffffffffe37f8a26d12bffe971fffc7a2940e0e71c190d3ffffffffffffffff1bfc5ff6ff5fff4b8fffe3d1ffef2f3fffd979ffffffffffffffff7bfffff6ffffff5f3fffbefffffe7e7fffbfdf
  | 74 => 0xffffffffffffffffd7ff5fffffffffdaf7fffaf6fffbeffffff77fffffffffffffffffebffaeaff57fffed7bfffd7b6d64f2ff5d399dfffffffffffffffff5ddd7fffffffff6bd5afaadbffefbfdf7fddffffffffffffffffffaeeebabfd5ffffb5ead7d56db593cbed34e677
  | 75 => 0xfffffffffffffffffffff8000007ffffffffffff800410082008807ffffffffffffffff37fcbfedfebfff9f1fffe7e3fffe5e7ffff2f3ffffffffffffffff5ffd7fffffffff6bdfffebdbffefbfffffddffffffffffffffffffaffebabfd5ffffb5effff5edb593cbfd74e677
  | 76 => 0xffffffffffffffffe6ff966db357fff3e3fffcfc7397c3cf3cbe1e7ffffffffffffffffffffeaff57fffffffffffffed66faff5d3dddffffffffffffffffffffff57f001fffffffffffff6b37d7f0c0a241ffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 77 => 0xfffffffffffffffffffffff03f87fffffffffffffffe1a0fffccc47ffffffffffffffffffffc000003ffffffffffffc00208041004403ffffffffffffffff9bfe5ff6ff5fffcf8ffff3f1ffff2f3ffff979ffffffffffffffffcdff2ffb7fafffe7c7fff9f8ffff979ffffcbc
  | 78 => 0xffffffffffffffffff4487ffd107fffffd08a4987ffffff514ac147fffffffffffffffffaa53ffea83fffffe94d2ccbffffffaaad66a3fffffffffffffffffc001fff001ffffff0008201ffffffd0408041ffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 79 => 0xffffffffffffffffff71e7fffc67fffffd612f897ffffff7d13ff07fffffffffffffffffa2cbfff9abfffffe84565e3ffffffb8e5f0f3fffffffffffffffffc8d7fffabfffffff109aa9bffffffda69cceffffffffffffffffffea94fffaa0ffffffa534b32ffffffeaab59a8
  | 80 => 0xffffffffffffffffff77fd5feafffffffd6befbfdacdf5f69a7bbbffffffffffffffffffbbaffffffffffffeb5f55b7ffffffbeffbbfffffffffffffffffffdd81ffffe1ffffff5af8241ffffffdf7f9151fffffffffffffffffee7fffffdfffffffac6df5fffffffefb6fff7
  | 81 => 0xfffffffffffffffffffff8000007ffffffffffff800410082008807fffffffffffffffffff03ffffc3fffffffff8683ffffffffff22a3fffffffffffffffffff81fff001fffffffffc341fffffff0c08041fffffffffffffffffeeffffffffffffffad7df7fffffffefbfffff
  | 82 => 0xfffffffffffffffffffffbbb7fffffffffffffffad7f3f3befdfeffffffffffffffffffffffdddbfffffffffffffffd6bf9f9df7eff7fffffffffffffffffffffeec0fe1ffffffffffffeb5f8682fbf3311fffffffffffffffffffff236d5ffffffffffffff109a6a7554b757
  | 83 => 0xffffffffffffffffffffffd03e87fffffffffffffeee180ffb4cc07fffffffffffffffffffff36d9abfffffffffffff9cbe9e79e5f4f3fffffffffffffffffffff57fabffffffffffffff6b37d7fae9eeeffffffffffffffffffffffabfd5ffffffffffffffb59bebfd74f777
  | 84 => 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0fe1ffffffffffffffff8683fff3311ffffffffffffffffffffffbffdfffffffffffffffddffbfff6fff7
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0x68af8c4514
  | 4, 0 => 0xa3b19305b27ad1e8ac65392168f398a2046eb4784bdd12605a3ce62883242ce642c65392168f2963254a2b478a200f26259cc4d8cae242d1e731b3c921691398a1e490b4c95b1938515a3b91a46226ad1e28793012168f1485224c0b47692f8c44f5a3ce588a7242d25a4be3114568ebe592709ead067af8c4515a3c519a79312d1e28f774a25687146326ca2b479cc50fe415a3c51a486312d1e8ac64e13d608be59188a2b4763278c04859cb458c6228ad1d8c952e93d68ebe5929c90b398f3194e485
  | 4, 1 => 0x1476baf8c44d5
  | 5, 0 => 0x9cc5208c653945a8f408a3194e486a3c6d8c9c4b945a8f147bbad0c586a845202c631145a9114632712e516a3d1228f775a25a8f45631889a48690c5204c631145a92f761ac8c45169cc7a28d931145a8f147bac912606a3bddc6b231145a8f438a31938516a3c51f6c344989a8f146b188ba516a3c51d0c631131a8f39632c94e486a3cb5a4be31145a8f143c988ba486a3d0a28c64e13da8f147bb9d205e6a3c518cbe4e13da8f398a1ccc4486a3c158c9e30145a8f397fb194e516a3ce5fec653935a8f055f2c94e516a3c5204e7310fda8f398a244f4376a3c15c2b231145a8f396327938376
  | 5, 1 => 0xa3af9646226921a931481318c4516a3ce636c657921a8f145da60c4516a44e628c657921a8f448dbdd96af6a3ce636cb4e145a8f398a3dd12416a44e628cb4e145a99147b9e4c0516a3ce63ed931145a8f146f2f8c44a6a3c5216bb31145a8f398a16086416a3cd604b231145a8f396329d3c486a3cde04c631145a731e631889a486a3bdd8caa2d93da8f398a31918486a3c6e04c631145a8f3963254c44f6a3c518c9c4b93da911481318c4516a3c518c9530145a971481318c4506a3c518caf30121a72c655a78c4486a3c9204c631135a8f14811e4c4516a3cb58cbe4a945a9b14632f936516
  | 5, 2 => 0xa3ce58c8431121a9d1481314c4516a94a5eec62d945a8f3996c50f2486a3ca58c5b2890da8ec654a78c44868a44204c631145a8f1488ac0c4516a3ce65ac651119a8f398a29ce6486a3bfd8c622e935a8f3982b114e516a3c518ca72e921a8f396b33cc4516a3c521af744981a8f398a1fc7e376a3ce58cb24e13da8f3963270b84d6a3d018c9e31121a8f298a31938516a3d11fec631135a8f146326cc0516a3d158c622790da8f448a3194e486a3cadee7930145a8f026db18c4516a3c518c7d31145a8f1482b90f2626a3c518c863f989a8f398a360c4516a3c52067930145a8f146b2d8c4516
  | 5, 3 => 0xa3ce65ac651121a8f448db1938516a8d1da4be31145a28c64d264c4516a3d118c9e31121a91448a31938516a3c51b2aa31121a8f148132cc4516a3ce636913c8dda8f396329cb6486a3c5204c653945a91398a244f2376a3ce6287a218dda8f3d8db1938516a3c520a863c989a913d8a31938516a3c51f4c644989a631482b18c4516a3af964622790da92be59188a2436a54e628c64e13da8ef661ac8c45168a4098cab31145a8f14813c4b0516a3ce5a4c63113da8f146ca64c4516a4ce5a4c631145a732d6325528516a3ce58ca74a945a8f14631fcc0516a3cf62879218dda6d1481318c4516
  | 5, 4 => 0xa3c5204c6578dda9b1481318c2516a3ce1f8c631145a290a6e2f8c4516a3c51c8b231129a8f39621889a486a5ce628c657121a8f398a248f2376a3ce58c9d31121a8f2b63264c4516a3c5204c62d145a8f1b63270ba516a3c520a7930145a8f1472348c4516a3b193c622e921a8f448a319384f6a44518c9c2e945a56f7632acc0516a3c9deeb243189a8f147ba410c586a3bdd8ca52d945a8f39893194e486a3ce6289c3c8dda2903632acc0516a3c5204bb31145a8f146329d46486a3c51acbe31145a8f469cb194e486a64518c9931145a8f1463218c4446a3ce62873218dda8f145f1e4c4486
  | 5, 5 => 0xa63dd8c9e30145a8f147ba18e6626a6c518c9b2e945a8ec62e96c9e436a3ce628e03112da8f398a319184c6a3ce58c9631135a8f1463290c44869cc51567931121a8f3966318c44d69cbc98c9a31145a8ee4591889a436a3ce628d953921a73146b354c4516a3c098c9e31145a8f4496b192a516a3c5204bd31145a8f146b34cc4516a3c518caa4e0dda9b448a319365168a349a0be31145a8f1469188ac516a3b8564622890da8f398a42912376a3ce62882218dda9b479cc50f2486a3ce637053c945a91398a414f2516a3c518c9c2e93da8f1463238c4486a3cb58c982d945a8f143c9d0c4486
  | 5, 6 => 0xa3c51ee7330145a8f448a42912626a3d02287931121a93397fb18c44d68a4158cab30145a93055f2c8c4516a4ce628c653921a8eff632f8c44d6a3b497c6228935a8f147bba4b0516a3c518cbe53921a8f398a1e4903768a409cac631145a8f2980318b6516a3c51eee748181a8f3989319384f6a6451eeb831145a8f397f318c44d6a3ca60ac62d945a8f1482b0d12626a3ce58c9c4993da72ff7eb18c44d6a64ad8c622890da8f0363278c05169ccb58c9a49945a8f39923194e486a3ce640c653921a732182b194e516a3ce58c9c2d93da8f2d63254ba516a3ce628c64e105a9f1481318c4516
  | 5, 7 => 0xa8ca9eec631145a8f1b63260c4516a3c51ee8638189a8f147dac90c626a3ce53c7931121a73146ca68c4516a3c51aebe31145a8f398d9e486376a64adeeb831145a8f148131912626a3d160ac653945a8f3990364c44d6a44e62879218dda8f14549e4c4486a8c4a04c631145a8f398a240b0486a3cb604c62d945a8f3996b193c486a3c51a4c331145a991463270c0516a3c51867f31145a8f398dbdcf45168a319389a30145a8f396ca78c4486a3c51a8bb31145a65147bb18c4516a3d05fec631135a8f398dbe4f2516a3d165ac64e145a732482318c44d6a3d0628c653921a91398a3e4f2516
  | 5, 8 => 0x28f3f8a1e486376a3ce628eb3f945a73217bb194e376a3d1228d631145a8f1b632f938516a3d12287931121a731463271344f6a3c518c983113da8ec65f278c4486a3ce5aec631135a9114632f938516a3cb57cb24e145a8f0e81318c4516a3c4e04c631145a8f3d8a244f2376a0c5208c631145a8f147d3c4b0516a3c5214602c145a7321631889a486a3ce628eb2c131a9b398a3195a486a44e636c64e145a8f2b63270c0516a3c5204c657145a731b6327134516
  | 6, 0 => 0xa3ce636c64e1446ef478a3197caf31121c01479ccb58c9528b52289147bb195e377a3ce65ad263188a2f489cc518c9c288dde73147bb195eac1bbd1e48f763304c44d7a3c51ee7438188a2f47a2451ee902c145e8f338a3dd8c6228bd1e73147babcf4377a44e636c63114486f398a319389a288dde8f2b63188c05121bd1e73147bbad12517a651e56f763188a2f479cc6d8caf488dde8f398a3e55e791bbce628f765abd56377a3ce636f73c988a2f478a43dd0c631145e8f396329cb65121bd227314632bd22377a3ce628eb2c14486f479cc158cb253945e8f398a3dce6511bbd1e8314631889a487a3c5204f163188a2f47924158c622e935e8f14829e4c45d28bd1e7314631889e487
  | 6, 1 => 0xa3ce628ce63188a2f479cc518caf490dde93147bb19826228bd1e72f74f1ccc4517a3ce58c9e4e188a2f479cc51eebb46145e8f1482af96a6228bd1deec65f29cb6517a3c520ac657980a2f3990bdd8ca731145e7305632ad3c6228bce63d1463188a2487a3c51ee902e960a2f479cb193c62218dde73147db190e6228bd1e28f748234b0517a3ce6591463270a2f478a3197c9c288dde8f4192318c44d21bc520ac655aa4c4517a3c6d8cbe3114486f479cc518caf4e0dde8f147bb0d766228bd1e751463188a2167a3cb57cb23114486f478a4158ac331145e731482b195eab1bbd267324631889a437a3c92290263188a2f478a3dd706230145e8f14632f92a6228bd1e891b7bb195e377
  | 6, 2 => 0x51e28d25f188a2d47a246df2c631145e93418a318c45121bd1e7314489e4c4377a8d1deec359188a2f478a3dd8cc3578dde8f14632f9366228bd2289147cb18c45179cc85eec6311346ef4795bdd706230145c01478a3dcf26028b51e73145d988a24b79cc89eec6311449af478a43176b631145e93247bb197c6226bd1e811463188903f7a3ca5eec63116ca2f479cc518c6229121e7314632acc451243d1e73056329d3c517a3c5204c63114440f479cc518c8931111e8f145f2c8c451243d1e8514631889e437a3c518c9c4c988a2f479cc6deecb57945e8f14632f8c44f21bd1e28bb5b188a2437a3ce6290563230a2f479cc9df6b231145e8f398a3ed205828bd368f1481318c4517
  | 6, 3 => 0xa3ce58cb23113490f3d8a3dd8caf558dde891463271346228bce628c657aacc4487a3ce628c64e170a2f478a3193897288dde8f398fb18c451243d1e53127bb18c4517a3c518c622b94486f477bb19869e31145e8f147bbadd05828bd1e731463188903c7a3bdd8c5d2d9449ef478a4158cbe57145e8f3996bdd8c8a28bd1e72ff63188a24d7a3d1228f739988a2f479cc51bcc631129e8f398a3194e51243d1e73197bb19205178a3dd8cab31180a2f47a2451fec631145e731480319406228bd1e290263314c4517a3c518cbf3114438f4782af9646228935e9b479cc518caf243d1e731b82b195e517a24520ac655988a2f479cc518ca726921e8f397bb19446227bd1e892d8a31938517
  | 6, 4 => 0xa3c51eebb31180a2f47a24520abb31145e8f147bb257c6228bd1e290263188a25079cc51f2c657aac6ef479cc518ca231119e8f147b9ccc45d28bd1e28f761960a23779cc6deec655988a2e00a3c518c622880da8f147fb18c45d28bd1e7314839ccc4517a3c52050163188a2f47a24b58c5b2890de8f398a3dd64891bbd1e81146c988a2487a3c5204fc63188a2f478a41586b231145e8f1482b0cc45828bc520ac655988ba517a3ce65cf738188a2f479cbdd96af4f0dde8f147bb18f26028bd1e5b1463270ba517a3c51eec648180a2f479cc520ac65793de8f148139d8c6228bd1e28f7632dcc4517a3c51eec653980a2f479cc51766228921e28f76e2f9646228bd1e891482b194e517
  | 6, 5 => 0xa3d1228f763230a2f479cc518caf240dde8f1482aecc45d28b8028f1481318c42c6a3bddeac359188a2f478a3ed64622b145e8f2d63174b65121bd1e89147bb2d5e377a3ce628cb4e1446ef398a3dd8cab3113de73147bb7d766228bd1e730563210c4517a3ce65b14829e4a2f479cc6deec648145e8f398db2cc45121bd1e28f763194c0517a3c158ca94f188a2f47a24518c62240fdea3478a4098c6228bd22731465988a2437a3c51eec331154a2f479cc520aa739945e731482318c45126bce628c64aa50c4517a3c520ac6572a0a2f479cc5196af488dde8f1482b194e5d28bd1e72f7632bd3e377a3ce60ac657a786ef146327134622e945e8f408a318c44d243d1e290263188a2377
  | 6, 6 => 0xa44e628f73c9446ef479cc518ca231121e8f3963278c451243d2273147cb195e517a3c5204c659188a2f478a2f976622890dea5298a3dd8c6228bce628c63f9f8c4517a3c5204c631160a2f4794c518c622890de8f1463188ba481fbd1e8114632bcc4487a3cfa28f748160a2f478a4098c6228809c01479cc50f26224351e28f774b18c45179cbdd8cab4f1886ef218a4158cbe31145e8f448a4158caf1bb8028f297bb18b6516a3c518cc34e188a2e00a3c51eec344989801478a4098c5110351e73148431918517a3ce628d231160a2f479cc5218e031145e8f398a2c8fe6228bd1e732d63270b6517a3ce628622890c64f479cb18c451218cde8f398a41512621fbd1e73142c10c7e377
  | 6, 7 => 0xa3c51ee7339188a2f47924158cbe31135e8f1482af8f26228bd368f448a31938517a3ce65b0563288a2f47a2451b26228921e8f398a3dd187328bd1e890563278c451700451eec655980a2d479ccb624c64e145e8f147bb19185d28bd1e28f7519ccc4517a3c5218be5d988a2f479cb1964622790de8f3963188b84d21bd1e291181318c4517a3bdd7cb253988a2f478a3dd86b531145e8f147bac8c45728bd1e7314632b938517a3bdd8c602d9449af479cc6dee79288dde8f3982b194e5b28bd1e72f76f318c44f7a3c518c602c14486f479cc518c6228821e8f398a318c4480bbd1e731b7cb195e517a3ce6290575960a2f479ccb58c9c49945c01479cc5122791bb0028f398a358c4516
  | 6, 8 => 0xa3d064905631889ae008a4098c6228801a8f398a318f262243d468f3969318c4517a3ce628c64818890f489cc51eeaf3c8dde8f3d7bb195e9e1bbd1e731282b194e517a3ce628c65398890f47a2451eeb244989e8f39632bd3c62243d1e89147cb2cc4517a3ce628c64e1449ef47a24518c6226921e8f398db195e431bbd1e5b055f2c8c4517a3ce6287f311447ef478a3dd8c8c45945e8f2d7bb19865b28bd1e28d25f2c8c4517a3c51eeef61960a2f479ccb600c651145e9339924158c6226bd1e29056329d46517a44e628c65790c6ef478a3195ea931121e8f398a3ddd85828bd1e73147ba44f2377a3d1a73056329ca2f477bb193c6230145e8f398a240b05121bd1e730563288c44d7
  | 6, 9 => 0xa3cf628c64e1446ef47a24518caf31121e8f147bbacb05628bce65af763280b6517a3ce628d25f188a2f479cc51d6c631131e8f3d8db18c45121bd1e73237bb18c44f7a3ce628622892050f489ec518c622890de8f1463188ba4d243d1e29055dad8c4517a3c51eec648178a2f479ec518caf488dde8f398a3ad8c9c28bd1e72f9632bd3c377a54e628c63113c86f479cc158c9d31145e8f288a3dd8c6228bd2a85147bb18c4517a3ce65ac62d9448cf478a42986b231145e8f146c988ba51243d1e0ac64f188ba517a3ce628c6489e46ef147baf964ab31145e8f398a3598c6228bd1e290263188a23f7a3bdd86b2311449ae00a3c098c6228809a8f398dbdd5e791bbd1e28f73c9d4c4517
  | 6, 10 => 0xa3ce65ac62d94490f478a3192a622e945e732d8a319389a28bce628d268318c4517a3ce628f739988a2f478a3195e622e921e8f447bb194e5b28bce62905559e4c4517a3d1228f775960a2f479cc50f262218dde8f147baed6e6228bd1e731439988a2437a3c520cc635988a2f47a2451f2c6578dde8f1463270c46028bd1e891463270a2377a3c51eeb230160a2f398a3dd76ab31145e7314853718c6228bd1e731463258c45179cc8628c64e188a2f47a246d8c622890de8f147db0cc45828bd368f398a414f2517a3ce628c63f9446ef479cc5198c631145e93418a4158c6228bd1e72c64a988a24d7a3c51eec64f180a2f47a24518c9531145e8f398a3ddc0621ebd1e29053c9d0c4517
  | 6, 11 => 0xa3c518c9c2e9446ef479cc51f689310fde8f39924158ca726bd2689247bb18c44d70051deec64f180a2d47a24b60ac62d945e8f14631fcf86228b8028f397bb18c42e6a64ae28f763188a2f479cc15bcc631135e83217bb18c45126bd1e36c631174a2437a3c518c613014486f478a319866228921e731463269266228bd1e8914631889e437a3c91eec63117c9af479cbed8c8431145e8f398a429d65828bd1e28f761a24c4587a3ce628c64498890f479cc51eebb48145e8f1481318c46128bd1e73247b9ccc44d7a451236f763188a2f479cbdd8caf2d93de8f3992319386226bd1e73144e1e4c4517a3ce58c622d93490f479cc51eec657905e8f147bb18c66228bd1e290263188a24d7
  | 6, 12 => 0xa3cfa28f763230a2f478a3dddcc631145e8f1463300c4512438028f397fb18c44d6a3ce624c63113490f479cbdd4e732d945e8f2d852f9646228bc520ac65f2acc45170051e73146329c90d4796c518cbe4e145e8ef76329cba5b28bd1e28f730160a23f7a3c51eeeb2e960a2f478a3dd7cb2578dde8f398a3195c51243c8628f76330cc4517a3ce649056329ca2f478a31586622890de8f398a3f98c6228bd1e731d7bb1918517a3d125b006316ca2f479cc51f0b331145e8f398a3dd925828bd1e72c64f244c4377a3d1228c64d988a2f479f4518c62240fde8f398a318f66228bd3a8f1481318c4517a3d12290563224c4f398a3fdfac631145e8f398db19386228bd1e8d39631889a487
  | 6, 13 => 0x53256f763188a2d499cc520ac653945e8f398a319185121bd1e5af761ac8c4517a3c517cb23114494f478a31936622e945e8f398a32d5e431bbd1e2905632f94e5179cc6deec657aac6ef479cc520a79288dde28c65f271346228bd1e2902632c0c4517a4c51eec63117ca2f49923dd8c622e935e8f398a319386227bd1e48f76330cc44d7a3c51eec33c988a2f479cc51ee5828905e8f147bb195c6028bd1e731463188a2497a3cd1eec359188a2f499cc51ee7331145e8f14813195e6228bd1e73147831938517a3d122905632b8a2f479cc51f6eb2c145e8f1463188ba4f21bd1e28f75f1ccc4517a3ce65af73c96ca2f479ccb58c952d945e8f14631fcc45628bd1e28ff632f8c4517
  | 6, 14 => 0xa3af964622893486f478a4318cb631145ea1478a4098c6228bd1e28c63016ca2437a3c51eeef6315ca2f479cc51b2622891de97478a4098c6228bd1e73208a364c45179ccbe28c64e188a2f478a4098c622d945e8f3991c158c6226bd1e72d263188a24d7a3ce628c64f18890f478a4158cae2e945e99147bb195e6028bd1e732063188a2457a3d0629056329ca2f478a4157cbb31145e8f448a3dd8c620cbd1e73147baed5e377a3ca6290563188a2f479cc51ee8c3c945e8f448a3498c6228bd1e28c64c988c0517a3d1228c63f988a2f4796b197c5b2890de8f397bac90a6228bd1e52f7632c8c4517a3c6deec661988a2f479cbdd8ca72e145e8f418a3dce66228bd1e290263188a2007
  | 6, 15 => 0xa3c518c623014490f478a4098c62288b1e73218a318c451243d1e291281318c4517a3ce60a9e3c988a2f479cc518c9c1f8dde8f2b7bb195e6028bd1e73146b2ecc4517a3ce65b0559160a2f478a3498c622e945e8f1481318c45101bd1e68f7632c4c4517a3c518c7f31174a2f479cbdd8c9f31145c01479cc50f2431bb51e2905549e4c4517a3bdd8ca75196ca2f479ccb58c9531145e8f398a415205828bd1e73146c9889a487a3ce5eebb4f188a2f479f465eec631145e8f2d8a319389728bd1e7b1465988a2437a3ce65b0563278a2f3990bdd8c6228875e8f1481b195e6028b8028f1463270c0516a3ce58c622d93c86f479cc518c6221905e8f398a4155e791bbd1e290a6f2f8c4517
  | 6, 16 => 0xa3d12290c5d988a2f479f451ee89310fde91448a3dd966228bd1e73146cabcc4487a3ce628c65390c6ef398a319346228921e8f398a188b0481fbd1e7b147b9e4a23770051e28f763224c0d479cc918c6226921e8f398a1e4c451243c8628f763188c0517a3caa28f763188a2f479cc521eeb2c145e8f3990318c44d243ce6430563188a24d7a3d1228bb3114486f4796c5204c631145e7314632ad386228bd1e73146bb18c45170051e29023114412c00a3ce636c64e145a89218a4158c6228bd1e28be59270c45170051e72c64f18890d478a30d64622890de8f3989318c44f21bd1e28c331160a2437a3ce628f73c90c6ee00a3ce5eec628889a28c64e2692e6228bd1e73147bbacf2517
  | 6, 17 => 0xa3c5176622e94486f478a3197c6226921e8f398a3cd8c6228bd1e73247bb194e377a3d1228f73114464f218a4158c622e945e8f447bb18c45119bd1e7b14632bc863770051e7314632709ed479cc51f279288dde8f247bb18c46026bd1e28f73c988c0517a3ce65b14632bc90f478a3dd8ca72f945e8ef75f2c8c45127bd1e28fa63188b0517a3ce636c63114490f478a3dd6662288a9e8f398a3dd185828bd1e73146329d38517a3d124905631889af47a24520a7931145e8f05632f93c6228bd1e6b1481318c4517a3c518c622b14488f47a246deecb31145e8f3998319266228bd1e7314631e486377a3ce60ada63188a2f479c45204c631145e8f398a31920431bbd1e73145e270c4517
  | 6, 18 => 0x28f398a414e66228bd1e7314632709a3779cc51e8c64d188a2f478a43176622e945e28f76330d566228bd1e4af76330cc4517a3d1228fb63224c4f479cc51769c31145e8f398a3195a62243d1e7b147babcf2377a3c5204c63114412f499cc518c6226921e8f398a2bcf262243d1e4ef759188ac517a3c51ee902c158a2f47a246e0ac631145e8f398a319386d28bd2272f7632bd3c3779ccb5eec65596ca2f479cc51ee7a288dde8f3996b19649c28bd3228c631180a2437
  | 7, 0 => 0xa3ce628f763188a2148004e65af76316ca200700522731b7bb18c4517a3ce628c648188a2438a3d1228f765988a23780051e56f763188c0517004e60ac63114404007a3ce628c653988a2438a54e628f763188a24f8a3ce628f75d988a23d8a3d1228c631184a2438a3ce65b147bb1920518a3ce628c631144a0488a3ce648f763314c44d8a3ce628f7629e4c4518a3d1228c6311449a4380051e72f76329cb65170051e73147bbacb05170051e73147b988a23a70051e791463144862070051e72c64f244c4517a3ce6290575b18c45180051e89147bb18582070051e73147cb195e377a3ce6290a59188b0518004e628c655988a2047a3ce5eec655a78c45180051e290363188c05170051e89147bb195e3770051e731463270a2377a3c51eec662988c0518a3cfa28f763240c4518
  | 7, 1 => 0xa3ce628fb59188b0518a3ce628f763240a2358a3ce628f76eb18c4518a3d1228f731160a23f80051e89147c318c42c7a3ce628c636988a24380052673247bb18c44d70051deec661988a2027a3ce636f763314c4518a3ce628f7481e4c45180051e732d82b18b6517a3d12290563188a2508a3ce65ac659188a2438a3ce628f7632e8c4518a3ce648f76329cc44d800451eec661988a2007a3d125af763188b6518a3cee28f763188a21a80051e72f763288c44d70051e72622890c12027a3ce628f73c988a2148a3c51eeef6330cc4518a3ce628c63114490378a3ce628c655a44c4518a3ce65af76f318c4518a3ce65af76316ca23f80051e7314631889e437004e628622890c12007a3ce628f75d988a22c8a3ce628f776318c45180051e88f763278c4517a3ce628c63c988a2438
  | 7, 2 => 0xa3ce628c64e188c2518a3c51eec63117ca24d80051e731482b195c517a3ce628f763230a23f80051e88f76318858027a3ce62905632d4c4518a3ce648f763188a04d8a3ce628f73c988a2508a3ce628f739988a24d8a3d1228f7632b8c4518a3c51eec661ac4c4518a3ce6290563188a4518a3ce628c64e188a24d80051228f76318858007a3ce628c632988a2438a3ce628f776b18c45180051e731463188902c70051e83247bb18c44d7a3ce628f759988a22c80051e73145d988a2047a3ce628c63113486378a3ce6290563188a22f80051e73147bb19123770051e7b147cb18c45170051e29056330cc45179cc8628f763188a2378a3d12290563188a23780051e732d80318b65170051e73146326cc45170051e89143114412047a3ce648f76329cc4518a3c51eec631180a2508
  | 7, 3 => 0xa3ce6290563188a23c8a3ce628f763188a2058a3d1228f763188a24f8004e643147bb18a22070051e731463188a21270051e891482b18a2207a3ce636c63114486378a3ce628f7631b0c4518a4ce628f76329cc4518a3ce6290563188a2318a3ce636f763188a2508a3ce628c659188a24880051e28f763188c02c7a44e628c63114486378a3ce628c631160a2488a3ce628c63114490028a3ce629056329ca24d8a4d1228f763188a24d80051e88f76314440027a3ce629127bb195e378004e643147bb18c42c70051228f763144400070051e891482b18c42c7a3ce648f7631889a378a3ce628f73c988a23780051e72f763274c4517a3ce628f763228c45180051e73146314490207a3ce6290563188a21d8000028f1481318c4516a3d125b127bb18c4518a3ce6290563188a20d8
  | 7, 4 => 0xa3ce6290578318c4518a3cf228f763188a21a8a3ce628c657a70c4518a3ce628f763b18c45180051e891463270c45170051e7314630b040047a3ce6591463188a24380051e7314632bc6e047a3ce58c622d9449a438a3c51eec659188c0518a3d1228f763160a2378a3c51eec631180a2028a3ce60ac659188a24d80052683147bb18c4517a3d1228c63116ca24389cc520ac657aacc45180051e73147b9e4c42c70051e731469318c4517a3ce628c65798886378a3ce65b237bb18c4518a3d0628f76329cc4518a3d122905632c8c45189cc8628f763188b05180051e7314631fcc4517a3d12290563188b0518a3d12290563188a2028a3ce65b147bb195e3780051e73147b8b0400970051e28f763180a22070051e73147babc6e097a3ce628fb31160a23f80051e73187bb18c4297
  | 7, 5 => 0x51e72c631144900270051e73147c188580970051e72c64f188a2047a3cfa28c631144863f8a3ce632f763188a23f8a3ce628f744988b03f89cc51eedc632c8c4518a3ce637147bb2cc4518004e628f7559e4c4517004e628c63114490007a3ce628c631144862480051e28f763188ae517a3ce628f7591e4c45180051e73247bb18c42f7a3d1228f763188aa518a3ce648f763188b04d8a3ce628f73c988b0518a3ce628f73c988a2028a3ce628f748188b05180051e731b7bb18c42c7a3ce65af763278c4518a3ce628f763188a2138a3c51eec661988c25180051e72f74f188a2097a3d1228f775b18c4518a3ce5eec642188b0518a3ce628f763188a04f80051e73247bb189a2070051e73147b9e4a2207a3c51eec661988a24d8004e628c655988a2437a3ce628f7579e4c4378
  | 7, 6 => 0x51e72f7310b012027a3ce628f775ac8b05180051deec631180a20270051e89143114486097004e628f7310b01200700451eec631180a2007a3ce65af7632bcb65180051e892d7bb18b65179cc8628f763188a23f8a3ce628f764b18c4518a3c51eec661b08c4518a3d12290563188a23f8a3ce628c64e188b65180051e72f76f318c44d70051e890563188a2027a3ce628f763188a2408a3ce628c631144381a800512290563188a2007a3ce628f73c9d8c4518a3ce624c6311449a438a3ce628f763188a6518a3ce628f765abca2378a3d12291263188a24380051e79147bb1858207a3ce65af759188b051800511eec631144040079cc51eec655988a22080051e731b7bb18a2207a3ce628c631144903f8a3ce628f7631dcc4518a3ce6290a75b18c4518a3ce65af763188a2298
  | 7, 7 => 0x51e7314862ecc4517a3ce6290573318c45180052273147bb2cc45170051e72f73c988a20270051e7314630b0401c7a3ce628c64e24cc4518a3ce628f763188a2388004e648f7631889a007004e628f73c988a20070051e73147bb186e0e70051e73147b988a20b70051e72f72888012027a3c51eec65f988a22080051e72c6310b0080270051e811463188a2487004e628f728880120070051e73148298858097004e628c6310b008007a3ce62905632bca23780051e290563188c0517a3d1228f763188a22f80051e73145d988a2437a3c51eec661abcc4518a3d1228f963188a2378a3ce65d147b9e4c4518a3cea28f763188a2178004e6431482b18c4517a3ce628c631144863480051e89147bb1912627a3d125b1463188a2438a3ce628f764318c4518a3c51eec631180a23f8
  | 7, 8 => 0xa3d1228f763188a23180051e73147b988a23270051e72f763188a2337a3ce636f763188a23f8a3ce6290563188a2178a3ce628c631144861a80051e73147b9e4a2377004e636f763188a2007004e62b147bb18a2207a3ce6290563288c4518a3ce628c64f188a2438a3ce628c64e188a22c8a3c51eec661988ae518a3d1228f763188a23580051e732482b18c44d70051e7314829e4c4517a3ce6291263270c4518a3ce628f75d988a22080051e72c62888008027a3ce5eec65a988a24d8a3d1228f763188a21d8a3ce5eec63116ca24f8a3d1228f763188a20d8a3ce628c631170a24380051e731b7bb2cc4517a3ce628f763188a24180051e73148294440097004e628c62888008007a3d1228f7632d4c4518a3ce648f7631889a3f8a3ce628f73c988a23f89cc51eec6559e4c4518
  | 7, 9 => 0x51e791482b18a22070051e73146310c582070051e73237bb18c44d7a3ce628f763188a21b8a3ce628f763188a20b80051e7314632bc86377a3d1228f763188a2368a3d11eec659188a24d8a3ce62906631b4c4518a3ce624f763188a24f80051e53147bb18c4517a3ce628f759224c4518a3ce628f8631b4c45180051e28f763188a2217a3ce628c631184a2488a3ce628c65d988a2438a3ce628c64e1bcc45189cc51eec655988a23780051e78f76314440027a3d1228f763188a23c8a3ce628c6311449a488004f228f76314440007a3ce628b231160a2438a3ce628f762aecc45180051e731b82b18c4517a3ce628f74f1e4c4518a3ce65b1463270c45180051e73167bb18a21d70051e73144e188a2097a3c51eec661988b6518a3ce6290063288c4518a3ce637147bb195e378
  | 7, 10 => 0xa3ce628f763188a2428a3ce628f7631e4a23780051e73053114412027004e58c622881004007a3ce628c63f988b0518004e628f7632acc42c7a3ce628f763240a2378a3ce628cb3114486378a3ce628f775b195e518004e629053114412007a3ce628f76329ca2378a3c5224f76330cc4518a3cf228f763188a21f8a3ce62905631e4c4518a3ce6290563240c45180051e73147babcf2377a3c51eec631180a24d8a3ce65af76316ca22c8a3cfa28f731160a23f8a3ce628c63116ca2468a3ce629056329cc4518a3ce60ac657a78c4518a3d12290563188c2518004e5ee622882404007a3d12290a632c8c4518a3ce628f763188a2278a3d1228f778318c4518a3ce6290c632ecc4518a3ce628f75dae4c4518a3d12290563188a24d80051e28f763180b0517a3ce5eec65929cc4518
  | 7, 11 => 0xa3ce628f763188b2518a3cf628f7632bca2378a3ce648f763188c24d8a3ce628f73c988c2518a3ce628622c144863f8a3ce628c657988a24880051e72f74f1e4c45170051e732d6316ca2047a3cb628f76330cc45180051e891463188a2487a3ce631147c318c4518a3d1228c631144401c8004e628f7632aca22079cc51eec650188b6518a3ce628f73c988a24d89cc51eec657aacc43780051e731b7bb195e377a3ce628f75d988a2508a3ce65ac63116ca2438a3ce62905631b4c45180051e72c628880380270052273147bb195e377a3ce628f763188a2328a3ce65b05632c8c4518a3cf637147bb18c4518a3ce628d2632c8c4518004e628c62888038007a3cd228f76330cc45180051e732d7b96ca20970051e72c64f188a2437a3c51eec661988a22c80051e73147ba40b0517
  | 7, 12 => 0xa3ce628f763188a2188a3ce5eec662a78c4518a3ce65b1263188a24380051e7314489e4c4517a3c51eec660988a24d80051e89147b98858097a3ce628f9632bca2378a3ce628f7632bcf23780051e72c63110c58027a3c51eec657988c0518a3ce628c657188a2438004e642f763188a24d7004e628c63110c58007a3ce628f7559e4c4518004e5eec632188a2027a3ce628f763188a22d80051243147bb18c4517a3d122905632bcc4518a3ce628c6311443e1c8a3ce6290f75b18c4518a3ce6290563194c4518a3ce637147cb18c4518a3ce628f763214c45180051e28c661988a2047a3d1228fb63188b05189cc51eec6592acc45189cc51eec655988b0518a3ce5eec64f188a2208a3d1228f763188a22389cc51eec655988a2028a3ce628f75d988a2378a3ce628f7633155e378
  | 7, 13 => 0xa3ce65b1482b18b0518a3d0628c6311449a438a3ce628f76323cc4518a3d1228f763188a2178a3ce629056f318c45180051e89146314440047a3ce628c6311449e438a3ce628f7631b4b0518a3ce628f7632bca0378a3ce5eec64f1e4c4518a3c51eec631178a23f80051e73147baeca22070051e72f763188a2117a3ce5eec653a78c45180051e89247bb18c44d70051e89147b9e4c4517a3d1228f763224c4588a3d1228c631144862080051e7b1b7bb18c4517a3ce6491463270c4518a3ce628c63116ca24880051e89147b94440097a4ce628c6311449a4380051e72c62890c400270051e891463188580470051e72f76d318c4517a3ce628f763230c4518005227b147bb18c4517a3ce628f759188a2268004e628c62890c400070051e73147baecc42c70051e28f7632fca2207
  | 7, 14 => 0xa3ce628f763298c4518a3ce628eb63188a24380051e73147b9ccc4517a3d0648f763188a24d8a3ce628c6489e4c45180051e73147fb18c4517a3ce6291263188a2488a3ce5eec64f188a2508a3ce62f147bb18c45180051e73147bb195e347004e62905632acc45170051e732d8a31938517a3d12290063188b6518a3d1228c662988a2438a3ce6290563224c4518a3ce628c62c144863780051e731b7cb18c4517a3ce636f7632bcc45180051e891b7bb18c4517a3ce628c64e188a2488a3ce6591482b18c4518a4ce648f763188a24d8a3ce60ac63116ca24d8a3cf228f763188a21d80052273147cb18c45179cc51eec655988a23f80051e73147baccc42c7004e5eec655988a2027a3ce628f75d988b0518a3d12290563188b6518a3ce628f763188a21e8a3ce639147bb18c4518
  | 7, 15 => 0x51e28f763184c05170051e88f73114412027a3cf628c63114486378a3c5224f763188c0518a3ce628f7632bcc44f80051e28f763188a20a7a3d12290563188a22c8a3ce628c6311443a1c80051228f73114412007004e58c622890c04007a3ce6250563188a24d8a3ce628f763220c4518a3ce65b1463188a24880051e731482b194e517a3c9228f76330cc4518a3d1228f7631e4c45180051e73143114490097a3d12291282b18c4518a3d1228f763240c4518004e628c64e268c4517a3ce628f7631a4c4518a3ce628f7631b8c4518a3ce628c64e188a2208a3d1228f76329cc45189cc51eec655a78c4518a3ce628c631154a2438a3cfa290563188a23f8a3ce5eec64f188a2378a3ce628f73c988b6518a3ce628c64a988b6518a3ce628f7631c4c4518a3ce628c631144902c8
  | 7, 16 => 0xa3ce628f76319cc4518a3ce629127b9e4c4518a3cb628f763188c0518a3ce65b0a632c8c45180051e731482aecc45170051e791463188a21c70051e28f731180a20970051e891463144401c70051e28f762b0cc4517004e628f7632bd56377a3ce628f7632c95e3780051e88c631144080270051e72f763278c42c7a3ce628c662a70c4518a3ce628f765318c45180051e732d6316ca2437a3d125b1482b18c4518a3d1228c631144a0438004e643147b988a2097a3ce628f7632bc6e028a3ce628f763188a23d80051e891482988a20979cc51eec643988b0518a3ce628f75d988a23f80051228c63114408007a3ce628f763188a2078a3d0a28f763188a24f8a3d1228f7631b4c4518004e628f75d988a2007a3d125af7632c8c4518a3c51eec631180a22c8a3ce628c631160a2448
  | 7, 17 => 0xa3cfa28f763188a23c8a3ce628c631144860d8a3ce628f775318c4518a3ce628f763188a2108a3ce628c631144904580051e731463188903f7a3ce628c65a988a2438004e5eec655a78c45170051e73147c31858207a3ce65b147b9e4c45180051e73247b9889a097a3ce5eec64f188b05189cc51eec655988a24d8a3cfa28f763188a2318a3ce65af763288b65180051e7314310b012047a3ce628f7539ccc4518a3ce64ef759188b05180051e28c631180a2047a3d1228f763194c4518a3ce63af763188a23c8a3cfa3b147bb18c4518a3ce628f7631ccc4518a3ce628f763188a21980051e72f763278a2207a3ce628c631144862f8a3ce5eec657a78c4378a3ce6471482b18c4518004e6431463188a20470051e28c661988a2437a3cfa28f763188a2358a3d1228c63114486378
  | 7, 18 => 0xa3ce6290559188b0518a3ce628c63114490308004e628f7632bc6e007a3ce628f75d988a20b8a3ce628c63114486318a3c51eec661988a20a8a3ce64d147bb18c4518a3ce628c64e188a25080051e731b7b988a20970051e73147bb1918517a3ce6290563188a2298a3d1236f763188a2378a3ce65af763314b6518a3ce628f7631e0c4518a3ce628c657a44c4378a3ce635147bb18c4518a451228f763188a23780051e7324631889a0470051e73143c988a20470051e891463188862c70051e73147bb2d5e377a3ce628c63114486358a3ce6290563188a21a8a3ce628c659188a24a8a3ce6290563278c4518a3ce6290563188a22680051e731428880120470051e28f7632bcc0517a3ce628f763198c4518a3c51eec661988a2208a3ce628c631144861d8a3ce636f763188a22c8
  | 7, 19 => 0xa3ce628f775988b0518a3ce628c63114486368a3ce58cb2311449a438a3ce628f763188a2158a3cf228c63114486208a3d1259147bb18c4518a3d11eec63116ca24d8a3ce628f7702ecc4518a3d1228c659188a24380051e731482b1858207a3ce628f763188a24e80051e731463188a2307a3d1228c631160a24380051e731482b195e3770051e79147b94440097a3d1228c63114486028a3ce628c6311442e168a3ce628f7632d0c4518a3ce628c631144863c80051e731b63188a2047a3d1228f7632bcc4378a3ce628c64e188a2378a3ce628f759160a2378a3ce62905632ecc4518004e628c655a44c4517a3ce648f763188a21d80051e72f7630b040027a3ce628f7632bc7e3780051e891463144862070051e72f7632bc6e027004e628f7630b0400070051e72f763188a2397
  | 7, 20 => 0xa3ce628f7631a8c45180051e72622882408027a3d12491482b18c4518a3ce628f771318c4518004e6286228824080070051e72f86318858027a3ce65af76316ca25080051e73146c988a24870051e730563278c45170051e731463270c42c7004e628f86318858007a3d1228f763188a2248a3ce65af763288c4518a3ce628f763188a20180051e7b147bb2cc4517a3ce628f7632bd3c378a3ce6611463270c4518a3ce628f75d988c2518a3ce5eec64f188a23f8a3ce6290563188a20e8a3ce628c63114490478a3ce6491463188a2488a3ce628f063188a2438a3cf228f763188a21780051e79146314440047004e5eec64f188a20070051228f7632acc4517a3ce6411463188a24880051e28f763180b6517a3ce5eec653988b6518a3ce628f748160a23f8a3ce6290a6f318c4518
  | 7, 21 => 0xa3ce628f75dabcc45180051e89147baecc4517004e629056318858007a3ce65b1482b195e518a3d1228f763188a2348a3d1228c631144863f80051e28f761ac8c45170051e88c63114486027a3ce628c631144862380051e28f761988b0517a3ce628c631144381789cc51eec655988b6518004e5eec6310b004007a3ce628c659270c4518a3c51eec661988a23780051228c63114486007a3ce628c64e188b0518a3ce628c64e188a2028a3ce628f72c1447e3780051e73147cb2cc4517a3ce624f76329cc4518a3ce628c631144903b80051e7314631889a487a3ce628c64e188a2128a3ce64f147db18c4518a3c9228f763188c0518a3ce6290531160a23f8a3d1224f763188a24d8a3c51eec661988a25080051e731463270a22070051e73142888038097a3ce6490563188a24d8
  | 7, 22 => 0xa3cae28f763188c0518a3d12290563188a2208a3ce5eec659188a24f8a3ce5eec631170a24d8a3ce628f7631a0c4518a3ce62905632b4c45180051e791463144401c7a3ce628f763284c4518a3d1228f763188b85180051e28f76330cc42c7a4ce6290563188a24d80051e73056314440027a3ce628f73c9c0c4518a3ce62905579e4c4518a3cfa28f763188a23e8004e6290563144400070051e72f7632bd3c377a3ce628c64f244c45180051e73143110c580970051e28c631180a2437a3ce628f7632b8a2378a3ce628f75a988b0518a3ce628c64e268c4518a3ce628f7632bc9a378a3ce65b1282b18c45180051e732d7bb18b62c7a3ce628c63114490208004e5eec628880040070051e73056318858027004e6431463188a2437a3ce628fb63224c4518a3ce62905632b8c4518
  | 7, 23 => 0xa3ce636f7632bca23780051e732d7bb18a2237a3ce628c64e188a23f80051e73147ba24c43f7a3c51eec661988a20280051e72c64e188a20270051e7314632bd223770053228f763188c0517a3ce628c63114486178a44e628f7632bca2378a3ce628f731160a23c8a3ce5eec64f188c2518004e628c64e188a20070051e731463254c4517a3ce628f763188a20c80051e7b147bb195e377a3d06290563188a24d80051e7314632bcc4487a3ce628f7632bd56378a3d1228f763188a21a80051e28f76330ca2207a3ce628c63110c7e3780051e7324631889a4370051e73143c988a2437a3ce6290563188a24f80051e73147b988a21470051e72f763210c4517a3d1228f763278c4518a3ce628c662988a2488a44e637147bb18c45180051e73142890c400979cc8628f763188a2208
  | 7, 24 => 0xa3ce648f7631889a208a3ce628f763188a2068a3ce628f73c988a2208a3d1228f7632ecc4518a3ce628f775aecc45180051e731b63188a2437a3ce5eeb231160a24d89ccb628f7632acc4518a3ce628f763188a20f8a3d12290563314c4518004e628f755988a2097a3d1228f759188b0518
  | 8, 0 => 0xa3ce637147bb18c4511bc80001479cbdcc45104809c013996c51eec63114401000a3ce6290563188a22c80000273147b988a2090038028f398a3dd8c793114628f3992451eec6311446f200a3ce6291282b18c45180051e73147bb19206228c51e73147bb195e6230946401479cc51eec653988a3000a3ce5eec657a78c45180051e89147bb18c46128c51e73147bb18c4511f8b2401479cbdd8c62288b0051479cc51eec662988a2209a3ce628f7632bcc45126c8028f448a3dd8c6228936001398a3dd8c62288b0011479cc5224f763188a23f90051e73127bb18c45101451e73248a3dd8c622894240000a3cf228f76314440f479cc51eec631144401790051e731480318c45b28c0028f398a3198a622890e00000a3ce636f763188a2e00a3ce628c659188a20480051e731463188b0510240028f398a3e18c62288b2001479cc518c622881005000a3ce628f763144401d8
  | 8, 1 => 0x51e73147bb798c6228c51e73147bb18c451268b268f398a3dd8cc5311446f2000051e731463144862070051e731b7bb18c4511bc00291398a3dd8c62288de00000a3ce628c63110c58f479cc51eec6311447e3c9a3ce649147bb18c45828cd1e73147bb18c4511f8c6401479cc9228f76314441000a3d1228f7632bcc4518a3ce63b147bb18c4511fcd1e73147bb18c45128082401479cc51eec632988a31479cc51eec6311447e3590051e731463188a2431bc0028f3992451eec6310b2001479cc51eec631150a30000051e731463144401c70051e7314632bd226228c0028f397bb18c4522880a001479cc518c62288fc090000051e72c631144080270051e732d8a4158c6228c0028f398a318c4512810e00000a3ce629053114412e00004e628c63114408007a3ce628f7632bd566228c8028f398a3dd8c6d31146001479ccb5eec659188a31479ccb628f763188a23f9
  | 8, 2 => 0x51e89147bb18c4511640028f39893dd8c622893628f398a3dd8c62289406f3479cc5224f7632bcc45190051e8914893dd8c6228c0028f398a3dd8cc528882001479cc92290563188a3000a3cfa28f763188a23f80051e73147bb18c45112451e73248a3dd8c62288fe68f398a3dd8cb23114441200a3ce628c631184a2048a3ce628f763188a2200148028f398a3dd8cc5310b20013992451eec63114401000a3ce628c6311449a0480051e73147bb18a2200bc51e732d8a3dd8c6230946400009cc51eec655988a2e00a3ce628f731184a20980051e73147bb19126228c0028f3996451eec631146001479cc51ee622893413000a3ce5eec63116ca24d80051e7314632c8c45121c0028f398a318c4582890e28f398a3dd8caf3116ca3200a3ce628c631144860280051e89147bb18c45b28c0028f398a3dd8c621608228f398a3dd8c623094459200a3ce628f7632bcc4378
  | 8, 3 => 0xa3ce628f7632c8c4512848028f398a3dd8c511b882001479cc51eec6311444b1479cc51eec631160a2509a3ce628f763188a2500148028f398a3dd8c9e31146001479cc51eec6311444d000a3ce6290563188a2208a3ce628f763188b6511648028f398a3dd8c512808228f398a3dd8c62288fc7d200a3ce628f763188b85180051e73147bb18a8511040028f398a3dd8c621b8b228f398a3dd8c62288fc41200a3ce5eec63114440028004e628f763188a2200040028f3991c51eec631146001479cc518caf3114409000a3ce628f763188a02c8000028f448a318c45102380001479cc51eebb31145c01479cc51eec631144691479ccb628f7632bcc45190051e73147bb18da621640028f4496c51eec631146001479cc518c622890c7f000a3ce628f757988a2098000028f448a3dcc45104b80001479cb18c45121809c00009cc518c622890c00f479cc51eec662988a2029
  | 8, 4 => 0x51e72f763188a25001400001479cbdd8c9e31145e8f398a3ddbcc659188a3200a3ce628f763144400280051e73147bb2cc4511bc51e732d8a3dd8c62288b2401479cc518c623094487000a3ce628f731144580980051e73147bb18c45107451e73278a3dd8c622c146401479cc518c622893487000a3ce628f7632c8c42c80051e73147bb18c4581640028f398a449ee6228826001479cc51eec6310b0050000051e73147bb1858207000028f398a3dd8caf1bbd1e73147bb192062288fe68f398a449eec63114459200a3ce628f7632ecc45180051e731463188b65102451e73147bb18c4511006a68f3992451eec631184a3200a3ce6290563314c45180051e73147bac8c45828c51e73147bb196462288de401479cc51eec631144531479cc51eec6311446e0290051e73188a3dd8c621640028f397bb198a622880a001479cc51ee622d94413000a3ce628f763188a21a8
  | 8, 5 => 0xa3ce628f76329cc45126c8028f3996c49eec631146001479cc51eec6310fc590000051e72f763188580270051e7314632bcc45121c0000147a24518c622890dc01479cc51eec657188a3000004e628f76318858007a3ce628f763314c45126c8028f398b451eec628882001479cc520ac6311446f000a3ce65b1463188a2048000028f398a188a2090238028f398a3dcc458288fe00000a3ce628f86318858f479cc51eec6311447e3790051e73247bb18c45126c51e73147bb1912622c146401479cbdd8c653114405000a3ce5eec6311446e0280051e731482b18c45128451e73147bb18c4582880a68f398a3dd8c622893441200a3d1249147bb18c45180051e732d8a3dcc45104c00273147bb18c4511b802001479ccb5eec63116ca3000a3ce628c631144580480051e73147bb19645110451e73147bb18c451280fe401479cc51eec62c14441000a3ce6291263188a2048
  | 8, 6 => 0xa3ce628f763188a24d1bc80001479cc518c9c31145c01479cc51eec628880351479cc51eec662abcc45190051e89147bb198a6228c0028f398a3dd8c58288de001479cc51eec6310b0531479cc51eec631144a04d90051e731463188b65121c0028f398a4158cb231146001479cc520ac631160a3000a3ce6290563188a20280051e73147bb18c42c12c0028f418a3dd8c6228936001479cc51eec6310b04d000a3ce628f763188a24f80051e72f7632c8c4510140028f397bb18c4582880a28f398a3dd8c62288fc052000051e731482b18a2207004e628f7632c8c45100400273147bb18c4582880228f398a3dd8caf3114441200a3d1228f763188a2208004e628f763188a2020040028f398a3dd8cad31146001479cc51eec6288fc41000a4ce628f763188a24d8000028f397bb18a2200138028f398a3dd5e7931146000009cc51eec62888000e000051e731482b18c42c7
  | 8, 7 => 0xa3ce628f763188a22c10480001478a3dd8cc331145c01479cc51f2c6311446f1479cc51eec657988a23790051e89147bb18c4511bc0028f398a3dd8c612888228f398a449eec63114441200a3ce65b1463188a2438000028f398a188a24304b8028f398a3dd8c512688228f398a3dd8caf31144a12000051e732d7bb18b65170051e89147bb18c4512840028f398a4158c62288fe00000a3ce60ac63114404e00a3ce628f763188c22c800002731482b18c451003d1e73147bb198a622d946401479cc518c622890c59000a3ce628f7631889a2c80051e72f763188a23f0140028f39924518c6228812001479ec51eec6311446f000a3ce6291263188a2438004e628f763188a23f00400001397bb18c45101001e8f398a3dd8caf3c988a3200a3ce649147b988a20980051e73147bb18c45528c51e73147bb1944622d946401479cc51eeeb63188a31479cc51eec631144401f9
  | 8, 8 => 0x51e72f763188a24d01451e73147bb1964af3114640147a2451eec659188a31479cc51eec657988b05190051e89147bb18c45828c00273147bb18c4512680228f398a3dd8caf3114405200a3d1228f763188a20280051e731463314c4510240028f398a3dd8c62288f2001479cc51eec657944410000051e89147bb18a2207a3ce65b147bb198a6228c8028f398a3dd8c62288c628f398a3dd8c62288803b3479cc51eec63116ca25090051e73147bb195e621640000147a2451eec6310b1c01479cc518c622888009000a3ce628f763188a2358a3ce628f763314c4511648028f398a3dd8c6228876001479cc51eec6310b057000a3ce628f763188a20d80051e73147bb196a6228c51e732d8a3dd8c6228882401479cc51eec631148a3000a3ce628f73114440098a3ce628f7632c8c46128cd1e73147bb18c4612880a401479cc51eec6311445f1479cc51eec631160a24d9
  | 8, 9 => 0x28f447bb18c4510138028f398a3dd8c622888e28f398a3ddd6c659188a33479cc6228f763188a22c9004e628f7632bcc45100400001448a3dd8c6228801c0000a3ce628c63114490e00a3ce628c631144a0048a3ce65b147bb18c4511bc8028f398a3dcc4511b826001479cc518c622888039000a3ce6491463188a2438a3ce65b147bb18c4512848028f398a3dcc45128026001479cc51eec62d944411479cc51eec6311446e2c9a3ce629127bb18c4511bc8028f398a3dd8c511007e28f398a3dd8c622894059200a3ce6290563188c25180051e73147bb18c45b1640028f398a4298cb231146001479cc51eef063188a3000a3ce6290563188a24d8a3ce628f763188c2511fc8028f397bb18c4612880a28f398a3dd8c6d3114459200a3ce628f763188a23680051e72f7632c8c45126c0028f3c8a3dd8c622888228f398a3dd8c62289347f2009cc51eec657aacc4518
  | 8, 10 => 0x51e72f763188b65101400001479cc91eec631135c0000a3ce628f73c988a2e00a3ce628c63114486208004e628f763188b65100451e73147bb18c46128936401479ccb628f763144410000051e73147b94440097000028f398a318c42c023d1e73147bb196462288b268f398a3dd8caf4f188a33479cc51eec631160a22c9a3ce649147bb198a6228c8028f398a3ddccc63114628f398a3dd8c62288b0053479cc5224f763188b05190051e732d8a3dd8c621640028f398a3dd8c511608200000a3ce628f7310b012e00a3ce628f7632bca2378000028f147bb18c46028b8028f398a449eec628882000009cc8628f763188a2e00a3ce62905632bcc4518000028f448a4158c6228bd1e73248a3dd8c6228882401479cc518c62288dc09000a3ce628fb63188b0518a3ce628f7632bcc4511fc8028f448a3dd8c62288fe001479cbdd8caf3114405000a3ce629127bb18c42c8
  | 8, 11 => 0x28f398a4158c622d946001479cc51eec6311442f0000051e73146314440047a3ce65b147bb18c45828c8028f398a3dd8ca23114628f398a3dd8c622d9447f200a3ce628f73114412028
  | 9, 0 => 0xa3ce628f763188a22080051e731463188a2437a3ce649147bb18c45180051e731463188a2047a3ce65b147bb18c45180051e73147b988a2097a3ce628f763188a22c8a3ce629127bb18c4518a3ce628f763188b6518a3ce628f7632bcc45180051e89147bb18c4517a3ce628f763188c2518a3ce628f763188a24d80051e731482b18c4517a3ce628f763188a23f80051e72f763188a2027004e628f763188a2007a3ce628f7632c8c4518a3ce628f763188b0518a3ce628f763188a20280051e73147bb18a22070051e73147bb18c42c7a3ce628f763188a2378a3ce628f763188a2508a3ce628f763314c4518
  | 10, 0 => 0x51e73147bb18c4517
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0x10251816
  | 4, 0 => 0xf84f5434f3db885feb387847dd72dcbdc626a88ac4664613c13ab368bc4614d6b9cf67bdb80a0417a88850c5a6645ca4a2fd368b9f97ad1b961542836d75a5b765b5bd7f647faddc63e72d3b50106b7549ec5bc84732267444d44061424fb3722e4205652dfd249a2d7f455d2cc23560146024681092a79b0e612ca80dc99e5f02368b1c
  | 5, 0 => 0x3c9c3f453c2e250b3bd80d3d39df940f39b4191c387b6cd53877195937ca65243653253835dc016a35a9a74635225110351d562d34659685337716d73318c12c321cd02831092c022f924c252eff92de2e1f1e5d2e1987532ca7c5bf2bfb2a3c2b2bd69029a974682964fefb272340b4252dcd672519644f2395baaa21b43df92139a2d91eba958a1cca2ecd1bbe9bac1b54a7df1aa63aac1a8c58931a0b192d18c148e018364dcc16ac4f8414daf276120f11f910926b20107a46300efdee260ef6f18a0e372de40c5c5f220c06e0c90babcf1a0baa3c040a4ec6cf0a3bfe5b09d44f2f07da57b403cce197033dc926027b4f5a021c692601f19f38006ac9bb
  | 5, 1 => 0x7a3a568c7a2bcbd97a12d64078b50bbc789a4b097807d7b877b30a0f7659683d73cbe03473317726728c90e071a7ec137061b30d6f8adfcb6d6c32db6d66ebaa6d2baff26caa19c96b607c6a6991ec26690e132e68f7d3d1669710686643d8b766234d0465d5d5406454bcc063c68c7862a962e4621cb476615f3a6d603e83db5fe19eca5fbbd3ee5f98fa0f5f0c895a5ef4e2b45df797b75d9d00905d21bfc55bbab61f5b22be2d5b05e31959f3d8a3597a0d5a573d180e571955e754935727507dfafa506fcf1c4f924ade49a5c29e494e6b744929a4c148cf565247c295b5475d008a47311d5a46ac0e3e46886b1443ff7a0740328fa53e1617413cab19df
  | 5, 2 => 0xb426e34fb39b3c89b326519ab10ffa86af47a2f6ac5e52d7ab388de7aad07567a8d85ecfa7b5d755a71975a7a5426c06a51f52e1a408ab2da3644634a35056a6a304d933a2cf8aa6a226cb95a16ed9f59fc4f09c9f5b3d1d9ea42e0d9e985d399e7e6e299e0e168f9dfc7b8c9bd8876b9bc0da709a8460469a822a0298d31ce197f3248297bea0b0968b908a966c25ff95e2a9f893524ec2913664ca8f83cf228eb26d608e0a36dd8c738f0d8be3437e8b896d4a8ae033a88a51c2ae8a0962cb89bf4f5d88daaca388b8f070880a1f888787680b83c8a305821fe7d67f93c35a7dffd0207dd61e6e7d8bda857cb7a0dc7c8937bd7c234c8f7becbbb27a94cd28
  | 5, 3 => 0xea25d19be9fee24ce9a5d9b5e68a7528e5a5949be5393d55e397dac1e2112a1be2050e6be194099de0aca30ee02214acdfed35fadfacb5d2deac3c88deaae15adea26613dd576b3fdc16af61dbc8dd40dafdc796d8a07c95d7f4b13fd5f70835d5993a7dd54f6a75d515d511d4b69f3dd425e700d3dadf60d389ff52d292ab1cd1b876f8d1afcc58d14768f9cd6e75c2cd071963ccdf5d51cbe2a003c993cf78c91839f6c85de48ac807f9b9c737fa05c7322bd0c6c98cc3c6425586c60f701bc60ba5f3c2cf1487c24253dfc0e525b8c0d668a2c0c6ac51be4d4780bc60f926b9ceefe5b8efbe7cb6f4d6d1b6aede2fb578443cb507ce4bb491020fb4827fac
  | 5, 4 => 0xfe6b6af2fe6285fafdeb28b1fd467681fa712fddfa4f6924fa455673f9dc793ef8dfaf0df8bce3b9f84d3bbcf6b70d18f463d4d9f41c2cecf319f086f2829653f1db7f0cf0ff49e0f00d544eefbe1d77ef85c876ee18db58ed49dc60ece1d59aea67bf81
  | 6, 0 => 0x23808aab22d38b9a219d81402148c91020e0c60020a7e77f1f609d221f2d7a681ed929c21e6124f61c976b7b1c51b28f1c18f83d1bbadab01a987b9119c238c1194750421920d91d1851f575169e8cb215c140d2156fa44e1446543b140d5fc912071e0d11a67b17112649c910aa9626107653f410584bc80fab61350ef0cc350eec78b90de489a00ce80cf70cccd8140cc9eea70cc884980c64a4c40a9d299c0a80ee820a6180980a5eb7890a4c9eb90968ec4d091768c10899ed5507eae5b90790cbfa071b9cac0662c16105b40bc005aec25305934976055830c204f7a88b0486171a03ab58ab02db2e7a025ca03801bf5536018f74a8017b0b900091474a
  | 6, 1 => 0x3d09ceca3cc7d2323c2ed7e03c281b473bb855a93b79d80d3b4f0a513a8bc6853a42a42b39aaca4f38d2586a384fab4937fe6d4e37d1693a37c394e536acf89a35f29d99358fe095352122db34d69c6434b9602a3496f2013489e33d32555efc3226dcee32106a0c315dd307314c3804314140043113acbe30ba267730b0046e3099e9ae2f8371aa2f524d192f2aaee42e61f6d12e39a89d2da92f662d5f7d892cbdc9972c51b4402b6398122b4931c02b394d6a2b02b73c2a7fdfcc2a09d4f429f49aa62988f759292ba263288cebf3282e7df328009c7f27e4c5d226fbe00f2663261c25d9f9fb259ed7c424c131ef2473bda52462fd8123b42c9923a4e427
  | 6, 2 => 0x5ab6321c5a87b67d5a6177615a0bea6259a858f757e88dab57b69c29572b16155726c299570a055e5645265c5555c9915480b4215415e4b853c72a4e536c170b536bc27e5311d51f5259ce1051a3362d517feb2f5096e8f4500c43bf4fdc33034fa4dda54f55e68c4eee38214df990ba4df37f954de64f854d8d36704ccec79d4c221fe248a9ffbc489e1a2a47e9773347e06d7a47d05caa47aa153e4799cf39472c6e6c4715f63b464e69a646470d984607efbb45ff248445fda9f8455fb368452506cd450edf77446ec9e142f8b7a942f119c74281418c427ed54a42677c1341a2d6764129cef64127642b40fc36bc40aee0a24094621b3dd172be3d36c07c
  | 6, 3 => 0x706dbbbf701d61077008f7ef6fb191a36fae81536e67b3936e165a946e0e75d06ce1442b6cb611be6c6da9c16c0626526be377e26bce0bef6bbfe0116b5af78e6af00fed6ab78d9d6a66f5346a5e5566698090a968ff9ce368a5a1ed687b98f4684045966829e011680d7cc768065bb567d38845677d0a45675292e566de2cd266dba8c2664ffd1765f8d82f65e2679465bdc35c65a1f2956599eaee652b0035651dadc664f5d39364c94cc464972571648648056471bbf063e71f7563d9610963d3b5fd63b0dc80629d541e621c7ea7614cc44060bf5080605661f45d7eafc35d6418b35cfb123a5ceb467e5c1ee5df5b9b85a95b74633c5af0b18e5ab6e847
  | 6, 4 => 0x8e3a890b8d9f259c8d1cb42f8cd96a268b58b9ce8b3999f68adaf0c08a0c43bb898b224f88b6fc9f884cae40880ea31a870abcf48669acfe84b182a484ada346845e242384269827838334f7833991d382b757a1819bafce801f2b387fc5ed757e6dd01d7e5d83e67df96a0a7ddbd04a7d675a877d36ab807bfc15c77bf85ac07b9f66a07b8eb66d7b025cad7a8065c57a265dd979d821a6799507fe793ccdcc793268057915191778f5511377bdbb8a7767eff17695369b7560e69375548f387509536c74f21c0874e8ea2e74b1dbfc748133437435ba3773f80751734a4935733cf27272fc724a72748c7d72447b85722bcba3718695f670d19af6707ba151
  | 6, 5 => 0xaa92ecbeaa85d206aa567326aa3a7bc8a9ae79f7a94c95afa937601ca90bae4aa8aff3e3a83d13cea78b5d29a7335473a6d629eda664d66fa5e49670a55973c0a4f673d8a4eaea09a460589ca4372d38a4289b98a3f6967ba3b3921da3125043a2f8d1efa2db24dea2aa4d33a295e41ba204180ca1f3e2b1a1d9d818a15f31c6a136f80ea11d74d6a0ebf816a03280219f8a53ea9f569d419ee816649e4c89969e15fcbc9d6ff8cb9d5635ce9c62b7f79a96be04995777cf99288fe798db75199864969f970d202f96d9b58496811474963dc8ac957bdcce9403ea5993824156933f6bf892fe5de2929fbe44917c03ca90e98a678f65fd318f2f42958e4747a8
  | 6, 6 => 0xc174e373c156cacac1264c7ac0ab7fb3bf6336d3bf1b4307bd9b3073bd7c2480bd79c1e0bcac24ccbc743be4bc1c7e88bbf6cb7cbbf1f36dbb79351bbb745182bb5fe86abb54094dbb04255cbad0c649bad09874ba12a7e7b86920c7b7a13641b78c0536b768a8bdb710eb65b638019db6320a09b5fa4887b55d928ab4dc5605b4daf989b4bb4b8ab411a24db2e621c5b29b43ebb2483edcb1e15f8fb186a408b15a4c06b0f56872b09f8e09b082a38dafcd7461afb99800af766795af07ccfbae63e943ae5909ecae179b14ae079927add3ce93adccd648ad902d30ad7590c9ad63cb62ad369c8cac9e7b9dac436bbfac3e3939ac0f32deab9b9e29ab8a41c2
  | 6, 7 => 0xde40a216ddd2c137db55dadbdb4f387ddb19bf62dae253d1daacbd02da53691cda46a23ed9273a87d8aa9e46d810c48dd80e52bcd7ac3d46d597dcccd520e099d4fb9f1dd4c028f6d41f0c21d3f1f3c7d3da55fbd388f7dad34e6762d3153aa0d2cb9606d176bd9bd165d3b9d15073e8d0c85531cfe11304cfa89db0cfa4db2dcec2f8e1cea8b82acea319c4cddaa46ecda27eb8cd87e9b0cd488d9fcb6a9b39cb45e33acab80c9ec9cdbe95c985c97bc96d11cac9437cdbc92bbde2c8fff444c8fe2a19c8ef63c0c8df830bc8693449c84344bec7c17baec76fc2e2c6d5dd92c656db17c6448888c6035d62c4fa5164c465a278c3dbb1f3c1ba0736c1aa9ef4
  | 6, 8 => 0xf7140636f6da9a9ff62fdffcf5a033c5f52b6b4bf522f021f50448def4aef6e5f3a1191cf366487df3501d29f33bb411f25c45d2f2553751f24eef32f0b5541bf0b3b058f0aee066f0aa87edf00910acefd7fd03efc393ebee53d9d4edb57231ed816512ed570ff0ed2407ffecb31a04ec8425d2ebdc1346ebd71b30ebae2d46eb9e13deeb57ed72eb331bcfeafbe2c8eae3255ceadea060e9062af0e84dad35e7de3d60e7c25f62e7adf64ae6e398a2e6c8cd90e65a7563e5c777b7e5817f15e55c8e91e4a356f2e4139034e4056a46e3cce274e3c3822ae36b787ce2ccb3a3e232015ae1c16e4ce15f8110e12158b6e089c56ce03d7a54decd3ad4dec4a6ce
  | 6, 9 => 0xffb02922fe65b54dfe05f9fbfd558b83fcdd9483fca43c64fbd359b1fb7c4fecfb7ab9e3fb4a2619fae81facfab540e9faaa6f2efa1708f3f968380bf8c94df9f888a2eef823038bf7afb622f75025d5f7249c9df718ee35
  | 7, 0 => 0x15f1694115c280ac157056df14bcca2e13ffd3f813d8b3e313d23219137d2f9b12eabd0012e846a912e44c001293a6cf1274ad92122dbdf21208b9ed11d53a8810fedc7610fc77391055cc19105231a8104452cf0ffcafc20f6359980f6223ca0f223a970ef476040ef12a110eaa3c950e48d0fe0df008fc0de8a0980d2916490cd0bf8e0ca75c270c9088400c4d17750c06b9300bc189480b6176cc0b5921a10b4c96eb0b30d15f0b10508e0a9a1d4d0a7e092e09f96c0a09e502f208bbf037087fccb507adb30d071cd20a06d331680613710f034f04c40340d5ac02ef2e2002e9192002e72ec4028d7eca027a9fff02777ee602732b6a0077aebe0001c484
  | 7, 1 => 0x2dc3d6102c5280ed2c47e6882b8dea7b2b25aa282b0091902a3c89ae297e16b12909119128d16d31287ed53728525557282e3a242818958d27b23fc127064deb2687d785266be027266b96ca25b89ca6254372e924c3a1b724b619fe2472d4ab245e6b932400c2ef23d93b7022eaf3ef21bc2b7121a5d10e21960855214c1ce0213011e92127d8372123bb872083e7a920211f381fce2ca71f8d84411f791b291f43b4a21f3e4bfd1f1279de1efd22201edbb1921e792a251e16580a1dbf0a361ca07c5d1b7991681a8a373f1a4fee7c19b5c642194d0c2e1900f4e21869384d18122a61180650241778f739176b84e416fb81b316854a7f1616300a160bc6f5
  | 7, 2 => 0x3fcb3d7b3fbe9baf3fb464903f5d56283f31e5fa3e42b90e3e3f02433e29d6b13e26b45e3e2348683deb40913d6a401e3d4d67523cf5d2973cd8feb03cc1bad43cad51bc3c015fe63bd152e83aa148663a7ddccd3a3163f339fa163839a7684f3991793b38a7d111385c6c2937fa6f0237e605ea37a5b5e1378b852a375ae477363eb86135ede5d435e5a09335a47e73358a9a89350c99a434976137344342de342ad1a833e0131e32f2e2ba32940bb2327df9913279e90c3214cb0f319c460e319b8e583107793330bfb54330b2e55e30b070e03067f2f83055364d2fee91682fc7dd622f1beb8c2f0cbb1b2eff9d632e78b1b62e36469d2e0f762f2dea47f8
  | 7, 3 => 0x5535ca2f552b683754cad22054c64f765399ebfc5392b0d0536c3dfe5332c37b531e5a63530297df522d2616522a5e8151ee29d451ece330519aac8d5082696e5074e1b55044ee1d4ffbe1444fedf6084f8f80a54ef444e24eafa4e24e331aea4dccae254d6784444d032ecd4ca3a7814c1864014c0015634bffd04a4bfe200c4bdfe6ef4bc5a55b4b58fb424b29a0e54a37f1dc49b1062f4981c6814926c077491358d1490ba9af489451fb4885ffe648348c6a48173e9647e0db1c474cf9f04726eb214638e60945bb241c44c1fd8744a5626c4489a33b42abf6ee4260e6af41f8e90541a3eb43413bce0240ebbff840706245404df3353fdbd51b3fd32831
  | 7, 4 => 0x6a20a29369b0f00a69a7e95d697855f86948634e68e7994468e2432568c06e0868687c67684df3d8681d6f866673a63d666fdf08665e148066482418660f821a65f9289f65dc17ac658ba7cd64064a8763f3c3c163e3b2ba630ed79e62cb6ec36261044a622efa9a621fd6be614a4f2c6149624060fe90b9604b60c25fc392f65f13e1a85ec3219c5e9bff2f5e712e4e5d81a78e5d3def2f5c864f945c2414715bda49ce5bc427de5b93cb665b4f41035a5383a45a5014b5596fb354595b4a3c58cbb84958a48dba58375ac25826a7b757fe9fe857b6c7f9578e91575708669e56eec64156cf85cc56bf5947568f65af5610a11e557fdd58556b74405541f196
  | 7, 5 => 0x7c473d2b7b9d69ad7b579f2b7b4336137b2ce48c7afdb2c27af3ea2a7af2846f7ae9db0d7aa2acb87a0ced75797438567963b20378ef10b178eed5bc78d8909078888286785f86fa776ef6d47726250e76c4ad1a76648e6575de5ed475c21ebd753d9d23751f6b81751cb807750ef3ce74e5882e7458baf67419455273f936e973e9625e73a18ccc739fa2d3736faf3b73666e2073193a7172c58df87276d38e7214634671f7adc071d198247195bc9871197ab2707687746f9a88a06f82c8786f8181886eeb66f16ee1919b6eccfe2c6ea692cc6e697bda6e5dc1b96d62b2fa6cf4c34f6cc7299b6c812cd86c5107676c1b8fff6c0961626b67e1896b5d9f72
  | 7, 6 => 0x9484fd98948359d4942e6f6393c41c0593859a5b930ec9ff92b800e692a0108f9252db5c920f27629166068a90cc71bb90b632b3903f32ba8fb227cb8f9dbeb38f9040b98f8b3c648e028cb38df2d3c08d4c9e998d01cdbe8cdbfa858cdbb1288cc4526d8c5e509a8c26046c8bde98928baf29518b33bc158a81fa298a160dd589a1b27d882fe4d7880622b387c88f2a86ce8dfb86b7562c86b604f5869e05b086913996868b708985ae665b855ba9dd84e9448384429ce5837c2c74836aaf168345a3448313506382527fff81d5f1e28163c9358056386b8041b8bc802062d07f5cfdda7ecb136b7e2afdd57e0903ce7dffd5967d7f0bff7d44d7647cbec325
  | 7, 7 => 0xa9fdc5e0a9e2174aa98a9a00a971883fa8dc15bda898610fa87cf0d3a857b638a83a2237a81405a1a80f6eb2a7a682d6a737e8eda6ce76cda6bcd80fa6b8fbeba661746fa5f96819a5dcfd17a5c68e31a5c0f5b8a5c0afa3a5aafdbfa4e90743a3aca6b3a349190ea2aac753a2a94d78a247b094a20fef12a084f134a0675332a0501af6a00193999f8a53ea9f40683d9ee3cc629e2ea8529de3ca789dc3fd0e9cd6a2889aefa0599ad8f6559a47babf99e9751e99b21d6d999cc65f9962fd18991b27fb98fe7ecb98a378c1988cbac097e4d262979908ee977842d3971eb0eb96f733da96e9205996c3606a9643fb8f9593bd8d95623c3a950b814e94f47c40
  | 7, 8 => 0xbe2b11f4bdfeabb5bde2003ebd4d309dbccfd35fbca98b70bc80bb7cbc719643bc481b2fbc32fae8bb70ef82baf833a1ba6c81d5b938a915b89ae7abb8831a24b8492fbbb81fe489b7fc2e77b7a63dacb757b192b743b409b6a59122b63e1031b630e7cfb5ff9b03b5a5c65cb5164522b511673cb4c4b936b474dc22b42b860eb2f6f34ab2dedc73b2c5a6b4b24eef14b241b60db20b9c74b1ef3236b19c1c57b180a5dfb1007491b0272785afef138bafe6703dafd1dec8afcad7a8af96dad5af4d868eaf4635a4af046afbaedb2019aed6d24dae771210ae556299ae51e011ae471e78ae3b769cadea52d7ad689985ac04c634ac049334abf510f9ab8a40a8
  | 7, 9 => 0xcf85cf0ccf525d83cf308866cf16dbc4ceab4d67ce2746d9cdbab74acd56652acd1a81cdccfe6135ccfd7683ccec0ebdcc7a6c37cc350a6fcc21dec1cbce7a61cb9b9e6ecb8a1eaeca7664e5ca6f3cb9ca4f9ae5ca4b4769c9874e21c95cf345c9463b43c92bc8afc869666fc8453473c7b32065c7a00fa9c6c1715cc6b29aeac65c48c9c65678a3c5f81a96c5a26260c583fc06c581a495c5792970c565f6ffc4624078c44de86dc43687f5c3cc6f50c36e04b6c34b08d8c27a6b5cc224db20c1a87b2fc17debc3c16982abc168a8d3c0c2cc66c0c02f13c08b605abfd0c658bee13c91bed84973becd91b6beb3548abe8296b9be75020ebe6eba46be681f3b
  | 7, 10 => 0xe8df308ee8842a84e836b5aee7d07099e6338d23e5388ebbe4e90a3fe49369f1e46feff4e448f4a9e41d3255e3c55cade3a1bae8e33a4328e3154bb8e2eb74dee29a2d92e1ee3bbce1a55b0fe15571dbe0ef1493e0b208fbe02cececdf7801dfdea158dbde98a3b6de7a55b7de51e329de2ffb4eddd2e1c0dd5ae40edd368a29dc1f880adbaddb42db208390da15c85ada05e62fd92864bbd9021cedd7ff69e4d7a62c21d7886a2ed7806fa8d77b2633d760c81ad64ad638d63cd693d508bacdd4411030d429a1e4d3b65625d39e695cd32d4cbbd30ae5efd2f14736d2e42d08d22edb02d1693c48d11b6accd10ffe44d1024061d057e8b4d02f3625d0126ab2
  | 7, 11 => 0xfc4f595bfb81e55cfb585016facadc56fab8400bfab32b4cfaa24f5dfa408a28fa343663fa2b653af9faa058f98e17f8f90b3639f8fdb382f7ee5fd0f7d692d8f7d0cafff736dbedf71c5d18f6cdd4d1f69ce60ff63264c6f6224229f60dd911f6057211f5b58256f52ff459f523b108f4e9f0f7f3cb98b0f371e81cf366067af2fc99b8f2d8ad8ff2bc7eb7f2ae52d9f1f45d19f0eee4aaf0bc2d5af09e71bff0984c40f0526e7df0296bb0f0292253f023c18ff01e99f5eef9a2e2ee812d40edcdaa5ded4e817fed27708aeca084ddec26dcdeec04f6efebe276b8ebc895efeb5393deeb24901ceac30feee9ec327ae9deaac1e9b5bda2e931e6d7e8fbd786
  | 7, 12 => 0xffd28b01ffc6ad6dffbe21e9ff9f67bcff832e9eff13931ffeb4c3d9fdb0a701fdaf71c8fcff8e98fcda3283fc9ebd40
  | 8, 0 => 0x335fc52331a832a4319a6640314ad6b62d6425a12b4031802b005f2429d40014280a416124e197352342f58f22ed7b2b22eca229228e34cd213df3fd201dca421dc33c5f1cf87dfd1b4f4f561b33d2a81b184ba21a68275a1a2beea61986c9dc18e53cdf18ddebf5180ec86117ded4c91792595d17004fd6159c498514f566e3149f36111379cd9b12a84d061214a72411d1d8881050b23c0fbb5b380f911e6a0f74b3680e92f28b0e80bd940e43a6a20e37ec810e24d1280d7fac5e0cfa1c960c3e92340be38c2a0bd7b74b0ba1486e0afc23a40ad60ace09facd5b03e47f3b03812b6f0349d3be023b2f12020de1b8016dcc22015e611e00c1da4c0046e71f
  | 8, 1 => 0x601d7a365f9b69385f941f8d5f7d64a05ed172ca5ebb67595eb2743b5c7063e05b010d7c5ab618ce5aa291025a30029159ffe03c5950f1a658808de457db691a5633740754f06fea54b93f23546ba13c545e3919521be0d54fcb43744f82b7604f66692a4f27b1564ed0450c4eac42e24e513cd84e2b20424c832b2f493d5a9348571b9b47e9997a472e7e77462e98eb45d392e14522009744b839e14284f21b4112dc8440c863e5406280f64003b0793f16798a3ed789053e7b4a083daf50223c0c633c3acd28b63ab3211d39f6b4383976f12737befd2a37a253e137526d9b36b2381e3612228835976d0c356630b2353c670234b0a7fc33fc92fb33e75136
  | 8, 2 => 0x8e3a1e4c8b2dbea68a5dfa5389b8d589895d958989028f7f88d6024e8810e076862ad0698339980b8110ad8a80f3754e801d00d07e54807f7d978a497d20d78e7d10b4f17ceecddf7ccece6f7c7bb2c47c2b5d207c05a95d7c03ef607afaae587ae6790d7ad3bdb17a9692c77a22df93788a64f7783b872477ea4f61779f56d97796625a778056e97777b771773e5d8b759e6f8174ec57d074a806df7415e35273789424725e3fe37253a688723fed65719fd7cf71925a9870f3e5f96cd88bfd6c0f35376baab2a46b98395b69371e0d67082afa66ee380766a025b8669744e9663673916502caa06410b2bd63b6c3346303779762024a2360fb2eb960658b22
  | 8, 3 => 0xb8777ed1b7ec5529b7cad13bb7ae280bb7532201b68033b8b5f3f617b597cbb4b4c15736b42bd361b2c8d7a1b2be76c8b26dd197b21db637b178916db035bc26afd09c5aaf83ab41aec735f9ade15bcfad88bb71acc67250acb235f3ac43ad3fabe0c65eab3ba194a71401f5a6b9760fa670b501a4b08e36a3292f8ca219cce5a0a4390a9f2250da9f161c089d34bf6a9cd9b9609c8a990b9c76cc119bbee8a09bac816099ffa949995f93b398b3a1dd97fa38e197aaf5c797188d8f95df9cd9956aae8394ca98ed94c3cbe1949847e193c2b9709322a3da930dde6192b2d8579276b20490c90f7290a871e59003967890034d1b8ff8c4bd8e5b58088e4dd04f
  | 8, 4 => 0xe7bb05e4e7978be7e74121dae6ca4e6ce66e16dbe61310d1e43a6309e439958fe3e85e36e311e9b8e30beea7e16ac8b6df030dccde2c994edd84ae39dd17c87bda943fc1da41b0e6d8327811d7f5780ad73a36a7d68c79a0d618e329d5a117b3d405a20ed3607d44d32d3fffd279f976d2582459d1d2e95ad1b141b7d17670d6d10c1cedd09d23cad0421dc0cffd0e34cfa2082acf6427dacf511c5ecef61654cea57d58cd9e00d8cb35c262cadabc58c96ef595c8ab97f9c81f031ec517c378c4eb4ad0c49044c6c47e9c4fc3e7cb06c29e5fdac1965639c149ce2ac12647a8bfa8576fbf48148cbed74ce8be71a00ebbe79520ba9b8db4b92736f6b8f31f33
  | 8, 5 => 0xfef9f28bfd5bd256fca68050fc37445ffb9e52a6fb0a1c8ffab4de0bfa64f7c5f949de1cf9357504f922f2b5f8bd02b2f789038af76ff88df699840ff65c08bef606c43af57eb712f566aea4f541f297f50592fff4babccef2e325eaf12580fbf09f62d2f04f0c7defd60c0cefc820d0ee1bda18ecdd5995ecab06b4ec5000aaeb1b118ee91ee5f9e8f4b42be8bb30b8e8602aaee8160beee7d16286
  | 9, 0 => 0xfc4a8ea8f29a45d0e49264a9bdf5ef6ab8bf67a7b7e8f329b1eed1ecaf6b49329ed41d538c85317c8c2a2b7277cfa2d2757b427b55e7b6fb51f7e0ff5152bc354faac72239d9d4113939be7b388dcca5347272a92e27fb1720ead8521c0587e806716fb1
  | 10, 0 => 0xf5c1e1c3
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0x9edadca0312298c0
  | 5, 0 => 0x7cd83d277baa88837a1cb4817210ce656ce1442b6c65f2236bd5acf369f89f9a69b9a83869420c09675f25e666de2cd265de104263e71f7563062f8560bf5080602d63165e1d848b5d97b48d5cf9e17e5a197510537378924cb72eed4c8e4be44c0785664a59eb4d48041298441b5b524283ef273a2c4b3f39d95b30385475fe36cf7f78319028453099e9ae2f42e3c62d57077d2cf8ff642b639812293ef138283bfc1f239f80ca22f65e8c21f92d6621a5d10e219ab8ab2157c2d620f8d4ea1ff55e751ebbeefe1eb969c018030a9116a57d71108b920a0f7254390d465da30ce80cf70b9ed5f00a83da38078366dc06ab2e6f04f8a8f203d7a5d8001a666b
  | 5, 1 => 0xfc028005fb368b92fa90bc8ff965a720f5748dd8f3a1191cf32674c4f3002da5f256a6b8ee9b925bec458a7feb51d0a1e7de3d60e74c4ff6e673e2dde66295dce4b6a16de45c54a0e3c3822ae232015ae09d9ce0dfb60c0dddd24c2dd92a96e7d8238863d5daf49ed597dcccd3d84ce2d15073e8cdab1f0bcb8d0e7fc80d8f8ac79e2e2ec7856a08c71e545ac703dcfec65c643dc4102b10befe6df2bbffc842bb85f5b7b98dc012b7924419b478f583b15a4c06b05aa46fae5f740eaa6b6de9aa282221a9ae79f7a686de04a6381a9da2af0304a1a60a1c9c3e90519799331094613bf78dbd361e8b987fec8518dec083ee03348091400a7e0040987db79e20
  | 5, 2 => 0xfde8d902
  | 6, 0 => 0xaa4fbce0a80c59e0a5074cd0a3ed26c0a3e71b10a239b1809fcb5a109d2ca6209c1aa69096c560508c1dac6087fccb5087fb3fc08536d33080c290507fe1adf07adb30d077ca599075be45b06f3fcba06e2e2f006d854a706bbc083067ea3120676c5c0066a165506169b0e05eb122705539fba04f044ea04b4d20a04b17fe604a610e80482a5b5047b58100461270b045bf1b20450729e044fe0270428808d042731f1041ae43303a493e4039f374a038f614d038ace320347b48a02777ee602732b6a023b2f12022e05fa022bec0601d73bf801d6d68501996699019725840193962e0139185e00cb439900c38200006bc39800636b5500173af10010330c
  | 6, 1 => 0x1706ef9816c4fd2a16869c87164453071639f2a01614bcd01605859a15d958ef15c82034159aaed21550f37b153b207c1516aaf114fa1a6914bae8b414b259a41474349a1411fc5413bdc901139ce9c8138425781296f4931295093a12894bc8121ef9d211cce91911c7aab111772beb115c33d9115aad60114ffd1011075a9810ef2f181055cc19104a9572104a35c0103b7bcf0fd248bd0fcfed100f7f43f40f687b6f0ef12a110e83be6f0e604fd20e57fcb10e4225950de8a0980dabab250d44874e0d2e30260d2746410cf309570ccfefdc0cbb86c40c9fec580c829a5e0c54332c0bf855be0bf0d9e70bdda20c0b9994f70b1051800b0690460ac104a5
  | 6, 2 => 0x23564e10233e35f32313ab7e230a245b230820b222c69a492286827e227ec5f12278114a22638963225065e9222201622174811c2166646f211fe315211b67ee20e8a19e20d926fc20c9f6392078804620726fd72046a10b1ffef10f1fbd05661f0a82a61f081c921ef5d04f1ee167371e7408771e3649781e30d8d91dff499a1dfddf9d1d9fbf0a1d410fac1d29b8e81cc11ec21c9963451c8ab1e11c787c4a1c7488231c7209de1bc3f38c1b889f691b6a77601b6528501b22d7391b103af41ae7e7371a80e3ae1a4eb1b51a45e51019ae387a199cdbd31926da551900f4e218a9b43f186f07781825921c180bc24f1809dc0a17b53cde17a289cc179d5ee3
  | 6, 3 => 0x2e4882fa2e3d9d332e1932972e0524cb2dfc1b592dde23b02dcc75b42db462f12d7b6b312d0bec1a2cc60aee2c8ef3b02c81100b2c7ff7072c4669052c3634b72beed7f22bb4a4082b7011ad2b587afb2b561a182b4032392af9d67d2ae9ae7b2ade20162aaf80012a7c7c272a66038a2a1b905d2a17a3aa2a05e3db29fc5ac72991f9b32915a0b128d86ab228c5a441285e12d927eb520227e7214527bb769027a43b872786433c275d1c2a274a4663273b4c99270379cc26bc0de826a44d7d2647878e25b22b0b259ac180258b13ef257a4231256b445825386a9d25326eb1251a048b24c3b60f249151fc2400c2ef23c7394523beeb2d23b4c21b237dd8d9
  | 6, 4 => 0x3d58ca793d4461613c8862c33bf730a23bd5918f3bca0d813b2116003aff186b3ab3211d3aae70a23aae16ca3a0ecc653a097ab539cdfc02396dcf183968e051394bb5813912652f38edfa3838dd40d43891bbf637c4b837378b852a3768911a375fe0fc3754f07b37500bf33662abcb3601e56535efe24935af4e7d35927429358a9a893557c10a3544e3ef3535c13b347e11ee3454aaef33faa44732bee9b732857f653250514731b8ee7831b8a940317b613e3173ea2a312815993107793330ee085330ec45f230de839830c8a32b308015f8306383293002aa592fee91682fe8507e2fd2b5d52fb96c452faea2952f8edc5e2f2843e32e840d252e4ffc34
  | 6, 5 => 0x48f0c80e485ee9d548417b2c482c20e148173e9647faa0cc47e2a97647b526e6479097384768be40472a0e5446cd5042469c3f1b467f6f4f464a1b6f462f7bad4623bd014608faf94606f58045e0744145ce1eb74510101844efa2a344e03d8a44c632e644c11da8447bb7ff4408469843fc2951437e54c642ee3b0a42de61f742d8befc42cd27e342a8f1f142a5f7be42433a384190f0c44187f4a1415190ee413ae94f4133cee2410a9492410397d940abe8434071c9b0405d06d0405131f24043a673401ecaf640135ed53fe9f87a3fe063b03f9cb6f63f938eb73f55e5d03f37b0023f16f52e3ec6ca8d3e8916ec3e3b1d763de7e5c53dd2afbe3d9d32d4
  | 6, 6 => 0x5963a896595eb3a1595b4a3c595aa331592035e55855d53557fc681057dddf3857b9183257aa944557a2c54f577b44c15539708154d46211541d8d6b5391772553725179534398765323fff552d9dff252c36920521be0d551e66a4f51aabe44512278cd50a98f03508b2b2650539989503e46fd501cbf4d4fedf6084fb895d24f8bf7424f5c5dd24f37a4a04ef444e24ecc4e124e3932dd4dfd754b4dcd924f4d87d9c64d4fcb734d4aa71a4d49bf324d466eb04d08b19b4d032ecd4cfb33e14cd6c6dc4c8a2a074c8466e64c7c6cc84c232fda4c1864014bfd7f6d4bf564d84bef717a4b8676974b657cef4b10689c4a9972914a7578f249578f1748f14463
  | 6, 7 => 0x66ee88436689ed5f66804d6a661574446614fae165fd947165a50f9565989a55649157976410f32b63c84187638e3d7d6337e834632aad0962e4a7fc62e40f8a629f92936284c2ad6281b7e76268d04c6261044a620abba76104c33760c3612f605f92e8605f1350603d1029603b627b5ffff9665fcaf2795fae84f25f0818b85ec4ec495ec3219c5ea087505e9bff2f5e952e245e79beff5e5d47165e41b6e85e1bb6e65e085dfa5de283205db631295d6803cf5d15940f5d0f88b35ceede485ce2d4695c9c46535c8bf4525c864f945c7d835a5c713a035c28bc545c0a255a5b42bfa15b3217845a6e10d25a69f78a5a665f605a5332ab5a4ce52d5a1f842f
  | 6, 8 => 0x74f2c0a374aaab8c748c99117458baf673f936e973c583f67333fd477312b1ca72eb8b71725fa9f5724c5ab77222c973721e9e9e7210ce6571806bde7165fc97714b7889711afc6370d5e5a07061654d705f16b1705510ee7001c0aa6ffaaa7d6fe680746fb2e1fc6f9f1e896f82c8786f62adbe6f4e44a66f3e4b126eecc4ea6ea8797f6e1a5c066df26cf96db48c116d63d0716d2cdad16cf6c91f6cb65d786c860e386c5b2c856c0f35376bf5a0b06be75e806ba514356b4b8c0a6af2c0136add85e16ad8a8916ad6edc86a46f1e269ff7bab69d80dcb69c690b169a9642b699340ba692c425f69151fe46879ecf96853a000681263f0680d680568073fe2
  | 6, 9 => 0x82340dea8222275981d5b0178167e3ad808328cb805597108039dd78801e07517ff7cf267f9546f77f83fa437f5128c67f4eae817f23041c7ec20d7a7eb8df3e7eb4c47d7ea476267e5b3af67e1a60b87e00c56f7de07b007d4feb717c60c4837c3d5f927c19195f7bb8d40a7b7303477b02ae097af974867aa2acb87a9ef57b79f11dc679db1b1279d40db279b252547964306d79622dfb7926ca1a7920d66e790eb1fd78d6d06e78ce485f78a4b736788882867884c77f77da8db877cc4e3777c7d30877a8292477a72d21778056e9772a32d17696ef0e768bfc59766ae03b7667e5ba7615fdfd75e04ae175bba9ea759102417570cf4f7549ace27502da35
  | 6, 10 => 0x8e1c99008d99a1378d8c54d88d8a19d38d8858ea8d2871e88d2374ac8d1a2dd98d13cc278d123c188cf216448cd72ce28ccaf0628c8a8bd88c7ac65f8c7622c08c5e509a8c5e259f8bd79ca98b983e088b8824368b488fb38b0668a98ad3b4678a25837e89b579098975332f8936b4a789028f7f88bb8359883c0d69882ecc9a881a12a48811273a87a95b4c87861ac387614a01870c5c5886cd9f9d86aa8f9186a819b98697893486873d908630762b856721c8852f4b6985113bbd84fcd2a584deabe084a3031684a143948468d9198435f40c84303d5a8416d7fe8402420b83f00d6f83bd527e83a0c32b838c5a138340863282f0f2cd82dddbb4829b5483
  | 6, 11 => 0x986347a897c4d4fa9708dd81967f84a09642f97b962acd329617515095ed6bb195e81a93959f9455956112759553964c94b13a6f94a84ac59495da5b948cc86293ff4b4593b4782693b28e869393f514935808869357e8ad92e757b5929ab3459266fb4892377b2f9208aae691d57ef691d05dcd91c2429b91bb276a91a8637d91a197dd919bcff091912e1e91724d0091332605910a990c910632d99101d41c90ce493890b66baa908765c89029d705901abf8a90156ded8fb227cb8faf61f68f9dbeb38f89ac378f66b84c8f5c5dff8f56caea8f4414cc8f398a048f3630398f1b328c8ef2a9198eb68bc18eac397d8eaacbf78e7a92fd8e6d70528e3ee883
  | 6, 12 => 0xa4c85283a46ec5e4a441987da42d2f65a3dced5ba38ae37ca360d000a34b87e4a33131e7a30bfe4da2ea9daaa2ea2821a2c210b1a2c20235a1fa9ca4a1dd2d35a1b6a4aba18b7007a1778eeea14e3b87a140ce83a0fb32a3a0b5dba9a0abe02aa06dfae7a01761afa014c92d9f602f399f41779a9f2250da9efe76dc9eadb5289e763cdd9e72b5609e42037d9e2d9a659d9015569d56ebe09d4fb5ad9d2c491c9c984f459c7e9b719c7bbabe9c18ba5a9c0957909bdf2d219b5c38c49adadd379ad8f6559ad593c69ad3d5489abfdb319a8d20e69a61ffbc9a5367a29a47babf9a3079749a21323599b00a35998a088d9983b71e992bae6c98a378c1989e20a5
  | 6, 13 => 0xb20b9c74b1fde1fcb1b577beb18c4f00b112117ab1007491b0f396a3b0e75284b06e924bb04f789db01e2194b0168229afe0edcbafdfe796afc8d5aeafb6595faf7b8d8aaf693e91af5805d6ae333263add8d89eada4e18dada2b68fad9dc9d4ad32e973acce8c4aacc4b5d5acb06b99ac6c5455ac39f8ddac37609aac31d2c9ab9f4a95ab5ccebbab364d44aa9b4e2aaa99fda8aa928c62aa6ab7d8aa3d4e74aa2878acaa253817a9aab294a977aa08a9566c24a95466aba904d3cca8f06ab4a811e471a7c1f03ea72f54e9a725f434a71d5731a6e6a497a6ce76cda6be15c8a6b27f6fa666155ea5f368e9a5aa61c6a580bf89a562b859a52366b9a505fc08
  | 6, 14 => 0xc1bc8440c1520426c134081fc0b574fac09e787dc03b8d8bc022223fbfeff883bfc81324bf98901fbf161838bf0e597ebef46a6ebee8f6d4bec1d467be539bb1bd2b0f1bbce99ed4bcb48c96bcb0450fbca98b70bc738169bc1e5e92bc132bf7bbdd395bbb8f4346bb8bb897bb57ecbcbb537c88bad3bc19bac21a22bab1d86fba690c9eb9c2bdbbb9aaa4d7b984f0dcb949fa50b940f955b8758d6db7ffd39eb7ec5529b7cbbc13b7149b79b6eacbd5b6e62200b69e9f00b67aa703b63be07eb59659c9b4f0a758b4b04994b4762f38b47407d2b404d719b3b146e2b3823073b37c6109b36dc75bb366720bb2fd2cb2b2c54a88b2be76c8b26bfbccb241b60d
  | 6, 15 => 0xcd4cecd6cd3c19b5cd257ef6cd1401dcccff1647ccc39985ccb43e52cc9032a1cc8106facc33ee18cc208443cbedbf16cb8db6c1cb681f2fcb54b10dcb42762dcb1c8f29cb182594cb035b19cafe929aca9cf908ca064463c94f74dbc8bbea92c89fcf09c86732ddc834b077c822a082c80bbdb3c801d821c7ae2244c718925fc6dbaea8c6a54998c67a7ebec624c6dfc5f72e58c5f26e89c5c5b084c5bac29cc5ad1b94c581df2bc5783316c542db21c510a1aec50fe155c4c5e403c4aedaa1c461d563c44de86dc401addbc3fcd538c3f216bbc3dcaaefc3d1650ac3992cafc2f73280c2ed9db8c2778db7c265b447c241ae57c226e7cbc2256440c1e9041c
  | 6, 16 => 0xdcc60828dca25fb4dc72c5e4dc2d6505dc1bb98adbf2a4c3db99baa4db7aa9b9db0ca5f0dafb9620daa2fa10da4e7ee7d9e7050fd9944fbed97378a5d93a0f6cd92c9c98d91ac095d905572fd8ae57bed89ed80fd86a68fbd7a62c21d78ae1f7d765c6acd68a639dd5e98569d5416ac6d5032c46d4cddd09d4c77425d48f82e1d48efe0dd46ea419d3e5e5d1d3d9e86ad39eb994d3996057d357effdd3573923d34f23f2d31f43f6d30512f1d2f5f82ed2deac45d274a926d262a60ad221a198d21bdf01d1b65315d1931a06d11b6accd09d9f1cd022ca69cfdcd521cfbdc91acefedd4dced238cecebdcfb6cdf3ced9cde6da13cde17732cdb2d7e1cda09728
  | 6, 17 => 0xeb1969baeafe1c9ceab66863eaac7df2eaa60e6aea70bf77ea6e16cde9e37f2be9d6ef38e9c28620e9647212e9394f77e8fbd9bee8d919a5e8842a84e839504be7bcaca1e64675b2e613414fe5fbdd1ee4f9f33de4c9e425e4ad2fa1e4862755e46d7a25e449dc92e43a6309e3e33420e3c05883e3b4bf90e310ad5ee2fbe6bee2e2b822e1af149ce19f8e09e0ddc2a1e0b41b28e0aefafbe082af51e02cecece00b3e1bdff6d503dff3e8f6dfed854bdfe3ed81dfd44acbdfab467edf9ecc88df90f0ccdeea6ac6dee2f9a4deade1ccde7f8845de6efb51de44c4bade00c503dde33e76ddb626aedd925803dd889a7edd6a6ab1dd3853badd314c9adcc626c7
  | 6, 18 => 0xf7cbc42af7a34063f7650d08f748abc6f73abc8bf736dbedf7233f51f6f7e971f6cd6325f6ca00e3f6a559d8f6a1b9d1f60dd911f60ba8d2f5c1e1c3f593ce65f52ff459f453a404f44e18e3f4293128f4231d67f414c810f3da3b85f3d5e809f2ee9943f2c8402ef22a24c2f2085866f1d84683f1a05bf6f1413d9ef0ef168df0d479a8f04c8703f036ffeaefc820d0efbf701eefa3299aef75f7f5ef5560a3ef01d9c9eeeef511eeeab952eece8664ee8fbc37ee2861ebedcdaa5deda0d617ed99268bed3db9fbed2535ceecfba8d9ecdd5995ecc51e62ec5000aaec4209d6ec3e0663ec08f484ec046dcaebb760eeeb8dced7eb772611eb485ed5eb376389
  | 6, 19 => 0xff4fe2f3ff1b5f21ff13931fff0e8795fec2b706feafe0e3feacb410fe214673fe15e29efdcc7c0efd8d3cdffd5878adfd50839bfd1a821efd139b36fcef580bfcea9374fcbd715dfc854a38fc416e1ffc12fe9ffbb0b8d3fb7411bdfb6b65c9fb061d02faf9e431facadc56faa74a44fa768b2ffa735bdefa564eacfa38eeecfa270ff5fa1d79fef9ef788af9c822e4f9bf06aff956a6e4f949de1cf9357504f8fdb382f8ecd858f89f207af8410bdcf7f5bbf0
  | 7, 0 => 0x41bfdb9040e5ca103eb1df303e2c7c803d43ca003cdb3bd03ccc40c03c381a103bbf62603b055c903922e61038b074803653ebf0363ed520358b4670356fe7d032d829d02fea29902ec681b02cc124402c6e7e702c364bd02b5d25502b4a1d802b4293c02b23ec1029e011e0293f71302883e7f02753817026fd7c0024fc3e50242fb14023cc06e023b2f12021df19a0210af55020bae4a01c0569e01b6bd7301a862d801a05233017bb535016aaadc0165cd22015e611e0154ba2a0150c2bd0142a01c01361c5401179dfa01142ac901108304010db1e500ffc1b100f8c1d300e948ea00c8002f00c4bf4d0090351b008aaa9c002e9c8c001a92460018edc9
  | 7, 1 => 0xaa4d9600a73cad80a6372920a5fd4bd0a56d3ca0a3e56dc0a3d78170a3a0eb20a2b6deb0a213c220a1e98800a183edc0a057bbf09e0ddd309bf90ec09bc05a109ab27d4098c9b0c094f637c0946662a0939443008c3dbf70888e3bd08854c760881a7540853e77d082ef6d907ccdbcb07b3e0e1079ca36f0791684707658c420758825b07486867070f36df06db28ad06d2358f06d1bb8e06c2c24006a2691b06968a390683b9bf06716fb10662bcf806541da2062c7ced06122d1f05f63342059437fd05904987057c9398055b819c05232be60519c08604b4461b04902534046ffa9e046b8b990462846804593065044e3202043a422b0435d9dc041ee061
  | 7, 2 => 0xf49b3ed0f4403280f1e9ee80f1875da0efe4c790eb7063d0eb6bbf90e9446710e80bd940e5634e50e43a6a20e35e4b00e1ceee20e1bd4710e1627570debaf2e0de4d9350de116c00dd917640dcd344f0dcc97c10dbb8a0e0db54d5d0da2b1e70d9b85550d72fed60d6c889f0d5c5ad20d56e9310d2299cd0d1c33200d0ec6e60d09b6710cd80b2b0ccc914b0cca6c940c9299040c7e686a0c69e3850c5eecb20c5b3b640c3074110c3033560c1c67350c17d9380c14031d0bed5ab50be38c2a0bd193c70bceed8a0bc5b1920bc548440bbe5b1a0bb340b20b8b0e8c0b7b83700b3bd35f0b39014a0b25b6d20b1dc31d0b1c5ce60b1c0aaf0b0a907a0ab26e6b
  | 7, 3 => 0x14414c1c142ef68b142254651409800913f56fbb13e6b45113e4fa9313cbdd4713c02efd13b3828113a02a30139576fe1378fea013542e031320ffba131eb4631310d67013104e3e12ee227512ede51712cceadd12b0e1e212a9869912a5a2b71290fbd7126851ed124c005912417e6e121c6f241214a72411f4329e11f1cac611e9d46811e6198e11b739e3118c6d4b1177e96e1156df611137879a110559af11049d2311047d6810d39a7c10c6c8df108ecead106b9ded10619ad0105c16d91050b23c102194a6102009520ffadfce0ff78bcf0fe9d3300fe923990fe8b24b0fe322b70fe0a3c90fd0a0680fc190ed0f8420790f74b3680f70f23c0f622ec3
  | 7, 4 => 0x19a5b2f319634af1195cd0e0193c58c3192e8ff218f91cbb18efbc2718e8dcc518d59c6418cb713918c24ac518b70821189e0f97189c76d41898448218869667186262b0184c8f1d1827b363180c0ed117f4a5a117db094d17d42ab217bdce1217b1f1c8178b0240178a8cba178524cf17375353170cf75717004fd616e4daf416dc168b16d2e2a516c0df89169be008168eee631681108116665e611643fc68163146201623658515f9144615f8bda815eb9de715d238ea15a7a03e159c49851547f0f5154374e01534abcd152eba00152170c7151966b914f84d5114f4850c14ee600b14e95b1614d3efc114c9f91c1489510d1482486114796bb0146765ef
  | 7, 5 => 0x1f31e4ef1f0750db1f0148f01eda98191ece94d51ec8f0451ec5ce601eb50c331eb2179d1ea79a7d1e8f61481e8bdee31e7a41f41e7338171e59f2fd1e4e94591e3338771e2b81f81e029f6a1df2f9b81dd634a01dbe30d51d6a3f0a1d63cb591d19fa711d0712211d03fdac1cfc844b1cd228441cc7c8331cc26c1c1c9601451c635de21c0a6ed91c0587e81bca2b5e1bbc96aa1ba28b671b9855781b86c8d11b62f1211b5b1f661b536f0a1b4f4f561b4d2e0f1b33d2a81b100c481af1175f1adcd8d11acca5451ac640e61abd45981a99b3b01a7367dc1a6279c61a4a58311a2ed9221a1161d719f9980a19f7817119e312b119bb0a5219b9ac9d19ae387a
  | 7, 6 => 0x247c1d46246d5146246af16a244b1e74244303e1242af49b24198d31240da03e240b993e24003a7923ef806b2377a26e23652a652360b948235f876f235b20ed23544b50235150cc233bba6f2323137a230a245b2304130122fa333822e170a222ddaa5122c75d3322b6541b22a86789227a6f7b225d6d8422478b58222a9eb021f99a2d21f680db21bcc22f21a11ebf217ed1962172f921213df3fd21168d9e20f9c3ae20ead85220e7c09220dd868720b7471f209f699f209b341020929279207c1dd2207aaf552072fcdc205668e02050554a204b7c99200566321fcf702f1fc5df381fb992581fafd28b1fa0183d1f899b8d1f4f2ca41f4bfe851f32618f
  | 7, 7 => 0x28c254d728a1510628a122fd289af65e28847b31287b48c8286eb1b62867bbc1285487992851f6ac283cc224283c2560281157182807a18e27f2a1de27eb520227e8cde227d4595427c1494827b9052627b0bb2b27928d5d278ed9b727803bb12775c2502766cbc827578c7127315921272d90a52720858226fe5fef26e6872026dc782526db16e726d1fdce26d16d8726c225bd267441d326610e6c265ae116264d9ef0263ecc1d2633b3122622611b25fb507f25f4784625eb9a4f25b74b9d25af2e38258d00d9255afdcf2541d71c2536382b253321d425307645252e6b47252ace4f24ff83c524f1dc5024f1545524d7235024bbb10a24acbcd4248f3700
  | 7, 8 => 0x2d8da54a2d8519242d6737792d6425a12d5aa1e22d1f6a402cbcf1b62cae01982ca964f42c9a07cd2c8a7e982c859eb52c6c1d782c49f7382c2ef9582c1d61e42c15a4272c05d5ec2c04fb872bdfbfb52bda3aec2bbec7382ba985782b9e69762b8a005e2b7011ad2b641aa62b5e2f732b4a67242b30df8f2b2370f12b1af56a2b1a89b62b0169032b005f242aebd8952ae19a892abadf3a2aaddf2f2a9d5e432a1a75d52a18bc2f2a06c5c129fc7cac29e9720629e4b49c29e1521629e0f8f929dde4ea29bfeb8b2983a40329806f7f2937d70b29306ede29306c5229226b2b291b364b291addc129075d6529074e2328ee7bac28e0dbc828dcd10128d47546
  | 7, 9 => 0x31f969af31f8be9231e1805b31d896dd31c5f95531be48a731a90c40317d56dd315ba3473129be583128face3125b6a330fba6b330f5c3a230f54be330ddba3b30dbfee430cac62930b048b030aa5b1b308dad5e308b31713080456e306ba75c3061d0e7303829303034778f3030a1ca300af95f2ff9a9f22ff8c49f2fd1a6292fb394d22fa944772f92ea922f8b99a82f72c5d72f524f062f51c5b52f4f2c872f3534182f2a05992ee6632b2ee50d122ee2c5372ed837492ec2c9162eb8f6dc2ead9e002ea80e0c2e9159ed2e8c827c2e8533da2e7d27512e6cc0122e5048382e4bc83a2e27fb172e2172702e196d912e01c2cb2dfc0cfb2dd6cdb12dadfd89
  | 7, 10 => 0x366d91a3366c27213663af7736630869364f55343644a8993615883d35f6330a35f2780535b24c7c358b58c3357e5b7835688f28356630b2353c3e9b35182d8834da4a5434cc37d734c74b6634b9271d34b0b91034a54c10348fba6c3484fe043479248b347272a93470ea1234621497345ab6b3343d7c9a3439a32634191187340ebf0c340bdd7633ceb9a133ae898633ad471233847d60336d1fb1336a91f4336854df335fc523335176c4334d7ffa3345dec2333ffd88333fa7f232fffb6932f9421c32f6837d32ee024532e7cd9d32d86cf432bc1e1b32babb0c329fceae329df22e329723353241da653237ea39323564fd32283a8131ff734f31fcfd09
  | 7, 11 => 0x3a77a7e63a6091883a351e7a3a2974f63a237a9a3a1daf9939fe99d339f5083339dde1c439d9d41139d4a2d839bb85c73976f1273959a06c3945fbd83942f8b13939be7b3914cc8738e8d0c638e503bd38d1c5e038b940fe388dcca5387d5445384d475f382b2f2c382357cc38230e6f382272fc381ed65a3818861138141c3437eba1b037c4f35537b97ecf37b8de1537a309bc378256ef377f3dd7377cebdd37785ac537655f2b3764abc9375dd30e37384d79372e9e203727079237260f2737252b123721e5d33707a3cb36e3ee5536ddb69236d1a85536c5c05736bd354736a1c90c368ddbe5368804e836832b3f36813e75367bd8c9367bd5a1367b195c
  | 7, 12 => 0x3f8d70433f8884653f8661f13f71f78d3f58e29b3f54890f3f352b7e3f271ec03f188e033f040b1a3eef05493edd20b13ed921173ecb64fa3ec7cbd73eb2da7b3e7193903e42aae83e3caa643e388fa63e353b343e2e68c93e19bbac3dff5e2d3dfe63583df485a33defe9833de6270c3dd43aa23db62f8d3db0fb5e3d91b2913d7d9c223d5c11793d54e7363d3116a83cf455673cea84683cb809353cacf2c93ca493633c7616033c6de4bc3c5a9c083c4f379f3c4a06d03c45b6fb3c40272c3be521223bd3b1b33bb957e93b975a7e3b8b3e883b89719a3b7611f43b732c4f3b6129333b59c75d3b3aabe03b32a6d33b1beba93b15cef03ab3211d3aa23161
  | 7, 13 => 0x4342faa4433afac8432737bc43235a90431a8b9e43164cb6430ba75e430b878542f8206b42e325d342c9976b42c452e942a8beae429baed942939bb44289efda427d6dca424790db42416ab5424029f6423fd83842390775421f6a9d421d704742060b3c4204150341f714e341eddf3341dfcd5141dd776b41d70fd741c0898641bce28241b57cd041b17a1b41ae0cd7418fe8c3417f5507416c57794166633b41616b32413d61d54118cf4941150fd740fecad140ec63bb40d3633140b9d1b140aac3c4409798c340916fff40609e85405c72af40597b054042f87c403f468e4037d83e40025f133ff940e03ff4f1713fec1a613fcbd8653fbee4763fb36560
  | 7, 14 => 0x47f8846947f2a15e47f19e5947cb85e847c6721f47bd611f47bd3b0647a80364479aff9a476761ac4761d006475281cd47527c72474ddcff4746f1df4742122e472a0e544710e93846d709c246bf85b846bf028746bd83d34696ca85467c0d4f4674c8174656b54246532160464b421b4643b872462c94804614153745f284a145d70f9f45cd93b145ca95e845b30bca459b9c31455b36a5455183d5453cafa8453170f545310aec452f7fa84515633a450719f445016c7844e2ab7344daa0ad448907254486c548447cae2c4454bc154449a12344406b3c442f2d3f4411d3544400a10a43cc42b443be691143b050ca43922edc438ff80c4364f08c435aad05
  | 7, 15 => 0x4d3bd9974cfbbda24cd7340b4cbfd03b4cb4ec5e4caf83244cac3a044ca07d654c5640964c45d5dd4c458ebb4c449a034c320f414c2f4baf4c28b95f4c13de654c0f58644c0be7bc4bc27ff84bba1dda4b62af0b4b48f0e04b44aac44b28d3ed4b1100f74b039d2d4aee731c4aeb48004ac50d6b4aab8a754aa96ee84aa64d304a9c7b754a94fee94a8a1a2e4a805c0e4a591ae44a40c3c04a3a8c794a24277f4a17822a4a0d72d64a07067a49cbd7b449cb09b749c3a7ad49bd4d0b499c14ba498e2b36498b9cf6493096ec492e9173491e39ea48e1b96548d7b8bd48cecad548c74cea48b04f14489e4bf8486f84c2486e3407485ee39b48571b9b4836b4d4
  | 7, 16 => 0x52ac70c7529562f85294031f52784fde525f5ced5227dea5521bf6f4521be0d551f7e0ff51dac19851c8d3f751bab62051b8a3e251b7c11d51a3bda1519d93dd516679c85160ced05152bc35514e10fb512f59645111597b50e2f9cd50c2a58750a3872150872fcb5057ae63504788ba50249eda4fe8276a4fcb43744fca809a4fbf97464faf28a74faac7224f9f60904f6ee5f94f6636d14f5fcdb84f4137c84f253e954efac6a64ef40d344ee8c38a4ec8ec124ea1777b4e9076554e6caadd4e538ab14e51b73b4e41bcd54e145f7e4e04bd664e001b4e4decc0684dd8727f4dc417684d5fe5d14d5c64084d5342344d4b17094d452e0a4d41e1464d3c0733
  | 7, 17 => 0x5811dc8557f5176d57f1230f57f05dae57e3e09157c08a3757a44d24579fa98e5799db1157369af1571756cc56fecba256e6f74d56bd23cc56a225f55660b1255650c0c7564df06a562baab155e7b6fb55e0fee355c9fa5555a6e0dc558baf5a555d455b55556c76553faee4553f9697552fd42c551230a254fa724954cfc47d549af0bf548f93845475acee546976595465838f54636e935462412a543de53e543737fa541cc958541af3ee540c80ef53ea50ba53d3ed4a53c2127853b00f5c53acb38153a96e5f539494c4537b357c537591185369a7b55367643c535b62e8533f04fa533e82545334e5fc52fccad652de3fa152dc31de52c8ee1052c344ae
  | 7, 18 => 0x5c9eb7b45c8efb585c78d19a5c7063e05c6c839a5c4d3a2d5c4490c35c3ca27a5be5380a5be318415ba815635b995bdb5b8ad8485b6971c75b65e7945b60eb4e5b4339b45b353beb5b3217845b2506e05b106d935adfdea85adfb81d5ade381c5adca7ad5ad962665ac7c3ef5ac5c4bc5aab344b5a6e9e215a6303935a52fb2c5a3d778b5a376bf65a34b43a5a3002915a209ca25a1eb2b05a1e64dc59fcda1959fb845959ee1aa059e62d8259df902159ace6b0599852c1598220e7595aeaaa59565f8f5952f57a594eb5f85944895559336e0259281fb4590c6faa590a0afc58eb116f58bce3f258a5211e5874138a586d7726583ad9c0582fccb25820a4d6
  | 7, 19 => 0x613cf1af612d549b610f31ef6102b49560f6c74260f25ca660e916ca60c72cc660a38f91608f9fc26068ee2e60658b226045c53a603d10296027b2cf60147445600b537460098afc5fea928f5fb0e82d5fafeab15fabe3a65f941f8d5f8deb0a5f85c6445f65205d5f5021b95f401b5a5f34f3355f2b84b65f263ee25f1ac61e5f00db325efd28235eeb489b5ee5b0ae5ebb67595eb2743b5ea0d3125e97472d5e9266fe5e69e00b5e691a375e6133595e49d7685e46acc75e4157175e39bed85e1a9ed15deeb3765deb5a555ddd762d5dd8ed375db7feea5db78d085d364f065d301c7e5d28837b5d1eec9c5d12de995cf8ddff5cf5c9795ce68c4d5ce1188a
  | 7, 20 => 0x687a5d5768709d11685cb3ee6826d7d168187d3667e0104067df3f5967deba8567c818c367c3e56d67bd3bc767b8fcc467a0eda36724af5766f70e3c66b6914466b5d97066a94fe06678f1276650d9cf6624c5676608539765e486f26595d671657df2bf656c7a10651d05e964f9c4af64d9fbad64d8cdf564c5929564bfd7aa64953b1b647e610c6469f7f464619bf4644d32dc6410b2bd63e121ac63b72208638f11ba63872edb636d4a066330d8e263084a9d62e0ad8a6296aae1629193a56279f2566271ed77625ddaa3624e99c56244de1d6236d6cb6234fc5d620d8c2e61fd8cfb61fab75361c75d4c61bf121c61a9c79c617f97b4617c0ceb6146f84a
  | 7, 21 => 0x6c88a1836c882f616c85368e6c8034fc6c6e31e06c664da06c5c1e9c6c3dfdf76c38737f6c2724436c18682d6c15acfa6c078c5a6c03ff156be60f586bdb10326bcc73d46baaea216ba5c1466ba158a86b9e1d9d6b9ba2696b75171a6b557c446b31f1fd6b2edbd56b1e7dcd6afe796e6aded9726add85e16ab65bef6aa1f2d76a7c179d6a6cff866a50a6676a4456fe6a2118036a1d6d566a194cc66a0165cb69d7d48769d5591d69b6178d698f0750698cf8b4697308a86968ca95695f9e4a6959f25f694608fc69371e0d691c13a7691ae16b690b72746902d62b68dff21e68cbe10768c98e8868c8685b68b3157268ad254768a770b868a4d7e1688b67e1
  | 7, 22 => 0x70fc661870f8a88f70f0cd1070df7a7e70ddb04470cb594d70c1669b70b91f1770a45a5c7084f16970700af8705a9587705a67847059c24a7050f831700daf1c6fed8a206fca302a6fae515f6fa1754a6f8de9936f8c8fca6f88c93c6f76106d6f6f8c736f5099bd6f1f82ce6f0ac9e86efde6bd6ef53d666eedc6ab6eeb1aa46ee949b86ed7fdba6e904fff6e7252a16e6ea3746e64e7736e63b54d6e5fdc2d6e3e1b486e28e1806e1a5c066e0e48506e0a03796e073a896e0167f06ddb3d356dcb4ca36d6fb2026d5aafc86d52ecea6d28bf6b6d2730ba6d27179e6d207bff6d1a2faa6d0976cc6d07ac776cffa9be6ceeeb8d6cee2ca46cca795f6c96ba4d
  | 7, 23 => 0x75e10c9a75d607e475bdc22c75b41d86759ba8f1757b427b7569150c756021ee7556b955754cf2ed753f3bf1752b9340751c01a37509b92374fb0b6174ef5ea374bca6b174a807d1749cbb5a7454f39374356447742c2cc37427944b73f33d2273d981e473a7ace573a2c0b67399610a73846ad473826f8173811ae573789424736bf9a97350610b7346917b733623767333af547328086d731e119373111db072f7b9fe72eb8b7172d58b9f72cbac7672c602c072aef5de7297e21c72887589726bf8e6723ff5f47236e774722145807216262a71f6489771f038d871da7a6e71d5e1df71d25de071c33e6a719d73f27194813271947caa716a600d71178186
  | 7, 24 => 0x7bf5e4527bbe07de7bafe2927b75248e7b725d927b724d977b6123ed7afc5ae47ad1fdfd7ac1bb6f7abe60707aa039ff7a99baca7a848a557a77e5ad7a7350337a6bd4a37a65bb817a5ee85d7a13668f79e918fe7996322a797f6a027969ac33793a94e27923efa57918dfa578d40b8078c280a478a2755d7895d19378815f0678649f7878544fc1782e41c1781cd5727818824b78176a4778163c8d78102505780946f277fe526377f1432377ea602e77d3126577cfa2d277a3d3327799c31a778056e9771338d57712d80d770a27ec7700f3ac76feae6876ed9b5b76ed383b76ec276576cc313776a3cf857644d38a7641cd4076386188761e768f760a4378
  | 7, 25 => 0x81a557408194aac78110ad8a80f5208a80e21cd680cf09a480b2960480a5aaf8802b24b08025060b8015395e7ff3c8af7ff279927fe4cbc07fde89317fd09ba97fc2e39b7fbddbb17fad7ceb7fa99b9f7fa033db7f90ca977f9027a87f8bcac37f4aa3967f3bd5027f2d26137f01d4017efc88f07eefbb447eeeda127ed439fc7eb288987eac3af47e91b32b7e749a127e6926327e64bfff7e61a3717e38a47d7e14f8d07de8c06e7de4a8b57ddd74117dc0d9077da76db17d978a497d7ee5d57d5cc7cc7d4e3ecd7d48aad87d44f29c7d3dce5a7d2bd44e7d1242987d0176fe7ce4567d7cc77d147cb6a0637c9cb9027c8956cc7c84e8077c692ea47c0843e6
  | 7, 26 => 0x876484888754dc3a8738d0358646a3a8863e55bb862ee1cd8616dd0085e46d0f85c8ef9585bc18e385b1906185aaa8b5859de3538586ec2f856caf4f856c0a86853681ab84f3a3e484ebdf2084aeea27847e249784745de584706c2f84634f1d8448f0218443c1c9843f30ef842a67518420b998841ae6f683fbf64c83f1de8983e778cd83e201db83d6039583d30fb583a0a94e839f1cf68393e388838639b08385c22c836d8159834cff2f82eaa06c82db924682d4795582cfddd782bce2ea82b4e41d82a79e0282a40f4282a0a5cd826247e0823d71fb8237060e82332a75822cb1088217bcd081f48fca81eb8bae81e1a51081d5407081b4fce181b4f33f
  | 7, 27 => 0x8c2f30e48c2a2b728c200d098c1648998c00c5668bfff0f48bffe6cb8be31f4c8bbc7e3a8bb896518ba201d68b9acf048b90c8548b80dd8b8b6ddcae8b6606b88b62e42a8b55b4928b49d7fd8b43606f8b40623d8b2baffb8b1474218b124b708b01a2988afbb3008adda8ce8ac3337b8a7bb39c8a48575d8a319f478a2641d78a093cff89d0627889a0e89b898a8a0a8987a095895da1b2895d958989496343892609d88901543b88e3b4d688e0429088ada20e88a94dad889ae865889184d18867d58188392d6d88137b138803aa4487fd5bd787fa359487f609b987eaf21387d4615b87b8629587a88903877cfac6877a402187772c9e87750d638771cddb
  | 7, 28 => 0x9144407a912ea3c7912b4be891282eea9114757f910378b990d76ec990cf43fa90ce47de90a9dcc79092b3a0906923d890516c74904e883990496aa99040c77e900d2dd58ff8c4bd8fdd1f9a8fcceeb68fb74d3b8f8a1f0a8f768e7b8f74b1fb8f68bf158f612e6f8f4c7f738f0c38638edf9b238ed082648ecb14188eb9d38c8e9c27f88e8d6b408e47c2598e336ab88e2e049c8e1f01a08e0d3d198da34f8f8da1737f8d89fad98d714ddb8d67e7008d4163d48d38b92c8d288d518d1ad4d68d0d6dc48cff2b388cf3ab0f8cd8c9c38cd128ca8cc22aa28cbd8ee68cada8398ca74f088ca31ba28c9a3c978c8836f78c85317c8c6b6add8c5a245d8c54ce90
  | 7, 29 => 0x962ca9319625db159606cd5c9600df6d95f0c3de95ef952595e532ba95df9cd99570ff399561a89295367806952fa94e950489d794fd1efe94fd1ae994f67d6b94e7cbb794d4db7594d015d394cac80894b3b8b2949c807c949847e19488d4d6944d5a599448cecb944537fc943d6c42942dcecc941ca2ee941b830294183754940d266e9404ad3893fdb9db93d8a29c93be62a493bdaab393bd061093b9b37f93affa6e939830d8937e4a1c936af7f2935529eb932ce098931f175492d90ad392d7faf092d5093392c4503892c0370292ba77ca92b2d857929f13b69257f6cf92519f679245f3b39238cd52922f4f4b922a4c8b92069c559206680791dbd052
  | 7, 30 => 0x9a3079749a2e88599a189b1c99ff561e99d86f3d99b3705f9997dc6a99971e039994e5f3999219c4998a4e3c996b8830995f93b3994eac02993a42ea99314c7f991f80c5991e1c04990942c298fd343798da5c6098c3090198b3a1dd98b031eb98a04f1a98961743988ed190988693469873d0f4986ecdd19869840d98274bf39826c9f69805d95197fbfdf497f5cd6097f2bd3b97ef572597cfe6b897cb1e4597c6aacd97c3145497be5b3d97a02f16979a1798978705d29786fdd39782624f97820a6a975cfe459724bbae9701ea0696f73e9996dde1ff96dbc1ba96da8aaa96d2c84f96d1eb4596ad8045967f84a0966684399648bc409643ec3d9633d323
  | 7, 31 => 0x9f9207949f83b0019f80c7a69f7ea1199f7c18969f774fc09f774d219f75bedb9f5f5ee89f3d21139f2269149f2250da9f1a56549edbb6c19ed8afb39ed7abdf9ed41d539ed10ad89ecb6db69ecab7009ec3831f9ec361859ebe8e299eb945639eaa53289e9768c89e7bca129e63c0919e5677459dfb713b9df9cae89d93986b9d7b95059d750f4f9d6b20c49d51689a9d2554539cfd31fb9cd6c0c89cc7cbb79cc332399cb06eaf9c2a07829bff7bb79bbe73419bb5650f9b9120009b8ae39b9b6add619b6acce39b50f2079b4e3c859b2734ae9b2658139b24dfaf9b11eefb9b068ec79ae6baa79acc0ae99ab7a3a09a91edc19a85bea49a78d5209a6d42ff
  | 7, 32 => 0xa445cd1ba444af26a440cab9a417a909a40d109ba40b51f2a4077c7aa40742dca3f4ed17a3ed6193a3e59097a3cd363fa3c4a481a3be13faa3a7f6f7a377b9c1a36c5929a34beb43a34741e5a33b7a59a3292f8ca3007260a2bf68b8a2a7bfaea2904d8ea27be308a2791861a26b5157a265ff2ea258ea28a23ffcf8a22b105ca212076ca200e24ea1e91c7aa1e3cd1fa1db6c59a174890aa1699f70a1677031a16651cca1649e54a1553658a142b409a138b1bca1339837a12163f3a0fe6c89a0dcb741a0cd5124a0c24b67a0ba0d73a08c63d1a08895d6a078ffeba066833ca06070bda044bd36a02cfc65a00b433c9ff9e94a9ff85a4e9ff2048e9f9660b2
  | 7, 33 => 0xa916fc5ca90a49bea903e65aa8fcd56ca8b209aea89fe98aa884229ca85e271ba85cfe15a83453eba82d97fba7dbe306a7d80043a7cce589a7bea0e6a78c2139a776bd25a7610cbca7424909a73a922ea7389fd3a72266a2a719b3dfa70d8579a6f45582a6dff239a6dfec6aa6d7c0ada6d73421a6b27f6fa6b1442ba6b0facea6ab782ea6a67270a6a07c53a686c104a658f8b0a658cddaa6433eaea6359b34a6065364a5ebd305a5e7a40da5d6a2c9a5cadef5a57b93aaa50dfab1a50905bba4fb7e02a4ec9aada4d83195a4c641a4a4c3cf8da4bdf210a4bd4952a4b9c8a4a4aedc5da4abf051a49e2e5fa49420eca47edaa3a46a4ffca4664074a45e5e51
  | 7, 34 => 0xaf03aebfaef68793aecefdf9aec735f9aeb4e4c8aea69c47ae929545ae830086ae737f24ae5de937ae572138ae22036dae163ffdadedab5aadddeba3add0c521adb70c3dadacbb47ad9e6e2dad81ab2eace17abfacd29827acce24f8ac9b7a62ac8d4a8cac6bab15ac6371eeac597cadac46fb57ac3e15b9ac1f9ef0abeef0c3abcdda4aabb4145baba0ecc3ab8f8571ab81b068ab699512ab47c550ab45f594ab38ee70ab1bee62ab18f713aae93be8aad0809aaabd5db4aa9fed9daa9b4e2aaa98a20eaa5af066aa4a9c3eaa1a357ba9f04727a9ed9174a9d4e243a9b3d328a9ab6fc5a9a31762a9811645a97e2272a97897eda95dcb79a951e926a94c78c3
  | 7, 35 => 0xb3b2543ab3af387bb39ebab3b396fc39b391455bb38041efb3771490b359ae3eb3430025b33c71a2b33846beb31cb9ccb2e580d1b2d3dd7cb2c84635b2b3a7fcb25a2f13b2510211b241cc2cb23349c4b23123afb2213213b1f2fb1bb1eed1ecb1dbaff6b1cb238cb1c05f6db1b79905b1b11ecdb1a0fbdcb197aab3b19264f3b1809551b1692a12b15156b3b14ac45cb121d001b0f96e68b0e8bd91b0ad56fcb05578a7b04a042cb0380906b029981bb00d4166afffa87caff810b7aff2a3b3aff118acafdadf79afda6e59afd302dbafb134b8afaf6023aface793afa0b14aaf9803aaaf8711efaf7df278af734e11af6b4932af614f90af596ebcaf3ae470
  | 7, 36 => 0xb93cca26b933d3ddb9307575b92b8342b92736f6b9176b80b8fa71a1b8ecfab8b8cc834db8bf67a7b8b82d77b8b571b5b8a560e0b8944959b87ee026b8707390b869d37eb85fa1cdb81d35a8b80dae3bb7edbd88b7e8f329b7c92192b7bb2979b7b0dfbeb79474bcb78edef5b78e1ff2b778cfbbb776a485b757246cb7532201b7078f21b6e205efb6a4ef1bb6a4def2b6a07ee8b68bf37fb682e0ffb678b77ab66367f6b65841c8b637e060b5ffdb4eb5ffca51b5f0e7a4b5cffe8db59f6a6eb59d083cb576ce45b5651b66b562652db53db540b516ae73b4ff54d8b4fa7555b4c9829cb4bd89e1b4b51984b49b8226b457d53eb45779bcb455644db4536302
  | 7, 37 => 0xbd5063c5bd339eadbd302a97bd2d3e2abd1e62b4bd09cf86bd02e41fbcfd8514bcf0ead8bceef793bcc0e22cbcbb153dbcaf334fbc8076ecbc5cc1f5bc45a1b8bc442b1abc31745dbc1f7ec0bc0632f8bbe49681bbde8f2fbbd7c1f3bbc184b5bbb15464bbafb0f5bbaef544bba768f7bb998eefbb984937bb92ffdfbb8123aabb7a059bbb690eecbb6183f2bb610a53bb574400bb354a2ebb2323adbae5c74cbace0e70ba88c375ba840c1cba55d7c9ba4c41cbba3b8235ba346878ba269edbba1ccddfba1abf5bba194a24b9f27546b9f199dcb9ef58b8b9eb6842b9eaaab4b9e173cbb9d6dd3fb9c0a260b9b68c81b98a2ed8b96807a9b950fa22b94723ad
  | 7, 38 => 0xc2202a69c204c978c2020accc1ee443dc1e94f47c1b68b62c1a68b30c1965639c180f680c1712ee8c14b9bd0c12ae758c124079dc10976dcc105a7f2c104fe33c0fdad49c0d42391c0c8d322c0c30b01c0b8b823c0b2c94ec0a42101c0799467c052ab0ec0464f2ac0433aa4c039d04ac02e89b5c0044779c0034fdcbffe961dbfec9683bfcd7bf8bfb9f4c5bfb6a1d6bfaeaed7bfa8576fbf44992bbf3ac7eabf2cfe50bf20112abf1f43efbf07f09ebee5f249bee39277beda6ed9bed74ce8bed126d2bec957b8bea83773bea3e3f7be53be58bdfccdc7bdfad70cbdf5ef6abdd97462bdbc0ad9bdbad392bdabfe66bd9d7de1bd7cb1a7bd5e3df5bd51f874
  | 7, 39 => 0xc61fa833c61896e8c61539abc6072c0ac5f992c4c5e2fdb3c5a131b2c5924f48c587f044c574e3acc573872cc56f8aa2c567e2f5c54eacdac5451627c538b4f6c5370a06c521408bc510a00fc507f400c4ead1adc4ea6ae6c4e4c229c4dce3bbc4ca7388c4c7dad6c4adb45ec4a19727c498b9edc4800f86c47ac5c6c4552a46c453e731c4441e8ac43fcdd1c4395fc9c430b920c422a9fcc4217c1ac401addbc3e7cb06c3c017b5c38f06fac3885ea8c36f10aac358c49fc35393fcc3380cf6c3342998c33053c8c314c0d5c3058ccfc303f0c3c2f15af2c2ee1717c2e4fa1dc2e4b1b4c28d8c85c27db3a1c2683749c23e4c57c23db42bc2295a30c227f392
  | 7, 40 => 0xcb65ee61cb53c4a8cb526b92cb4a3c75cb38f1e2cb174e05cb10e7f7cadf65f5cadaa0a6cac74a1fca9c7988ca9b345cca8a5ac0ca88cfa9ca6f0effca5ee317ca5aabcbca481183ca402e52ca36f72eca2ed9aaca1b1713c9eb599bc9c80ed2c9c30f72c9a7f1a1c96c247bc9618bcbc95db551c934e6cdc91eac4dc910ed04c90a6f6ec902ab79c8cb63eac8c706b5c89fcf09c89be317c86cee37c84b4898c848dc7ec8383da1c8263f20c822a082c81cfb07c816a97bc815ec3ec810b0a1c80ead54c809945fc7ccd8a1c7ae841cc7acfcc4c76b8bd7c73f3204c72f3661c724712bc720e6cbc6fd4249c6c40bf9c6b6a2edc67e4a0dc679ecebc65d50aa
  | 7, 41 => 0xcfdcd521cfd64ddccfd4e4a9cfc73533cfbf9269cfb9db81cfb3becbcf8afbc9cf84e246cf6dc58ecf508103cf49ad39cef85b4ccef61654cef3967bcec97936ceadde0ace79413ace787eeece6063d0ce4ed4e3ce411fdace3d2434ce179f4acded8cc2cde03ab3cdc741a8cdbd775ccd9e00d8cd91c829cd7b1a29cd74bb66cd5ce9f0cd22ca48cd1b9846cd185292cd0b64bbcd060448ccf6ddbdccf04e97ccc4647dcca4d208cc7725e9cc6fd463cc6984d2cc5b6b4bcc457967cc2d6349cc2b6d61cc00869dcbf02202cbe4509bcbe292b3cbde156bcbdc946ecbcbfa88cbc07d98cbbae3c7cb8eced0cb8b57cbcb779264cb7448fccb705d7fcb6f4e46
  | 7, 42 => 0xd5700e78d56592cad5617cd8d5612559d52d509dd51f75c5d51b242ad519c844d5173b65d502d45ed4ea0417d4d501d1d46ea419d44dd4e9d43823e3d41e8538d3da6567d3af8af3d39faae0d3868acdd37ab611d36fc41cd35ff2d4d3202078d3163e4cd3080e9dd2d63a67d2c81712d28c2cbad279f976d277c3a2d2727a8bd27226c0d2714726d25f440ad24009e5d22bc5e5d1fa8119d1eeaff5d1ea94d4d1d5418dd1d2e95ad1bfc3ccd1ad4d58d18bb04fd176dc34d17670d6d1723e4ed1444907d125fd31d1251838d1233925d0ec31fbd0dfbe79d0c8331bd0b9ccfad0941dd9d0699af7d0611855d02f9445d022ca69d008f837cfe1a4f8cfdf3ad6
  | 7, 43 => 0xda19a262da18a675da06dc03d9ecc73fd9e8f72dd9de126ad9d5c2f1d9d20713d96a980ad9636244d94ef92cd94eca18d94947f4d92e7dc5d9207391d91fb578d9022fdad901dd2fd8ec6917d8dcb922d8a873a5d8864088d87e4367d8723694d8534408d84403ecd828fd7dd7fc9dc4d7de099ed7d5b4f1d7d3f55bd7adb87ad7a264bed79f52c8d79ac41fd7830a45d76de846d743b827d726f30fd71c14c8d6f091d9d6c1bd57d6b4b472d670d885d6560522d6272e25d61eea1bd610240ed60456bdd601f5cfd5db65ebd5d05dd2d5cfc34ad5c79e67d5c444b9d5ba4eccd5b94604d5ab314dd59b1c21d58e6228d584fa9bd583e6f5d572149bd5704236
  | 7, 44 => 0xde3fae63de3de148de31e3dcde047364ddfe2288ddf143ccdde76d57dde2f0c7ddc79eacddbf3ea0dd9d1daddd94e55cdd9086acdd85f206dd7bb30add5d5299dd3076e3dd200cf4dd1a19d6dd131c61dd1243b4dd0e70efdd07576ddcea2033dcd84a5adccf52a4dcb97b86dcb4ede8dc9b6d27dc9233fddc8f9b14dc8341c2dc6b04c9dc5f0bb5dc4ec60edc2e191edc299da2dc07128adbf9ca63dbbb6b46dbaddc7bdba9a144dba43849db99baa4db92a115db7f8677db7d7db0db7224c3db56ea42db56b81ddb4bc38edb232aa9dafc8ffcdafc3d1bdaf5c249daf150d4dabe7a3edabc67ffdaad9165da9578b9da80fdb6da68eab9da49b753da21ca0c
  | 7, 45 => 0xe3858706e37895dbe3743037e371915ce35b8220e3587f8ee32756ece310747ae30beea7e2fbe6bee2e309b0e2d3b84ae2d2e271e2b88cbfe2b4d9d9e2ae1f8ce2a51376e29814c1e28c34dde254b33ae1fc6072e1ee4aaae1b2312ae1af149ce196b27be177cdd5e16a250ce15b6b8ae157723de14698fbe1430925e138c8abe0f4dedce0ddc2a1e0d910e1e095058ae08afb25e06c2d80e025a2b6dfe5d65bdfdebe7edfd9c691dfd7371cdfcb211bdfb69fcfdfaaaf40df9da77adf722eefdf71b7b5df6a2d0adf608cb9df5945acdf575d0fdf567410df43a0e3df421012df0f2c1bdef346c5def2cf85deddbf48ded1f972de6b59dade69b789de410e76
  | 7, 46 => 0xe998b849e9763f82e9329dd8e927a729e9098a0ee905d20ce8feffc1e8ecd4bce8d7d9e8e8c4dc64e8c15cd3e8a0522be8604d6ee8602aaee85d9883e85b1eaae848c255e839504be832b51ee82654d5e8241e89e805f7eae7fcb8f6e7e37053e7d4cb94e7c53e7be7978be7e787bdb8e7653356e718f47de7056d71e6e154b3e6d39255e6ab3c5de6a1ef6ce69d68b2e68ba344e68ac00be674f5c5e64ea38fe6397622e62b225ae62a6f4be60ea079e5eb8390e5ba6a90e57a2233e5663a31e535ef37e5130222e5095ec0e4deafdfe4d18e72e4b95241e49264a9e48b9de3e44bae8be4497a4fe44291b5e43a6309e43178dce42d6859e3a45585e388994f
  | 7, 47 => 0xeeaac500eea325bdeea0a1f4ee6a4ff2ee5faa1fee5cd658ee4f13c3ee43ac85ee24b40dee1cf646ee121ff3ee0561c4ede1e839edc924c7ed9812daed83200ded6ec032ed5813cbed4b8663ed3a2753ed32cfb0ed29f63bed024d73ece07856ecdd5995ecd7fb35ecd79fc4ecd080b8ecce67f6ecc690dcecb02e4eecae7019ec960803ec79ea45ec748963ec5d6cb1ec4ec566ec475a7bec439118ec40fa98ec04afb6ec00b598ec00802ceba69c09eba574b3eb94121deb8bfadbeb58b999eb40ad5ceb2e6691eb0c230ceb07eceeea8b0154ea70f7ebea5c8ed3ea4ee0faea49d2d3ea48c333ea1adf1ce9db4514e9c5e798e9bf8eb4e9a4ae09e9a10952
  | 7, 48 => 0xf479d1bef46954d9f45c888cf450e9e4f449880ff4412351f4122668f40950dbf3f85accf39edd9ff395392ff38b176ef37a358ff379ffa3f37210d2f36248e1f3505027f3499f4df345ed46f3133ffaf3068502f2c61efcf2b8f7e6f29d93e8f29a45d0f28eb6d8f2859af5f277ae06f2658af6f220aebbf2143535f1f4a23af1ddf70cf1d6726df1c733e9f18de29af178de23f140d8d8f13e303af1323f98f11c57ebf10bb1f8f0eef721f0d7aa08f0d7398ef0cdd234f0c68093f0974358f06555eef05adeeff04a31b4f01ebe1bf0095acef004d4ccefecba55efd5a822efcdb424efbbeb09efbadd25efb8dc08ef59dff7ef407853ef1aa71ceee7bdd7
  | 7, 49 => 0xf932a3e5f922f2b5f9169cadf8f16067f8dbcb1df8d000fcf876b6b3f870af13f865d6aaf85a25f9f84beab0f8187669f7f8ffd9f7ef0d24f7eb04c8f7cc406ef7c0f4dcf7c0e2d7f7926d7df790dc89f76d3f3af739b7a1f729e1b4f72722b6f70b1bdef6f00660f6e21b84f6e01146f6d56a87f6d14185f6cb9ebcf6accfe8f68cd995f689cc95f685af1bf67ba259f66678b0f663edcbf650cdb5f64ae196f649b3bbf64029f5f6365380f632c59df5fdbe49f5fc693cf5ec84e1f5c1e1c3f5bc99d1f5a7d3daf59934b5f598b56cf573be0df566b958f537094af51abdeaf5057f26f4ef4994f4b015d9f4a9acc2f4a7a642f4a2ec83f48973a9f487d7a5
  | 7, 50 => 0xfd660c47fd5d6f50fd5bd256fd530c65fd25e068fd10abf8fd10313efd0bb542fcefbed7fcef9efefcef9b60fcdb0634fcce5404fcb0735afcb06e43fc94a001fc8f0305fc8b42a2fc76d98afc6bbd17fc638136fc4a8ea8fc4a7696fc286f90fc140678fc0bf24afc044777fbf7df86fbc9222efbb6f538fbaf6f80fb9e52a6fb8d729dfb6431e1fb4a053dfb48f135fb44f5d3fb34881dfb2e1c65fb0d4289faea439dfae810bcfabd3a3dfa9de92afa824248fa78fc6cfa73bcc6fa6c2883fa3ba229fa2932e5fa270ff5fa1f5c70fa00c6cdf9dced0ef9db1250f9d6c24cf9b99c5af9b10c63f9afb849f99b3916f9945c23f97e11fef950fc94f9357504
  | 7, 51 => 0xffd2278affa261deff65bcd2ff5a82e1ff2a254dff106978fef9f28bfedad864fed7c78cfea69554fe7d000efe6c91c6fe45399afdd6aca8fdbe9d66fdb5436afd8ce783
  | 8, 0 => 0xab9043a0a64cf170a643ae40a3be3dd0a08a04309fa9e2a09ebdb2b09b2d43709542e91095001250947f3830939c912092fa0fc08f86c7308c9408a08801c41087b44740872c606087082ca084ac7d9079868f00793278c07710613076a49b5075fa7be0644431b0617e63905e9753405e0a7e505bdf18305b520ed0577d0a305495f9e053e39f6050a336704cbdecd049d6dc80490464504237fd40414db550413f7c604131c0903eb217b030ff8a002f66af402b5d255028c0c57026d3d8302432c680238056b022687e101b0605f01a337ca018a738c014df15e01045c7a00dcdf5d00b084d1008213cc007314780037ac000018dd2c00173af1001054b4
  | 8, 1 => 0x16e7228116e6f00316e694f716db1e7416c7c6231663104316358f381586a71415801061154661ab151966b914b9c6cf148bf6d114556bda145042191420dcfa141ef26513e3525113b04710131c22af13104e3e12f83c5b12db873b12d6d08112808131127c0d19121bd8ed1211f221120851fd11d01b4311b5f32611a2a76411448ad510adc878107e8524104a35c010409b26103832a40fee6a6f0f1c1fb40e99d7590e73140f0e417f3f0e3bbc5e0de931140db4c1470d77857f0d5cb0470d2ca1b70d2c34290d1870810cffca580ce3a1940cd260b50cc041780cb92f6e0c5fb4c20c5049be0bb3c2ec0b7b83700b65a85a0b2a6ba20b2993850b172fa8
  | 8, 2 => 0x2239d34321f7581e21e7683221d7fc3b21cbe98421c9c502216ebe182163d27c2147529c211dff0c20e1de6220d7c70520b115b5209b60c6208ecb16203da2e61fef64261f4f14e61f46ec6e1ee4195c1eb12ddc1eae64c41e9935611e8d7e0b1e35f3271e32c8bd1e083b981e0782221e049b011d9b03cf1d90ce5d1d7eef7d1d625d581d2354dc1d1f1d641d068fc41c8006ca1bcc21c51bc10fb61bbb5a841bba68451bb8e8641b6dd3f61b3864871b2a1b441afb66c31adf64641ac888a61a9fcc221a83070a19f3583919c14e6c19ac1cc919678fbd195342a318d5444418a750cd1866b64a17f1950f17e28e5a17d470b81757bc7217419b011722cc2d
  | 8, 3 => 0x2ee6632b2e9f1a022e61ab732d4211c82cfe8baa2ce5cc8a2cb515d62c91b97a2c89ff622c7b3ab82c34a3f12c2ef9582b8df1b82b4356032b3a2f9d2b00ede02ab77d3a2a9d5e432a950ad32a6808182a60d84a2a2be57a29b4e674299086d829860cfb2971b804292a725a28ed15c028b524ff28aa56f72813a7c127c86ce027928d5d27738537275e4f8b2625bb48260a344226090c9525f302ce25ea6f8125998c78252a7312251dd74624eed12a24bd5bfd24b037eb2478b27c244f8538242c3cd824188f4423f3ea9723d7257f23cfd49523c969c6237879ae23725f63235b4fbf234e42d2231d76192300b10122e9eb6b22d0bd6922cc87d8226b37b7
  | 8, 4 => 0x3a8cdfbe3a5fe96c3a2fa8e23a2d2dad3a27b2b73a08e3e33a05752039e9825539d0ce2039c19962396c448c396050563953f46339126c7e38e097ae38c5fb0b388dcca53878c85f384527ab3827ee0d37d8cd5637cce80337b3d72f379886053751041d37256cb3368804e8367185c236013b2335f247c435c19ef134d0a83334a4f2d0347c531833fa85f133f2621c33d7e4a333bda9ef33b2cd64338d7836334f4752333fa7f232f9421c32b3359b32a2a9f7329a61ca328b6f773211652731e092cf31b3a4e731790a41316c405d31695f9d31608b223125f6f531068c8b30fcaa5f30fae6fb30270e302fc44b4a2f9ab8592f626d3d2f2a05992f24a9ea
  | 8, 5 => 0x44e8257944d5a8ca44c2b6c04493f36c448907254454d5ce44406b3c440db4fa4400a10a43e16da443df43f5437bd12c435d0258431eface42e6806942a55cae429993804279d604424029f641b954a341a420be41934a81418ae39e410dc2ff41040b2840d8975140d1e0f140b0974a408cc3d1406c6b6f4058195240233f1b3fcc2f563fc26b603fbee4763fbb860e3f1d96c23f15bd663f07f8873ed8eb393eb2da7b3e9dade73e3f71853e3944cd3d70ba303d454b8c3d1b38973cb865853cab3b713c8c6c9d3c7b23013c3cbf563c369c323c34df3a3c184fef3c1289173bd8e72a3bcf312b3b9177683b871b053b6c5e193b66303d3b38d1943b09f49f
  | 8, 6 => 0x528dd2c45289589652335a2e51f39fd2519ed554517b26a4516c8299515cf4cc5147c3295111f170508781c4502359955022823a4fe76c2e4fc6e7994faa22814f82f0914f7017184f55b1994f5220e14f3b7a584ee2bc574ebd91194e5a13424e476e524df4d97a4da98e344da8f4434d5761904cd27fc54cb984ea4c58b0ad4c45d5dd4b9c8d104b6004ef4b20205c4b11b40a4af599194af321db4a8961ff4a7a18654a76d9e44a7578f24a4f86e149e94c6949af714b496bcee649037f754900857748bed9b248b221a548a138c248938a1b4804d5fc47d8c4c747a9cff2474cb6fe47283cfd470ed0ca46f3dea746d85e8846332378453170f54510a4ff
  | 8, 7 => 0x5fab27c35f5021b95edbf8195e2a63615dfabd505dcec8c05d918e7d5d88d69c5c547b085bcd77f65b9baf7d5b0e05c35a9be19e5a6eefdf5a5e36e45a583a115a53c1d35a0e934059c56d2059c22dac595b672e591d08e258f1964858dd22bd58c6486f58c4358d58c343a458bb51985894d29f587d84c258683d9a5844edd05839cc95580f5fc257f7607057edc10f57e926fa57e6ca14578b0a86577513cf5760eeba5704611556f1b81f56bc30b756661e4755fee27c5594c6a35543815a5539458554d6727354d0b2f8549420bb5475acee543b020354314da953f6f41853f405c653cb4be35392afef537264d15351cf4e533f63ac52ec2ba852df7c06
  | 8, 8 => 0x6a8dd1136a8d91556a81586f69edbb7d6998abfb6941c9a76926c82668f6bca168a58eb2680069e867daac3967c29c5a678dbf05677f119867624c80670c5de266c6fe0366a25c4a6669df0d665d69cb665874d56615b0be65c7801a65a7f1b4656c7a106560d87f65266fab652528ee64b99d7b648737326462b50a646224386454f08e644bc5616419f8996409dedf6406c3a36403ded4638bafba6332ef67630997f962a76eed626d93cf626bced96267b74d62426211620e5e056203ae7861fd8cfb61d1a33761c86f056190b62a617824c86131a82e6105122060df28fb607c8671605a5510602079f2601d656c6008b47d5fdd36f35fd269615fb9fdae
  | 8, 9 => 0x777c8f86777a559477623a5776c3ecaf7668e6a5762ca41675ee6d4775b41d8675694a1874b36cc27492c59d744c5cc7743f0c277437bf9373e27d5573dc2e1472b0652f72903af67268cf16721f221d72018d4271fa139a71c8d40d71a5f2a17199ee9471892d89718778207179741c715c1a0770d44f52708e54b06f8de9936f4ece2e6f2fff5a6f2c5a3f6f1918b96ed286146e0f76f86e0c18906dcd902d6db70c7b6d6e766c6d6bf2f16d6be3226d29fdc26d257f696cfcf5106c9eb5a46c9564ae6c89e82c6c43af9a6c2e5f6b6c078e116bddf6566bdab1656b8e49d56b57cced6b4e73c46b4019296b122f7b6aeaedb26ae8ba686ae3be766ae257ff
  | 8, 10 => 0x84fd79cf84cf08ca84abef3184a2e5e68497328f848ab93c8454fbe9844c6c5984270551841cbc7d83a7478f839a5b0b8352c0a382abde0182a0e46782913f798206b93781ff527c8193b2e7818c5bf281893f6480cf09a48018c6d27f99ef7f7f90ca977f8214027f1115707eeda17b7e584fb77e2ce4147dfe730f7dac4b4b7d51b0c97d458f287d37e0817ce5377a7cbc0efb7ca5bef37ba95b5a7b8c35067b8a58867b7aea557b55b4627b493b557b30e2e57b25ee567b1cf2827b1107587af43a037aae34467a467e0479f3cd2a79ceb5eb79c4b23d797bf145793ff9c27908a88d78dbb97978bca7017859d3ef784884eb78166bf177ffe71077dded84
  | 8, 11 => 0x8fc696028fafd2ea8f9306d08f84cd5a8f63c2f08f46e4898ed411f98e8444958e7d50858e293e8b8e13d3978da4a0398da34f8f8d7205bb8cc7c5708cb9acb98cb225fd8ca1daac8c91e9898c7af5e38c28f02e8c1f5b428c02962a8be55dee8bdcf9e08b4f7ecd8b31208a8b0ee9708b0aaf728aafdb068a225a3f8a05908d8937e0ac8912d88688e3b4d688ad97d088abe5ba889f072c888972e9887f30c088553b9e884555a2883c425588137b138795a5798783d26c87669892873a0ad8871d45c08706f82d86fb144f86e8295986e1b17486bb7f7b869bb3fd866edea0865afeb9864bd7ce85f0f54b85b5c98c85af0ce385544cfb85480ab08514c833
  | 8, 12 => 0x9e3bcc189e27089f9e1348f79e0f73929d666ff29d5b89a39d43c23b9d40370f9d000b309cfae44c9cd4a2cb9ccc07609c8e39ce9c4f5c8e9c2d8d1f9b9120009b5afc4d9aba07249a035dad99fc660d99f9873899b818a899aa0465995c7e07993fb8ef990ccead98d8ebcf983eef029793c34c9778dd53975135ef97383e08972ac9ef96e546a696a5c512960fd34d95d4333995c6afa9956fbdb795341da3951e0f4d94fcd59894882bcd9476bfc7944f7e29942b14ac93f4781f93b962639379086792e90303929f13b69274875292575625923cdc0f920856149201b64591341b44912dd936910f0a6290a9c777906cd1d19035213a903509b78ffb3722
  | 8, 13 => 0xa874d702a8631b4ba84de9a8a7ed4b39a7cfcdd5a78fea8da7412e11a740fcbaa720db70a6efef84a6ec9d87a6c1f16da6aacc1fa6a32299a69e6a00a6763d97a62f3f7da5def07ca57cd773a569f1a2a55cca38a532ab16a52f10cfa50e5701a4f191e9a4c9dc0ca46e416ba46a4ffca4517c53a4289655a41dea36a3c24f95a3a58a7da36c5929a332df2fa315ebbba308f739a2fe22daa2f89961a2a63d0ca25bdda7a227ae5ca21581d9a1f99f92a1b2aec7a0f68528a0d3306ca0ccfbc8a0bf54d2a0b99c24a0926301a05d76a8a0120929a002903a9ff6874a9fb5a3069fa6f5999f9478ea9f8a30819f19213d9eff3b5c9e73fc739e62666b9e3d0261
  | 8, 14 => 0xb909d4f7b8e4649cb8c595c8b8472d5db7ca3328b7b85af0b73595dfb5d464eeb581cb06b5303672b4cd6360b47e50d6b4694caab4412539b3ede505b3e6f5b4b325e187b2c84d3db2acadb8b249daa6b2142c42b1f699ecb1eed1ecb183e53fb16a5c4bb0ef1484b0dea830b0d076d1b0a205ccb06ec013affa341aafaa3173af74ec45af4fd2d7af49d023af1d0939af19a873aee2f3eeae9922c9ae913105ae78da55adf24027ad4d1b5daca85e22ac08488cac06c499abc7857dababbe8faba741d7aba5264aab887303ab5c56b6ab4651e4ab1fcc83aab81ef7aaa63c4eaa242e2ca9fa4a78a9e68176a9136ef8a9100cf8a8ec3f60a8cb6c2ca8839fd4
  | 8, 15 => 0xc2bf3a08c2bcb9dbc29c82b9c2795133c26484bcc25cb579c2549a43c1f11431c177d48cc11c39ebc11744f5c0efa638c0d480dec089b454c0799467c054da1dc03029d0c02a8012c01ad720bff50283bfe5cb00bfe0fc02bfd55b2dbfb33fd6bf90143abf2edc2ebf100d5abee42264bed9bcd6bea9e6f3bea8bf9dbea81983be55b070be0d633fbde201dfbdd4b347bd87fe90bd4469d2bd392e7ebd2c63efbd0f9ed7bce2d9c6bcde2874bc873f25bc6a7a0dbc0a55cebc00cc2dbbbf94f6bb9df91bbb477f8abb3ae4b3bb354a2ebb2a57afbadf4a12bac8c868bac7849dbac284fababe7ac0baa06baeb9e80642b9b91e99b99334c9b990c0b4b97fddbb
  | 8, 16 => 0xd1b88831d175a1a3d1706509d154f218d128a8add08485e3d07e75c4d004750ecf881a55cf7084efcf6d155acf043061ceecdc4fced11fdccec360adce9ded2ece6ba23ace2cc8fdce234b17cd775941cc9ff8cacc8d94e3cc464840cbdc946ecb926da4cb4a3c75cb3e456ecaa1a423c9fd13e2c95bff45c9351a77c90a99a6c8e7d80ac8cefa8cc89c7f9fc8988117c888a0d0c85ea5f9c85a2fcbc848dc7ec801965cc7b25522c7a84479c75434cec6b6a2edc618f6e5c4f802ddc4f0e310c4c66b10c4abe8d1c4963d96c4776ec2c425493cc4214646c404dde1c3f62800c3da6541c3d7592cc3645ed2c34a362ac343b155c32b6756c31187b3c2c75249
  | 8, 17 => 0xdfdc89dbdfc383e0dfb3be4fde6312c3de545d02ddab8c32dd778287dcb44a84dc957bb0dc9233fddc887696dc8341c2dc6a7cd2dc6412d0dc480f84dc0f25badbf056e6dbd8b98fdbb64e08dbaddc7bdb975fd1db21a509db163872daff5757da905ee0da6a469cda6730a7d9dea1f7d9cab7a8d9a671bad99765f8d93e8c61d8929a8bd84e36bed840fac4d7fc9dc4d7a911f4d7852c68d697600fd6622fb0d64eeca0d647bc6bd63dda3fd61f7effd6011ce1d5efb305d5b97e78d5aeef57d58cdd46d5624fd3d537e7d6d511b8b5d4a39d1dd477408fd44210b9d413cdeed3ca01fad3833d98d2b3c9f8d2b297bcd2af81d9d28110d4d2781cf6d2244704
  | 8, 18 => 0xe8c4dc64e8ac9d5be89cf02be89c76bbe87f90a4e849cc8ce8439a10e8248a9ae815290be7d3c92fe79cd046e7752a62e770f61de70ad7efe6e7c04ee6e16d9be6d584abe6c87117e6be2f5ae6992d4fe69177c2e68af3d9e68949dbe64ef2dfe63c48d1e5ccaf69e57c90a2e540b076e53efb9de4de89a6e4dc7b0ce45822c9e4435d46e4308936e40b0684e3c15f9fe36225aae35fc063e348632de30425c2e3016284e2ec0fa1e2e760aae2d24b33e2bb72e3e2a2ceeee24bfa0be1f99565e1bfd48ce1adf2dee1a00835e17e6240e1597fcfe10b600ce0ef3a9fe0c0605de0afc56be0ad8df9e0a62c1ce0930053e08551ace084ee8ce01f4634e0152f3a
  | 8, 19 => 0xf5c1e1c3f578d744f5597891f547d686f5081779f4db16c0f4b962fbf49da91ff49958e9f419416bf410ce99f40d7125f3e69ccbf3d45af6f39b6382f3833b80f32f362cf269c5e7f2373414f227466ef1fcaee5f191ebe5f1874119f181eb93f1686499f1578a1bf146191bf109842cf0b02ae4f0a134cff08585f2f04a7ac4eff21729ef2b7e2fef10c195eece37fceea9ec6cee7f03d2ee453c81edfdd747edb29d47ed71a877ed4dda38ed28ea7aecfa7975ec723957ec5cb156ec43c939ec0f9158ebf55d91ebd223c1eb391cdaeb2631ebeb13f301ead14397ea9e2ce3ea88a74fea6ea30aea3d7e83e9e891b9e9a79f97e9763f82e97364a9e93c20a5
  | 8, 20 => 0xfffe3a8affeb6acaff8bf32eff53bb8dff29201cff10122aff08b58afef8b583fec75f9ffe6c91c6fe49a1c1fe3d5adbfe25f891fe07784ffdfe216cfdf1af4ffdc5851dfda2f005fd9a9d90fd02ae43fcf578c6fcd759f5fc8c8970fc4a8ea8fc42faeffc375eecfc1f0c10fc00e577fbd1983afbb4247afb974956fb8b5289fb7386a3fb60cfe1fb40125cfb16699cfaeb5780face7c7bfabfe53bfa660d3ffa577413fa379c3afa2d26f0fa17a253f9f8dd78f98a5095f976364bf9727d89f8e435c4f8e3b4b4f8154f0df7ca8876f7c430f2f7b9b46cf79cef54f7988980f741e94af6efe800f6cffd84f63f0559f63adbedf5ec84e1
  | 9, 0 => 0xfd8c2e70f9034649f8a07337f7c0f4dcf5c1e1c3e6e8fb92e0009cf6ddcf75e4d5db65ebcf043061c8e7d80ac1fff3ebc1d182e6b81f6c9eb1418643a85a4709a1649e549de1a317979e5bba95c6afa98aab6e5f807e4b48805f7c747c18378268906bd4672e5f966151ff5460f664b360d99f9b51bc40eb42e3220129120b7428166d1d2675dec5154374e00c6f8f7606379493
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x30840901c20c8202
  | 5, 0 => 0xc2a004080000002b0aa0102600c5200000000120040440712601030000000a00000013853008180084084620c5202c29804038810480c0080881800000090000001384504808000000480000009c228240e004044070a60102e34852010000001394320808000000500000009000000138831480c0000004800c5104002102000032040b1a40100e010520700000012000000240000004e14c0206000000120000001000000048000000600202206000000280000004e348020100102206000000270a60102e14c0206002022060031441000000048000000962988404000000240000004e1480201000000138041481c0000005614c0206
  | 5, 1 => 0x1385300818000000563041203ca190405803148080000004e21412070000001400000010000000480000009000000120000002728209018000000900000012004204231a2010163041203c0a084038530081800000018010510400000014000000240000004800c5104c220240400000028000000480144102a421040b803148000000004e344020200000012000000270a6010300080101ca108404000000280064880e5505204c29804060000002b1220101614c0206c298040c00000024000000480000009000000144110080400000048000000a00000014000000270242101c0500205c018a40000000028000000480000009
  | 5, 2 => 0x60484203
  | 6, 0 => 0x1802080000002b08a0902e4440205c22024040000002b1082902800000000000001200000010822010180000008c010a403083148032a80102800000090018a202000000271080901e20c520300000015413148140000005000c51040000000980314810008088180000009c018a408000000200000004800000010000001200404418000000490440202000000000000002400000050000000900000006000000280000004c0500205a0a1040b8810481720209020000000900080204000000198a621018000000ac60824078831480f088090080141105c298040a000000240042081800c01050000000a00000024000000280000009
  | 6, 1 => 0x208804078d100804006008300000000000000140000002708809008000000900100202000000240000002614c020580882402000000000000005314c42020020020e000000271020902800c510400000008000000280080883650c12020000000c0030041c0000004800c510700000012003244180000004800000090000001400000020000000500000005ca0824098c1048080000000400c520400000014003004180062883e30412036288240b8850481c000000480000005000000140000002400000050000000a00000012000000240080880e14c0204c420a409943048040060083000000090020020e0040441b0a6010280000009
  | 6, 2 => 0x14000000280000004801011030000001000000024000000562105204c60824060000002b0042900a1040203ca0824040032040b1082902000000090000001400000024000000540485201000000058831480f222010280080101c298040000000021826010162041202000000158831480c00000048000000a609804060051040b006290000000006000000138840480c000000480000009000000138530080c0000004800000090018020d88104810000000500101103c29804000000002b1020902001011060000000c00000028006008300000009000000080000002400000048000000000000008003004100000004e3006204
  | 6, 3 => 0x28220c0000001400000056214120500000013844048040000004800c010400000012000000280000004e3006204000000058840480f2a40102b0002200c68804000000002800000050000000900000015941048100000004e14c020400000010000000220220900c0485201000000040000002b00629020000000a00000014411008170042900800c51060018a20a0000001f1a20101614c0205c420a408000000240000004c0485201c60824060000002400400800010110120880408000000080000001c0500205000000158530080c0042081800000090020220c0030041f0a601000000000800000010000000272a2010000000004
  | 6, 4 => 0x12000000240000005304c02010000000c003144100062882000000090000000e000000260264900800c51060018020b8c1048071a401008000000000000007853008170042900e20c52020018020b80314808000000480000000609804038d10080400000048000000a000000100040441800000056504120300202204000000270a601026444020000000012000000280000001800000090000001000000024008088364041204ca182403853008000000005000c81028090a402000000271062901e20c520300000000004044040062883800841020000001200200403006290200000009c4082406c5104814000000500100107
  | 6, 5 => 0x13854008132040902800000050000001000000028000000563480201c29804000000002400000018000000ac29004038840480b222010261480201000000134130081400000048000000900000012000000280000004e35082000028220e0000000000000056548020500000012002144040000000800c5105c6900403802148071082902000c0104c4202407943048070a60101b14c42020000001400000010000000540485201842004000000002400000056344020100000012004004000000004e14c02050000001200200404000000480000006c22024060000002800000030000000800000012c1300804000000480000005
  | 6, 6 => 0x14000000271020901e14c0204000000120000002400000056154020300000012004204000000005000801018090840600000024000000300000005c428240f054108131062901000000098298a408000000180000004e34402030018020e000000280062883000c0105809004020000002800000056448020300000012000000100020882800c0106c420240600000025826010080000001000000120031441c00000056304120300000013901048100062883620c5203c298040a0000002b2820900800000090000001400000024000000200000009c228240e000000240000002314c4202c418a4060000000400808830000000a
  | 6, 7 => 0x140000000800000048000000a0018a20e000000030a60103000000090000001200314414006288380000009c018a400000000240000001e2101203000000100000000f0a60102d04c520500000014000000240080881000000090018020b94104808000000564480203c018a4000000000c00000048010110600000012000000280000004800000080000000c0000002400000036304120200000012000000271020901b14c4203000000120031441c000000400000002ca0824084110081000a20810000000900202203884148170a6010280100100c418a4040000000000000048010110200000015803148140062883e2105205
  | 6, 8 => 0xc428240b853008130a40100800000090008220200314418000000480000009002022058c10480c00000048000000900000015803148000060083000000090000000600000010000000200101105000000140040440f00629020000000a000000120040441800000048000000980a0040b88104814006288300000002c418a4040000001800628820000000ac428240a000000220a821020000000a00000012000000240000004800c510700000014000000240000005000c01060000000e000000000080881800000088418040a000000240000004e00c52000000001388504814000000000000008002022020000000f2020902000c0105
  | 6, 9 => 0x120000002b2020902e14c02018090a40200000024000000480000009c2900402000000240000004e5041201c420a40000404404000000480000009000000140000002708809010000000a0000001441100807000510000000009c018a409802148000000001800851010018a2098840480c0080881800000090018a20d844048080062883000000090020220c0031440000000050014110500000014000000100060083e51012040000001400200402022090080000009c418a4040050441800628808000000800000013803148170062900000c510400000013885048140000005000000020028820400000028000000500000008
  | 6, 10 => 0x12000000000000000e00c9201c020a400411008100000003630062040020a20e0000002800808818000000a00000000000000270880901800000090000001000000028000000400000009001082060000000c00000048000000ac228240e000000000000005000000090000001200000024822010080108100c22024040031441f10a09028000000400000014000000280000004b144120500000014411008140000002000000090000000f9430480a028010262041204c018a40a0000002a02209008000000a00000012000000200082882620412058420a4019430480d8260101e2041203c420a40000000024000000500000009
  | 6, 11 => 0x12000000100000004801411050028220d88414810002088280000009c40824078840480c0000005000000040018a20e0000002708a09028000000a00082202000000100084080314c42010028220f413008170a40100e0085201c298040b80514800000000400000009c600c4080000002482201016214120700000012c130080800000048000000900000012000000240000004800c5104c6880405011048070009100304c02030000000d8810480c0000004e14c0204000000120000002728209008000000a000000100040440c00828820000000a0028220c0000000c000000500000002000000018831480c000000290440204
  | 6, 12 => 0x14000000258260101e2041203c298040b41300814000000541504204001802080000002400000048008510100000012000000000000002614c02060018a20d8831480c0000004e2101203c018a40a000000240000000e00c520200000006000000240000004e504120300000000000000080000004e2101202000000138031481000000048000000900000014003144140000004e3041202ca1824060000000c0000004e214120500000012003144170a60100800c91010018a20e000000260240100e1101203c68804044110080400a0882800c510200000000003144180000004644062028410840a00404408008088300000009
  | 6, 13 => 0x14000000280000004800c5107c420a40a000000270a4010080000004c010a40200000024000000480101106000000140000002400000050000000aca08240200000024008088080000009000000120000002800000028000000ac688040784504814000000560085201000000120000002b0062900400c02040020a20e0050441c00600838000000a00000006000000270062901614c020000000012411008040000005614c0205a098a40a000000298260101e204120300202202000000140000004614c0205c2900402000000230a60101800000090028220a000000000062882000000010020220d8530081b0a60100c20c0200
  | 6, 14 => 0x158530081000000048000000a00000015853008100000004e214120500000006000000280000004e0484203c408240400000028000000500141107000000120031440400000048000000a0010020791100813182090080000009c2a804060000002400000048000000a808824020010040a0a82102800c010600000013803148130a60102e14c02060000001200000024000000480000008000000098530080400000050000000a00000013853008198a6210162041205c60824020000002800000050000000a0000001200100408000000540500204629884078810481000000056114120700000014000000180000002000c5106
  | 6, 15 => 0x8418a40a0000002a02429008000000a00102207802148070a6010080108108001902058c1048040000004800c0106000000140021040800628828000000400000012000000280062883e14c0206c010a4020000001000000040000000a0000000c000000271082902800c01040021020a000000000000004c04802010018a20000000003282090200000004000000140040041c00000048000000300000013911008140060083000c510500000013802148040000002601052070000000600000020000000140480201000000080000002b1a20100e350820000000012002004070a6010265101204c428240a000000240000004800c0104
  | 6, 16 => 0xcaa004019101880b1062901800000080018a20e0000002800000048000000ac010a403853008070880900800c010600000006000000172a0310280000003002022038440480800000048000000a00000014c531080b1820901e2105200ca08240600000028008288380101103000000080031441b006290200000009000000120000000c00808810000000aca182404005044140000005600852010000001200000027282090100000009c298040b885048171080901001411050000000c0000000b282090180000009c2202402000000000000003e0105204c4082407014008131020902000000092088040b884148000000004c0480201
  | 6, 17 => 0x12003144040000001e3006205000000120000002728209018014110580a004098810481202801028000000ac418a4060030041000808830000000aca182406000000260240100e34802016288240a00000020000000480000009c420a4018800880c000000180000009c29004020000002b1a2010080000006000000140000002b0a601028010110100000007883148080020881800c010360980405881048080000004e14c0205c808240a003004180000004800000040018020b80018800000000100000004000000120000002400000048000000ac420a409012008040080881e14c0203ca202409852008072a2010080000009
  | 6, 18 => 0xc228240a00000024822010080000004c89804020010440c00600838000000982a084080000000a8262902e14c0206000000138021480400000000010110300000011413148140000005304c0203c298040d8810480e0220900e14802010000001391100810000000500000009000000158530080c0000004800000006298840200000024000000480000004c600c4018850481e0a60102600c5200c428240a004044071020902000c9106c018a40a00000028000000480108100c808240a0000002400000050000000a0000000c00300410006288000000000c018a40a000000280000005000c5107c688040400000010000000480101103
  | 6, 19 => 0x9a098040a003004180000005600c5205000000080000002a0242900800000090000001180214804000000500000001000000158831480c00000048000000a000000120000002800000050000000000000014002144070062901000c01060000000000000024000000500000006002022020000002800000048000000700000014005044140060083800000090000000c000000180000004800c4102c29004020040440800000048000000a
  | 7, 0 => 0x14003004080000002800061050028220a0000000c0080082a1080200c010a4020000841000628836510120000000012000000158a20900000021030000000a0000002400840800000000a0028020400000008000000180000008000000140001840800208828000a101000000020010440400a08828000000a0028220b8c10480c00000036304120100000014000000240020080801411050020220d08038800000000180000004000000140000002400000030014810300200208002144040000002304c0202000000020003840f1020901000000090000000c0031040814011000000000a609804020000001b182090000000004
  | 7, 1 => 0xc680440a00018414000000000148104c298040000304408002008100000002000000000000002b1a8410280100104c688040400000026028010000000009c4082400000000280000001800c11030018a208000000280001080620062000000001200300418006288180100100000000120000002800600820000000a0001420600000028140310064041200000000120e00880328209008000210100000014000000240000000801441020000000a000000140060082801011062088040400000013222010000000009000000120000002800000030000000a00000004002004071820900800000090000c20b9110081400808818014c101
  | 7, 2 => 0xc2202402004044080000003800000060010020b48314800000708100148102c2a004010821080000000048000000400180208000184040009082000000090028220e4110080f2820901000c01020000000800000018000000100006102c418a4040031440708809018000000400180208003004141c0310000016102070044000000002800000020000000a002802080000002800000048000000900180206000000240040082001011020000000a411008140062882001001008090a40200304404002008080000006000000120000002400090820000000600000010000000140000000000000080000000e000000240000004e14c0200
  | 7, 3 => 0x641100800004008060006200ca082403884048080000000000000090000000c00300412024010080000008000000120e018800000000380000007000000020000001c00628828000000a0018a2099110080000050808000000900000012000000200000004800000020018a20a0000840c0000004800c0106000000100010440400000048014810000080209884148000000004e30412020000c20200314414008088280000005c298040000000018000000500101101000822020051040800628820000000880a004000000002b1a01100000c0107c4082400000000098003100000000070000000400104404008088080108104
  | 7, 4 => 0x18a20e0003840400000048000000000000002000000200000000e44402000000000e00000024000000000000009000000100032040c0000003000c81030000000400104410000000480000009000000120010440400000010000000900000013953008070062900640412050028220e000000030a01100001401030008220600018414000308100002103c018a4000040440c000000400000000000242080000002000808830000000700000006000000040000005000000060000c2020000000400000034210520000000014000000180c0110000000007c018a40a000084080000004800c01040002c2080051040f108290000000000
  | 7, 5 => 0xca2024000040440c000000080000007000000140031440400a2081000021040000000c411008000000001000000090000c208000000231062901c15042000018a2080000001800628808000000a6298840600000028004288080006104629884020000001e826290280000000002902094430080000000008000a1030000000c1200880000000028000000a00202202000000200000004800801010000000000314414000000480000009000000020001840800000028000000a000000099410480400628820010110200000015003008002c01100000000060000001400000028000000480080101c018a40541420814000000480000006
  | 7, 6 => 0x202204000000140000004d00c5200000000000000002800820820000000a0028220e0031441824051000000000700082206000000200000003e44402030000000400000020006408180000009002022078840480c0000004800c0104000000000051040c0000005000c11010018a20ac531080c2c0510000000003000000140001840b1a201008000000a0000000e0040440c0000003415042050000000a0000002800a4081000000030000000cc5008800006408100000008c228240a00314418006008180105107000000140000001b1a8410280000004000000120000001c0000000e404120000000014000384080000004e44c0201
  | 7, 7 => 0x628044000000002400a40820000000362814400000000100062882000000010b01c400000000281c05100000000090020020e00008414000000480000007c420a4000000000c0040081800c510200004202000000188220101000801040018020c0000002400000050000000900000014005004000020880800000000018a20c000484118a2090280000004c29804028420080000000048000000500000001503148000000003000411010028220e000000100000003e340220000202204000000280000001620c520200180206000584100000004e15002000000001200018410000000480000009000822040000001c0042081800c8102
  | 7, 8 => 0x2400620810000000a000000080041441c00000038000000784200401014008000000003620412000000001400314404000b08000148102c2a8040600000028000000480000002000000120030041b180310040500200c4082400003144100000005000c510100000014005404000000004801011060000000c000000240001081634842000000000188404808000000000000006000000139010480000000010480e200c408240a0000001c0080883000000060000000d85200804000000480000001000822060000002800608808000000a00000012000484128260102800021030008020b8c10480c008088180000005
  | 7, 9 => 0x28220e0000002b1803100048022000000001200540410006008280000009c018a4000000002000000048000000a000000158550080000000036350820000000008002004040040080800c51070029020400300414000b080801411050020220c0000002424071000580220000000003884148000000000000c0107002002080000001a0a62900500c02000010020200000020000308180000007000000000021440400000030000000300000012004144140000002800000090000000a0000000000420820580e200000000020030040c00000048010510400000012000084031020900000000060001420a0040440c00a0080e1402200
  | 7, 10 => 0x628044000005840800628838000000400000013083008000000005000000030000000c000000032220100000000060000000c00038408000000480000007002a0200000000280000004800c8103002a0208000000240000005001051000000001000018401802010000000004000000120000000800428808000000a0001c20b8530080000808818000a100000000120000001400070818000000a0020220c000000240000002d41052000000000e000000280000001630412020000000c004044080000000e14c02000018a20e0010040400000038000000a00000014000000080000004800000000018a20200038404000000480000009
  | 7, 11 => 0xc2202400000184040000005620c52020000000400300410000000300000009000000120000000400000048000e100000000120000000800608808000210000000002c53108040000004800000090019020400200408000000300002105208804060000002b2a8010004806200000000144110080400000048000e102c2824400000000240000005000841020019020400000014000000100041103000000140000001c00030820000000900100202000000080000004000c4102000000100040440c0000004000000090000000c0000000800808810008510100000010000000140000001800000090000000c00500408000000305806200
  | 7, 12 => 0xc200004044140000001800c0107000000100040440c8220101614c02050010020388414800000000400101101000000060050441c0003082800000060000000600404404000000500000003002802080041440000a6081e010520000298205941048000000004000c0104000000140000841200601000000000900000004c53108040080881000000050000000a000000258a031000000000500180208000184140000005620c5203000000080000001800010818004110300202206003144180000002801011020018020f88504815800110000040105000802040020040c00000010015010400004206000000040000003e2041202
  | 7, 13 => 0xc420a40000000010006288280000008000802080031440c0000003800c01050000001400048414000000400000001c420240600018414000000480101101ca0824040000001c00000028000000100014206000184061062900000000010000000a0010041000800800000000a0002420800420414000000330006200002a02000000840c00a00813000220000000014000000280060083800061030018020c002104140000004800c5104c2980400000000182462900000c01050018a20c0000000000090828000000ac228240a000184100000003800000080002c208003144140001080c2006200000000020000002400000010000000a
  | 7, 14 => 0x6000c40000000018000000400080101000000140000002800a60810000000a000000040031441c0000003000c5102000000120020040400a0882e14c020000000006004144140080881800000040018a20e0010441000200810000a1020018a2080000002400000030014c1030000c202000000080000003000c5104000000100000001000030810000000a0000000c000000148220100e204120000000006003044040000004800000020000000d013208080000003001401030000000c0041441000000028000000ac42024060000002400840828000000a000000050430080318209018000a104000000158c104804000708000000007
  | 7, 15 => 0x140000000c0040081800801010000000e000000240020882800000090000c208000000040000005000000080001c206000000148220100848c02000000000e0000001f0880901000061030000000f854208000060081e50412000020a20000400410000000500101101c298040a000000100080881e30412020000000400000028000b081801481040000000c0000840800050800000210300000008000000240000002800c410300000006000000280007082000c5106002022040010441400a088280000000001002038530080000000030000210300000014000084140001081000000020000000c00504414000000480080104
  | 7, 16 => 0xc888040a00000028000000200006100001002060040440c00000018000000600000002000000200000004e14c02000028a202002144040000003001411050000000f941048000000003000000090018a20a00314408000000463041201c420a40a0000000400010820000e100000000120050441c0000005600c520000000008000000280000002800c5103c018a400003004100000005000021040000000a00018414004288080006102000142060000840c000000561550200001002020000840c00000030000000a000000130440080000010818008510100000004002004040082882000000090000420385520800000000280000009
  | 7, 17 => 0x139430480f10a0902858c52000001420200000028000000380000009c608240200000024000000280000008000000120040441800030820000000a0018020200000024000000500000002002902060030041f006290000006104c420a40000000018000000180000009c4082405012008071082900000c010700000014000000200000002000000070000000d503008000000003000c01030000c2064110080b1082902800000080000c204000084080042082800841020020220200000008000000480000005000000040000001c00000040581220000000014003004140000004800000030000001000000018000000541504205
  | 7, 18 => 0x2c2060021041000000050000000a00000012002004140000005000c010200000010000000180009082800c5106000000120021041202629006550020000000006000000200000000000000010000000f8440480c0000004c150420000000014000000240000005000161000020220a0000002400a608180084104629004000000000400000048000000600000014000000280003081000000050010020b0140081710629010000000100202202123148000000004000000090002420a00510410000000480105104002022060000001c0082082000c5105000000120050441400a208080000009ca2024000000001c004288080000009
  | 7, 19 => 0xc003004140000004800c51000000000e00300414000000480000009002802020000000400000030000610100000010003144171062901801401040018020e00000024000000500000009a0210401943048080000004e304120200190204000000040007080000c01050000000c0000000c00a6081800c0104000802020001841000000040008410200000010000000242460100541002000018a20e0040440c0040080c1504205000000120003840c00000050000e102002022040000000c006288280000009000000100000001a0a601000000000900000006002144040080883000801000b180400002004040001081b000a200
  | 7, 20 => 0x18a206c510480000a2082000c01050018020c0000000c000000480000009c420240000000028008088100085101000000159010480000000048001210000000000000000180000005000000090000000e00400410000000000100105001002020002840000000028004010480a004001230080000208808000000984080400000000240000004b04c0203c4082406000000200000004800c5103c428240a000000140000004058c0200002002000002840c00000056210520000000010000000200000005000411038090040200000008000000180041104000000040040440c0000004800000090000420600000010000b08086900200
  | 7, 21 => 0x60000002400000008008010500100204003004180000004000021010000000a0000841182601010000000a000000158810480b2a201008001210500000004000000240001081000c5106000000120000002400a008180105107c29004020000001400a4081801081000018a2080000001c00000048000000900202203850088000000004000c01050002c2040000000c00000040000000900000012000000272003100000000060000000c000000232240101000c5105000000141a4208000000003404802010028220e0000001c0000004000c01050000c203884148000000004800c01050000001000000024000000100000004
  | 7, 22 => 0x1200404408000000380000006000000141a20080000000020014010100000014000000180062882800c0103000802060040441000000048000000a8420a4000005840c0000001800000060000000c000184100060082000000020002c20641100800000000180000008000000140000841400000048000000700182207802148040000003000c010400000010004044180000005000c01006298840400000000000000310440205c68804020000001c002008000000006c8880400000000280000004e344020300000004000000180084082801501040d100400002144072820900001011010000000c00000000000000480000006
  | 7, 23 => 0x10020200000027204010000000002000000080000001b2020900000000090002c2040002840800628830000000a000000140000002b10209000000a10500202204000000180000003000c01070010a2020000001800400820000e10220880404000000280000005000000080018a20200048410000000000000009002022020000002400208810000000aca182402000000280000005000801040020a2080040440800000030000000a0000420200000028000000500006101000242080000002400010820000a104000000120000001800030810001610400000015080088000000004000c5101000000120000002400628820000e103
  | 7, 24 => 0xe0051041000000008000000a001822060000001400208828000e1050000000790104800000000480000003000000158440480e1080100001011020000000b84404804000000480101101000000120000002720209028000000900000001803148000000001800061020000000c000000072a8010280006104c290040200000020000708242006200001002080031441000000048000000a00180200000000240000004000000060000001200000014004008100000006c8082400000184040040082605082000018a2080003840a02429008010110600000012002004040007080801411050000001301400803088090080041105
  | 7, 25 => 0x84000000005000c0106000000140000001c00a0081800000038418040a0000002400000050000000a002882040031440400808830010010500000004000000240000004000c41016098040200000018000108180041101c6082405852008040080881800000006298840600000024000000480085101001082058d42080000000048000000a000000120000002400600826154820000082202004204100080881801011028018a4000030041c0001081801001050000001206008800004208200085101002022060003840400208820014110700182204000284100000001000121040018020441100800006008300000003
  | 7, 26 => 0x8220600000020000000380000008000000120000002b0062900314c42020000000a0000002400000030000000a000000060000002800000006210520000202202005404100060080000000060000c2080000841710829000000000800000014000000270062902e21012030000000e004044040080880e2041203609804020001840c00000050004110100000012002004000060082018022000000000e0000002000000028000000a000042020003841000000031044020000000005884148000000000828022000000000c0000000800a40800000000a00100202000000280000003000061040000000a00000017106290100000008
  | 7, 27 => 0x1000000000000000262041200629884020000000c0000004000000000000000400000028000000480000004000000120000002000000048000000a00004207443008000000000001011020000000c000000280020880e2101202a098040a0000001c0003081000c51060018020e0032040c000000080000009000000120000001800a20808000000900000010000000280000004800c81030000c20300300800000000380000009070044000021040c0000005634402010000000c0000002000000000000a1020001c2060000002720209006404120500000012003144180000001000000040000000c00008410000000400141105
  | 7, 28 => 0x14004044040000004001011020000001508300800000000380000001000000140000001c1c05100000000040018020c0000001f0a601000014c10100000012000000270062902e1141205000000140030440c0000004000000080001c2020041041000a0882800c51060001c202000384080000003000000090000001400000004008288200000009c8082400000000271a0110000000007000000120000002800050820000000a0001c20395400800000b0810000000a000000120031441b2003100634402010000001200000028008088180000007002022060032040c000000000080101000000120030041f0062900504c5205
  | 7, 29 => 0x298204000000200040082000000080001c20200000018006008200000006000000120004841000000048010110300290205080488032880900000c51050000000c0050441c0000001b14412000000000a0001840800030818000000900182206000584071a01100000000010028220a00000024000000300085101000000140000002000428808000000a000000120000002400000040001610400000012000084000007082001011010b210400000000140062883d00c5200629884020000840c000000480085101c408240400018400000b081000000050000000c0051040800a40820000000a0000000600000024006288200101106
  | 7, 30 => 0x120088000000004801441040018020c000000280000001000000050018a2030831480000010818000000200000015014008171020902800000020000c2060040440c0060083800061030000001400520400000708180002102002022020000000000a0883858022000000000e0a0088000060083e20412050000420600404404000000280000009a098a40a00200414000000000140100000000120000001c00000050000000900000014000000180000005000000070018a206000000280000005000000090000000e00000024006008280041105c018a4000030041b2820901001411050020220400000018000000100000006
  | 7, 31 => 0x18820785500800006288100000009000000140000001000000010000000620880400000000180000005000000020002c2060000001400628838000000a0000000c1601880000050808010110462804400002004042c0110002806200000142040000000c1c011000000000a0008220200404404000000200000004002882040000001800628820014810300000012c531080c0000004800000092088040a000000280000004000000080000000d89008804000000380000000c228240a00000018000000400000001001802040000002400a20820000000900000011891008158a621010014c1020000000e00214404000000200000006
  | 7, 32 => 0x1922020000002400010828000000ac6880406004144100000000800c510500000004000000020a821000000000900000008000000240000003800000070000000c000000240000005000000050018a2020000002800628838014810400188204000084100000003000801050010a2020000001b2220102e21012030018a205853008032a2010180101106a820a40000500402028010000080103000000120000001710209003000620000000014003144130a60102c00c52000000000a0000000800070818000000600000008000000282403100048022000000000200000024000000080000009c420240400540410006288261101201
  | 7, 33 => 0x2000000240000005001001040008220200000024000000480000005ca1824059010481400840800000000000000002005004100000004800c11010000001200000020000308180002103000000100000000c0000005000411050000000c0000002800000048010410500000012005044172a801000480620000000002000000240080881000000060018a20a000000132820900000000080001c20200300410000000480000001ca082407800188018a031000580620062804400000000240000004838062000000000e000000280020080800c5107000000140000002400000020000000800000014000000298a0110000016101
  | 7, 34 => 0x1200000008006008280000009000822080004841400000048000e104001802020000001c00a0080000000090000000c000000232220102800000090018020a000000180020882650412020000c20800300410000108180000003c020a400002144040000005600c52000020a20e0000001c000000480101103c4082401852008040000005000c51010020220d483008030880901314062000000000a00008400004288080000006c808240000000020000000500085101002802059110080000a608180000007000000140000840320209000000000a00000008000000140001080800000090028220e000000170a0110000105104
  | 7, 35 => 0x100000001000628818000210000180202000000240000002001501040021020a0000002800000050000000100280206000000200005081800c51048218040000000004000000180000008000822040040440c00000050000000900024208000000170a60101800000090000001200214404000308200101102000000120052040c000000380000005000000140000001c0040882800851010000000580214804000308000141107000000140000002400000008010810500000014000000180000004800000080010020b082108140000005000c0105c2980400000000280020081000000050000000a12314800008008200000009
  | 7, 36 => 0x802040000002800000048000000a0000001000000028000000480000006000000140000001800a00818000000600000014000000280001081e204120000000013012148040062883800c01050000000c00000005826010180000007a818a4018520080000000008014c102001802080000000b0aa0100000401000000001400314410004008180000008c2a0040000314414000308265041200000000120030041c0000003c15042000001c206000000030a60100001081000000001400000024000000400000009c2900400004044040000005000c510160980405054108171020901000c51040002c2060050040b224210000012100
  | 7, 37 => 0xc420a4018831480c0000004000c010600000014000000240000004e4406202000000159100880000000038000210200000010411008140000002000000080000420a0000000b2240101e11012030000000c0051041308809008000000a0b0244000000002400000018000000909014400000000200000004b0084200a22104000000000c0040081800c91010000c2040000001400000050000000900000004c531080800428808000000a00000010000000098a011000000000a00100202004044100060080800000090b0144000000841310a0902800000030000c200003144040000002d04c0205002002080000002000030828000000a
  | 7, 38 => 0x140000000c0000004048c52000b02440000214404240710000000008000000120000002400000040000000a0000000d941048040080883414c5200a0180400000000080000005001051050d210400003004180000000000021000020220216314800004288080006104628144000000001728609010580e2000001420a0031440800000056210120200000014000000180084082e21012000018020b850088000084082000000090000001200000010006408100000006001082060001840c0000004e14802010000c204000484000000004800000020000000d084148031a20101000c510100080207802148071020901b0002200
  | 7, 39 => 0xca182402000000280000000800000070001c20ac010080000840824048520160980406000000271020901e504120300000012004044180020880800000066001440000000024000000200002103001802078831480800000048000a103c49884020000001c0000001000000080000001400310408006288280012104c010a4020000002800628828000000600190206000000240000003800000020000001400008404006008362105200000000120000002b18031000000000982a084000000001800828828000610200014201503008030880901000000090001c206003144140000004000c51040001420a00000000008208200000005
  | 7, 40 => 0x18a20c003044080003081800000040028220a0000001000000050001210000004206000000280000001000411010000c2040000000c00000008000000600202203803148000080880800000060018020200504414008088180000009001082060040440a0a8210000141107c28244000000000c00000048000e100c2202402004044040042880e35042050000000c0040440400640810000e10500000008000000142462900000c01040000000c000000240001080800801050000001241100808004208100000003000000000004841400a208180000004002022020003840800a0081800061000000000c16314800000108100002103
  | 7, 41 => 0xf8530081434801000000a10100000010000000240062883000c01070000c2080003840c00000048000000000000014000484000000001654c0203000000158d10080c000000500006101000000120000001800000050000000a000042038554080000000038008010000000010003144140000005001411010018020e003144140000002000121000000000e0000001f2860900801011030000c204000000200001082b04c02028090a4038810480a0a601000000000a00210200003144140000004000801030008020600000024004008080000002002802060000002800000000000000a0020020e00314414000b08000000007
  | 7, 42 => 0x108208000000170062900634402020000000e0040441000a08838001610000298204005004080000004800c01060000000785420803282090100002104002082080000002000000023148420500000010002004040000005300022000018020e0000841000628820000000960980402000000200020880e14c02000001c206000284140005081314c420100100203951008140060083421002000000000c000000280062882000c51000010020385300800000000480101102002902060000002000030818004110100100202000384080080880800c81030000001395200814000000542041200000000000000001f088090080000009
  | 7, 43 => 0x10a202000284130880901800000030000000d854008000000004800000016000c400c1300804002088080101102c298040a00214404006008200002103000142080050441c00000038000000a00202202000000240007082800c510100000013900188030a6010000000006208804038440480800070808000a103000000144110080000010816340220000202202000000248220101800000090000000c000484000000003e44c0203001822020040440b1a84100001081040018020200000020000000080000003000000140000001c000000500000007000000120000001c000000380000002000000120000002b006290280101103
  | 7, 44 => 0x202202000584098042100000000090000000200100414000000500002103001802080020041000070810000a10200202204123008000000004800c01060000000200018404000908263440205000000100000001c0000003000c41010000000c000000280062880800c01050028220a000184000000004800000020000001000000010004008180000003000000100000002800a40820000000a0000000c0003840c00000020010110300000014000000271a20100800161040000001000314400006288200040104c2a004000050441d904210100101106001802020000002800000008000000ac80824000040440800a088280000003
  | 7, 45 => 0x1c207083148140000004800c010700000006000000040060082640412000000001400000018008208200000009ca08240000000014000000480101101000000138c10480c0000001634402010002c200000000040062882800c5104000000120000002000000008010110160980404000000231020901000411010018a20e00404404000000500000000001002040000002800070820000e102c2aa0400000000240000002800000060018a20c000000240040882c1100200001822060001840c000000180002101000000060000001c0000005001401010001c2080000002800648808000000a8418040000314408000000080101103
  | 7, 46 => 0x2c2020000001800000050000000a0018a20e00300404000000300000009001002060000000c00000056214120500004208002004000000004800000070001c206003144000007081800000080000001200000024000b08100101101208804000050441c000000400000006000000018031480310829000000000ac2a104000000002800000000000000a002022060005840c0000004800c0106c018a40a000000200000001c1504200000000120040440c0000005000000040000000c00000028000308200000003001902060000000c0000003634842050018020200200400006288300000003001082060001840c000908000000009
  | 7, 47 => 0xc208000000280000002000000090028220e001044168262902800c4103000000040000002800000018000e1030018020a0031441f0a601028000000100000013911008072820900000c9101002902040000001c0000004000000080000000d013148000003082000000050028220a00514404000000400000009000000138d10080c0000003000161038018a4018910080f0a601000000000a000000060000001000000010008010184108400004004140001081000000090001c2020000841400800820000000a00100202000000240000004e3041202001002038d1008080042880801001070000001200018410000708100000001
  | 7, 48 => 0xe000000040000003c20c52000000000a0000002800840820014c101c420a40000314418000000500000002002a0208000000140042082644402000021020800000027202090000000009000042000004841000000040010510400000004000000000000002800000002088040388414817102090000000007000000120001840b08a0902801401040000c20a00400400000000500041103000000060000001800000030000000a00202206000000280000004e21012020000000c000000280020880e5101200a82004000000840400000020008510100000010000000240000004000c51070028220f8d420803004290080101105
  | 7, 49 => 0x18a2080001840800000010000000000000006005044140000004e24402010020220400000028006008300000009002022020021040c0000005000000090000000a002004030880901000000080000000e0000002000000050000000500000014c02008000000003800000090018a20200300410822010190440201000042020000000c00808808000610200100200000000040000005048c020000000000002104140000005650412020000001200000024000b081800000000018020a0000002210011000000000a00000000000284080000004800000090000001200000003006290000000008ca18240416300800000000500000008
  | 7, 50 => 0x14003144070003100651012000018a20c000000240000004800000060000000e003004140040081801401010020a2080000002000000056504120000000011014008031020900000000080000000e00000028000708180000009000000120002840400808808000a104002022060031441c00000030000000900202204004044040000003405002050018020f88104814000000300000008002002018031480000a0882800c01050028220a00000024000000080101103c420a400003144140000003800c5106000000000000001800400808000000200000014000000100000004001411070000000800000008000308262041200
  | 7, 51 => 0xc0103000000140005840c000000481802200001002020000002800a608180000003000000100000000800000038000000ac608240388414814006008000000007
  | 8, 0 => 0x80040040000820800000000900000014000000180062081801481000000000a0052040000600800000000500188202001004080000003800c510000000008000084040000002800411000000c20400000004000000500002101000000140050040c0064081800000010000000c00000004000000380084103000000020000002000050800000e1030000000c0020040000000038000610200000012000000140000003000c01000000000c0000000c00a2081800000050002c200000000040000003800000060000000c00314414000108100040101000000000001840c0003080800000020000000c00300404000000280000006
  | 8, 1 => 0x2902000040440000808818000000400202202000000180001081000000030020020a000000180000003000000060000c2020020040000000030000000600000002000284080009080000000010000000e0001840000208808000000700202202000000040040080800401000002c2000003840400000040000000a000000080000001c00000020000000500000014000000080000004000000070000000e0031040c000108080148102000042040001840400000008000000800280200004104140000003800c81020000000200038408000308000000005001082040000840c000708100000006000000100005840800200818000e100
  | 8, 2 => 0x2982040021440400640810000000a000000020000001800000048000000a00108204004004140000005001501000000000c00038408000000400000009002882000000840000a0080001401000000c2060000000400000030000000800100206000084000000005000000010000000a004004000007081800021000000000c000000240000000800021030000c204000184040000004800000060002c2020000000c0000001000021000000000400540400000000480000006002a02000053040c000000080000007000000140000002800000008000e1010001c2020000840c0000002001011000000000a00400400002088180041101
  | 8, 3 => 0xc000000280000004800000000000c20a0000001800000028000000a0008220a005004000000003001411050018a2040000001c000000080108100000142040000001800070808014410000108200004144000009080000000060001c2000031040400070800001610100080204000000180000003000801030000000c0000002800000030000610200082204000000100000000800c01000000c200003104040040081000c0100000042040000001c000708100105100000802000032040c0082880000c51030028020400000028004208180000005000000120030041400050800000a1030008020a00058408000708180000007
  | 8, 4 => 0x2420a0000000400000048000000a0000000c00000014004008100016103000000080000001400840800000e1020000000e000000080000004001481000000000c0000001800010808000000900200200005044140003080000401000000c200000000140000001800061050010a2020000840800a6080800000050008220000000008006008180000001000000020000002800000028000000600288204000000080000003801401000000000a00000004000000300000001000000080000001800000028000e10100004200001004000000003800021000000000e003004080001082800161010000c20000038400004288080000008
  | 8, 5 => 0xc200000084000000002000000070000000c00000014000108000000005000000040000001400a2080800000060018a2020020040000000010000a1030000000e000484000000000800c010300190204000000180000003000000040010820400400400000b0800000000a0000000c0010040400070810000000600000008000000280000001000c010000082200003144040000001801041050000000e0000840000000030000000a0000001400000010008408000108100000042060000840400420800000610200100206000000080000005000801050021020a000484000007081801401010002420000000008004208280000002
  | 8, 6 => 0x8000584000000004000021050008020a00000004000000300000007002a02000051040400000008000000300202200000000040000004800c1103000000100000001400000028000000300024200000000240060080801401000000000c0000001c000108080105100000000100002840000000028000000100000002000000180000001800061000000001400510408000000080000001000000000041041400000008010810000000002002104000000005000121000000000c000000240000004800c010200014202001044080000001801011020000000e000000080062880001041000000001200000014000000180000009
  | 8, 7 => 0x82204004044080001082800c01000001c20a003004000000004800c010200000002000000180000000000000050020a2000000000c00000008000e103001882040000840000050800008010200000002000384080000003800000060018a200004144140020881800000010008220200000020008088180006102002022020003840400000038000a105002882020031441400a80800001610200182204000000180000002800000040000000a00000024006008080000007001002000020040000000048001210000000008001004000009080000801050000c2020000002400a4080000000050002420a00000028000b0800000e100
  | 8, 8 => 0xc000000040005080000841050001c20a0000001800a008000144100000000020004840000030800000610000000014000000280003081800000060000c200004004000000003000c51000002c20000038400002088080000002002022020000000c0003082800000020000c200000084000000005001051050000000a00000018000000280000006001802000000000c00050828000000700000012000000040040080001481020000000a0000001000a208180000006000000040000001800090800000000100004200000000280000000001051000000420000000014000b0800000000100014200000000140007080000c0103
  | 8, 9 => 0xe0040041400010828000000900202206000000080000002800000020010a2020000001c0020881000000090018a204004044080000003800000060000000800000028000000300000001000000020031040800a808000148100000000080052040c0000000000000010008020a000384040007080000000060000000c00304404000b0808000000a0000000000000028000000500000003000000140000840800000028000000700210200000000240000002800411010018a200002104000080880801081000000000a0004840000000028000000a0000000c000000140000003000c41030029820400304404000000300012100
  | 8, 10 => 0x18a206000000180001080800121000020220a0000002800000010008010000014206000000180009080000000020021020a0020041400030808014c1020000000c00058400000308000000005000000080000001c0000001801441020000000c0000001c0000001800c4101000000140000840c000108080000009000000020030040800400808004010200180202000000180000002800000080000001000000018000000480002100000000000000001000828800014410000000014000000280005080000000010000000a0000002400000048014810200000002000000080080080001001000010820a0031040400a008100000001
  | 8, 11 => 0x822000000000400000038014c101000000120000000800a00810004110500288200005044140000001000000060000000e00500400000000080040101002022000000000c00000010004010000200200000000280020081800c5102000000140000001400010808000a102000000060000001800010810000a1010018a2000031040c00000038014c101000000100000000c00010818000000500000012005104000062880000000000028020000300400000000400140100002802060001840c000000400006101001882040000001000628828000000900000014000000080080080000000060000000c00000004004008000002102
  | 8, 12 => 0xc0000002800000028000a10100000006000000040040080000000000000000c0010440000000008001610000000004000184140000004800000070000000a003004000000002800021020000000c0000840000a6081800021000000420600000010006288080000002000000060000001400a20808000a1010000000c0000000000840800000000100000010000000140000000800841020000000e003004040000003000c0100000822040042040000808810000000a0000000c0000001400600828000000300000014000000180001080800c5101000000140052040c0000000800000080000c20400000024000000000104100
  | 8, 13 => 0x20000001c00a40800000610500200200000000180020080800061020000000c0000002400000010014010300000014000000140062081000000050000000c0001840000000018000000100000014003004000000001001081000019020600000004000000500006100001082060000001c0009080000121000001c206000000180020880000000090018a2000031440c000000500000000002802020002840c00820800000000900000014000084080082082800c5102000000120000000c00a80800000000200182204000184000005081000061000000c2000000840000030818008010000000012000484000000002800c0105
  | 8, 14 => 0x2902000000840c0001080800000060000c2040030440800a60810000000a00208200000084000000004800021010000000e0000000c000108280000007000000040000001400a8080001501000000000a000000140001080001081050000000a000000140000002800c11030000000c0000000c000000200000001000000140000001c00820800000e1000000000e000184000064081001481000000000c002004080007081000c81020000001400000024000000200101101000802060005840800200808000e10200000002000000140003082800000010000001400048400008288000000004000142000000000c008008000000005
  | 8, 15 => 0x242000010040c00000040001610200004200000000180000002800000010018a20000314400000b080000401050001c20000314408000108000000006000000020000000000000028000e1050002420a0054040000208800000a102000000020001840c00030808000e101000822000020040400420800000000a001882020000001000a0080000c11010000000200000004002088280080100001002060004840000a0882800121000001c206000000140082880000000030020a20000000028000b08000000005000142000005840000030808000a1000002c2060041441400000020000a1050000420400000020000000500000007
  | 8, 16 => 0xa00000020000000480000002000000140000001c0000003000021000000000c0001840800828800000000100298202000000240084080001401000001c2000000841400000050001210000182204001004140000000000801010000000600000010000000000000001000000140001840000828800004010000000004005204000001080000000010000c2060002840000030808000000400000006000000080000002800c51000000000c0054040000010810000000a001002040030440400000030000000100280200000384080003080800841030000000c000000040000000800000060000000e0003840400010800000000a
  | 8, 17 => 0xa0000001c0000000801401000000000400000008000508080080103000000020001840000000010000000200080204000184040000002000000060001c202000000180084080000000060000000a000000180000005000000070000000400048400000b081801081050000420a0000002400a4081000841050002420a000000040062880800000060001c202005004080000000800000030000c200000084000000003801001050002c202000000000000004800000050000c2020000001c0000000800801020001c2000001841400000030000000100288204001004000040080800000070000000a00000004000000000104100
  | 8, 18 => 0x600000008000508280000002000822040030040800000028010110200280202004044000003081800000020000001200018400008008000080100000000060000001c0000004000000070020220a000000040003081800000040002420000000010008408280000007000042000000002000420828000610200004200000484140000001000c01000000000e0051040000000050000000a0000000a0000002000a2081800000000000000a00008414000000500108100002a02000000000c0000003000c8103001082000040040000000020000210000200200000484000000004000c01030010a20200000018000000280006105
  | 8, 19 => 0x30040000000008014010100202200000000080000000800121000018020a0000001400200810000e102001082060020040000010828000000800024200004004000000003000000050010020a00000004000b080000000070000000e00048414000708000000005002902060000000c00010800000e1000000c204005004080000005000000010001c20a00000014000000380006102000000020001840000000038004010300080202000000180060881000000070020a2000000002000420800000a1000000000c0041440000628800000000a000000100000000400050800000000a000042040000001800000030000000a
  | 8, 20 => 0x1000000050000c200001044080000005000000090000000c004044080000001800000070000c20a0000001c00a2080800c51000000000a0000002400000028000000a0010020a00000004000908280000006000000100001840000000038010810000280202000000040060080800000060000001400000018000000300000001002022000000001c000908000000008000000040000840c00000038000210100080202002004000000002000000070010020000048400000000280000005000822000005840000628800000000900082206005204000080881800000060000c2000000000c0000000000c5105
  | 9, 0 => 0x20000000000000000000000280000000000000000000000c0000001000000010000000200000008000000180000001000000000000000800000000000000500000000000000000000002800000000000000600000004000000080000002000000000000000000000000000000300000004000000000000000000000000000000a00000004000000000000000
  | _, _ => 0
def widthAt : Nat → Nat
  | 3 => 40
  | 4 => 49
  | 5 => 58
  | 6 => 67
  | 7 => 76
  | 8 => 85
  | 9 => 76
  | 10 => 67
  | _ => 0
def NN : Nat → Nat
  | 3 => 1
  | 4 => 33
  | 5 => 281
  | 6 => 598
  | 7 => 780
  | 8 => 359
  | 9 => 25
  | 10 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 2
  | 5 => 129
  | 6 => 1261
  | 7 => 3281
  | 8 => 1342
  | 9 => 37
  | _ => 0
def facts : List SliceFact := [(Restriction14.dom, Restriction14.roots, Restriction14.goal, 9), (Restriction16.dom, Restriction16.roots, Restriction16.goal, 8), (Restriction22.dom, Restriction22.roots, Restriction22.goal, 8), (Restriction23.dom, Restriction23.roots, Restriction23.goal, 8), (Restriction34.dom, Restriction34.roots, Restriction34.goal, 8), (Restriction35.dom, Restriction35.roots, Restriction35.goal, 8), (Restriction37.dom, Restriction37.roots, Restriction37.goal, 7), (Restriction40.dom, Restriction40.roots, Restriction40.goal, 7), (Restriction41.dom, Restriction41.roots, Restriction41.goal, 6), (Restriction12.dom, Restriction12.roots, Restriction12.goal, 5), (Restriction13.dom, Restriction13.roots, Restriction13.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 339, 9, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction14.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction16.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction22.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction23.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction34.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction35.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction37.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction40.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction41.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction12.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction13.lower⟩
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
private theorem tagChecked_336 : ∀ i, 336 ≤ i → i < 339 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 3 336 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 339 → dat.tagsOK i = true := (range_split (range_split (range_split (range_split tagChecked_0 (range_split tagChecked_12 tagChecked_24)) (range_split (range_split tagChecked_36 tagChecked_48) (range_split tagChecked_60 tagChecked_72))) (range_split (range_split tagChecked_84 (range_split tagChecked_96 tagChecked_108)) (range_split (range_split tagChecked_120 tagChecked_132) (range_split tagChecked_144 tagChecked_156)))) (range_split (range_split (range_split tagChecked_168 (range_split tagChecked_180 tagChecked_192)) (range_split (range_split tagChecked_204 tagChecked_216) (range_split tagChecked_228 tagChecked_240))) (range_split (range_split (range_split tagChecked_252 tagChecked_264) (range_split tagChecked_276 tagChecked_288)) (range_split (range_split tagChecked_300 tagChecked_312) (range_split tagChecked_324 tagChecked_336)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → dat.check 3 i = true := z3_0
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
private theorem z4_24 : ∀ i, 24 ≤ i → i < 33 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 9 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 33 → dat.check 4 i = true := (range_split z4_0 (range_split z4_12 z4_24))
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
private theorem z5_276 : ∀ i, 276 ≤ i → i < 281 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 5 276 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 281 → dat.check 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_12 z5_24)) (range_split z5_36 (range_split z5_48 z5_60))) (range_split (range_split z5_72 (range_split z5_84 z5_96)) (range_split z5_108 (range_split z5_120 z5_132)))) (range_split (range_split (range_split z5_144 (range_split z5_156 z5_168)) (range_split z5_180 (range_split z5_192 z5_204))) (range_split (range_split z5_216 (range_split z5_228 z5_240)) (range_split z5_252 (range_split z5_264 z5_276)))))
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
private theorem z6_588 : ∀ i, 588 ≤ i → i < 598 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 10 588 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 598 → dat.check 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_12 z6_24)) (range_split z6_36 (range_split z6_48 z6_60))) (range_split (range_split z6_72 (range_split z6_84 z6_96)) (range_split z6_108 (range_split z6_120 z6_132)))) (range_split (range_split (range_split z6_144 (range_split z6_156 z6_168)) (range_split z6_180 (range_split z6_192 z6_204))) (range_split (range_split z6_216 (range_split z6_228 z6_240)) (range_split (range_split z6_252 z6_264) (range_split z6_276 z6_288))))) (range_split (range_split (range_split (range_split z6_300 (range_split z6_312 z6_324)) (range_split z6_336 (range_split z6_348 z6_360))) (range_split (range_split z6_372 (range_split z6_384 z6_396)) (range_split z6_408 (range_split z6_420 z6_432)))) (range_split (range_split (range_split z6_444 (range_split z6_456 z6_468)) (range_split z6_480 (range_split z6_492 z6_504))) (range_split (range_split z6_516 (range_split z6_528 z6_540)) (range_split (range_split z6_552 z6_564) (range_split z6_576 z6_588))))))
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
private theorem z7_696 : ∀ i, 696 ≤ i → i < 708 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_708 : ∀ i, 708 ≤ i → i < 720 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 708 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_720 : ∀ i, 720 ≤ i → i < 732 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_732 : ∀ i, 732 ≤ i → i < 744 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 732 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_744 : ∀ i, 744 ≤ i → i < 756 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_756 : ∀ i, 756 ≤ i → i < 768 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 756 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_768 : ∀ i, 768 ≤ i → i < 780 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 768 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 780 → dat.check 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_12) (range_split z7_24 z7_36)) (range_split (range_split z7_48 z7_60) (range_split z7_72 z7_84))) (range_split (range_split (range_split z7_96 z7_108) (range_split z7_120 z7_132)) (range_split (range_split z7_144 z7_156) (range_split z7_168 z7_180)))) (range_split (range_split (range_split (range_split z7_192 z7_204) (range_split z7_216 z7_228)) (range_split (range_split z7_240 z7_252) (range_split z7_264 z7_276))) (range_split (range_split (range_split z7_288 z7_300) (range_split z7_312 z7_324)) (range_split (range_split z7_336 z7_348) (range_split z7_360 z7_372))))) (range_split (range_split (range_split (range_split (range_split z7_384 z7_396) (range_split z7_408 z7_420)) (range_split (range_split z7_432 z7_444) (range_split z7_456 z7_468))) (range_split (range_split (range_split z7_480 z7_492) (range_split z7_504 z7_516)) (range_split (range_split z7_528 z7_540) (range_split z7_552 z7_564)))) (range_split (range_split (range_split (range_split z7_576 z7_588) (range_split z7_600 z7_612)) (range_split (range_split z7_624 z7_636) (range_split z7_648 z7_660))) (range_split (range_split (range_split z7_672 z7_684) (range_split z7_696 z7_708)) (range_split (range_split z7_720 z7_732) (range_split z7_744 (range_split z7_756 z7_768)))))))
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
private theorem z8_348 : ∀ i, 348 ≤ i → i < 359 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 11 348 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 359 → dat.check 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_12 z8_24)) (range_split (range_split z8_36 z8_48) (range_split z8_60 z8_72))) (range_split (range_split (range_split z8_84 z8_96) (range_split z8_108 z8_120)) (range_split (range_split z8_132 z8_144) (range_split z8_156 z8_168)))) (range_split (range_split (range_split z8_180 (range_split z8_192 z8_204)) (range_split (range_split z8_216 z8_228) (range_split z8_240 z8_252))) (range_split (range_split (range_split z8_264 z8_276) (range_split z8_288 z8_300)) (range_split (range_split z8_312 z8_324) (range_split z8_336 z8_348)))))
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
private theorem z9_24 : ∀ i, 24 ≤ i → i < 25 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 1 24 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 25 → dat.check 9 i = true := (range_split z9_0 (range_split z9_12 z9_24))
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
def target (x : Fin 7 → Bool) : Bool := (312248725887030920029388271497540831368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.and, [6, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [1, 11]⟩, ⟨.and, [12, 2]⟩, ⟨.or, [13, 0]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [15, 9]⟩, ⟨.and, [16, 14]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_114998

theorem PEqualNP.Outside.L_meta_114998 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 312248725887030920029388271497540831368 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 312248725887030920029388271497540831368 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 312248725887030920029388271497540831368 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (312248725887030920029388271497540831368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_114998.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [6, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [1, 11]⟩, ⟨.and, [12, 2]⟩, ⟨.or, [13, 0]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [15, 9]⟩, ⟨.and, [16, 14]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
