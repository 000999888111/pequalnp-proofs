import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114544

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
def dom : Nat := 0xffff000000000000
def goal : Nat := 0xeaa8000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def pairs : List (Nat × Nat) := [
  (49, 51), (49, 53), (49, 57), (50, 51), (52, 53), (54, 55), (54, 62), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62),
  (48, 51), (48, 53), (48, 55), (48, 57), (48, 59), (48, 61), (48, 62), (49, 63), (50, 63), (52, 63), (54, 63), (56, 63),
  (58, 63), (60, 63), (48, 63)]
def dictW : Nat → Nat
  | 0 => 0xaaaa000000000000aa00000000000000a0a00000000000008888000000000000555500000000000033330000000000000f0f00000000000000ff000000000000
  | 1 => 0xee00000000000000ecec000000000000e0e0000000000000cccc000000000000cc88000000000000cc00000000000000c8c8000000000000c0c0000000000000
  | 2 => 0xfaf0000000000000fa00000000000000f8f8000000000000f0f0000000000000f0a0000000000000f000000000000000eeee000000000000eecc000000000000
  | 3 => 0xfff0000000000000ffcc000000000000ffaa000000000000ffa0000000000000ff88000000000000ff00000000000000fcfc000000000000fafa000000000000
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
  | 3, 0 => 0xd52074d51c74d61854d51274fc9874f51474d35874ed1864d55874e51874d65074d51674dd1874b51874d4d874d51874d52244a3d874d5d874
  | 4, 0 => 0x1aa31075d628c3aea8c38575461c6a0a30e0406a8c1a6a8c391754628ea0d50e24069870a6a8c3997baa30ebaa49875d51872aea8c381759a30ebfd5187506a8c3a6a8c3897548b0ebed51875
  | 5, 0 => 0xd51874
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xf55979cbe3397ecbd6c55b08d69c10a4c3fb7688adb225c6627a88c95e9761705c46ac9a5acde5a948ec4afc472fa1353e44f25f3c8af74f3b8dad712b457dae23c34260160ca94c08c05c9f
  | 4, 0 => 0xf5da1dfbec5f7ad1e8414c8fe3f20aa7e11b031ed359c359ca89d44db7ac3de5b23c92d6af0646db95422cc06de8a8b262f394725f7eaae749d0b224304f32092e3e147e2b457dae2af9147c0dd3b4b502bd963b
  | 5, 0 => 0x2b457dae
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
  ⟨dom, goal, roots, pairs, 32, 5, 64, widthAt, 1, 32, 0,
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
def dom : Nat := 0xffff000000000000ffff000000000000
def goal : Nat := 0xeaaa000000000000eaa8000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(340277174624079928635746076935438991360, 49, 113)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction1
namespace Restriction2
def dom : Nat := 0xffff0000ffff0000
def goal : Nat := 0xeaa80000c8880000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(18446462598732840960, 21, 53)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction2
namespace Restriction3
def dom : Nat := 0x220000002200000022000000220000
def goal : Nat := 0x220000002000000020000000000000
def roots : List Nat := [320265757102059730318470218759311257840, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (21, 53), (21, 85), (49, 53), (49, 113), (81, 85), (81, 113), (17, 53), (17, 85), (17, 113), (21, 117), (49, 117), (81, 117),
  (17, 117)]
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
def dom : Nat := 0x22220000222200002222000022220000
def goal : Nat := 0x22220000202000002220000000000000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(45193751867209630015105130584034246656, 49, 57)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction3.lower)
end Restriction4
namespace Restriction5
def dom : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa0000
def goal : Nat := 0xaaaa0000a8a80000aaa8000088880000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(181481159841763670529406540001512521728, 17, 19)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction4.lower)
end Restriction5
namespace Restriction6
def dom : Nat := 0x33330000333300003333000033330000
def goal : Nat := 0x22220000202000002220000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(45370289960440917632351635000378130432, 52, 53)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction4.lower)
end Restriction6
namespace Restriction7
def dom : Nat := 0xaa000000aa000000aa000000aa0000
def goal : Nat := 0xaa000000a8000000a8000000880000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(706152372925150468986017665375535104, 17, 19)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction3.lower)
end Restriction7
namespace Restriction8
def dom : Nat := 0xff000000ff000000ff000000ff0000
def goal : Nat := 0xaa000000a8000000a8000000880000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(882690466156438086232522081719418880, 18, 19)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction7.lower)
end Restriction8
namespace Restriction9
def dom : Nat := 0xff0000000000000000000000
def goal : Nat := 0xe80000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (89, 91), (89, 93), (90, 91), (90, 94), (92, 93), (92, 94), (88, 91), (88, 93), (88, 94), (89, 95), (90, 95), (92, 95),
  (88, 95)]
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
end Restriction9
namespace Restriction10
def dom : Nat := 0xff00000000000000ff000000
def goal : Nat := 0xe800000000000000c8000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(78918677504442992524819169280, 29, 93)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction9.lower)
end Restriction10
namespace Restriction11
def dom : Nat := 0xff000000ff000000ff000000ff000000
def goal : Nat := 0xea000000e8000000ea000000c8000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(338953138925153547608845486851159490560, 25, 57)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction10.lower)
end Restriction11
namespace Restriction12
def dom : Nat := 0xff00ff0000000000ff00ff00
def goal : Nat := 0xe800a80000000000c8008800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(78918677504442992529097359360, 14, 30)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction10.lower)
end Restriction12
namespace Restriction13
def dom : Nat := 0xffff000000000000ffff0000
def goal : Nat := 0xe8a8000000000000c8880000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xff000000ff000000ff000000ff00, 8)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction12.lower
end Restriction13
namespace Restriction14
def dom : Nat := 0xff000000ff0000000000000000000000
def goal : Nat := 0xea000000e80000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(338953138925153547590470800371487866880, 89, 121)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction9.lower)
end Restriction14
namespace Restriction15
def dom : Nat := 0xff00ff00ff00ff000000000000000000
def goal : Nat := 0xea00aa00e800a8000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(338953139004072225094913792896307036160, 78, 94)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction14.lower)
end Restriction15
namespace Restriction16
def dom : Nat := 0xffff0000ffff00000000000000000000
def goal : Nat := 0xeaaa0000e8a800000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xff000000ff000000ff000000ff00, 8)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction15.lower
end Restriction16
namespace Restriction17
def dom : Nat := 0xf000f00000000000f000f000
def goal : Nat := 0xe000a00000000000c0008000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (13, 15), (13, 77), (14, 15), (14, 30), (28, 30), (29, 31), (29, 93), (76, 77), (78, 79), (78, 94), (92, 93), (92, 94),
  (12, 15), (12, 30), (12, 31), (12, 77), (12, 79), (12, 93), (12, 94), (13, 95), (14, 95), (28, 95), (29, 95), (76, 95),
  (78, 95), (92, 95), (12, 95)]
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
end Restriction17
namespace Restriction18
def dom : Nat := 0xf000f000f000f000f000f000f000f000
def goal : Nat := 0xe000a000e000a000e000a000c0008000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(319019586766684685915109528259484712960, 13, 45)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction17.lower)
end Restriction18
namespace Restriction19
def dom : Nat := 0xf0f00000f0f00000f0f00000f0f00000
def goal : Nat := 0xe0a00000e0a00000e0a00000c0800000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xff000000ff000000ff000000ff00, 8)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction18.lower
end Restriction19
namespace Restriction20
def dom : Nat := 0xffff0000ffff0000ffff0000ffff0000
def goal : Nat := 0xeaaa0000e8a80000eaa80000c8880000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (17, 19), (18, 19), (21, 23), (21, 53), (21, 85), (22, 23), (22, 30), (25, 27), (25, 57), (26, 27), (26, 30), (28, 30),
  (29, 31), (29, 61), (29, 93), (49, 51), (49, 53), (49, 57), (49, 113), (50, 51), (52, 53), (54, 55), (54, 62), (56, 57),
  (58, 59), (58, 62), (60, 61), (60, 62), (81, 83), (81, 85), (81, 113), (82, 83), (84, 85), (86, 87), (86, 94), (89, 91),
  (89, 93), (89, 121), (90, 91), (90, 94), (92, 93), (92, 94), (112, 113), (114, 115), (116, 117), (118, 119), (118, 126), (120, 121),
  (122, 123), (122, 126), (124, 125), (124, 126), (16, 19), (16, 23), (16, 27), (16, 30), (16, 31), (16, 51), (16, 53), (16, 55),
  (16, 57), (16, 59), (16, 61), (16, 62), (16, 83), (16, 85), (16, 87), (16, 91), (16, 93), (16, 94), (16, 113), (16, 115),
  (16, 117), (16, 119), (16, 121), (16, 123), (16, 125), (16, 126), (17, 127), (18, 127), (21, 127), (22, 127), (25, 127), (26, 127),
  (28, 127), (29, 127), (49, 127), (50, 127), (52, 127), (54, 127), (56, 127), (58, 127), (60, 127), (81, 127), (82, 127), (84, 127),
  (86, 127), (89, 127), (90, 127), (92, 127), (112, 127), (114, 127), (116, 127), (118, 127), (120, 127), (122, 127), (124, 127), (16, 127)]
def dictW : Nat → Nat
  | 0 => 0x30300003333000003030000333300000303000003030000030300000303000000ff000000ff000000ff000000ff00000033000033330000003300003333000000000000ffff000000000000ffff00000000000000000000ffff0000ffff00000000000000000000aaaa0000aaaa000000000000000000003333000033330000
  | 1 => 0xf0a00000f0a00000f0a00000f0a00000f0000000f0000000f0000000f0000000e0e00000e0e00000e0e00000e0e00000c0c00000c0c00000c0c00000c0c00000a0a00000a0a00000a0a00000a0a000007070000070700000707000007070000050500000f0f0000050500000f0f000003330000033300000333000003330000
  | 2 => 0xf5f00000f5f00000f5f00000f5f00000f3f00000f3f00000f3f00000f3f00000f0f00000f0f00005f5f00005f5f00000f0f00000f0f00003f3f00003f3f00000f0f00000f0f00000fff00000fff00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000c0c00000c0c00000f0f0000000000000f0f000000000000
  | 3 => 0x2222000022220000000000000000000022220000000000002222000000000000202000002020000020200000202000001f1f00001f1f00001f1f00001f1f000013130000131300001313000013130000113300001133000011330000113300001111000033330000111100003333000011110000111100003333000033330000
  | 4 => 0x3333000033330000000000000000000033330000000000003333000000000000333000003330000033300000333000003322000033220000332200003322000033000000330000003300000033000000323200003232000032320000323200003030000030300000303000003030000022220000222200002222000022220000
  | 5 => 0x5500000055000000770000007700000033330000333300003333000033330000333300003333000033000000330000003333000033330000330000000000000033330000333300003030000030300000333300003333000030300000000000003333000033330000222200002222000033330000333300001111000011110000
  | 6 => 0x55770000557700005577000055770000555f0000555f0000555f0000555f000055550000ffff000055550000ffff0000555500007777000055550000777700005555000055550000777700007777000055550000555500005f5f00005f5f0000555500005555000055ff000055ff000055550000555500005555000055550000
  | 7 => 0x88880000aaaa000088880000aaaa00008888000088880000888800008888000080800000808000008080000080800000777700005555000077770000555500005f5f00005f5f00005f5f00005f5f00005f0000005f0000005f0000005f0000005a5a00005a5a00005a5a00005a5a000057570000575700005757000057570000
  | 8 => 0xa0a00000a0a00000a0000000a0000000a0a00000a0a000008080000080800000a0a0000080800000a0a0000080800000a0a0000000000000a0a0000000000000a0800000a0800000a0800000a0800000a0000000a0000000a0000000a00000008f8f00008f8f00008f8f00008f8f00008a8a00008a8a00008a8a00008a8a0000
  | 9 => 0xaa000000aa0000008800000088000000aa00000088000000aa00000088000000a8a80000a8a80000a8a80000a8a80000a8a80000a0a00000a8a80000a0a00000a8a8000088880000a8a8000088880000a8a00000a8a00000a8a00000a8a00000a8880000a8880000a8880000a8880000a0a00000a0a00000a0a00000a0a00000
  | 10 => 0xaaaa0000888800008888000088880000aaaa000000000000aaaa000000000000aaaa0000000000008888000000000000aaa00000aaa00000aaa00000aaa00000aaa00000a0a00000aaa00000a0a00000aa880000aa880000aa880000aa880000aa88000088880000aa88000088880000aa000000aa000000aa000000aa000000
  | 11 => 0xaaaa0000aaaa00008888000000000000aaaa0000aaaa00008800000088000000aaaa0000aaaa00008080000080800000aaaa0000aaaa00000000000000000000aaaa0000a8a80000aaaa0000a8a80000aaaa0000a8a800008888000088880000aaaa0000a0a00000aaaa000080800000aaaa000088880000aaaa000088880000
  | 12 => 0xaaaa0000aaaa0000aaaa000088880000aaaa0000aaaa0000aa88000088880000aaaa0000aaaa0000aa000000aa000000aaaa0000aaaa0000aa00000000000000aaaa0000aaaa0000a0a00000a0a00000aaaa0000aaaa0000a0a0000080800000aaaa0000aaaa0000a0a0000000000000aaaa0000aaaa00008888000088880000
  | 13 => 0xc3c30000c3c30000c3c30000c3c30000c0c00000c0c00000c0c00000c0c00000c0800000c0800000c0800000c0800000afaf0000afaf0000afaf0000afaf0000afaf00000f0f0000afaf00000f0f0000afaf000000000000afaf000000000000af0f0000af0f0000af0f0000af0f0000aaaa0000aaaa0000aaaa0000aaaa0000
  | 14 => 0xcece0000cece0000cece0000cece0000cccc0000ffff0000cccc0000ffff0000cccc0000cccc0000eeee0000eeee0000cccc0000cccc0000cccc0000cccc0000cccc000000000000cccc000000000000cc880000cc880000cc880000cc880000cc000000cc000000cc000000cc000000c8c80000c8c80000c8c80000c8c80000
  | 15 => 0xdddd000055550000dddd000055550000dd550000dd550000dd550000dd550000d5d50000d5d50000d5d50000d5d50000d0d00000d0d00000d0d00000d0d00000cfcf0000cfcf0000cfcf0000cfcf0000cfcf00000f0f0000cfcf00000f0f0000cf0f0000cf0f0000cf0f0000cf0f0000cf000000cf000000cf000000cf000000
  | 16 => 0xe0e00000e0e00000e0e00000c0c00000e0e00000e0e00000c0c00000c0c00000e0e00000c0c00000e0e00000c0c00000e0e0000000000000e0e0000000000000e0c00000e0c00000e0c00000e0c00000e0000000e0000000e0000000e0000000dfdf0000dfdf0000dfdf0000dfdf0000dddd0000dddd0000dddd0000dddd0000
  | 17 => 0xeca00000eca00000eca00000eca00000eaea0000eaea0000c0c00000c0c00000eaea0000e8e80000c8c80000c8c80000eaea0000c0c00000eaea0000c0c00000eac00000eac00000eac00000eac00000eaa80000e8a80000eaa80000e8a80000ea000000c0000000ea000000c0000000e0e00000e0e00000e0e00000e0e00000
  | 18 => 0xee880000cc880000ee880000cc880000ee000000ee000000ee000000ee000000ee000000ee000000ee000000cc000000ee000000ee000000cc000000cc000000ee000000cc000000ee000000cc000000ecec0000ecec0000ecec0000ecec0000ecec0000cccc0000ecec0000cccc0000ecec0000a0a00000ecec0000a0a00000
  | 19 => 0xeecc0000cccc0000eecc0000cccc0000eecc0000aa000000eecc0000aa000000eeaa0000eeaa0000ee880000cc880000eeaa0000eeaa0000ee000000cc000000eeaa0000eeaa0000cc000000cc000000eeaa0000cc880000eeaa0000cc880000eeaa0000cc880000ee880000cc880000eeaa0000cc000000eeaa0000cc000000
  | 20 => 0xeeee0000cccc0000cccc0000cccc0000eeee0000cccc00000000000000000000eeee0000aaaa0000cccc000000000000eeee000000000000eeee000000000000eeee000000000000cccc000000000000eeec0000eeec0000eeec0000eeec0000eee00000eee00000eee00000eee00000eecc0000eecc0000eecc0000eecc0000
  | 21 => 0xeeee0000eeee0000ee00000000000000eeee0000eeee0000ecec0000ecec0000eeee0000eeee0000ecec0000cccc0000eeee0000eeee0000e0e00000e0e00000eeee0000eeee0000e0e0000000000000eeee0000eeee0000cccc0000cccc0000eeee0000ecec0000eeee0000cccc0000eeee0000cccc0000eeee0000cccc0000
  | 22 => 0xf0a00000f0000000f0a00000f0000000f0a0000000000000f0a0000000000000f0000000f0000000f0000000f0000000eeee0000eeee0000eeee0000eeee0000eeee0000eeee0000eeee0000cccc0000eeee0000eeee0000eecc0000eecc0000eeee0000eeee0000eecc0000cccc0000eeee0000eeee0000ee000000ee000000
  | 23 => 0xf0f00000f0f00000c0c00000c0c00000f0f00000f0f00000a0a00000a0a00000f0f00000f0f00000a0a0000000000000f0f00000f0f000000000000000000000f0f0000000000000f0f0000000000000f0c00000f0c00000f0c00000f0c00000f0c00000c0c00000f0c00000c0c00000f0a00000f0a00000f0a00000f0a00000
  | 24 => 0xf8880000f8880000f8880000f8880000f8000000f8000000f8000000f8000000f5f50000f5f50000f5f50000f5f50000f5f5000055550000f5f5000055550000f5550000f5550000f5550000f5550000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0000000f0000000f0f00000f0f00000e0e00000c0c00000
  | 25 => 0xfaaa0000f0000000faaa0000f0000000fa000000fa000000fa000000fa000000fa000000f8000000fa000000f8000000fa000000f0000000fa000000f0000000fa000000c8000000fa000000c8000000f8f80000f8f80000f8f80000f8f80000f8f8000088880000f8f8000088880000f8f8000000000000f8f8000000000000
  | 26 => 0xfafa0000c8c80000fafa0000c8c80000fafa0000aaaa0000f8f8000088880000fafa0000aaaa0000f0f0000000000000fafa000000000000fafa000000000000faf00000faf00000faf00000faf00000faf00000f8f00000faf00000f8f00000faf00000aa000000faf00000aa000000fac80000fac80000fac80000fac80000
  | 27 => 0xfafa0000fafa0000c8000000c8000000fafa0000f8f80000fafa0000f8f80000fafa0000f8f80000f8f80000f8f80000fafa0000f0f00000fafa0000f0f00000fafa0000f0f00000f8f80000f0f00000fafa0000f0f00000eaea0000c0c00000fafa0000f0f00000c8c80000c0c00000fafa0000f0f000000000000000000000
  | 28 => 0xfca80000fca80000fca80000fca80000fc000000fc000000fc000000fc000000fafa0000fafa0000fafa0000fafa0000fafa0000fafa0000fa000000fa000000fafa0000fafa0000fa00000000000000fafa0000fafa0000f8f80000f8f80000fafa0000fafa0000c8c80000c8c80000fafa0000fafa0000c8c8000000000000
  | 29 => 0xfcfc0000f0f00000fcfc0000f0f00000fcfc0000cccc0000fcfc0000cccc0000fcfc000000000000fcfc000000000000fcf00000fcf00000fcf00000fcf00000fcf00000cc000000fcf00000cc000000fcec0000fcec0000fcec0000fcec0000fccc0000fccc0000fccc0000fccc0000fccc0000f0000000fccc0000f0000000
  | 30 => 0xfefa0000cc000000fefa0000cc000000fe000000fc000000fe000000fc000000fe000000cc000000fe000000cc000000fcfc0000fcfc0000fcfc0000fcfc0000fcfc0000fcfc0000fccc0000fccc0000fcfc0000fcfc0000fc000000fc000000fcfc0000fcfc0000ecec0000ecec0000fcfc0000fcfc0000a8a80000a8a80000
  | 31 => 0xff000000f0000000ff000000f0000000ff000000cc000000ff000000cc000000ff000000cc000000ee000000cc000000ff00000000000000ff00000000000000fefe0000fefe0000fcfc0000fcfc0000fefe0000fcfc0000fefe0000fcfc0000fefe0000eeee0000fcfc0000cccc0000fefe0000cccc0000fefe0000cccc0000
  | 32 => 0xff110000ff330000ff110000ff330000ff0f0000ff0f0000ff0f0000ff0f0000ff0f00000f0f0000ff0f00000f0f0000ff0c0000ff0c0000ff0c0000ff0c0000ff000000ff000000ff000000ff000000ff000000ff000000ee000000cc000000ff000000ff000000cc000000cc000000ff000000ff0000000000000000000000
  | 33 => 0xffa00000f0a00000ffa00000f0a00000ffa00000a0a00000ffa00000a0a00000ff880000ff880000ff880000ff880000ff88000088880000ff88000088880000ff800000ff800000ff800000ff800000ff550000ff550000ff550000ff550000ff55000055550000ff55000055550000ff300000ff300000ff300000ff300000
  | 34 => 0xffaa0000aaaa0000ff88000088880000ffaa0000aaaa0000ff00000000000000ffaa000000000000ffaa000000000000ffa80000ffa80000ffa80000ffa80000ffa00000ffa00000ffa00000ffa00000ffa00000ffa00000ff800000ff800000ffa00000ff800000ffa00000ff800000ffa00000ff000000ffa00000ff000000
  | 35 => 0xffaa0000ffaa0000cc880000cc880000ffaa0000ffaa0000cc88000000000000ffaa0000ffaa0000c0800000c0800000ffaa0000ff880000ffaa0000ff880000ffaa0000ff880000ff880000ff880000ffaa0000ff000000ffaa0000ff000000ffaa0000ff000000ff880000ff000000ffaa0000cc880000ffaa0000cc880000
  | 36 => 0xffaa0000ffaa0000ffa00000ffa00000ffaa0000ffaa0000ffa00000ff000000ffaa0000ffaa0000ff880000ff880000ffaa0000ffaa0000ff880000ff000000ffaa0000ffaa0000ff800000ff800000ffaa0000ffaa0000ff000000ff000000ffaa0000ffaa0000f0a00000f0a00000ffaa0000ffaa0000f0a0000000000000
  | 37 => 0xffea0000c0c00000ffea0000c0c00000ffe00000ffe00000ffe00000ffe00000ffcc0000ffcc0000ffcc0000ffcc0000ffcc0000ffcc0000f0c00000f0c00000ffcc0000ffcc0000aa880000aa880000ffcc0000cccc0000ffcc0000cccc0000ffc00000c0c00000ffc00000c0c00000ffaa0000ffaa0000ffaa0000ffaa0000
  | 38 => 0xfff00000fff00000fcf00000fcf00000fff00000fff00000ccc00000ccc00000fff00000fff00000aaa00000aaa00000fff00000f0f00000fff00000f0f00000ffee0000ffee0000ffcc0000ffcc0000ffee0000ffcc0000ffee0000ffcc0000ffee0000eeee0000ffcc0000cccc0000ffee0000cccc0000ffee0000cccc0000
  | 39 => 0xffff0000c0c00000eaea0000c0c00000ffff0000aaaa0000ffff000088880000ffff0000a0a00000ffff000080800000ffff000055550000ffff000055550000ffff000000000000ffff000000000000ffff000000000000cccc000000000000ffff000000000000aaaa000000000000fff00000fff00000fff00000fff00000
  | 40 => 0xffff0000f0f00000ffff0000f0f00000ffff0000f0f00000ffff0000c0c00000ffff0000f0f00000fcfc0000f0f00000ffff0000dddd0000ffff0000dddd0000ffff0000cccc0000ffff0000cccc0000ffff0000cccc0000eeee0000cccc0000ffff0000cccc0000aaaa000088880000ffff0000cc000000eeaa0000cc000000
  | 41 => 0xffff0000ffff00008888000088880000ffff0000ffff00008080000080800000ffff0000ffff00005555000055550000ffff0000ffff00000f0f00000f0f0000ffff0000ffff00000f0000000f000000ffff0000ffff00000c0c00000c0c0000ffff0000ffff00000000000000000000ffff0000ff000000ffff0000ff000000
  | 42 => 0xffff0000ffff0000c0800000c0800000ffff0000ffff0000aaaa0000aaaa0000ffff0000ffff0000aaaa000088880000ffff0000ffff0000aaaa000000000000ffff0000ffff0000aa00000088000000ffff0000ffff0000a0a00000a0a00000ffff0000ffff0000a0a0000080800000ffff0000ffff0000a0a0000000000000
  | 43 => 0xffff0000ffff0000e0e00000e0e00000ffff0000ffff0000e0e00000c0c00000ffff0000ffff0000e0e0000000000000ffff0000ffff0000dddd0000dddd0000ffff0000ffff0000cccc0000cccc0000ffff0000ffff0000cccc000000000000ffff0000ffff0000cc000000cc000000ffff0000ffff0000c0c00000c0c00000
  | 44 => 0xffff0000ffff0000f8f8000000000000ffff0000ffff0000f0f00000f0f00000ffff0000ffff0000f0f0000000000000ffff0000ffff0000f0a00000f0a00000ffff0000ffff0000f0a0000000000000ffff0000ffff0000eeee0000cccc0000ffff0000ffff0000eecc0000cccc0000ffff0000ffff0000ee000000cc000000
  | 45 => 0xffff0000ffff0000ffcc0000cccc0000ffff0000ffff0000ff000000ff000000ffff0000ffff0000ff00000000000000ffff0000ffff0000fcfc0000cccc0000ffff0000ffff0000fcfc000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x80fe03ffffffff003fff0007fff8001ffffffffff000000fffffff00000654000000000000007f19d80015757ffffff000000c97f99d
  | 1 => 0x91aa4757ffffff087397087f99d91224447ffffff08438708781818f1e3c3fffffff07c07f07f807f85aa1757ffffff017397017f99d
  | 2 => 0x2204440000000003870078181b366cccfffffff38cf8f38f8783b366c8cfffffff38cf8f3880783952a5457ffffff094397097819d
  | 3 => 0x3062c4c4000000380f8738787813060c0c0000000380f80380078022668ccc000000308f8f30f878322448888000000308c083080602
  | 4 => 0xb366fcffffffff38cf8f3ff87ffb366cccfffffff38cf8f38f87833366888800000038cf8f30806023300cc0000000038c00038f8000
  | 5 => 0xbf7efcefffffff3fcfff3ff87e3b76edcdfffffff39cf9f39f879fb367fdefffffff38cf8ffff8fe3b367dfdfffffff38cf8ff9fff9f
  | 6 => 0xd5ab5547ffffffc97397c978981d58b5517ffffffc97017c97881dd5ab5357ffffffc97397c90799dd5895757ffffffc97010c97f99d
  | 7 => 0x220000000000000387000000000000400000000000000007800000000210000000000000000701cf7efddcffffffff9ff9ff9f8f83
  | 8 => 0x50a14340000000c83380c80798044ab1754000000c13397c17f99d44891310000000c13010c10781c00220654000000000387007f19d
  | 9 => 0x55aa0000000000c97397000000055015400000000c94000c97800054a95350000000c93390c90799c50a34754000000c83387c87f99d
  | 10 => 0x55ab1310000000c97397c10781c55ab1000000000c97397c10000055aa0654000000c97397007f19dd5ab5103ffffffc97397c900800
  | 11 => 0x70c1c3c0000000f83c00f807f80d5ab5757ffffffc97397c97f99d55ab4340000000c97397c80798055ab4000000000c97397c800000
  | 12 => 0xffddfffffffffffffc78fffffffffddfdeffffffffffc78fff8fe3ffddfdbffffffffffc78fff8e7fffddf9abfffffffffc78ff80e62
  | 13 => 0xffdffdbffffffffffc7ffff8e7fffdffdaffffffffffc7ffff8e63fffffbffffffffffffffff87ffffffffbffffffffffffffff87fff
  | 14 => 0xfffffdeffffffffffffffff8fe370e1c1c0000000f83f80f800f804cbb3564000000c733f7c7789e1fffffdeffffffffffffffff8fe3
  | 15 => 0x220254000000000387000719d000000000000000000000000000000000000000000000000000000ffddfdabfffffffffc78fff8e62
  | 16 => 0x2000000000000000007000000002000000000000000007000b366cccfffffff38cf8f38f8783002204440000000003870078181
  | 17 => 0x2000000000000000007000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 18 => 0x210000000000000000701c00000200000000000000000700000000210000000000000000701c
  | 19 => 0x200000000000000380000000000000000000000000000000000000000210000000000000000701c00000210000000000000000701c
  | 20 => 0x210000000000000000701c002002400000000003800007180000000000000000000000000000002002400000000003800007180
  | 21 => 0x400000000000000007800000000000000000000000000000000200250000000000380000719c
  | 22 => 0x610000000000000007f01c000000000000000000000000000000004000000000000000078000000004000000000000000078000
  | 23 => 0x2200000000000003870000000002200000000000003870000000002200000000000003870000000002200000000000003870000000
  | 24 => 0x220210000000000387000701c002200000000000003870000000002200000000000003870000000002200000000000003870000000
  | 25 => 0x2204000000000003870078000002200000000000003870000000002202400000000003870007180002200000000000003870000000
  | 26 => 0xb366cccfffffff38cf8f38f87833300cc0000000038c00038f8000b366cecfffffff38cf8f38ff78300220654000000000387007f19d
  | 27 => 0x99326467ffffff0e43e70e781e1081020200000000600600600060000000000000000000000000000b366cedfffffff38cf8f38ff79f
  | 28 => 0x2a00a800000000368000368000020408080000000300c00300060020408080000000300c003000600081020200000000600600600060
  | 29 => 0x2a76acec000000368fef36f87e3aafeabffffffff36bfff3687fff2a54aefc000000368c6836ff7ff2a54a8a8000000368c683680662
  | 30 => 0xbb76ecefffffff3ecfef3ef87e3bb66eccfffffff3ecf8f3ef8783b366cccfffffff38cf8f38f87833060c0c0000000380f803800780
  | 31 => 0xffddf9abfffffffffc78ff80e62ffddf9abfffffffffc78ff80e62ffddf9abfffffffffc78ff80e624c993120000000c73070c700860
  | 32 => 0x81022200000000600600607060000002000000000000000007000fffffdeffffffffffffffff8fe3ffddf9abfffffffffc78ff80e62
  | 33 => 0x81020200000000600600600060081020200000000600600600060081020200000000600600600060080020000000000600000600000
  | 34 => 0x83022600000000603e006071e000000210000000000000000701c00000000000000000000000000008102230000000060060060707c
  | 35 => 0x20408290000000300c00300761c083220200000000603e70600060081020200000000600600600060081024200000000600600678060
  | 36 => 0x20408080000000300c0030006002a54aab8000000368c68368767e2a54a8a8000000368c6836806622a00aa10000000368000368701c
  | 37 => 0x20408080000000300c003000600206082c0000000300f80300778020608080000000300f80300060020608080000000300f803000600
  | 38 => 0x20628080000000300f87300060020408480000000300c00307860020408080000000300c00300060020408480000000300c003078600
  | 39 => 0x2a54a8a8000000368c6836806622a20aa40000000368380368718020628080000000300f87300060020628080000000300f873000600
  | 40 => 0x2a00a80000000036800036800002a74aaf8000000368fe836877fe2870a2f0000000360fe036077fc2a74aae8000000368fe836877e2
  | 41 => 0x2a54a8a8000000368c6836806622a540000000000368c6800000002a22a80000000036838736800002a00ac0000000036800036f8000
  | 42 => 0x2a762000000000368fef06000002a76a8a8000000368fef36806622a54aca8000000368c6836f86622a54aca8000000368c6836f8662
  | 43 => 0x2a768000000000368fef30000002a76aab8000000368fef368767e2a76a8a8000000368fef36806622a762230000000368fef060707c
  | 44 => 0x2a76aca8000000368fef36f86622a76aae8000000368fef36877e22a76a8a8000000368fef36806622a7682c0000000368fef3007780
  | 45 => 0x40810300000000c03000c00780040010000000000c00000c00000040810300000000c03000c0078002a76aefc000000368fef36ff7ff
  | 46 => 0x4c013000000000c70000c70000048912320000000c63060c60786048112020000000c60060c60006040810310000000c03000c00781c
  | 47 => 0x4c982020000000c7307006000604c980210000000c73070000701c4c980000000000c7307000000004c980000000000c730700000000
  | 48 => 0xffddfbabfffffffffc78ff87e624c993330000000c73070c70787c4c990300000000c73070c0078004c982020000000c730700600060
  | 49 => 0x40810300000000c03000c00780040810300000000c03000c007800ffddfbbbfffffffffc78ff87e7effddf9abfffffffffc78ff80e62
  | 50 => 0x40010000000000c00000c0000004c993330000000c73070c70787c4c013000000000c70000c7000004c013000000000c70000c700000
  | 51 => 0x40810700000000c03000c07f80040a10340000000c03380c00798040810300000000c03000c00780040810300000000c03000c007800
  | 52 => 0x4cb93370000000c733f0c7079fc4c993330000000c73070c70787c4c213240000000c70380c70718048b12360000000c633e0c6079e0
  | 53 => 0x4c113420000000c70060c7780604c233000000000c70387c7000004c233000000000c70387c7000004c013400000000c70000c778000
  | 54 => 0x4c993330000000c73070c70787c4c982420000000c7307006780604c982020000000c7307006000604c980000000000c730700000000
  | 55 => 0x4cba0000000000c733f700000004c993730000000c73070c77f87c4c993330000000c73070c70787c4c993730000000c73070c77f87c
  | 56 => 0x4cbb0000000000c733f7c0000004cbb3330000000c733f7c70787c4cba2020000000c733f706000604cba2000000000c733f70600000
  | 57 => 0x60c18390000000f03c00f007e1c60c18380000000f03c00f007e004cbb3774000000c733f7c77f9fd4cbb0340000000c733f7c007980
  | 58 => 0x6c41b080000000f70c00f7006006ad5abb8000000f6bc68f687e7e6ad5aba8000000f6bc68f687e626a81ab00000000f6b000f687800
  | 59 => 0x6e99bb30000000f7b070f78787c6e55b8a8000000f78c68f7806626e01b800000000f78000f7800006cd9b3b0000000f73c70f707e7c
  | 60 => 0x6eddaba8000000f7bc78f687e626edd8380000000f7bc78f007e006edcaab8000000f7bc78368767e6edc0210000000f7bc78000701c
  | 61 => 0x6c41b480000000f70c00f77860060c18380000000f03c00f007e0060418080000000f00c00f0006006eddbbb8000000f7bc78f787e7e
  | 62 => 0x6effbbb8000000f7bffff787e7e6eddbfb8000000f7bc78f7ffe7e6e77b8a8000000f78feff7806626e55bca8000000f78c68f7f8662
  | 63 => 0x7081c300000000f83000f8078007041c080000000f80c00f80060070408080000000f80c0030006007001c000000000f80000f800000
  | 64 => 0x70e1c3c0000000f83f80f807f8070e08080000000f83f80300060070e08080000000f83f80300060070e00000000000f83f800000000
  | 65 => 0xf5ebd3d7fffffff97f97f907f9df3e7cfcffffffff8ff8ff8fff83f367cccffffffff8cf8ff8f878372e5cbc8000000f8bf88f887f82
  | 66 => 0x70e1c3c0000000f83f80f807f80fffdfbebfffffffffff8ff87fe2ffddf9abfffffffffc78ff80e6274e9d3d0000000f93f90f907f9c
  | 67 => 0x7081c310000000f83000f80781c7001c210000000f80000f80701c70e1c3c0000000f83f80f807f807001c000000000f80000f800000
  | 68 => 0x70e1c3d0000000f83f80f807f9c70e1c3c0000000f83f80f807f8070e1c3c0000000f83f80f807f8070e1c3c0000000f83f80f807f80
  | 69 => 0x7023c000000000f80387f8000007023c000000000f80387f8000007001c400000000f80000f87800070e1c3d0000000f83f80f807f9c
  | 70 => 0x70e1c3c0000000f83f80f807f8070e1c7c0000000f83f80f87ff8070e1c3c0000000f83f80f807f807041c480000000f80c00f878600
  | 71 => 0x70e28080000000f83f87300060070e28000000000f83f87300000070e20000000000f83f87000000070e1c7c0000000f83f80f87ff80
  | 72 => 0x70e3c3c0000000f83f87f807f8070e3c3c0000000f83f87f807f8070e30310000000f83f87c00781c70e30000000000f83f87c000000
  | 73 => 0x70e3c3d0000000f83f87f807f9c70e3c3c0000000f83f87f807f8070e3c3c0000000f83f87f807f8070e3c3c0000000f83f87f807f80
  | 74 => 0x7af40240000000febfe800071807a55e8a8000000fe8c68fe806627811e020000000fe0060fe0006070e3c7d4000000f83f87f87ff9d
  | 75 => 0x7811e420000000fe0060fe7806078f1e3f0000000fe3fe0fe07ffc7af5ebe8000000febfe8fe87fe27af52320000000febfe8c607860
  | 76 => 0x7af7ebe8000000febfeffe87fe27af5efe8000000febfe8fefffe27a77e8a8000000fe8feffe806627a55eca8000000fe8c68fef8662
  | 77 => 0x7cf9b3b0000000ff3ff0f707e7c7cf8a0a0000000ff3ff036006607cf80250000000ff3ff0000719c7c99f330000000ff3070ff0787c
  | 78 => 0x7f01fc00000000ffc000fff80007f00a800000000ffc00036800007f000400000000ffc00000780007cf9f3f0000000ff3ff0ff07ffc
  | 79 => 0x7f102420000000ffc06006780607f23fc00000000ffc387fff80007f01fc00000000ffc000fff8000ffddfdabfffffffffc78fff8e62
  | 80 => 0x7f55fca8000000ffcc68fff86627f54aca8000000ffcc6836f86627f540400000000ffcc6800780007f408480000000ffcc003078600
  | 81 => 0x7f99ff30000000fff070ffff87c7f99fc20000000fff070fff80607f99bb30000000fff070f78787cffddfdabfffffffffc78fff8e62
  | 82 => 0x7ffec0c0000000ffffff38007807ffe8888000000ffffff30806027ffe0000000000ffffff00000007fe1ffc0000000ffff80fffff80
  | 83 => 0x7ffe0000000000ffffff00000007ffe0000000000ffffff0000000fffff9abffffffffffffff80e62fffecccfffffffffffff38f8783
  | 84 => 0x7ffe0000000000ffffff00000007ffe0210000000ffffff000701c7ffe0000000000ffffff00000007ffe0000000000ffffff0000000
  | 85 => 0x7ffe0000000000ffffff00000007ffe0654000000ffffff007f19d7ffe0400000000ffffff00780007ffe0400000000ffffff0078000
  | 86 => 0x7ffea8a8000000ffffff36806627ffea800000000ffffff36800007ffe8080000000ffffff30006007ffe2020000000ffffff0600060
  | 87 => 0x7ffe2230000000ffffff060707c7ffe2020000000ffffff06000607ffe2000000000ffffff0600000fffff9abffffffffffffff80e62
  | 88 => 0x7fff0000000000ffffffc0000007ffeaca8000000ffffff36f86627ffea8a8000000ffffff36806627ffe8080000000ffffff3000600
  | 89 => 0x7fff3000000000ffffffc7000007fff3330000000ffffffc70787c7fff3000000000ffffffc7000007fff0310000000ffffffc00781c
  | 90 => 0x7fffc3c0000000fffffff807f807fffc000000000fffffff8000007fffb8a8000000fffffff7806627fffb800000000fffffff780000
  | 91 => 0x7fffe8a8000000fffffffe80662
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x3f01f003dfb0005ef700000000000fff000000ffbbfef000000000007f70000005bbb3af000000000005400000004932108
  | 1 => 0x4521000853160864110000000004401000842040860100000000003c70e303c03f03d803f000000001520400151160154018
  | 2 => 0xcc932518c68d18e8383000000004401000842040860100000000000090050004890000283000000005421400942160970118
  | 3 => 0xcc932518c68d18e838300000000c08304180680182038000000000cc932518c68d18e8383000000008892251084891088283
  | 4 => 0xcc93e718c68d1bf83af00000000cc932518c68d18e838300000000cc922518c68d10c828300000000cc032018c20418e8100
  | 5 => 0xcc932518c68d18e838300000000dcb36519c69f19f839b00000000cc9b2d18c68dbce8fc300000000cc976518c68d59fa38b
  | 6 => 0x4401000842040860100000000001420400140160150018000000000120000011120004010000000000005400000004932108
  | 7 => 0x1552000495316004401000000001540540494204497210800000001112440411112411601800000000cc932518c68d18e8383
  | 8 => 0x14105004813004826100000000015525404953164976118000000011124404111124116018000000015525404953164976118
  | 9 => 0x15520004953160044010000000015405404942044972108000000015125404913124936118000000015525404953164976118
  | 10 => 0x15524404953164156018000000015524404953164156018000000015525404953164976118000000015520004953160044010
  | 11 => 0x2020d08a42840ec22d40000000015525404953164976118000000015525004953164866110000000015525004953164866110
  | 12 => 0x2020d48a42840ed32d4800000002020b2da42840bca8fc3000000020208eba42840a798c6f00000002020808a42840a400c40
  | 13 => 0x2162848a56856a550c58000000020e1829a4e84da4c8c430000000203f81fa43dfba405ef700000002032808a43952a404c50
  | 14 => 0x2ce9b2dbceecdbce8fc300000002c28b0cbc2ec0bc20fc000000002ce9b2dbceecdbce8fc300000002460908ac6a44ac60d40
  | 15 => 0xfffffffca9f2b71295bb128d2b7fffffffca8d2b71284a912892a7fffffffc204092020020020102400000003560d48ed6a44ed72d48
  | 16 => 0xfffffffd2144924211204207024fffffffd0104104011004007000fffffffcecd3b71ac6ad1ae93a7fffffffcecd3b71ac6ad1ae93a7
  | 17 => 0xfffffffd3164104311324007010fffffffd3160924311320205034fffffffd3044d2430020431302cfffffffd3004c04300004312008
  | 18 => 0xfffffffdb8d6f75384a9539b2affffffffdb1e6d65315b253172bcfffffffda9d6b75295a9528f2a7fffffffd3164d2431132431703c
  | 19 => 0xfffffffdc182145817801005280fffffffdc087145806805823380fffffffdb9f6f75395bb539f2bffffffffdb966f2539132539f03c
  | 20 => 0xfffffffdf167d25b13325b3713cfffffffde9d7b75a97a95aaf3a7fffffffde8d7b75a86a95aab3a7fffffffdc187145817805827380
  | 21 => 0xfffffffdfcd2b75bc6ad12c92a7fffffffdfc07e05bc2045bfa108fffffffdfc02a05bc20412c8000fffffffdf1e7d65b17b25b373bc
  | 22 => 0xfffffffdfdf7f75bd7bf5bff3bffffffffdfdf2b75bd7bf12cd2b7fffffffdfd67f25bd3365bff13cfffffffdfcd7f75bc6ad5bfb3af
  | 23 => 0xfffffffdfdf2a05bd7bf12cc010fffffffdfdf2145bd7bf1045290fffffffdfdf0925bd7bf0245034fffffffdfdf0005bd7bf0044010
  | 24 => 0xfffffffdfdf4d25bd7bf435703cfffffffdfdf4d25bd7bf435703cfffffffdfdf4c05bd7bf4356018fffffffdfdf2b75bd7bf12cd2b7
  | 25 => 0xfffffffdfdf7f75bd7bf5bff3bffffffffdfdf7b75bd7bf5aef3b7fffffffdfdf7145bd7bf5867390fffffffdfdf7005bd7bf5866110
  | 26 => 0xfffffffdfc97e55bc68d5bfa38bfffffffdfc07e05bc2045bfa108fffffffdcd973558d78d58ef383fffffffdfdf7f75bd7bf5bff3bf
  | 27 => 0xfffffffe66499aae6a64ae61d64fffffffe22489aa62860a601c64fffffffe22489aa62860a601c64fffffffdfdf7f75bd7bf5bff3bf
  | 28 => 0xfffffffea80aa0b68000b688000fffffffeaadabfb6ace9b689ee7fffffffe828a1cb42cc0b401ec0fffffffeaadabfb6ace9b689ee7
  | 29 => 0xfffffffeeedbbfbeeeedbee9fe7fffffffeabfabfb6bdfbb68def7fffffffeaadfffb6ace9ffbbfeffffffffeaadabfb6ace9b689ee7
  | 30 => 0xfffffffeeedbbfbeeeedbee9fe7fffffffeec9ba5bec68dbee8383fffffffece9b3dbceecdbce9fc3fffffffec28b1cbc2ec0bc21fc0
  | 31 => 0xfffffffeaa0aa8b6a840b688c40fffffffe828a1cb42cc0b401ec0fffffffe22489aa62860a601c64fffffffe22489aa62860a601c64
  | 32 => 0xffffffff234c9ae63960e607c64ffffffff030c18e43940e407c40fffffffeeedbbfbeeeedbee9fe7fffffffeaadabfb6ace9b689ee7
  | 33 => 0xffffffff336cdae73972e717c7cffffffff33689ae73972a605c74ffffffff324cdae72860e713c6cffffffff300cc0e70000e712008
  | 34 => 0xffffffffe3cf9efe3fe0fe27fe4fffffffffbffffffbffbffbffffffffffffc20f18fc2a40fc23d40ffffffff336cdae73972e717c7c
  | 35 => 0xffffffffb3eedef73df2f717efcfffffffffff89affffffa645c74fffffffffffabfffffffb6cdef7fffffffffe4ffaffea64fffbd6c
  | 36 => 0xffffffffc28f1cfc2ec0fc23fc0ffffffffbbfefff7bdfbf79feffffffffffbadefff7ace9f79beefffffffffb96ef2f79132f79f03c
  | 37 => 0xffffffffeadfbffeaee9feabfe7ffffffffc38f1cfc3fc0fc27fc0ffffffffc38f1cfc3fc0fc27fc0ffffffffc38a1cfc3fc0b405ec0
  | 38 => 0xfffffffffffa1cffffffb445ed0fffffffffedfffffeeedfffbfeffffffffffedfbfffeeedfeebfe7fffffffffe8ffcffeec4fffbfc8
  | 39 => 0xffffffffeadfbffeaee9feabfe7ffffffffe98fb4fe9780feaf380ffffffffffffbffffffffeefff7ffffffffffff1cfffffffc67fd0
  | 40 => 0xfffffffffc0aa0ffc204b6c8000fffffffffbffffffbffbffbfffffffffffff3efdeff3ff2ff37ffcffffffffebdfbffebfe9feaffe7
  | 41 => 0xfffffffffedabfffeeedb6c9ee7fffffffffed000ffeeed0040000fffffffffdfaa0ffd7bfb6cc010fffffffffc0fe0ffc204fffa108
  | 42 => 0xfffffffffffcc0ffffffe756018fffffffffffabfffffffb6cdef7ffffffffffffffffffffffffffffffffffffedfffffeeedfffbfef
  | 43 => 0xffffffffffff00fffffffc66110fffffffffffefffffffff7dfefffffffffffffefffffffff7dfefffffffffffffcdaffffffe757c7c
  | 44 => 0xfffffffffffffffffffffffffffffffffffffffbffffffffeefff7ffffffffffffbffffffffeefff7ffffffffffff1cfffffffc67fd0
  | 45 => 0xffffffff330cd8e73940e717c48ffffffff300cc0e70000e712008ffffffff030c18e43940e407c40fffffffffffffffffffffffffff
  | 46 => 0xffffffff300cc0e70000e712008ffffffff234c9ae63960e607c64ffffffff224c9ae62860e603c64ffffffff336cdae73972e717c7c
  | 47 => 0xffffffff33689ae73972a605c74ffffffff3364d2e73972431703cffffffff3364c0e739724316018ffffffff336000e739720004010
  | 48 => 0xffffffff030c18e43940e407c40ffffffff336cdae73972e717c7cffffffff336c18e73972e407c50ffffffff336cdae73972e717c7c
  | 49 => 0xffffffffabdebff6bde9f68fee7ffffffff838e1cf43dc0f407ec0ffffffff336cdae73972e717c7cffffffff320cc8e72840e712c48
  | 50 => 0xffffffffc28f1cfc2ec0fc23fc0ffffffffbbfefff7bdfbf79feffffffffffb8def7f784a9f79b2afffffffffb80ee0f78000f79a008
  | 51 => 0xffffffffff0ff8fffb44ffffd48ffffffffc38f1cfc3fc0fc27fc0ffffffffc38f1cfc3fc0fc27fc0ffffffffc30f18fc3b40fc27d40
  | 52 => 0xfffffffff3efdeff3ff2ff37ffcfffffffff3efdeff3ff2ff37ffcfffffffff18fd4ff1780ff37388ffffffffebdfbffebfe9feaffe7
  | 53 => 0xfffffffffedfffffeeedfffbfeffffffffffdfef7ffd7bff7df2bffffffffffdfcc0ffd7bfe756018fffffffffc0fe0ffc204fffa108
  | 54 => 0xffffffffff6efafffb76f7dfc7cffffffffff6ffafffb76ffffd7cffffffffff6abafffb76b6cdc74ffffffffff6000fffb760044010
  | 55 => 0xfffffffffffa1cffffffb445ed0ffffffffffffffffffffffffffffffffffffffefffffffff7dfeffffffffffff6ffafffb76ffffd7c
  | 56 => 0xffffffffffff00fffffffc66110fffffffffffefffffffff7dfefffffffffffffabfffffffb6cdef7fffffffffffaa0ffffffb6cc010
  | 57 => 0xffffffffbbfefff7bdfbf79feffffffffff838e1cf43dc0f407ec0fffffffffffffffffffffffffffffffffffffff1cfffffffc67fd0
  | 58 => 0xffffffffb28edcf72cc0f713ec8ffffffffbbfefff7bdfbf79feffffffffffabdebff6bde9f68fee7ffffffffab0eb8f6b940f68fc40
  | 59 => 0xffffffffbb6efaf7b972f79fc7cffffffffbadefff7ace9f79beefffffffffb80ee0f78000f79a008ffffffffb3eedef73df2f717efc
  | 60 => 0xffffffffbbfebff7bdfbf68fef7ffffffffbbfe1cf7bdfbf407ed0ffffffffbbfefff7bdfbf79feffffffffffbbf6f7f7bdfb539f2bf
  | 61 => 0xfffffffffe8ffcffeec4fffbfc8ffffffffc38f1cfc3fc0fc27fc0ffffffffc28f1cfc2ec0fc23fc0ffffffffbbfefff7bdfbf79feff
  | 62 => 0xfffffffffffefffffffff7dfeffffffffffffffffffffffffffffffffffffffffefffffffff7dfefffffffffffedfffffeeedfffbfef
  | 63 => 0xffffffffc30f18fc3b40fc27d40ffffffffc28f1cfc2ec0fc23fc0ffffffffc28f1cfc2ec0fc23fc0ffffffffc00f00fc0200fc22100
  | 64 => 0xffffffffc38f1cfc3fc0fc27fc0ffffffffc38f1cfc3fc0fc27fc0ffffffffc38a1cfc3fc0b405ec0ffffffffc38000fc3fc00004000
  | 65 => 0xffffffffc3af1cfc3fd2fc27fd0ffffffffcf9f3dfcffcdfceffc3ffffffffcc9f25fcc68dfcea383ffffffffcb9f3dfcbfc9fcaffc3
  | 66 => 0xffffffffe3cf9efe3fe0fe27fe4ffffffffc38f1cfc3fc0fc27fc0ffffffffc20f08fc2a40fc22d40ffffffffd3af5cfd3fd2fd37fd8
  | 67 => 0xfffffffff36fdaff3b72ff37d7cfffffffff16fd2ff1332ff3713cffffffffebdfbffebfe9feaffe7ffffffffe8dfb7fe86a9feab3a7
  | 68 => 0xfffffffff3efdeff3ff2ff37ffcfffffffff3ef9eff3ff2fe27ff4fffffffff3cfdeff3fe0ff37fecfffffffff38fdcff3fc0ff37fc8
  | 69 => 0xfffffffffdffb7ffd7bffeef3b7fffffffffdff00ffd7bffc66110fffffffffc0fe0ffc204fffa108fffffffffbffffffbffbffbffff
  | 70 => 0xffffffffffdfbfffffedfeeffe7ffffffffff8ffcffffc4fffffc8ffffffffff8fbcffffc4feeffc0fffffffffedfffffeeedfffbfef
  | 71 => 0xfffffffffffabfffffffb6cdef7fffffffffffaa0ffffffb6cc010fffffffffff89affffffa645c74ffffffffffdfffffffedfffffef
  | 72 => 0xffffffffffff9efffffffe67ff4ffffffffffff1cfffffffc67fd0fffffffffffcdaffffffe757c7cfffffffffffcc0ffffffe756018
  | 73 => 0xffffffffffffdeffffffff77ffcffffffffffffdcffffffff77fd8ffffffffffffbffffffffeefff7ffffffffffffbcfffffffeeffd0
  | 74 => 0xffffffffebd7b7febfe95aaf3a7ffffffffeadfbffeaee9feabfe7ffffffffe24f9afe2a60fe23d64fffffffffffffffffffffffffff
  | 75 => 0xfffffffffe4ffaffea64fffbd6cfffffffff3efdeff3ff2ff37ffcffffffffebdfbffebfe9feaffe7ffffffffebdc9afebfe9e607c64
  | 76 => 0xffffffffffffbffffffffeefff7ffffffffffdfffffffedfffffefffffffffffffbffffffffeefff7fffffffffedfffffeeedfffbfef
  | 77 => 0xfffffffff3eedeff3ff2f717efcfffffffff3ea9eff3ff2b605ef4fffffffff3e7d6ff3ff25b373bcfffffffff36fdaff3b72ff37d7c
  | 78 => 0xfffffffffc0fe0ffc204fffa108fffffffffc0aa0ffc204b6c8000fffffffffc07e0ffc2045bfa108fffffffff3efdeff3ff2ff37ffc
  | 79 => 0xfffffffffe4ffaffea64fffbd6cfffffffffdfff7ffd7bfffff3bffffffffffd6ff2ffd336ffff13cfffffffffe0fe8ffea44fffad48
  | 80 => 0xfffffffffedfffffeeedfffbfeffffffffffedfffffeeedfffbfeffffffffffed7f7ffeeed5bfb3affffffffffe8ffcffeec4fffbfc8
  | 81 => 0xffffffffff6ffafffb76ffffd7cffffffffff6ffafffb76ffffd7cffffffffff6efafffb76f7dfc7cfffffffffedfffffeeedfffbfef
  | 82 => 0xfffffffffff304ffffff1864390fffffffffff225ffffff10cc293fffffffffff000ffffff0044010ffffffffff8ffcffffc4fffffc8
  | 83 => 0xfffffffffff2b7ffffff12cd2b7fffffffffff092ffffff0245034fffffffffff808ffffffa444c50fffffffffff325ffffff18ec393
  | 84 => 0xfffffffffff714ffffff5867390fffffffffff4d2ffffff435703cfffffffffff4d2ffffff435703cfffffffffff4c0ffffff4356018
  | 85 => 0xfffffffffff89affffffa645c74fffffffffff7f7ffffff5bff3bffffffffffff7f7ffffff5bff3bffffffffffff7e0ffffff5bfe118
  | 86 => 0xfffffffffffabfffffffb6cdef7fffffffffffaa0ffffffb6cc010fffffffffffa1cffffffb445ed0fffffffffff89affffffa645c74
  | 87 => 0xfffffffffffcdaffffffe757c7cfffffffffffcdaffffffe757c7cfffffffffffcc0ffffffe756018fffffffffffabfffffffb6cdef7
  | 88 => 0xfffffffffffcc0ffffffe756018fffffffffffffffffffffffffffffffffffffffbffffffffeefff7ffffffffffff1cfffffffc67fd0
  | 89 => 0xfffffffffffee0fffffff7de018fffffffffffcdaffffffe757c7cfffffffffffcc0ffffffe756018fffffffffffcdaffffffe757c7c
  | 90 => 0xffffffffffff1cfffffffc67fd0ffffffffffff00fffffffc66110fffffffffffefffffffff7dfefffffffffffffee0fffffff7de018
  | 91 => 0xffffffffffffbffffffffeefff7
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0x14946228d8499339b093a583
  | 3, 0 => 0x81be90a60492b0950604adc0d0a5b481a30b84d46124cc058461270ac3e481b88e859481b78e8624612a12666492b09506748db095458481b495458461264c05648db095060481b8950464612a92a5848e309544e4612a12a604a4c51184d4612a13a6047f30950604a4c4dae92481a38ac4d4a4ad54458461260b8524893095060481bed0c584a4a31124d4a4b31504d4612a13a68488b09545849c2d554584
  | 3, 1 => 0x9c2d5506049130950604adbf91058461270e858492b09504f481b0962584612a9265847fb0950604612a12660481b755458489b0954584a4b352458481b755060489b095060483b0950604663095060481b095a5847b3095060481b09505a466b0954584612a0c02f4612a1383e481b0966574993092660481aa90e58499b092858481aa10e60492b0934604612a13260481b095260481b091a58492b0954584
  | 3, 2 => 0x81b7954454
  | 4, 0 => 0x66308e8602b2d6e06c2541356b70361220b0b11611d0b85859c2d4e85c2c2c0dbc742e11569325612a0c0b3b612a12660596b0930682e2d26068c2b13569303652a090b03612a8b04e5a4c4d84922c2c0e00c2541816a3036f1d0d0b03612a8b0575a1ccd849434280206c2541812930361288b0b4981ad5504d592b095074302c0d84a83015d64ac239180acac23a180ac2f581b0966aa2c2cfa06db3a1a140103612a066800612a8b005481b0966a8302d26068c341356b7385aaa0d0b5b612a126605
  | 4, 1 => 0x81b09245c2c2d2606d74912168713612a8d0ac25424cd06050040d84aa1a24ee068e34135692f446224d0b5ba1c0d1058581b09545822acfa4ac23a159606d9612a0d0b5b9dc4dca92581b09405c2c2c0d84bf54181584933a180acb497a33150685a1c0d84ad342d260692461a1606c2541809eb03612a8b0125611c4b856292c0d84a830065606c2552a0c0b03612a0c0125b0b095093342c4d847430159686fe612d0c0b03612a1266059f40d84a8302d6e7703441616930349220b0b496bb2ce8485
  | 4, 2 => 0xa4b34e858242c0d84a830119584a8499d0c0b2d81b0950605a4b30e85626ad0e06c2589a1606de612a8b0b03612a0c0585a440d84a8302d6e06fa429a16b725612a0d0b4392b09686059c2d4e8602b2b09265c2b0f9584a849980acb49612a1264d50040d84600ca56d849334161606dc612a0c0b03691d0b85850049584a830240d84bc54181606f4612a8b0b03612a14e60581b09545802ac9584a43a181606f4471a0acb25611d0ac4f5a4c5184a826ac0de8c254181638c23a1709cb03612a0c0055
  | 4, 3 => 0x61270e8682b2d1a4ac23a1a1606c25419cc0b4981b096458581bd118682e2b0950932e0f9606c249180acb4381bed0c68599c0d84aa2c280206c22c06124ac23a180b0b03612a90c585add2606882c2cca06c2541816b725612a0c0b498a1b8ac4d5a1ce16aaa342d6e64c2499a1606c255160a0b03612a0b84d5a4b095093302cee0692471a1693036f248b0b12611d0c056581b095060282c0d84912e16165b03612a8b0b4381b095060500526068c26a52594a8499a16b7437f220d0b03612a928585
  | 4, 4 => 0x66b08e85c2c2cf64ac23a1a1644c2541707cb03612d554585819b8b85626ac0d84aa301616b713612a0d0b2581b095060592b08e8672b2c0dc4c254181676b53a180a8b03612a8b018581b096aa8302d6e0ec2541a1693036e2a09ab0380b0950605adb3184a8342d1a06e23a1a168f03612a0c0b5b7b3095068581b88e856232cee4ac254181692c24c1a0a4b5b81b5ce8485a4c0de8882c2d2606c254135606c25516068b03612a0c05c581b09506019ac6a06c254181693435aa88d0b03612a10a605
  | 4, 5 => 0x81b0954a82c2d6e06c249161693036b9d09ab037d30950605a3c0dac74342c9584a834181692b53a160a8b13611d0b8585a4c4dae74242c0d84aa2b135606c254170a4a00adc0d105849ec0dc474342d6d84a8499a1584a84e1d0d0b25611d0c0565a4c0dbc91342d2606b549161606c24f970b0b036d308e8605a4c0d84ae2c2d3d84a8499a1692c25425cd0a00612a12660481b0950a6302d267703461356932d81a20b0ac2552a126685a4c0d94a826ad2606f44613569303429589ab4981b09184d5
  | 4, 6 => 0x49584a83015968725612a8d0a00612a0c0054a4c0d508526ab0926742e16167103612a8b0a0081aa8b0124a4d0e26e5492c0d84aa2c121606fb612a8b0b1c81b09545859c40d84a830280206a8300492d5435c1d0d0b03612a0c0485
  | 5, 0 => 0xa4b0926682b0f98010361290e8605add0d9cc23a1a1a7725611d0d06069dc0de8aa431a1a06c2541d0b8586a2cee06bf3a1a18015b81b0950305ac4ee06c2491a1a7703612a0e8606adcee26e53a121ab74389b08e8686adcee06c25a135a934381b0968526adc95847430159a93036530950686a4be1eac23a1a1a9303691d0d0586a4c0dd2c2541a1a93037a214d0566a4c0de8c2461a1a933b81bc4dc68681b091c7434159a9303611d0c058681bd0dc682e1598015b612a0d0055b2cee50c23a141a933b9a308e4686b3cee06ca3a1a1ab73b89b092468681b08e85c2b135a7703612c4e8686
  | 5, 1 => 0x81b08e8680f879a933b81b09506069c40d84742e161a77385aaa8e86869dc0df2c23a1a1801033a170b012581b08e867301598014f81b0950685a4cee56c2389a1ab13b81b94e84869dc65847434181a06c23a170b0486af40d84a83a1a18000081b0950604a1cb606c2551a1ab73b81b94e84d69dc0d84aa34135a92d765b08e86860052606883a16163903611d0b8586a1c0d84aa4a1a1a933b81b2950686b54ed84b83a1a18013b81bd11c6859dc0d8474340a9a9303602a0e8686a4cee06f4461a1a770371b08e86860040d84aa541a1692c25424ce8686adcee0692441a1acb3b81b08e0686
  | 5, 2 => 0xa4c0de86e2b135a93037a35ce8686a4c0d846e2b135a7722611d0d05e6add268703441a1a771781b08e8686a4d0e06e549121a930d612a0d0566adced84a8499a1a7725611d0c05669dc0df6863a1a18015ba1b092c685a4c0d849134161a9303611d0c658600308e85c2c01567723611d0d05d6a4cee06e7371a1a9303611d0ac4d6a4d09fac23a1a1a93036e214e868681b08e8602b0cda9f3b9c2d4e86868d40d8474301598016a9db08e4685a4ced6aa13a1a1a06f4612a8d0566a4c0d84923a16180103612a0d0005a1c0d84aa341418000081b09545840056e06c2541a14014381b0968605
  | 5, 3 => 0xadc4d847434159acb3b89b08e8686a4cee06e548921ac73b81ae0e8686adc0d84a8499a1a4b03611d0c05669dc0de8b5551a1a06e2611d0c0566a4ce16aa83a1a1ab73b7e2e0e86869dc0d84ab3a1a1ab3036a308e8686a4ced6a7434095a933b819b8ac4d6a4ced6aa23a1a1a934381b09646869dad4e8682e151a7703491b8d05c69dc0d84a82e0f9a06c25a9d0c0566ad4ee50c23a141a93036e1d0ac4d6a1cce06c2551a1a0701611d0c056681b095068301598014381b08d0185adb31847434159a8725611d0d0606a4ca1847428099a9303612a0d04d6adc6206c23a1a1a8703612a90c686
  | 5, 4 => 0x81b09187434171a9303612a0ac4d6a4c0dbc742c121a06c2551d0d058681b09367434159a770370308e8686b2cee06883a1a1a5ac2389a0b8566a4ce670b53a1a1ab74381ae0e8686a4cee06e5479d18015b81b0950605a4b095093340f9a77037a30968606adc0d84a8340658014996b0930685a4d0e06f4441a1a7725611c8d06069db08e868300bda9303651d0ac4d681b09507434181a77036fb08e86860052606d73a121606c23a170b04e6adc0d84a43a181a933b85b94e8486a4c0de8a8429a1ab703612a0d0126a84ee26c23a1a1a933b96b94e2486b2ced9cc23a1a180103612a8ac3e5
  | 5, 5 => 0x92b08e86830159a932d612d55068681b09507430159a933b9aad4e8686a4c0984a83a1a1a9303612a0e84d6a4c0d84883a161a8703612d5546869dc0de8c2471a1a9f3b81b0924686a1c0d84aa34181a06c23a170ac5269dc9184743417dad53b81bd0dc686a4c0de8b5541a1ab703612fd50686adb09267434159a8703612a8d0186a4c0d84a834181ab74981b0968586a4c0d84922c121a7703612a924686a4b30e8682b121a7703471d0d0486a4cee28e53a135ab73b7a3092c686add0e06c25a18180103611d0c0585a4c0deec23a1a1ab73b81afd24686add0e70b53a1a1a933b943d0dc506
  | 5, 6 => 0xb54ee06ca3a1a1a7103611d0c0566add0e06c23d9a1aa303611d0d0586a4c0cdc682b135ab13b94308e8506ad4ee26c23a1a1a93037a30968586a4b39847434099a933b89afce8686a7cee06c2541a1801033a180ac125a4cfe06c23a1a1ab7037a30950686a4c4d847434099a9d3b89b08e8686004ee06c254181606c23a180ac4869dc4d8474341818010361170b02e5a4d0e5b03441a1ab94481b08e8686adc0d84a834015a933861260e8686a4c0d94a834159a93037a230d0566a4c0d84a8501a1a7703612a950686adcee06c2491a1a06c23a170b0126a4cc1fcc23a1a1a933b729d0903a6
  | 5, 7 => 0xadb09509334159a773181b08e8686add0e76c24b1a1a93435a9d0d0546a1c4d8474341718015b81b08d01959dc0db2c23a1a1a933b952e0e8686a4cee70c73a1a1ab74381b09406860040d84742e0d16cb3b81ae0e868600308e8602b0154015ba1c0d10685adc0db8c2541a1a06c23a170b0456a4cee26e53a109ad53b81b94e8486adc0d84a8539a1ab7037c308e8686a4c0db4c23a1a1a933981bd0dc6869db08e2682e149a873b81b0968606a4d0e06b5491a1a9303612a0c0566a4c0d84a8491a1a92cd611d0d0586ad4ed9cc23a1a1ad53b81b09683e6a4d0e06c2571a1ac0c25424ce8686
  | 5, 8 => 0x9dc0d84aa2b0f9a932d81b0968586a4c0d6a742b135a93385aa90e8686a4c4d847434161ab6c25424ce8686adcb606c2541a1a06f4611d0b8586a4cee26dc3a1a1a93036bb08e8486a4c0d84a834149a06c23a170b00569dc0d84af3a1a1a933b81ba8da68681b09505c2b0f9a933b89bd0dc686a4cee26e5491d1a7d3b92b08e8686adcee06e549121ab74381b09246860040d84742b0cd6b703611d0c0586adc0d84a834161a7722611d0d06469dce1849b3a1a1a93036127cd0586a4c0d84a83a181acb3b86b08e8686a9c0d8474341618014981b0924585adce16a7434159acb3b9c2d4e8686
  | 5, 9 => 0x9dc8206c23a1a1a06c23a1a0bc5660050d84aa3401540103612a0d06050056e06c25a1616b749612a126686adcee06f4441a1a9325611d0c056681b08e8682e959a9b3b9c2d4e868681b7984742e161a9303651d0ac486a4cee26ca3a1a1a930361248ac3e6adcee06c254181a7725611d0d04f6005261ac2541a16933b96b0930686adc0d84a834141a873881b09546869dc7df8c23a1a1a933b773092c6860040d8474301596933b9c33ce8686a4cee06f0371a18014381aa8d01259dc9584aa3a1a1a933b8a3d0dc686add0e06e53a121a8703612a8d04869dc0ddcc2551a1a87037db0954686
  | 5, 10 => 0xa4c0df4853a1a1a5b03611d0b8586ad4ee70b53a1a1a934381b0944686a4ad4e8682b151a9303491b8d0566a4ce16a7434099ab73281b09506869dce16a7434181a93036e2f4e86869dccd84943a1a1ab53b81ae0e8686adc0daec23a1a1a9303612a0b83e6a4c5606f4371a18014381b09543050040d84aa341616b1036a308e8686ac4ed9cc23a1a1a92c2499d0d0586a6c0d847434099a7726611d0d0616a4c0d707434099acb3b81bd0dc686ac4ee26c23a1a1a933b8a328e8686a4c0d6a742c121a7725612fce8686a4d0de8ce3a1a1a871f81b08e8686adc0d84742b135998c23a1a0b8566
  | 5, 11 => 0xadd0e06c2441a1acb3b81b94e8486a1ce16a7434171a06c23a180ac4f69dc0dc4bf3a1a1a9f03612a0d0566adc0d84a8429a180103612a0c0565b2cee06c25a0f9acb3b81b28e8686a4cee68b83a1a1ab33b81b94e84860052606c254135606c23a170b05069dcaa06c2551a18010361180ac2e5a4d0e26c2491a1ab703611d0b0486abcee06b83a1a1a92f4612a126686a4ce65ac2389a1a06c2551d0c0566b040d84a83a1a1a933b671d0d0216004ee06ca551a1606c2552a0d0566adc0d849234159a92c25427d26686a4cee0674240e5a06c23a180ac126a4cee5c823a1a1a930361290e84d6
  | 5, 12 => 0xa4c0d8474340f1a93036f1d0d0456a4cb5a8c2389a1a06d9611d0d0566a4d0e06e53a135ab73b81ad524686adcc206c23a1a180103612a0e8605a4cee20e53a121a77037a384e868681b09307434171a932f81b08e8686add0e7703441a1a06c25f9d0c0566a4cee26c2489a1a92f4661d0d0566a4c0d847432961a934381a4910686a4cee06f4429a1ab11581b08e86869dc0d847430151984933a1a0b856681b0954a83a1a1a9b3b81bd0dc686b44ee06f4371a1a7712611d0d0606a4d0e26e53a121ab74392b08e8686a84ee06e53a121a934381b09684d6a4cee06c25a145ab71a81b0950686
  | 5, 13 => 0xa4c4db87434159a06f4611d0c05660052606c25418167725611d0d04669dc0d8474340a1a06c23a170b0346005aa76b83a1a1606c23a180ac05681bd184a834171a8703612a8d0126a4cb584a8499a1a06c23a1a0c05866c331847434159a771e81b08e8686a4cee0691441a1a7703612b4e8686adced6a7434151a930361290e8606b54ee06c2381a180103612a8e8585a4cee286e34135a933b68308e26869dc7606c23a1a1acb3b81b08e46860052606ca541a16b703612d550686adc0e02c2541a1ab703612a0d06060052606f4461a169311611d0d0586a4cc984933a1a1a93385a9d0d0586
  | 5, 14 => 0xadc0d84a830159a9303729d090266a74ee06e53a121a9303612a0903e6a1c0dc2c23a1a1a9313611d0b0486a4c0d84742c151a7713612a8e8686b2cee5ac2389a1a06dc611d0c0566a4cee1ac2541a18015b612a126685004958474301596870361280d05c6a4cb5849834159a92c2389a0ac526adcee26bf3a1a1ab13b9c2d4e8686a4cee06ea371a1a933b81b09684b6a4ce19e7434159a934381b0968606add0e50c23a141a933b81afd246869dc0dacc23a1a1a7703611d0d02c6ac4ee06b83a1a1a9d3b81b09246869dc0d849234181a933b81bb910686a4c5184742b135a933b9c2d5683e6
  | 5, 15 => 0x96c0d847430159a9307612a0e8686b5d2584983a1a1a77036530954686adcede8ce3a1a1a93037a30950686a4b3184a83a1a1984a8499d0d05c69dc0dd2c2551a1ab703612a0e860696c0d84a834171a92f6612a0e8686a4d0206c23a1a1a930361280d0586a4cee1eb83a1a1801499dc0cde6859dc0db6743418180149819b8ac4d5a1c0d849234171a7703711d0d046681b096a742e161a9303611d0b04d60040d84a82e0f969f3b89b08e8686adc95847434159a7703612a0d0606a4cee06e5490f5ab53b81b94e8486add2686c24b1a1a933b9430916746adc0db4c23a1a1a70b53a1a0b8566
  | 5, 16 => 0xa4c0d187434121ad53b81a20e8686b2ced84963a1a180103611d0c0355aecee06883a1a1a93037a37150686a4cee06c254135a931c611d0d04e6adce206c2541a1a06c23a180ac506a4cee5503441a1a9b3b96b08e2686a4cee2692371a1a93437a3092c686a4c4d84a83a1a18015b81aa0d01259dc0cdc682e135a7725612d0e8606a4b0918893a1a1a930361248d0586adc0d84a834121a87037a30954686a4c0de8c254135ab7037d30950686a1c0d84aa34015a06c23a180ac466
  | 6, 0 => 0xa4cee06c23a1a008e00adc0d84763a1a1a933b81ae0e86d343d2677037a2e8e8687adcee06c23a180acf4981b09187434159c015b81b08e8681ab526770379b08e86870056e7674340480ad5b9dc0d84923a1a1e933b81bd17e74343d2676fc612e0e8687005258474341580ac00611d0d005018098014381b08d02e0135267714611d0d04d7ad4ee06c23a1a00af4981b70e8682b121c014986b08e8682b300292c23a0c00a036005268703610c05cd589dc0dcac23a1a1c014981b08d05817356e7703611d0d00b7adc0d847434158a0f659dc0d847434141ed33b81bb98474343d2606c2609d0d05679dc0de8c23a1a0c0e00adcf206c23a0c1801499c2d4e8682b35967703611d0d0307
  | 6, 1 => 0x9dc0d94c23a1a0b8f5ba4c0d847434161e9303611d0d05822bcee06e9611d0d05c7b5d2606c2521d0d0e009dc958474341818015b9dc0ce830093002933b81b08d0226add0e06c25a9d0d0f4981b096e7434159c014d81b08e86801b5267728611d0a02e7adcee06bf3a1a090f5ba1c0e02c23a1a1eb74381b08e868303d6e7703611d0d03b70052606b83a1a006c0081b08e83001809a92dc66308e8682b3d267703612d07c1279dcd206c23a1a0b8e00adc5606c23a1a180103611d0d0602b3002772d611c4d0026a4ce606c25a9d0d0e00a4cee5ac2388c1a933b81bb98471343d267703611d0d0167a4cb606c2521d0d0e00a4d0e06c2491a1a933881b70e8682b3d267703611d0d02d7
  | 6, 2 => 0xa4d0e5b03612d0d0f4f9dc0d847434121ed749611d0e2682b3d6e933b81b0924687a6cee5b03611d0d0f66a4cee5ac2389a1e933b96ad4e868243d0e06f4611d0d05c7a4cee06ea611d0d0e00a4cedf8c2391a1801499da58e86809356e7703612a0e86879dce206c2551d0d0e00a4cee06e5240b9a934381b097074343d627703611d0d01270052606c23a1a068d499cc0d8474371a1c014986b08e86801b002934381b94e8486a1c0d8474341700af499db08e868240e9eb73b9c40d7e7434380293385a9d0d0036004ee06aa3a1a024d499dc4d847434159e933b81b94e86810bcee06c2551d0d04870052584a8499d0d0d3b81bed84aa3a1a1e933b81bd1da6e343802932d81b0950686
  | 6, 3 => 0xa4c0d84a8341587cf5ba4cee06e53a121e93036a3096a7434380206c234170ac2e60056e77033a1a024d5b9dc0d847434149c013b612a8e86802b000015b81b0950685a4cee06c15d9d0d0f499dca1847439941eb73b81b08e868243d3677037e308e8687adcee06d3611d0d0f499dce16ab43a1a1e933b81a210874343d2677037a1b8d0057a4cee0b03611d0d0f4f9dce206c23a1a1c015b9db08e83002b5ae933b5a9d0d0487a4cee06c2509d0d0e00a4cee50742804980149819a0ac2e09300206c23a1a0c003681b08e8682e15824f3b81b08e8681007dc01499dc0cdc6826b5268738612d4e86879dce18474389a0b8e00a7cee0674340498015b81b0948743435aa7703611d0d02e7
  | 6, 4 => 0x52584682b0b80ad499db08f07434049c014981bd0dc682b3526772d72b08e2687b352606dc3a1a0acf499dc4d8474371a1c015ba1c0d84b43430027703612a8e8306a4cee06c23e1d0d0e00a4cee067034049a93037d3095074343d268703612e8e86879dc0d84743417042f4981bd1847434161c014f9db08e86802b52676ce612ece8687add267703612a0d0e00b54ee067434049801499dc0ce86806b5268703612fce8687a4cee26c23a1a084f3b81b08e86830119c015b9dc0d70743435aa7703611d0d04870052606c23a1589ad499dc4d84bb3a1a1e772d81b08e868303d267703611d0d0497a4c0d8474341600af499dce16a74340c1c013b819d0d0120035267703611c8d0127
  | 6, 5 => 0xa4cee06c23a1a04af499dc0d84983a1a1e9303612f4e8682b3d26770361288e86870056e76c23a1a00ad3b81b08e86830141e9303611d0d030133d2687035a9d0d04879dc4d84743417090f499dc4d707434121e933b81a48dc68243cee06c23a1a0b85470052606a83a1a024d499dc9d84743418dc013b61258e86801356e3503611d0d05679dc0df8c23a1a0c0f499dc0d6a883a1a1e9303612a0e86824380293036bb08e8686a4cee0688411d0d0e00a4c0cd02e0900dad74981b08e868133d2606d4611d0dc6870056e77385a9d0d0d499db398474371a1e933b81b092074343d267703611d0d0417b54ee06c23a1a07cf599dc0d847434159c01499dc0ce8680535267713611d0d03d7
  | 6, 6 => 0xa4cee26c2491d0d0f499dc0d8ec23a1a1e9303611d0d0200f3802b73b81b08e8306adcee06c2491a090f499dc0dca7424015e93036f308e8682c3d6e77287e308e86879dc0d8474341709ae00a4cee066e34019a933b81bbd6a74343802933b611c0d0056005267708611a05cd499dcae06c23a1a1e933b8fc0d84743438027728611d0a00260040d84a83a1a0b8d499dc0d76883a1a1c0103611a0ac2e01356a7703611d0d0507a4cee06c25a0f80af499dc0d84743410dc014981b08ac3017356a7703611d0d0307a4cee06ca3a1a00af499c40d84a83a1a1c0103611a0b82e01b5267303611d0d02e7004ed84743401400d3b81b08e86830155c014f9dc0d847418352606c23a1a0a0267
  | 6, 7 => 0xadcee06ee611d0d0f499dc0d8474340a5eb73b81b0910743438027703611c0d0026a4cee26c23a1a076f5b9dc95847434181ecd499dca18474283d267703699d0d0487a4cee06f4612a0d0e00a4ce6067434049a9303611d0d056093d6e7703611d0d0117a4cee06c55a9d0d0f599dc0d84bb3a1a1c014981b28e8682b3002d53b81b08e8306adc0d84b53a1a0acf659dc0d84b53a1a1eb70380b08e8682b3d6e06c23a1a0c05670052584a83a1a00ad589dc0d847434015c014981b08e8582435267703611d0d0467a4cee5ac2389a024f499dc0dd2c2371a1c0149611a05c0501b00293037a1b8d0036b352676c24b1d0d0e009dc0cd02e138498013b81b08e83000350e5b03611d0d05c7
  | 6, 8 => 0xa4cee06c23a1a00ef4981b518474340b9e933b67308e8681738029303611d0c0566b2cee06c23a1b8d0e009db08d02e138158015881b08e8682b3526770349220e8687a4cee06c9611d0d0f5ba1ce206c23a1a1e933b81bc58474343d6e872881b08e86879dcea06c23a1a0c0e0081b09507434009a933b89b08e868173802b73b819a05c12681bd1847434170ace00a4c0d84a83a0c1a9303611d0d0560cb8029303611a0ac2e6004ee06743404802c0081b08d02e01809a933b81b08e868043802b743819d0d01260052606c2180b806d4381b08e8682e141e93399c40d8474343d267703612d0e84d781b08e8682e1580ae000040d84742e1616934681b097e74343d6e8703611d0d0487
  | 6, 9 => 0x81b71847434170acf66a4c0d84a83a1a1eb7459dc0d8474343d6e770362b08e86870056e86c23a1a00ad499dc0d847434129e934381b08e86832bd267703611d0d0387004ee06c2180b84ed6ba4c0d847434161eb73b81bd184b4343d267303611d0e26870052606c25a0f806d499dc0d8474340ddc014981b28e86801b002933081b08e8686004ee06c23a1a0bcd4981b096aa43a1a1e933b81bd0dc682838029339611d0d0056a4cee06c13a1a090f499dc0de86e340c1e933b81b090274343d2677037e3d0dc687004ee06c23a1a0bad499dc0d84743404de931581b08e86e343d265b03611d0d0587b64ee5503611d0d0f499c3096a7434159ed7499dc0de86e343d267703629d0dc687
  | 6, 10 => 0xa4ced9cc23a1ccd0f3b81b08e868300cde933b81b08e868123d26772e81a20e86870052676b53a1a0a8c009dc4d847434171801499dc0d246e34356e77037a394e86870056206c23a1a006d4981b08e856240f9e933b89b08e8681f3d267713611d0e6687a4c0d84ba3a1a0ace00a4c0d84a83a1a1a933b9ac0d847434380293036a1d0d01260052676ce3a1a024c00ae4ee06c23a0c1a9303612fce8682b3d2606ec611d0d0567a4d0e06e9611d0d0f499dc35847434159e9303611d0d058283802933b899d0d0126a4cee06c23a1a098e00adced8468170158014981b94e84801b52677385a9d0d05679dc0d8474341700ce009db08e86802805a933b81b3d8474343d267713611d0d0487
  | 6, 11 => 0xa6cee06c25d9d0d0f499db0950933a1a1c015b9dc0d8492343526772d81b0950687a4cee06ca3a1a0a0f4f9dc0d847434049c0149a1b092c7434352677035dae0e86870052677033a1a02ed499dc0df8c25a0f9e933b81b093c743438027703612a8d02e6a4cee06fc651d0d0e0081b08e85c2b0f9ad7499dc0d84b41f3d2606b53a1a0ac487a4ced84963a1a024e00a1c0d84aa3a1a1ad53b81b958474343cee06c23d9d0d05c7b5d267703651d0d0f499dcb606e53a121e7703611d0d0602b3802b73b81b08602e69dc0de8b53a1a0b8f4d9dc0d84b53a1a1e934381b9584742438027703611d060016a4cee06c23a1a09ae00add0e06c23a0c1a7703612a8e868093802b703611d0d0586
  | 6, 12 => 0xa4c0de8c23a1a0acf5b9dc0d847434049e770380b08e868303d26770d612ece8687a4d1206c2401d0d0f499dc0d84853a1a1e93033a1b8d056243802771681b08e868696c0d847434170acf5b81b09507434159c0149a1ca184742835262b03611d0d02e7a4c0da8c23a1c4d0f499dce176b53a1a1e9b3b81b08e86e3438029303611c8d0036a4cee7103441d0d0f499dc0dcec23a1a1e933b81b096874303cee5ac25a9d0d05c7a4cee06b83a1b8d0f54a4c0db8c23a1a1e7703611d0d05c103d2677037e394e848700525a8c23a1a00ad659dc0d8474340b9e933b81bd0dc6826bd267728611d0a01270052676c24b1a05cc009dc0d847434185a933b81b08dc6826bdae933b81b94e8487
  | 6, 13 => 0x52676883a1a00ac009dc0d846817001ab7499db092c74343cee06c25d9d0d06079dc9606c23a1a0c0f6a9dc0d847434049e770371308e868303d26772c81b08e8687a4cee06c23a1a066f4981bd184742b135c014381b08e86800300206d4611d0d0026adcee06c25c1d0d0e009db39847434009ab53b81b096a74343d267703441d0d01c7005265ac2389a0acc00accee0674340498015b9dc0dca74243002933c819d060126004ee26c23a1a004d589dc0d847434141eb33b81b08e868243d6e772a81b08e8687a4cee70b53a1b8d0f4981b096a7434099c01499dc4d84741835627703611d0d0307005267728611405cd589dc0df8c23a1a1e7703612d4e868303cee06c2501d0d05c7
  | 6, 14 => 0xb2cee5103611d0d0f499dc0dc8c23a1a1e9303611d0d0581a3d7e933b81a20e86870040d8474341706ac009d9d0d05c09015a770361248e8682e3d268713611d0d0487005262b033a1a024d52a4cee26c23a1a1c016a9dc0d84681735268703611d0d0547a84ee06c23a1a090f56a4cee70b53a1a1eb73b9b40d8474343d6e7738612d4e8687a4cee06bf5d9d0d0e00adc0ce8682b049ab73b9c4058474343802cb3b819d0d0126a4cee06c2401b8d0f3b81b08e8682e02dc0149819d8e868093002930361230e8686a4c0d84a8499d0d0e009dc0d84aa340f98015b9dc0d84a8343002770361294e8686a4c0de8c2371a0acf5b81b08e8682b121ecb3b81b08e86824380293033a1a06a126
  | 6, 15 => 0x4ee06742e0c024d4381b096a7434171e934381b08e86826bd2676c25a9d0d0657a4cee06c23a1a0a2f499dc41847434121e933b81b08f274343cee06c23a1a0b83b7a4c0d84a83a1a032e00a4c0d84a8340b9ab73b81b08e8680a3d2677037a1b8d05670052678c23a0c00ad5ba1c0dcac23a1a1c013b81a20e8680135267713611d0d0447add2606c2541a0acf499dc0d847a3a1a1e933b81b28e86826bd9a933b89b08e8687a4c0de8dc3a1a0ace00a4cee06743407180103611d8e8682e30029303611d0d03f6a4cee5528611d0d0f499dc0d84742b135e933b81b08e8680ebd6e7103611d0d0567b2cee06c23a1a07cf5ba4cee50c23a141e9303612a0e868093d96773881b08e8687
  | 6, 16 => 0xa4ce206c2521d0d0f66a4cee06883a1a1e930365308e8682b3d2677035c1d0d01779dc0d84a83a1a0b8e00a54ee067434049a77037a3095474343d2606e9611d0d0567004f206c23a0c004c00accee06c23a0c18015b819d0d01201b5367703611d0d02e7b2cee06c23a1c4d0e00a4c0d487434049a933b81ae0e868173d2606c24c1d0d05679dc0d84aa3a1a00af5b9dc0d84ba3a1a1e933b81b08f674343d6e77037a2fce86870056d8474341580ac00a4cede8ce3a1a1801659db08e86802b002771f81b08e86860052584763a1a00ad4981b08e86832959c014d9dc0ce83009355a9303611d0d0267005258474340d40ac00a4cb584713400da933b81b85847434380277036ab08e8686
  | 6, 17 => 0xa4cee10c23a1a042f499dc0d947434159e9303612d4e8682c3cee06d3611d0d05c7b152606c2541d0d0f499dc0de8bb371a1e933b943d184742838029303612a0d03e6a4d0e06c2401d0d0e00a4ce606c2340b980103612a8e8682b30029b3b611d0600560045606c23a1a004c009db08e85c18015ab74381b08e868093d26772d7a2d4e86870040d84763a1a004c00adc0d84742b0c1801659dc0d847418353e7703611d0d0057add2606c2541d0d0e00a4c0d84763a0c1a06dc6c308e8682b3d2676f461258e86870040d8474340d404d499dc0de8b5371a1eb73b81ad4e8682438027674340480a026a4cee70b53a1a05cf499cc0d847434049c014981b08e835183002933b3a0c024056
  | 6, 18 => 0xb54ee06f4611d0d0f589dc0d847434159c01499d9d0d01202b59a931581b08e8687a4cee06c2491d0d0f499dc0d847434055e933b81b08e06802b802933b869d0d0126a4cee1ac23a1a090f499dc0d847434069e933b81bad8474343802933b611c4d0526a6cee06c23a1ccd0f4d9dce206c23a1a1c014f81b08e8682b3526770c81b08e8687a4cee70b53a1a090f499dc0d7074399a1eb73b9bc0d84743438000103611d0c0565004ee06c2340b802c00adb08e8680280d8014d9dc0ce86809352677037730968687a4c0de8c2541a0ace00a4b09487434015a933b96b08e268183dae933b7a2d4e8687004ee06741804804c00a1c0d847434005a7703611d0d05c293d2670c23a1c4d0567
  | 6, 19 => 0x5267713729d090c00a4d0e26c23a1a18015b9dc9584743430029b3b611d0d0056004ee06743418024c00a4cee087434049a9303611d0d048133d267703612e4e8687a74ee06c23a1a090e009db08e8300280980103612a8e86801b52606c2541d0d00579dc0d84743418090f4981b08e8682b085c0103611d0d0560035267703612d5683e7004ee1ac23a1a0b8c00a4d0606c23a1a1a3503611d0d05c2b3d267703652d4e8687ab52677037a1b8d0f499dc4d847434049c015b81b08e8682b35267703611d0d6687a4cee06c25a1d0a4e009dce16a74341718010361290e868013002b703611d060036a4cee06c23a180acf49a1c0d847434019e933b9c2d4e8681f3d2677385a9d0e6687
  | 6, 20 => 0xa4d0e06c23d9d0d0f499dc0d84bb5a0f9e933881b08e868133d265103611d0d0267accee06e5611d0d0e00ad4ee06743404980149819d0d4680935267703652ece8687a4d0e06f45a9d0d0f3b9c40d847434181eb74381b097e743438027703611d0d06460052686ce611d0d0d499dc0d8492340f5e933b9a40ce86e343d2677035d1d0d0487ad4ee06c23a1a090e00a4cee26c2340b9801499dc0ce8300935367703611d0e2687a4cee06e55a9d090e00a4b092c743400da933b81b08e86825bd2676c25a9d0d0547a4cee06c2491b8d0f499dc0d84773a1a1e93037a3095074343d2677035f9d0d0487a4d0e06c23a1a0c0f499dc0d8474340edeb73b81b71847434380293033a1a04c126
  | 6, 21 => 0xac4ee06c25d9d0d0f4981b08e8682b135e933b81b118474343802933b9c2d4e8306a4cee06e53a1b890f49a1c0d84be3a1a1e934396b096a74343d6e773481b08e8687a4cee06883a1a024f499dc0d84743405de933b81b94e848213d96770372b08e8687a4cee06ca641d0d0e00a4cee06e53a135a933b81b95767424380277035c1d0d00260052650c23a14006d5a9dce206c23a1a1e772d81b095474343d6a772881b08e8687b352606c2521d0d0f589dc0d84b53a1a1e933b9c40d7e74343802934281b08e86860040d8474341704cc00a7c0d84743400d8014981b51846817352606cf611d0d05670052676ce611a05cd4989b08e8682b121e7703612a92874343d2606c23a1a0ac547
  | 6, 22 => 0x50e06743417024d6ba4d0d84b53a1a1eb73b8fc0d8474343d2673037a308e86870052606c2340b83cd4381b08e8682e121c015a9db08e86802b4ee06ee611d0d05c7add2606d4611d0d0f3b81b09547434141eb7499db398474343cee06c23a170ac3e70052606c23a1a032c00a4cee0688340b98013b81b096874303526870361280e86870052676c23a0c00ad3b81bf184aa3a1a1c013b86b08e8680135267303611d0d0057adcee06e9611d0d0f5ba4cee26c23a1a1c01499dc35847418300206c23a1a006006005258474340980ac00a4d0e06883a1a1a933b81b090071343d2606dc612a0e8687004ee70b53a1a004c009db08e86830015a933b81b94e8481ebc0d84b53a1a0b8567
  | 6, 23 => 0x5267903610c05cc00ad4ee06c23a0c180000a1c0d84aa342cee06ef611d0d05c7004ee06c23a1a066d499dc0d70b63a1a1e9303612a0e8682c3d268703611d0d00b7a7cee06c23a1a0a0f499dc0d847b340f9c0103611d0d02601340d8474371a0b8567a4cee6928611d0d0f5b9dc0d847434119c014981b08e83013353e77037e308e8687a1ce206c23a1a0b8e009dc0d8474300c1801499dc0d84681230027703341705c126accee06c23a1a024f5b9dc0dcac23a121e933b94c0d847434380206c2341585c276a4c0d84743415812f66a4cee06b83a1a1e933b81ad4e86810b8029303611c0d0036a4b0950933a1a0acf4996c0d84a834159e933b81b08fe74343d6e8703611d0d0057
  | 6, 24 => 0x56e7728611d0a0d499dc0db87434121c015b81b08d056173002cb3b81b08d02e69dc0d84aa431d0d0e00a4c0d8476340b9a933b81b08e869343d267703611d0d01c7aad2606c23a1a0b0e0081b08e8682b005a933b96b08e2682b3d263903611d0d0587b54ee06c25a1d0d0e00a4c0d84681a8b9ab74681b097e74343802933b340b824056a4ced847b3c1d0d0f499dc0d8474340c9e931581b08e868093d6e933b81a20e8687a4cee06f4371a090e00a4d0ce86809015a933b81b952474243d26870361248e8687b3526770d611d0d0f499dc4d6a7434121eb703611d0d056093d967703611d0d01270056e76c24b1d0d0d499dc0d84bb391a1e930361214e8682b3d26772a81b0968687
  | 6, 25 => 0x52606681709824d6a9dc0d8474340c1c013b81b08e8682fb0029343819d0601260052606743416024c009dc0d848e3a1a18015b81b08e8602b359a9303611d0d0267a4cee06c23a1a036f499dc0de8e6371a1e933b81b0940681f3cee6703612a8e86870056e06c2541a0acd499dc0d848c3a1a1c01498c40d84743435ae933b81b08e0687a4cee06b53a1a09ae009db08d05c17015a932d81b095074343d267703729d0903b7a4d0e06c23a1a076e00a4c5606c2340b9a933b611d0e26832b8027703611d0d0186a4c0d84743416090e009dc0de86e34171a934381b08e86831bd267703612b0e8687a4cee06c23a1a044e00a1b08e8682e015a933b81bd18274343d26772881bd0dc687
  | 6, 26 => 0xa4c0d847434180ace00a4c4d847434159ab73b89b08e868243d6e7703611d0d0547a4c0d84a83a1a0a0e00a6cee06c2180b9801499dbf17074343002770361170602e60052676f4371a00ad499dc0de4c23a1a1e933b81b08fc74343d2606c2521d0d0127005368703611d060c0081b08d05c170998014381b08e85c18300206c23a1a0b8586b5d2606c2541d0d0f4981b08e8682b019e933b81b94e848173802770370b08e8686004ee06c23a1a0c0d499c40d847434161c013b819a05c120135267703612c8e8687005267703180b824d499dc4de8c23a1a1e93036a308e86802bd2677037e308e0687a4cee2674371a090e00a1c0ce8680900980103611a05c2701b00292cc611d0d0566
  | 6, 27 => 0x4ed84681701404c00a4c0d84b43a1618013b81bd0dc68013526870369b08e8687a4c69847434158a0f499dc0de8883a1a1c01499db08602e02b002933b81bd0dc306a4ce65b03611d0d0f03611d0d05c2b0b9c0143611d0d0050135267703611d0d03170056e06c2541d0d0d4981b08f67434159e933b92b08e86830380292c2340b84c056a4cee5ac25d9c4d0e00a4cee06b41f04980149a1b08e83002b00292c23a1a0b00560052677033d9a018d4981bd16a7434159e933b81a20e86802bd6e06c25f9d0d05670056e06c2340b806d499dc0de0c23a1a1c014981b0948681735267703651d0d04870040d84743400c02d499dc51e8c23a1a1e933b81b0924681f3d6e931581b08e8687
  | 6, 28 => 0x4ee06c2180b804d5ba4c0d84a43a1a1e933b81bb9846e3438029b4381b08e86860040d84681709804c00a4cee0c7434039a773a81b097e74343d26770365318e86870052687035c1d0d0c00a1c0d84741800980103611d0d058013002b13b819d0d01260052606c2180b84cd4996b096a7434159c014981b08e85818352606c23a1a0ac207a4cee06e53a1cc90f499dc0dd0c23a1a1e772a81b08e8682e3d627703611d0d0487ad4ee06e5611d0d0f499dc3a06c23a1a1e9b3b81b08e868093802933b819a05c126a4cee06b83a1a024e00b54ee50c23a1a18013b81b28e8682e340d84a83a1a0b8567a4c0dcac23a1a04cf5b9dc0d847434135e933b9c40d84b41f3d268703611d0d0527
  | 6, 29 => 0xb2cee06f4611d0d0f499dc0da2c23a1a1c01499db94e84802b002b74981b0950686004ee06c23a180acc00a4cee70b5340b9a7738612d4e8682e3d6e8703611d0d0507a4d0e06c2609d0d0f5b81b08e8682b015c01033a1a0b8560935967703611d0d0057005259cc23a1a006d499940d84a83a1a1c0149a1ce16a7434356e7703612d0e8607add0e06c23a1a060f6ba4b096a7434159c01499db09683e02b00277037a30954686ab526772d611c4d0e00a4ced947434015a933b86b08e868093d267703612a0d03e70052e77033a1a024c00a4c4d84743400d8014d9dc0d8468173562773881b08e8687ac4ee5103611d0d0f4981b09407434159e7703612a8e8682b3802933b81ae0d02e6
  | 6, 30 => 0xa4cb606d4611d0d0f5a9dc0d847434049c01493a1a0ac1202b52606c23a1a8d0127a4c0d84923a1a0acf5b9dc0d8474340cdc014381b08e86830356e933b81ae0e86879dc0d84aa3a1a0c0e009dc0d84b41f009aa94981b095074343802b13b611d0d0056005267703391a024c009dc0d947434009801499dc0d947418359a9303611d0d05870052584933a1a0acd4981b08e86813049c015981b08e8682b3526771372b08e8487a4cee06c23a1a056f4981b08e8682b02de931581bd18474343cee06c23a1a0c0127a4cee06e53a1c490e00a4ced846817015a933b611d0e2682a3d6e770361200e8687a7cee06c23a1a0acf3881b08e8682e159e7703612a8e8680c3d6e06f4611d0d0567
  | 6, 31 => 0xa4c0d84a43a1a00af3b81b0976aa3a1a1c01589dc0d8474183526770981b08e8687a4c0d84743415876e00a4cee067434105ab7036e308e8682b3cee06c23a1a0c04f7a4cee06be5a9d0d0f4981b0950853a1a1e9303611d0d0632b3dae93036a308e8687a4cee06c2581d0d0f3b81b09747434171c01499d9e0e868093526770368308e868700308e8682e1580ad5ba4cee70b53a1a1c01499dc0d843017356e77035faece86879dc0dd8c23a1a0b8e009dc0dca74240098014981a20e86801b002933b81b94e83b6a4c0d8474359a0acf499dc0d848b3a1a1eb749a1c0d84b4343d26870361248d04870052606c24c1d0d0c009dc0d8468300b9a9303611d0d058273cee06c25aaa8e8687
  | 6, 32 => 0x52606f4612a0d0d499dc0d847434101e933b81b94e848223d2677035f1d0dc687a4cee50c25d9d0a0f5b9dc0de8b53a1a1c01493a1a0240501b002b7036a308e8686005268703340b824c00adced9cc23a1a1a8703611d0d05c093d6e770370b08e8687a4cee06c3611d0d0f4f9dc0d84bb3a1a1ec9499dc0d7074343d267703611f4e86870056e7713611d0d0c00acc0d84743400daa5499dc0dca74243d263503612a0e86879dc0d6a743417090f499dcb606883a1a1ecd499dc0d84b41f3d26870361220e8687a4ced84bb4b1d0d0f4981bd184a43a1a1c01033a1a0ac1201300293033a15860126a7cee06c25a9d0d0e00819d0d05c0900dab73b81b08e868033c0d8474389a0b8567
  | 6, 33 => 0xadcee5b01611d0d0f499dc0d84743414de9b3b81bd18474343da277037a308e86879dc0d84aa519d0d0f499dc0de8b83a1a1e933b612d4e8682938018474341580a026a4cee06c25a9c0d0f499dc2d847434121e933b81b08e8680cb802933b819d0d00f69dc0ce86e3417090e00a4cee5a713404980149611d0ac3002b52677035aa48e8687a4cee06ea5c1d0d0e009dc0d847234009a933b89c0dca742438018474341700a0360050e06c2341705cd4d9dc0d847434015e933b96b08e268243d2606fa611d0d0567a4cee50c23a1b8a0f5b9dc0dc4c23a1a1e933b81bf11074343d267703612b8e86879dc0d84bf3a1a0c0f499dc0d849134121ed7499dc0d1074343d6e7703611ece8687
  | 6, 34 => 0x40d84742b0c004d6a9dc0d8474371a1e77037a308dc682e3d967703612d0e8687accee06c23a1a060f499dc0d848f3a1a1c014d81b08e83001b526772181b08e86870052686c2340b80ac0081b08e85c1800dab73b81b094074343d267703612ece0687004ee06c24d9d0d0d4981b096aa83a1a1eb72d81b08e8682b3d96772d81b08e8687a4d0e06c5611d0d0e00adcee06883a1a1a933b9b40d8474343802772d611c4d05c6a4cee5503611b8d0e00a4c0ce8682b0498014981be1847434352687037a30968687a4c0d847434158a4e00819d0d01201809a933b81b08e8681b3d6e772d612d4e8687ae4ee06c2401d0d0e009dc0d84753a1a1a930369b08e8682b380293033a0c024036
  | 6, 35 => 0x1499db08e8681d8e9e77036e308e8682e3d2606c23a1a04c057a4d0e06f4729d0d0f3b81b08e86830015e933b81b08e8680a3d9a933b81b08e4687a4cee06c23a1a08ef4981b08e8682c049e933b81b090674343802934381b0940686
  | 7, 0 => 0xb5d267703611d0d04880052677035a1d0d0127a4cee06c25a9d0d0568005267703611a05c12700526772d819d0d0127005268703611d0d0127b35267703611d0d0058a4cee5b03611d0d04880000206c23a1a0ac026000029303611d0ac306add26770372b08e86880000206c23a1a0b8036a4cee06c23a1a0a02e80052677035a9d0d0487a4cee06c23a1a0602e80052606c23a1a07c037005267103611d0d0037005265103611d0d0037a4cee06fc611d0d02e8b5d267703611d0d02e80000293033a1a0240360052606c23a1c4d05670052606c23a1a090037004ee06f4611d0d0027005267703612e8e86870052677037a308e83070000292c23a1a0ac056005267703612fce868700526770376308e868700002933b81b08e4686004ee06c23a1a00a027005267703611d060057
  | 7, 1 => 0x2b73b819d0d0126004ee06c23a1a0b8507000029303611d0d05660052677037a308dc6870056e7703611d0d04870000206c23a1a006026a4cee06c23a1a0a03e8a4cee06c23a1ccd0508add267703611d0d0128004ee06fc611d0d05c7000029303611d060036a4cee06c23a1b8d0568a4cee06c23a1ccd0308a4cee7103611d0d0308a4cee06fc611d0d03e800002933b96b08e26860052677033a1a0a01270059a9303611d0d0567b5d267703611d0d03e8b5d267703611d0e66880052677033a1a060127a4cee06c23a1a0a04880052677037e1d0d01270052606c23a1c4d0037a4cee7103612d0e8688a4cee06fc611d0d04880052677037a308e8687005ae933b819d0d01270052677033a1b8d0487004ee5b03611d0d05c70000292c23a1a00a03600002934381b08d02e6
  | 7, 2 => 0x5268703611d0d0057b3526772d81b08e8688ab5267703612d4e868800526770365308e8687a4cee06c23a1a024058004ee06c23a1a0a002700526770374b08e8687005267703611d0a0307004ee06c23a1a060027a4cee06c25d9d0dc688004ee06fc611d0d0027005267703611a05c2670052677037e308e830700526773481b08e868700002b73b611d0d0056005267703611d0d0657005ae933b81b08e8307004ee06c25a1d0d00270059a9303611d0d0037a4cee06c25a9d0dc688a4cee06c23a1c4d0308004ee5b03611d0d00270052676c23a1a06005700526772d81b08e8307a4cee06c25dad4e86880056e773881b08e86870056e772881b08e86870056e933b81b08d02e70052677036e308e86870052676c25a1d0d00570056e934381b08e8687a4cee06e5611d0d0058
  | 7, 3 => 0xa4cee06c23a1a0ac3e8a4cee7103611d0d0568005267703611d0d0217000027703611d0d000600002b73b81b08e8686add2677037a308e86880052677033a1a0ac127a4cee06c25a9d0d02e8a4cee5b0372b08e8688a4cee06c23a1a0ac488add267703611d0d005800002933b94308e8506000029303611a0ac2e6000029f3b81b08e8686b35267703611d0d05080052606c23a1a0ac12700002933b61258e8686ab5267703611d0dc6880052606e5611d0d0037b35267703611d0d0308005267738611d0e2687b352677037e308e86880052677037a308d02e7000027703612a8e8686ab5267703612ece8688a4cee06c23a1a0ac2e80052687037a308e8687005267703611a05c057a65267703611d0d012800526770372b08e8487b35267703612d0e868800002b73b81b08e8306
  | 7, 4 => 0x536933b81b08e830700526872d81b08e8687a4cee06c25a1d0d01280052677035d9d0d0127a4cee06c23a1a090428ab5267703611d0d02e8004ee06c25a9d0d05c7005267703611d0d04d7a4cee06c25d9d0d0488a4cee06c25a9d0d03e8a4cee06c25a9d0e6688a4cee5b03611d0d0128a4cee06c23a1c4d05680052677033d9d0d012700526770361200e83070056e770372b08e8687000029303612a0e86860052676c23a1a0ac0570052677035a9d0d0127000029303611a05c036a4cee06c25a9d0d0488005267713611d0d0487005267703611d0d054700002933b81b08e06860056e9303611d0d0567a4cee06f476b08e868800002d53b81b08e8686a4cee06fc72b08e86880052606c23a1a024037a4cee06c25d9d0d02e8004ee06c23a1a0b8567b5d26770372b08e8688
  | 7, 5 => 0x5267703611a0a02e70052677033a1a0240e700002933981b08e8686005267703611a0602e70052677037e308d02e7005268703611d0d05070052606c23a1a0ac057005268703611d0d0307004ee06c23a1b8d05c7005ae933b81b08d02e7a4cee7103611d0dc688a4cee5103611d0dc688a4cee06c23a1a0a0128000027703611a05c276005ae934381b08e86870056e9303611d0d0037005267703612d0d02e7a4cee06c23a1a060128004ee06c25d9d0d05c7a4cee06fc611d0d0128004ee06c23a1a0ac0270052677033a1b8d0127005268703612d0e8687a4cee06c25d9d0d03e8a4cee7103612ece8688a4cee06c23a1a0903d8a4cee5103612ece8688005267703611d0ac307b5d267703611d0d012800526772d81b08d02e7a4cee06c23a1b8d0488a4cee06f4611d0d0058
  | 7, 6 => 0x4ee06c23a1b8d00270055a933b611d0d00570052606c23a1a00a037005267703611d0d0067005267703611d0dc3070052606dc611d0d0567a4cee06c23a1a0903b8add267703611d0d0508add267703611d0d0308004ee06c25d9d0d0027add2677037e308e8688005267703612ece8307005267703611a05c21700002b73b81b08d02e6add267703612d0e8688a4cee06c2491d0d04880052676c23a1b8d0057000027703611d0d0016ab5267703611d0e6688004ee06c25a9d0d0027ab526773881b08e86880052677033a1a0240b700002b74381b08e8686b35267703611d0d0568a4cee06c25d9d0e2688005267703612d4e8307add26772d81b08e868800526770361200e86870052676c25d9d0d00570055a933b819d0d01270052606f4611d0d05670056e7703611d0d0127
  | 7, 7 => 0xa4cee06f4611d0d0308a4cee06e5612d4e8688005265b03611d0d0567a4cee06fc7a308e868800002933b81a20e86860052676c23a1a05c0570052677033a1a090127a4cee06c23a1a060058005267703612f8e8687b5d2677037a308e868800526772d612d4e8687005267703611d0d0207a4cee06f4612d0e8688b35267703611d0dc688a4cee06c25a1d0d0058a4cee5b037a308e8688004ee06c23a1a0b82e7005267703611ece8687a4cee7103611d0d02e8a4cee5103611d0d02e8b35267703612ece86880052677037a2d4e86870056e7703612fce86870000293036a308e868600002933b67308e8686005267703611d0d060700002933b89b08e86860052677033a1a05c127a4cee06c23a1a0902e80052606f4611d0d0037ab5267703611d0e2688b35267703612d4e8688
  | 7, 8 => 0x52676c23a1a090057a4cee06e5611d0dc688005267703611a0ac2e700002b33b81b08e8686005267703611d0d00b70052606c23a1a0ac50700002933c81b08e8306004ee06c23a1a05c027004ee06c23a1a0b83e7004ee06c23a1ccd05c7004ee7103611d0d05c7005267703611d0602e70056e77037a308e8687a4cee06e5612ece8688a4cee7103611d0d03e8a4cee7103611d0e6688a4cee5103611d0e6688005ae9303611d0d0567a4cee06c23a1a0ac1280056e7703611d0d00570000277033a1a0b8126005ae933b612d4e8687004ee06c23a1a0b84870052677033a1a07c1270052677033a1ccd0127005267738819d0d0127005267728819d0d0127a4cee06f4611d0d0508a4cee06c23a1a0903e8a4cee06c23a1ccd0488a4cee7103611d0d048800526770361280e8687
  | 7, 9 => 0xa4cee06c25d9d0d0128a4cee06f4611d0d04d8005267703612d4d02e7add267703611d0d05680000277033a1a024026005ae9303611d0d003700002933b819d060126005268703612d4e8687004ee06c23a1a090027b35267703611d0d02e8004ee06c23a1c4d05c7005267703611d0d03b7a4cee06c23d9d0d0128005267703611d0903070052606c25a1d0d0037005267703611d0d06370052677033a1a0241070000276c23a1a0b805600002931581b08e8686a4cee06c25a9d0d01280052676c23a1a07c0570052676c23a1ccd0057005265b03611d0d003700002b703611d0d056600002cb3b81b08e86860052677033a1c4d0127000029303611d8e8686a4cee06c23a1c4d0488000029303611d0d0356005267706819d0d012700002933b3a1a02405600526770361248e8687
  | 7, 10 => 0x526770369b08e8687005267703611d0e2307ab5267703611d0d0128a4cee06fc612d0e86880000276c23a1a00a026add267703612d4e868800002933b611d060056a4cee06c23a1a0904480059a933b819d0d0127b5d267703612d0e8688a4cee5b03611d0d0308005267703611a05c207b35267703611d0d048800002b703611d0d003600002930361290e8686a95267703611d0d0488005267703612ecd02e7a4cee5b03612d0e8688005267703612a0e8687a4cee06c23a1b8d0128000029b3b81b08e8306000027703611d0b83060052606c23a1a0a0037004ee06c23a1a07c027004ee06c23a1ccd0027004ee7103611d0d0027004ee5103611d0d00270052677033a1b0d01270052606c23a1a060037005267703611d07c307005267703611d0e630700526773881b08e8307
  | 7, 11 => 0x5267703729d0d012700002933b86b08e8686005263503611d0d05670056e7703611d0d050700526770361304e8687b35267703611d0e268800002933b9c2d4e86860056e7703611d0d03070056e77037e308e86870059a933b611d0d0057a4cee06f4611d0d0568000029b3b81b08e868600002933b81ae0e8686000027703611d0600260056e7703612d0e8687a4cee06c23a1a0ac0580055a933b81b08d02e7a4cee06fc611d0d0308add267703612ece86880056e772d81b08e86870055a934381b08e8687b5d267703611d0d030800002933b819d0d0126a4cee2703611d0d0488a4cee06e5611d0d02e8005267703611d0d0527004ee06c23a1c4d0027b35267703611d0d03e8b35267703611d0e6688005267703611d0d0487005529303611d0d0567b3526772881b08e8688
  | 7, 12 => 0x4ee06e5611d0d0027ab5267703611d0d005800002933b819a05c126004ee06c23a1a0b81270056e773a81b08e8687005267703611a0902e7a4cee06c23a1a07c128a4cee06c23a1ccd0128000029343819d0d0126a4cee5103611d0d0128005268703611d0d048700526770377308e8687005ae933b611d0e268700526770361220e868700526770362b08e8307a4cee06e5611d0e2688a4cee06c23a1a0901280052606c25a9d0d05670052676e5611d0d0057a4cee06c23a1b8d0058a4cee06f4612ece868800002b53b81b08e8686a4cee06c25d9d0d005800002933b81b08e83060052677287e308e8687000029303611d0d0266000027703611d0d0606a4cee06f4612d4e86880059a933b81b08e8307a4cee06e5611d0e6688a4cee06c23a1a05c12800002933b611d0d0056
  | 7, 13 => 0x56e7703611d0d056700002934381b08e8306000029303611d0d0586a4cee06c23a1a05c0580052677037a394e86870052606c23a1b8d0037004ee06c23a1a024027005267703611d060127add26773881b08e8688add26772881b08e8688a4cee06c23a1a0ac50800002933b611a05c05600002933b81bd0dc6860056e933b819d0d012700526770362b08e8687000029343611d0d0056add267703611d0d0488a4cee06c23a1c4d0128b5d267703611d0d0568a4cee0d03611d0d01280052606c25a9d0d00370052676c23a1a024057000027703611a0b82e6a4cee5b03611d0d056800526770377b08e868700526773881b08d02e700526772881b08d02e7ab52677037a308e8688000028703611d0d05c60052606c23a1b8d056700526873881b08e868700526872881b08e8687
  | 7, 14 => 0x52677037a1d0d0127a4cee06fc611d0dc6880059a933b81b08d02e7005267703611d0d01270056e933b81b08e8307a4cee06f4611d0d048800002933b81b09683e6a4cee06c25d9d0d0508b5d267703611d0dc6880059a934381b08e868700002933b81b28e86860052606c2541d0d05670056e7703612d4e86870052677033a1a024057a4cee06c25d9d0d03080056e770380b08e86870056e7703611d0d0607a4cee06c23a1a0900580052606c23a1a0ac2e7b5d267703612ece86880055a9303611d0d0037a4cee06c25dad0e86880056e933b611d0d0057a4cee06c25a9d0d0308a4cee5b03612ece86880052677033a1a0240c7000027703611a05c02600002933b81b08602e6000028703611d0d0026000029303611a05c266a4cee06c25aad0e8688a4cee06c23a1b0d0128
  | 7, 15 => 0x526770a81b08e830700526770372b08d02e700526870372b08e86870052676f4611d0d00570000206c23a1a0b85660052606c23a1a0ac3e7005267103611d0d05670052606c23a1a05c037005267738612d4e8687ab52677037e308e8688005267703611a05c2370000293033a1a0ac12600002b13b81b08e86860052606c23a1a0ac487a4cee06f473308e8688004ee06f4611d0d05c700002933b81b08d02e6005267703612e0e86870056e7703612ece8687a4cee51037a308e868800532933b819d0d012700002933b81b94e8486004ee06c23a1a0b8057a4cee06c23a1b8d0508ab526772d81b08e8688a4cee06c23a1a07c058a4cee06c23a1ccd005800526772a81b08e8687a4cee06c23a1b8d0308
  | 8, 0 => 0xa4cee06c23a1a024f499dc0dcac23a1a1c01499dc0d847434359a933b81b08e8687004ee06c23a1a004c00a4cee06c23a0c1a933b81b08e871343802933b611d0d0056004ee06c23a1a0b8d499dc0d8474340f9e933b81b08e873343d26773881b08e8687a4cee5103611d0d0e00a4cee067434049a933b81b08e868243d267703611d0d02e7ab5267703611d0d0f499dc0d8474371a1e933b81b097674343d267703612d4e8687a4cee06c23a1a0ace00adcee06c23a1a1a933b81b08e868283d267703611d0d0307a4cee06fc611d0d0f6ba4cee06c23a1a1e933b81b096874343d26772d81b08e86870052606c23a1a006c00a4c0d847434159a933b81bd18474343d267703611d0d0057
  | 8, 1 => 0x15ba4cee06c23a1a1c01499dc0d8468173002934381b08e8686
  | 9, 0 => 0x2933b81b08e8686
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0xb2618e728ea2a78f12e152f6
  | 3, 0 => 0xf7dc755ff5997c0defbc2cbee84e7831e6fa4bebe67fc0bada4b0e15d4dffff5d1af151fc2c0125ac246f52bba54d865ba241964b9aafc35b288f008b051d005aef19856aea5533bad4a8962a5c4a63f96caa7728e32ab9d87ae7ddf85a3e0dd859e921684b2a8e87d0299207c6672e7763592e972860d1d6e995ff96dcf1dc76750dedf653324d1648404706085cef75f70bdd659fe9b6e560a376e53e665294fb0fd234c47719a49e4c6f845441ae5420182ba4148ce023d7944a33d2b78623822bd37348f7f6c307421c82ae9d69e2642e6a620e8e2e21d518243188ee53e10b9bd240f6957650d9a7dfe0d7af83804e6fafa04d90af700936fab00786e55
  | 3, 1 => 0xff2f1d4c
  | 4, 0 => 0x53ffd9bf539dbbba53740ccd516875d75017896e4fb8fb454dba63ea4bd993d44bb9245b4af71575499318234957eb8548cd00124769c127468d4080452666ac401eaff83cdc80c23c1509713a6ea39b379473a33748bef23528329631d2aaa530b66c022e8927962e71cbdd2da974472b33a79a2b1e3c4e289e2d9f265aeef9252ffb662232db4f2214ee5e20e29c6920c79b131f7e4a0a1edc8c401ed0555d1db58b811cc0f08e1c3886ae1c0b5be41aef199f1981b97018dc92d6169d9e0e15dfc08a1483b5f811d4dea90fe538f80e4560610e01a5180c781f530ba8d2d30b3dec370ae407d406979c5303a274d402a1f341020729520077193b005a84a2
  | 4, 1 => 0xa6122003a18abc3da1622f20a0c6355aa0c53aa9a07e6e3f9ff2df6c9ec795a09e23904c9d5279089c0709189ab0f6ae97a6637f971fb9d993de945493b9fd2a91a585f78e3e84b98c82f6198b68d9988b587c8e8a8e52b585a6ad2d844782c683e6fd2383dedc0d82f78ce982604dbc824dc89a8141277880e94460804da3507b9ff9677b8a7cf87ac150af7a5b93f379c5265b77acd85c71167b0770ec96d270d5c4b76feb82bb6dcdc8ad6d620a086cbaa0c06c4a5e106c223d136a5c326268a186cf680b61b265ed78f2659347a3653324d16355c7a162739c1b625c9efd5f9cd3fc5e43ac6a5d90edf55bd8774c5b572c6959d7a3255871e9f55700db06
  | 4, 2 => 0xebc6e711eac9db76e9fe80c5e8316e1fe5e4b935e4ec8589e29bd3b6e29621e9e23403e4dff7d83bdf3067bbddfcfc10dcc99efdda49b8fbda463032da115032d8d62f59d87c391fd7086c10d7044e4ad60c15aad344b21cd2adcabfd1af151fcfedcb0bcf6f08d8ced2d1f7cc42c616c92a49ccc7a1b5c7c6c36befc665bae8c613d2fdc5c019ccc468d52dc3ec06f9c3cbaa59c2e9db4dc245a011c12d83f9c1259cfbc0549c50bf74f80abdf6f5a6bb500e03bb2393e4ba82a3e7ba5d0b5cb8ec73e1b894416eb7cff34bb73ff717b2577004b254650fb23b177fb20ec5bbae4ee129ad30d33bac806a48ac6523c4ac61c8b2ac044004a9bbfce0a6625129
  | 4, 3 => 0xffa64cc5fefc3569fb067bdefaf77c1efa9a3ad3f9be67c0f656b14df5113af7f4fbce03f4c5a52af19a5043f1226ecaedbab857ed3b590cec5fd50d
  | 5, 0 => 0x1c015d471b4e5da51a0d947e19fc6a011886263416a5de0b16405a81161952f515c1564b15c1005f15a2b115154afac114e6a73f1483b5f81424a48b126d8968125f513d125022ea120d2f8c11e97d01117abaf21137088f1097f3d4103f063f0fe5bfbb0fd7f6b30fae748a0f21f2280f1766ef0e59ec770e11f5cf0dfd84280dcbb86b0d943d910cf9301f0c78c9340c5eb1a90c1613cf0c13988c0bb3ca160b80d5a70ab731c60aa30c870a8d3b4209a669000927469508bcbfb5082dba9f0768b5f70714a1fe070364bc0702d7a106a5269a057de42605672ea6050101ae040b160b03a11fba020deecb01a9e5a700f11e5c0062e1cf004704f90003bc66
  | 5, 1 => 0x3723cb7236fe72c336e9be97368d30f136441823360baf5a3599c1f43532c7b134874cb73480008b34377db8342827bb32cae5cd32b4e43a3212e0ea31f34cfc31459a2f31087acb30744f56302e3964301b578a2f60cf482f50a7ee2f3b36bd2eb03ea42e7f90aa2dca9f422d3420ba2cf4fa4e2cea33f32c3edc0f2bde0e502ae791292a3dec7729ab964a299908d528d37b2128c9955527c613cf27a52a03276af93927329070271e79aa26c8ece725603668250f6e7823f1a192226232d022416359220efe9c21bb223721b7c10a213ff41320fe560720e26b6520c1d6a020423b42203743ed1eda0ef21ea6ff7d1db00dbb1d1faeee1d1e59d41cb29b2f
  | 5, 2 => 0x59cab0ea58c6289e5809197c57b75942569904c456430ecb562521da55191e9b5456f88d543694b35416f2ef540e931c533f1773532df9345024a4aa500465034f27e45c4f240d484de67e1f4dc98ed84da3f2774d34a8ad4c8cc3f54bd973b74b91da824b61828e4b5e0ab24b579a3f4a87801a4a09b47348beb46c48b7ea3d489b7b5a47a3fb2f46f1ce2f45eb4b3645d580ac44c830a144ad86c344904200448c2a8a438aef0c437dc20b432f257b41ffc89a414b30d63fe362ce3f7d85243f7bf8cb3edf98553e104bd53e08752d3d4f52403d2423213d0cbda73c5a88a23c3fad143b7f87f93b36e7d03a6d4e813a128a1839d77cb8396a67a037e20dbb
  | 5, 3 => 0x74bce0ef749593e373ea2d2573c8eb5873c3398b713c2aab711f5bce70e9e16a70e3372f70c4196b7066b62c6ffc268d6fe4a73f6f2a13b26e881cce6c0851196bf7f0b26b268f726af742d96ab901c16a9cea126a0bfdb069fbeca569d3db6d69a950c168a0455b67bf8b6367952d586777d05f673b67a867392d4c670cc915664edd3866009a2b657c0b99656699e5654d04b4652699d9650bdb8264720c8264517323639df489633a93336298e3b8629021906272470161e57e4661a50a6061a4f636613e006e60f0a098603114925fffe9995fa931dc5f9b7ee25f569b8b5e88f0455d005c405c8cb1b65c38a72d5b3b9b925abdd0595a5606cb59d1d3a8
  | 5, 4 => 0x963a952695d52a7694cf8c76943d16b09420276993f3206a93c2a95993bab7a19323ea94922f37519165a7c59116b20f90c95239908a322f905065b98e3ff04e8d32020f8c9ec5628c81a0ff8aeb7f628993fae9897937ad8961e159894f8c2a87e990d68783c8ef8753197386a7812686371dd08628e5a585ff196a85f2bccc85034df984f5fd5084c36459848598c084177c44835bf48b82f637cf82c2c8d98221ac548124aff580b1c2167fec00ba7e3d1f3b7e35089d7dc6370c7da86e357d681f017d5e8e777c0cc45d7bf6f3187b75c7b47a0309c279873aae792a46177927f2a07889c66b773f58f776ecdcd57680677475c7d3627555449c752febed
  | 5, 5 => 0xb3420600b2a85551b1f4b2b5b0f334d2b09e2d35b08c7ae9aefcf505aef6ddecaebd2d87add0a317ad68108dad450087ad30d33bacd222d7aca8202aac241a3fac1c3141ac14fc78aabb2bffaa9b9e14aa9129a5aa065df7a9e169eea9be1b10a98ae59ba98a8ee3a88d8348a7f37cdba7309b25a6b0d606a68d6daaa6415ad4a3fbb637a346b9a7a33d54aca301f64ba05f7b88a0225c24a016f7709fba5db59f2219c29eabc7b99e36a4949e098f4c9e03f9ac9cfc76879cf931209ce236d29cd90fa69ca427939c8312ae9c1b952e9bec1a889b24f4789ae332109aafbf139a171dd199c8652a99c75a219994a804993322ea989ee96a971106b097009d8b
  | 5, 6 => 0xcf73940aceb5ce86ce2d1d67cdb563d5cd496486cccf9706cc800186cbdf0667cba8454acb9bbb3dcb1f8ee2cb10faf7ca2310d3c9e568b9c8eef009c8759402c80f9be6c73da500c67bbe49c631ea7ec621762cc588fb10c49a79c0c43dfba7c415c851c3eab1dfc2f7af38c2e88633c28d344cc263f6c4c24eb835c248f56ec1f3bbaac0ffa465c0baa3ecbe714384be26d8dabdf0014fbd98de31bd95f188bd92e91bbd58fdd2bcea483ebc4ed660bc4b53f0bc47ec88bb3fdc09ba04920db9d1d6a4b9cb4541b9b0efebb967e0bcb8baf175b85de2a5b829a27fb7af0a77b79a09d4b6aefbc8b65c5bf9b61563deb5bc6ca6b55fb872b4fb9dc0b49ee3e0
  | 5, 7 => 0xef39bf54ef33c760ee1d518beda2d7e9ed79d378ed703eedecfca75dec91f2d4ec788206ec41610bec2c3618eb502a93eafb1f6cea4e5a6de9ada558e9a2df15e71f82cfe593a3fce52cf161e4bee906e43b33b7e404b782e3530f18e2ccdcdde2abf40ee15e56eee0cdc82de0b5be10e0725456dfe6f47edf9ef226de8b42e5dda24d6fdd8f60d4dd4eeceedcf727d0dcd85a79dc3a3aa1dbe1cd21dbcaf0d7db34eb08dacba453da53424dda49b8fbda115032d9fa17b4d9f0ad18d915cdfed89ffc9dd84896fbd75e1d7bd7578d0ad6a173e0d65c029ed59cb74ad507ac5fd3d1ae6ed33bc40fd314d19bd30ec236d25a586ed1da5e78d03557cacfe755d3
  | 5, 8 => 0xfe27a1c4fd2bc0e4fc4c5ff8fc3b6bb8fad1db9efac20f99fa521379f9f34450f9bd12a6f8c52884f8836538f834366cf7f7baabf71ad200f655d38df6555c33f633235bf5b8ee12f590a49bf581341af4fa78e9f3a0b3bdf284c068f0cc11fbf0c9eb9ef068a859
  | 6, 0 => 0xdf204a70d9ba58a0d89ab740cc7aec40c92482b0c78c9340c7710200c451aa50c324d100bff913c0bec0f080bb3cc260b54d5750b3f4a690b3021640b2e5d740ae326900ae322ee0a325a2809dd8b1909757c0b0922a6a7091b42110895da1007ffc32e079bc42f07967f7a0735ec7c0704b75406f4eb0406eb069f06b58f3a06a5ae70063f13e605534dd2054530ac052e911a04d69cf104d60f9404b2b086046465c4044dd72203ca9b790395eac5037d430702d0789202b5abfa029cd0cc0261ba5302286ce202102d7001d662b101bb961901b6345001b26eed0162db46015fcc60013a73b101342494012115e4011d478800e2784600533c880025fd80
  | 6, 1 => 0x1f4791671f252db91e293d751df4bc641de19fde1d400dd51d2670801d1e59d41c9b97291c9592e31c86bc941c8140171c44992b1bfada681b4b8e9b1afe4d061a9b2f501a444f7219c2d3a719a429e7198834ad19165a0f18f3b86618def1791881782b1858b02717fb1cfe17d49ea6171770b116dc98ff162ee16d1629db1d162314f21581b5b514f8080a14e5030114ae55e514453ebf1416991013efe07b13d9781b13bfcd911354cb3c1351d5a21342636c133bf71c12a0d946123ecc4111e8108711e23e6111d3dcd8113515bc1119185c10dcc9f210176f321016ebf00fdaacf90f43039c0ef13cb20e7fc9af0e59ec770e49a0d60e1586fb0df42fbb
  | 6, 2 => 0x2c10df382bd3821f2bcd1f012b58da552b2d63652b2ca1862b0d09032af471c32ae4011a2ad0f4c42aac93832a8b939a2a658faf2a1e04e229ad4f00297d0f4129742288294b47b3290aac652901f19828ca8b2d28b767ce2823a6db280bb8a828035ce627eaa3c327b4b74c2794186f270d7e5a26e6ffb026cf07c9266f06a1263f7bed261fd17825d30fae25ccb0a9258b389f257eaee6254d3f0b25391adc2505fc422505ef6c24dc457724c48d53247ad8a12444233424285c8624202bce23e90181238c69062362f8512349f8202302e6fc22d0215b22cf9786223185bc220efe9c21b436f121a1385621918fcd216d5b15215025cc1f6a45871f5e5939
  | 6, 3 => 0x3d1847df3c49ec1a3b98ea0a3b5e73303b539b9d3b2438b73b1e42823b06bdde3a917f2b3a6a6d823a4971ce3a389662399b91be3958330538f3f3b238ead6e938c8dd4038a3849137d5da9937c6b19437b15336376cfca23712f46436af5c6b3655489a362c401536032b553596bf16355cb3af350c23e234c8b36a3473d1493473154b3456cfd33438b56d33400dc13317baa732f6e34432e7022032e2417e32ae7dfb3292bc68327e37243251b2f332512de7323b75c4318cf9532f6eddd32f6693ad2f634af12f4c3c2a2f47dc702f0bbb7a2e669bea2e5226492e33663f2e1f310a2dcd46222db86bcc2d07df992cb6090e2ca74dac2c3b06e22c217f34
  | 6, 4 => 0x4c9c46784c6d78224bf0ef2e4be934154be8baeb4bad94104afeee464ac5183d4a6a91c54a55a4d949e5d4b249c5e66249a42d8a48eed1b148b7a31a4896d61d488342c047f9316447e46f2347b6310947935af546cff8f2464329cb462bf02545d202de4521287044cf71d144c81402448c145e446b2ed643e696ca437e0cf14360d3ae433159e0431044fb430b48c84285ffc44257e7694241bf4a4222294b4207aa894204add741f93ec641ed2fff419caaff40be137340a4501e40a3d8c4408670ab3fc3fd923fbf861b3fbcb6073f77849b3f0feb923edc756e3e9cf7643e15d5b13dff3a793dd223f53db69c7c3dafa88c3d6edbac3d6ac0023d42141a
  | 6, 5 => 0x5bbad3335b7b2cb55b3b9b925b156ff95b0553275af48b4d5ad920635ab1eabb5aacf55c5a395e995a2cd7955965e380594cd42958313a7957f4053e578b01f3576cbd8a575f0220571bc3635708edec57077ace56519c31563c824f560246a755e8eeb255a2cff5554d080a54d5f27e5476779e53fb654753f29f4753f23e1b53f20bb853a76d1553463f3f532a7dd8530d93d25307e20552d0746e52acf51a52056eb251d553315187f35b518616db515b1d83512e8d5050fd52ad5093e7c95072d2e4501d7dd14fe088504f69c9b14f4affed4f316dae4e537d324e06de074df4aa364def9c4b4d8f55544d747cc64d461d654cc348224cc324ce4cabfabd
  | 6, 6 => 0x6901b58e68f57c0e68c9386068adb5a46873285c67a45b54679a40b3678b91d76786a8256762ebc966ee9aae66ec6b8d66e789d466cb56a866b0ed506684919166583ba365aada1b657bc64a65177291645f61cb64531ebf644ff6d163c14e9f63b02810638a901463654bea633ea88e62a19096629a9fc16295b2666250fbbe624e6a4e61f9922c61a2afbf61a2a103618f788a6187309c616d7d26614d3a95610a617960a3bd58609aaf365ff513095fef60a95fe5b01b5f854b285f24fbaa5f1da87a5ebcbdf95eb2e6a85e8a72a65e7c62b05e7a19d95e5455395e2486635ddfab505daba0fc5d4f0a2b5d2e4c5d5ce001c35c2b97355c130f4c5bdf2d08
  | 6, 7 => 0x75ad0e6975684b597531cf2475158fa374cdb472749ddf657482654374645bbd73f3964a73f0c63673116d4372f44fec72633618722c51c1720e75cb7185a7eb713ae937710059e6706fee2f700ec67a6fa03afa6f9645066f75122f6f54fa946f4c225d6f303eda6eeca6876e9b3e076e8f44396e8ac7336e7d81fd6e75e5586e5e67806e53d9886e50f1616e4ccabd6e0c0ddd6d9a640d6d83d56b6d6752436d57a0f26d4b44466d179f8d6d0ee4c36cc762f06cb2c1206c6e63316c1b4f346b5b09956b3387946b284c8d6b0e2ee56b0aebeb6a98d98f6a740e316a6374fd6a544b9f6a4986bd6a3f9a1269f428ed69eb01fc69d8a44a69b34b9b690b09df
  | 6, 8 => 0x862931da861533f085bc8e12857a9774856ed49585658341853344dd84d469738429abc383f5a40983f5925083eeae1283b024b682f8d1f082b4e9b2818e672880cc91f58091f577806c9cc88022bbae7fd9fcd37fd27c147fbeb9c07f71b60a7f638da37f4d80037f3b22517ef1e3d37ed5c9487e825fd07e6977c27df7cdf27dcb922b7dbdda7a7d0be6007ce9e1b17c87d3eb7c333c077bf797c77be1901d7b6ff6557b0947fe7af736fc7aaaec607a69a7c57a63dbb879a203e8792569d57920cfa8790b3de178d0e78f78cca38d787f4b1b7877cb647859f26c77e391e477bfd1b877957e7676a2ea8b766fa4577656cd66761beb0b75c66a6275bee839
  | 6, 9 => 0x95a10473958b332e955a0c5895593dd095005cba94a678eb949a571e94612d409459e338945051b693b941b893abb25e93a579709394b9fa93852ade935aee7792f64c1792b3486c92b30d8a926e640792329446921ed05591fc853591c68d1a917e2a9f91395b2f90bc5f7c9055a4df902c89068fc96e8e8fb96c858fb790058fa953d48f62ff888f625db08f5f89658f4bcf0e8eac98368e4c121b8df548198c9a64cf8c6950e38bd47d1e8bc3e6488b8cb31d8b7530bc8af77e568ae8c6bb8add73e78a83caa58a756f6d8961e1598902bb228842fa83880d7a4987fd89d187e366e187af9f3f875524e7871bf7ff87048e2f86fbd9c286760c1e8631520a
  | 6, 10 => 0xa1d432dda1c85f54a1bbdec2a196c514a1289174a121bd0fa10dc3cfa03f7dc29fcde4559ec4e7aa9eacc98a9e9d89429dc12bfa9d6b81549d5e197f9d5d15959cf4eece9c834e179c7b88959c6bd03f9c6bc42b9bbc2f9f9b15671e9b0b7eea9af63e669abb2dbe9a1f1e509a150c8499fe096b99fde27399d19efc99a574f3998c3f159972f1b5995cf0db99457303993a3478991b97a49886d87298866745986c3fdb9868132d984c00349814800297f7280b97d8be7797d4569e97cd629497c0b45a9792148e9775080c9768f3299746164197335ffb9729a3bc9725862096e866bc96a0264c96827a7d9652cd61962e1950962c55609614607995f53a68
  | 6, 11 => 0xaea2a918ae7a0587ae4cc690ae01d7c4addd40b6addca5ffad976e2aad1c2ab8ad08ddcbac76c3b2ac4dbe2cabe156bcabca5180abb1647fab53a84bab505ecdab3aac20aa5eca9daa3403afa9d9d70da9c2cc69a993b898a951d4b2a9270939a918a39ea90c7a44a8f73801a8e4842ba8cd146ba86757afa7e6e279a7e31a13a7d2f5ada69b54a6a68f0167a6875850a68734e2a6781263a6675b2ba64e4628a60854eda606f1c5a5e74008a5527ab7a54c5e27a541288ea5097f39a4d44ce7a4c0cb93a44e72c7a44dcbdda3b09031a391b07ba37b4b2ba353b5fca348da46a340fdefa33a472ea2ee93eca298504aa290daf5a24c2041a218e92fa1fedb89
  | 6, 12 => 0xb8b7734eb8a437a1b8706aafb8305f92b8273866b81546f0b80d50dcb7fd22dbb7e64037b7d5b7eeb7bed184b7a78bf8b79181c8b784b53bb73cd3fbb7345bdfb72add5bb7259a94b7066b4bb6fd7e2bb6e7ace6b6e2d779b6dbb2d7b6d674b4b6cc551cb6b92e55b63c861ab561d58fb5575635b51eb934b50b290db50862f2b4e15fc4b4d6852cb4bebe1bb499656cb434f25ab3ff44b8b3c684f2b3ae3754b397fbc6b39269f2b3797be1b36ad75cb34eec3db2964066b26cc816b2249696b1f92eefb1cf9cb8b16f9340b12a5f2bb05d470db01db536b01cf7d9b0072694affd308caf60607aaf4b79e2af262133af1fd0f1aef3bfd5aed91852aea69091
  | 6, 13 => 0xc87d1a5ac8305ae5c810ae1bc7fde89dc7e3ef30c7d2dcd5c7830479c716983ac70b491ec706f7f4c67638fac6452a29c6309564c622cf45c62230a3c60336d5c5eaaf36c5c598cbc57c2319c572fbedc508eee0c502d00bc4fc14b6c4e29064c4826d83c464eb76c3ef123fc37e2b11c356195ac322dbc6c2f1ab31c2cc0e16c2c4a980c221c35ec1ae02d1c1559551c091d47bc02e2112bf7df877bf3844f0bf03eddebef76c90bed50bd0be7bce06be273fb2bdb8774cbd316390bd283c64bc93fc22bc5ffebebc4e32acbc1d02f3bbc95a5bbb8eeed9bb3156d3ba4a3106ba3740f2ba23c8d5b9da0a78b979b53ab942dbadb92a7573b8eab8a1b8c8972e
  | 6, 14 => 0xd72b19b3d7278577d6fc841cd6c7c143d6832197d5c38db8d5514d7dd4c93c30d48a85b4d479aa43d46985ddd4545194d45167a3d3ca9131d3bcac58d3b4eebcd3b4c5ffd331e4d6d3115c52d2e55c37d2b7c03bd224d1e2d20d3a67d1f5a9b1d1f2a4d2d1e572c6d198b0d0d18e9066d177128ed16add17d116d28ed08fc858d08fc4b6cfd848dccfb2d779cf91cf70cf0ff712cec0854cceb889cfcea1a891ce88e6f8ce88e356ce7fbc2ace26d9f3ce15e131cda453ffcd85a649cd6e3692cd2ff969cd12bc65ccf74ce8cccbf6a9ccaaf201cc2738eccc256c97cba1d0b0cb1c841fcae24279c9da1259c9d9bba1c98494c5c9787fb2c92d4f3ec8f95d47
  | 6, 15 => 0xe3a9fe67e38805e3e38547d6e3834075e37e3d16e37c2621e366482fe35aadd4e31acb46e30d2881e2d3164ae2c2543ce29f8712e2413c2ae207df2ae2031a89e1b54964e1acc455e1003e93e05d11a9e04fe858e0094459df9486c6df215f16df1874d0df137964def6a67aded10a19deb241e1de8b9341dddbe2fddd7002a5dd34c365dd3389f2dcb44566dc9ecac0dc9db6c4dc88b039dc84b1e1dc78fef5dc6dd6f9dc1e1c8fdbb78f02db729d7adb4666ebdb31921fda377c3eda2f20d9da25dc48da0d2cb6d9c5bf72d9b8f6c1d9b815bfd9b2bae8d9748bc0d9184f08d90c3975d8ed9437d8eba954d8705c51d818be94d7d13c50d77af152d7507262
  | 6, 16 => 0xf46171b6f42a92c7f42a6517f4156474f3c5b073f3217c9ff30ffea4f30cc92af29b4518f28a7e43f26d9e65f2572dfbf2539bcdf23d564cf212b349f20034cbf1fe7222f19eeaaff19b639bf178f8ccf15e2c34f1539cf8f0e27302f0a83548f08e2aeef07b83d7f029b7d5ef901156eeaf658aedf4b4e1ede45e7aedd2efa3ed703eeded59e0c9ed2f8a79ecfd4679ecc3b2f9ecb2f069ec77f4ceec5eed7eec5d2836ec3dd899ebeae7fbeac87276eab829b1ea89f1e9ea7d09e1ea30ab46e9d1e3bce9896edae8f526d4e8af175ce871209ae856cda3e7cd813ee752397ce7022426e680c686e5c105a3e4c6efc2e471eeabe42d3545e4101f1ce3c4febd
  | 6, 17 => 0xff846ad2ff4a5ec2ff3b5d17fe66448cfe467f69fe0f652ffd4e4f5efc6487f1fc3f2ab4fbecc546fbc21157fb1f7386fb0439e5fad120a3fad0b21cfac2a8b6fa88b855fa817f4afa03a3faf9a8ebbdf98ba328f91afd75f8b34856f88398f6f7fae55bf7d46330f7af0a81f7a28387f780f7bcf76c5b1df73e5a4af65bde39f6317f80f5b6f9adf59f2424f58fed77f584b50bf5666670f554745df54dcc61f52e29e4f49478cdf48a9f2a
  | 7, 0 => 0x1de19fde1d43e2f31cfa7d211c991a461c86bc941c4db2ac1bc3f4491bc217c91ba2f99b1b8b63f51b539ccb1aca909d1aada1981a961f371a0b754b190653ed1842def5183967f317c61bf017c43f70172e68c416e7fbab168a5ff71550a7c81540d3d3152f7cad14fc82981445069c141b957013b879c31340f26f132625d712ea235211d91d6010e8156a0fb9c2fe0eb775c50db2e19e0d64a54b0d5c927b0c8a03440b8fed630b1a61aa0af632e60ae0510c0a391a3d09cbdadb0976443c095ce55b094567830927d20e06e278b305f52ee8058cf860049a4b9e048c08bb040935cd0391f2da037d4307028ea09a0217e1fb020f648c01b5409c00bb2abb
  | 7, 1 => 0x46d3d51246ba76314642d2444633432844aa9d7f43a7f21b4352bfbe424961ec4246d02241f7dc7440d129fc3fdf57b03fbcb6073da596a03a4ac7683a4971ce3a1dc8dd3a08d4f7398489453936513738df6a543892486a37bebb7e36a3aa9a363e5d0235f031d535b7da1e34e7f35f34a2a6503491b08433e105d333400dc132e111ff30bf5e38302659c42fb9fe4a2f74af262e9b62b92e8fa8672da14cd82d86ec882d3bc3f22ce2e3bb2ca1b12d2be8cdda2b3d75ae2b2d63652a4396c029a3747f2831a12427fd175b2723c0b42689e1a4250ff989247a2c4b2415e3a8235948bf214956512131d87921163dd4211258651f24e0e71f0f5c741eec1735
  | 7, 2 => 0x61ce157c615666f161336b2360b99f4b6015967e5fc7341c5f77a22f5eb2bdeb5e8f6f065dd03d235cf6217b5cdea3a35c5ad1435bd521835bc95bc35b699c0c5b6453e75b465b125ac4f7115aa2524559ab4382598e6b08595d728759450867592ba9865923df7959142bae58b12da1585cf8ea5842ac4c583387be5779a7a657154f9b563bcaec55f10fae55c3f31355b7bfd4552e762f54acf3d35476779e54690fc9532d0529532b28a952cf681352ae389e5207e9ee5203c47f5170fa3b512e8d50509e83454fabefd54f80656f4e510c8b4cabfabd4c538d3d4bceed0d4ba5eca44a90e19b4a5566a74a19ba544a0d21364861652a4853c3bc47d460f9
  | 7, 3 => 0x834b5392833b4a3282d25b1c82a74ac5827eefa881ffcfc780bbb6df80748b73806665898061f16a80526c49801c4edc7df6082e7b96537b7b1f400f7ad4609379b5103e78d0e78f781bc2b3780444db77cbdb8677b0e8557790a8ae775ce56a773bd0857572c1ca74cfdba874b40c40735928f6721219b671ec7cf871b3d8486fe6eecc6fdcc79f6f3b51976f0e17086eecd8eb6e64401b6e0874756db74c196ca2d5e86c1c76d76bfecd1b6b2260f669050b2a676cd665674d8a846727ee2366da2e8f6640823c66103cec6604739965f8ba8b6597d5916565f505655aa831651f6bf3650a5db8642be2e9636e543d630fb69a62910418624e6a4e61f9922c
  | 7, 4 => 0x99dbe56199ca64cb9937265c98c72ce2986f1ded98239b5b9775080c973044fc97143aa396bbf4b396731707962c5560961fdc3c961a24c295b7b21f95812e94948b4d11946361ae94209e9393c3e22392e3730492e1968492960a8491fc853591d72c8691721309913d0bd290172fbf8fd407808f9309fa8f625db08f4bcf0e8e077a668d1dc5658cddf6458c73d7bc8c60d3328c5dc44c8be070328b0c90048a98b37b8a96d6fb8a7f549a8a127a2389fe8aac89534d7088ff65f088fd897088e60b98885febf3876ab20c8727c28d87179e2785dffd2085bcbadd8597af7d8595d2fd857e509c8566d2c4845fc9c3843ccc33843aefb384236d528418f561
  | 7, 5 => 0xb5a5f486b4be45bab47b072db40de4aab3cf2e2eb379fb7cb30154d2b2f96e79b25565acb16a4623af6faa8caed677eaadcd8f72adcd8bd0ada42315ac98e26dac1c3a9faba22e92ab386037aa827b7aaa15593fa95cd537a8df97caa8a659e5a843669da83e05c1a7ca96cda79f97f0a79dbb70a784b480a7837ed3a76ebb37a7429117a6d080eca6a8f666a64ce32ea5bae174a5205cf9a4c0cb93a43a80c3a41e829ca40789d3a3cf4460a2de87c2a2c39f52a1c0349da12cd959a0001d1e9f4f299a9e79f8fc9e4fcd8e9da65d569d6be82c9c760c0a9c2173b49bf033419bee56c19bd6d4609bbf56889b2f5d339b0cfd839af61d609af440e09adcbe7f
  | 7, 6 => 0xdf1dc573def95d33def03607ddfa2eefddaaed06dd6cffc7dc87103bdb8cfa5adaf2bdc0dadb3fe8d97f048ad8ed9437d88127f8d78b074dd6e72c01d6e6b2d7d6302403d58a0557d5812c31d3aafc48d38a8494d37a4ffed0a2d4aecff39b5acfc9d167cf098723cef2094bceadeee6ce9bf34ecda9505fcd02a5c3cceb27ebcbfe784acbd726c7cba1d0b0cb2f9075ca7dee23ca46ed66c9afa1cbc9adc54bc99aef50c97ec512c8400c06c8163fcbc7a62054c696e1f6c57c9c43c5016d66c4d3a92dc3c6d52cc2f1b80dc2d48db7c1e0dde1bfe49545bf0a15c2be3e05adbde0396abcbe3809bbc95a5bbbc8daa3b97cf07fb9252d5ab8cbfe8eb62b5b51
  | 7, 7 => 0xfff3a406ff312b0dfd2a49adfb7f487efb32837ef9b294d4f99935f3f892a0fff7194720f704c9e6f67faedaf6317f80f4efd794f4d69c36f451128ef33488f5f26ace51f1e581c0f18ef8c8f183bd92f08ab402f079be36f05dc0d6efbaafd4ef31dfb4eeddd22ceedbf5aceebf468beea639a3ee3384f7ee0230d6eda9b923ecf78a18ece97530ecd8a1adec8e966cebf037dfebbcd77beba2d7c3eba20bfceba1b544eb76f58aeb5cbcd8eadbc1aeea83f2e3ea74c9deea01d98ee8cef197e7f25f86e66f98d7e586764ae4d6cad4e4c3be70e264ceafe241ccf9e1fa5474e1003e93dff37314df8070efdf6e730cdf474f81
  | 8, 0 => 0xfe5404eef26ace51f063ecf1ecf78a18dc6ef227cfa8956bcae7803dbf381b8ebe3e05adb83b10aab62b5b51ade09bc8ac60ad1eac5ed09eac474e3dac2fd065a8df97caa784b4809b7d09e1895a01b9805768a97c8cf0b47674ed766a1bbd5f44aa9d7f3f0bdc963df766653d535d983b0e043d38a21b01358073662cbe2c891cfa7d2114fc82981225ba79
  | 9, 0 => 0xcfa8956b
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 3, 0 => 0xddfcfc10824dc89a32e4238d1d1faeee1483b5f801592ea2
  | 4, 0 => 0x5642aaee551bd44953db844c53913fc852f431ed524a04855127d2da4bcb1e714b7d72674b579a3f4b4090b048c3fd3d46f681a646e0f97f46476e3945b30baf44b7cb24432f257b416428483e763dd03def829f3d6edbac3c2a1e9c3bac681c3a2774be37e20dbb368db70e35b3155533293a2432fc9bd82e4160092e288ece2a43724429e60baa2724c40926c8ece725a82f3e2288d14821d0684b214a12b420108eef1e8388d51d1faeee1d1e59d41cf7be0a1cb29b2f1b4f62241ad249b41a3f1ae119d1e93c19c7b42b17de3d87161952f5155535fd14cd6eb4120d2f8c1139823b0fc2a0ca0f1766ef0d943d910b3ee4450adae62505b22a2d058838fb
  | 4, 1 => 0xa79ffe1da7895ce2a3b42f6ca24dceaea1e4e278a16a356ca0c938bba0706c389f0cb7aa9e79ba909de7a9c39cd90fa69b46eea69a57069c989437ec963e63bb94a127be943d16b094202769941b6fc3923a73e68e0aefb28d551c198d32020f8ceab5b58b6e7fe88ad7d9ee8961e1598727cea1870f37a086cc9a2e861934848561a94983bd52c982d286f2822e7e2581853d3080cb92887fe924ca7d7d3b8e797f189c75df3da975c7d36273d3b545738b0cdb70d6c3a96fd5aacd6f99a1d86f2a13b26f2159b86e80effb6e13be566c161dea6b6a086c6a40ef2c69c60034693bec9a681a7b2767585f7061a4f6365db65cc85b545af35a95ac105a1d63f0
  | 4, 2 => 0xf9c1fc17f9a6e9e8f8f65654f8cbc099f7e33fcaf6dccd51f6621c53f57c00d5f13bcdabf139f12bf10af0f2f0591586eb21d587ea9bec97e8f42364e84dc2d4e648d08ee593a3fce56493b0e3530f18e33b3813e25eb452e0582a6edbc7c337da570ef5d886d846d72d14e1d6c9165dd649263ad31c4995d2bf9fdbd25e99c5cf88f56ccf1def5bce352246ce2d1d67cdce822cc868bf67c77b86fec68b9926c631ea7ec60e9cd7c5328936c465e0a4c415c851c37c7d3fc2a8ef0ac28d344cc1681141beba8d54bdbca38abd95f188bbc8b07ab995334eb953aa11b9331549b7d2bdecb792d6e2b4b809cdb2141d2faef6ddecae4cc690ad2ba0d2a98ae59b
  | 4, 3 => 0xff4c85a9fe955adbfe70628ffd163137fc87f6c5f9d7c6a1
  | 5, 0 => 0xd6fcdf20d3016490d0f01640ccfe02d0c87f2390c8343820c5d63820c42a8df0bec80f90be6b4e70b88ab510b1c8f1c0afffd4c0ac6531d0ab5a76a0a935ee10a63d6040a49ff710a3401fb09c33151096eeaa909435022091b4211090ddac708d0dccb08c67a34089a2f5e07b550800760abfb0739f7f506f4eb0406728d7b05c2526505b0d5130554a2ac052718dd0506e77c04982deb0446b54f036278bf0335cf13030f1ef202a77358026117c90233477a022ce69b02102d70020f648c01fcbf2d01d5fca601c8e11601c2521001b55af601a9bfb8019cc9290190fa30014fe23f013b41dc0120f4b3010de87800c6b97a00c5ee5c00abcf19005ef436
  | 5, 1 => 0x190653ed18fa451118b41bb218a15bd418809945185d44a61855cf3a183c4f4218342a2f17fb1cfe17f9b1d017f7d12c17e59eed17ae6c36179ec2ce177de3bc17464c261738b13a1737e2a417314ee9172bfa0f16c72d4716a4d355167cbd771631f88e162ee16d161895cc15fb2c3b15d10f1a15ab2f1a1559f891154a6167152f3dcb14de821d14bd51c0140d25c013eae30b13d9882113a86f811382a12a133a945812b7ad9e12ac36a31277e7ec12581e04124d08041216a16b11c75c15115af5bc1157052811524d95107c59c2102f82a010251a07100d86fe0f8ef5010f7eb2ab0f3531fd0f2c16700ed104830df9cfa10df42fbb0de8cdaa0d814205
  | 5, 2 => 0x277396402756a6b526cedc7a26ca994226aa610c263e8dcd262c1d27260156eb25fca63a25d30fae258a8e5e2575633e25197ff824d6291b24ac9c19242cf6cb23ea060023b94d3823237df422fe9fc022f4466a22cf978622cf4be6221c5d4c21434f2520c789352083517d2078e16320722346205804441fd0bed01facd3ec1f43ba4b1e84a1c11e6ad0841e4ee2601e4409c21e1388ef1dfead741d9af5df1cfa7d211c9b978a1c794d6c1c6ba8041c0656661c0564c31c04f1901bf78ebd1bd9aa951bb95ae91b41e1151b39edb31af5877f1adad7521ab35da81aae5f2e1a7e4beb1a26f35f1a22bafa19f616a619d426171991d8f61974c72c193ef07c
  | 5, 3 => 0x340712d633c741b83398b8b533451a333340d3ab3332324432d8b8e632a58e57329aceeb329a0d653270059e323aa7303230e4c83208b13431e5d2fb31c0401d319b1df9319818ac313665e0312cdc0c3061a18f302495593004e05a2fcbf6fc2f6b16f62f6693ad2f27ac742f042ce42ebe85212eba12622e71e91c2defa2642da892082d43d38d2cae1eac2cad16592c9ab04e2c2975192c001ca02bbb54d22b5f0eb42b3fd8c52b3916a42b26d3df2af01e882a6b0c272a67b42a2a1f95912a06f36a29e4b69029c04dce298c34512981d1ba2960a267294ab01628f3161f28eb8c51285d0c29285acb93284df4892811f4e52810006327f992bb27a635e5
  | 5, 4 => 0x3f15328d3ed2b5933ebfa93d3e4db9313e24387d3e1f36143dcba5ec3da596a03d6edbac3d5554723d46eac83d425f273d3262f93d1f9c7d3c76b8ee3c6cf4893c5749043c0bc6b63c0aece73bda38f83bc3de003ba53d123ae851173a491ee63a2ac9b33a1dc8dd3a10b49739e07e2239afe1ba398fc04f398b7c853969953d3947008e39440c0539167a893912e89d391126c03900aadd38f3f3b238e48fab38de392a38b6748438adc67e38435a9537efb1fd37e12da5376b0945373493ec3712f464370c6fb936d56b1536d3ed5236c332aa36a3aa9a365105b236463ca236443d9f36387f893633369535841cf334d507d534ba7d723476fc91340e8242
  | 5, 5 => 0x4b41eeee4b3969e94b1d9f624b1a51d74b145be64ab68f584a5566a74a35386849d98b5749d31a6349aeb5d5499996fd497a5a9f49656979494855d348bfee844896d61d488f2899488bf898488342c047fa74f647ee2c6c474e421f47472f2646b7fdc046940a3a4670d4ca4661b7af465363f9464ffc094630bac4460069fb45d6dc4545d202de455368ff451fd15344febc6e44d9155f44d2df7244aa9d7f447497f4445fca0843134da742f65b6a42cbc1cc427d7216426300aa4241bf4a41fdec1a41ef0d1641e1577841ae60fb416c536741135bca40edf78b40908b60407568e43ffbf3553fdf57b03f99a7823f903eec3f8e6b1f3f7c3d273f285aea
  | 5, 6 => 0x580e4e8d57dfd9765784e2205774d365575f0220573bb4795702770256bc344256b2126f56afd1c15669ce2d564f35ae5622c4815609029e55f7301055e810d3559e3f4e5594ebc75573d6e2553655cf552db7d954990a8b541ab5505404b6e753f23e1b53e5a7b153b449f55389b0145389ab9b5307e20552f4d5af52dea13b52d0746e52a69b40529d212b51ef86e551e2c9fc51cfb5ef51869ab851649f1e515ea119514f5db2512e8d50508c0417506bd2b14ff247094fe12fba4f5f370c4f2d40a24f26f84c4ee27d304e5f074a4d83300c4d6503a74d5e19654d526f004ca805474c8649794c27b11a4c1a46d44bd269604bceed0d4b8ffdf04b6b3dcc
  | 5, 7 => 0x651889bc64456bb9637daa5a636a7d82635c9575635b7074634bdb026338abc7630c6fd0630a935062d2646d62a8c08e628906f561fd025961b3550661a4ea2c6195b56461909e8061880d8f61336b236111b54760d8c5a260b6f60560a41410609007d06054ff085fcdd2275fca674a5f98a9c35f7a17f85f79970b5f50c2e35efb99ce5eb954c35e8bd48b5e86ce265e76bf6b5e60ee265e5838805e53a5c05e13584a5dae16695ce0dcb75cb223345c2b97355c06f4f65bf7aaee5bd8ce415bc85c8c5b8ed5c95b3121d95b168da95ad920635ad5c5095ab5a4d15ab57dcf5a1642415a071fdd59e4116859bc0263593e6b3b58fb194c586f0357585394f9
  | 5, 8 => 0x734e8df0733c078a7251741872435abe71ffb61b71f45c9871d6907671162f3670f8e17570eb4ec970be468070af56ca705040e870217f3c6f83cabd6eed61176e9fb4986e6ea7426e3ce5c56e148e516defaabd6de25fdd6dcdddfa6dc63f726dc3a5006dadcf7b6da9ebfa6d6efb136d2803e16d028cb36cb024936c1a4b2f6bf8d39c6bf06b7d6b9f6fdc6b76af786b6ecc696b54cbcd6b0c81586b0bfaef6ac6f8796a6374fd6a4986bd69ea19c2694225cf693e9a46691e32ce68c1876d684b04eb680f362967f62dff67e4f6b66798e54466969155668d5a64663cc163663744c96619f90c66181c8c65e91c53657bc64a6565f505656130046555f6ab
  | 5, 9 => 0x802489bc80146312800205608001691c7fe9c7507f64dfb67f58131a7f5285807eeccf247eeadf4c7edc62497ec539657e5137987dd2e4df7dceee997dbf42157db1f16c7ce6eebb7c4eed297c31e5957c0c047b7ba387b17b06b5227ae6ba577ac0c06b7a7f00e97a213b0679d6483079706893796b4f5f795968ec794385477868f9907817b69777e391e4775ce56a773bd085771df1bb7712358477116ca07705f8ba768dc3277686724c7675cf79762f2e6875885f45756b864b75040b2674e65ace74cfdba874bca0a4746f42e0742ab10a741fabd373d90ad073d7c9d673cba14a73bf6cac73b5abca73b02d35739a3b63738bcbf47382415173511dce
  | 5, 10 => 0x8c349e098c2efa6e8c0595cf8b7ffc628b6d2ace8b4c79e78b04de438afc46b28afaf1988af77e568ad4018a8ac922018aaf80738a901bea89fd7d558964558188e897c388c1d5a588b89deb888ff56c8883c8a6885a2d6e87efc6c087ddd27d87d6ba2887d1f30087c84324876fb093874ea18e87498738872d8c56868c661186837121867aad4c866d6b9b8664d053865292938642fd4e862d9018862968f58617df6a8617ad9c8500c33f84da448b84d4697384a0cc2b845c9e6d83f5925083f4034d83c4fbfc830ccc9482c34c0f827eefa8824365158208921b81e1738181c110b781724d8b816c82f280a5456780a3bf5780562ae480416383803577f7
  | 5, 11 => 0x96eb7eb396e9b3ec96df41cf96ae93ac967a3fbf96635a6996283e1595da719c95a10473958b332e958559919574da58955a0c5894c5752694a29dc69471b270943fe867943eaed9943ae69394209e9393727dca9360af5a930659cb93017e5792f64c1791fc853591f8401a91d72c8691d4a7f791c6904491b7920491b5dca990818cb58fc2727d8f5a4ba18f52c9998f43f43a8f294d538ee4a31b8ed856618ea5df8c8e810b8d8e7efc868e7acc078e6c9ecd8e5fe4d18e5505798e085c018dfc4d258de5d0888daeb2328d89d1f78d86ffca8d5b6d5e8d4d9e498d313f668d0248578cfd25128cd3f4928cbc68e88c8ef21c8c84dcf28c73d7bc8c654aa8
  | 5, 12 => 0xa6023f10a57c43d7a528493aa5097f39a5081902a4e634b4a4c840b8a4545eb8a444ac76a3e19282a3bc1a76a3a9d554a373f130a360272ea352092aa33a472ea2fc39a8a2f1aa78a2e751a3a16be8c5a12cd959a0cde004a059c9bba046bd65a014cf5ca011d2fb9f5dd3429f219da59ed907979e8a461f9e3e02799e0951209de96bc19db5fed49d7e300e9d6b81549d4afff09cfb9acf9c6bfbe79bdda1089bcca1569b93c6a59b77e44c9b453bcc9b0b7eea9af63e669ad517c29a919fb69a8c4bd29a78f00d9a4f489f99ee54629920d4c398f0dafe98a095319814800297f7280b97eecf4797d7218597cef46a97cd1d8897ccc42697b17a28979e8db1
  | 5, 13 => 0xb30154d2b2cdae00b280984cb256944ab1c2f44eb1bf8936b197536fb153aa36b10849fdb0e72900b0b09409b08a937db07d2d6fb03b3b94b0223e6daf1fd0f1aed677eaae9f224bae4cc690ae02b2f1adfc97acadf5fbc6addc58e5adcd8f72adc0e1ddad8f4c18ad6bc35facc0ed55ac7f3dceac1f3378abee3903abbdaca6ab85fc7cab76d94fab6be26faaefd86eaae9556baadb5580aa9140b6aa4a6105aa056be6a97d7eeba96eee7aa949aae2a9073c80a8d44a7ea8aa2ba2a8948adda827acbfa820740ba805043da7e1a06ba7a75b86a78fad4fa7366fe3a70e2a30a70733aaa6f98457a6f8d4bba6da6cdfa68e98c0a6686142a65f952fa623927d
  | 5, 14 => 0xbf96a0e7bf4fd613bf2b8e85be7811b2be1e1886bda2289ebd389f1cbd283c64bd15300ebcc61e5fbcbe3809bcb7118abc88440cbc7dc423bc1d02f3bbc95a5bbb6f768cbb3a987cbb1ef000bb13234cbaffb731b9fb17c9b995f685b95141cfb9347052b9343203b8cfd788b8c8972eb8c850d6b8924c9eb8884a16b8838d82b8706aafb84f1cb7b80d50dcb7f1c06ab7e3b5d9b7c8e451b7ab0e45b79b6e73b79181c8b74610a3b71c1a64b6f4cd99b6b16ee4b6940d85b624cbcbb61ea95bb5ec447cb5bc47c2b536de6cb51a4b54b5011cbab4ffc7a0b4f977dcb4f0bd9eb4ca9a19b4be45bab49bbbe8b46d4a58b3f10e0bb3e73da4b3b1a39db3701b9b
  | 5, 15 => 0xca4d54d4ca2fbfedca089454ca02b51dc9da1259c9d41230c9ccd861c9544551c94bb11dc92f32d1c8fc04a9c8ee72cbc8c7510ec89300bdc8305ae5c7f6ddc3c7d27c82c7c0db79c7553130c7282fe6c6f3a439c6f18ef9c6a7e3a5c698fb55c6574766c6532674c63db092c6309564c5daef85c5d744dcc5c9b31ac5c4d6bfc55d1b38c535799ac52e8573c52bb684c5075fb1c4e64accc4a1ece8c48db83bc36b4fffc310cfefc2d33251c2924219c27a55efc275e1e6c2564a14c229106bc221c35ec20cf000c1c12a96c1654f95c126a233c11f7e66c11a52cec1088c4dc106ca9cc0edd97dc0d0f521c079d0b5c06a9727c00bf73ebfe49545bf9fcc76
  | 5, 16 => 0xd9ba5e77d9b21e43d9995f0bd92bc235d8e96f15d8d09e76d8af5b5cd8886ee7d88127f8d86665cbd833f302d8239948d7fdb9fdd7e203a0d77485dbd7333e60d6e02351d6cfc622d6c7c143d6ae9e08d6832197d58f6e85d5799d40d50e79afd4f3333ed4ee49fcd3ef000ad2e55c37d2e13f81d224d301d21c911dd1f9c3f3d1f7d808d1d5f38bd1c9458ad179b306d176aa07d04328a4d02969efcfdb2877cfd0d75ecfc37b87cfc2ba64cfb7af70cfa8956bcfa35572cf91cf70ceb7ef32ce9bf34ece88e6f8ce68f70dcdcd2d12cdc9b9b8cdaf9775cd008480cbe9e54ecbdcae2acb9b27aecb3166c5cb20d64fcab37d81caa5bbfeca9dbe55ca8e36d8
  | 5, 17 => 0xe2f2ec29e2f1b2d1e2e678e5e2c5ad14e23d2b91e20ee792e1f1cefbe1e6bca9e1da1667e1cb18dae1c5e240e1c39a26e1a21dece19d44e3e18c4ca7e17e86efe156543de151001ee1217c22e0f4494be0e6689ce0c7389ce0b29710e0a623b7e0835456e078b78ce072a0dde0704151e04833cde04817a6e0394ffde01a8fd6df9319d4df657d11def03607deb241e1de3a2edade1a17fbddf3f6a2dddf5d40ddb0b0c3ddaeb0a4dd3e9b5bdcf83613dcee2bbedccdaddbdcaa91e1dca0ddfcdc9a8326dc84b1e1dc368ad1dc1d6ab6dbbf9df6dbb6ed71db8d0303db6a580fdb5a43b7db333f5adae1ed2bda8d4f31da6b3e0fda546837da25dc48d9f1a9c2
  | 5, 18 => 0xf131ee11f11fd907f1108f03f0b139ebf094cb9af0884829f079be36f062aae6f02bf59fefe3b12cef7cace4ef6d1c19ef25072aeed85044eed753a0ee43e28fee30297cee27c27eee1daeeaede556acedc6fb5eed7c7c17ed77ac93ec8e966cec5eed7eec3dd899ec154e77ebbb2313ebb82290eba20bfceb9d99ffeae4795deac81db4eabd690aea9569dfea8a97dbea3eba4aea13a806e9d1e3bce9a3a31ce9714af4e92c6137e8f2ce4ae8d9d1eae898ad9be88fc0b4e86a8072e85325e2e81a5429e7c8c894e7bfbc4ce7482ee5e708e328e6a8be72e6a085b3e5b3f018e57bef4ae56667b8e540b6fde453bdd0e421498fe3a46b26e38e89d7e36e58a9
  | 5, 19 => 0xfc71b8a7fc6903c9fc4cb0eafc285fa0fc25af95fc181e2afbec850cfbd63708fbd4e6e6fbc21157fb7809b9fb50e1d3fb4e7f62fb32837efb27df4cfb1f7728fae4995cfa3fd4aafa1ed053f9d67187f9d49507f9a594cef9625f7ef9152eedf8d35935f8bba273f887eb8ef83f98ebf7c2b74df7b0b253f7949315f780f7bcf73e791df70ca986f6be24c0f6a579c3f6636891f5f53ac5f5e3f641f5e2fde2f5b6f9adf59b10aaf546dc7af4efd794f4c7502bf407ce85f3d93c07f3cf0dbdf3c4da18f364f99bf348fcd7f33ea3aaf3369073f2d16aa8f2d0f6adf25b66eff24b6466f22e4083f21b29e4f209b6a6f1f7d3eef1e8a1c1f1b17fb3f163efb5
  | 5, 20 => 0xffe452baffc15ed2ff3adc3ffee123eefed6bdc0febb57dafe900aa1fe104336fde4da49fd8af1c5fd71ec41fd49119afd48af7bfcd88ceafc9cfcb0
  | 6, 0 => 0x5279c0b05209c1c050be003050bb97804eaeeff04e75d1304cd001304c6cfa804b2c20604a5d133048ab368045760d804399d6b040935cd0406d2f5040397f903e8dcb003d5d59803b681c203adef5103a3a02703a2038f039f437d039057630383e5be035f36ee034e06d20334af610322ddeb02daefd502da788602d4a97802c7958102bea3d0028cdd930285c614027afe0f02781f10026f6f8d02446033023ff2f1022af4890212253601e1a06801dd608e01d596b901d3667b01cb66c001a2fd450181e8600150916a014f2c820138589e01266ff70110b7fc00d47bfb00a6a566008fe030008f278e007e7739004b562f003eb4fd00179be9000c31af
  | 6, 1 => 0xa69b9ad0a6780aa0a6384f20a391a3d0a265eef0a21cd4f0a1f9e3109f6f6d409e5887409df784709b67624098ba586098b9138098194e5097a0b1609767c5c0960635c095ea590093e70d90920e12e090aca9a08f100a908edfa4408ecc7c508d0dccb08c67a3408b06ec208adbfcd08ac406408a632680893fee408880cfd087f35d1087b9d1d087251f50862d2b108505d74084113700829506c0821e59107f8e03a07b98b740778a1ff07705d66072c977b072058d1071e7c51070d6804068b96e10676dc1c064ffeff0637cfa905f52ee805f23d5305e2d16d05aacf33058cf8600580595b057f18ff0570b0e9054e69c3053cf46e05388272052c81d2
  | 6, 2 => 0xf1d3e510ee97a5b0ed7a1860ed5c1480e9ee2970e76ef3c0e7476ce0e6444e20e48d55e0e3304190e17c66c0e062fbf0dfcc01e0de7baad0dd8c19e0dd38fe50dc8b2e30dc61ea20db2e19e0da056050d49edf20d367cfb0ceaa01e0ce676f50cd97a040cbbe1390cb8baa80cb149740c98a2630c8a03440c6cfacb0c5e6ded0c5d63820c580fda0c33ccc40c22dc2e0bed9e800be87ff40bac188b0b99d0ea0b9049b20b8fed630b665c1d0b595cd50b46fac20b341a980b3221200b2886a90b1a30190b0c306c0b0301b60afffd4c0af5c81d0adff99e0ab496770aa2da100aa1d4640a9b6c040a9ae0440a8da86b0a8ab27a0a84b4d30a8336a80a6c58b5
  | 6, 3 => 0x13e8c9ac13d64fcf13ca461913bdcd3f13b732f813ae921913a56d6d139772b7137b397e135bc24d1359e5cd134c05d71340f26f132ae594131f92b312f95d3312f692ba12f2dcf712d8779a12d3e9c812ce699012c9b6e1129d5cd6126dee071261ae39124d7ce8124d0804124a504e1249eafc1225ba7911f9e7f211e867ce11daa1e811d00d5e11aef87911934c4e117a7436115e33c4113f7bcd10ef07b210dbbeec10da9f2e10b8a4e210b1117810a7624810902084108190fd107f11f51039e5791035ff7c101c67170fdb3ce60fc720ed0f8ef5010f8ddf780f8822520f80a4e70f7baa530f7a9e110f6a77330f4a428a0f3e53360f1fee770f1d85a7
  | 6, 4 => 0x18fdb16018f5e06318e5151c18ce9b3a18bfbde318b9e9111855cf3a183967f3181c18fb181b691a1819568717cffd8017cfd5d917bb76c517b2107a17aea0b017a361831779535c176e2d7d176a11be1753b1a3173d61651702130d16d5e09016d4041016c7150816bf06fb16bc81af16699f561650e8ca163d04421614c84315ef78be15db4c5615ccb5bc15b2516815b1a16f15ac0b6515ab2f1a15a5e2b6159dd1d3159c8023159a239715784c8f1575e5bf15682781155a652b1531af9e152fd7251512992c14fc829814e3211614c96bb914c2f65614c2cb0514b780a914b6d07c14a682b5148b17d81434ff10141b9570141b70d714061cb713eec6ac
  | 6, 5 => 0x1d0dff241d0301c61d02741c1cfa7d211cfa2c631cf2179c1cb30fae1cb2d57b1ca168021c991a461c976f631c8586e71c80b50b1c78741b1c691d5d1c6219b81c60db7c1c5e99581c4c97d21c36a4041c2f6cc21c231c161c1c606c1be983421be3138c1bd7001c1baa27361b9c33b31b78579f1b6d76861b5862611b539ccb1b3a05ef1b3174fe1b1765bd1b12483b1b093d161b08a75a1af960d51aeaf9f61ae4d7711ac2d41e1a9623b51a8a7f1f1a880dd81a605d741a5dae531a5bd1d31a4d7b7f1a3be6bc1a2cd19a1a2c3c181a25ab131a193ffd19ff306c19fc824619e9a98e19c74ae519bcadaa19b049641982f4941980bb5519692be11932fe44
  | 6, 6 => 0x2172a7e12162b5322160d8b2214956512131d87921238c77210f5daa20ddec9620ae20f420a35c472098021d2095d2fc2083517d2074be17206d9d46206c686020580444205504b02023b48c2023a8301fc8264b1fc5653e1fbdc3471fa27b301f95ae831f8f24841f80de811f72124c1f53878b1f46d7661f3625d91f353c741f2964221f1761531f06b3041efd625e1e91f12d1e8f6ed71e7e63c51e7aa7141e413ce01e39bf151e3823f01e1c22861e175e0d1e1718561e08c93a1e0828901e0451b71df7b7531dd515dd1db7cb501da202401d972de61d88962d1d81e9ce1d5c51951d30d69d1d2894211d25c9cc1d2548e41d24e20c1d1bb91d1d15f7cb
  | 6, 7 => 0x27d5e2c327cf6ce927aacb1027a858df2775dae6276422ca275339a1274e1e882746c3ef272ec92d272e53cb271c9c4f270ba1da27021a1026f41f7926dca1a126c5c27526abf42226575ec726479b85263811df25fca63a25cb2cfb25bc734025b7bd9f2575633e2547bba125196bbf24e5568524c2dff124c2ac7624aa3cff247f100f244e5ed7244140b3243913b724218ce52408264623ff2d7523de967923b1a57d23ab0c22239b471723559e432330ac8f230d16b422f3874e22e7871c22d3398122cabc1222b0441c22a34382229add7e22961604228e2a98228b780d22690de72263462e224e534421f8809921e8938a21e723ac21ba4a59218e5e25
  | 6, 8 => 0x2e3f863a2e0284872de6a5032de4c8832dc247b02dc12d092db5c84a2d9ea5e32d8f5d722d3d18be2d395e9a2d2c948b2cdca2302cc3f4052cbe2c892cb5c7042c73ccd42c4a547a2c1176452c020c5f2bf11f512bbe9d8f2bb7dd3a2ba1289f2b5e0faf2b4a04172b1711da2b0f574c2b0a667e2b04d4282afcd4bc2abc32762aa9d8ce2a9acfcd2a6900362a55cc6c2a472f742a196c6e2a182b552a128dcf2a06f36a29ddf30129c6222029c0d9dd29c04dce29a5f21f296989d12929a37a29283ef728de1adb28d1364228d0292a28cae19328c19da928b3391f288704c028852840286da5df285628072853e857282ce25c281543d527ff729027ea5106
  | 6, 9 => 0x33fc29d133daad2e33b96b2c33ac42f93389c116337ea08d33686f4533563d1333402fc73334692d332dc2e633195f5e32e7e1e632e111ff32781013326cd20a3264b6d53251f4c2324d2d2032198b4a3200dc6231f77c4331e2839931ddd4b531c0401d3187e0e9316409493163904331489cf0313a697b3135909a31264743311a0a72310e51b8310485a930fcdc8a30f5f92930ed3cd330e57f4a30d82c8d30ce8d2230ce495030bad40f309ce823305652c630198d562ff4d1a12fc0150f2fb9fe4a2fb70b802fac4ca42f883d352f7dc1462f6bca732f32c2ee2f1391cd2ee47d262e9f2e102e93c6872e8fa8672e833b262e8147f62e71e91c2e54f6c6
  | 6, 10 => 0x3912e89d390f8a38390e47253900aadd38e4817238d1fc4338c22d0838bcee2e38a21b0138963a62388d0aa63842a8bb380f092937e77d1737cc877537bc008e379578e4378d5e0d3771e9b7375e5156375695f8372e9dda371a97913707e69136fa62e836ceba2036aaaf1836a3aa9a367c18a43678f37d366f2049366955fa365db12936590d0936203b70360cf2a93601866835ddba1e35d4642235cdab6335cbebb235c84e5435c2b9e835b7da1e35848fde35807366357c9b5a356c5386355016a83548c2883545da45352369d9351f60d734d6ecf634d621d834d336b734bc0295349ac07c349697533491b0843461684c3455655b3451d36f3406ed96
  | 6, 11 => 0x3de9a6563de0a06a3dcba5ec3dbaa61d3da596a03d9f991c3d852d2f3d84081e3d8370833d6225413d598c253d5471cc3d535d983d26061d3d22aafa3d0c88bb3cf6b7763ceac4483cbd81223cb38faf3ca828683ca3c4483c699dc73c60b2573c5a11463c5583243c50bb713c46bb7b3c335c913c305bf63c188ab23c112e413c0e03e23bdabd263ba6517c3ba0014d3b92fe6f3b60a8153b4f5d0a3b3572c73b0e043d3b028a663aecf69e3aa2045f3a9c061c3a8cd1ef3a741da53a70cfb23a645d4f3a43c4c13a1dc8dd3a01622039f9784c39e07e2239c4a6ed39c1ab7339c1088f39be11d739b25b7739913f6e39802dbc3962d799394ddcd53932d483
  | 6, 12 => 0x43477381431f740342ab5873428c9309427e624042761a97423f934042346203421e0cb8420bf3d94204d831420026a141f889cc41f152ce41e05c6f41deafe141da9b6b41cdafeb41a65a9a417aad8e416069c24156e1414148d8244146cd0e411783454111a1cf4104f9dc40ec376d40ea476940a600c1409da682408688bc40837dd1407ebb98406b1193405a429e400e37c23fa923e13fa5351b3f9b76cf3f70fbb23f6b71803f4eceb93f4bcfdf3f3769763f2dc77e3f223a843f1d4f673f0bdc963f047e373eed81c33ee3ce1a3ee0e07e3ed40dcd3ebb87cf3eba710f3ea0c4123e982afe3e78e5cc3e5905f33e29dc7e3e0e67383df766653deb82d6
  | 6, 13 => 0x49499fde4914cff748eac42148e3519548e0a52b4875294d48662296485167c94840b766483f71ef483837c1481921a848149a2e480f95284805250e47f41abb47e9bb9d47d2a8f647c1719347b9f5dd47b735cb47b1c37047770acc476351b9474f553b470dd7df46f98dca46e4259946b7e5b646b34cf546aa64204642d24446334328462e345c4625440a45d9455945cc42e445b7e5e945aefd3e45945179459198f845779f9f456125d44560403f4531f4d84521b58845079c6f44ee3e7c44e2a66b44cbd97b44c99abd44aa9d7f44a0e5c544a042ad4490cc11448c899a4487e859447a58c54478b85a44259e86442423fd441757fb436a0756434d49ef
  | 6, 14 => 0x4ed5cc314ec3b2ce4ec29f8b4e6b254b4e53641e4e14cde94e1134a24df9d32e4df870444de459934dd20ae14db085594d968a1d4d8f81954d83300c4d8014b24d7f4b8b4d66f44f4d5407244d3f07014d2f245a4d2e924d4d2a7a044d2708574d0ae7ec4cf6531b4ccbccf54cc066284ca328514ca237184c9fff4b4c9fb3864c9055674c64b4ba4c5a0a2c4c55f4b24c538d3d4c3fc0ba4bf8cd344bceed0d4bc6d22a4badf1834ba5eca44b8898d44b75a07d4b5ff44b4b35721d4b2398a44ae812474ae2c29e4ae0cced4a9822cd4a8d43b14a7ffd814a6bf35c4a65c6eb4a2f5b394a1cb00c4a15e53849e808c5499d505d498fbaaa4985c22c496b430c
  | 6, 15 => 0x53e7210f53e4206453d6bc0a53aac8275398a79a538ff8cc538de55a537256be534f8a8e534287e7533a42e85338b9725310969352f4d5af528edc24526d8bfd526674675260c7ac524a21805244994c523944c9523837d25222b53d51f74fd251dbac9751cf5e7f51ab295b519159655179e9f75178a1165170fa3b516e947a515716a251557faf515447f85141e653513ac4665119ccc550e1763550db8b7050ccf08550c343cd50c2f146509518d2508980e8507555d050734a14506fc023502c675650116abb4ff80bda4ff6b4bc4fc8db654f9970724f80656f4f614c424f61332f4f5a85964f444d534f39047f4f3605ba4f3294f44f17ef9a4f0b8187
  | 6, 16 => 0x58dd1b6558c7d3bf58972647589549c958510d9058484c3258177324580a830d580466ce5800180957fa397c57e1b8c357b3810b57a5f5115784923d5773b5055761ac695756f7af5755a39e57315ffd5718104b57067d045703c9de56f96c9656ebc82556c79b2e5687433856750102566bce195668169c56656f365661dd4a565cb250564d92255643e6e5563e9ac4562c90c855ffa7835594ebc75593923355836f8b55746d415573d6e25551bab954bbb5b254a815bd54a152e9549fa5d5549b91925499e77d549602c054827903546accde544c9172544a51c654292fc75420d2c154162b425414fd1d5413209d5403716a53fb9e3c53f3e83853f2e799
  | 6, 17 => 0x5df7334c5df4ea0c5de95d2a5dd8629a5dd0f9ab5dcb84495dc2c6745d6256e75d382c2e5cff1db95cee15665cddbac45cceca8e5cca84095c96d6ac5c8a6dfa5c7255f55c4d9bb05c3a42645c302ca75c13a71c5bf1dd975bebce475bd8b36f5bd521835bc6bbe85bc508825bb70df45b9ba6e75b8f1bdc5b8a9dc55b7eb1145b5a8f215b2274c05b0d2d1a5b09b28e5ade45a75acad6535ac7b58f5ab23c785a8e9f355a8b97a15a746ff15a5b0ebd5a57bd395a301f8359fa008f59f0dcf659eead4659dc18ee59d1d20f59d144a859cb9be9599ac1da599522ec598adc4a59835287597ea3c05974c3e4593f863659153c2d591429a7590d4f4658e237b9
  | 6, 18 => 0x627ba63d6255d1f8624d13bf621c4405620501ad61ce059561b5dc7361909e8061880d8f613d16e2613460266119e6e661080af960c12ed060b6f60560aae3ca60a4dfd760a41410607a7d526067cf86605aa2df60554666603c3d7c5febac955fe8d4405fdd05615fd034c05fcee3df5fce4bc45fcbee8a5fcb69e55faf583f5f9b39115f8dab505f813d885f7fc6c15f77a22f5f6e48425f37075b5f352adb5f1597ae5f062aa25efa80fe5ef51d165eec6e865ee735555ed89deb5ec897505eb2bdeb5eabd8b85e9e6be65e8f9c235e7b3fa35e761ab45e755d375e61734b5e60ee265e5a411a5e5655fa5e38057f5e2c39025e2c069f5e2880745e0a8c98
  | 6, 19 => 0x6777f5d8676cd665671b62a26715419866fe29ca66d280f266cab2dc66b49e956697f2506693ee78668511a2667c1a90665d5cd866576aef664b6803664508616640823c66316e9b66029aea660031b765f7259b65f255ac65d9fcdc65d4e43a65d140c7658bd505657b5be9656d18f86565f505654f1a1d65193c92650247ed64f5962964cc47b864cb3bf364a59959648fc02d6463006864456bb9643ba256642c09146418037d641513d66400723f63ec9baa63d38f7f63ce96a66386236263740585636e543d635021ab6338abc76330d298631787d062fee9df62f6a43d62e8d92b62e6ec8662cc6f5862cc288762b709c762a6fcdf628c0e5b6289f4fe
  | 6, 20 => 0x6b0e52b16b0516846af626b26ae6fa176ae4f9806acffde16ac6ca036aa4f7686a95caa96a63f87d6a51722f6a4001006a23eca86a1bbd5f6a1b6ca16a18768f6a181b9b6a1498886a0ac6626a0a7a4469e4826169e330b169b70cc069a29352699f81a9698d47a669815478694a1fdf692bef6f692a12ef692812ae6925e4cd691f7466691de1ba6912908e690f1b4268fb12b668f79a0268e7afc568dd4bab68dc22c368db474168c67a0768c41a2e68c07c94687fdf596875345e6854ee79682d643c6815dbd66814bbd46813e8486807a59067fafb9a67ef632567e4f6b667d8659667c8639e67c1ea0c67af9609679ed5e8678a0337677efbc0677aea9f
  | 6, 21 => 0x6eaec2eb6ea9ae206ea6af326e983dda6e8d67b96e83c02f6e6fb2086e6cb5d56e6a30bb6e64401b6e569a656e0fe8166dfc004b6df9ce846df9c7df6defaabd6dc3a5006dbe8a8f6d888c716d82c79d6d74d35e6d7280da6d6d0b476d5cb9bf6d1a0e016d0faafd6d028cb36d014dcf6cf73ac66cd801d86cd636b56cc8f08e6ca015d86c8a44936c88e5086c8546776c782d996c66230f6c5106236c3bf0f86c35faa26c20c1696bfcbda86bf8145c6be26a916bd64a8a6bd10e3f6bcc8eca6bae79906bac9d106b951aaf6b8954296b7963716b76af786b58132e6b57b44d6b3eb44d6b348e9d6b2736756b2558826b23fcec6b1ca3356b116ae76b10be2d
  | 6, 22 => 0x753819cd7522c161751c370b7512d708750652fb74fcb2c674deb2ab74cfdba874a01c29743ddc8d73d8d85973d66bb473cbee1973b934f1739dc4567399833b7356d9577351cf1a731c419b72fda22772f69da272f4d2be72e8e11472c51453729bd03c7299a3577289db6a727abb57726e7f49726670d27258a4f0724626d172346bf972035f3e71e3be1671b6b84b7199e86f718664ca7172abb7715096a2714ef3de71145fea7108899271069e4a70f92b4670f2c7f670d8b64670d6d9c670bf576570bb3f7870a7d98d709368837071ee99706295c4705e358670331eee6fd4117c6fbc2e4b6fba2cb96fae63ca6f10f9346f0e17086eb49ce86eb2c068
  | 6, 23 => 0x7aa364797a94cf987a92077a7a8f00747a7a5c907a757a167a68a6d07a61edf87a3efc827a2611c57a15dbbb7a11bd357a013b2379e9b8c279d6483079c5b48a79b794e079b5103e7996019379635dfb7950a14f7925dc72790dcf477908f86e7905a00d7900d62a78eae4c4788f5d647881a7e878651955781e2bd277e6a99577d367d177ba28d477b0e85577a090417790a8ae7788dd1c778804f377859eb9777be2a8777add4f7768cf87775ce56a7742c348773bd085773276ba7727259f772525b37719ea0f77116ca076d1a3d376adb68076942f217682024f767ea6887674ed76760f6e9175f430f075ea9bb175c24d05759832c9757ac6a9753a524f
  | 6, 24 => 0x8123cbe880dae41e80d6c2dc80d5737080cf9ac580cb81fd80af2ef880a42bc6809bd8fe8092ba30808650e38081001f80704255805768a9804902d6801c4edc7ff245e97fb189287faece927f9633207f8cbcef7f8ac0177f86bce77f6bc1c17f64dfb67f5f69a27f4ac68c7f2867037e7d28e27e6a67b67e3767007e2f819e7e0cd2ae7df421b57de4f10c7de3148c7ddc80fe7ddba0bf7dceee997db414537d8bd21f7d356bbd7d2b58807d2011187d060aa97cb319d27c9aedeb7c9079097c8cf0b47c6bd6107c5ae8e27c5918bb7c56fe6d7c52636c7c46231e7bf4d4287be9c5117bcd654b7b900dab7b804e977b797bc37b5762a27b0b57be7ad49c4b
  | 6, 25 => 0x86b296ff86955462869090bf8664d05386603bd8864c954886107c1a85f402b785e8d3c485dd7b2f85cac4aa85c3b07385bcbadd85bb853085a9ae8785a7886e85869204856aca23855f3d058548d336853e282084f1bdbf84eeae8984d28cf384aee629849e78be849bc778848ba9e8847162a5842342268418f56184022d4183fdbc0e83e5c61183cdc5d683c4fbfc838379c8832aedad82f983cd82d25b1c82b7ff5482b60ed582b3be3682b2db91827eefa88264a2a382584292824cf0a981ffd98381eaa82c81e91bfa81e84ae981e3983a81d933c481d0162481c7b56981c3627f81ba158a81b0cde381963864819363888188943d8186bd848147c064
  | 6, 26 => 0x8acf294e8ac05fa68aa72f9c8aa340e48a8cfcce8a8aac958a8960708a85a7258a7773fd8a6c48448a54ca6c8a4e98448a4709238a2052f18a1e2b5f8a19361a89fe8aac89dee64d89dec16089cb73cd89bf549889afea5189a9789489a30056898963f28987c1858961515a895a01b9893b36df892fc94b892764f48921db82891d9d8489198b71890f3e9988f0cec088efda8688ead2d288dd3b3b8892ac7f887e60f7885febf3885f626b884d5f9c8829239988287ad588282deb881f649287e5715087b2c28e879e4776879dced1877dd83c877cf32087769170876ff61b876fb093873a6fbd873253d48727c28d87179e27871171028701be6086e070a8
  | 6, 27 => 0x8f8bb0938f7afdad8f6d5b668f50b8298f454c648f2c54588f11f1eb8eee494f8ed5ff7f8ec952f98ebeb5be8ebad1d78eb251788eb169598ea4ff698e0e33e98e085c018df1db6b8dd8e7c18dd870728dd0e0628dc4abc88da750ed8d85e1d28d5cd3ec8d53b6108d4f18218d3b70078d352bbe8d313f668d1617588d034eaa8cff02e58cda86138cd3f4928cd28bb58cb656dd8cb4ff368c92dabc8c8ef21c8c60d3328c5dc44c8c55b9b78c4b80f28c0595cf8beed1ef8be070328be065c78bd273e78bb909bb8ba1e0ac8b8e8f9d8b82feb68b68ecbe8b5db2e48b5b7f548b5289fd8b4be7f58b494e1b8b19d0588b12aa7e8afdd7df8aece62a8ad67c59
  | 6, 28 => 0x9509fd2894fb0a0594daf98e94ca2e5f94bd02a794abda1794a5418994978e5294940df8948ac5329489bece946361ae94505558944555959444049e942fb520941ace089409dea993d7992193c5fb8993c40ef593a477a7936f26e1936b33bf9361c6b493202b6b92f996d592f5b95992d71df192d7056092d3fd4892baba0e9289abc49283f1e29256bd8e92354b299207348b91e41b4a91e190fa91b5cdc8919b225a9194b33a91765d6d917480ed9172938a915cfe8c914580b4913d6804913d0bd290ee767490bad4a090b831fd90a847b5906506c29037506b90337d12901e94089004df688fdedaa68fdad3bf8fd407808fcf402c8fc2499b8f9f0945
  | 6, 29 => 0x9aa0feb69a8da4409a7067c49a705ac29a5c07dc9a4af26099f7a55f99f0d25899d2b59a99b2abc8999cda8399998474998c510f99764fbc996f8767993beb61992823749920d4c3991ea20b98b7121898a1a2559889eac298877a9c9881720e987f958e98783bd5986f1ded9850955598484ae5983c14e7982e0e35981c29b29815be63980cf95097e18d5597b4bdee97a74e5d9769eee6976137fb97486d069733a3909719bb95970cc7fd96fa88ad96de895c96c56dc896bccb2596600ab1963d4255962c11a796287fbb961b8bee96182805960e596d9602963e95fccbe495d8e35895c783fe95bc0a9b95a8d912959a0a3195617cde95570cc495275f8a
  | 6, 30 => 0xa054239ba05095daa033ebcba0306131a00c4322a0009ef99ff5a6d89fe91a789fe8a8959fd1f1759fb7d3179fa47aa19f9d30309f9681029f95966f9f73c7439f66aefb9f64f0a99f4937889f459ed49f26aef09ec2e1f19eb52ae49eb299a39ea3adef9e96f8459e7ec0d19e42583a9e2dc1659e267fd19df64fdb9dd0bec59dc961219d9d6fcd9d996e9a9d952ff99d6be82c9d5fa6259d4afff09cda2edf9cbc3bb09cacd3249c9cacf89c9ad0789c8ffc519c828c809c62ffb49c50df3a9c46233e9c45c1ea9c3fc2979c3d73b99c25091d9c183fc79c0533719bfd2db89bc71a809b9ab51e9b988d569b87f30b9b7d09e19b6658379ab095929aac767f
  | 6, 31 => 0xa62c5fe3a62adcd1a6233ec8a60b6e36a607f6a1a5e6c3f2a5de26b1a5bae174a59eaad2a58337afa56a3dafa5695adaa55ba1dfa553784aa550b348a52e3215a4f27b94a4ef8c28a4e7a17aa4e634b4a4d03176a4cee853a4bd84c7a4bd4204a4bc065ea480425ea478576fa469f801a45bd59aa4158af2a3e30d08a3bdb5cfa37d749ba36e3317a3564d92a3523215a3174e73a2e72db6a2cdcdc5a29308caa26c2569a24ebb0ea204c28ba20317eaa1d63223a1c5fc19a1c0349da1a12793a18956bda18057c3a1707060a16a867ea1615c80a138a02fa132bf7ca12cd959a0fcac3ea0e6fb4fa0e33059a0d7a662a0a8ac15a08723afa077f5bba0627e49
  | 6, 32 => 0xaac4aa7daabe5d8aaab9e232aa992cffaa96680baa9287d5aa827b7aaa517f77aa4a3741aa3b393faa3a9f99aa1562bca9dbff0aa9b4b9e1a9b1da57a99892c1a9986b47a98134ffa9811008a9756b4ea951351fa94d3ccea921b652a921677fa91180dba90b0572a8ef75aaa8df97caa8df222aa8dbbc97a8dabc18a8b874e8a8b2a579a87e8bf6a8771084a8762fc8a86c99d7a83e05c1a831f0dba823800ca820fbcca816dec7a805ac39a7fa60a1a7f6a29ea7c8910aa7c5b85ea7b0cd67a7a12170a7855838a784b480a7837ed3a76afdc5a761b997a7429117a7305e23a72018c0a71df7cca6bdb0caa6a77566a69f1c36a69a62c3a6922a0ca68e8f86
  | 6, 33 => 0xaf07f2faaf02412daefd2561aef39716aeef34d7aee380d9aed677eaaeb520fdaea143e2ae995e97ae993f03ae451084ae40b11dae403fa4adff9906adfc97acadf33615ade17268ade09bc8add40457adcd8f72adcd8bd0adc3e424adbbef74ada42315ad974c59ad8e2532ad809c0fad62122dad2f2f42ad2ae35dad1aea81acedb0ccaca68610ac929508ac8dcb6dac60ad1eac5ed09eac55fe4cac474e3dac463be8ac45568aac2fd065ac2613d2ac1449b0abf6506fabf4679aabeef028abe055ecab822e64ab540b01ab522e81ab4b7370ab48521eab3eac7bab3354f0ab2cdb40ab272a09ab232e48ab14ae2aab1021f2aadec80faad07292aacdf3c6
  | 6, 34 => 0xb651b871b62b5b51b62b2544b624cbcbb5fbf84cb5eba1c5b5d67816b5bad579b5aad57db58890d0b53af5ddb51fe0cab51f325eb4dbeaedb4be45bab4a4665ab47b072db44aa7fdb43806aeb40de4aab406864bb3dff982b3ad1bd4b39db653b395a670b34ac5b5b3331f14b32be492b2fe2906b2f96e79b2d9b334b2cb92eab2be37cab2ad1543b2a83200b292840cb2873543b26154dab25565acb1fcb072b1f57c51b1dd39b2b1b89ac3b1a6cb08b17ad991b1623461b12a005bb0eff426b0efbcd3b0e7c1b9b0d9eb8eb0c03bf3b0be5b80b0b80826b07ec65cb032f13db031611ab02d44a2b0057cccafb1b963af6acd60af3610a2af1251d3af0f667f
  | 6, 35 => 0xbb7b9cb0bb777101bb767080bb544ab2bb44da58bb323438bb2d4e1bbb238017bb1f473fbaf67971baece2b5bac5a8ceba99f49dba93ec2eba79a7b3ba7428c2ba7154b3ba2812e6ba1dbe07b9f94216b9b8f593b9b8add2b9b5991eb999dedab9991ee9b98090f8b94c2109b93c299eb8e5e7f3b8daa434b8b731b6b8ad4035b8aa2341b8a99c03b876a59fb85bc464b852cb88b851ddd5b8459b99b83b10aab831fe6bb804c72cb8002ed4b7d591c5b7c637a6b7ab0e45b77822abb7768072b771d190b76a9ffdb75cae18b74d00b6b72e6e8db708452db6f8b981b6e52874b6d37f8bb6bc957bb6904ef2b66b601db66905fcb6649a0cb65c2982b65c079b
  | 6, 36 => 0xc039866ec00d38d6bff3c7b0bfc7b18ebf948f3fbf7d5e4abf6d9590bf6c40fabf6acd40bf381b8ebf35a5ccbf330aefbf2a4afebf2a355dbf279cd8bf23e1eabf0b2514bef7ec80bed9557dbeac1c90be68350bbe5ecc29be588600be3e05adbe3a5e76be1a06f2be12da5abdfbded8bdee3a7ebddc7fb6bdc5275bbd9e1777bd8506a4bd7320e5bd62aec1bd573787bd5164d0bd4fecaebd4b6afebd389f1cbd119d3cbcf8cb3fbce07272bcd20921bcc23de5bcbe3809bcb0d297bc950e5ebc8fbdb2bc83175ebc7a001dbc5f29fabc5e4167bc529140bc386167bbe2f363bbd876a0bbd489edbbc0d0dabbbe730bbbbc1871bba8821bbba84dbabb9cd4a6
  | 6, 37 => 0xc63ccc7ac6336ab3c62ef713c60de22ec5e8207ac5dd9384c5c71745c57f80dac574256dc5368e4ec51061cdc4db6912c4c0d92fc48ee291c48db83bc48477c8c47e25a8c4776030c46ab581c45e46f7c429f56ac41f67bdc3e616d7c3d2a5f9c3c6d52cc3a1ed51c3993510c33d2b49c2d3d285c2d33251c2c49034c26ff5d3c26fe1a3c267f71dc2660d64c2583ab1c2529acbc24a27f0c23f417fc23d6653c2309a61c1f85ad4c1ced5dfc1bc3b81c1ba429bc19a0573c186342dc184a276c1367775c10fa9bdc10d588ec106afc3c0e04ec0c0d0f521c0c75dd3c0c44c0ac0ad8e66c0a7f829c0829c09c08212bcc07c1a77c06e2951c05fd227c03fcae1
  | 6, 38 => 0xcae7803dcad4449fcac69cc9cac64c69caad637aca7dee23ca5cb8faca5c8480ca53c2cdca376afbca2de7c6ca2cf0b9ca18f32aca011dbfc9ea09e5c9dade20c9cd3fdfc9c4ef9ec9c0cf50c9b02b57c9ab0071c9a8808ec99aef50c9958d0dc9901879c988124ac97eca5bc97252cfc96ce002c90fb906c8e92923c8e35fafc8dc9372c8c6a864c8b3b9c6c89d9108c89200e0c88fb717c86d21ccc865ec06c85a23afc858472fc84140bdc840c4cec8400c06c82f1d86c82946f6c823fe09c81645fac8129ea7c80c70a0c7f23ccdc7dd5615c7dc6b88c7aef078c782b146c7710ea0c744bd20c73de7b1c6fe84fec6c70878c6aeaef2c6a25f95c696e1f6
  | 6, 39 => 0xcfd6de89cfd0d75ecfc9ecc1cfb87ce7cfb7abf8cfae1d35cfa8956bcf823c1dcf793a2acf748438cf6c38bdcf339f31cf02b599cef802c2cef0fccacef09537ceeaee44cee54b3ecede3350cec1d34eceb1c493cea29ee3ce99a81ace5f7c1bce5f7a9bce5b6d44ce361dadce1b8ed0ce0116aecde3d902cdcd2a01cdc9b9b8cdb84d3fcda9505fcd9751ddcd7e5c1fcd41e4a4cd31d5e9cd1e668ecd187708cce0690fccdca7cdcca7fd25cca70b67cc98d9f5cc954c82cc82f055cc7dc8f9cc6ab8adcc5f7b17cc5e61aecc357bb1cc1a185fcbf66f73cbf40727cbdcf7a2cb760d85cb73eeaecb6dd62dcb3dd300cb2f9075cb2d8875cb28650bcb080e33
  | 6, 40 => 0xd44a4f0ad434873bd426f63fd3fa7279d3f3e8a8d3c012cad3bd75f4d3b4f03dd3b487fcd3a961e6d3865dbfd3861091d362c28ad3362fadd31fc438d31f84dbd31ec329d31a80aad310bd32d30ea293d3031cfad2f15d75d2e93b13d2c8c8acd28e30add2794bfdd2452712d23af9bdd22ef6cbd212210cd200cddfd1ff36a9d1f3cd31d1cc8c1dd1c7c4e9d1bf3a2bd1b4176bd1a7ef47d1a612c7d1a446bbd1a28086d198dec0d17386ebd1565a29d155e769d1510151d14aba1dd14664bed11d2089d113792dd0fbeb14d0e63c3ad0dab5c9d0cb63d7d0ca3ad0d0a6e46ad0a2d4aed09daefbd096b24ed074b897d06b229dd050497fd01d881dcfe34fdc
  | 6, 41 => 0xda878855da6be0d3da527fa4da44b5bada117538da077017d9ff3cb4d9efe7edd9eb83a1d9e9cd8fd9c94dc1d97ddc3ad9608941d9313103d92c3929d9245b9dd91d311fd91b440ed895f1a2d88127f8d86c34fad8649234d83950e9d8279b2bd824f0f5d824ce98d80395bfd7f57610d7f5289ad7ea9b31d7e8beb1d7b9be78d79ee78ad7844165d7807ea0d77d1990d77c65c9d74c9c67d737264ad72fbd2fd7175f21d6ed82bed6e72c01d6e6b2d7d6c8a6bed6abe96fd69dc3a1d66c4f9ad6357337d62f22f1d60a27d2d60a130dd5d1963ed5d0a758d5799d40d5773e31d5714c48d55bad7ad5303269d51713a5d4fa72a9d4a81bf5d490f0d1d4722a8c
  | 6, 42 => 0xe0354a7ae0195314dfef0019dfdf40a8dfc824fedfae262bdf9319d4df929883df8070efdf4ba6f3df29143cdf1f3d33df1ecaaddf1dc573def95d33def03607ded0fe67dec84523dec77c3fdec59fbfdec1d671debec1dadeae1d5edeaa5899de9b90f0de969f86de8a3788de6edd0bde6e5be9de33d78cddd35b71ddc9613eddc0908bddb958e2ddaaed06dd8e7838dd8252d3dd81e76ddd7f2b70dd707bbedd6a0630dd2127e2dd1b05d7dd13ae80dd077349dcfc2238dcf8b9b8dcacf0d1dc6ef227dc563795dc484993dc460083dc2b278bdc24eb9edc19b3e3dbf6b4a3dbc33bfedb8a2746db7e4174db62500adb5a1ffedb17145cdaeaef98daa7b9a3
  | 6, 43 => 0xe5352702e5186849e507ad97e4e698b2e4c88e9be4ba0f28e483918fe465a926e454a039e45061f2e43322d3e41c94e1e4176367e4122193e3ee397fe3b71f5ce3b05ad9e385d6e7e37ce2f7e374facbe36fc2ffe36c96bfe369b53de356b66fe32b9503e31eaca2e2f2b9b2e2f2b03ce2ee18e6e2d3e703e2bf6e81e2bc9a33e2b3b25ae2ac736ce2a6ce2be2a13f57e29eed1de283c2c2e27aa3d5e23b9e56e1fa5474e18373a2e173e8eee16ad342e167c619e149ff38e1161435e1030f10e0fd9f6fe0f1d3f3e0ea20e8e0da81f6e0ce96dee0c6a6f7e0bd6aace0a21b6fe09feccbe0696462e05b23fce0566b00e0540feee04fe6c5e0476ae9e035561b
  | 6, 44 => 0xea74c9deea6b82ddea5705b5ea56886eea162f0cea02bb29e9c7f3c0e9c54dc7e98f5b6fe96f86c7e958e88ee92b9e8ee9190236e9184542e90ffb1ce90b3496e8e636b0e8df558fe8d19751e8cef197e8ce53bae8c5e67be8922a72e87808fee86177dae85b5b1ce81e49afe8177ea4e802299be7fe5e35e7f6dad2e7f52dcae7f35fece7dc6dfce7cd7921e7ccac9fe7be4570e7527dd8e74c3dcce742d0f7e73d4bcbe73c1f10e72514dbe720a2c8e71db5eee7106b81e6e0f6cee6d4c35ae6c02c95e6b505e0e6b4bbd7e69f17b0e658870de6421501e604555de5fad5d2e5f743e6e5abb664e5a9e1a1e5a1d459e58aa17fe57c2167e54f4e73e54784b4
  | 6, 45 => 0xefea24dbefdf3de4efc1825cefac3970ef4f99e7ef406fecef1e8a8cef1b2a60ef0452e3eef70c8deef0ab3feeecc3a4eee174dbeedb3e73eed087eaee9004c8ee8e28d3ee5469deee4e93f4ee4e1997ee293b45ee126304edb045e1eda1a3faed921aa7ed39207fed33ba57ed12aaa7ecf78a18ecf66257eceab420ece2eb59ec7a79d4ec72643dec5f5033ec380b0aec292db3ec17cdd5ec0bf8fbebff3e90ebfd6f87ebc8b7c3ebbc6cd5ebb8a908ebb692c3ebb5502deba20bfceba1b544eb99bfabeb84ee27eb78753eeb76f58aeb6b0678eb69a78ceb4e575ceb3945a9ead411dbeacc9c1beabdcfe2eaa1dfcbea9cda71ea8c89eaea83f2e3ea77eef5
  | 6, 46 => 0xf477d976f4760f7ef44fb7a6f434e9eff4075878f3f18733f3ebe01cf3d5d830f3d4573ef3cf352bf3be7480f3a91d6df38e88e5f3851a90f3644e0ef359de57f344495df33ea3aaf33488f5f2f09288f2ebd2bff2dda8d3f2c454ebf29dd288f282c64af26ace51f24bb5b7f2273fb2f21489faf1e581c0f1e236d3f1d26382f1b2a3c2f19bc443f18ef8c8f18c99e4f1859256f17ea1d4f17ad37af16eefa6f158a0ecf1546b80f121beb2f10e8be9f10a2eaaf1045c50f0f205fdf0d7f4c8f0cdc0a2f0c5c165f0b88de1f0a4d4cef0a00f74f08528edf079be36f063ecf1f05dc0d6f05b876cf04d1209f04ab480f047088bf03c464bf02ec266effeeb02
  | 6, 47 => 0xf8b65c7af8b13b31f8b04fdcf8ae735cf87f7323f86868b8f85541fff82a16a2f7e84fc1f7d9468ef7b7cea7f7998111f77b0c21f77943c4f773c55bf75702eef74efe0ff73b6ac8f739e8e4f739c1f0f724a496f718431bf6b2d5f7f69b2d89f69a1c5ff6956b9cf68a896bf68a1211f680f9adf6767269f6716e50f65cf71ef649c878f63cb594f63b162df6264479f62028d7f61d237cf605c469f5e743c2f5d01ca5f5c165f1f5b1370cf5aaaca5f577c1aef575da6ff56d5d52f5686d9df55970bdf5488a54f52f2ec7f51e56f0f516158ef507da9ff502b51df4efd794f4e1289df4d69c36f4ce3fd8f4c7c348f4ba0c23f48cc82bf48c3e03f47acaa3
  | 6, 48 => 0xfd275e8ffd216ca6fd1a2429fceecc75fca12a0afc9fa11bfc7dc04bfc7c101ffc7aa034fc4f0d17fc4d8e6ffc3998fafc345be8fc33da76fc285fa0fc09362cfbeb26b9fbe40ba9fbe2affefbd71ee7fbc30093fbba3f6efba69317fb838abffb7a042efb6e06cefb6564acfb4f0182fb4bfc77fb46249dfb32837efb1f7728faf60acbfae2c294fae20534facb44bcfab168b8faa3d1adfa677ae2fa5f577dfa506f80fa4e2435fa3cbe19fa1e9fe9fa1232e7fa056a4df9f87c8ef9f1c884f9da4aacf9d2e096f9b294d4f9b0ee3df9b08755f99935f3f993cdc2f981b81bf93c7f7ef92ea861f9254a3af917932df914d8eff9043555f8f67e48f8d399eb
  | 6, 49 => 0xffd91cf9ffc66482ffb45db2ffb3c44affa74d62ffa548f8ff9a7feaff860d65ff81f4b3ff56d280ff51f70cff49d4d0ff1be114ff17cc2afef737e3fedfdd8dfeadbc95fe77eb4dfe6ee33afe6accecfe59a908fe5404eefe12e899fe0342a6fe002ca8fdf5c9a4fdf0150cfdecdae6fddf434ffdd0ae12fdc86a21fdc30c3ffda4c82cfd9155d2fd620871fd61f407fd5029adfd4762d1fd3eeef3fd3ee57ffd3c9b58
  | 7, 0 => 0x11263adc10bfae3a10b8a4e2107f11f5107e3a16103d464f103b6d6a101d3a670f796fce0f07c1cc0efbb3fa0eba51a00e565b420e1b49120e15e3bc0df9d8920d88ab620d67fab20d1017560cf3474c0c7215fd0b99d0ea0b98aa050b14af7c0ae391f30aae30530a32aa870a265eef09df7847097467bc0959a1a5090aca9a08b2bbdd08b0df5d08995cfc0881df240769cdfc07441b0a070d225305faf664053cf46e0531a68904fd6cfa04e87c6c04e75d1304768f770462e2c3040397f903fece1603d6c33f035208660343311c02231d9f0212166c01fd2b2b01ae8c7d01a78559019c476b0154e7dc0118e3c00117074000ff84df00e8070700ac046d
  | 7, 1 => 0x1ae4d7711ac2d41e1aaf7e181a90146c1a7ea15f1a5dae531a3d44e21a3b68621a23e6011a0c68291a0998cb19fde80b19fa861019f2166a19e0ae9619da989219c12ac919b991e619b0496419460a9a18e805e5185be9e71838d67517d2243b17acbd0f17953f37177a4ac21753b1a31723bdf1170018a816da215e16bc2f8e16a5d8421650ef4815d3857a15caf9c615c5e403159db583157e88f215614c44155a32b415585634152955fb15241335148d1f69146e5e80145294bb140f9d04140a77c613cab113136b94371354aaf11302451c12f63c4f127d6a10126dee07125484a512388b191236ae991225ba79121f2c38121746ba1207ae60115e33c4
  | 7, 2 => 0x28b450fc27aacb10279e57d527398efc27378b4326c3c8102659bf472617a86e25e5d8d725c5de46258ea27c24c7acdb24c5d05b24b3dce624a7f8ca24615bf42460cc0d2407f3152407ec9423d6237e23cd29ad23a3a5fc23a07f7c2322f0e321f8809921c2df5421bac3112190ca232162b5322160d8b221528ca6213b6f852134964020d22aec20abc4d2205e06042030dfe71fd92e071fc8264b1fbdc3471faddb081f9fb6df1f83644b1f349d001f311f8e1f1903f91e9ba8531e7aa7141e4409c21e12eea51db278171d530fb21d37b7a41d2548e41ce59a431c3b5ff01c2f6cc21c141d3e1c03394c1bf838291bbd338c1baa95681b9317901b8a2a4d
  | 7, 3 => 0x38c2f58238c100e638a21b013818e26d37f2345737e60914378ee36437879c2d372c28c3366b6413364cef0f362be1f535cbebb2359e497235807366350d811334966333340f0b723390d915335e77ad3292ef4b324b774531f693a231ef2c9231bc3001316f98ef313a101d312728c930e57f4a300c69d72fce29622fa993462f90678c2eafba6a2e881a1a2e502a012e1edfad2e1b5ae12e197e612e01fc002dea7e282d7069392d582da42d3d18be2d14b3522cd42a0f2cc3f4052cbe2c892ca63f0c2c73ccd42c1a9d712bfaa42a2b4103d02a9d8a602a9a458d2a8e40052a68411e2a472f7429c0d9dd2990563b293f62432901bcac28f2460f28ca8a2c
  | 7, 4 => 0x495cc415494998d7483af661480f95284805250e47f2955647b3efed472304f346d1f89246a2f859461d3f2b45b3e13d45799f20456877bd4535fcfb44b5f77344421aea44403e6a4434ee544428bc0944113e314409e00e4359bc5042f569dd42761a974251611041afc0ba413cdffa40c105964033f3fe400c07b53ffd306b3ff8b3703fe988513f66224c3f35fe9a3f0bdc963eeffc463eddf16e3ec947343ebb87cf3e688bcc3e3117003df766653dab0d2f3da01e793d852d2f3d535d983bc99bc13b747f543b73e32e3b2c79413b2584513b0e043d3a7e76de3a17d1d739f5be6d398c0e793945774c393ea90939167a893912e89d38dafaf538c41801
  | 7, 5 => 0x596d7c5859432be758bb1128589549c95817732457479f2d5718104b5697847a5695a7fa567e2599566f9f48566bce195666a7c1564437e7562d763e561f737956184d0b55999ab05597be3055803bcf557be60f5568bdf75551bab9548f9fc053166f265313a64853109693530c3b9052fc287052e2041552a527535218855c51bb8bdc5163432e512cd91b50e6186650db8b7050bda212501c7e764fbafa6d4facea714fab0df14f938b904f7c0db84ebcdd104e0cc91d4d2616974ccccdcb4ca22e004c8d24154c842c194c2bdd1f4c2bd51d4bf0c3524bd239524b92330a4b8093f54ad0f1d34abdc3214a4b89eb4a12e8b24a04a66d49f6855049a8a0f7
  | 7, 6 => 0x69b973c069b4b93a699340be696ef2ea68e9e3e868c1876d687fdf596874dd096859aee1680617af67fab31d67920816678a033767782b676776f33f67291f7767008baf66ddf11b66d189a266b49e95661d481d6612196c65e13cb365d9fcdc650f6d246445c17863ce944162c8ee09628458e16271e80661919923618a43006173fe3c615ffbb6614d9efb613620ce61080af960f7cc22606232ad6047661560102a775f7238585f6448e35f4812415f0768b55ec155545e299fea5e1d7cc75e0eb51e5dffd8175d6c75d45d0f805c5d0da3dc5cf7b35c5cca84095c6a0eb85b9ba6e75b874dfd5ad421dc5aa613ad5a31971d5a1944c55a159d7e597798a4
  | 7, 7 => 0x7942bcf778e987dc78e182fd78dc2c8b783521947833451477fd987477ef71fb77686fb276f16ebb76e21a1b76d3a44776cd15277674ed767581eacf751e5799750652fb7500b31574fa9b1474deb2ab74c3eeee74505ff374257c1474206dcf73595308731c419b72f4d2be724b4e70723b43b7721e9ab4721badda71e3be1671b2b3c371a9964371954080716fb67a714e915771292cd270a7d98d70331eee6fff7d1a6f69e9136f19c0d76eb237db6e77c9386e6a30bb6e569a656e33bd906dce67b56d9afaff6cb8be366c47f7246c309cb26bcc8eca6b654a006b57b44d6b3e67ec6af940bb6af7643b6adfe1da6ac864026a90906f6a1bbd5f69e113c8
  | 7, 8 => 0x86dd974186a5c9838662a046864388d78610dad485f402b785a7dfb985a0044685556c2185173d9c84d8f7e484aee6298498ec8b8452850f84446c248427559284234226840f8520840bef7a8403ffb384022d4183f8d26783280e8e82d91a5c8278e3bd8277073d825f84dc8248070482229c8281b0cde381936388818af42c818901a4814fc5a68147c06480cf161180af2ef880ae3c0e8073d25b805768a9800eb2b18002523d7fd082a67fbb2f7a7fb5859e7fad04be7f8ac0177f54f7b27ef7ce697ddba0bf7d9ceb1f7d8b294b7cd6994a7cabedf27c8cf0b47c5698d87b903e327b72f0ee7add35d07aaa315c7a96077b79df6cc7798dfcb4794c8be0
  | 7, 9 => 0x94e333d794d9c97c94c24ba494c0f4d194563c4c93e0683c93c4133893abb7b9937caf2892ca142392b9d74d92b2964b92af9d07929adf5e920b943a91d2822591765d6d90f67cdc90c01966906ea8d59043c76b901e94088fc63adf8ef661dd8e9ffb7b8e5805318e5347498e4129088e383f908e19ed338dddee3f8d9907e28d758bb48d5a51a38cc9780e8c4391f08c256f418be1e7878bd273e78b964eb98b494e1b8ad714e58ab448a78aa5454e8aa340e48a67d6c28a54ca6c8a4c3c1d8a38aa0889e015e689ddd579898013da89772a62895a01b98916e85188e7e81888dd3b3b88ce89378892ac7f88455abd8825567b881f649287a8db1687742caa
  | 7, 10 => 0xa4e3ba91a4a417dba42d5a52a41e314da41abcaca35d0b2aa32b3b93a319a18fa3174e73a29ebc7fa26c2569a1a04241a1820ecda112c02fa0ffb6dca0fcac3ea0e5e238a07b0d599fc0c2f19fa47aa19f91ea6a9f6938339ebdd6909eb52ae49de318e49d4afff09d48483a9ca1a5ad9c9efafb9c9ad0789c3d73b99bd9b6d89ba3bbe39b7d09e19b5deb559b0785c49ac540a79a6e412e9a68f4b69a49752499eea58099e6257599a56c57999cda839962d42198e83ddb987b76f5976012fc972e6174970e123b96b7305b963572ba963077aa96205e759618280595b70ba495a9059295a0d1fc95617cde9550522d953ecdd694f429c094f3285d94f14bdd
  | 7, 11 => 0xb60d4f38b5e2c7abb571f7ccb56cbc1ab4dbeaedb4620435b44b113cb3fd44ccb3e770beb3c898adb2873543b28728c6b1ff796ab1a88d4ab15eb096b15cd416b153aa36b14551b5b12dd3ddb10361eeb0e72900b05b40c8b0100c51af02d82caefd2561ae993f03ae78da4cae54ab61ade09bc8addd9b42ad5aad90ace8745aacddf064acb6a4c3ac82b7f8ac800c9aac60ad1eac5ed09eac474e3dac2fd065abd3fe29ab901db5ab2ff55cab21a01caa714b68aa275c0eaa072845a9afc7dfa91f869aa9112974a8ea9c01a8b8cc6aa88adc4aa805622ca7b0cd67a78cf280a78c9232a786390fa7211402a6f0ebfba67eb2c5a5c0cc0aa59eaad2a56e593f
  | 7, 12 => 0xc5ab55d6c546ff1fc49f9a55c4952c7dc47e25a8c33c0925c30fc0b7c2ca7f61c2188f7dc1f85ad4c0c85cc6c0c68a59c07a9346c046ba74bfb21428bf98b868bf948f3fbf6553afbf381b8ebf3359f4bf0e0b5bbed3f401be90e093be90c482be35702abdc919cbbd62aec1bd5a5adebd4fecaebd391422bcec988bbcc8b200bc618abfbc5c91d5bc386167bbc53bc2bb9ae00fbb858059bb5ea80bbb544ab2bb295ec9bb131840baa6f884ba7bb932ba770660ba5cc8c4b9d1e9cab92709dab90daaf9b9007c73b8f62d21b8f21284b8edcf08b8970682b8702ec8b848bfebb83b10aab805713cb8002ed4b7da9a1cb7ab950fb73b2129b65c079bb651b871
  | 7, 13 => 0xd40715c2d3bd75f4d3951635d38a1605d3362fadd31a80aad31542f5d3031cfad2ef7209d2ebcde3d2c6fc35d2b7edc9d2307b39d1bd2537d1452756d1448264d0ca3ad0d0be4e16d08388cdd036ae77d00a69dfcfe583b5cfd6ac6bcfc792a9cfa8956bcf471cf2cf2ecd55cf297a52cf22e604cf210984cef2dd00ce851866ce6cbcbacd61e132cd1c04a4cd1a2824ccdca7cdcc5e61aecba3f8adcb7cb384cb6dd62dcb5f025dcb2d2418cb046269cae7803dcaa71bcdca92ffd6ca6db827ca287964c9eb79afc9ded86ac9b02b57c99642eac89d9108c88304f0c85a23afc823fe09c731547dc704bb10c66dcc1ec6654b42c6336ab3c6031c25c5c8e9c0
  | 7, 14 => 0xe1945288e16cf59fe143a3b8e141ded1e0fd9f6fe0d0f70ee09f9aebdffc8c69dfe60be4dfb74ac2deec7391deb960f8de9f379bde969f86de8bdd46de5a4190de12385bdd3a9a58dcf547bedca97768dc8c0b4bdc6ef227dc4ccb71dc0cad0edbee5854dbc13bb9db9310bedb7e4174db0c1ca1db0a4021dafd4990da4a4739d9fe52cad9a287d2d901b070d8f66830d8f41f96d8deff73d8ccb0b9d8a33f5fd86a8e59d82c1362d814ac4ad7f85523d7c6858cd7addcf9d6fc7721d6ed4a62d6ceb053d6abe96fd682a4c9d5f71a1bd5eccc3ed5dec4d9d5d8d431d5b3ecbdd5acba66d5a19f98d55c0072d534cb64d50f9f4bd4f8af90d4a698e3d46c3b8d
  | 7, 15 => 0xf089ccf1f063ecf1f0354083eeee0742eee174dbeec4734beeacf573ee4e1997ee34006dedfd7554ede38b11ed77ac93ed70bc95ed3ee7eaed358844ec16df9aebe0eccdebd66b22ebc24cb7eb78753eeb1565cdeb14b937eaf0c105eaaa5d3aea6c402eea698878ea4f1b8aea37b8e1e9a8b48ee950ee3fe942b3f2e92a30eee854f989e844ca28e83df118e83674eae82e3dc1e7f6dad2e7d8a75ee78a34f4e73053f7e70765b3e6e6802de6b505e0e68c4b2ae62f46a4e5d834a1e5ac1078e544db99e4c655b5e4691bc0e451853ae446f1cfe41fb5a3e4122193e411a88de3e2d3dce3cb5604e2d8f25de282bd1ce25819e9e23de7ffe1db0893e1da5c48
  | 7, 16 => 0xfe479e77fde46856fdc30c3ffda47033fd97ce6cfd8efdd7fd463b17fc8ffa02fc75dafafc502465fc3ceb22fc33da76fbebf135fb32bec7fb30e247fb195fe6fb1262ccfb01e20efab835b8fa3e094ff9dcee9ef9bde6d4f9b0b854f9a697daf992efc0f981b81bf916b786f8bd48e4f864ef3ef84e0911f82f9b39f7cf18a0f7b1a973f7a8d2b3f768d1c9f74efe0ff73aae9ef736997df656c629f561f069f55970bdf4e27a4df4e1289df4cbf97df4bf708bf4a4bf11f4190703f3e5a7b1f3da1aaff37c3c8cf312b3c0f2f6e39af2f01557f2bfe1f8f2bc500cf253874ff1f58d90f1b49a4bf1b2bdcbf1b29681f1aa51e2f19b3b6af191e664f0d7f4c8
  | 7, 17 => 0xffdcaa97ff5671dbff11ad9bfe74ea74fe5c09cdfe5404ee
  | 8, 0 => 0xd4a698e3a5c0cc0a8e41290879df6cc778e182fd72f4d2be678a03375163432e3d852d2f2bfaa42a2460cc0d1e7aa714
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 3, 0 => 0x20260901300402036088240545400802026090150105206
  | 4, 0 => 0xa298040a0000001a0060101d250020780180407453008140020082501052010021a211404148018020101d1500207809824040040041e0060101800c1102a2a0040f4540081e8a801003044120280982404004004028a80103d1500207a021a4000040440a8a80103d1500207a020a40cc010080e8a80103c0040201828824010130480aa26410180080103a2a004034540081e8082903404c12020021a2110130480a8a80100000c0103801804060040040e022090140441202a8990405513208098020101d1500207001802070130480a8a64101000c1102a020a40d4540081e8a801008010110280982404c010080e006010180101102
  | 4, 1 => 0xa418240ec010080c0060883b04412020020a20d4041481a9a20100d0109200a2a0040f4132080a026090151500200809824054041481a9020900400c0203a298040b013048080060081d0105200801804074940081e0260901000c0103801804070130480a00601018010110280982404c010080e0060101c04c1202a020a40c0000000a026090150105206609024040041441a8a80103c04c12028298a408c110480a8a40100000c11070020a20d0030080c006088130040203000802060030440aa264101544c820280180406c120480a8a8010030040203a020a40d4940081c0000003501052068098240501104809802010180041102
  | 4, 2 => 0x801804070130480a8082903514c02050020a2030110480a8082903414c5204801804070030080e0260901544c8203609024050130480a0060101c20c820680982404c010080e0a20900000c1102a020a40cc010080e0060101d1500207a020a40d404148180086884515002000000000d4540081e0060101d0105206809824050130480a026090151500207801804070030080c004008230441202a2a00401404148060060101d010520600180207001008040080080000c0103a020a40d4041481a8a80103c00c0203002022040030440a0060101800c1102a488040345400802808290330040203a020a40c00414404000000100100103
  | 4, 3 => 0x20060101c04c1202a2a0040f0030080e0060101c00c0203
  | 5, 0 => 0x20880400004044080080881000c81020020a20b49100800000000180085102002002080010440a9a401004004020100000004000000228a80100000401040000000600200410008008200000001002022050030080c008088154006201000000080000001c000000180105107649904000030440a8a40100520412010020020c0030040c0080081801001030020a20000000010000000300100103a88044000000000800600818010010300202205483048000040881000000028288240000414412006010180000003001902040000001d9264100001051060000000c0010040c000000053440201000802060020040d9264100d1500200
  | 5, 1 => 0x60000001a8a40100544c82020010a2054540081c0000001000401030018220c0010040c00800818010d100409004020000000800628825400620180982404004004129060900800000060008220400000020006008180105107a290040000404408000000300085102a89084000000000d80201018000000500200202000000140000001000411020020020f013048080086884000c1107a2a0040000000004000000000000006001802060041440280829008008510240900400003044080060082515002010020020800404408008288380000005002022054041481800000000010010100180207453008169a40100000c5104
  | 5, 2 => 0x1822040000000c006088100000000a2a004000040440aa003100c00c02030000000e0030040c0042881800000070000000200300414008008200000007808824040040040c006008180105104409004000040440a906090051500201800804020041441c00000035150020740900400000000140000000501052010020a20b404148040080080800000070000000000414414000000380000003000000010130480a0a62902324c8201a2a00400000000040080081d15002000000000c0040040c0000002800000000020020d404148028a80100000000030020a20d0030080c0064081800c11020020a20c00000020002088000100103
  | 5, 3 => 0x94d20080280829000000000842908402000000100060082000c11020020020e003004100084880001051050000000e004004040000003800000030020a20a000000158a62100800851020000000d513108000000001801091070021a20a003044080000004000c11020020020c000000000000002800000060000001000000022808290000105105001802060040040c0080881000c11020010a20540414804000000280101102002122000041441800000000000000000000005013048080000001800c51040020a20e0043441400800838010510000100208003204180000000000c01030020a2080030040c000000100085102
  | 5, 4 => 0x4090040000304408006088151500207409004034d100800000000100000003002002000021440a0060101800401030018020600000020002008200000004000000020000000c0000001800851020020a20c0000001c008488380000000001002080000000a006010180000002a020a4020040440800000030000000280080403404148180000000800000010018220400000010002088100000003208804020010040e808290080101102002022040031441400000030010510400100201051048018a621008000000600200202000000040000003d01052060018020600404408000000454480200a290040140414804004088151500200
  | 5, 5 => 0xa812008040000001000c0103a4182403093208000000002000c11020000000a00304408008008200000004a298040a003044080000004515002000000000c0020040c0060082800000070020020e004004008220100800c81030020a20e003144100060883d24402010020a20000000018008288380041102002002080000001c0000001000000080000001081200800008088100000001a4082402000000100080881000801030020a200004004140086080800c01030018820c85210804008008180000005a4880402003144140086882800c0103a020a402000000040000001515002000020a20a0000001c0080081c1441200
  | 5, 6 => 0x20020a0040440a8a80100001011020020a202004144040000000800801046499040000104408008288000000006001802080000000c0064081000801040000000e000000080000001400c02030000000b092108029220100000401030020a200000000040060081800c01040020220400214408000000280000002000802060000001c008008180000004000000100000001c006088100000005a2a0040e003004100000003510c1201a020a400002044080080881001001030018a20a003044080020881510c120100000007001008040080083d150020700000000004144140080083324c82000018a20a0000000a8a60102d44c4200
  | 5, 7 => 0xa0000001400808810000000600202204000000180000004000000070018220400400418000000150105201a2a00402004004180080080001001060000000e0000000c000000380000002001902040042441c0000001000000030008020345400802006010180000008a020a402004044080084880000c81030020020600000004002008254440200002022040000000c006208300041100a020a4034c2048040060082800000050000000e00400416928010380041102002022040030040e8a80100000c11020018220400000010000000450105206a89884000030040d0240100800c5104a020a40200000014004088100040104
  | 5, 8 => 0x20020e0030040c000000100000005001822050030080c00828830000000300102204003044080000000800000060000000e00404408004288100101102002022040032040c0080080000c11020000000c00314416a201100000000030000000400000014006008280080103001802060000000e8840900501052010018a20945400804006008180000004a2a00400000000168082900801001040020020c0030040c0020080800c0103000000080040040e8a80100000000000020a208000000100082880800000010000000c0010040c0080081d15002010018a2090030080e006010180101102002022040000000c0082880314c4201
  | 5, 9 => 0xc00000020008088100100103a4082400000000080000001d14802000000000c0010040c00000000000000100000006004144100000002800000000020020740424801824090121484200a800c40200104408006088100000005a020a4014041480400800818000000582882400000000080080881000c1102002122040010040c008088100000002000000040000000c0060081800000030010a204004044080084881000c0103001822040000000c0000003000801030000000e000000140084881000000018018040745300800004288100000000a2a00400003004129a20100000c5105a40824000010040c008488000000000
  | 5, 10 => 0x200208c13008040000001000c010380982404004044080080081d1500200828824000040440a0260901001051060020020600400400000000300080103000000060032040c0060883d1500200a2a0040e0020040c00000030000000500182205494008000040081800000020020a20a00204408008008080000007001822040000001e982090080100101001802080040040c0000001520c12078098240540414818006288280000002001822040040041c0000003001001010020a20e000000180020881414c5204000000040041441e9a80100001051000020a20a0030440a9060900800000076499040000404408008088100000008
  | 5, 11 => 0x180208000000200080081d0105206a4a00400002144100080881000000030010a204003144140060081800c11020020a20b4420480400000040000000164990402c1300800000000100000002001802060000001c0080881000c110200102204004144000000000000000060021020200304408006408180085102a880440101304808008688280041102001002060000000c00000018000000660080406c12048080060881304c020000080209001008040060883800000030020a20c000000080000003304c02010020a200003044080080881000000020000000e0010040c0000002001001070000000c001044080000001c00c0203
  | 5, 12 => 0x18220e00000018006088100101102000000100000000e9a401000010010100000009013048080082880300402030020a20b481048000040880000c11020000000600414418000000200040103000000040030040c00428810008510200180209404148028a401000010510000180206003144168082900800c01030021020c0032040a8a8010080000008000000000040440a0260901000c01040020a201011048080060082000000020000000c0040040c0060081800c510500180206002144080000000801011020000000400434402a242100000000070018220400000000004288121484201000000040000000e006010180000006
  | 5, 13 => 0x800404408000000250109200a2a00400004144180060082800000000020020e0000000400868840010010700200208000000200000002001011020000000400400418008288080105104000000080030040c0080881000000020000000a003144100000000800c110200100206004004128a80100800c110220880401453008140080083d2440201409004000041441c00800838010110200180206004004180060881304c02010021a20b404148040000000000000020018020885210806808290080000000a2a0040e00000010000000000000005a4082400004144128a8010080101102a2102402003044080000000a1484200
  | 5, 14 => 0xa000000080060081800c0103001822040040041c00000028010010000182204003044080000001b14c42000000000e0000000c00808810000000700000006000000200000000404c12020018020a0000002000800838010010300000005404148028086900000c0104001822040020440a8a80100800c01050000000e0020040c008008380041102a2a00400000000140000002801011020020a20c00400418006008200000004a2900400000000180000001304412024090040000400414008008080041102a020a403454008069020900000c0104000000080000000c0082882800000020000000151210800008008180085102
  | 5, 15 => 0x20020000414414006088100105106000822055132080c006288280000003a2a0040f4d200800006088000000007000000100041441400208800010510500080206004144140082883000c01050020020600414410006288280000007a2a00403452008000000000000c0103a2a004014c20480000208810010010300102204004044080000003800c8103a81024034c204804008008180000002a6900400004004180000003d4484200a6900402000000080000003801051050010a2040000000c0000003000c1102000000074d200804006288280000005a21824000040040c0000001800401048288240145400800000000180100100
  | 5, 16 => 0x10020800314410006208080100103002002060040040c00808815150020100000006003144160020100c04c120262988400004004000080081800c0104001822050130480a8a8010080105100a020a4000020440800000018010d1050020020d500188040060881000851010010020881200802a040900d30412010021220545300800008488100105101002002060000000800200818008010300000005001008068a80103d440220000000000c11048080060881000c510400200200003044080000002800c01030000000000000010008288352500200000802074c2048019264100800c0105a020a40200304408008008080000005
  | 5, 17 => 0x10a204004144180080082001011020000000c00000020006088100000007a8990405503048050a421000010010000202205454008000000001800c010300202205510088000082883400c020300000005502048040080083d30812010000000a004144100084880540c12010010220548304802906090000000008000000040030040c0000000000c0103a6900403001008040062882800811020000000c0031041a9020900801051010020220400000002808290000080103002022040040040c0000003001011020010a2050510480000000030000000100180206003044080042080d4006201a218240e004044080060082000c8103
  | 5, 18 => 0xa020a403404148040000002a14842010000000a000000180000001000c0104a6900400000000040086882800c110200000006004144140060081d010520000202204004144060060101801001040020020b501048040000000800000020020220400404408000000000100103000000100000000e1a60900000000030000000c001044080080081800c010300200202000000180082882800c110200000003453008140060081800000070020a2020030040c000000380105100002022040030040c00428810010110200200208c53108000060081d01052000020020200400418000000000000002002002074520080000828838010d100
  | 5, 19 => 0x202205483048000000001000000020020a2034041481aa020900800c1102a4182400003144129060900800000010018020800000008000000380000002001002094041481a8082900800c010300180207013048090a42100530412000000000a000000100082882800c51050021220400404408000000380101102a020a4014041481800848805010520000102204000000180020080800000030000000d454008000000002800000030020020e002144080042881001001070000000600000018000000200000003828824000030040c008288280101102000000060042441c0060082000000060019020400000010000000380109100
  | 5, 20 => 0x800608810008010400000004c13008000080083001001050020020340414806a060900d44022000021a20a0000001e8a80103d4440200
  | 6, 0 => 0x14202000000040000002800000000000c2020000000c00828808000e1000020a20c0020440800620808000000200080206000000140000003800000000000000e000384040000003000c010500000004004144000005080d344020100000004002044080000002800000000018a200000000040082883000000030000000c000000180000003520c12010001c2020040040c000000100080101002002000010040400000018000000100180206004104059264100800000050000000c000000100000002800c01030000000a0000001800000030010110200192200004044000060880000000040020220400320418000000200000007
  | 6, 1 => 0xb44204800006008180080104000000040000001c0000002800000040018a20a0000000c00000018000a10000000010000000100000001d3440201000000040000001e9020900800000080000000600000020000000300109102000000080000001c00868800000000100000008000000180082880800000030020020c003004040000001800000060000000a0000000c0000001000c810600000004c932080400000038010510700000006001004040082080800000050000000c000000200000004000c0105000142000020040c00800818000a10100180206000000080000000801011020000000400000018000000180100101
  | 6, 2 => 0x4002044000000003000000020020a20200400400000000100000003000000040041440400000030010010400024202002004100005080000121000000001000000008000508000108101000000060000001800000010010010100004200004044080000000d3480201a2a0040200400404000000200000006000000060000001c0060881000000040000000e00008404008288080000002a800c402000000080000003800000050020a200000000080064081544022000020a2080021440800000020000000200000000003044080000000000000030000000c001004040003080800021010001c20000000000000000380000007
  | 6, 3 => 0x400400414000000400101102002002020000001c0000002800121000020a2020040040c0080081800061000001c200004044080000001000000050001c2020000001c00000040000000300200200000000080001080000000000020220400028404008288000105100000142020000001000000010000000480080402000000080000001001051070000000a000000080000001800801010020a2080000000c00000018000000400000006000000080020080800000030000c2020000000800800808000000400082200000000140064080000000020000000a000000080062880000c01030000000400000008000000180100103
  | 6, 4 => 0x4202003004100000003800c01050020220400000020000000100100101a6900401404148000080881000000020020a20c000000080000001800c010400000006000000100082880000000060000000e00300410008008080000002001002060000000800628808000000400000002004004000000001000000030020020f50304804008208080000002001922020030040c0000001800000000020a2020000000c0060880800000020020020e000000180042881000000060000000c0000002000000018000000400000004003004100000003800000040000000400414410000000380000003000802060000000c000000200000002
  | 6, 5 => 0x40030040c0000002000000000000000c0000000aa20110000105106000802060000000c000000100100107001802060000000c0080081800000040000000a00000014000000080000006000000040000000400000010008010400200200004004069060900000000050000000a00000018000000100002100000000060000001c0000003000c0103000042020032040400608810000000000000004004144000000001800000040000001000000008000000180000003000000060000001c00808810000000300190200000000140000002000000000020a20800000018000000280000006002122000000000c000000380000005
  | 6, 6 => 0xa61024000000000c00000018010510500202204000000180060082324c820000200201483048040082883d40812010000000d4c2048040000003001001010000000a003004140000002800000030000000a000000040000001800021000001c2020000000800800808000a1000020a20a00424400008008180105100000000060041441e9a401000008010000218202000000100060881000000010010a200000000080000003000c010500000004000000169a40100800000040000000400000018000000280000003001002080000001800800808000000700200202000000080084880000000000000000400104408000000300100105
  | 6, 7 => 0xe002144080000001800021010020a200000000190a4210080000005000822000000001c0000001800000030000000c00000018000000200000004000242020000000c000000180100103000000060000001e902090000000003000000060000001c0000000000c11000000c200004044080000003800000020000000a004004040000003000000020000000a00210400008288200000003002002060000000800000018000000200200202002044080080080800c0103000000060000000c000000200100106000000060000000c0000004000000020000000a000000180000004001001010000000c00000008000000100000001
  | 6, 8 => 0x800414400006008180000006a020a4020000000c0060881000000030000000c0000000d0a42100800851010000000200000004000000052041200000000020000001800000000000000200000000004144129020900800000050020a20a0000001c0000002801051050010220000400400002088100100100001002020000000c00000030000e1010000000c0020440400808810000a100000000040040040400000018000000200000007404148000080080800c0104000000020000000c0000003801001010000000a0000001800000010000000200000006000000200000001000000040000000e00000008006088100000002
  | 6, 9 => 0xa0000001000030808000000000200200000000169a40100000c0103000000080000001800200818000000600000008000384000000001000000080020a200004144180000002000c510500000006000000100000001800000070000000600000014000000300100101000000040000000c000000100000007000000040000000800000030000000000000006000000080000001800000040020a200002044000000001801051050020a20c000000180007080d44c420000000006003144100000002d20c120100202204000000180000003801001000018a202000000000000001000000040000000000214408000000280100101
  | 6, 10 => 0x2000000080000001000000040000000e000000040000000000c010300000004000000180000002001001010020a20e00000010000000080000005001822040000001c00000038000e10000000006002044040000001800411020020220400000002a262100000000010018020a0000000c0000004000000040000000e0030440800600820004110000014200002144029840900000000080000000400304408006408080000003000000040000000c0082880000c810000200208004144029a40100800000060018020a0010040c0040081a148420064990402004044080000000800000020000000600000004000000080100107
  | 6, 11 => 0xc00304408000000100000002000000060000001c0000000000401010000000c00000002a06090080000003000000000000001c0000001800000020018220400304408000000300105101002122060000000c0000003000000030000000e004004000000001001001000020a200000000080001080000000060000000c004204040000000000000020001420041100804000000000100101000000020040040000000028000a1010018220400000012922010080000004000000040000000c0000001001051010000000c00000008000000280000003001802060000000c0000003000000040020a20c0010040c0000001800c0103
  | 6, 12 => 0x2002080000000c00600818000000700000002000000000000001801001010000000600000018006208300000000000142000000000400000018010510600000002002044000000001000000030020a20c00028400000000010440201a40824000000001c0000003000000030000000e0020040c0040080000000060018a20a0041441400090805244020100200202004144000042080800000060000420000000008004208020480201000000040001840000000010000000400000004000000000064081800000060020a20c0000001000000030000610100000004000000140000001800000030020020e0000000c000000100000002
  | 6, 13 => 0x4000000080000001d14c0200208804000000000800000018010110000000004000000180082882000000020000000a0000000c0000003d2440200001822040000000c002008180105100000142020000000c0042880000000030000000600000020008008000000002000000040000000c0080081800000030000000e004144040000003800811010020a20a00000018000000100000007000000060000001c0080082800c91004090040349100804000000000012101000000080000000c0080881000000010020020e000384000000001800000050000000a0000001c0084880000000030000000e0032040000808810000e100
  | 6, 14 => 0x800000010000000100000002000802060000001c00000030008410000000006000000180000001000c510100000008003144140000001800000010020a202000000140000001000c11020020a2020040041c00030808000000500000006000000210240100000000040000000e004004140000001d344020100014200003044080009080000000050000000a0000001c006488000000002000000000040440800800808000000700000006000084000000001001051010010a204c93208040000000801001010002420200000008008088154041201000000000000000c0000001000c4106002002000040040c006008180000002
  | 6, 15 => 0xe0000000800000018004010100202204000000140082880000000050018a202000000200000002001001040000000400000014000000300000007000000060000000a9020900000000050018020600000002a20110000105106001802060000000400000018000000200000006000000080080881000000050000000a000000000080082d44842000020020f48304802886090080000000a2102402004144000000003801051000018a2080000000c0080082000000060000000400000008006488000084101000000040030040c00030800000000200200200000000000007080000000020000c20200000018000000100105101
  | 6, 16 => 0x200000010000000100000002000242000000000c008008053440200a41824000030040c00208810000000200190202000000000080080001001070000000e0000840000000030000000600000009483048040000001000000030000000944304804006088100000005000000040000000400050808000a1010018020600000020008288300000007a2a00402004004040000001000000030021820200000010000000100000000000000000000001c000000254006201000000060000001400000010000000300202204001044080000002000000070000000f452008000000001000000060021220000000020000000100000004
  | 6, 17 => 0xa6880402003044080000001800000030018020600420404008008200000005649904000000000c00408810000000000188202000000000000003800000080000000e0030041192641008000000500200208000000080062080000061010000000600000020000000380000007000000040000001c0000002800c01030020a200004304040000002000000070000000400018404000000180000006002002000000000c0003080000000020000000c0000001800608810004110200000008000384000082880800000080000000e0021440c000000180000004000822000000000c0060082001001070020020a0000000ea20110000000002
  | 6, 18 => 0x2122040000001c008488100000002000042000000001c0000001800000030000000e0000000800000020000000600000004000384000000001000c01030020a20e0000000c008088100000003002002000000001c000000280000003002002000000000800070808000000800000008000284000080081800000040000000a000000040007080801001030018020800414400000000100040103a020a400000000080000000d3440200000000060000000800010800000000400004200004004180000001000000030000000c00028400000708080000005000000060000000d0240100000000000000000e000000000000002800c0105
  | 6, 19 => 0x60000000c000000100100103000000060020040400800818000000700200202004144140007080000801000020020800400410000000400000003000000020000001c000000150105200a800c402000000080000003800000060000000400414400000000280000003000000060000000400000020000000700000006000000100000002001001070000000e0040440800000028000000700000004003204040000001801091000020a2080000000800400808000000800080208000000080082883000000070000000c000000080000002800000020002420000400414000000180000004000802060000000ea26210053480200
  | 6, 20 => 0x4004044000000003800000080000000e0000001c00428808010010100000004004144040000003000000040000001000000000000000300000002001822040000001c000000280000002000000020000000c0000002800000060000000400000008000000100100101000000060000000c0000001000000050000c2000000002000000020010010000000008000000000082880001001060020a200004004100000002001001030020a20e0000000800000030000000500014202004004100082880001001010000000a00314400000000300000001629884020000000c0000000800c01030000000800000004000000100000008
  | 6, 21 => 0x6000000100000001001091000000000c004044080040881000000050000000600000018000000080000004000000080000000800000010000000600000004c53108040086880000c01030000000a000384000000001800000030018020a0030040c0000001800c01030010020000400400000000280000006000000040000000c0000004000851030020020748304800000000180105104000000080000001c0000001000c9101000000040000000c00000010010010100080202004104040064880800000050000000e00000010002008000000003000000100000000c0060880000c5104a41824000010440000200818010d100
  | 6, 22 => 0x600038400000000380000002000000060030040c000000380000005000000040000000c0000001000000000018220400200404000308000100106a688040000000008000000280000003000000080000000000000000010110200000010000000000000002800000088288240000000014000000100000002409004020000001c0000000801001076499040000300400000000100000001000000080000000800000018000000500000002000000040000001000000060000000a0000001c00000010000000300004200852108040000001000000020000000c0021440400000028010010300000008000000200060081800c0103
  | 6, 23 => 0xa000000040000002800c0103000000060040040c0009080800000070020a20c0021440800800808000000200000000003244000000002801001010000000c0001840400000038000000000182204000000180009080800000020020a2000000001c00000038000000600000004000000080080081800000080018a208004004040042882000000040000000e003104040080881000c0103000000040000000800000000000000200000006000000080062080000c11020020a2000000000c0000001d0105201000142020000001400050805150020000000008000000100000002000000040000000a00000014000000380000003
  | 6, 24 => 0xa003244000080081800000060000000400414404000000100100100002022040000000c0000003000000030000000a0000000c00828800000000300000002000000180000002800000050000c2000000001000828800000000700000004000000100080081801011020000000c002144040060081800121000000000600000014000000100000006002002080000001000000028000000200004202000084000000003800c010400000002000000140000002000000030000000000414402a0409008000000600182204000000140080881000000080000000e000000200007080801001000000001000000010002008180000003
  | 6, 25 => 0x40041441c0000001001001010020a20a0000000c0005080000000020020020c0031040000628820000000800000004004004040000001000000030010a2020000000000000040000000200000010001044040000001000000060000000a0000001c0005080800c110700000008000000080000002000000020020a20800000008000708000000006a48804020000000c0000001800c010542908400000000080000002800000000000000400000010000000280105101000000060000000c000000100000000000000040000000800628808000000600182204852108040000000000851020000000600000018000000080000003
  | 6, 26 => 0x19020e0000001800030808000000400000010000284000000004000000020000000a000000140000001000c5105000042020000000c0005080800000030000000600000020000000300000007001802060000001400868800010c10100024202000000200042882000000010020a20e0020040000000020000000200080206c9320800000000180101102a6082402000000100000001800000030000000000400404008008180105101a020a4020000001c000000180000004000000080000001c004008000100103000242034810480400000010010510000000004000000080000002001051040001420200000014000000100000008
  | 6, 27 => 0x2002000000000c008688000000007000000040000001c008288080000008a6082402004144180082882800000030020a20cc1300804006408080000006000000060000001000000008000000600000002000000080060080000c9101000000080000001400868800010010700200208000000080000003800000030000000000048400000000200000004001802020000001000010800000000600000010000000080000003800000070000000400000000000000100000004000000040000000c00010808000000200180206000000140000001000c01010000000a004144040000001000851040000000200430404000000100081102
  | 6, 28 => 0xa0000001292201008010510500210202000000200000003304c02010020020a0000002000000010000e1010000000a00204408006408080000006002002000000001800628828000000800182204000000100080083800c010000082202004144100000001d15002000019020e00414404000000080000003001022000000001c000108000100103001902020000001c008088100000003000000060000000000000018000000300000004000000140000002800000070000000000304408008288380000007000142000031040400000018000000700000002000000000000003904402000000000c000000180000001000c0103
  | 6, 29 => 0xa2102402000000100080081800000070021020200000006a220100000000020000000e812008040009080000000030020020c0000000c0000001800000000000000e0000000800000028000210100182204004244000042080801001030020020600000020000508080101102000000095121080000000010000000500000008000000080000002000000060000000c000384040000003000c01030000000a8521080000000028010010100102200411008000082880000000050018a208000484040009080800061000000000400000014000000000000006a4880400411008040000001800000040020a20e00000018008008380000004
  | 6, 30 => 0xa0040040c0000001000000020000000f45400804000000200002100000000080000000800000020000000400202204003004140000001000000000000000e00000008008288300000007a8908400004044080080080800000020020a20a00314410008008000000007000000060021040400000028000000200000006002104040000002000000020000000400000008000000000000006000000080000000c0000001800000030000000a0000000800000010000000300000008000000200000001800000030000000c003204080000002800000010000000e004004000062882801001060000000600000021024010000000001
  | 6, 31 => 0xd50104804000000280000003000000080000001800620808000e1010000000600000010006288280100100a21824000010440800000018000000000202204002004000000002000000030020a2080000000800608810000000500000007454008000000000800c0104002002060000000c00000020000000200000006000000000000004000000010000000400028404000000300000003000000000000000c0082880000000030020a20a0000000400828800000000400000000000000080060082800c110200000000002104000000004000000020020a200000000080009080000000030000000b44204804000000200000002
  | 6, 32 => 0x180206004004040000001800c51040020020c00000000000000180000005000000040040440292201000000000700200208004004140000000000000030020a2000000002000000010000000200000008000000080000002800000050000000a0000001c00640800000a10000200200000000140062882000000020000000e000000200000001800c01010000000400000014000308080100104a2102400004004180000003d3041200000000060000001000000010000000500000006004344000000001000000060000000c0000840400000020000000700000004004144040086080800000040000000600000018008008180000003
  | 6, 33 => 0xa004004140000002000c51040000000a004004040000001000000030000000e852108000000001800000010000000e00000020000000100000004000000040021440c00000008000000100000004000084040000001b04c02000000000600000018000000300041100002002020000000c008008180105100000000060000001c0084880000c11020000000400000000000000280000004a2182400000284040000001000000010000000c00000010008088100000008000000060000000c00800818010010000200201443048040007080000000020000000841100800006088100100106001822040000000c000000280101102
  | 6, 34 => 0x40000001000000028000000200000002000000180007080000000040020a20c0041441800000030000000800000004000000080000001800000030000000c0000001c0082880801051040020a200004144140003080800000010000000e000000180000001801001070000000400404408000000180000005000000060041440000000020010910000000006003004100082880524c020100200208000000180003080800000030000c2020001840000608810010010040900402c5310804008288080000002000000020000000800000030000e1010000000e000000100000003801051010000000e0000000d024010000000006
  | 6, 35 => 0x1c202003044080000003800000060000000600000008008008300000007000000060000001800800808000000800014200000000080000003800c81000000000600304408000000100100100000000080000001000000038000000200000010000000140003080800000050000000a00000010000000000085100000000020030040c0000002800000030000000c000000080001080800000030000000c0000000000000020000000400200202000000140082880000000030000000600000020006008280000005002002060000001c0000001800c01050018a208000000100000001801001010000000200000018000000180000005
  | 6, 36 => 0xa0001840000000038000000800000002003044080080080800c01010000000a000000040080080800000070000000600000020000000000000007000822000000001c000000300000001000000080040440800600828000000200000004002044000000001000000060000000a0000001c000000080000004000000040000001c0000000000000020020020e00000014008288000000005000000060000000c0000004000c8103000000020000000c0000004000c5104000000100000000c0000002800021000000c200c531080000000018004110200100206004044000000001000000070018020a00400404006008180000002
  | 6, 37 => 0x20020e00400406a040900d308120100000002004144000000002800000060000000200000020006408000100101000000080041040400000010000000600000004003244040000001000000020021a200003204040060082800c1102001802094d2008040000002314c4200001802080000001c0064080800000010000000e000000040000002000c0103001802080040040d8a62100801051010020020e0000000800828805400620100082204c13008040082880000811020000000400028404002008180000003000000040000000c00200808000000300000009443048000000003800000070018a20800300414006288200000005
  | 6, 38 => 0x200320400000000100000008000000000000001c0000002000000020020a20000420404008208080000002002002060000001000000030010510100000004000000140005080000000010000000c00000000000508000000006000000054d2008040000001800000060001c2000000001c00000038010110200210202000000180005080800000040020a20a004044090a4210080080100000000060000000c0000001800000080010020000300414002088100000007000000060040440800000028000000200000002004144040000002800c0103000000080030040c0000000000000070000000c00028404000000100000002
  | 6, 39 => 0x202204000000080080082800c51040000000c0000000c0000000000000020000000e000000000000002800000070000000000400410000000200080101000000080030040c00000030010010000000004000284000060081800000010000000600038404000508080000004000000040000000c000000100000000000000040030040c00808810000000700080200000000080000001800000080000000a000000180082880000841010000000e0031041c0000002800000000000000e0000000c0000003001001000020a208004144029840900800000030000000a000000180000003800000030001420200300410000000054484200
  | 6, 40 => 0x10a2020000000c00868800000e101000000100000002000000018008510200200202000184040042881001001010000000c0000000800000018010510000000000000000040082880000000020000000a000000100060081800000030000000f4041480000000020000000300200200004004000060082800000020000000c00414400000000180000006000000020000000c0000001800000030020a2020000001c00070808000000700200201481048040000001000851010001c20000000018000000380000006000000040041441c0000002800000060000c202004044080000001001001070018820200000020000000100000003
  | 6, 41 => 0xa0040040c0000001000000000020a20800000018004008051500200000000040032040400000028000000700000010003144000000002800000020000001000400400008288080000003000000060040040400000040000000200000004003004000000003801011000000000c00000008008008300000002629884000000001400000018008010000000000004204069020900800c01040018a20a0000001000000010000e1000018a20a000000080000002800000000000000e0030040c00620808010110200000006000000140000001800c010400180208000000040000002800000070000000e00000010000000100085104
  | 6, 42 => 0xa000484000000001000c81010001c20000000014000000100000001000000060000000c0000003000021000000000e00414400000108000000000a40824000030040c00000010000000300192200004344000000002800c1100001822000000000800000008000000600000004812008000000003800851020000000400404400000000400000002000000060000001d0a4210080100101a608240000000018000000180000004000000040000000c00000038010010000000004003144140080080800000020020a20a000000080000000000000050000000e003004100000000800c11020001420000210404000000100000005
  | 6, 43 => 0x2022054c2048000000003000000040000000c0000001c000000400000007a6082400000000000000002800000040000000a0000000e80829008000000100000004004144040000001001001060000000e000000040000001d304120160980400002144080000001540c12010000000e0000000c000000400000002001822054d2008000000001800000040010a200000000080000002801001000000c20200000020000000000000000000000000000000c0080081800000010000000d51100800000000251500200002002020021040400000030000000400000006000000100080080000000020018220400414404000000100000002
  | 6, 44 => 0xe00414404000000380000005609804000000000c00000010008410100180207404148040082883800000020020020ec13008068a8010080000005002002060041441c0042880000c01030000000800000010000000280000007002122060041440000828828010010600212200004004040082880000000010000000d511008000000002800061010000000a0040040c0000003801001030020a2080000000400000018000000300000002000000140000004000000020000000400000010008008080000002000000000000000800000018010810100210202000000080080881001001000000000400000008000000100000008
  | 6, 45 => 0x60041441400000020010110200180200004144058a621000000000800000004000000140080082800000060020a20000000000000000380000003000000080000000c0082880000000020000000c000000100000001800000060000000e000000000080082000c0104000000100030041000000018000000600000010000184040040081800c51050020a20e0000000c0009080800000000000000e0042440000000030000000800182204000000180000001800000060000000800000004000000100105104000000060000000c006088100105100000000060020040c0000001000000030000000a00000018000000380000005
  | 6, 46 => 0x18a2000000000c00000020000a10100000004003144100000004001051010010020200000008006288280000005000000000000000c0007080800c0104000000060000000c0042880800c01030018a208004144100000000800000010019020c0000000c000000180000007000000080000000800000010000000100024200000000140082880104402010018a20a0000001c0000002800000010020a2000041441400000020000000500000004000000140082880800000070000000400414404000108000000002a48804020000000c0000001000000000001c203481048000000000800000050000000a000000000000003d4041201
  | 6, 47 => 0xa60824000000001400200808010410100182202000000200000004000000010020020c00000010000000180041100000142000000001800000030000000700000006000000140000002000000060020a201404148040082880000000000020a2020000000e9a401008000a10100004200000000200080080801051010000000600018404004288080000004001002000000000e884090000000000000000100000001c008088100000004409004020041441800000018000000700000006000000180040080800000030010a2014420480400000030000000300000004000000080062880800000030000000600414410000000300041100
  | 6, 48 => 0x20a20800414410000000100002100002182034830480400000018010010000000002003004100000001801051010020a2080000000c0000001000000020020020e002004000020081800000040000000a000000180000001000000010000001145400800000000300000007002122060000001800000010000000200202204003244000064083800c1100000000060000000a8a8010080000007000000060041441800000010000000400000006004344000000002800c9101001822020000001400000010010510500000010003004140000002000000020000000600430404008088154081201000000040040440a984090080080104
  | 6, 49 => 0x10510000000002000000140000003001051060020a2080000001000000028000000600202204003044080040081800401030000000e0000002000828820000000660980400000000040000002800c0101000000020000001800600800010010500200206000000100082882000000030000000c0000000c00000010000000300190206004244000080083800811000020a20200028400000000280000007
  | 7, 0 => 0x21a2000000000c000000280000003000000040000000c0000004000000020000000200000010000000200000002001902020000000c0000002800000040000000a000000000001080800c410100000006000000080062880000000010001c2020000000c0080080000000020000000c000000000000001800000030008020000000000000000280000005000000000000000800620808000a1010000000c00028400000708080085101000000060000000c0000001800000000000000e00200400000000080000007000000000000000c00800808000000700000004000000180000001800401010000000000324404006088080000002
  | 7, 1 => 0x400414400000000100002100000000040000000c00000018000000000192200003044000000000000000060010a20200000010000000100000004001902000000000400000030000000100000008000000100042080800000040000000a00000014000000380000007000000080000000000000010000a10000000008000000100000001000000030000000400000008000308080080100000000040000000c000000100000002000000080042040400000000000000200000004000000080000000001001010000000200008404000000280000000000000060000000c0000001800000040000000a0000000c000000280000005
  | 7, 2 => 0xc000000200109100000000040000000000000040000000300000008004204040000002000000030000000600000014000000200000002000000000003840000000000000000400000004002104000000002000000040020020200000020000000000000005000000060000000c000508000000001000000060000001400640800000000700000006000000000000002800000030019020200000004000000380000005000000000000000c000000200000001000000000000000c0000002800000010000000600000008000000100000002000000040000000c0000002800000010020020000000010000000100012100
  | 7, 3 => 0xc002044000000001000000000000000400038404000000000000006000000060000001c00000008000000800000004000000140000002800c81000000000000000010008088000006101000000020000002000000018000000200024202000000100000003800811010000000600000018000000200000004000000040000000c0000003800000010000000c0000000c0000001800c9101001822020000000c00000030000000300024200000000140000000800000000020220000000004000108000000000001022020000000400050808008410000000002000000180000001000841010010020200000008000000280000002
  | 7, 4 => 0x4000284000000000000000030000000e000000040000000800061010000000000000008000000380006100000000060000000800000010000610100080202004104040000000800c9101000000040000001000000010000210100000000000000100005080800061010001420200000000000000080000007000042020000001c00400808010510100000008002104000000002800061000000000c000000140000001800000020000000000104404000000000000000000142020000000c0000000000000000000000000000004000000200000002000000060000000c0000000000000020000000200000004000000280109100
  | 7, 5 => 0x60000000000000010000000200200200000000080000002000401000000000000324400004208000000002001822000000000c00000018000210100000008001004040082080800c91010000000c003044040000000000000050001420000000010000000100000001000000080000000800000000000a1010010020000000004008008000000001000000000020040400620808000000500080200000000000000004000c11000000c200000384040000000800000000000000200320400000000000000003000142000000000c0000001000000040000000e002004000000001000811000000001000000014000000180000001
  | 7, 6 => 0x20021440400000028001210000000006000000000000003800021000000000400000008004008080000001000000020002840000010808000000500000006000384040000003000000070010020000000008000000100000007000000080000001000428808000000100024200003104000000000800021000018820200000014000000280000002000000040003840400070800000610000000002000000080007080800000030000000800000014004088080000000000000000000000c000000080000003000000060000001000000000000000400000004003104000005080001051000000000e0000000c00030800000e100
  | 7, 7 => 0xc00000004000000080000005000000060000000c0000002000000020000000c000000100000001000c4100000000080000001000000020010910000000006000000100000003000000070001c200000000080000001800000010000000000000014000000000000004000000080000000c0000000800000010000000c000000100003080000000030010a200000000000000001000000020000000e0000001000800808000a101000000080000001400000008000000800000004000000040000001800000020020a200004004040000000000000030000000e001004000000000000c91000018220000000004000000000000005
  | 7, 8 => 0x6002044000000000800000040000000c00000008004088080000005001082020000001c0005080800000050000000200314404000000100000007000000040000000c000000100000001000000040000000800000008008510000000004000000000064880000000020000000000000000000000180108101000000080000001c0000001800000000000000400000010000000300000003000000020003840000000020000000800000000000000080000002000000030001420000000010000000100000004000042000000001800000000000000000024202000000100000002800000020000000800000000000000380000000
  | 7, 9 => 0x20000001000000020000000300000004000384040060080800000010000000200000014000000180000005000042020000000c000000000000005000000060000001800000038000000200000010000000040000000800000010000000000000004006208000000000000000080000000c006008080000002000000040010440400010808000e1000021820200000008000000100000005000000040000000000000010000000600000008000000080000001000061010018a202000000040000002000000010000000e0000000400000018000000200000006000000140000001801051010000000800000010000000100041101
  | 7, 10 => 0x8000000140000003800000070000000400314400000000200000003000000040000000c000000000105100000000020000000c0084880001051000000000a0001840400000020000000400000006000000140000002001001010000000000000000000000000006100000000040000000c0000001800000040000c2020000000c00000020008110000000004000000140000000000021000000000a0000000c0000000001051010000000200000010000000180000005000142000000001000000018000000100014202000000080000002000061000000000a0000000c0000003000121000010020000104400000000180000003
  | 7, 11 => 0xa00000000000708000000006002002020000002000000010000000300000004000000040082880000000020000000a000000080020080801041010000000000000010000000200006100000000020000000c000000380000003000000080000001c00090808000000600000002000284040000001000c01000010a2020000001000400808000000300000006000000000000002800000020000420000028400000000000000003000000080000000c00070808000000800000002000000080086880000000040020a2000000000800000030000000100000008000000200000000800000020008220000000000000000180000008
  | 7, 12 => 0x6003204040009080800000020000000c0000840400050800000000100000006000000080000001800c01010000000000000000000108080000002000000020000000800000008008510000218202000000000000002000000030010a202000000080000000000000040000000c000000100000000800000010000000a000384000000001800000010000000a000000180007080800000060000000800000008000000100000002000000020000000c000000180000002000000100000000000000010000000400200202000000000000004000000080000000600000004000000200000001000000040000000c000000280000002
  | 7, 13 => 0x6000000100042880000000020000000800000004000000100000005000000020000001000000020000000000000008000000080000000000000020000000a0003840000000010000000100000002000000040000003800000020000000000000008000000180084101000000060000000c00000018000000100000004003144040000001800000000000000c000000180000002000000050000000e0042040400640808000000200000002000000000000001000000070000000600000010000000300000001000000100000001c0003080000000030000000e000000000000004000000000000000200400404000000400000005
  | 7, 14 => 0x6002044040001080000000060000000c0000000c00000000000000200000008003144000000000800c5101000000000000000800000000010d100000000020002840000000030008410000000002000000080000002000000030008220000000000000000000000001000000060000000c00000018000000200000006000000000001080000000030000000a00000000006288000000008000000040000000400000028000000000000000000000200000000800c010100000004000000080000001800121010000000400000004000000100000003000000020000000400000020010c1010010820200000014000000080105100
  | 7, 15 => 0x3080800000040020a2000000001000000020000000600000006000000000000000800000010000000600000010000000200000007000000060040040400000030000000200000002002144000000000800000030000000000000000000308080000000000000040000000c00600800000000500000008003004040007080000000080000420000414400000000080000000000042020000000c000000180000007002182020000000c0000002001011000021a2000000000c0000003800c810000000002000000100000001800000010000000a000000080020880000000060018020000000010002088080000004
  | 7, 16 => 0x210202000000100000001000c0100000142020000000c000000080002100000000060000000400400808000000300000000001004040082080800c91010000000000304404000000200000002000000080000002000000030000000100000002000000080000000000000020000000c00000010006408080006100000142020000000800030808000000700082200004044000040080801051010000000600000004000000180000002000000020000001800628800000000000000000000000100000000000000020000000400000004000000080000002000142020000000c0000001800000000000000a00000020000000280000007
  | 7, 17 => 0x3800000020000000400000000000000380000001
  | 8, 0 => 0x20000000000000000000000000000002000000000000000800000010000000000000000000000080000001
  | _, _ => 0
def widthAt : Nat → Nat
  | 2 => 31
  | 3 => 40
  | 4 => 49
  | 5 => 58
  | 6 => 67
  | 7 => 76
  | 8 => 67
  | 9 => 58
  | _ => 0
def NN : Nat → Nat
  | 2 => 3
  | 3 => 65
  | 4 => 207
  | 5 => 538
  | 6 => 1131
  | 7 => 509
  | 8 => 35
  | 9 => 1
  | _ => 0
def CN : Nat → Nat
  | 3 => 6
  | 4 => 198
  | 5 => 1295
  | 6 => 3177
  | 7 => 1094
  | 8 => 12
  | _ => 0
def facts : List SliceFact := [(Restriction1.dom, Restriction1.roots, Restriction1.goal, 7), (Restriction2.dom, Restriction2.roots, Restriction2.goal, 7), (Restriction5.dom, Restriction5.roots, Restriction5.goal, 6), (Restriction6.dom, Restriction6.roots, Restriction6.goal, 6), (Restriction8.dom, Restriction8.roots, Restriction8.goal, 6), (Restriction11.dom, Restriction11.roots, Restriction11.goal, 6), (Restriction13.dom, Restriction13.roots, Restriction13.goal, 6), (Restriction16.dom, Restriction16.roots, Restriction16.goal, 6), (Restriction19.dom, Restriction19.roots, Restriction19.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 365, 9, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction1.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction2.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction5.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction6.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction8.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction11.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction13.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction16.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction19.lower⟩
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
private theorem z2_0 : ∀ i, 0 ≤ i → i < 3 → dat.check 2 i = true :=
  span_ok (by decide +kernel : span (dat.check 2) 3 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → dat.check 2 i = true := z2_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_24 : ∀ i, 24 ≤ i → i < 36 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 12 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_36 : ∀ i, 36 ≤ i → i < 48 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 12 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_48 : ∀ i, 48 ≤ i → i < 60 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 12 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_60 : ∀ i, 60 ≤ i → i < 65 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 5 60 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 65 → dat.check 3 i = true := (range_split (range_split z3_0 (range_split z3_12 z3_24)) (range_split z3_36 (range_split z3_48 z3_60)))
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
private theorem z4_84 : ∀ i, 84 ≤ i → i < 96 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 84 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 108 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_108 : ∀ i, 108 ≤ i → i < 120 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 108 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_120 : ∀ i, 120 ≤ i → i < 132 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_132 : ∀ i, 132 ≤ i → i < 144 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 132 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_144 : ∀ i, 144 ≤ i → i < 156 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_156 : ∀ i, 156 ≤ i → i < 168 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 156 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_168 : ∀ i, 168 ≤ i → i < 180 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_180 : ∀ i, 180 ≤ i → i < 192 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 180 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_192 : ∀ i, 192 ≤ i → i < 204 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_204 : ∀ i, 204 ≤ i → i < 207 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 3 204 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 207 → dat.check 4 i = true := (range_split (range_split (range_split (range_split z4_0 z4_12) (range_split z4_24 z4_36)) (range_split (range_split z4_48 z4_60) (range_split z4_72 (range_split z4_84 z4_96)))) (range_split (range_split (range_split z4_108 z4_120) (range_split z4_132 z4_144)) (range_split (range_split z4_156 z4_168) (range_split z4_180 (range_split z4_192 z4_204)))))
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
private theorem z5_444 : ∀ i, 444 ≤ i → i < 456 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 444 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_456 : ∀ i, 456 ≤ i → i < 468 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_468 : ∀ i, 468 ≤ i → i < 480 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 468 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_480 : ∀ i, 480 ≤ i → i < 492 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_492 : ∀ i, 492 ≤ i → i < 504 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 492 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_504 : ∀ i, 504 ≤ i → i < 516 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_516 : ∀ i, 516 ≤ i → i < 528 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 516 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_528 : ∀ i, 528 ≤ i → i < 538 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 10 528 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 538 → dat.check 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 z5_12) (range_split z5_24 (range_split z5_36 z5_48))) (range_split (range_split z5_60 (range_split z5_72 z5_84)) (range_split z5_96 (range_split z5_108 z5_120)))) (range_split (range_split (range_split z5_132 z5_144) (range_split z5_156 (range_split z5_168 z5_180))) (range_split (range_split z5_192 (range_split z5_204 z5_216)) (range_split z5_228 (range_split z5_240 z5_252))))) (range_split (range_split (range_split (range_split z5_264 z5_276) (range_split z5_288 (range_split z5_300 z5_312))) (range_split (range_split z5_324 (range_split z5_336 z5_348)) (range_split z5_360 (range_split z5_372 z5_384)))) (range_split (range_split (range_split z5_396 (range_split z5_408 z5_420)) (range_split z5_432 (range_split z5_444 z5_456))) (range_split (range_split z5_468 (range_split z5_480 z5_492)) (range_split z5_504 (range_split z5_516 z5_528))))))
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
private theorem z6_708 : ∀ i, 708 ≤ i → i < 720 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 708 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_720 : ∀ i, 720 ≤ i → i < 732 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_732 : ∀ i, 732 ≤ i → i < 744 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 732 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_744 : ∀ i, 744 ≤ i → i < 756 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_756 : ∀ i, 756 ≤ i → i < 768 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 756 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_768 : ∀ i, 768 ≤ i → i < 780 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_780 : ∀ i, 780 ≤ i → i < 792 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 780 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_792 : ∀ i, 792 ≤ i → i < 804 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_804 : ∀ i, 804 ≤ i → i < 816 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 804 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_816 : ∀ i, 816 ≤ i → i < 828 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_828 : ∀ i, 828 ≤ i → i < 840 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 828 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_840 : ∀ i, 840 ≤ i → i < 852 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_852 : ∀ i, 852 ≤ i → i < 864 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 852 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_864 : ∀ i, 864 ≤ i → i < 876 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_876 : ∀ i, 876 ≤ i → i < 888 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 876 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_888 : ∀ i, 888 ≤ i → i < 900 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_900 : ∀ i, 900 ≤ i → i < 912 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 900 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_912 : ∀ i, 912 ≤ i → i < 924 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_924 : ∀ i, 924 ≤ i → i < 936 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 924 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_936 : ∀ i, 936 ≤ i → i < 948 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_948 : ∀ i, 948 ≤ i → i < 960 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 948 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_960 : ∀ i, 960 ≤ i → i < 972 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_972 : ∀ i, 972 ≤ i → i < 984 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 972 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_984 : ∀ i, 984 ≤ i → i < 996 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_996 : ∀ i, 996 ≤ i → i < 1008 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 996 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1020 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1020 : ∀ i, 1020 ≤ i → i < 1032 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1020 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1032 : ∀ i, 1032 ≤ i → i < 1044 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1032 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1044 : ∀ i, 1044 ≤ i → i < 1056 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1044 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1056 : ∀ i, 1056 ≤ i → i < 1068 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1068 : ∀ i, 1068 ≤ i → i < 1080 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1068 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1080 : ∀ i, 1080 ≤ i → i < 1092 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1080 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1092 : ∀ i, 1092 ≤ i → i < 1104 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1092 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1116 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1116 : ∀ i, 1116 ≤ i → i < 1128 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1116 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1128 : ∀ i, 1128 ≤ i → i < 1131 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 3 1128 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1131 → dat.check 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_12) (range_split z6_24 (range_split z6_36 z6_48))) (range_split (range_split z6_60 (range_split z6_72 z6_84)) (range_split z6_96 (range_split z6_108 z6_120)))) (range_split (range_split (range_split z6_132 (range_split z6_144 z6_156)) (range_split z6_168 (range_split z6_180 z6_192))) (range_split (range_split z6_204 (range_split z6_216 z6_228)) (range_split z6_240 (range_split z6_252 z6_264))))) (range_split (range_split (range_split (range_split z6_276 (range_split z6_288 z6_300)) (range_split z6_312 (range_split z6_324 z6_336))) (range_split (range_split z6_348 (range_split z6_360 z6_372)) (range_split z6_384 (range_split z6_396 z6_408)))) (range_split (range_split (range_split z6_420 (range_split z6_432 z6_444)) (range_split z6_456 (range_split z6_468 z6_480))) (range_split (range_split z6_492 (range_split z6_504 z6_516)) (range_split z6_528 (range_split z6_540 z6_552)))))) (range_split (range_split (range_split (range_split (range_split z6_564 (range_split z6_576 z6_588)) (range_split z6_600 (range_split z6_612 z6_624))) (range_split (range_split z6_636 (range_split z6_648 z6_660)) (range_split z6_672 (range_split z6_684 z6_696)))) (range_split (range_split (range_split z6_708 (range_split z6_720 z6_732)) (range_split z6_744 (range_split z6_756 z6_768))) (range_split (range_split z6_780 (range_split z6_792 z6_804)) (range_split z6_816 (range_split z6_828 z6_840))))) (range_split (range_split (range_split (range_split z6_852 (range_split z6_864 z6_876)) (range_split z6_888 (range_split z6_900 z6_912))) (range_split (range_split z6_924 (range_split z6_936 z6_948)) (range_split z6_960 (range_split z6_972 z6_984)))) (range_split (range_split (range_split z6_996 (range_split z6_1008 z6_1020)) (range_split z6_1032 (range_split z6_1044 z6_1056))) (range_split (range_split z6_1068 (range_split z6_1080 z6_1092)) (range_split z6_1104 (range_split z6_1116 z6_1128)))))))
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
private theorem z7_504 : ∀ i, 504 ≤ i → i < 509 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 5 504 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 509 → dat.check 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_12) (range_split z7_24 (range_split z7_36 z7_48))) (range_split (range_split z7_60 z7_72) (range_split z7_84 (range_split z7_96 z7_108)))) (range_split (range_split (range_split z7_120 z7_132) (range_split z7_144 (range_split z7_156 z7_168))) (range_split (range_split z7_180 (range_split z7_192 z7_204)) (range_split z7_216 (range_split z7_228 z7_240))))) (range_split (range_split (range_split (range_split z7_252 z7_264) (range_split z7_276 (range_split z7_288 z7_300))) (range_split (range_split z7_312 (range_split z7_324 z7_336)) (range_split z7_348 (range_split z7_360 z7_372)))) (range_split (range_split (range_split z7_384 z7_396) (range_split z7_408 (range_split z7_420 z7_432))) (range_split (range_split z7_444 (range_split z7_456 z7_468)) (range_split z7_480 (range_split z7_492 z7_504))))))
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
private theorem z8_24 : ∀ i, 24 ≤ i → i < 35 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 11 24 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 35 → dat.check 8 i = true := (range_split z8_0 (range_split z8_12 z8_24))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 1 0 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → dat.check 9 i = true := z9_0
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, dat.check s i = true := by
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
end Restriction20
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xeaaaaaaae8a8a8a8eaa8aaa8c8888888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(340277174703306882242637262502835978240, 14, 30)]
theorem lower : Lower dom roots goal 11 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction20.lower)
end Top
def target (x : Fin 7 → Bool) : Bool := (311925503030045901455028890988716787848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [1, 10]⟩, ⟨.and, [5, 11]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [15, 0]⟩, ⟨.or, [16, 12]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_114544

theorem PEqualNP.Outside.L_meta_114544 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 311925503030045901455028890988716787848 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 311925503030045901455028890988716787848 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 311925503030045901455028890988716787848 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (311925503030045901455028890988716787848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_114544.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [1, 10]⟩, ⟨.and, [5, 11]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [15, 0]⟩, ⟨.or, [16, 12]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
