import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114543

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
def dom : Nat := 0xff000000ff000000
def goal : Nat := 0xea000000a8000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (25, 27), (25, 29), (25, 57), (26, 27), (28, 29), (30, 31), (30, 62), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62),
  (24, 27), (24, 29), (24, 31), (24, 57), (24, 59), (24, 61), (24, 62), (25, 63), (26, 63), (28, 63), (30, 63), (56, 63),
  (58, 63), (60, 63), (24, 63)]
def dictW : Nat → Nat
  | 0 => 0xaa000000aa000000aa00000000000000a0000000a00000008800000088000000550000005500000033000000330000000f0000000f00000000000000ff000000
  | 1 => 0xee00000000000000ec000000ec000000e0000000e0000000cc000000cc000000cc00000088000000cc00000000000000c8000000c8000000c0000000c0000000
  | 2 => 0xfa000000f0000000fa00000000000000f8000000f8000000f0000000f0000000f0000000a0000000f000000000000000ee000000ee000000ee000000cc000000
  | 3 => 0xff000000f0000000ff000000cc000000ff000000aa000000ff000000a0000000ff00000088000000ff00000000000000fc000000fc000000fa000000fa000000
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
  | 3, 0 => 0xd51c74dd1874e51874d4d874d35874fc9874d51674d51274d55874d61854ed1864d5d874b51874f51474d52244d51874d52074a3d874d65074
  | 4, 0 => 0x1ac51875eea8c3a834c385354628ea0d51834d518722ea8c39575461cca0d50e24d668c3aea8c389754930ebaa30e05d51870aff5461d41aa30e9aa30e35d522c3afb5461d754620ea0a30e04
  | 5, 0 => 0xd51874
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xd98cba09ce41a9bdc823dba2b559b21ab18482d6ac95c96fa6815bd49309a1c88dc485528cd79f1a8668556273350bc162064ded599cc5ef5198bdd250c0d44c4176d2cb3b87ffea1f5f6dca
  | 4, 0 => 0xfeba3324f756bd18e6ea3bd8dd279483dc9e59c2ccbc971cca435a01babd835eb6a4e358b565ea85b34aeedf886eeb1073d4d08f6019edd556cd13ae50c0d44c4ed3c18444786e4b3291c045309015150b1f2189
  | 5, 0 => 0x50c0d44c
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
def dom : Nat := 0xff000000ff000000ff000000ff000000
def goal : Nat := 0xea000000e8000000ea000000a8000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(338953139004072225094913792896307036160, 30, 94)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction1
namespace Restriction2
def dom : Nat := 0xffff000000000000
def goal : Nat := 0xeaa8000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def moves : List (Nat × Nat) := [(0xff000000ff000000ff000000ff00, 8), (0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction0.lower
end Restriction2
namespace Restriction3
def dom : Nat := 0xffff000000000000ffff000000000000
def goal : Nat := 0xeaaa000000000000eaa8000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(340277174624079928635746076935438991360, 49, 113)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction2.lower)
end Restriction3
namespace Restriction4
def dom : Nat := 0xffff0000ffff0000
def goal : Nat := 0xeaa80000a8a80000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(18374686483949813760, 49, 57)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction4
namespace Restriction5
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
end Restriction5
namespace Restriction6
def dom : Nat := 0xff00000000000000ff000000
def goal : Nat := 0xe800000000000000a8000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(78918677504442992524819169280, 30, 94)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction5.lower)
end Restriction6
namespace Restriction7
def dom : Nat := 0xff00ff0000000000ff00ff00
def goal : Nat := 0xe800a80000000000a800a800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(78918677504442992529097359360, 78, 94)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction6.lower)
end Restriction7
namespace Restriction8
def dom : Nat := 0xffff000000000000ffff0000
def goal : Nat := 0xe8a8000000000000a8a80000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xff000000ff000000ff000000ff00, 8)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction7.lower
end Restriction8
namespace Restriction9
def dom : Nat := 0xff000000ff0000000000000000000000
def goal : Nat := 0xea000000e80000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(338953138925153547590470800371487866880, 89, 121)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction5.lower)
end Restriction9
namespace Restriction10
def dom : Nat := 0xff00ff00ff00ff000000000000000000
def goal : Nat := 0xea00aa00e800a8000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(338953139004072225094913792896307036160, 78, 94)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction9.lower)
end Restriction10
namespace Restriction11
def dom : Nat := 0xffff0000ffff00000000000000000000
def goal : Nat := 0xeaaa0000e8a800000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xff000000ff000000ff000000ff00, 8)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction10.lower
end Restriction11
namespace Restriction12
def dom : Nat := 0xffff0000ffff0000ffff0000ffff0000
def goal : Nat := 0xeaaa0000e8a80000eaa80000a8a80000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (17, 19), (17, 21), (18, 19), (20, 21), (22, 23), (25, 27), (25, 29), (25, 57), (26, 27), (28, 29), (30, 31), (30, 62),
  (30, 94), (49, 51), (49, 53), (49, 57), (49, 113), (50, 51), (52, 53), (54, 55), (54, 62), (56, 57), (58, 59), (58, 62),
  (60, 61), (60, 62), (81, 83), (81, 85), (81, 113), (82, 83), (84, 85), (86, 87), (86, 94), (89, 91), (89, 93), (89, 121),
  (90, 91), (90, 94), (92, 93), (92, 94), (112, 113), (114, 115), (116, 117), (118, 119), (118, 126), (120, 121), (122, 123), (122, 126),
  (124, 125), (124, 126), (16, 19), (16, 21), (16, 23), (16, 27), (16, 29), (16, 31), (16, 51), (16, 53), (16, 55), (16, 57),
  (16, 59), (16, 61), (16, 62), (16, 83), (16, 85), (16, 87), (16, 91), (16, 93), (16, 94), (16, 113), (16, 115), (16, 117),
  (16, 119), (16, 121), (16, 123), (16, 125), (16, 126), (17, 127), (18, 127), (20, 127), (22, 127), (25, 127), (26, 127), (28, 127),
  (30, 127), (49, 127), (50, 127), (52, 127), (54, 127), (56, 127), (58, 127), (60, 127), (81, 127), (82, 127), (84, 127), (86, 127),
  (89, 127), (90, 127), (92, 127), (112, 127), (114, 127), (116, 127), (118, 127), (120, 127), (122, 127), (124, 127), (16, 127)]
def dictW : Nat → Nat
  | 0 => 0x101000001010000010100000101000000ff000000ff000055ff000055ff000000ff000000ff00000fff00000fff000000ff000000ff000000ff000000ff0000005500005555000000550000555500000033000033330000003300003333000000000000ffff000000000000ffff00000000000000000000ffff0000ffff0000
  | 1 => 0x50000000500000005000000050000000404000004040000040400000404000003ff000003ff000003ff000003ff00000333000003330000033300000333000003030000333300000303000033330000030300000303000003030000030300000300000003000000030000000300000002020000020200000202000002020000
  | 2 => 0xc0000000c0000000c0000000c0000000a0a00000a0a00000a0a00000a0a00000a0000000a0000000a0000000a000000080800000808000008080000080800000707000007070000070700000707000005050000555500000505000055550000050500000f0f0000050500000f0f000005050000050500000505000005050000
  | 3 => 0x111100001111000011110000111100000fff00000fff00000fff00000fff00000f0f00000f0f00005f5f00005f5f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000c0c00000c0c00000f0000000f0000000f0000000f0000000e0e00000e0e00000e0e00000e0e00000c0c00000c0c00000c0c00000c0c0000
  | 4 => 0x22aa000022aa000022aa000022aa0000222200002222000022220000222200001f1f00001f1f00001f1f00001f1f0000151500001515000015150000151500001313000013130000131300001313000011ff000011ff000011ff000011ff00001155000011550000115500001155000011330000113300001133000011330000
  | 5 => 0x333300003333000033330000333300003333000033330000222200002222000033330000000000003333000000000000330000003300000033000000330000003232000032320000323200003232000030f0000030f0000030f0000030f00000303000003030000030300000303000002a2a00002a2a00002a2a00002a2a0000
  | 6 => 0x404000004040000040400000404000003fff00003fff00003fff00003fff00003f3f00003f3f00003f3f00003f3f00003f0000003f0000003f0000003f0000003c3c00003c3c00003c3c00003c3c00003737000037370000373700003737000033ff000033ff000033ff000033ff000033330000333300003f3f00003f3f0000
  | 7 => 0x550000005500000055000000550000005454000054540000545400005454000050f0000050f0000050f0000050f0000050500000505000005050000050500000500000005000000050000000500000004ccc00004ccc00004ccc00004ccc00004c4c00004c4c00004c4c00004c4c000044440000444400004444000044440000
  | 8 => 0x5700000057000000570000005700000055ff000055ff000055ff000055ff000055ff000055ff000000000000000000005555000055550000777700007777000055550000555500005555000055550000555500005555000050500000505000005555000000000000555500000000000055000000550000005f0000005f000000
  | 9 => 0x7700000077000000770000007700000070700000707000007070000070700000666600006666000066660000666600005f5f00005f5f00005f5f00005f5f00005f5f00005f5f000000000000000000005f5f0000000000005f5f0000000000005f0000005f0000005f0000005f00000057570000575700005757000057570000
  | 10 => 0x80800000808000008080000080800000800000008000000080000000800000007f7f00007f7f00007f7f00007f7f00007f0000007f0000007f0000007f00000077ff000077ff000077ff000077ff0000777700007777000077770000777700007777000077770000000000000000000077770000000000007777000000000000
  | 11 => 0xa0a00000a0a000008080000080800000a0a0000000000000a0a0000000000000a0000000a0000000a0000000a00000008f8f00008f8f00008f8f00008f8f00008c8c00008c8c00008c8c00008c8c0000888800008888000088880000888800008888000000000000888800000000000088000000880000008800000088000000
  | 12 => 0xa8a80000a8a80000a8a80000a8a80000a8a80000a0a00000a8a80000a0a00000a8880000a8880000a8880000a8880000a8000000a8000000a8000000a8000000a5a50000a5a50000a5a50000a5a50000a2a20000a2a20000a2a20000a2a20000a0ff0000a0ff0000a0ff0000a0ff0000a0a00000a0a00000a0a00000a0a00000
  | 13 => 0xaaaa0000a8a80000aaaa0000a8a80000aaaa0000a0a00000aaaa0000a0a00000aaaa000000000000aaaa000000000000aaa00000a0a00000aaa00000a0a00000aa88000088880000aa88000088880000aa000000aa000000aa000000aa000000aa000000aa000000a0000000a0000000aa00000000000000aa00000000000000
  | 14 => 0xbaba0000baba0000baba0000baba0000b3b30000b3b30000b3b30000b3b30000afaf0000afaf0000afaf0000afaf0000afaf00000f0f0000afaf00000f0f0000abab0000abab0000abab0000abab0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000a0a00000a0a00000aaaa0000aaaa00008888000088880000
  | 15 => 0xc0c0000000000000c0c0000000000000c0000000c0000000c0000000c0000000bfbf0000bfbf0000bfbf0000bfbf0000bbff0000bbff0000bbff0000bbff0000bbbb0000bbbb0000bbbb0000bbbb0000bbaa0000bbaa0000bbaa0000bbaa0000bb330000bb330000bb330000bb330000bb000000bb000000bb000000bb000000
  | 16 => 0xc8c80000c0c00000c8c80000c0c00000c8c00000c8c00000c8c00000c8c00000c8880000c8880000c8880000c8880000c8000000c8000000c8000000c8000000c3c30000c3c30000c3c30000c3c30000c3000000c3000000c3000000c3000000c0c00000c0c00000c0c00000c0c00000c0c00000c0c000008080000080800000
  | 17 => 0xcccc0000cccc00008888000088880000cccc000000000000cccc000000000000ccc80000c8c80000ccc80000c8c80000cc880000cc880000c8880000c8880000cc88000088880000cc88000088880000cc000000cc000000cc000000cc000000cc000000cc000000c0000000c0000000c8c80000c8c80000c8c80000c8c80000
  | 18 => 0xcf0f0000cf0f0000cf0f0000cf0f0000cf000000cf000000cf000000cf000000ce000000ce000000ce000000ce000000cdcd0000cdcd0000cdcd0000cdcd0000cdcc0000cdcc0000cdcc0000cdcc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000c8c80000c8c80000cccc0000cccc0000c0c00000c0c00000
  | 19 => 0xdd000000dd000000dd000000dd000000d5d50000d5d50000d5d50000d5d50000d0d00000d0d00000d0d00000d0d00000cfff0000cfff0000cfff0000cfff0000cfcf0000cfcf0000cfcf0000cfcf0000cfcf0000cfcf00000000000000000000cfcf00000f0f0000cfcf00000f0f0000cfcf000000000000cfcf000000000000
  | 20 => 0xe0e0000000000000e0e0000000000000e0a00000e0a00000e0a00000e0a00000e0000000e0000000e0000000e0000000dfdf0000dfdf0000dfdf0000dfdf0000ddff0000ddff0000ddff0000ddff0000dddd0000dddd0000dddd0000dddd0000ddcc0000ddcc0000ddcc0000ddcc0000dd550000dd550000dd550000dd550000
  | 21 => 0xeaaa0000eaaa0000eaaa0000eaaa0000ea000000ea000000ea000000ea000000ea000000c0000000ea000000c0000000e8e80000e8e80000e8e80000e8e80000e8a80000e8a80000e8a80000e8a80000e0e00000e0e00000e0e00000e0e00000e0e00000c0c00000e0e00000c0c00000e0e00000a0a00000e0e00000a0a00000
  | 22 => 0xecec0000a0a00000ecec0000a0a00000eccc0000eccc0000eccc0000eccc0000ec000000ec000000ec000000ec000000eaea0000eaea0000eaea0000eaea0000eaea0000eaea00000000000000000000eaea0000c0c00000eaea0000c0c00000eaea000000000000eaea000000000000eac00000eac00000eac00000eac00000
  | 23 => 0xeeaa000000000000eeaa000000000000ee880000ee880000ee880000ee880000ee000000ee000000ee000000ee000000ee000000ee000000ea000000ea000000ee000000ee0000000000000000000000ee000000cc000000ee000000cc000000ecec0000ecec0000ecec0000ecec0000ecec0000cccc0000ecec0000cccc0000
  | 24 => 0xeeee000000000000eeee000000000000eeec0000ecec0000eeec0000ecec0000eecc0000eecc0000eecc0000eecc0000eecc0000aa000000eecc0000aa000000eeaa0000eeaa0000eeaa0000eeaa0000eeaa0000eeaa0000ee00000000000000eeaa0000eeaa00000000000000000000eeaa0000cc000000eeaa0000cc000000
  | 25 => 0xf0000000f0000000a0000000a0000000f000000000000000f000000000000000ef000000ef000000ef000000ef000000eeee0000eeee0000eeee0000eeee0000eeee0000eeee0000e0e0000000000000eeee0000eeee00000000000000000000eeee0000cccc0000eeee0000cccc0000eeee000088880000eeee000088880000
  | 26 => 0xf1f10000f1f10000f1f10000f1f10000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000e0e00000e0e00000f0f00000f0f00000c0c00000c0c00000f0f00000f0f00000a0a00000a0a00000f0f0000000000000f0f0000000000000f0c00000c0c00000f0c00000c0c00000f0000000f0000000f0000000f0000000
  | 27 => 0xf4f40000f4f40000f4f40000f4f40000f3f30000f3f30000f3f30000f3f30000f3f30000f3f300000000000000000000f3f3000000000000f3f3000000000000f3f00000f3f00000f3f00000f3f00000f3000000f3000000f3000000f3000000f2f20000f2f20000f2f20000f2f20000f1f50000f1f50000f1f50000f1f50000
  | 28 => 0xf8f80000f8f80000f8f80000f8f80000f8f80000f0f00000f8f80000f0f00000f8f8000000000000f8f8000000000000f8f00000f8f00000f8f00000f8f00000f8880000f8880000f8880000f8880000f7000000f7000000f7000000f7000000f5f50000f5f50000f5f50000f5f50000f5f5000055550000f5f5000055550000
  | 29 => 0xfaaa0000faaa0000faaa0000faaa0000faaa0000faaa00000000000000000000faaa000000000000faaa000000000000faa00000faa00000faa00000faa00000fa000000fa000000fa000000fa000000fa000000f0000000fa000000f0000000fa000000aa000000fa000000aa000000fa00000000000000fa00000000000000
  | 30 => 0xfafa0000fafa00000000000000000000fafa0000f0f00000fafa0000f0f00000fafa0000f0f000000000000000000000fafa0000aaaa0000fafa0000aaaa0000fafa0000a0a00000fafa0000a0a00000fafa000000000000fafa000000000000faf00000faf00000faf00000faf00000faf00000f0f00000faf00000f0f00000
  | 31 => 0xfc000000cc000000fc000000cc000000fbfb0000fbfb0000fbfb0000fbfb0000fafa0000fafa0000fafa0000fafa0000fafa0000fafa0000fa00000000000000fafa0000fafa0000f8f80000f8f80000fafa0000fafa0000eaea0000eaea0000fafa0000fafa0000c8c80000c8c80000fafa0000fafa0000a0a00000a0a00000
  | 32 => 0xfcfc0000fcfc0000a8a80000a8a80000fcfc0000f0f00000fcfc0000f0f00000fcfc0000cccc0000fcfc0000cccc0000fcfc000000000000fcfc000000000000fcf00000fcf00000fcf00000fcf00000fcf00000cc000000fcf00000cc000000fccc0000fccc0000fccc0000fccc0000fc000000fc000000fc000000fc000000
  | 33 => 0xfecc0000fecc0000fecc0000fecc0000feaa0000feaa0000feaa0000feaa0000fe000000fe000000fe000000fe000000fe000000fc000000fe000000fc000000fe000000ee000000fe000000ee000000fdfd0000fdfd0000fdfd0000fdfd0000fcfc0000fcfc0000fcfc0000fcfc0000fcfc0000fcfc0000ecec0000ecec0000
  | 34 => 0xfefe0000fefe0000fefe0000fefe0000fefe0000fefe00000000000000000000fefe0000fcfc0000fefe0000fcfc0000fefe0000eeee0000fefe0000eeee0000fefe000000000000fefe000000000000fefc0000fefc0000fefc0000fefc0000fef00000fef00000fef00000fef00000feee0000feee0000feee0000feee0000
  | 35 => 0xff0c0000ff0c0000ff0c0000ff0c0000ff050000ff050000ff050000ff050000ff000000ff000000ff000000ff000000ff000000ff000000fa000000fa000000ff000000ff000000ee000000ee000000ff000000ff000000cc000000cc000000ff000000ff000000aa000000aa000000ff00000000000000ff00000000000000
  | 36 => 0xffa00000ffa00000ffa00000ffa00000ff880000ff880000ff880000ff880000ff88000088880000ff88000088880000ff800000ff800000ff800000ff800000ff55000055550000ff55000055550000ff300000ff300000ff300000ff300000ff110000ff110000ff110000ff110000ff0f00000f0f0000ff0f00000f0f0000
  | 37 => 0xffcc0000ffcc0000eecc0000eecc0000ffcc0000cccc0000ffcc0000cccc0000ffc00000c0c00000ffc00000c0c00000ffaa0000ffaa0000ffa00000ffa00000ffaa0000ffaa0000faaa0000faaa0000ffaa0000ffaa0000eeaa0000eeaa0000ffaa0000aaaa0000ffaa0000aaaa0000ffa80000ffa80000ffa80000ffa80000
  | 38 => 0xffff000000000000fafa000000000000ffff000000000000fa00000000000000ffff000000000000eeee000000000000ffff000000000000ee00000000000000fffc0000fcfc0000fffc0000fcfc0000fffa0000fafa0000fffa0000fafa0000fff00000fff00000fcf00000fcf00000fff00000f0f00000fff00000f0f00000
  | 39 => 0xffff0000a0a00000ffff0000a0a00000ffff000088880000ffff000088880000ffff000088000000ffff000088000000ffff000080800000ffff000080800000ffff000030300000ffff000030300000ffff00000c0c0000ffff00000c0c0000ffff000005050000ffff000005050000ffff000000000000ffff000000000000
  | 40 => 0xffff0000ffff00000f0000000f000000ffff0000ffff00000c0c00000c0c0000ffff0000ffff00000505000005050000ffff0000ffff00000000000000000000ffff0000fcfc0000ffff0000fcfc0000ffff0000f0f00000ffff0000f0f00000ffff0000f0f00000ffff0000a0a00000ffff0000a8a80000ffff0000a8a80000
  | 41 => 0xffff0000ffff00008888000088880000ffff0000ffff00008800000088000000ffff0000ffff00008080000080800000ffff0000ffff00005555000055550000ffff0000ffff00005555000000000000ffff0000ffff00003333000033330000ffff0000ffff00003030000030300000ffff0000ffff00001111000011110000
  | 42 => 0xffff0000ffff0000c0c0000000000000ffff0000ffff0000aaaa0000aaaa0000ffff0000ffff0000aa000000aa000000ffff0000ffff0000aa00000000000000ffff0000ffff0000a8a80000a8a80000ffff0000ffff0000a0a00000a0a00000ffff0000ffff0000a0a0000000000000ffff0000ffff0000a0000000a0000000
  | 43 => 0xffff0000ffff0000eeee0000eeee0000ffff0000ffff0000ee000000ee000000ffff0000ffff0000e0e00000e0e00000ffff0000ffff0000cccc0000cccc0000ffff0000ffff0000cccc000000000000ffff0000ffff0000cc000000cc000000ffff0000ffff0000c8c8000000000000ffff0000ffff0000c0c00000c0c00000
  | 44 => 0xffff0000ffff0000fcfc000000000000ffff0000ffff0000fafa0000fafa0000ffff0000ffff0000fa00000000000000ffff0000ffff0000f8f80000f8f80000ffff0000ffff0000f8f8000000000000ffff0000ffff0000f0f00000f0f00000ffff0000ffff0000f0f0000000000000ffff0000ffff0000f000000000000000
  | 45 => 0xffff0000ffff0000ff00000000000000ffff0000ffff0000fcfc0000fcfc0000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x8fdc3bbbffffff83fe3c03c3e390b542aafffffff0173970178bae03f80ffffffffe007ffe000fffc000ffffffffffc000003ffffff
  | 1 => 0x91004003ffffff84200004000011e3fff7fffffff07c07fffffc7e3c7bf3fffffffe0f80fe7ff0ffc78f1e1fffffffc1f01fc1fe01f
  | 2 => 0x91aa4557ffffff8439cb843c5d72244888fffffff084387087838c40810100000000100700100070001102220000000000e1c01e0e3
  | 3 => 0x3040c0800000001c06001c0020044891110000000308c0830804127cf9f1fffffffe1f87fe1ff07fca952a2bffffffc250e5c25e0eb
  | 4 => 0xb366cccfffffff9c67c79c7c3cf67b99777ffffff38fc783887c72cd9b233ffffffe719f1e7100f3d9a26445ffffffce33020e20104
  | 5 => 0x20408080000000180600180020000440888000000000387007838c00800100000000000700000070000000000000000000000000000
  | 6 => 0x336688880000001c67c7984020860c18180000000380f803800780899a3330000000611f1e61f0f3912244440000000c23020c20104
  | 7 => 0xd5895113ffffffe4b80864804117efdf9ffffffff3fcfff3ff87fecd9ffffffffffe719f1fffffffd9b36667ffffffce33e3ce3e1e7
  | 8 => 0xd5ab5557ffffffe4b9cbe4bc5d7bf3efa7fffffffcff07fcff887f7e75e4efffffff9fe0f19f010e6ac5aa8bfffffff25c05f25e20b
  | 9 => 0x2204440000000001c3803c1c600440888000000000387007838fdfbf777ffffffff3ff3ff3f1f7fbe6eccdfffffffe7f063e6030c
  | 10 => 0x44ab15540000006099cbe0bc5d699326260000000c73070c70086112244440000001826021820104001102220000000000e1c01e0e3
  | 11 => 0xd5ab5557ffffffe4b9cbe4bc5d6ab540888000000c97397007838d5405500000000192800192f0002850a0a0000000320ce032002e0
  | 12 => 0x66cd999800000078de0c78c0619efdfbbbffffffff9ff9ff9f8fbf7efdf5ffffffff9fe7ff9ff17fead5eeeffffffff25ce5fe7e3ef
  | 13 => 0x81022200000000300300303821fffffbfffffffffffffffff8fffdfbf777ffffffff3ff3ff3f1f7b870e0e00000003e0fe03e003e0
  | 14 => 0x408103000000006018006003c0054a95550000000368c683687450a952aaa00000006d18d06d0e8a152a55540000000da31a0da1d14
  | 15 => 0x70c1c3800000007c1e007c03e00ddbb7770000000f7bc78f787c713264ccc00000018e60e18e0f0c264c999800000031cc1c31c1e18
  | 16 => 0xffddfbbbfffffffffe3c7fc3e38ffba6660000000fffc78c707861fc07e000000001ff8001ff00003860e1e00000003e0f003e01fe0
  | 17 => 0x70e1c3c00000007c1fc07c03fc1ffbfff7ffffffffffc7fffffc7dff780000000001fff8fe0000007feeffffffffffffff1e3ffffff
  | 18 => 0x7ffe00000000007fffff8000000fe03f800000000ffc000fff8001c3870f00000001f07f01f00ff07ffffffffffffffffffffffffff
  | 19 => 0x70e1c3c00000007c1fc07c03fc099326660000000c73070c707860a9dabbb00000006d1fde6dfefbfffffffffffffffffffffffffff
  | 20 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffdfff80000000001fffffe0000003f80fe000000003ff0003ffe000
  | 21 => 0x3ffffffffffffffffffffffffffb870e1e00000003e0fe03e01fe0
  | 22 => 0x22448888000000184604184020800000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 23 => 0x59b36667ffffffce33e3ce3e1e7
  | 24 => 0xb344c88bffffff9c66041c4020800440888000000000387007838e3c78f0fffffffe0f80fe0ff00f800000000000000000000000000
  | 25 => 0x0
  | 26 => 0x400080000000000380000038000800000000000000700000000000000000000000000000000000
  | 27 => 0x400000000000000003c0000000080000000000000000780000000100000000000000000f000000000000000000000000000000
  | 28 => 0x91224447ffffff8421c3843c1c600440888000000000387007838c0088000000000000070e000000001100000000000000e1c000000
  | 29 => 0x44ab15540000006099cbe0bc5d7ab56aaafffffffc97397c978baecd9b333ffffffe719f1e71f0f3d9b36667ffffffce33e3ce3e1e7
  | 30 => 0xd5ab5557ffffffe4b9cbe4bc5d6a1468a88000000c83387c878b8f56ad555fffffff92e72f92f175a850a0a0000000320ce032002e0
  | 31 => 0x80020000000000300000300000000004000000000000000007003dfbf777ffffffff3ff3ff3f1f7efdfbebffffffff3fcfff3fe2ff
  | 32 => 0x99326667ffffff8721f3873f9e6204084800000000803800807380204088800000000c00c00c0e08040800000000000180180000000
  | 33 => 0x8102220000000030030030382010204440000000060060060704000000800000000000000000e00000001000000000000000001c00
  | 34 => 0x20008000000000180000180000040810500000000300c00300740081000800000000601800000e00040811100000000180180181c10
  | 35 => 0x2a5400000000001b46340000000540150000000003680003680000a04288800000006c00c06c0e08102001000000000c03000001c00
  | 36 => 0x3a54eaa80000001f46341f43a2854a95550000000368c683687450a95088800000006d18d00c0e08152a11100000000da31a0181c10
  | 37 => 0xb366cecfffffff9c67c79c7fbce60c18580000000380f80380778081820b00000000601f00600ef05daa7555ffffffcfb31a0fa1d14
  | 38 => 0xbb76eeefffffff9f67f79f7fbee76ec00000000003ecfef0000002ed9bb33ffffffe7d9f1e7df0f39d8076000000000fb0000fbe000
  | 39 => 0x70c1c3800000007c1e007c03e01ffbbf777fffffffffc78ff87c713264ccc00000018e60e18e0f0c5fbf7f7fffffffcff3ffcfffdff
  | 40 => 0xffdfffbffffffffffe3fffffe3fffbbf777fffffffffc78ff87c71eb57aea0000001fd78d1fd0f8a7feefdddffffffffff1e3fe1f1c
  | 41 => 0x8002000000000030000030000000000400000000000000000700000000800000000000000000e007ffffffffffffffffffffffffff
  | 42 => 0x2000000000000000003800102044400000000600600607040204088800000000c00c00c0e08040010000000000180000180000
  | 43 => 0x2206440000000001c3803f9c600400480000000000380000738000000800000000000000000e00040811100000000180180181c10
  | 44 => 0x83200000000000301f3800000010204c40000000060060067f040200090000000000c00000cf000041811300000000180f80181cf0
  | 45 => 0x2a00a8000000001b40001b4000054a95550000000368c68368745081020a00000000601800600e80041913320000000180f9c19fcf3
  | 46 => 0x206000000000001807c0000000040810500000000300c003007400a952aaa00000006d18d06d0e8a152a55540000000da31a0da1d14
  | 47 => 0x20008400000000180000183c00040c10580000000300f80300778081820b00000000601f00600ef0103001200000000c03e00001ce0
  | 48 => 0x206286c40000001807c3983fbc640c50000000000300f87300000081880000000000601f0e000000102043400000000c03000c1fd00
  | 49 => 0x2a00ac000000001b40001b7c00054a95550000000368c683687450a9d2aba00000006d1fd06d0efa151054200000000da0e00da00e0
  | 50 => 0x2a7620000000001b47f7830000054ec0000000000368fef0000000a952baa00000006d18d06dfe8a150056000000000da0000dbe000
  | 51 => 0x40800000000000601800000000080020000000000c00000c000000c1830b00000000701f00700ef0153b57760000000da3fbcdbfdf7
  | 52 => 0x4c980000000000639838000000098026000000000c70000c700001204488800000018c00c18c0e0820408180000000300c003001e00
  | 53 => 0xdd997333ffffffe7b8386783c3099326660000000c73070c707861326088800000018e60e00c0e08264c111000000031cc1c0181c10
  | 54 => 0x5cb973700000006799f86783df0a1428680000000c83380c807b8132ecddd00000018e67ef8eff7defcebd9dfffffff3fc1e33e1e1c
  | 55 => 0x6eddbbb80000007bde3c7bc3e39bb76eeefffffffcf73f7cf7fbed76e800000000019ee7ee0000002e80ba0000000033d00033de000
  | 56 => 0x408103000000006018006003c00e1c38780000000f83f80f807f83ff77eeeffffffffff8f1ff0f8e7feefdddffffffffff1e3fe1f1c
  | 57 => 0x4c9933300000006398386383c3099326660000000c73070c7078613004c0000000018e00018e0000264c999800000031cc1c31c1e18
  | 58 => 0x40a103400000006019c06003dc081020600000000c03000c00780100840100000001800701800070200080000000003000003000000
  | 59 => 0x40a307440000006019c3e03fdc681440000000000c0338700000010004100000000180000180f000205081a0000000300ce03001ee0
  | 60 => 0x4c01340000000063800063bc00098026800000000c70000c77800132e4cdc00000018e67e18e0f7c264c999800000031cc1c31c1e18
  | 61 => 0x4cba00000000006399fb800000099326e60000000c73070c77f861326000000000018e60e000000026119a2200000031c0e1f1de0e3
  | 62 => 0x4cbb33300000006399fbe383c3099744cc8000000c733f7067f3cd32e888800000018e67ee0c0e08265d000000000031ccfdc000000
  | 63 => 0x604182800000007806007803a01bb76eeefffffffcf73f7cf7fbed32ecddd00000018e67ef8eff7da65d800000000031ccfdf000000
  | 64 => 0x6cd9b3b00000007b9e387b83e30d8836500000000f70c00f707401ab56aea0000001ed78d1ed0f8a3060c1c00000003c0f003c01f00
  | 65 => 0x6edc00000000007bde3c0000000dd337660000000f7b070f787861b956eaa0000001ef18d1ef0e8a3700dc000000003de0003de0000
  | 66 => 0x606182c00000007807c07803bc1ffbbf777fffffffffc78ff87c71bb76eee0000001ef78f1ef0f8e376e55540000003def1e0da1d14
  | 67 => 0x6af5abe80000007b5ff47b43fe8c1c70f88000000f03f87f07ff8d83860f00000001e07f01e00ff03060c1c00000003c0f003c01f00
  | 68 => 0x6e01bc000000007bc0007bfc000ddfb77f0000000f7bff8f787ff1b3e6cfc0000001ee7fe1ee0ffc357bd7f60000003daffbfdbfff7
  | 69 => 0x6effbffc0000007bdffffbffffeddfc0000000000f7bfff0000001bb76fee0000001ef78f1efff8e373bdf760000003de3fbfdffdf7
  | 70 => 0x70e082c00000007c1fc01803bc0e1c10500000000f83f803007401c3800100000001f07f000000703800e0000000003e00003e00000
  | 71 => 0x72e5cbc80000007c5fc47c43fc9e7cb9797fffffff8ff88f887f91c3870f00000001f07f01f00ff0387081a00000003e0fe03001ee0
  | 72 => 0xffddfbbbfffffffffe3c7fc3e38e9d3a7a0000000f93f90f907fa3d7a74f4ffffffff2ff21f20ff479b3e667fffffffe33e3fe3e1e7
  | 73 => 0x70e1c3c00000007c1fc07c03fc0e1c38780000000f83f80f807f81c0070000000001f00001f000003870e1e00000003e0fe03e01fe0
  | 74 => 0x70e307440000007c1fc3e03fdc6e1c50d88000000f83f87307f78dc08f1110000001f0070ff0f071b870e1e00000003e0fe03e01fe0
  | 75 => 0x7af4aae80000007f5ff41b43be8f4abd550000000fe8c68fe87451e0478880000001fc00c1fc0e083871e1e00000003e0fe1fe01fe0
  | 76 => 0x7eddfbb80000007fde3c7fc3e38f977eee8000000ff33f7ff7fbedf3e6cec0000001fe7fe1ee0f8c3e4cf9980000003fcc1c3fc1e18
  | 77 => 0x7f0134000000007fe00063bc000fe020000000000ffc000c000001fc02b000000001ff80006df0003f8040000000003ff0000c00000
  | 78 => 0x7f89fd100000007ff8087ffc410fe8bf910000000ffcc08fff8413fd17f22fffffffff9811fff0823f80fe000000003ff0003ffe000
  | 79 => 0x7f01fc000000007fe0007ffc000fe03f800000000ffc000fff8001fc07f000000001ff8001fff0003f80fe000000003ff0003ffe000
  | 80 => 0x7fddffb80000007ffe3c7fffe38ff33fe60000000fff070ffff861fe67f000000001ffe0e1fff0003f80fe000000003ff0003ffe000
  | 81 => 0x7ffec0c00000007fffff9c003c0fffd1110000000ffffff3080413fffb222ffffffffffffe7100823fff00000000003fffffc000000
  | 82 => 0x7ffff8000000007fffffffc0001fffeaaafffffffffffffc978badfffc4440000001ffffff8201047fffa889fffffffffffff240208
  | 83 => 0x7ffe00000000007fffff8000000fffc0000000000ffffff0000001fff80000000001fffffe0000007ffffdddffffffffffffffe1f1c
  | 84 => 0x7ffe00000000007fffff8000000fffc0000000000ffffff0000001fff80000000001fffffe0000003fff00000000003fffffc000000
  | 85 => 0x7ffe20000000007fffff8300000fffc0888000000ffffff007838dfff80100000001fffffe0000703fff00000000003fffffc000000
  | 86 => 0x7ffea8000000007fffff9b40000fffd0500000000ffffff3007401fff88000000001fffffe0c00003fff11100000003fffffc181c10
  | 87 => 0x7ffeaeec0000007fffff9b7fbeefffd0580000000ffffff3007781fff88880000001fffffe0c0e083fff55540000003fffffcda1d14
  | 88 => 0x7fff30000000007fffffe380000fffe6660000000ffffffc707861fffcc000000001ffffff8e00003fff80000000003ffffff000000
  | 89 => 0x7fffb8000000007ffffffbc0000fffe6ee8000000ffffffc77fbedfffc0000000001ffffff8000003fff99980000003ffffff1c1e18
  | 90 => 0x1ffff0000000001fffffff000003fffdddc0000003ffffffde1f1c
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x200000014200002000000000002a40920151160150928000000000fc07e007bf6000bbf800000000007ffc000003feefff
  | 1 => 0x78f1c703c03fa7da07c00000000f1cf9e07807e37f0df800000001e3871c0f00fc0f601f
  | 2 => 0x45210904298b043059400000000880200084204086020000000001000400100400104040000000002200800210810218080
  | 3 => 0x1f1c78e17847e17f04f800000002a10a0825085825c08a
  | 4 => 0x440100042102043010000000000040000002840000400000000000024012000912000092800000000000000000000000000
  | 5 => 0x80820408024008002400000000199264918c68d18e869400000003020c10300d003040d0000000004449124421224422125
  | 6 => 0xcc92248c6346886424a00000001810608180680182068000000003324c92318d1a31d0d2800000004449124421224422125
  | 7 => 0x1f9e7cf1bc6bf1bf86fc00000003326c92318d1b79d4d2800000006649924631a3463a1a5
  | 8 => 0x44010004210204301000000000078e1c703c03f03d807c00000000000000000000000000000000000a1020805005805400a
  | 9 => 0x17d75eba5e99fa5fc5be00000002aa4a924953164970b2800000003324c92318d1a31d0d2800000000000000000000000000
  | 10 => 0x155254924a98b24b85940000000262c99643113243109680000000444912482222482212500000000eedbb6d675e7d67e3ef
  | 11 => 0x155254924a98b24b859400000002aa4a924953164970b280000000550150092840892e04000000000a082841204c012082c0
  | 12 => 0x199b66da8cacda8cc6de00000002aa4a924953164970b2800000005f5d7ae97a67e97f16f80000000aa93b6d254c5967e3ef
  | 13 => 0x2020800521420520300000000003fbefdf5bd7bf5bf8ffc0000000776ddb6b3af3eb3f1f780000000e0c3861605e016083e0
  | 14 => 0x202080052142052030000000000555b54db6ace9b68e4d40000000a2a6893695993691c9280000001010400290a102901800
  | 15 => 0x2020800521420520300000000004041000a42840a40600000000008c9a30d4e50e54e2c0d00000001010400290a102901800
  | 16 => 0x2020800521420520300000000004041000a42840a4060000000000800200148000148040000000001010582290a102f099a0
  | 17 => 0x24209005615205613100000000047cf1c7a7e87fa7de07c00000008f9c0014fd0fe008800000000010106a4a90a103b4daca
  | 18 => 0x2ce90005e7766802200000000005981640bcc204bcea2000000000b0a2c11785d81784cd0000000012304802b1a912b19880
  | 19 => 0x3430d08761da0761358000000006265892e53952e5169280000000d5cb525daf6addaed6500000001674d926f3bb36f3b9a5
  | 20 => 0x37f7debf7fdbff7ff5be00000006ae5a92ed7b56ed76b280000000d5c8001daf6ac00880000000001aa06a03b50813b5c880
  | 21 => 0xfffffffc2040920100100100821fffffff800002000000000010000000000f7efdb7fbffbffbfdf780000001e1c7863f0ff03f09be0
  | 22 => 0xfffffffca8d2b68942548944a6bfffffff951a56d1284a912894d7fffffff2a00a802500002510007ffffffe40410a0401200400520
  | 23 => 0xfffffffd3160922188990100821fffffffa6009804300004310003fffffff40410608022008003207ffffffe7669db46b1ab46ba5b5
  | 24 => 0xfffffffd3164db2188992188cb5fffffffaeacbb64b53364b71b6bfffffff4f5d3ee87a27e87b32ffffffffe98b26d90c44c90c465a
  | 25 => 0xfffffffdb9f6ffa9cadda9ccefffffffffb72cdf6539132539996bfffffff6a75afaa52b52a513bafffffffec0c30e1405601400760
  | 26 => 0xfffffffde8d7b6ad4354ad54b6bfffffffb830e385817805821f83fffffff7061060b02f008003207ffffffee003801600801608080
  | 27 => 0xfffffffdfdf7ffadebdfadfcffffffffffbfacff65bd3365bf9b6bfffffff7f01f80b78408b7f0407ffffffef8b3ed96c4cc96cc6da
  | 28 => 0xfffffffdfdf7ffadebdfadfcffffffffffbfbefff5bd7bf5bf9ffffffffff7f7d36cb7af7e86a32d7ffffffefef95b56f5efc4b2535
  | 29 => 0xfffffffdfdf7ffadebdfadfcffffffffffaeacbb64b53364b71b6bfffffff7f7dffeb7af7eb7f3fffffffffefe4bf256f1a356fe1a5
  | 30 => 0xfffffffdfdf7ffadebdfadfcffffffffffbfbefff5bd7bf5bf9ffffffffff7569d74b2af2cb2e3f57ffffffee0c38e1605e016087e0
  | 31 => 0xfffffffe2008805300005301001fffffffc041020a42840a407003fffffff7f7dffeb7af7eb7f3fffffffffefefbffd6f5efd6fe7ff
  | 32 => 0xfffffffe6649925735325733921fffffffc841220ac2a40ac27203fffffff88922494c50c14c0e087fffffff112049298a180081410
  | 33 => 0xfffffffeaa4ab25b54305b47821fffffffd45952cb62ce0b6074c3fffffffaab6adb6d59d36d1e9affffffff41450a2d0b302d01d20
  | 34 => 0xfffffffea8dab6db4254db45a6bfffffffd051428b42cc0b407483fffffffa0a2041685981480e007fffffff556d5b6dab3a6da3d35
  | 35 => 0xfffffffeaad2b6db56748946a6bfffffffd501540b68000b68a003fffffffaab6adb6d59d36d1e9affffffff556d5b6dab3a6da3d35
  | 36 => 0xfffffffeaadab6db5674db47a6bfffffffd55b56db6ace9b68f4d7fffffffaab6adb6d59d36d1e9affffffff556c492dab3a6981c10
  | 37 => 0xfffffffece9b34de7766de77b4bfffffffd851628bc2ec0bc27683fffffffb0a2c51785d81784ed07fffffff556d5b6dab3a6da3d35
  | 38 => 0xfffffffeeedbb6df7776df77b6bfffffffddda000beeeed0044003fffffffbb26e937d8d1b7dd4d2ffffffff7605d02fb0812fba880
  | 39 => 0xfffffffe828a145a16605a03a41fffffffc449124a62860a607043fffffff88922494c50c14c0e087fffffff7f7dfbeffbbfefffdbf
  | 40 => 0xfffffffebefaf7dbf67fdbefa7ffffffffd55b56db6ace9b68f4d7fffffffaab6adb6d59d36d1e9affffffff41450a2d0b302d01d20
  | 41 => 0xffffffff300cc07380007389001fffffffe66d9b6e73972e71796bfffffffc0c3061c87281c80f207fffffff776ddb6fbbbb6fbbdb5
  | 42 => 0xffffffffbbfefffbdefdfbcfefffffffffe66d9b6e73972e71796bfffffffcc93349ce50c1ce2e087fffffff98b66db9c44cb9c4e5a
  | 43 => 0xfffffffffffffffffffffffffffffffffff871e38fc3fc0fc27f83ffffffff083c41f85481f84e407fffffffddff7ffdef7efde7f7f
  | 44 => 0xfffffffffff0007fffff8022001fffffffffc9fe4ffea64ffff243fffffffff03f81ff8409fff4407ffffffff1e7cf3f8ff83f89ff0
  | 45 => 0xffffffffb96efb7bc8997bcdcb5ffffffff57bd7df6bde9f68fdd7fffffffe0e3871e87b81e80fb07ffffffffffffffffffffffffff
  | 46 => 0xffffffffc380007e1fe00002001ffffffff851e28fc2ec0fc27683fffffffeeffbffef7bf7ef3fbfffffffffdd6f7b7deb3a7de7d35
  | 47 => 0xfffffffffc0fe07fe1027ffd101ffffffffd7bf7dfebfe9feaffd7ffffffff0e3c71f87f81f84ff07fffffffe1c78e3f0ff03f09fe0
  | 48 => 0xffffffffffffffffffffffffffffffffffffffe00fffffffc66203ffffffffffc001fffffe0088007fffffffff47fa3ffbb13fffda0
  | 49 => 0xfffffffffc0fe07fe1027ffd101fffffffff7ffffffbffbffbffffffffffffaf7efbfd7fd3fd5ffafffffffff4c7de3fa5e03faafe0
  | 50 => 0xfffffffffffcc07ffffff3ab001ffffffffffe000ffffff0044003fffffffffb7fdbffdddbfffedafffffffffe6ffb7ff1ab7ffedb5
  | 51 => 0xffffffff030418721ca02002c81fffffffe001800e40000e402003ffffffff0e3c71f87f81f84ff07ffffffffffffffffffffffffff
  | 52 => 0xffffffff3364db739cb9218acb5fffffffe601980e70000e712003fffffffc893249cc50c1cc0e087fffffff81860c390e503901e40
  | 53 => 0xffffffff336cdb739cb9738bcb5fffffffe66d9b6e73972e71796bfffffffccdb36dce72e5ce2f2d7fffffff99b44939ce5ca981c10
  | 54 => 0xffffffff736ddb779db9779bdb5fffffffe861a30ec3b40ec27b03fffffffdddb76ddef6eddeef6d7fffffff99b66db9ce5cb9c5e5a
  | 55 => 0xffffffff336cdb739cb9738bcb5fffffffeeedbb6ef7b76ef77b6bfffffffddd8001def6ec0088007fffffffba06e03bd0813bdc880
  | 56 => 0xffffffffabdebefb5ef4fb47eebfffffffe861a30ec3b40ec27b03fffffffccdb36dce72e5ce2f2d7fffffff99066039ca1039c5800
  | 57 => 0xffffffffbbfefffbdefdfbcfeffffffffff76ddf6f7b972f79f96bfffffffee03b81ef0001ef34007fffffffd9f76fbdcf7cbdc5f7a
  | 58 => 0xffffffffc38f1c7e1fe07e13fc1ffffffff861e30fc3b40fc27b03ffffffff063c71f82f01f847f07fffffffe007803f00803f08880
  | 59 => 0xfffffffffffffffffffffffffffffffffffffe000ffffff0044003fffffffff03f81ff8409fff4407ffffffff9f7efbfcffcbfcdffa
  | 60 => 0xfffffffffd6ffb7fe99b7ffddb5fffffffff81fc0ffc204fffa203ffffffffcfbf7dfe7fe5fe6ffd7ffffffff9b7edbfcedcbfcdeda
  | 61 => 0xfffffffffff0007fffff8022001fffffffffedff6fffb76ffffb6bfffffffffd8001fff6ec0088007ffffffffefffffff5effffefff
  | 62 => 0xfffffffffffefffffffffbefefffffffffffffffffffffffffffffffffffffffeadbffffff6d9e9afffffffffffa6dbfffffd0d565a
  | 63 => 0xffffffff828e147a16607a03a41fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff803fffffff19880
  | 64 => 0xffffffffb3eedf7b9ef97b8bef5ffffffff651da8f72cc0f717483fffffffeaf7afbed7bd3ed1fbaffffffffc1c70e3d0f703d01f60
  | 65 => 0xffffffffbbf6fffbdefda9ceeffffffffff76ddf6f7b972f79f96bfffffffeeb7bdbef59d3ef3e9affffffffdc07703de0003de6800
  | 66 => 0xffffffffc38f1c7e1fe07e13fc1ffffffff77fdfff7bdfbf79fdfffffffffeeffbffef7bf7ef3fbfffffffffddff7ffdef7efde7f7f
  | 67 => 0xffffffffebdfbeff5ff4ff57febfffffffffffffffffffffffffffffffffff0e3c71f87f81f84ff07fffffffe1c78e3f0ff03f09fe0
  | 68 => 0xfffffffffc0fe07fe1027ffd101fffffffff7ffffffbffbffbffffffffffffcfbf7dfe7fe5fe6ffd7ffffffffffffffffffffffffff
  | 69 => 0xfffffffffffffffffffffffffffffffffffffe000ffffff0044003fffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 70 => 0xffffffffc38f1c7e1fe07e13fc1ffffffff871428fc3fc0b407483ffffffff0e1c71f87f80b04bf07fffffffe007803f00803f08880
  | 71 => 0xffffffffcb9f3cfe5fe4fe57fcbffffffff871e38fc3fc0fc27f83ffffffff0e3c71f87f81f84ff07fffffffe1c78e3f0ff03f09fe0
  | 72 => 0xffffffffc20f007e15207e13101ffffffffa75ebafd3fd2fd37fabffffffff0e3c71f87f81f84ff07fffffffe64f927f31a37f3a9a5
  | 73 => 0xfffffffff3efdf7f9ff97f9bff5ffffffffd7bf7dfebfe9feaffd7ffffffffa37edbfd0d53fd56dafffffffff1e7cf3f8ff83f89ff0
  | 74 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffaf7ffff7fffffffffffdffffffeffeffeffff
  | 75 => 0xffffffffebdfbeff5ff4ff57febffffffffd5bf6dfeaee9feaf6d7ffffffff893e49fc54c1fc4e487fffffffffffefbfffffffddffa
  | 76 => 0xfffffffffbffffffdffdffdfffffffffffffffffffffffffffffffffffffffcfbb7dfe7fe5ee2fbd7ffffffff9b7edbfcedcbfcdeda
  | 77 => 0xfffffffffc0fe07fe1027ffd101fffffffff81e00ffc204fc62203fffffffff03f81ff8409fff4407ffffffffe07803ff0813f18880
  | 78 => 0xfffffffffd2fe97fe98b7ffd595fffffffff93fc9ffc68dfffa697fffffffff03f81ff8409fff4407ffffffffe07f03ff0813ffe880
  | 79 => 0xfffffffffd6ffb7fe99b7ffddb5fffffffff9bfedffc6adfffb6d7fffffffff23fd1ff8d09fff6d07ffffffffe27f93ff0893ffec90
  | 80 => 0xffffffffffffffffffffffffffffffffffffedff6fffb76ffffb6bfffffffffdbfedfff6edffff6d7ffffffffefffffff5effffefff
  | 81 => 0xfffffffffff3047fffff8c32341ffffffffffe449ffffff10cc497ffffffffffc001fffffe0088007ffffffffff8003fffffc011000
  | 82 => 0xfffffffffff8007fffffd223001ffffffffffea92ffffff4974b2bffffffffffd125fffffe82a9257ffffffffff8003fffffc011000
  | 83 => 0xfffffffffff2b6ffffff8966a6bffffffffffe428ffffff1045483ffffffffffc249fffffe048a087ffffffffffc003fffffe911800
  | 84 => 0xfffffffffff6ffffffffa9eeeffffffffffffe9b6ffffff435596bffffffffffd301fffffe86a8007ffffffffffa0c3fffffd011640
  | 85 => 0xfffffffffff8807fffffd323001ffffffffffefffffffff5bfdfffffffffffffdc71fffffeb0cbf07ffffffffffb803fffffd619080
  | 86 => 0xfffffffffffaa07fffffdb67001fffffffffff428ffffffb447483ffffffffffea81ffffff6d9c007ffffffffffc493fffffe991c10
  | 87 => 0xffffffffffffffffffffffffffffffffffffffe38fffffffc67f83fffffffffff36dffffffceaf2d7ffffffffffd5b7fffffedb3d35
  | 88 => 0xfffffffffffee07ffffffbef001fffffffffff9b6ffffffe75796bfffffffffff301ffffffceac007ffffffffffe003ffffff911800
  | 89 => 0xfffffffffffee07ffffffbef001ffffffffffffffffffffffffffffffffffffffc01fffffff8cc407fffffffffff7ffffffffdf7f7f
  | 90 => 0x3fffffffffffc01fffffff8cc407fffffffffff7ffffffffdf7f7f
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0x8eacd62674b3c75026f49c2cd5c674a22c55c674b0c75106e4aace1cec34aace212af4a250250b44
  | 4, 0 => 0xa24f9cebd392d123af24099d68938752e4e4b1d84acd62725a24fa3aac392d1270d0631c96891d5fa98b4b449f3597c725a247562aa2d2d127130429c96891d63a20c0b448ec4d545a5a24e15c7233ad5670e7451c9689388eaace4b699c359865a58ebdde488302ce1eeeb441816c3428ea20e4b4f9c39d7a725a94e24efd5cad4a7eeb491c969f388eab0e4b449c42504725a24e17aac392d127d266b2d16893873ab8e4b559c359865a5a2475e488302cd1acbb491c96710959ab8e4b44a047568675
  | 4, 1 => 0xa2476268133ada670a6491c96a7388eab0e4b388eb2958725a239d8ebd392d1271285a19d6894094204e4b449fc9dfab95aace14c92392d12711d5799d688c75eaa8b4b449c2b9587258ebdde4b9392d11acc75e99d670f775ae4e4b449c36972725a24e1fabd33ad1270e7619a96893877a48d8b1d7bbc9246759c3ddd69233ad127128561c96893f93a20e4b61a13ad24725a2475e4ac392da670e7451c96893875ae4e4b449c3b172725a24e24eac392d127109579a96893f8ebbd72b528ebc910605
  | 4, 2 => 0x5a671093f1c96890958ab8e4b449c4255c7259c47568b333ad5671093f1c969f3e8eaa8e4b559c3595e925a25023aac392ce1acc2491c96cf438ea04e4b449c47564675a247568b133ad12711d5a19d68938999f8e4b388eacd58725a7ce23ae761ad127109569c96891d63aa8ceb539c47568675a249de488302d4e811d409c96891d58ab0e4b449c47558725a2475e4ac302d123ac8551696891d58a04ceb449c2d15c675
  | 5, 0 => 0xa24e198bd55169aa5388ead124606a24e23ae75e9c9a89386b25924726a24e23ab9390f1a89388ebf558606a2471e4d6491c9a710d7bb5924726a24e23b06441c9a893f8ebbd24606005123af24418169b389235924726a24e23afd5c981a893886b59985a6a24f9acbd39169a89388eb9d08726a24e23b08409c9a89398f35924726a24e1ac95491c9a893d8eb9124726a2359247225125a89388eb58b44d6a24e23ae766181a8d3a8eb5924726a24e17ab9551c9a89388eb9d58726a24fa3ad65a169a711d6b1c896396a24e23ae75c9c9a89388eb3102676b1ce23ae7491c9a893e8eb9d10726
  | 5, 1 => 0x8ebdde4d6441c9a89388eb9d927269c3ddd6d6441c9acb3875b5924726a24e23b1744181a89388ebbd0a606a24e23b09591c9a891d7939d10726a7c75acc7491c9a711d7e35924726a247612b4589c9a89388eb8510726a24e23ad657969a893877bad24606a24e23b09531c9a8938983bd24726a24e23b095a1c9ac3388eb5910726a24fa4cd6661c9a9f388eb31545a6a24fe3afd44181a89388ea14e4606a24e1b6d0491c9a89388eb3158726a23598ebd491c9aab3868248e4606aace1e2d0491c9a89388eb9110726a24e23ae6441c9a893875a48e4606a24e1d89239181ad3386b228e45a6
  | 5, 2 => 0xa24e1acbd479c9a891d6b30d7e5a6a24e1acc335169a89388ebf510676a7ce23ae7661c9a89388c359865a68ec5a26d6491c9a89388ea04e4676a94e23b09409c9a89358eaa924726a24e2671d409c9a89388eb5572726a24e1cecc5e9c9a89386b2f4e4676a44e242d6491c9a9f1d6b248e45069c3bddcd6491a9aab388ebc124726a2475faf244181a8b398eb5924726a24e23aef4919da89386b2b910726a24e23b095a19da88ef76b59246a6a2475247228139a89388eaa8e4186a24de3afd49181a89388db59985a6a24e23ad65a19da89386b1c892396a94fe3ad0491c9a893893bf510606
  | 5, 3 => 0xa24e23aac3919da89388ebe924606a24e212d0629c9a89388eb58e43a6a24e23aef5c9c9aa5388eb59727269c475faf75c981a89386b2f544726a74f63ad6491c9a89398eb59287269c47612b4599c9a89388eb9d865a6a24e256d6491a9a89386d248e4606a24e1d6b939181a893893248e44e6a24e1d6d6429c9a89385eaa8e45a6a24e23a7e3919da8909793ad24726a24e23b09551c9a3b096b3298e726a94e23a8839181a89388eb6124726a24e1acbc491c9a891d6b31d10726a24e23ab455169a89388eb55985a6a2475aec7491c9a893a8fb5924726a94e23af6491c9aa53f8ea4902726
  | 5, 4 => 0xa24e23ad6631c9a711d6b32d24726a24e212d6571c9a89136b2f524726a24e20ceb491c9a89386b248e4476a24e23a813699da89386b2d15c5a6a24e216d6491c9aa5388ebf524606a24e23b09419c9a8b388eb591072600512711d390cd6711d7ebe1246069c475aeca491c9a9f1d6b3318e5a6a24fe4ed65c9c9a893857248e4606a94e23ad666169a89388ebf524636a94e23ae7491c9ab7386b2f524726a24e1d6aa491c9a9f386b248e44f68ebb9dad6491c9a89388eb591a726a24e23ae75a1c9a893884b59747268ebdde49239181a70f775a48e4606a235998c75e969a893e8eb9124726
  | 5, 5 => 0xa249dac9239129a9f3893359985a6a24e23ad6461c9a88d663af4e45a6a7ce24ce7491c9a893873a28e46a6a24e24eb9551c9a89388ec250e726a24e23ade5c9c9a89277ebc924606a24e23afd491b1a89388c39d147267bbc9d6d6491c9a89386b248e4406a24e23a9239139ab7388eb5910726a8ce24ed6491c9a89388eb9d547269c45a1ad6491c9a893884b417a726a24e1ac9239125a893f7ebad24606a24e212bd529c9a893884bad98726a24e23b01551c9a70d6663297a5a6a24e23b09581c9a89388ebf570606a24e266d6451c9a893875b9124726a24fe4efd49181aab388ec2502726
  | 5, 6 => 0xacce23ad6441c9a893897b5914726a2475acb1441c9a89388eab124726a2475acc755169a89388ec255c726a2475e4d644181a89388eb5d24726aace1ac92390fda893c9235924726aace23ad666169aa53875a48e46060051270eb5c9c9689388ec5d02676a24fe3ad6390e5a88eb6b31d24726a74fa3ad6491c9aa5388ebf572606a247626d6441c9a891d7ebc924676a24e1faeb4919da893e8eb9d98726a24e260923f1c9aab386b30d246a6aace23ad65c9c9a89388ebf5545a6a24e23b09431c9a893884af502726a24e250d66619da89388eb9d20726a2475faf349181a89388ec2568576
  | 5, 7 => 0xa2ce1d6d6491c9a89387ea48c0496a24e23afd5b181a89388eb30b44e6a4ce244d6491c9a89386b228e46b6a24e1accc5e969a891d7ebc972726a24e1cebd491c9aab3884b5914726a4475acc7491c9a9b3e8eb5924726a24fa4cd6409c9a893e6b248e44f6a94e23ad65c1c9a89388ebc910606aace1acc3491c9aa53f93b5924726a24e24efd5c9c9a89388eab102726a24758eaa491c9ad3388ec2502726a24e23ab9409c9a893675b5924726a24e1acbd5c9c9a89388935914726a24e1acb939125a893893359685a6a24fa3aaa39169a88d65faf524726a24e23ab43919da89408ea04e4676
  | 5, 8 => 0x8eb75b8d6491c9a89388635924726b4ce1ac92390fda89388eb5d985a6a84e23afd49181a89388eb9d10726adce1d6d6491c9ad3388eb59985a69f475accc65169a89386b3317c5a6a24e23b095a181a893886b5910726a24e206eb491c9a89388eaa91e726a24e2611d441c9a89388eb5998656a6ce24ed6491c9a9f388eb9d02726b4ce23ad65c9c9a891d7935922726a24e1d6d6489c9a89388ec2902726a9ce250d6491c9a711d60a9924726a24e1e0eb491c9a8938803598a726a24e23aaa3919daa1388eb5972726a24e23afd6619da89388eae4fc726a24e1fabd49181a89386b2b524726
  | 5, 9 => 0x9c47598ca55169a891d84bc9027269c475acb459969a89388ead1026769c3593496491c9a70f57535924726a2475e4d64919da89388eab0e46069c47594b9551c9a89388ebc572726a24e23ad6499c9aa5386b2f524726a24e212eb491c9aa53f8ebf5247268eb59247228941aa5388eb596c726a9ce23ad66619da711d6b33194676a7ce23ad661969a89389339924726b4ce212d6451c9a893873b317a5a6a24e1accd491c9ad3386b30d24726a24e21cd6491a9a9d388eb9124726a24e24ad6451c9a89388ebf5106069c47612f7441c9a891d6b2d1625a6a24e23ad65a169a893875b5928726
  | 5, 10 => 0xa24e23afd49199a89388f359287269c425eeeb491c9aab388eb596c7269c475deee49181a89388eb5998676a2475e4d666169a891d7939d24726a2435e4d6491c9a893884b6924726a24e260eb491c9a891d79359727269c35924722893da711d73b3194726a24fa3ae7409c9aa5388eb5910726aace1ac923f1c9a89388ead158726a24e186a6491a9a893884af554726a24e23ab9531c9a89388ec1d02726a94e23ad05c9c9a891d79220e4606a24757ea6491c9a89388eb9d685a6a24e14c92391a9a893893a20e4606a24e230a6491c9a893884b59866a6a2475acc7479c9a89387135924726
  | 5, 11 => 0xb0ce23ad666169ac3388eb9d247269c35966ae491c9a893887b5908726a24e24efd5c981a89388eb9d98726a8ce23ad65c9c9a3b136b32924726a7ce23a9239139a893875a48e4296aace23ad6441c9a89388daa924726b0ce23ad65c9c9a9f386b2f524726b4ce1ac923f1c9a8b388eb592872600512711d561c96893e8eb9d985a6a44e23ad666169a893884ab9027268eb5998ca63969a88f275b5910726b0ce23b09409c9a89388eb918a726a24e23aac551c9a893775b5924726a24e1ac9639061a88d658ab924726a2475faf249181a89386b2b924726aace1acbd491c9a711d652a8e45a6
  | 5, 12 => 0xa24e23aaa36969aa53f8ebf524606a247626d64919d801449c47568675a24e23b09529c9ad3388035924726a25023ad66619daa7388eb5972726b4ce23ad6441c9a893894204e4676a94fe3ad65c9c9a9b388ec2502726a7ce1accc5e969a893e8eb9d14726a24e1acba39169a891d7ea48c04a6a9ce23b09409c9a9f388eb5910726b3ce23b09409c9a89388eaa8e45a6a8ce23afd49181ad3386b2f524726a250250d6491c9a89388ec255e7269c499accc65169ac3388ebf524606a23593096491c9a891d6b2e4e44a6a24e222d0491c9a89388eb9d98676aace200d6491c9a891d7ebc972606
  | 5, 13 => 0xa24e1ac9239151aa7388ea04e4676a24e2127e391a9a893886c2502726a24e231093f1c9a893873b597a726a247612c7551c9801449c4255c725a24e1acaf491a9a89385eaa924726a6cf23ad6491c9a893886b592472600512711d419c96af388ec2502726a24e23b09561c9aa7408eb5924726a247626d666169a3ad659ac524726a244e1ad6491c9a89388ebd924676a9475acc7491c9a89388ea04e4336a24e23ae76615da89388ebf514676a6ce23ad666169a891d84ac502726a24e24ce7409c9a893884ad15c726a7ce23ae7441c9aab1d7935924726a6ce23ad65c9c9a891d89c2502726
  | 5, 14 => 0x289388ec24e4376a24e23aaa441c9a89388ead0c05a6
  | 6, 0 => 0xa24e1d6d6491c820f449c475ce8a39169e89388ec15ac8a393d7289388ec250272700512711d7eae4c0d4e9c475ac9239161c01449c475acc32d3512711d6b248e402700556711d491c838d449c475b6d6491c9e89386b2f5247217bd5a89388eb5910727a24fa3ad6661c8b4f5b9c47612d6491c9eab388eb592472303d1271266b248e4527aace23af16b248e4f449c47612d4491c9e9f388eb5998922d3d12711d6b2e4e41c7a24e23ad6481c8b4e006b248e40400801a893894359247233bd12712a8eb5924727a24e23acc5caa8e4e00a2359244302005a893875ba1ac92393d86711d6b248e46a7a2475faf26b220e4f449c3f5d6d6441c9ec3388eb59247221bd1270d6662f5245a7
  | 6, 1 => 0xa24e23ad6491c860f449c475ac88421c9e89388ebf5247214b80289388eb58e4236a247627096b248e4e00a24e23b095a1c9a89388eb596892303d12711d55248e41f700512711d739c85ec009c475faf749181a89388ec260881393d12711d77b4124607a24e23afd4918038e00a24e23ad6390ada89386b248e45227b80288d663af524726a24e23ad66631cb4f529c475ac9239179c01449c3ad2472303512771d6b248e429700475ac922180400d448eb5998c7491c9e89388eb59985a0e3d56711d6b2491c727b2512711d73a48e4f4f9c475ac92390bdebf449c4755492393d12711d6b26ce4187a24e23ad6491c830f449c475ce9239071c01449c3592c923935123af26b248e4107
  | 6, 2 => 0x5127f276b248e4d449c49dfa9239181e89388ec25ac9b393d7289388eb5972727a24e222d65ea48e4f449c499ced6491c9e89386b24914720d3d12711d6b330e4677a7d12711d6b330b4f449c475248139181e89386b2f52472113d12711d7d35924727a24e23ad96b248e4e00a24e17a9239071a9f449c475ce9239380289388ebf4c02f6a24e23ad6491c82ef388ebddac92441c9e89386b2f52472303d1270eb6b248e46d7a24e23af1491c8baf449c359247230125e89388eb9d2488393d12711d6b248e4077a24e1acc549228e4f449c475ac8139061e891d6b31d2472353d22711d6b248e41f7a24e23ad65b1c8c0f449c475ac923c1c9c01449c475ac5a0fb5123ad663a48e4437
  | 6, 3 => 0xa24e23aaa491c8daf449c475247e39181e89388ec25ac81393d12711868248e460700556711d6b24886c009c35994bd491c9a89388eaa94e92393d4a711d7eb5924727ae512711d6b330b4f449c475acb440969e893890475ac92393d127d1d6b248e4577a7ce23ad6491c8b4f4f9c475ac92471c9eb9449c475ce92393d12711d6b3311e727a24e23a92391689cf449c475ac9239021c01449c475027233b512711d6b248e44f7a2475faf2491c8c0f449c3f5d69239181e89388eb5924722dbd12711d6b220e42f70053e711d491c838d449c3597a9239169e89386b2f5248e393da6711d6b248e42f7a3ce23ad6491c838f449c475fa9244181e9f388eb592472303d1271318eb5924727
  | 6, 4 => 0x53e70d6491c808d5ca24e23ad6649c9e89388eb592489393d12711d6b220e4607005a6711d491c838d449c475accc511c9c014f9c499ac92393512711d7eb5924717a24e23ad649214e4f449c47612f6491c9ed3388eb592472303d3e711d6b204e45a7a24e23ad6491c8caf448eb593698491c9e89388ec25acc5393d12711d6b3410a727a24e23ad6491c8a4f5ca24e23afd49181e89388eb3154722d3d42711d6b248e460700512711d84aa8e4d449fc75ac9239175e89388eb592472073d3a711d6b248e46a7a2475e4d668248e4f449c3adacd0491c9e893868248e46a303d12711d6b248e4067a24e1e2d0491c8d4f449c475ac9239091e89388ec25fa8a393d1271196b34124727
  | 6, 5 => 0x512711d73a28e4d449c475728139181e893e9335924722d3d1270de6d35924727a24e258d6491c8e2e009c3597a9239001a89388eb415492393d5670d649228e46a7adce23ad666248e4e00a2474e42f0e005801449c3597a9221b512711d6b220e45a7a24e23ad647220e4f448ec5de4d6491c9ebd449c3597a92393d12711775b5924727a2475e4d649204e4f5fa2475acc7491c9e893875b592481393d12711d7a35924607a24e23ad65ba48e4f449c475ac9239171e89388eb59247a393d1271276b248e4577a24e23af0491c8d4f449c475ac9239051e9f388eb59248a393d1270d64b248e41c7a24e23b096b1f8e4e00a94e23ad65c9c9a89388eb593a9239380289388ea20e41c6
  | 6, 6 => 0xa24e23cd6491c820f449c475fad649181e89388eb8dac92393d1270f16b24914727a24e23b1755248e4f449c4755492409c9c01449c4750272053512711d6b2d1107279c475ecf56b248e4f449c47612d65e9c9c01449c35910720235123b136b3312472700512713068248e4d449c47612d666169e89388eb59247206bd5a891d7935924727a24e1acbd55248e4f56a24e1d6d6491c9e89388eb5924721abd127f1d6b2e524727a24e23ae76b248e4f449c43612d6491c9c01529c475fa923035127d1d6b331245a7a24e23ad6511c870f449c475aca3491c9e89389335924722cb8029f388eb5924436a24e23ad660248e4f447ebc9d6d6491c9e89388ec25acb9393d12711d6b30d24587
  | 6, 7 => 0xa24e23ad6491c85cf449c475ac92390d9c01449c4752472273512711d73a48e452700526711d6b1c85ec009c475ac8839001a89388ebc52472303d1270eb6b2490872700512711d6b22086d4b9c475ac923910de89388eb59247d39380289386b2f524726aace23afd6b248e4f449c4761281390d5e89388eb85a092393d12712e6b34124727a24e23ad6491e4e4e00a24e1ac9239125801699c475ac9221b586711d6b3412472700512711d6b2d8e4d449c475ced6409c9e89388ec2524721e3d127f1d6b248e44c7a24e23ad6491c8bef4f9c475ce9239169e89388ec05ac81393d4e711d6b248e467700511ac721781002d449c475ac92390f1c01448ec25027200b58a89386b2f524727
  | 6, 8 => 0xa24e1fad65ea48e4f449c47612813910de89388eb594892393d12711d8c42502727a24e23b0d6b248e4f449c475accc2d161e89388eb9d10722d3d12711d73a48e4587a24e23ae149204e4f449c475ac923902dc01448eb59727200b5123af26b248e42f7a24e1d6d6491c85ef619c475ac92409c9e89388eae55492393d12711d8435924727a24e23b0966204e4f449c475ac9239085e89388ebc9ac88393ce23ad661b0524727a24e23ae96b248e4f449c425accc5e9c9c011d6b1c85e01003512711d6b248e40c7a24e23ad6491c8d2f449c47602d63f1c9c01448eb58862f00b512711d6b33124677b3512711d7ea48c0f388eb5994923907de89388eb59985a293d12711d8324902727
  | 6, 9 => 0xa2475e4d6491c8c0f449c475accc5c9c9e89388ebf5ac923abd1270f175b5924727a24e23aaa491c85ef449c475ac923900de89388eb59247233380289386b248e42269c475accc651c8b4f449f475ac8139169e89388eb9daccc2d380289388eb5910726a24e23afd6b2e4c0e00a24e23ad7491c9a89388eb592472243d3e711d7eb5924727aace23ad6491c838f449c475ac92401c9e89388ead12472303802891d6b330b4016a24e23afe6b248e4f529c475a09239181e89388eaf55492393d12711d6b228e4187a24e1acae49204e4e00a2475b8d6390bda89388eb3154922d3d12711d8a35924727a2475acd063a48e4f449c4761281391a9e89388ea04e4602d3d8a89388eb5910727
  | 6, 10 => 0xa24e23b097ea20e4f449c475facc49181e89386b31d7a92393d12711d7eb5910727a24e23afd5ca48e4f449c4ca3ad6491c9e89388eb592472093d12831d6b34d24727b4ce23afd6b248e4e00a24e1accc5e969a89388eb597272353d12711d73b3124727a24e23ad65c9c886f449c475ac923919de89388eb5924721ebd12711d84bbd24727a2475e4d6491c8b4e00a24758eaa491c9a89388eb596a92393d1270eb6b2491c727a24e23b186b2e4e4f449c475ac9439041ea5388ec25ac92393d1271338eb5924727a24e21ad666248e4e00a24e23ab9409c9a89388ec25acb4393ce23afd7bb5924607a24e23ad6491c868f449c475ac92390e5c01448ebc924720e3002893875a48e41c6
  | 6, 11 => 0xa24e24ed65c9c8c0f449c475ac923b9c9e89388ec25acaa393ce23b176b32924727a24e23ad64e248e4f449c475ac8f409c9e89388eb595292393d123ad6491c8984a7a24e23ad6491c8aae00a7ce23ad6390bda89386b249147216380289388eb5998526a24e1d6d649228e4f449c4755492471c9e89388eb59248b393d12711b6b33124727a24fe3ad65c9c8c0e00a23c9ac9239011ac3388eb59247217bd12711d84a04e4677a24e1ac92391a87ef449c475ac813919de89388eb59986a2d3d12711d6b248e4117a24e23ad6491c83ef449c35992ba491c9e89388c35924721fbd3e711d6b248e41c7a24e23ad66616886f449c475acaf491c9e89388ec61accc2d3d12711d6b31124727
  | 6, 12 => 0xa24e23ad6491c826f449c475acb95a9c9c01449c475acb42d3586711d6b248e4607a24e25f1d6b248e4f449c475aacc491c9eb9449c3597a9239380289386b248e4616a95127f1d6b248e4f449c425ac8a391a9e89388eb59247c39380289388eb9d107260051270d662a28e4d448eb598ebd491c9e891d6b30d7e92393d12711d6b248e4447a24e23ad6491c832f448eb5998c749169e89388ebad24723038023af26b248e4006adce23ad668248e4f449c475ac923914de89388eaa9247212bd1270d661a48e46a7a24e231096b228e4e00a2475e4d64910da89388eb59985a2cbd12711d6b25924727a24e230d661a48e4f449c475ce9239165c01388eb295492393512711d6b28924727
  | 6, 13 => 0xa24e23ad6491c8d6f449c475ac97491c9e89388ec25027236bd123ad6491c8c04a7b15123af26b248e4f559c47612d6491c9c01449c4754c92393512711d6b27d24727a24e23ad64ca48e4e00a24e23a9239095a89388eb9dac8a393d12711d6b248da677a24e23ad63913072f449c475ac9239029ec3388eb5924722d3d7689388eaa924727a6ce23ad6491c8aef52a24e24ed6491c9e9b388eb592481393d123ad663a48e42f7a8ce23ad6491c8c0e00a24e23afd44181a89388ec49ac92393d12711d6b330e45a7a24e23ae6491c8b4e00a9475ac9239005a89388eb59289239380289387535924726a24e23ade6b248e4f449c4755492451c9c01619c47524720e3512711d6b2e4e4677
  | 6, 14 => 0xa24e23b176b248e4f449c475acb9391b5c01619c475ac9221b512711d6b248e4267a24e212d65ea48e4f449c475ac923903de89388ec25a08139380270923907008006a24e1acb457248e4e00a24e124430e011aa5388eb592472353d4a711d6b248e4437a94e23b186b248e4f449c475f6d6491c9e711d6b248e44622bd1271266b331245a7ae512711d6b220e4e00a24758e9239071a891d8bc4dac92393d12711d6b330b41f700512710975a48e4d449c475ac92390edc01619c3592472023512711d84a04e40a70055670d668248e4d449c475c892451c9e711d6b3297a92393d12711d6b1c8b43879c475faf76b220e4f449c4c1acd0491c9e89388eb594a92393d12711d7cb5924727
  | 6, 15 => 0x5563ad6491c802d449c47612813915de89408eb59247233bd12711d8bc250272700512711d849c86ad449c469ac92391a9e89388ea491072303d12711d82b5998727a24e23ad6491c82af449c47612d03f1c9e89388d461ac92393802711d4910c38006a24e23ad6661b4b4f529fc75ac9239181e89388eb9d247209bd12711d7eae4e4607a24e23ad6619c8b4f449c489ac92390a5e89388ec5dac9233b802893e8eb59985a6a24e23b0969204e4f448ec25faf2491c9eab388eb5924722c3d127d1d6b228e45a7005127d1d73a48e4d386b33194bd491c9e89387ebadac923938023ad66531d24726a24e23ad6491c864f449c475ac923915de891d6b2c52481393d12711d6b248e4427
  | 6, 16 => 0x5a670d668248e4d449c475bed6491c9c01449c475accc33b512711d6b34524727a6ce23ad6491c8c0e009c359244302001a89388eb59147233bd12711d6b341985a7a24e23ad6692e4e4f449c475ced0491c9ead449c4761281393d12711d6b28524727a24e23ad6491d0e4f449c47612813f1c9e89388ec25ac88393d5e711d6b24902727b4ce23b096b248e4f499c475ac92390a5e89388ebf55492393d12711d6b248e41d7a24e23ad647a38e4f4f9c475ac9239149e89388eb59247b393d1270ef6b341246a7a24e23ad6682e4e4f449c475ac9239081e89388eb59247204bd12711d8135924727adce23ad6491c85ef529c49dac9239181c01449c49dacb939351271258eb5924727
  | 6, 17 => 0xa24e23ae772a48e4f4f9c475ced6491c9e89388ec5daccc2d3d12711d84bf598727a24e23afd69248c0f449c475accc40969e89388ebfdac92393d127b1d6b248e4587b15123ad663a48e4f449c359247e391a9e89388ec29ac92393d56711d6b248e4437a24e22f0d6b248e4f449c461ac923f1c9e89388eb591e8a393d12711d6b349985a70056e711d491c838d449c499ac8139169e89388eb9da492393802891d7ebc924606a2475acc755248e4f449c475acb93915de893898475248139380289386b2b924726a74e23ad649228e4e00a24e23a9221871a89388ebf5a09230380288d65ea48e4016a24e23ad65ca04e4f448eb59309239071e9f388eb5924722c3802893893bf524606
  | 6, 18 => 0xa24f23ad6491c8aef479c475ac9239069e89388ec250272303ce23ade6eb59247270054a7f1d6b248e4d529c475fa9239181e893897475accc393d123afd6b31d24727a24e23ad64d9c8b4e00a24e23ae7661c9a89388ebbdac92303d12711d88b5924727a24e23ad6491c844f449c3597a92391a9e893896c75ac92393d4a711d6b248e46d7005123ad6441c802d449c3597a923910de89388c3597a92393d12711d6b2d8e46a7a24e23ad6491c86ef56a24e23ad666169e89388eb5924722b3d12711d84a04e42f7a24e23b156b248e4f448ebb5acd0491c9e89388eb59247213bc75faf77935924727a24e23ae06b248e4f56a24e23ad65c9c9e89388eb599e92393d12711d6b330b4577
  | 6, 19 => 0xa2ce23afd6b248e4f449c47612b4409c9ea5388eb592481393802893884a04e4046a24e23ad650248e4e00a24e23ad63b1c9a89388eb59247b133d12711d6b2e4e4607aa4e23ad6491c8d4f449c475ac9239191e89386b30d7a92393d123b097935924727a24e23ad6441c8d4e009c474e42f0e0018014b9c475ac9221b00289388e90c5e1c6a24e23ad6441c886f449c475aca8491c9e89388ec61ac88393da6711d6b248e4437a24e23b0980204e4f449c475acb2491c9eb1449c4761281393d123ad65a2c524727a24e23ad65a248e4e00a24e23aaa39169a711d84b5998ca393d12711d7b248e4607a24e23ad766248e4f449c475accc5e969c01449c1c85e1c02300289386d358e42f6
  | 6, 20 => 0x51270d66616808c00a3ce23a9239071a711d8bc59ac92393ce23ad66531d24727a24e23ad6491c8c4f449ac75accc491c9c01449c359727202356e711d7eb5924727a24e248d6491c8aee00a24e23a7217871a711d6b2d16692393d12711d81bf524727004e23b09409c800d559c475ac92391b5e89388eb592472143d12711d753592472700512711d84a0486d449c475ac92399c9e89388eb595492393d12711d6b248e41b700512711d4d9c830d449c475accc30169e89388ec1dac92393d12711d8835924727a24e23ad65c9c8b4f449c401ac92391a9e89398eb592472083d7e89386b2f524727a24e23ad6491c87cf449c46200d6491c9e8d388eb5924720e3d4a711d6b248e4577
  | 6, 21 => 0xa24e23ad657248e4f388eb5924722612dc01449c2f55492393512711d84a04fe72700512711d6b330b4d609c475acd0491c9e89388eb592486393d3e711d6b34924727a24e23ad64f248e4e00a24e21ad6491c9a89388eb5968922bb80289386b30d246a6a24e23ad65b1c8bae00a24e23ad65c9c9a9f388eb59a092393d1271198c35924727a24e2471d6b248e4f449c475ac9239015c01449c476127e393512711d6b2c124727aace23ad649204e4f449c475ac922d099eab388eb592472343802711d6b330b4006a24e23b0e6b248e4f449c47612d66619dc01449c4761281393002711d6b2e4e4006a24e23b096b330e4e00a24e23ad65c90da89388eb91ac92393d12711d6b248e42a7
  | 6, 22 => 0x2ab388eb592472233da6711d6b24902727b4512711d84a04e4f539c47612d6491c9e89388eb0d4c92393d9e711d84b5924727
  | 7, 0 => 0xa24e23ad6662491c728005123ad649228e4017a24e23b186b248e460800512711d84b592472700512711d49204e46070000288d6491c808016a24e23ad6491c85e29800512711d66248e41c7a24e23ad668248e46d8a24e23ad666248e4608a24e23ad649228e4588b1512711d84b592472800512711d6b1c85e1c7a24e23ad6491c8d446800002a5388eb5924726a24e23ae76b248e45a8ae512711d7eb5924728a24e23ad6491c8d42f800512711d68248e4607005123ad66631d24727a24e23ad6491c8862f8a24e23b186b248e42f800512711d6b248e418700002891d491c838016005123ad6491c8c0017004e23b096b248e4007a24e23ad666248e42f8a24e23ad6491c8b458800512711d84b592443700512711d6b3512472700512711d81b5924727a24e23afd6b24910728
  | 7, 1 => 0x512711d6b248e458700512711d6b33124437a24e23ad66824902728a24e23ad649228e4438a24e23ad6491c8b45980051270d6491c88604700512711d6b248863c7ab512711d6b248e46d8a24e23ad66934124728a24e23b097eb5924728a24e23ad666249147280057289388eb58e42f700512711d7b3592472700512711d6b248e45270051270d666248e404700512711d84b5902727000023ad6491c802006a24e23ad649238e46a8ae512711d6b248e41c800002891d6b24886016a24e23ad649204e46d8a24e23ad649238e44380053e711d6b248e45a7004e23ad6663292472700512711d491c8d41c700512711d491c8861c7a24e23ad6491c8d4608a24e23af16b248e46a800512711d8c248e41c7a24e23ad6491c8c0438a5512711d6b248e42f8a24e23ad666248e45a8
  | 7, 2 => 0xb1512711d6b248e443800512711d6b33124727b1512711d8c3592472800512711d6b248863f700512711d84b58e42f7a24e23ade6b248e42f8ab512711d6b34924728b4512711d84b5924728a24e23ad6491c8da2f800512711d6b248e43c700512711d7eb5924607a24e23b096b248e41c8a24e23ad649204e4578a24e23ad6683392472800512711d6b248e4357ab512711d6b3412472800512711d73b5924727a24e23ad668248fc728ad512711d6b24914728004e23ad6491c8d400700512711d6b248d4437004e23ad6491c886007a24e23ad6692490272800002ab388eb5924726004e23b186b248e400700512711d6b1c85e2d700512711d8c359244370051271308eb5924727b3512711d7eb5924728a24e23ad6491c886418004e23ad666248e40070058a891d6b248e4017
  | 7, 3 => 0xa24e23ad6682491c72800512711d6b30d2472700512711d4da48e41c700512711d6b289244370051270d6491c8da04700512711d68248e41c7a24e23ad668248e46080051271276b248e4607a24e23ad649204e42f8a24e23ad6491c85e268a24e23afd6b248e46a80000289388eb5910726a24e23afd6b248e4438a24e23b09823592472800002d3388eb5924726a24e23b187eb5924728005123ad6491c83801700512711d6b248e43f7a24e23ad669248e42f8005127d1d6b248e45a7a24e23afd6b33124728a24e23ae16b248e443800512711d491c8da1c7a24e23ad668248e42f8a24e23ad6491c8da60800512711d6b248e4437a24e23ad661a4914728b1512711d6b248e46a80000289386b2f524726ab512711d6b24902728a24e23ad649204fc728005123afd6b248e4017
  | 7, 4 => 0x4e23ad668248e400700512711d491c838167b1512711d6b248e46d800512711d6b3412443700512711d6b289247270051270d669248e40470055a89388ea48e41c700512711d491c8381a7ab512711d6b248e4608ac512711d6b2490272800512711d6b248e41f700512711d6b330e42f700512711d6b2491e727004e23ad6491c8da00700512711d49204e41c7a24e23ad6491ece42f8a24e23ad669248e45a8a24e23ad6491c8c057800512711d6b248da43700512711d7eb5910727a24e23ad649204e4608a24e23ad66631d2472800512711d6b248e41e70053289388eb5924437aad12711d6b248e46a8a24e23ad666248e41c800512711d69248e41c7ab512711d6b248e42f800512711d84b591472700512711d6b248e4677a24e23ad669248e4608a24e23ad668248e45a8
  | 7, 5 => 0x512711d491c8c01c700512711d8bb592472700512711d6b2490272700512711d6b248e4267b1512711d6b249027280051271298eb5924727a24e23ad6491c8b42f8a24e23ad649238e42f80055a89388eb5924437b1512711d6b3492472800002891d7935924726a24e23afd6b248e46d800512711d8d3592472700512711d6b248e4707a24e23ad6491c8c02f8005123b096b248e4017b1512711d6b34124728004e23ad649204e40070055a89386b248e404700512711d6b248e40a700512711d6b24902437a24e23ad6491c8c04c8a24e23afd6b248e41080052a89388eb58e42f700512711d6b330e45a7004e23ad669248e400700512711d6f3592472700512711d6b3492443700512711d6b1c85e297ae512711d6b33124728a24e23ad65a249027280051270d649204e4047
  | 7, 6 => 0x2711d491c8380060000289388ea48861c6004e23ad6491c8c0007a24e23ad6491c8d4588ab512711d7eb592472800512711d6b248c043700512711d6b2f524727a24e23ad649204fe72800002c3388eb592472600512711d49228e41c7000028938491c8380460051270d6491c8c004700512711d6b248f6727a24e23b177eb5924728a24e23afd6b24902728004e23ad6491c85e00700512711d6b248862f70051270d668248e46a700512711d6b248fc7270051271186b3412472700512711d6b248e41a700512711d491c8b41c700512711d49238e41c7a24e23b096b248e46a8a24e23ad6491c8c05a800512711d6b31524727a24e23ad649228e42f80051270fd75b5924727a24e23b096b248e4438a24e23b1884b59247280051270d6491c85e04700512711d6b248e4577
  | 7, 7 => 0xa24e23b096b341247280058a89388eb5924437a24e23afd6b2491c728a24e23ad6491c85e1c8a24e23ad6491c8863f800512711d6b2d124727a24e23b096b248e40a80058a89386b248e4047a24e23b096b248e46d800512711d803592472700002711d6b24886006a24e23ad6491c8d4438a24e23b186b248e443800512711d6b248864170000289388ea48e41c6b1512711d6b248e45a8b1512711d6b2491c72800512711d6b248e46070000270d6491c808006ae512711d6b341247280000289386b24886046a24e23ad6491c8863c8b1512711d6b248e4608a9512711d6b248e460800512711d6b248e4467a24e23ad6491c85e2c800556711d6b248e46a7005123ad6491c8d401700512711d6b248e42f700512711d491d4e41c7005123ad6491c886017a24e23b096b248e4678
  | 7, 8 => 0xa24e23ad6491c8d4688a24e23ad649204e4438a24e23b186b24902728a24e23b096b248e46080000289388eb59985a60055a891d6b248e40170000289388eb5972726a24e23ad649228e4318a24e23ad649204e4358a24e23afd75b5924728005123ad649204e4017a24e23ad6491c8da6a80000289388ec2502726a24e23ad6491c8da4380057289388ea48e41c7a6512711d6b248e4438a24e23ad6491c85e2d8a24e23b016b3412472800512711d84b599872700512711d8cb592472700512711d7a35924727ab512711d84b59247280000289388e9c85e1c6ae512711d6b248e42f800512711d82b592472700512711d6b2a924727a24e23b1784b5924728a24e23b096b24902728a24e23afd6b24914728a24e23b096b349247280000289388eb592443600512711d6b2e4e4607
  | 7, 9 => 0x51271096b248e4047ab512711d6b248e46a8ab512711d6b248e4438ab512711d8c35924728a24e23b098035924728a24e23ad649204e46a8
  | 8, 0 => 0xa24e23ad6491c9ac5449c475ac92393802711d6b248e400600512711d6b24886c00a24e1ac9239011801449c47524720e3512711d6b248e4607a24e23ad6491c85ef56a24e23ad6491c9e89388eb592481393d12711d6b34924727a24e23ad668248e4f449c475ac92391b5e89388eb592472353d12711d6b248e4437a24e23b186b248e4f449c475accc491c9c01448eb59247200b512711d84b5924727
  | 9, 0 => 0x289388eb5924726
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xfd4bb4f2ed6b1645c4d5a9d6b052045e52aa171a4778883c34a1df782d02e532
  | 4, 0 => 0x91d7fdc89103e62c84e8e04f8494773e7e8947cc7c62653c76c1f62274eebc8973ba1df672b32aa07264e2736b7a6bc667a5085767a452b66783f37260fba8255ece79365978c66157c6e1c156288bbf560776da517c3cd74d771a144b7d72674b0a33a849d4bdbf49b4dc4a497f047f487d29e646a21d9d46691ab846600a4a461df5e03ff60c453defbb3d3d8b20a43c6ed5ab3b17b6bc3ae917e839eacc443705fe4c34edde2c315dfd0a3001ac952f70d1dd2c8af58929c1de552580f194255d2043253c0b5e20108eef1b0205131327e4a0128eb87e1152e4de0f0a21e10dcb171b0bb4be7a0ab458890837295e078e091b06a98ce10515158803aa6e37
  | 4, 1 => 0xffb96c9ef0917010eff6dcd7e35a44bfe26fa468e082a74fdc782029d8c445d2d8014098d72d14e1cf6f08d8ced69f47ce3c0c0ec352a0b1b8741c5ab40cdf93b2ff8458b0057981afcf08b4acb54f58aa2e999aa3f076e2a355e3a9a32cf205a0ed790d98dc4f7f9660942b
  | 5, 0 => 0x115254341137088f11313f4f11262a2310e052a910de1c960fae748a0f7cb39d0f29da8e0f21f2280f160af90ef591550eb5526e0eae9dbc0e9325b50e9325600e7b77c00dfd84280dbe81c20d61f1de0d38eef00d2f7c260cd2deb40c4f693f0ba20ccb0ba1c41b0b5fa0b20b4fa4f50b0afabd0afffd4c0aca25810a935ee109da241b092e85af08ff630608d0dccb0844f777083efec20802169107ed527e07d836bb07b43bba078e091b07838de6070abc4907043c5706dc970205e0d1d6057de42604d1efb204982deb042c3387042a3520041b4a9f03ac145f03a847640385212d03674c88035725de02b387b002330a0f013b41dc00f11e5c00e155a0
  | 5, 1 => 0x2823c5dc27f992bb2714ad93263b8d432589a258250b94ad24d9d37124d14c1f24092a4123ccda672399b07122c7f611224e864e2246c9272190fb5f2121770520fe8a792099ff3d2080ef90202c1b631ec0a1451ead1e8b1e651b031e0fcc671d834b101d5330fb1d148e191cca53bb1ca1e3501c1b84481bcc67461baa50a21b7c3ca71b79a7e51a3767831991d8f619865737187ee885183c8e6d17fb1cfe1753292716e461be16c72d47167550cd15fe897415d96f80159a735f14acaff7146ca7261457d69f145465d714105972140d25c013f3752a138ff93b1364395d1312e00d12cee94712bf89ba12b341161253fe5c11f1033d11c7d56f11c75c15
  | 5, 2 => 0x3ff965eb3fa147f03f9412d33f47e8ee3eb4bd803e8b33ae3e3733f83e2e14ac3dd0c0123d5554723d1f9c7d3cd2b4b03cbf37ac3c6cf4893c0bc6b63c0aece73a128a18397e1cf7391bf2d63913e0373900aadd38a5d268389323b1385f156a3853c71438425d73373d38b336e9be9736c8686e36bc886d3639dd8b35e430fe345db02734377db8340ecf2533b40a5f33451a333332324432b4e43a3262bbf92f9041332f4bbf652ef6cc422edfb8932e8372a02cf327902c5c32f72c0fdb8f2bf9b2d32b914a4f2b60979b2b0265532a740d2b2a59c8b72a122ac229fd18c329f93a32297672d82938f3722915a62f28f0295928cf147428880dcc28423f55
  | 5, 3 => 0x5a4c9c0b59d1d3a859242dca58f1c7b758cb28d4585394f95703c9de569c4deb56173f6e55e56c2555dda8145596b6255573cf6a5519099054ea96fb54af4959544aadf3543ab5ef540f44295404b6e754033396532df93452d0746e51c7b40d50aec6f0500ec58f4f91a8f04f53e42b4f3dbdcd4ec8f1424df56cc64d697f274d04300c4c79b9474c6980464c681f394c07a14f4bf13bff4ba5fb694b1d9f624ac56df34aa6c43e49f19f7249d1fe7b49b4dc4a494855d34931c6e348c01473481f360f45dcbd7845652e8f451fd15344febc6e44a24804445fca0843f49466439c9c844331c7cf42fdd12a42f65b6a42caba1a42160856412c917640614201
  | 5, 4 => 0x80a3843e803577f77f5c6c8d7eeadf4c7dedc32b7cd1291d7c7166e57b3202be7a4e815079bb9cdc79000f8178efca0c7877cb6477c1da20777f419c7725062e76375d9275e2f48174cb80b573fa536a732f345b72fd406f71a0b071719476296eae68796e86fbf56e6ea7426ca015d86ad9ff146ad8c7156a3e33dc6a091d0069e7f28669ca32ae680f36296803a06367c893e367c8639e6777d05f673b67a866e61c0366ca16d3669e361d664492f865932ac763dd6372634bdb0261bf791b61a50a60613ba4df60e664ba5ffdd6d35fdcc1ee5fca674a5f61eb3f5ee80dbc5e8808b35e60ea9f5e3a964b5d88692b5d52cb5a5b5647005aeef1a85ad5c509
  | 5, 5 => 0xaebd2d87add0a317aceb5639ac5a04aaac320286ab895602ab7c41eeaa7d6a82aa08c7eba9be1b10a931f613a8a39a52a8682a99a81aca12a78fad4fa586ad6ca355e3a9a1a0feffa13f6527a0a5b0159f516def9b1678269aafbf139a8771b99a44303499819c099920d66a9867b0c1982e0e3597cd1d889780d1e397635f6096e9b3ec964843ac9646e28c95b60e0594c7ebea94a460ec9442e66b93565bfb91d28b558fbe973f8eb8be7a8dede37d8ccfaa688cc7e9978c5795ac8aa0ee3c8a45e51989ff06af893a6a0d8935d4b788e2722b87e990d687bffa6a874769d386fc9c7d8637aa6d85ba5c1b84ba60118401dd1d82d33cfd828b4d2381fc931a
  | 5, 6 => 0xfd221569f98e19a4f46fe28df2f6cde3f2b7638ff11cf62cf044e533eff6dcd7ee785e4eecf4231aec762933ea1e3b56e9a2df15e913a6c8e8a9d0d6e6a9f43ae624d7eee5616155e3b47cd8e20ee792dffeda88df3245dedd6f2043dcebc103d963c524d91bbb31d85453f9d69fffddd5c564d3d4bfee70d30ec236d217697ad0de9307cfe4987dce535868ce3c0c0ece1df03fcdaf9775ca12c315c7cc9024c67bbe49c621762cc5a46dc5c55656b0c500cb13c43b3dadc079d0b5bba34879ba14249eb9cbee42b79a09d4b624cbcbb5bc6ca6b4ca9a19b33d50c2b2f29652b2e2da50b2a85551b18687fcb1631dc1b127f439b09dd77db065cf3faebf0c48
  | 5, 7 => 0xff49d80ffea5474afe0260a3
  | 6, 0 => 0xf6313a40f1fee770ef13cb20ed404a70e92c41a0e7b77c00e7476ce0e7201240e6444e20e48d55e0e1586fb0de7baad0dc8b2e30c451aa50c15456a0ba20ccb0b341a980b3062dd0afffd4c0ae3cfdd0ae322ee0a265eef09dd8b1909c1d9a4098b9138097a0b16094228560920e12e090aca9a08f100a908d0dccb08bc5af8089b461307da635e07967f7a072c977b070abc49070879b206ce7f8006a5ae700642a0d00618d81f05f23d530580595b0560e9260538827204e7bd8604d3739604a59a1d03ca9b79039dd3310388882b02d4a97802d07892029cd0cc0285fcdf0209735101d662b10181e860013a73b1004999c8002884e30025fd800016056e
  | 6, 1 => 0x1cf2179c1ca168021c991a461be983421ba10eb31b5c5c721b4b8e9b1b40f3561b3a05ef1aed071a1a9b2f501a60b2661a5dae531a5bd1d31a4d7b7f1a008ecb18c3de6918b9e91117fb1cfe17fa76b617e76eed17c65a0817be47e817a3618316dc98ff16d5e09016d404101629db1d160a972015b251681581b5b5157367591568b4c0155a652b1512992c14e5030114e3211614cfae9914b780a9145dc1a41434ff10141b957014061cb713eec6ac13ca46191354cb3c134874a0133bf71c12d3e9c812b03fc511f9e7f211aef879115daa1d10dcc9f210da9f2e10c2031310b1117810a7624810902084104c75a2102f24140fa2e5ec0f8822520f7baa53
  | 6, 2 => 0x2b224bab2aac93832a8f4f6f2a31bb422a1e04e229ad4f00294b47b3290701b328de1adb28b767ce28b3391f288704c02885284028637ef72853e85728426a12280bb8a827f0120727eaa3c327ea510627b4b74c2794186f27694fc3266f06a1265814c426575ec7263811df261fd178251eecd8250b94ad2505fc422505ef6c24285c8623e9018123de967923ab0c22238c690623559e4322bb46ef228e2a98227d8aef224e5344223185bc21fa460121918fcd218692c0205aa6fe2037a76a1fbdc3471f252db91f1e51611ed38a2d1ec0a1451e7479d71e7090421e698b381e293d751e0828901da202401d6054941d5fded71d44c8761d2b2cb51d02741c
  | 6, 3 => 0x3c49ec1a3c2d3ac23c0bc6b63bb739d83ba702243b5e73303b06bdde3a8cd1ef3a645d4f3a624b033a29bdca3a1dc8dd39d1fb2d39be11d7399b91be39913f6e394ddcd53900aadd38ead6e938a38491385304ff375695f83707e69136c52e7836af5c6b365724e4362c40153609744436032b5535cbebb23596bf16355cb3af34da6cbf3491b0843456cfd333daad2e33858935332dc2e63292bc6832781013326cd20a3259d9a23251b2f332385c8331f77c4331e2839931135dd7310e51b8310c156830ed3cd330e57f4a2fe4a8262fb9fe4a2f7228832f4bbf652eb9c3fe2e0d3f922d39f07e2d2545772c3b06e22bd3821f2bb67d402b8d80ab2b2ad902
  | 6, 4 => 0x4f39047f4f3319144f0556d84ed5cc314e53641e4e00b7264df4aa364d968a1d4d868ab94d1636ce4c9fff4b4bceed0d4b22ae974b1d9f624ac5183d4a6bf35c4a5a931e4a1cb00c4a15e53849a42d8a496b430c490b1b6c48ee8242488b0a49487bf0c6487a98a248772c394875294d47f9316447e46f2347c17193470dd7df46e4259946cff8f2464329cb462bf02546189a7e4490cc1144807b5143a441a1437e0cf14360d3ae434f2a9c433159e0431044fb4285ffc44222294b41f93ec6417aad8e414955a440a47d4a3f789db93f69247a3f5900103f0feb923edc756e3ed40dcd3eb212a73e15d5b13db69c7c3d0c88bb3cda3a7c3ca3c4483c60b257
  | 6, 5 => 0x633cf8d0631787d062d8939361edc28d61d7938361b5dc736187309c6155dfa3613485936067cf866055920b5febac955fce4bc45f352adb5f0014fd5ec6c5ab5eae8bab5ddfab505daba0fc5d4f0a2b5cc5ac185c130f4c5bf1dd975bc6bbe85b9ba6e75b7b2cb55b0d2d1a5af48b4d5add67665ac8d7035a395e995a2cd79559d144a8597343cc58c34d09589549c957fa397c57e1b8c3574e180f572b18c5571bc3635703c9de559cdaa9549b9192548864785476779e5454a003544c91725414fd1d5403339653f2e79953f20bb853e45bab53d5577453ce83c7534287e75317c0ec52d0746e52936a0e5260c7ac51de8a8851ab295b5093e7c95072d2e4
  | 6, 6 => 0x74cdb4727482654372f44fec72ae3ec3729bd03c725f8b9e72517418714ef3de710059e66f9645066f3a3df96f303eda6f1cadc06f0e17086e8f44396e4ccabd6e1cef1c6d4b44466d2c97616d014dcf6cc762f06ca015d86c88e5086c47f7246b9cbace6b902db86b881d766b76af786b57b44d6b116ae76b0e2ee56b0775b16ae6fa176a83e5ac6a3e33dc69b34b9b68f3d8c068ddd85068c9386068c67a0768bcd72167e5aa4a67d3ea3d67c8639e679ed5e8679c6bf3678d2c7a6786a825677aea9f672515ea66fa5c7466ec6b8d66b0ed506699c33666849191664aec18662d2b4c65f255ac64f5962964cb3bf364926d1a64090bb963bd833d636e543d
  | 6, 7 => 0x8a21358f8a2052f189e4d9c78987c185890f3e9988ead2d288a5556487fd89d187e5715087d35295873253d487048e2f8701be6086ef8ec786e070a886c41d018687e038862931da85c3b07385a7886e85658341855f3d05850dd41684f9decf84bafdfe8455e20884022d41826b6cee817e708a8147c06480f1fbe280cf9ac580af2ef880acbb72806c9cc8801c4edc7f71b60a7f62abfa7f4d80037ef1e3d37e76408e7df7cdf27dddddc57cc967947c255ec77b797bc37ad4e0ee7ab6824b7a7a5c907a63dbb87a45707a7881a7e87877cb64786519557859f26c77e6a99577dd975477bbc8927756bb9a76ff9873766460f1760f6e9175f430f075c66a62
  | 6, 8 => 0x9dc12bfa9db6ff7f9d952ff99d92370c9d5e197f9d3d69aa9cbc3bb09cadb1449c6bc42b9c46233e9c45c1ea9b5a6f6b9b24d4e39a8da440999984749972f1b5991b97a49912f51b98866745982e0e35981b25e497d8be7797d4569e97cd1d889798bf4c9775080c9746164197335ffb96e866bc95ad354995a7cc4595a1047395275f8a94d3623b94a460ec94612d409459e338945051b693f6b74d935aee77931deec7926e64079232944691fbefd291c68d1a91b5cdc89122da3a90e9e7798fa953d48f7f06178f454c648eac98368dbd44688dbac47c8d9907e28d8c75e98d05eb898c6950e38be065c78bd47d1e8bb909bb8b7dfbec8b60d9bb8ae8c6bb
  | 6, 9 => 0xbf7fbdadbf2a4afebf2969d8bf03eddebed50bd0be65ba48be53609bbe15b293be0b57a6bd9e1777bd573787bcb0d297bb323438bb3156d3baa8ea4bba3740f2ba1dbe07b9d8d324b979b53ab8a437a1b7d5b7eeb784b53bb771d190b6ec4baab651b871b624cbcbb6226033b4d6852cb41724f8b2fe2906b2249696b144d546b1402574b132719ab05d470daf874717af136fb2af05201daea69091adf33615ac76c3b2ab895602ab3354f0aa6deda4a990e945a9811008a951d4b2a8edbe8ea8e4842ba86c99d7a7c8910aa7b64c2aa72018c0a64002baa60b6e36a4559c6ea3564d92a31908f5a23f3d85a1f2594ea1bbdec29feaffcc9fb7d3179e2dc165
  | 6, 10 => 0xf3c77cb0f046ef45ecf4231aeceab420ec8e966cec6928bbead411dbea89f1e9ea30ab46ea1e3b56e83782b2e6918b60e6861053e639937ee471eeabe3e0e43ee3834075e2053ed1e106fa8adf137964ddba71afdd1b05d7dcedc91ddc1e1c8fdafee12ed9f84e19d88127f8d5c919a1d4e3cc9ed4cf03c0d3413fa1d31fcd53d3115c52d1f2a4d2cface678cf8cad2ccef2d6fdcd078d17ccbc5964ccaaf201cc4d8a27cba1d0b0cb6ff122cac64c69c810ae1bc77ec665c7719317c7710ea0c716983ac6a25f95c696e1f6c5368e4ec508eee0c46ab581c464eb76c45e46f7c2f1ab31c2660d64c25f037ac0e1018bc0e04ec0c0ad8e66c04b2e55c019c193
  | 6, 11 => 0xfd0783a7fb0439e5f9b08755f68f7f3ef58ae2c2f4156474
  | 7, 0 => 0x27aacb1027378b432723c0b42689e1a424c7acdb247a2c4b24615bf423cd29ad235948bf21c2df542134964021163dd4211258651fbdc3471f24e0e71c991a461c4db2ac1bc217c91ba2f99b1b539ccb1aca909d1aada1981a5dae5319e0ae961842def5172e68c416e7fbab16a5d842168a5ff715d3857a15caf9c6155a32b4155856341550a7c8152f7cad14fc8298141b95701340f26f121746ba11d91d6010e8156a107e3a16103d464f103b6d6a0fb9c2fe0f07c1cc0e7a969a0c7215fd0b1a61aa0ae0510c0a391a3d0a265eef09cbdadb0927d20e090aca9a05f52ee8049a4b9e048c08bb04768f770462e2c30391f2da028ea09a0217e1fb01a78559
  | 7, 1 => 0x532b28a952e204155207e9ee5203c47f509e83454fabefd54e510c8b4cabfabd4c2bdd1f4bf0c3524bd239524bceed0d4abdc3214a90e19b4a5566a74a19ba544a0d2136495cc4154861652a45799f20456877bd4535fcfb4352bfbe424961ec41f7dc743df766653b747f543a4ac7683a1dc8dd3a08d4f7398c0e79398489453936513738a21b013892486a37f2345737bebb7e372c28c3363e5d02362be1f535f031d535cbebb23491b084324b774531f693a2316f98ef30e57f4a302659c42fb9fe4a2fa993462eafba6a2e9b62b92da14cd82d86ec882d3bc3f22d0b9e712ce2e3bb2ca1b12d2be8cdda2b3d75ae2901bcac28ca8a2c2831a12427fd175b
  | 7, 2 => 0x80bbb6df80af2ef8805768a9801c4edc7b96537b7aaa315c783521947833451477ef71fb77cbdb86775ce56a76e21a1b7581eacf7572c1ca735928f6721219b671b3d8486fe6eecc6fdcc79f6f0e17086eecd8eb6e0874756dce67b56cb8be366c47f7246c1c76d76b57b44d6b2260f669050b2a674d8a8467008baf66da2e8f660473996597d591655aa831650a5db8636e543d630fb69a62910418615666f1613620ce5f4812415b9ba6e75b6453e75a1944c559ab4382598e6b08596d7c58594508675923df7958b12da1589549c9583387be57479f2d5718104b57154f9b56184d0b55f10fae55c3f313552e762f547cc2475476779e54690fc9532d0529
  | 7, 3 => 0xbbc8daa3b97cf07fb9252d5ab8cbfe8eb7ab950fb651b871b4620435b16a4623af6faa8caefd2561adcd8bd0ad5aad90aba22e92a9112974a8df97caa79f97f0a79dbb70a784b480a5bae174a5205cf9a4c0cb93a41abcaca2c39f52a0001d1e9fa47aa19f91ea6a9c6ee59c9c2173b49b7d09e19b2f5d339b0cfd8399ca64cb986f1ded9775080c97143aa3970e123b96205e75961a24c29618280594c0f4d191d72c86917213098f625db08e077a668d9907e28d758bb48d1dc5658b0c90048a127a2389ddd57988dd3b3b8825567b881f64928597af7d8595d2fd845fc9c3843ccc338418f561840f852084022d41834b539282a74ac581ffcfc78147c064
  | 7, 4 => 0xfb7f487ef8bd48e4f7a8d2b3f704c9e6f451128eefbaafd4eeee0742eea639a3ee0230d6ecd8a1adec8e966ce66f98d7e639937ee4c655b5e1945288dffc8c69dd6cffc7d97f048ad88127f8d86a8e59d78b074dd6ceb053d5b3ecbdd55c0072d4e3cc9ed2307b39cfc792a9ceadeee6cba1d0b0ca287964c8163fcbc696e1f6c6031c25c5ab55d6c5016d66c1e0dde1be3e05adbe15b293
  | 8, 0 => 0xcfa8956bcae7803dbf381b8ebe3e05adb62b5b51a8df97caa784b4809b7d09e1895a01b9805768a97c8cf0b47674ed766a1bbd5f3f0bdc963df766653d535d9838a21b012cbe2c8914fc8298
  | 9, 0 => 0xcfa8956b
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0x5127d2da20c1d6a003780e6a
  | 5, 0 => 0x15fb2c3b1585b3b815784c8f14fe276a14e2c499148d1a4c13d8283513bffee113bfcd9113a86f81132aff7712312537122a938b12214ec011b0828b11639b9e11524d9510abfe531054c2871037fbfa0fbd78170f8ef5010f39b1a20f0587b80efb71c00ec92ae00e8f1c1a0e80099c0e7a969a0e48d55e0def8a210d6fcdf20d4abbb90c42a8df0c21fec50c1d98810c16da310b0937100ac6531d0ab1b5ce0a5dad9409c3315109712324094253c7092dc85c08798d0807b99110071acb0406ce7f8006728d7b0516f7940408aaa603fd75fc03d21def03c377e103858c5f0366aa8a031e8b6c02bdc93d020f648c020deecb0120f4b300e3c9040060ee5b
  | 5, 1 => 0x2af01e882abe259a2a502a7f2a3db70929c32f502960a26728f590172880479227fd951d27a635e5277edf78272b8fde26b4628126a5d00c266d84f6262fad4525b85fbc24cb8d7f243f6a74242cf6cb23ce36b22386f1bb23181f322317c8c022bb46ef2156707820fe5607207dfae2205b68ab2039518b20202c7a1fd0bed01f7158741f3d06521ea7ae361ea64ceb1e08db1d1c86fb7c1c842ba71c67571b1bd9aa951babc4661ba7f5a71b97e1aa1b5c5c721b41e1151aec8e221aae5f2e1a5035671967e351190653ed18f85a8118e4c93e17f7d12c17e59eed17d4a99d1778ba5517314ee916ba8cf11656429416398f2a1631f88e1625fe8a161895cc
  | 5, 2 => 0x4228383941fdec1a41ae60fb40fca2e340542d63400163253fdf57b03f99b3d43e72fbaa3e1f36143dac482d3d3351033bda38f83b8c4dec3a8d5b553a491ee63a1dc8dd39fd5bcd39d77cb839911a47398b7c8539167a8938de392a38dc7381385304ff3794602f376b094536fe72c336cbe84c365105b236333695360bbbe335841cf334ffca7e34e34a1d33662f1833015e6232b2058c3289363c3270059e326de89231ce7333319818ac313f5d4130ff8dec3061a18f3054a3272f6b16f62f5bce202f27ac742ed688922eba12622e77bf102defa2642dca45fb2db17c522da892082d43d38d2d187fd32d0d80a22d0b9e712bb617b42b3916a42b224bab
  | 5, 3 => 0x60ed25be60e9a4a4604dc6925f79970b5eb05b475e6f0a4e5e5b35fe5cc40ec65cb53b685c2562735b53fb985ab5a4d15a45bc1c5980605d59497588589b78ff580bcc0f57ece0055790496657027702567055c3559e3f4e5560ca8c5522161054990a8b541ab55053e5a7b153e21e2253a8ab16530d93d252dea13b52cb780e52b640a0524ddad051f2d11e51e2c9fc51d0b6b7510520475037f5215009a0054fb80f374e686da34e66688a4e17fac74e1543274cee64ad4ca805474bceed0d4bc9ddda4b6010b14a94581b4a5566a749e415d249506a7648befdfe48b7ea3d47caf00646f76b1846c4866a4670d4ca46541f9644d9155f438d9b56434afdf1
  | 5, 4 => 0x8374b57b8348ce32826b6cee825c7dea8221ac5481c692b581bc83c2816af59a803e06dd7f5285807f0da3927eb158df7e1cddba7dcfa5a57dceee997da86e357c31e5957c2ef2eb7c22d0cf7b3e7a037adf7d26793e4856787f3470781d1a7d77dd9754775ce56a7702fb9976ea94ad74cfdba8746f42e0743efda2739ee2847251741872435abe719a19fa70f8e175701b575e700c65c16dd24b866d5e97c96cb024936bbbcb1a6b76af786b31a5cc694225cf68c1876d6891c955686b1ebf67cdd78e67b71359679ed5e867949ff7675005d566e21d736686f020650bdb82643af7a363feff0063bd833d635b707462d9edc362d2646d61ab54346195b564
  | 5, 5 => 0xaad8fbb8aa3422c4a8a8368fa889c744a793889ca72b826aa70e2a30a68d6daaa67d2607a52993dfa52634e7a4c840b8a33d54aca2f84f93a18faa10a143090fa08736d19f9eb8909eb618329c677e579ad21fae9acca48d99b5e48e9919344f98f0dafe981e8fcb97ef746597eecf4795b4127c95a10473945fecac94345ce3941bf45c941992fa9204edc991f8401a91d72c8691d4a7f791b5dca990c9523990073cd98f8cf75d8e5505798c5596f68bf61c458b60d9bb8ad7553989ea511b8992b038894f8c2a891b805d88b75f0f87c84324872adfc38703552286a78126866d6b9b85a7886e858dd894855059b184bafdfe848598c08459642683dd2318
  | 5, 6 => 0xe4f9f520e4c6ce1ce4b6c97ee453bdd0e36e58a9e2ccdcdde1e6bca9e106fa8ae01719a6dce9b00adb7a18badadd774cd9ceacced88127f8d6189dfcd1d5f38bd0ce175fd0bc5c0ed04328a4cfa8956bcddc68f5cd95f990cc819dcecc137a09cb9b27aeca8e36d8ca2c2e87ca03d13ac93ed6edc791cd44c74c29cac65a9ceac6249073c56d84dcc5075fb1c3ac8828c37217f5c067263dc061d518beded2c0be8a343bbe141ad5bd92e91bbd4f2e48bc7dc423bc05af52b9fb17c9b9bfbb8db8e9b076b8989789b84986d4b4be2adcb3c75130b352be63b28a09c9b280984cb22b5437b13b9211b0e72900b0c29d1fafb528d3af3c5ee1af136fb2ab34d0ff
  | 5, 7 => 0xffa0fa7bfb93bdedf9644a74f9625f7ef0e2ed4df0b139ebf0720a34eeace942ed9f60a9ec8e966ceb525c9fea9f2c8de92cf635e6d26617e6918b60e639937ee5598a89
  | 6, 0 => 0xbb3cc260af5c81d0ac6a1400aae30530a9b6c040a9ae0440a8da86b0a8ab27a0a6780aa0a4e9cf20a391a3d09f6f6d409ecfccf09df784709b9816c09b6762409aa57430992d96b098ba586098194e5093e70d908ee4f1a08edfa4408ac40640895da100864c2ff084113700829506c07cda0e8079bc42f0778a1ff07441b0a0704b7540676dc1c064ffeff060c4a4405f52ee805e58af1053cf46e05279c0b0516f79404a5d133048ab368045aa87d04399d6b040935cd0406d2f5040397f903e8dcb00334af610323d51002f956a602d227b7027afe0f0261ba530217e1fb020f648c01a2fd45019f4e65012a12a201266ff700c0044700a0d287007e7739
  | 6, 1 => 0x173d6165170dc68e16bc81af16a503d716699f561660172b160f925a15cfd2bb15a5e2b6159e19b014fc829814b6d07c148b17d81465cc2b14453ebf141b70d71416991013d8283513c5fe9c13bdcd3f13ae9219139772b7138e6457134c05d712d8779a129d5cd612947a3511e867ce11d3dcd811d00d5e115e33c41145c8d810b8a4e210af1a991039e5791035ff7c102553791016ebf00fdb3ce60fc720ed0f9c3bff0f8ef5010f8ddf780f80a4e70f43039c0f3e53360f1d3e510edc993a0ed7a1860e7a969a0e17c66c0dfcc01e0dd8c19e0dc61ea20d7e0c800d367cfb0cc07b5f0c9a67d30c92482b0c7116510c6cfacb0c22dc2e0beb93cd0bd54c28
  | 6, 2 => 0x20580444204a702b201676c42011c9611f46d7661f35f9fa1f353c741ea64ceb1e91f12d1e7aa7141e1718561dfc7e2a1dd515dd1db7cb501d972de61d81e9ce1d66eaac1d6468e21d2894211d25c9cc1d197a5f1d0dff241cfbc16e1cfa2c631c9592e31c6219b81c5e99581c3b5ff01c36a4041c231c161bfada681b9c33b31b7534bc1b539ccb1b3174fe1b1765bd1afe4d061af06d9c1aeaf9f61aae5f2e1a880dd81a605d741a444f721a3c42e31a2cd19a1a2c3c181a25ab131a10391719f89f1119e0ae9619a429e71980bb5519705aab19598984193fb1a8193e009719165a0f18e4c93e18c3b9c217bb76c51779535c1769d5b41758cf601753b1a3
  | 6, 3 => 0x2ccbf8e42cc3f4052cbe2c892cb5c7042cb21b732c4a547a2bb7dd3a2b6ca9a72ad0f4c42aa9d8ce2a6900362a663d502a196c6e29c32f5029283ef728c19da928be94e528b6b88c286da5df28562807284a8943281543d527f2237427ec854b27aacb10275339a12746c3ef274127a2271a872d270ba1da26f41f7926dca1a12609114925cb2cfb25bc734025b85fbc257eaee62547bba125133232247f100f244140b324218ce52408264623dfc8e023a99a0b230d16b422e7871c228b780d2272f3bb22690de72263462e22433d5021e8938a21e723ac21bac31121ba4a5921b436f1218e5e252172a7e121639352215025cc2095d2fc2074be17206d9d46
  | 6, 4 => 0x378d5e0d36d13773366955fa3655489a36336ce835ddba1e35d4642235d130d235848fde358073663545da45350ba52734d336b73495fbe333fc29d133ac42f9337ea08d33195f5e32e7e1e632cb99c032ad95ea32512de73200dc6231e0db0631ddd4b53186fec33174fe0e31640949316274c43135909a312858b331264743310485a930ff8dec30fcdc8a30d82c8d30ce495030c7592a30b76d203054a32730198d562fce29622fa17f0b2f93843f2f6eddd32f6bca732f1803462f0bbb7a2e9f2e102e833b262e8147f62e502a012e3f863a2e3119412de4c8832dc12d092d9ea5e32d8f5d722d8cacac2d3df6de2d395e9a2d2c948b2d0b9e712d0abf56
  | 6, 5 => 0x44f258db44ee3e7c44e2a66b4487e859447a58c54447bc8e43e696ca428bea88428ba23d41f889cc419be0544156e1414146cd0e4111a1cf40ea476940e5c19f40aa443640a4501e409da682408688bc3fefef3f3f4eceb93f4bcfdf3f2dc77e3f223a843f1bcc553f0bdc963ebb87cf3eba710f3ea8ce243e982afe3e5905f33e3117003e02cb953df766653dc5eaa83d852d2f3d6225413d535d983cbd81223c5a11463c15e2f93c14d45d3c0e03e23b60a8153b4f5d0a3b4d98103b1e42823af1ca203aa2045f3a741da53a70cfb239f9784c39472cd6390ee05538e4817238df6a5438d1fc4338a21b0138963a6238514b2237e77d1737bc008e37aa61ae
  | 6, 6 => 0x532a7dd852e2041552bf518752bd570b52b35c17528edc2452667467524583535244994c523837d251cf5e7f519f02505187f35b518616db5179e9f750f7bba850d22cf450ccf085506fc0234f444d534f3294f44f128e464ed0c6f94eb44f1c4e14cde94e1134a24e06de074da397d44d8014b24d747cc64d61baa54cf6531b4cc23ab94cabfabd4ca5b46c4c9055674c538d3d4c314ba74c1171794b8898d44b5a50f44b35721d4ae945a74a6ae4c14a2f5b39497870e2495cc41548e0a52b485167c94842b85a481921a8480f952847b1c37046f76b18465dbfbc464c22f04625440a461d3f2b45b7e5e94594517945799f2045549e194521b58845079c6f
  | 6, 7 => 0x6255d1f8624d13bf621470786195fc3e614c2556613460266119e6e660e9a4a45fe5b01b5f1da87a5ed89deb5e5a411a5e5655fa5dcb84495d6c75d45d56b7d55cff1db95cee15665cbf82e85ca5a1175c96d6ac5c302ca75bc508825b8f1bdc5b8a9dc55b5328bb5b156ff95a6b2e305a218fb459eead4659dc18ee59cb9be959835287597ea3c0593fcd1458e9350658c7d3bf58510d9057f4053e57b3810b5761ac695756f7af573bee89570e3d0d56f96c9656ebc82556a222225671322956519c31563e9ac45627785855836f8b55816ef054c8014854bbb5b254a152e95499e77d547cc24754292fc754162b4253e7210f53e4206453da8957533a42e8
  | 6, 8 => 0x743ddc8d731c419b72e8e11472d99ffa716313e870f2c7f6706295c4700ec67a700bff536fe5ad646fd4117c6fac9f736f88c37f6f4c225d6e983dda6e6a30bb6e5e67806dfc004b6d3f4a6c6cf73ac66cc8f08e6cb2c1206c35faa26c20c1696be26a916b8059556b654a006b58132e6b433c4c6b10be2d6ae4f9806acca5596a98954e6a90906f6a871c436a5417cf6a4001006a2ab86a6a23eca86a1bbd5f699f81a9695bd9c168f79a0268c1876d6887e438687fdf5967ef6325678a03376645086165a90e53650e2c8864ccd70264cc47b864826327645f61cb6400723f63fa3a1863e7d1f163b02810638406b263654bea6330d29862e8d92b6289f4fe
  | 6, 9 => 0x881e23b787a69fc68776917086975f0285e801ff85dffd2085a9ae87853344dd84ecfa7984700438845964268418f56183ec829c83d595f682b7ff5482b3b7fd82b2db91824bcf5281ffd98381e91bfa81c8076a81c7b56981ba158a81b0cde3818e67288092ba3080704255805768a9801fafc47f8ac0177f4b64047e20ce2a7e1b014a7dceee997dcb922b7d75e3657d3af7ae7d07cb3f7c9aedeb7c8cf0b47c5ae8e27c572e5e7c52636c7bf4d4287add35d07a92077a7a61edf8795043fa7925dc72790dcf47789b79c7777be2a8775ce56a7742c348773276ba76a8be567674ed7676272b9276056dfe75e8967e7587e429757ac6a974cfdba8749ddf65
  | 6, 10 => 0x966fd79c96182805960e596d95c783fe9575a15a9563f8989509fd2894bf7cc094bd02a79444049e94209e9393b3bc98936b33bf92d3fd489256bd8e90fd9a1a90706ada906ea8d5901e94089004df688fcf402c8fbc4cdf8fb96c858fb790058f7afdad8f7281108f625db08f50b8298ed5ff7f8eb9cd0c8ea4ff698e4c121b8e0e33e98e09e5698df548198dd8e7c18dd0e0628dc4abc88d9f40b38d9d64338d5cd3ec8d1617588d01722a8cd28bb58c2ff6838beed1ef8bd270d98b8c08b38b5b7f548b12aa7e8add73e78aa340e48a8960708a47092389dec16089afea5189a30056895dad30895a01b988efda8688dd3b3b88c3481588287ad5881f6492
  | 6, 11 => 0xab272a09ab21a01caad8fbb8aa517f77aa3b393fa9f20bf4a9b1da57a8df97caa8b2a579a820fbcca7f6a29ea7b0cd67a784b480a76afdc5a6a77566a66d48a7a5c0cc0aa58337afa4d2271ba4c0cb93a42176bea37d749ba37b4b2ba2cdcdc5a28e0d02a23a55d2a1f7c759a18956bda138a02fa08723afa077f5bba0149acc9f7c99429f01f9379ea22b7c9e70358b9d6019a79d5a63b39d4260b69cf4eece9c834e179c6ee59c9c5c23aa9bf60f4f9bc71a809baec8289b99f7b09b7d09e19b6588e29ae836359ad21fae9ab6669e9928237498877a9c98710d43986f1ded98484ae5982612a19815be6397e18d5597a74e5d9769eee69719bb9596c56dc8
  | 6, 12 => 0xbdc5275bbd561086bce403ccbc7dc423bc51ca1dbc3f2f0fbbd876a0bb38ed6dbb238017ba7bb932ba23c8d5b9da0a78b9b8add2b98090f8b94c2109b93c299eb8b16df6b8ad4035b8aa2341b852cb88b831fe6bb8002ed4b793a808b74452a8b7345bdfb7312804b66b601db6411968b62b5b51b5e2c7abb5bad579b53af5ddb50862f2b474dc87b3b1313db360d882b29c814ab1623461b14a2a15b13b9211b0e72900b0a7535ab0688196b04fcdb9b04153edb031611aaf6acd60af60607aaf307e62af0f667faefd2561aed75624aea143e2ae995e97ae993f03ae451084ae2e28aaae15749aadcd8bd0ad987a43ac2fd065abeef028ab968e7aab822e64
  | 6, 13 => 0xd8be6b39d84fb45ad824ce98d7f5289ad7844165d77d1990d74275cdd7105867d66c4f9ad5c38db8d55bad7ad4fa72a9d4a698e3d48a0b88d4532fc3d2c8c8acd2158bc8d1dc3e3cd169430fd050497fd04328a4cfa8956bcede3350ce5b6d44ce1b8ed0cd899ad0cd818fa4cd7e5c1fcca70b67cc6ab8adcba47763cb5d326ccb28650bcae7803dcae24279ca376afbca2c2e87c93ed6edc915d166c8dc9372c86d21ccc865ec06c82c02e8c823fe09c7fc1912c7aef078c75c1733c73de7b1c6aeaef2c47e25a8c322dbc6c2c0ce78c2a6cd0bc26ff5d3c1fbe8ecc184a276c0c75dd3bfb4c673bf948f3fbf3866b8bf381b8ebe68350bbe3e05adbdee3a7e
  | 6, 14 => 0xffa0fa7bfc4d8e6ff990c3fef95d05c1f93cbfdef6767269f52f2ec7f48c3e03f4004e32f3d4573ef28a7e43f18c99e4f0dff9a7f0d7f4c8f08e2aeef04d1209effeeb02efc1825cef1b2a60eb3796f6ea90790eea6c402ee7f35fece6bd0abfe6b505e0e4c88e9be4c6ce1ce453bdd0e429a0ace4122193e2f84d18e2bc9a33e283c2c2e1a82402e19b8ae3e141ded1e09feccbe0195314df929883df1f3d33de6e5be9de505390dd7f2b70dd6a0630dcf3ddbdda527fa4d9c94dc1
  | 7, 0 => 0x146e5e80145294bb1445069c140f9d04140a77c613cab113136b94371354aaf11302451c12f63c4f12ea2352125484a512388b191236ae991225ba79115e33c410bfae3a10b8a4e2101d3a670f796fce0efbb3fa0eba51a00eb775c50e565b420e1b49120d67fab20d64a54b0d5c927b0d1017560cf3474c0b14af7c0ae391f30aae305309df7847097467bc095ce55b0959a1a50945678308b0df5d0769cdfc07441b0a070d225306e278b305faf664053cf46e0531a68904fd6cfa04e87c6c040397f903fece1603d6c33f035208660343311c0289cdb30212166c01fd2b2b01b5409c01ae8c7d019c476b0154e7dc0118e3c00117074000bb2abb00ac046d
  | 7, 1 => 0x25c5de46258ea27c250ff98924c5d05b24b3dce62468d0ec2460cc0d2415e3a82407f3152407ec9423d6237e23a3a5fc23a07f7c2322f0e321bac31121528ca6213b6f8520abc4d2205e06041faddb081f9fb6df1f83644b1f311f8e1f1903f91eec17351e9ba8531e7aa7141e12eea51d37b7a41ce59a431c3b5ff01c141d3e1bf838291baa95681b9317901b8a2a4d1a961f371a90146c1a7ea15f1a3d44e21a3b68621a0998cb19fde80b19fa861019f2166a19da989219c12ac919b991e6190653ed18e805e51838d67517d2243b17c43f70177a4ac21753b1a3170018a816bc2f8e1650ef48163c1c4615614c441540d3d3152955fb15241335148d1f69
  | 7, 2 => 0x40c105964033f3fe3fdf57b03f66224c3f0bdc963eeffc463ec947343ebb87cf3dab0d2f3da01e793d852d2f3d535d983b73e32e3b2c79413b2584513b16091c3b0e043d39f5be6d3945774c393ea90938df6a5438c4180138c2f58238c100e6378ee36437879c2d364cef0f359e497235807366350d811334e7f35f3390d915335e77ad3292ef4b31bc3001313a101d312728c930bf5e38300c69d72f74af262e881a1a2e502a012e1edfad2e1b5ae12e197e612d7069392d582da42d14b3522cc3f4052cbe2c892ca63f0c2c1a9d712bfaa42a2b4103d02a9a458d2a8e400529a3747f2990563b293f624328b450fc279e57d527398efc26c3c81025e5d8d7
  | 7, 3 => 0x6445c178642be2e963ce944162c8ee09615ffbb6606232ad60102a775f7238585f6448e35f0768b55e299fea5e0eb51e5d6c75d45cf7b35c5cf6217b5cdea3a35c6a0eb85b874dfd5a31971d5a159d7e59432be759142bae58bb11285842ac4c5779a7a6566f9f48564437e7561f7379557be60f53166f2652fc287052cf681352a527535218855c51bb8bdc50e6186650bda2124fab0df14e0cc91d4ca22e004c8d24154c842c194c2bd51d4b8093f54a4b89eb4a12e8b2494998d7483af661480f952847f2955647d460f947b3efed472304f346ba763146a2f859461d3f2b45b3e13d44ea53fc44b5f7734434ee544409e00e42f569dd4251611041afc0ba
  | 7, 4 => 0x80748b738073d25b8061f16a7fd082a67fbb2f7a7fad04be7f8ac0177ef7ce697d9ceb1f7cd6994a7cabedf27c8cf0b47c5698d87b903e327b72f0ee7ad4609379df6cc778e987dc78e182fd780444db77686fb276f16ebb76cd15277674ed76751e579974fa9b1474cfdba874c3eeee74505ff374257c1474206dcf73595308731c419b723b43b771a9964371954080714e915771292cd26fff7d1a6f3b51976f19c0d76eb237db6e6a30bb6d9afaff6c309cb26b654a006a90906f6a1bbd5f69b4b93a696ef2ea68c1876d687fdf596874dd09680617af67fab31d67920816678a033767782b676776f33f67291f7766d189a2661d481d65f8ba8b65e13cb3
  | 7, 5 => 0xabd3fe29ab2ff55caa714b68a95cd537a8b8cc6aa8a659e5a76ebb37a5c0cc0aa1820ecda0ffb6dca07b0d599e79f8fc9c9efafb9bd9b6d89bbf56889b5deb559b0785c49ac540a79a68f4b69a49752499a56c5798239b5b9550522d94e333d794d9c97c94563c4c93c4133893abb7b992f8c69192af9d07929adf5e920b943a90f67cdc90c01966901e94088e5805318e4129088dddee3f8cc9780e8c4391f08c256f418be1e7878aa5454e8aa340e4898013da89772a62895a01b988fd897086a5c983864388d785dffd2085a7dfb98566d2c485556c218498ec8b84446c24840bef7a83280e8e82d91a5c81b0cde3818af42c818901a4814fc5a680cf1611
  | 7, 6 => 0xdca97768db9310bed901b070d814ac4ad7c6858cd6ed4a62d5f71a1bd5d8d431d5a19f98d5812c31d534cb64d50f9f4bd4a698e3d3aafc48d3951635d3031cfacfa8956bcd1a2824cbd726c7caef851ccae7803dca92ffd6c9ded86ac823fe09c731547dc704bb10c66dcc1ec49f9a55c47e25a8c33c0925c2d48db7c2188f7dc07a9346bf98b868bf948f3fbf381b8ebf3359f4bf0a15c2bed3f401be90e093be35702abde0396abc618abfba7bb932ba770660b8f21284b8edcf08b8970682b8702ec8b8002ed4b62b5b51b5e2c7abb3e770beb3c898adb0e72900ae993f03ae54ab61addd9b42ace8745aacddf064acb6a4c3ac98e26dac82b7f8ac2fd065
  | 7, 7 => 0xfff3a406fda47033fc8ffa02fc502465fbebf135fb30e247fb1262ccf992efc0f916b786f4e27a4df4bf708bf4a4bf11f312b3c0f2f6e39af2f01557f183bd92f0d7f4c8f089ccf1ed358844ebbcd77beb14b937ea6c402eea01d98ee942b3f2e854f989e844ca28e82e3dc1e7d8a75ee78a34f4e73053f7e6b505e0e68c4b2ae65701e8e5ac1078e4122193dfe60be4deec7391de12385bdcf547be
  | 8, 0 => 0xd4a698e3ac2fd065a5c0cc0a8e41290879df6cc778e182fd678a03373d852d2f3b0e043d358073662bfaa42a2460cc0d1e7aa7141225ba79
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x145300800008688000101100
  | 5, 0 => 0x82200000000100000000000c8104a40824020000000400000015204120000000001512148040064081a048020000000000004044000000001d304120000190206411008029840900d2440200a81024040000000000000008010c102a61024040000000a8a401010010510100000008812008090a42100904402000000000281200800004008100000004002022000000000a884090080000002208804040000000a9220101544c420000000008852108040000001d148020020880401481048080000000d1480202a49804014910080a9260100800c41040000000749100802884090100000000a899040000000004000000100000000
  | 5, 1 => 0x21220281200806a240100000000040000000400434402a26410021484200a4880403481048010a42101524c0200a6082404000000080062081d204120100000006004144040062081800000044290840085210800000000152041201a888040041100806a2201005148020100102202000000120a62100800000010020a20351100800000000080000002a48804004110080698409000000000100000007452008028a40100d2041201a608240400000002984090080000000a2900400000000080000000000411000000000800434405024010153081201a40824000000000e9820900544802002088040145200804000000180000003
  | 5, 2 => 0xa80824000031040c000000000000004a290040549100804000000000000000a89004034d100800000000080000003409004004110080a922010000000001000822008120080502401005444020200000006000000008220101000c8104a2900400411008000000001d44c82000020a20800000012984090080000003a890040349100800000000080000003000000080000000a8a4010100109101a60824010c300808000000051480200000000020000000c00000008010d100a890040144204802a24210080000001a21024020000000c00868805304120042908403491008021a62100d10812020000000951100800000000052440200
  | 5, 3 => 0xa210240400000000000000200109101000000040000000c0000001d108120000000002000000028a40100530812000000000151200800000000254081202000000094c10480a884090000000002a29004000000001000408805444020084908403491008040000001514c02010000000200000000000000051480200000000094c10480800000025244020140900402002044040000000d14c020100000008004144129a401000010810340900404411008000000000d10812000000000400000009024010100000003000822014910080aa240100a148420000000004000000100000002000c1104a608240081200804006408254041201
  | 5, 4 => 0xa881440144204802a02090100000003a4980400000000129020900544c0201a6880401452008040000000d4480200a61024044110080000000002148420042908403481048000000000a14842000000000800100408822010153480200002022000000000c000000080000004000000000000000a922010020480202a4082400000000010a42100a04802000000000751100800000000251081201a21024000000000400640818000000000000006000000040080880000000014090040000000010002088052041200a8980402000000080000000d44c4200001902094420480a902090100000003a8900402000000010a4210000000004
  | 5, 5 => 0x4411008029840900d1480200a8900402411008040000000520412000000000951320804000000053480201a89884000000000c0082880800000048288240200000004000000180000000000000074420480aa201100800000010021a2034420480800000020000000100000004812008028a4010000000004a888040000000012a220100800000010000000600420408822010052440200849024035020480800608820000000420880401452008010a42100d14802014090040349300802982090100108103a608240400000012a22010021484200a6082404411008069a2010100000001a48804034c104800000000200000001
  | 5, 6 => 0xa2900400000000080000001000000030021a203511008000000002214842000000000600000012a0409002148420200000004852108028840901514c020100000009513008040000001800000000000000000000002982090080000003a610240200000000000000200000001000000060000000c0000000d4081202a89804020000000ea0409015408120200000004003004080000000d44c0200000000028120080502401000000000000000009442048010a4210021484202000000090d310804000000251480200a6880401452008029060900d2041200a8900402000000100000001000000000000000600434406a24010080000000
  | 5, 7 => 0x100000004000000110a421000000000442908404852108000000000a1484202208804010d3208050a421010000000100000002001044028a4010000000001
  | 6, 0 => 0xc20000000004000508100000000000802040001840800010810000e101a210240200018408004008000081100000000020000000c0000002000061000020220000404400000508080084100a40824040000000000000018000a10000024200000084040000001800000040000000600008400000000200000000a608240149300806922010000000001000142020031040800000018000a1020000000200104400006208100000002a4082404000000000000002000000010000000800000006a260100d4041201001902060003840aa26210000085100000000000000000c00400810000000200000006001004040000002000c5101
  | 6, 1 => 0x18820600320404002088000041100000000040000000c008288080000004000000020040440000428802048020100000008000000080084880000000040010020000000008000000254440201000000080004840400808800000610000014200000084040000000000851000001c2000000000c00000000000000100000000000000100003081530412010000000200038400000108000041101a890040000000000006408080000000001802015020480a984090100109100000000060000001000000018001210200014200000000100001081000000030008020000310406982090000000003a60824020031040c000000080000004
  | 6, 2 => 0x3004080062080800411010021220200008408008288000000002002182040000000800000000000a1020000000000104400000000180000004a40824040000000c008488080000001000000060000000c008088000000003001882000000000c000000000000004000000060000000800208800000000000100204000084040000002000000034290840000000000000000080000000a61024034810480aa220100000c0102a8880400411008080064080800000030000000600104408004008051081201001082020000001292201010000000100014200000000100000000800801000010220000000000000000080000004
  | 6, 3 => 0x4000000080000000d2041201a48804000000000e90209010008110200100200002004080000001800c410200102204000000080000001000000030010220545200802884090051081200000000088120080000000020010c10200080200852108080020880800000040010a2040000000c00868800010d1000000000948104806a262100000000030010820000000006a0409000000000000000006000000000042080d44402010000000400008402a0209010000000400202202000000000000001800000010000000744204804000000080000003001902000000000a984090080040101000042015020480a984090100000003
  | 6, 4 => 0x80032040400408800000a100000000080021440298409008000000200000008000000029a40101514802024290840000018404000000000000001000000000000000c008688000085102001082020001840000030808000000400000008003204100000001800000030000000800204400000000200000004000000060000000400000008010d1000010220200000012a240101000000010000000600000000004288000000004000242000000000c00010801044020000000002000000040080880000000020018a20000000000000000180000003208804000000000c0000000800c41014290840400214408000000200101101
  | 6, 5 => 0x2182040004840800000018000000000000008000000110a4210000041100a29004000002840400000018000a101208804040000001000000020000000100000002000184000040080800000030018820600210405024010100006101000000074c1048080000000000000030000c20548104800000000021484200000000000000001000010800008110100000002000000040000000000000030000000800018406a020901000000032088040400000004000000180109100a29004040002840a92201010000a10000000006000284080000002000000040000000000000008002088000000003000802040000000c000000000041102
  | 6, 6 => 0xa4082400001044000000002001011000020a2020000000c8220100000c010200000000000000040000001514802000008020000310402922010054480200000822054420480800000018000e1010000000600000004006408253081202000000080000000c00050800000a1010000000400300400000000052440201000000020020040000408800000a101000000000000000a8a401000000000400200204002004040000001800851010000000200028404000108010440200002022020000000c0000000000000030020a200000000110a42100800000040000000800000010000000180000004000802020000000a922010100000001
  | 6, 7 => 0x8001044000005081000841020010a20400200400000000180000000001902014810480000010800008510040900402004204080000001530412000000c20000204400002088000000004000000080000000000000020000000400000000000000068a6010010440201000000040000000c000708080000004000822014910080400000020000000400004200000484048220100000c810200000008000084040060081000000010000000600404400000000000041102409004000000001000010810010c10200082202000000100000000d30412020000000000214400000000251480201000000094c204800004088000002100
  | 6, 8 => 0x4290840200000000000000080000003a6900400000000090a4210100109100a2102402000000080000001800000020020220000314400008488080000000a89904000032040000600810008010100000006004044000042080000000040000000800424404000000080040101000802040043440400000025448020000000004000000080000000000c110000000006003004040042880800000010000000000214404000000080000001000000080000001000000018000000242908404000000080000001544c02010010a200000000080009080001091010010a20400214400004208000000002000042000000000c0009080d3480201
  | 6, 9 => 0x4202000000108220101000000010020220000000000004008000085100000000084110080800000020004110000000008000000110a42100800841020000000200400408002088000000004000000040000000d0a42101000000010010a20000018400000000000084100001022020000000c008608100000001a2900404000000029820900000000010000000400204404002088000000001a81024055120080400000002148420000000000000000000000002000c01010000000600048408000000100000003000000068521080000620808000000000000000000000100000001800000020010220200000010000000000080100
  | 6, 10 => 0x8220000104400000000010440202001082040000000c00000000000000400210204003204080000000000000020018020200000008000108080000001a290040200000000000000100000001000000060032040c0020080000c41000020a20145200808000508000000004a60824040000000400640815108120000000006000000040005080000000020000000400008408002008100104102000000080000001000208808010d100a608240200000004006208080000004001802040000000800400800000000342908402000084080000001800000000021820400404400000000153041202001082000020040800000020000a100
  | 6, 11 => 0x2088040200000000000000100000000002022000000000400000008000a1000000000944204800000000180000000001002000000000c00000018000000100000002001044028a40100800021000019020551100800008288000000003000142020000000400000008000000000108201442048080001080000000010000420400000008000000100000002000000060000000400808800000e100a89884000040440000000018008510000000008000000100040880800061000018220351300804000000180101100000000080021040800000020000a102001082000000000400848800004010000000006000384090a4210090440201
  | 6, 12 => 0x40000000c000000000000004a29004020000000a982090100000002000000080000000c0042880530812000021a20000000000000308100000000a890040200214404000000100000003000000060000000c000000080000001a210240000214400008008100000002000000000000000400000020000000342908400000000100000001000061020000000000018404000000200000004000000040000000c0060081000841010010220000000010000000200080100000000040000000c0042880000811000000000885210804000000200000002000042000021440400010810010110000000000000284040062080d4440201
  | 6, 13 => 0x14200000000080060080800000030000000000200406a2601008000210100000002000184000000001000000040000000000000004000000210440201000000034910080400000010000a100000000060000000000000018000e102000000074420480800000010000000400108204000000100042080000841000000000200000008008688000108102000000080000000c82201000010810242908404002004000000002000000040000000600000000000000100000001000142040000000c004288051480200208804020000000800000020008110000080204002004080000001000000040000000400214400000108000000000
  | 6, 14 => 0x40000001801011000000000800404400004288000080102000000060000001000400810008010020880404000000100000002000841000000000550104808006008051081201a290040400000004000000080000003000000080000001000000018000000200000006000000080000001800000030018020200000000000108080000004000000000041440400090800000000200004200000000000064080a1484202a608240200000010006008000000000
  | 7, 0 => 0x210204000000040005080000021010010220000000010000000080100102000000040000840800400800000000300080200003104000000000000000000000c2020000000000000020000000200000000001044040005080000c81020010820400000004008488000080100000042040031040800000010000e102000000000000000c00000008000e1000000c20200038400000000080000001000000000031040800030800000a10200000006000284000007081000851020000000200000010004008000000002000000080000000400420810010010200024200000000100000001800061000008020400000004000108000081101
  | 7, 1 => 0x2102040000000000090800000000300000000000000080000000800021000001c20200000004000000000084101000000000032040400000008000a10100000004003204040000002000c8102000000040000001000000008008410000102200000000000000001000000000000c2040000840800000020008410100000004000000000000000000121000000420000008400000108000040101000000020000000400000018008510200000000000000000064080800000020000000000320408004208100000003001882000000001000000020000000100014202000000000000001000801010008220000104400006008080000000
  | 7, 2 => 0x142040000000400000000008010200000000002104040003080800000030000000000104408000000080000000000000020000000400000008000000400000000003104080000000800000000000000000424404000000180081100000000020000000c00000010000000000000000003204040003080001011010000c20400000008000908100000004001022040042440000000018000a100000000080000000800000018004010200208204000184000000001800121010000000400000004008088080002101000000000020440800050810008410100004200002104080040081000000010000000000424400000000080000000
  | 7, 3 => 0x1802040041440000428810000000200000000000384040000001001011010001c204000000000040881000000010000000400000000004208000084100000000060031040400000020000610100000002003204000001080800061000010a20000210404000000180002102000000060002840400000000000a100000000020002840800400808000000200100204000000040007081000000020019020200000000000508080000004001022020002840800050800000000100000006000000080040880000000020000c204003004000060080000000040000c2020000000c000308100000002000000000000840800000000000a102
  | 7, 4 => 0x42000000000c004288000000000001022020000840000000018000a1010010020200008404000000180000001000000020004840800000000008510000000002000000080000001000061000000000600000000006008080000000002122020000000c00000000000e1010010220400018408000000100000001000000000000000c0000001800061010010a2000000000400000020000e10000200204000284080000000000000020020a202000000040000001000000010010a20400048404000000080000004000042020000001000400810000000200000004000284040001081000000000000000600200404008088000101100
  | 7, 5 => 0x42020000000400000000000210000000000002004000084880000000010000000400424404000308100041100000042040000000000090800000000000102202000084000000000800021000000000000038400000908080000002000000000000840400600810000000200000004000084080020080800000010000000600000010000000100000002000000020030040800010810000e101002182040000001000000018000000300000004000000100000001000c41000010220200000000000000000081102000142000021040800000010000000400100200000000080042880800000010021020400000000000000200000001
  | 7, 6 => 0x10820000000004000108080000000000000020030040800090810000210200000004003004000086081000841020000000000028400004288080000000000000000000000400808800000000400000004000000100000001800000040000000200214404000000080012102000000060000840800420800000000000000002000000000000001000000020010a202003204000000000800000030010a2040000000000000000000000300000004000000000080081000000010010a2000000000c000000000000001001022040000000800000010000000400000006000284080060080800851020000000000300400004008100000000
  | 7, 7 => 0x84000060080800021010000000400000004008208100000001000000040000000400000010000000200000006000000040000002000000040010a200000000100000000000000030010820000214404000000080080100001802020000000c006008100002101000000040000000400010810000000400218204004304080080880000000030000000600000008000000100000003
  | 8, 0 => 0x100000000000000020000000400000008000000200000004000000040000000000000000000000000000008000000100000000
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
def facts : List SliceFact := [(Restriction1.dom, Restriction1.roots, Restriction1.goal, 7), (Restriction3.dom, Restriction3.roots, Restriction3.goal, 7), (Restriction4.dom, Restriction4.roots, Restriction4.goal, 7), (Restriction8.dom, Restriction8.roots, Restriction8.goal, 6), (Restriction11.dom, Restriction11.roots, Restriction11.goal, 6)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 362, 9, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction1.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction3.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction4.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction8.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction11.lower⟩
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
private theorem tagChecked_360 : ∀ i, 360 ≤ i → i < 362 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 2 360 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 362 → dat.tagsOK i = true := (range_split (range_split (range_split (range_split tagChecked_0 (range_split tagChecked_12 tagChecked_24)) (range_split (range_split tagChecked_36 tagChecked_48) (range_split tagChecked_60 tagChecked_72))) (range_split (range_split (range_split tagChecked_84 tagChecked_96) (range_split tagChecked_108 tagChecked_120)) (range_split (range_split tagChecked_132 tagChecked_144) (range_split tagChecked_156 tagChecked_168)))) (range_split (range_split (range_split (range_split tagChecked_180 tagChecked_192) (range_split tagChecked_204 tagChecked_216)) (range_split (range_split tagChecked_228 tagChecked_240) (range_split tagChecked_252 tagChecked_264))) (range_split (range_split (range_split tagChecked_276 tagChecked_288) (range_split tagChecked_300 tagChecked_312)) (range_split (range_split tagChecked_324 tagChecked_336) (range_split tagChecked_348 tagChecked_360)))))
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
end Restriction12
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xeaaaaaaae8a8a8a8eaa8aaa8a8a8a8a8
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(340277174703306882242637262502835978240, 46, 62)]
theorem lower : Lower dom roots goal 11 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction12.lower)
end Top
def target (x : Fin 7 → Bool) : Bool := (311925503030045901455028890988182022312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.and, [3, 1]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [8, 4]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [14, 0]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [16, 15]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_114543

theorem PEqualNP.Outside.L_meta_114543 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 311925503030045901455028890988182022312 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 311925503030045901455028890988182022312 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 311925503030045901455028890988182022312 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (311925503030045901455028890988182022312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_114543.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 1]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [8, 4]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [14, 0]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [16, 15]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
