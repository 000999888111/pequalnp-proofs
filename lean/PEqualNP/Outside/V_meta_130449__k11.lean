import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130449__k11_aux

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

def dom_m0 : Nat := 0x55000000
def goal_m0 : Nat := 0x14000000
def roots_m0 : List Nat := [0x44000000,0x50000000]
namespace S_m0
def pairsG : List (Nat × Nat) := [(24,26),(24,28),(30,26),(30,28)]
def mpG : Nat := 0xf
def NN : Nat → Nat
  | 2 => 3
  | 3 => 1
  | _ => 0
def WT : Nat → Nat
  | 0 => 0x5000000000000001100000000000000500000000000000044000000
  | _ => 0
def WP1 : Nat → Nat
  | 0 => 0x30000000000000003000000000000000c000000000000000c
  | _ => 0
def WP2 : Nat → Nat
  | 0 => 0x5000000000000000a000000000000000a0000000000000005
  | _ => 0
def stateB : Nat → Nat → Nat
  | 2, 0 => 0x4022000032004002
  | 3, 0 => 0x4002
  | _, _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xda35828059305c3e53a06fcb
  | 3, 0 => 0x53a06fcb
  | _, _ => 0
def auxOK : Bool := mkAuxOK dom_m0 goal_m0 roots_m0 pairsG mpG WT WP1 WP2 stateB HT NN 4 32 64 24 2 0 1 3 noCut
def Z (s : Nat) := mkZ dom_m0 goal_m0 pairsG mpG WT WP1 WP2 stateB HT NN 4 32 64 24 2 0 noCut s
def okAll : Bool := auxOK && span (fun s => span (Z s) (NN s) 0) 4 0
theorem noCircuit (hAll : okAll = true) : Lower dom_m0 roots_m0 goal_m0 4 :=
  lower_from_mk (by decide) (by decide) (by decide) (bAndL (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 4 0) hAll) (span_all_ok (bAndR (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 4 0) hAll)) noCut_sound
end S_m0
def dom_m1 : Nat := 0x50500000505
def goal_m1 : Nat := 0x40400000500
def roots_m1 : List Nat := [0x40400000404,0x50000000500,0x50500000000]
namespace S_m1
def pairsG : List (Nat × Nat) := [(0,8),(2,10),(2,34),(32,34),(40,8),(40,42),(0,10),(0,34),(2,8),(2,42),(32,8),(32,42),(40,10),(40,34),(0,42),(32,10)]
def mpG : Nat := 0xffff
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def WT : Nat → Nat
  | 0 => 0x5050000000000000500000005000000040400000404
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
  | 3, 0 => 0x8dccd20f
  | _, _ => 0
def auxOK : Bool := mkAuxOK dom_m1 goal_m1 roots_m1 pairsG mpG WT WP1 WP2 stateB HT NN 3 32 64 34 1 0 2 2 noCut
def Z (s : Nat) := mkZ dom_m1 goal_m1 pairsG mpG WT WP1 WP2 stateB HT NN 3 32 64 34 1 0 noCut s
def okAll : Bool := auxOK && span (fun s => span (Z s) (NN s) 0) 4 0
theorem noCircuit (hAll : okAll = true) : Lower dom_m1 roots_m1 goal_m1 4 :=
  lower_from_mk (by decide) (by decide) (by decide) (bAndL (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 4 0) hAll) (span_all_ok (bAndR (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 4 0) hAll)) noCut_sound
end S_m1
def dom_m2 : Nat := 0x5050505
def goal_m2 : Nat := 0x4040500
def roots_m2 : List Nat := [0x4040404,0x5000500,0x5050000]
namespace S_m2
def pairsG : List (Nat × Nat) := [(0,8),(2,10),(2,18),(16,18),(24,8),(24,26),(0,10),(0,18),(2,8),(2,26),(16,8),(16,26),(24,10),(24,18),(0,26),(16,10)]
def mpG : Nat := 0xffff
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def WT : Nat → Nat
  | 0 => 0x505000000000000050005000000000004040404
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
  | 3, 0 => 0xa0272835
  | _, _ => 0
def auxOK : Bool := mkAuxOK dom_m2 goal_m2 roots_m2 pairsG mpG WT WP1 WP2 stateB HT NN 3 32 64 34 1 0 2 2 noCut
def Z (s : Nat) := mkZ dom_m2 goal_m2 pairsG mpG WT WP1 WP2 stateB HT NN 3 32 64 34 1 0 noCut s
def okAll : Bool := auxOK && span (fun s => span (Z s) (NN s) 0) 4 0
theorem noCircuit (hAll : okAll = true) : Lower dom_m2 roots_m2 goal_m2 4 :=
  lower_from_mk (by decide) (by decide) (by decide) (bAndL (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 4 0) hAll) (span_all_ok (bAndR (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 4 0) hAll)) noCut_sound
end S_m2
def dom_m3 : Nat := 0x505000005050
def goal_m3 : Nat := 0x504000001000
def roots_m3 : List Nat := [0x404000004040,0x500000005000,0x505000000000]
namespace S_m3
def pairsG : List (Nat × Nat) := [(4,12),(6,38),(14,12),(14,46),(36,38),(36,44),(4,38),(4,44),(6,12),(6,46),(14,38),(14,44),(36,12),(36,46),(4,46),(6,44)]
def mpG : Nat := 0xffff
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def WT : Nat → Nat
  | 0 => 0x50500000000000005000000050000000404000004040
  | _ => 0
def WP1 : Nat → Nat
  | 0 => 0x30300000000000000c0c0000000000008f0e
  | _ => 0
def WP2 : Nat → Nat
  | 0 => 0xeefa000000000000fbad000000000000665a
  | _ => 0
def stateB : Nat → Nat → Nat
  | 3, 0 => 0x2004003
  | _, _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xeab9d8f8
  | _, _ => 0
def auxOK : Bool := mkAuxOK dom_m3 goal_m3 roots_m3 pairsG mpG WT WP1 WP2 stateB HT NN 3 32 64 34 1 0 2 2 noCut
def Z (s : Nat) := mkZ dom_m3 goal_m3 pairsG mpG WT WP1 WP2 stateB HT NN 3 32 64 34 1 0 noCut s
def okAll : Bool := auxOK && span (fun s => span (Z s) (NN s) 0) 4 0
theorem noCircuit (hAll : okAll = true) : Lower dom_m3 roots_m3 goal_m3 4 :=
  lower_from_mk (by decide) (by decide) (by decide) (bAndL (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 4 0) hAll) (span_all_ok (bAndR (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 4 0) hAll)) noCut_sound
end S_m3
def dom_m4 : Nat := 0x550000005500
def goal_m4 : Nat := 0x540000001500
def roots_m4 : List Nat := [0x440000004400,0x500000005000,0x550000000000]
namespace S_m4
def pairsG : List (Nat × Nat) := [(14,10),(14,12),(14,46),(40,8),(40,42),(40,44),(14,8),(14,42),(14,44),(40,10),(40,12),(40,46)]
def mpG : Nat := 0xfff
def NN : Nat → Nat
  | 3 => 12
  | 4 => 13
  | 5 => 1
  | _ => 0
def WT : Nat → Nat
  | 0 => 0x550000005000000050000000000000005500000044000000440000000000000044000000400000005400000044000000500000004000000054000000500000005400000054000000400000004000000000000000550000000500000005000000110000001100000055000000000000005000000050000000440000004400
  | _ => 0
def WP1 : Nat → Nat
  | 0 => 0xfff00000000000000000000000000000fff000000000000000000000000000001c700000000000001c700000000000001c700000000000001c700000000000001c700000000000001c700000000000001c70000000000000e380000000000000e380000000000000e3800000000000001c700000000000001c7
  | _ => 0
def WP2 : Nat → Nat
  | 0 => 0xdb600000000000009240000000000000bb5000000000000089400000000000008940000000000000bb500000000000009240000000000000db60000000000000fb70000000000000804000000000000064b00000000000002d9000000000000056a00000000000009b40000000000000d260000000000000a95
  | _ => 0
def stateB : Nat → Nat → Nat
  | 3, 0 => 0x2020003000020040030000100c0530000202801300000010053000010000530000200c043000020040b300002004033000020240030000201c06300002000043
  | 4, 0 => 0x2004003008010000640340200400400001000053008010000c400801000054008070040040080100004403c0200400400002004033000020000430080100003400801038004
  | 5, 0 => 0x2004003
  | _, _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfe9076c2f319fd4cf022102ec12b4506b0af87f69596799068bea2505bca64a44da593ea1c022906166b73df0e330bb2
  | 4, 0 => 0xf319fd4cb5c6cf7daf99e4ec95967990843bfd126ee026286d8ef2626a77de375c75f3bb4da593ea0e330bb20b311219022332ba
  | 5, 0 => 0xf319fd4c
  | _, _ => 0
def auxOK : Bool := mkAuxOK dom_m4 goal_m4 roots_m4 pairsG mpG WT WP1 WP2 stateB HT NN 16 32 64 44 4 0 2 4 noCut
def Z (s : Nat) := mkZ dom_m4 goal_m4 pairsG mpG WT WP1 WP2 stateB HT NN 16 32 64 44 4 0 noCut s
def okAll : Bool := auxOK && span (fun s => span (Z s) (NN s) 0) 6 0
theorem noCircuit (hAll : okAll = true) : Lower dom_m4 roots_m4 goal_m4 6 :=
  lower_from_mk (by decide) (by decide) (by decide) (bAndL (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 6 0) hAll) (span_all_ok (bAndR (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 6 0) hAll)) noCut_sound
end S_m4
def dom_m5 : Nat := 0x55005500
def goal_m5 : Nat := 0x14001500
def roots_m5 : List Nat := [0x44004400,0x50005000,0x55000000]
namespace S_m5
def pairsG : List (Nat × Nat) := [(14,10),(14,12),(24,8),(24,26),(24,28),(30,26),(30,28),(14,8),(14,26),(14,28),(24,10),(24,12),(30,10),(30,12),(30,8)]
def mpG : Nat := 0x7fff
def NN : Nat → Nat
  | 2 => 4
  | 3 => 28
  | 4 => 15
  | 5 => 1
  | _ => 0
def WT : Nat → Nat
  | 0 => 0x500000000000000044000000000000004400400000000000000005000000000050004000000000000000110000000000550054000000000054005400000000004000400000000000550040000000000050005500000000004400550000000000050000000000000011000000000000005500500000000000550044000000000000005500000000000500050000000000110011000000000055000000000000004400450000000000500051000000000044004400000000000500040000000000500050000000000011001000
  | _ => 0
def WP1 : Nat → Nat
  | 0 => 0x7060000000000000706000000000000073e3000000000000000000000000000073e300000000000000000000000000007fff00000000000073e300000000000073e30000000000007fff00000000000073e300000000000073e30000000000000c1c0000000000000c1c0000000000007fff0000000000007fff00000000000003830000000000000c1c0000000000000c1c0000000000007c7c00000000000073e300000000000073e300000000000073e30000000000000c1c00000000000073e30000000000000c1c
  | _ => 0
def WP2 : Nat → Nat
  | 0 => 0x250000000000000012800000000000001280000000000005485000000000000025000000000000068860000000000003f7b0000000000003f7b000000000000000000000000000003780000000000007ed70000000000007daf000000000000012800000000000002500000000000002b7a00000000000017790000000000007c8700000000000055ad0000000000006ad6000000000000037800000000000055ad0000000000006ad6000000000000152900000000000015290000000000002a520000000000002a52
  | _ => 0
def stateB : Nat → Nat → Nat
  | 2, 0 => 0x40020000000c0220000001003200000004052
  | 3, 0 => 0x100c143000010380330000100c0c30000a00c0830000a0040330000101c0c3000100040330000600c0830000a00407300006004033000030200d30000100c0d30000601c083000060040730000f0040330000b00c083
  | 3, 1 => 0xb004033000030200930000b0040730000100c093000060041730000100c1630000a054033000060481130000101c09300013004033000060540330000b004173
  | 4, 0 => 0xb00403301812004034018010640340000100c09302c060040340180100c1840180100c0940180100c0840000a0040330180100c1140180100c0740000600c083000060040330280600403400006004073
  | 5, 0 => 0x6004033
  | _, _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xf0afd855aba531f16fdaddfd26f728c7
  | 3, 0 => 0xfb795849e0bff497d8449272d6bd3594ce586fe3cd10b529c17170c2c00d0592b3886fbdae2cb6059a6355ce96206e3a943ddaa97e28eefd70acc08d64c233e95abf74e64d77fab640bb524b3db418f5378aaf0f33b159f22f0986d92506c7d61a7f531e107c941b0bd5ecc0057c174c
  | 4, 0 => 0xfb795849faf4bd9cf831289dd6bd3594d433a583c2d1fb12af7782ce65757fb15abf74e653c0aea043b23a173db418f533b159f23379c220107c941b
  | 5, 0 => 0x33b159f2
  | _, _ => 0
def auxOK : Bool := mkAuxOK dom_m5 goal_m5 roots_m5 pairsG mpG WT WP1 WP2 stateB HT NN 26 32 64 44 5 0 2 4 noCut
def Z (s : Nat) := mkZ dom_m5 goal_m5 pairsG mpG WT WP1 WP2 stateB HT NN 26 32 64 44 5 0 noCut s
def okAll : Bool := auxOK && span (fun s => span (Z s) (NN s) 0) 6 0
theorem noCircuit (hAll : okAll = true) : Lower dom_m5 roots_m5 goal_m5 6 :=
  lower_from_mk (by decide) (by decide) (by decide) (bAndL (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 6 0) hAll) (span_all_ok (bAndR (a := auxOK) (b := span (fun s => span (Z s) (NN s) 0) 6 0) hAll)) noCut_sound
end S_m5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem base23_ok_all : S_m0.okAll && S_m1.okAll && S_m2.okAll && S_m3.okAll && S_m4.okAll && S_m5.okAll = true := by decide +kernel
theorem low_m0 : Lower dom_m0 roots_m0 goal_m0 4 := S_m0.noCircuit (bAndL (bAndL (bAndL (bAndL (bAndL base23_ok_all)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_m1 : Lower dom_m1 roots_m1 goal_m1 4 := S_m1.noCircuit (bAndR (bAndL (bAndL (bAndL (bAndL base23_ok_all)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_m2 : Lower dom_m2 roots_m2 goal_m2 4 := S_m2.noCircuit (bAndR (bAndL (bAndL (bAndL base23_ok_all))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_m3 : Lower dom_m3 roots_m3 goal_m3 4 := S_m3.noCircuit (bAndR (bAndL (bAndL base23_ok_all)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_m4 : Lower dom_m4 roots_m4 goal_m4 6 := S_m4.noCircuit (bAndR (bAndL base23_ok_all))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_m5 : Lower dom_m5 roots_m5 goal_m5 6 := S_m5.noCircuit (bAndR base23_ok_all)
def dom_m6 : Nat := 0x5500000055000000
def goal_m6 : Nat := 0x5400000014000000
def roots_m6 : List Nat := [0x4400000044000000,0x5000000050000000,0x5500000000000000]
theorem low_m6 : Lower dom_m6 roots_m6 goal_m6 5 :=
  lower_slice (dSub := dom_m0) (TSub := goal_m0) (rootsSub := roots_m0) (L := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [(0x5500000000000000,62,30)] (by decide) (by decide) low_m0
def dom_m7 : Nat := 0x55550000
def goal_m7 : Nat := 0x14040000
def roots_m7 : List Nat := [0x44440000,0x50500000,0x55000000]
theorem low_m7 : Lower dom_m7 roots_m7 goal_m7 5 :=
  lower_slice (dSub := dom_m0) (TSub := goal_m0) (rootsSub := roots_m0) (L := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [(0x55000000,20,28)] (by decide) (by decide) low_m0
def dom_m8 : Nat := 0x505050505050505
def goal_m8 : Nat := 0x404040404040500
def roots_m8 : List Nat := [0x404040404040404,0x500050005000500,0x505000005050000,0x505050500000000]
theorem low_m8 : Lower dom_m8 roots_m8 goal_m8 5 :=
  lower_slice (dSub := dom_m1) (TSub := goal_m1) (rootsSub := roots_m1) (L := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [(0x505000005050000,18,2)] (by decide) (by decide) low_m1
def dom_m9 : Nat := 0x5555000055550000
def goal_m9 : Nat := 0x5444000014040000
def roots_m9 : List Nat := [0x4444000044440000,0x5050000050500000,0x5500000055000000,0x5555000000000000]
theorem low_m9 : Lower dom_m9 roots_m9 goal_m9 6 :=
  lower_slice (dSub := dom_m6) (TSub := goal_m6) (rootsSub := roots_m6) (L := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [(0x5500000055000000,20,28)] (by decide) (by decide) low_m6
def dom_m10 : Nat := 0x5500550055005500
def goal_m10 : Nat := 0x5400540014001500
def roots_m10 : List Nat := [0x4400440044004400,0x5000500050005000,0x5500000055000000,0x5500550000000000]
namespace S_m10
def pairsG : List (Nat × Nat) := [(14,10),(14,12),(14,46),(24,8),(24,26),(24,28),(30,26),(30,28),(30,62),(40,8),(40,42),(40,44),(56,58),(56,60),(14,8),(14,26),(14,28),(14,42),(14,44),(14,62),(24,10),(24,12),(24,58),(24,60),(30,10),(30,12),(30,46),(30,58),(30,60),(40,10),(40,12),(40,46),(40,58),(40,60),(56,8),(56,26),(56,28),(56,42),(56,44),(56,62),(14,58),(14,60),(24,42),(24,44),(24,62),(30,8),(30,42),(30,44),(40,26),(40,28),(40,62),(56,10),(56,12),(56,46),(24,46)]
def mpG : Nat := 0x7fffffffffffff
def NN : Nat → Nat
  | 3 => 4
  | 4 => 16
  | 5 => 34
  | 6 => 8
  | 7 => 1
  | _ => 0
def WT : Nat → Nat
  | 0 => 0x450045004500450004000400040004005100510051005100100010001000100055005400550054000100010001000100550040005500400040004000400040005400540054005400150015001500150005000400050004005500550004000400550044005500440011001000110010005500550010001000550000005500000055005500000000005500500055005000550055000500040005000500050005004400440044004400550055001100100050005000500050001100110011001100
  | _ => 0
def WP1 : Nat → Nat
  | 0 => 0x7fffffffffffff0000000000000000007fffffffffffff00000000000000000078fffc1ffff1ff007f1cffe0f03e380078fffc1ffff1ff0000e3001f0fc1c70000e3001f0fc1c7007f1cffe0f03e3800781cfc00f03038003f00ffe0003e000078fffc1ffff1ff00781cfc00f03038003f00ffe0003e000078fcfc1ff031f8003f00ffe0003e000078fffc1ffff1ff007f1cffe0f03e38007f1cffe0f03e380000e3001f0fc1c7007f1cffe0f03e380000e3001f0fc1c7007f1cffe0f03e38
  | _ => 0
def WP2 : Nat → Nat
  | 0 => 0x6d75adad5ad75d00094529295294510076bad6d6ad6bae00128a5252a528a2007fdffbffffbdf700002004000042080067139b9cc9b1f40064108084080104007fdffbffffbdf7001bef7f7bf7fefb0009452929529451006ddfebbddebd55006f57bbbddbb5f500128a5252a528a20076dff3deef3da60007139b18c9b1f00064dfe39cce3d0400779bdbdeedb9f6006ddfebbddebd550009652d2952d659006d55a9ad5a95550076dff3deef3da600769ad2d6ad29a60012aa5652a56aaa
  | _ => 0
def stateB : Nat → Nat → Nat
  | 3, 0 => 0x80100cc0000002004003000000140100cc000000500c043
  | 4, 0 => 0x70200f039000030080040340000702c0f04100001c0b0000440000700403035000024080040340000c0200301100001c0603c104000090200100100001c060000440000700c0403500001c080401240000704c0f04100001c0100c0a4000070440f04100001c010000a4
  | 5, 0 => 0x7018030110070200100c12501c0803c0104140704c0f00403501c08004000114070200100c16501c06004030014070200105c03501c0803c010014070440100c105000070200f0410070200104000501c0b0040301140001c0b00400400007020000110070200100c0e5
  | 5, 1 => 0x1c0803c030114070201700c04501c080040305140702c0100c10501c0800c100114070180100c045000070180100100001c0b00c04401c08004000514070200f00c10501c0603c0100d4070201500403501c0b004030014070200300004501c060040304140702015004005
  | 5, 2 => 0x1c0800c0405940702c0f004035
  | 6, 0 => 0x70180100d0070200100c04500007020010010070200f00403501c080040304140001c0b00403400007020030110070200100c005
  | 7, 0 => 0x1c08004034
  | _, _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xdd831481be083a36a4bb12fe3e67be95
  | 4, 0 => 0xe7d618b3df3403b1bc3b83bdb1412032ac3ad60894de3b1778e0af4876acf72e756360cc6bb293a345e7819f3a763cc532ea7f0f24e6caa207f8c64b056bf057
  | 5, 0 => 0xfb8606c8f389d0d5f30e8d41efa5b1b9ebee212bda5e9cead9e35956d66be4f0d205e80cd0bbfa7dcc7346e0b172b8acadfb4446ab4cf64ba6f398b5a678552194d0105b8bd21c008b2d6dee71c489dd6d520b946a38cc276257a80961d95b3161650c2655f9062239e7075f261bdf782213949220bbd3741bfa717f1794749b1719310705f931e0
  | 6, 0 => 0xf180c25781d282547d6c85705961e1aa4036adbf370f4ee636940b520ccba98a
  | 7, 0 => 0x9ce75fbb
  | _, _ => 0
def CV1 : Nat → Nat
  | 0 => 0x2c8610000069062c90624c00300000881a1600a164002a8862000000000025162f00016c1a300000541a1d00a1e81a2081a1100a10000068003201a19c003000001c1a3e00a39c001bc0a2f000101062ac1a130001b80017c0a100000a8003d00a1c40a1a4862b01a1980a1901a2650626c1a2f8002291620000068001148223400100002341a1641a2e4001cc1a200000b80030000040003280a1
  | 1 => 0x501a2000002c002000006d062b000200000981a3981a2fc00300000fc003581a1d81a1cc0a130003680034c0030000008822ac0a2600a38c0a300000d40a2000000c0a17c1a18c822b00a2501a3e01a1d01a1dc002a800380003cc002480a1ac003481a1c80a2000000000000000380a1d0002d40031c0a10000000000f40010000000000841a1c0003000007506200000e8002b916258003440018c1a13c001
  | 2 => 0x38001300a1741a2a40a2dc0a140862c8001441a3d8001440a200000ec001cc0a1480a2681a2c41a2ec0014000121162000001000100000041a11082120862801a25000100000b40a218003740038c003000000000038002cc002580a231162f0001500a1481a2f800100000001a2d0002b0001f8862b40a3f00a10c0a2811626c001c81a17c003940a2c40a200003f80a3dc0a3381a3801a10000068002
  | _ => 0
def CV2 : Nat → Nat
  | 0 => 0x6c0084802e80018081ec0084802000000000540114182980104182b80018081f400848026000180826c0018081980114082e00018082000000000f40084801e00104082
  | _ => 0
def checkCutByIdx (s : Nat) (ws : List Nat) (ci p bits : Nat) : Bool :=
  match ci with
  | 0 => false
  | 1 => checkCutK dom_m4 roots_m4 6 s ws p bits
  | 2 => checkCutK dom_m5 roots_m5 6 s ws p bits
  | 3 => checkCutK dom_m6 roots_m6 5 s ws p bits
  | _ => false
theorem checkCutByIdx_sound {u ys ci p bits} (hc : checkCutByIdx u ys ci p bits = true) : ¬ RunD dom_m10 (goal_m10 &&& dom_m10) u ys := by
  unfold checkCutByIdx at hc; split at hc
  · contradiction
  · exact checkCutK_sound (by decide) low_m4 hc
  · exact checkCutK_sound (by decide) low_m5 hc
  · exact checkCutK_sound (by decide) low_m6 hc
  · contradiction
def cutHitH : Nat → Nat → List Nat → Bool := probe0123 checkCutByIdx CV1 191 CV2 17
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_m10 (goal_m10 &&& dom_m10) u ys :=
  probe0123_sound (fun _ _ _ hc => checkCutByIdx_sound hc) h
def auxOK : Bool := mkAuxOK dom_m10 goal_m10 roots_m10 pairsG mpG WT WP1 WP2 stateB HT NN 24 32 64 54 6 0 3 5 cutHitH
def Z (s : Nat) := mkZ dom_m10 goal_m10 pairsG mpG WT WP1 WP2 stateB HT NN 24 32 64 54 6 0 cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem chk_0 : auxOK && span (Z 3) 4 0 && span (Z 4) 16 0 && span (Z 5) 34 0 && span (Z 6) 8 0 && span (Z 7) 1 0 = true := by decide +kernel
theorem aux_ok : auxOK = true := (bAndL (bAndL (bAndL (bAndL (bAndL chk_0)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z_3_0 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (bAndR (bAndL (bAndL (bAndL (bAndL chk_0)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z_4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (bAndR (bAndL (bAndL (bAndL chk_0))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z_5_0 : ∀ i, 0 ≤ i → i < 34 → Z 5 i = true := span_ok (bAndR (bAndL (bAndL chk_0)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z_6_0 : ∀ i, 0 ≤ i → i < 8 → Z 6 i = true := span_ok (bAndR (bAndL chk_0))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z_7_0 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (bAndR chk_0)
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
theorem noCircuit : Lower dom_m10 roots_m10 goal_m10 8 :=
  lower_from_mk (by decide) (by decide) (by decide) aux_ok checked cutHitH_sound
end S_m10
theorem low_m10 : Lower dom_m10 roots_m10 goal_m10 8 := S_m10.noCircuit
def dom_m11 : Nat := 0x555500005555
def goal_m11 : Nat := 0x544400001500
def roots_m11 : List Nat := [0x444400004444,0x505000005050,0x550000005500,0x555500000000]
namespace S_m11
def pairsG : List (Nat × Nat) := [(0,8),(2,10),(2,34),(4,12),(6,38),(14,10),(14,12),(14,46),(32,34),(36,38),(36,44),(40,8),(40,42),(40,44),(0,10),(0,12),(0,34),(2,8),(2,38),(2,42),(4,8),(4,38),(4,44),(6,10),(6,12),(6,34),(6,46),(14,8),(14,38),(14,42),(14,44),(32,8),(32,38),(32,42),(32,44),(36,12),(36,34),(36,46),(40,10),(40,12),(40,34),(40,46),(0,38),(0,42),(0,44),(2,12),(2,46),(4,10),(4,34),(4,46),(6,8),(6,42),(6,44),(14,34),(32,10),(32,12),(32,46),(36,8),(36,42),(40,38),(0,46),(2,44),(4,42),(36,10)]
def mpG : Nat := 0xffffffffffffffff
def NN : Nat → Nat
  | 4 => 14
  | 5 => 52
  | 6 => 12
  | 7 => 1
  | _ => 0
def WT : Nat → Nat
  | 0 => 0x5454000000000000555500004040000050500000555500000000000050500000444400005555000000000000444400005555000044440000545400005454000040400000404000005555000050500000555500001111000011110000000000005151000051510000101000001010000011110000151500005050000000000000444400000000000011000000550000000000000015150000444400004040000050000000550000004444000044440000505000004040000054540000505000005555000000000000111100001010000055550000101000005050000050500000550000005500000011110000111100000505000005050000000000005555
  | 1 => 0x54540000444400000000000011110000111100005555
  | _ => 0
def WP1 : Nat → Nat
  | 0 => 0x86000038000006008ffc03ffff803ff0f63ffc387fffc6ff403f80007ff000f8703ffc007fffc0ff203c60007f8e00f6affc63ffff8e3ff6e63fe0387ffe06fe003c00007f8000f0cfff83fffff03ff8dfc39fff8071ff098fc003ff80003f00dfff9ffffff1fff9c603803800700608ffc3ffff807fff0f86000038000006000000000000000000082003c0780038e07003fc00007fc00f003c00007f8000f000200000780000e0203c60007f8e00f6863c00387f8006f0c63f80387ff006f88fc003ff80003f00cfc383ff80703f08cfc383ff80703f08c63f80387ff006f8082003c0780038e0dfc39fff8071ff0939c07fc7800ff907703ffc007fffc0ff
  | 1 => 0xa63c60387f8e06f650039c000071c009ffffffffffffffff
  | _ => 0
def WP2 : Nat → Nat
  | 0 => 0x7d3b5f37766d37947d3b5f37766d3794bbd6f6edddf6eefb0080208801008048dfefeffbbfbfdbff8040804000804022fd7bdf7776ed77b6fdfbffff77edf7fe19024621142402907dbb7fbf776db7dc7fbf7fbfff7fbfdd20101004404024003b9676addd76aed92090308c4140a448a2d4b0ccc9d2ec6b39125625546426905d2b4f33362d1394a2d4b0ccc9d2ec6b82c4a0c88992c86b5d2b4f33362d1394b3d6f2eccdd2ecebdd6bcf7336ad53b639125625546426907dbb7fbf776db7dc7d3b5f37766d37942090308c4140a4487dbb7fbf776db7dc399276ad5564a6d8f7defaeeeddafceb2294308cc952ac49c66d8952aa9b592782c4a0c88992c86b
  | 1 => 0xfd7bdf7776ed77b60284208889128849a2d4b0ccc9d2ec6b
  | _ => 0
def stateB : Nat → Nat → Nat
  | 4, 0 => 0x70100a03900001c030400c40000500c0400900001c030240f40000700c0800900000c020040040000700c0401900001c03024024000030100c00100000c080280040000700c0404500000c090280040000402c0a00100700c040280d5
  | 5, 0 => 0x1c030280200540700c1301002500c04028000694030100a004005058030100a00141900c040280f501c030101b02940700c220100a50000700c0902900700c040281a5000030100200100700c1f0100a501c030100a03141600c040280f500c040280007141901c030100f5
  | 5, 1 => 0x580700c0400940700c0403c17501c030280f00541e01c030100a50000700c0403100700c04008005064030100a00140700c040281450000700c0802900000c0a00400401c030101000940700c0405c02501c030100a0814030101b02800501c030100f00941501c03010025
  | 5, 2 => 0x1c030100204940700c1801002501c030600a05d41901c030240a501c030100a08541501c030100a501c030100205141901c0301002501c030280100140001c0300801400c04028020014030740402800501c030200a03d4030600402800501c030100200541601c030400a5
  | 5, 3 => 0x640700c0a0054030101002800500c04028170014030100a03c005
  | 6, 0 => 0x1c030101002940700c0402817501c030100a03d40000c0402800401c030100a00940700c180100a50640700c0402940001c0302801401c030100a00541601c030100a501c030100a00140001c03010024
  | 7, 0 => 0x1c030100a4
  | _, _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf39df812e644f75fe302da84d9c8b8f7cb46c5aac8dc82d7b781d814954447a592f5b699782585cb576595cf422307c625df9b19210ad270
  | 5, 0 => 0xff9774c9fa9026d6f641ac95f1ffebf7eecb920cee2d2e2eea0cb4d4e3140d9cdecb6774d9ff6b71d07edac8bc558036b9b8b37db1c7aed2ad7b7aa5acb06d3ba1e237419b0bee4f90c55a618f2ac8998efcc7b28de75dc6886320697f2e749b7be0e2947676beea693440576648c6e46110b1c65ea66ef34db166b54962ec744712cc51456fda8745212bd644357f5543deaf1742a471813ecb9c353da41a823bdb87d337dead432e5b06822b78b9d32b0e33c127b6c8301b647a6015a033c60df7e2d90a85f4bf0882c6ea00d9f188
  | 6, 0 => 0xe37b52d1df2cd890daeb17f2b12e667c9666a6a083f71a4a521f6c5247919aee268f467d24c6b3ce0c40ab06044fa65b
  | 7, 0 => 0x9a199277
  | _, _ => 0
def CV1 : Nat → Nat
  | 0 => 0x78003800020000044002b80a178003e80010000029021882a1b0002a8003011611c00124002000002800390003a1061940038c0027000100000600a1b00a1bc00398001c800359021f000200000140027c003802a1d80030000060002d08615c0020000054001cd06148002a8001582a1040036c2a1940a1000003400100000148613c2a17116184003d81a184002a0002a8002500012902100000
  | 1 => 0x2c2a1b4001fc2a16c2a10c2a1041a10000000000001a1fc1a1e8002d40a110002142a1d0003882a131121800a10000028001b02a12c821c400100000900a191021600032c003cc003340024000340003dc0a1f400100000f0003201a15800114001f4002301a1bc0023c0031c0a11000300002200a100000000002800228003400025c002642a100000050212400100000941a1e40a15506184002741a159021
  | 2 => 0xc2a1008613c00208002500a1bc0a1000006c00170003040a1b4001cc2a184002402a1cc2a1100a1000007400100000f4001601a19000234002d000310001c00a1000004400238001a1161940a154001300032c2a1600a1
  | _ => 0
def CV2 : Nat → Nat
  | 0 => 0x200195001000000000880181141140195001000000000f80181141780191041980028081480028181ac0028181ac0195001c801811410000180816800280819c0018081000000000000000000
  | _ => 0
def checkCutByIdx (s : Nat) (ws : List Nat) (ci p bits : Nat) : Bool :=
  match ci with
  | 0 => false
  | 1 => checkCutK dom_m4 roots_m4 6 s ws p bits
  | 2 => checkCutK dom_m1 roots_m1 4 s ws p bits
  | 3 => checkCutK dom_m3 roots_m3 4 s ws p bits
  | _ => false
theorem checkCutByIdx_sound {u ys ci p bits} (hc : checkCutByIdx u ys ci p bits = true) : ¬ RunD dom_m11 (goal_m11 &&& dom_m11) u ys := by
  unfold checkCutByIdx at hc; split at hc
  · contradiction
  · exact checkCutK_sound (by decide) low_m4 hc
  · exact checkCutK_sound (by decide) low_m1 hc
  · exact checkCutK_sound (by decide) low_m3 hc
  · contradiction
def cutHitH : Nat → Nat → List Nat → Bool := probe0123 checkCutByIdx CV1 163 CV2 17
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_m11 (goal_m11 &&& dom_m11) u ys :=
  probe0123_sound (fun _ _ _ hc => checkCutByIdx_sound hc) h
def auxOK : Bool := mkAuxOK dom_m11 goal_m11 roots_m11 pairsG mpG WT WP1 WP2 stateB HT NN 35 32 64 54 6 0 3 5 cutHitH
def Z (s : Nat) := mkZ dom_m11 goal_m11 pairsG mpG WT WP1 WP2 stateB HT NN 35 32 64 54 6 0 cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem chk_0 : auxOK && span (Z 4) 14 0 && span (Z 5) 52 0 && span (Z 6) 12 0 && span (Z 7) 1 0 = true := by decide +kernel
theorem aux_ok : auxOK = true := (bAndL (bAndL (bAndL (bAndL chk_0))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z_4_0 : ∀ i, 0 ≤ i → i < 14 → Z 4 i = true := span_ok (bAndR (bAndL (bAndL (bAndL chk_0))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z_5_0 : ∀ i, 0 ≤ i → i < 52 → Z 5 i = true := span_ok (bAndR (bAndL (bAndL chk_0)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z_6_0 : ∀ i, 0 ≤ i → i < 12 → Z 6 i = true := span_ok (bAndR (bAndL chk_0))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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
theorem noCircuit : Lower dom_m11 roots_m11 goal_m11 8 :=
  lower_from_mk (by decide) (by decide) (by decide) aux_ok checked cutHitH_sound
end S_m11
theorem low_m11 : Lower dom_m11 roots_m11 goal_m11 8 := S_m11.noCircuit
def dom_m12 : Nat := 0x55555555
def goal_m12 : Nat := 0x14041500
def roots_m12 : List Nat := [0x44444444,0x50505050,0x55005500,0x55550000]
namespace S_m12
def pairsG : List (Nat × Nat) := [(0,8),(2,10),(2,18),(4,12),(14,10),(14,12),(16,18),(20,28),(22,18),(24,8),(24,26),(24,28),(30,26),(30,28),(0,10),(0,12),(0,18),(2,8),(2,26),(4,8),(4,28),(6,10),(6,12),(6,18),(14,8),(14,26),(14,28),(16,8),(16,26),(16,28),(20,12),(20,18),(22,26),(22,28),(24,10),(24,12),(24,18),(30,10),(30,12),(30,18),(0,26),(0,28),(2,12),(4,10),(4,18),(6,8),(6,26),(6,28),(14,18),(16,10),(16,12),(20,8),(20,26),(22,10),(22,12),(30,8),(2,28),(4,26),(20,10),(22,8)]
def mpG : Nat := 0xfffffffffffffff
def NN : Nat → Nat
  | 4 => 11
  | 5 => 38
  | 6 => 10
  | 7 => 1
  | _ => 0
def WT : Nat → Nat
  | 0 => 0x545444440000000054545050000000001111555500000000545400000000000001010101000000004444000000000000545454540000000050500000000000001111000000000000515151510000000010101010000000005555000000000000110055000000000040405555000000005000550000000000404040400000000044444444000000000404040400000000505055550000000055555050000000005050505000000000050500000000000055005500000000001111111100000000050505050000000000005555
  | _ => 0
def WP1 : Nat → Nat
  | 0 => 0xdf9e4e3c7e631b60ef9f8e3c7f831b8071fff1cffffceff0cf800e3c00031800006031c3801ce4108e000e3000031000ff9fce3c7fe31be0cf800e3c0003180041e001cf8000ec00efffbfffff9fff906181800c01800880cfe00fff8003fc00001001c07000e300be1ffe307fff13f008100e00700303008e1e0e307e0313009e1e4e307e6313601000400000600060ff9ffe3c7fff1bf0efff8fffff83ff80ef9f8e3c7f831b80006001c38000e40008100fc07003e30061e1b1cf819cec90106071c3807ce470301ff0007ffc03f
  | _ => 0
def WP2 : Nat → Nat
  | 0 => 0x733dbb7b6b57dd60355d7dbf6d5bdec0deeae6e6d7aeabb0311d393b6953dc408882000090a020102115191928515440777dffff6f5fdfe0100820224102880010082022410288009cca64a6d5aaaa90144864a6450a8a80311d393b6953dc40deeae6e6d7aeabb0cee2c6c496ac23b0deeae6e6d7aeabb0000000000000000063359b592a55556063359b592a555560deeae6e6d7aeabb0355d7dbf6d5bdec0144864a6450a8a802115191928515440ffeef6f7f7efebb09cca64a6d5aaaa90ebb79b59baf57570cee2c6c496ac23b
  | _ => 0
def stateB : Nat → Nat → Nat
  | 4, 0 => 0xc02004044000030240402100000c05008044000070140b02500000c070240a40000301c09005000038050240d40000301c0500900000c02004004000030140903100001803008014
  | 5, 0 => 0x38030400500940e00c1301402500c050240200140600c13014095038030241400540000c09004044038030140a00940000c05024044038030240102140e00c05008015038030140902140001803014024018030140900940e00c050500a5038030140203d40e00c16014095
  | 5, 1 => 0x380304c0902940000c090040040380304c0900540e00c1001409500c130140900140e00c190140950380306005025400038030080140000600c0900500e00c0900801503803014020454030140902800500c050240100140000c05008004038030140905540e00c05024175
  | 5, 2 => 0x38030141400940e00c090040450000301c0502500e00c05024045038030140904540e00c05048025
  | 6, 0 => 0xe00c0900500000c050240040380304c0502540e00c050240a50380301409005400038030140240000600c0502500e00c05024025038030140905140e00c05048095
  | 7, 0 => 0x3803014094
  | _, _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfa9a561af4a5d4a1f01c2665ee0ac1dbe44f84a3d8eb1361bdf0f37783badb10674fe0b45d13ae6a3120bf7f
  | 5, 0 => 0xf944e1d4d079eff9ce6ce3acc5fbc044bbab4c8dbad582c3b4e1bc85b201e950a97d4b439f62e6cd85f8a2da8572a81a810d11e2805659687bd2c81b755829ba70f943f16c802973611bb8315cd1b0ff56992047561e10af54b0de31544d12f251d381514fc981a54e751a25454c5eb63ad4998b3ace2f0133f9d6852f702849297ba6d026a28fca1ba4601c13f189f606068ee701755340
  | 6, 0 => 0xcb086204a783b99b9eff1b8e8586a2277a2230e575d829b3715498666ad9fa0543f6ea7005878b5f
  | 7, 0 => 0xc08a324f
  | _, _ => 0
def CV1 : Nat → Nat
  | 0 => 0x400184861e916100000b000334002a8002791613c002041a24400300000f01a1881a1a01a19c0a1fc003a40a23c1a2000003c2a10000014002980030000010002f01a1dc0036c00324003840a1ac2a1f0003e01a1ac00210002ec0a1b80a1f01a190003900a278003fc0020000000000cc2a1bc2a1f8001e00a10000069021c8003b000300000c0001180034000200000fc1a1d82a1d00a2f800200000f0001
  | 1 => 0xa8001e40a200000f40020c0a1000008000174001fc821fc1a1d80020c0030000014002e800238003000002800200000c80019c00300000b81a2980a19000234002000000000000000680a100001000003400310003b0003e8001640a2ec002340a1cc002910218c001e8001200020000028003000006000250003040a2140a2a51618c0a1300025c0a1a40020000050003fc00254001591611c2a1a40027c0a1
  | 2 => 0x98001b400200000b01a1902a189161e8002b00a284003a80a17c003c41a234001401a1d01a1e41a214861f4003000007d121740a1b9021d0003dc002e4001d00a1f01a21c00370002041a1d8001ac0024d0210000081021b8002000000000010003e00032000160002dc861f00024c0a1
  | _ => 0
def CV2 : Nat → Nat
  | 0 => 0xf001141817401a0181d00028081000000000f400180812800281817c01a0181bc01a01819c0114081bc01a0181000000000440194281000000000440194281b001a0181000000000000000000
  | _ => 0
def checkCutByIdx (s : Nat) (ws : List Nat) (ci p bits : Nat) : Bool :=
  match ci with
  | 0 => false
  | 1 => checkCutK dom_m5 roots_m5 6 s ws p bits
  | 2 => checkCutK dom_m7 roots_m7 5 s ws p bits
  | 3 => checkCutK dom_m2 roots_m2 4 s ws p bits
  | _ => false
theorem checkCutByIdx_sound {u ys ci p bits} (hc : checkCutByIdx u ys ci p bits = true) : ¬ RunD dom_m12 (goal_m12 &&& dom_m12) u ys := by
  unfold checkCutByIdx at hc; split at hc
  · contradiction
  · exact checkCutK_sound (by decide) low_m5 hc
  · exact checkCutK_sound (by decide) low_m7 hc
  · exact checkCutK_sound (by decide) low_m2 hc
  · contradiction
def cutHitH : Nat → Nat → List Nat → Bool := probe0123 checkCutByIdx CV1 173 CV2 17
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_m12 (goal_m12 &&& dom_m12) u ys :=
  probe0123_sound (fun _ _ _ hc => checkCutByIdx_sound hc) h
def auxOK : Bool := mkAuxOK dom_m12 goal_m12 roots_m12 pairsG mpG WT WP1 WP2 stateB HT NN 26 32 64 54 6 0 3 5 cutHitH
def Z (s : Nat) := mkZ dom_m12 goal_m12 pairsG mpG WT WP1 WP2 stateB HT NN 26 32 64 54 6 0 cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem chk_0 : auxOK && span (Z 4) 11 0 && span (Z 5) 38 0 && span (Z 6) 10 0 && span (Z 7) 1 0 = true := by decide +kernel
theorem aux_ok : auxOK = true := (bAndL (bAndL (bAndL (bAndL chk_0))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z_4_0 : ∀ i, 0 ≤ i → i < 11 → Z 4 i = true := span_ok (bAndR (bAndL (bAndL (bAndL chk_0))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z_5_0 : ∀ i, 0 ≤ i → i < 38 → Z 5 i = true := span_ok (bAndR (bAndL (bAndL chk_0)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z_6_0 : ∀ i, 0 ≤ i → i < 10 → Z 6 i = true := span_ok (bAndR (bAndL chk_0))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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
theorem noCircuit : Lower dom_m12 roots_m12 goal_m12 8 :=
  lower_from_mk (by decide) (by decide) (by decide) aux_ok checked cutHitH_sound
end S_m12
theorem low_m12 : Lower dom_m12 roots_m12 goal_m12 8 := S_m12.noCircuit
def dom_L0 : Nat := 0x5555000055550004
def goal_L0 : Nat := 0x5444000014040000
def roots_L0 : List Nat := [0x4444000044440004,0x5050000050500000,0x5500000055000000,0x5555000055550000,0x5555000000000000]
theorem low_L0 : Lower dom_L0 roots_L0 goal_L0 7 :=
  lower_slice (dSub := dom_m9) (TSub := goal_m9) (rootsSub := roots_m9) (L := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [(0x5555000055550000,2,18)] (by decide) (by decide) low_m9
def dom_m13 : Nat := 0x5555555555555555
def goal_m13 : Nat := 0x5444544414041500
def roots_m13 : List Nat := [0x4444444444444444,0x5050505050505050,0x5500550055005500,0x5555000055550000,0x5555555500000000]
namespace S_m13
def pairsG : List (Nat × Nat) := [(0,8),(2,10),(2,18),(2,34),(4,12),(6,38),(14,10),(14,12),(14,46),(16,18),(20,28),(22,18),(22,54),(24,8),(24,26),(24,28),(30,26),(30,28),(30,62),(32,34),(36,38),(36,44),(40,8),(40,42),(40,44),(48,50),(52,54),(52,60),(56,58),(56,60),(0,10),(0,12),(0,18),(0,34),(2,8),(2,26),(2,38),(2,42),(2,50),(4,8),(4,28),(4,38),(4,44),(6,10),(6,12),(6,18),(6,34),(6,46),(6,54),(14,8),(14,26),(14,28),(14,38),(14,42),(14,44),(14,62),(16,8),(16,26),(16,28),(16,50),(20,12),(20,18),(20,54),(20,60),(22,26),(22,28),(22,38),(22,50),(22,62),(24,10),(24,12),(24,18),(24,58),(24,60),(30,10),(30,12),(30,18),(30,46),(30,54),(30,58),(30,60),(32,8),(32,38),(32,42),(32,44),(32,50),(36,12),(36,34),(36,46),(36,54),(36,60),(40,10),(40,12),(40,34),(40,46),(40,58),(40,60),(48,18),(48,34),(48,54),(48,58),(48,60),(52,28),(52,38),(52,44),(52,50),(52,62),(56,8),(56,26),(56,28),(56,42),(56,44),(56,50),(56,62),(0,26),(0,28),(0,38),(0,42),(0,44),(0,50),(2,12),(2,46),(2,54),(2,58),(4,10),(4,18),(4,34),(4,46),(4,54),(4,60),(6,8),(6,26),(6,28),(6,42),(6,44),(6,50),(6,62),(14,18),(14,34),(14,54),(14,58),(14,60),(16,10),(16,12),(16,34),(16,54),(16,58),(16,60),(20,8),(20,26),(20,38),(20,44),(20,50),(20,62),(22,10),(22,12),(22,34),(22,46),(22,58),(22,60),(24,42),(24,44),(24,50),(24,62),(30,8),(30,38),(30,42),(30,44),(30,50),(32,10),(32,12),(32,18),(32,46),(32,54),(32,58),(32,60),(36,8),(36,28),(36,42),(36,50),(36,62),(40,26),(40,28),(40,38),(40,50),(40,62),(48,8),(48,26),(48,28),(48,38),(48,42),(48,44),(48,62),(52,12),(52,18),(52,34),(52,46),(52,58),(56,10),(56,12),(56,18),(56,34),(56,46),(56,54),(0,46),(0,54),(0,58),(0,60),(2,28),(2,44),(2,62),(4,26),(4,42),(4,50),(4,62),(6,58),(6,60),(14,50),(16,38),(16,42),(16,44),(16,62),(20,10),(20,34),(20,46),(20,58),(22,8),(22,42),(22,44),(24,34),(24,46),(24,54),(30,34),(32,26),(32,28),(32,62),(36,10),(36,18),(36,58),(40,18),(40,54),(48,10),(48,12),(48,46),(52,8),(52,26),(52,42),(56,38),(0,62),(2,60),(4,58),(16,46),(20,42),(24,38),(36,26),(52,10)]
def mpG : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def NN : Nat → Nat
  | 5 => 19
  | 6 => 75
  | 7 => 39
  | 8 => 7
  | 9 => 1
  | _ => 0
def WT : Nat → Nat
  | 0 => 0x44444040444440405454545454545454404040404040404055555151555551511111101011111010000005050000050504040404040404044545454545454545515151515151515110101010101010101515151515151515010101010101010111001500110015004141414141414141141414141414141400001515000015154444444444444444555540405555404055555555111110105555555555551010555550505555505000000000454545450000454500004545555555551010101055551010555510105500550055005500505050505050505055555555000000005555000055550000150015001500150011111111111111110505050505050505
  | 1 => 0x111115151111151544444545444445450000040400000404
  | _ => 0
def WP1 : Nat → Nat
  | 0 => 0xfcfe71fffc780ffffc1f01ffffffc003f003fffe07c1ffffff0007803e37fe10208181e002000fc003e001ff00003e000003f801f801ffe000fe000031c7e1c0d470711fc3f8003e001f01f0fff03ffff00007c007c1fc1ff0ffff800c371df0c0fffe0000000ffffffffe00000000000003fffffffe0000000000003ff80000b8fe01fffc000ffffc0001ffffffc0000003fffe0001ffffff0000003e07fe00208180e000000fc003e0000f000000000003f801f80003e00000000031c0e000fdfffee3fc78fffffffffe0f03ffc003f0fffffffffe03e0ff000783fff8e6112b8f8ee03c07ffc1ffe0fe0f000fc0000ffff83ff83e03e00f00007ff3c8e20f
  | 1 => 0x200011c03870000000001f0fc003ffc0f0000000001fc1f00fff87c000719eeb8fe01ffff800ffffc0001fffffffffc0003fffe0001fffffffff8003e07ffe0fcfffee3fc780ffffffffe0f03ffc003f003fffffffe03e0ff0007803ff8e610fcfffffffc780fffffffffffffffc003f003ffffffffffffff0007803ffffe10fcfe71fffff80ffffc1f01fffffffffff003fffe07c1ffffffffff803e37fff02b0001fc3f87f000000001fffc0ffffc0ffc00000001ffff0ffff87fc007fbef03018e000387f00003e0fe0000003ffc0ffc0001f83e000000fff87fc1c801efd4fffe03c0780ffffffffe0003f00003f003fffffffe0000f00007803ff80410
  | 2 => 0xfdfffffffff8fffffffffffffffffffff0ffffffffffffffffffff83fffffff1d4707003c078003e001f000003f00003f00007c007c00000f00007800c300410fffffee3fc7ffffffffffe0f03ffc003fffffffffffe03e0ff0007fffff8e61f298f8ee03c00ffc1ffe0fe0f000fc00000fff83ff83e03e00f000003f3c8e201208180e000000fc003e0000f000000000003f801f80003e00000000031c0e000298f8ffc3f80ffc1ffe0fffffc0ffffc00fff83ff83fffff0ffff803f3cffbe1d6707003c07f003e001f000003f00003ff0007c007c00000f00007fc0c30041e4701fe00007ff00003fffe0000000003fffc0001fffe0000000007ffc1f8001f
  | 3 => 0x11c03800000000001f0fc003ffc000000000001fc1f00fff800000719e0d670711fc3ff003e001f01f0fff03fffff0007c007c1fc1ff0fffffc0c371dfe0000011c03800000000001f0fc003ffc000000000001fc1f00fff800000719e0fdfffffffff8fffffffffffffffffffff0ffffffffffffffffffff83fffffff1fcfe70e3fc780ffffc1f000f03ffc003f003fffe07c003e0ff0007803e30e61003018e000007f00003e0fe00000000000ffc0001f83e00000000007fc1c8000f020000000007000000000000000000000f000000000000000000007c0000000e2b8f8ffc3f87ffc1ffe0fffffc0ffffc0ffff83ff83fffff0ffff87ff3cffbef
  | 4 => 0xfffffee3fc7ffffffffffe0f03ffc003fffffffffffe03e0ff0007fffff8e61f03018f1c0387f00003e0fff0fc003ffc0ffc0001f83ffc1f00fff87fc1cf19ef020000000007000000000000000000000f000000000000000000007c0000000e
  | _ => 0
def WP2 : Nat → Nat
  | 0 => 0x4725ee9233efe9a79b7aed8ecbaebbdb2dcfb77b9671dbdbfecd3549bf27de94df7e5e5f79dfd4f3de77d6dbeebcf17e9b6efd71dd5baf7397ee9dacf9e7e5d32b8d0cd13547bc93b2d2b4aaaacaa953875aa5e957556a56d4d99710ad3695b03fc949fbbff6fe39e39cf1eff3cf3de3cef3c7bde7bde31cc8f1c6723fbc11284721ee8223ede9251b7ae90cc32e3b9b2c8f367b8621d39bee8d21493e07de04d676561e599bc0e2dc67c6d3ccbcf07e196cf9719c5b8f63976e1dacf9e3e4d30214041411038082944384928898a0560148a96114530a42954a1584a962a491d472f32ecab8436c4d2d4b55553556ac78a55a16a8aa95a92b2668ef52c96a4f
  | 1 => 0xfdebfbebeefc7f7d6bbc7b6d77675fa9feb7569eebacf5bd6ab5ea7b569d5b6e6fa9eec327edfd353bfaf92ce36e3b9bae9f36fbc725f39fee9da3593e17df243fcd4dfbbff7febbf3def5effbcfbdf3cffbe7fdf7fdeb5edcf9d772bfbe95b87fedeffbbfffffbffbfefdeffbefbffbeffff7fff7fdfbdffefdf77bbfbfdfbc6fadeed337effdb7bbfafdaeebeebbdbafdfb7fbd775fbdffeddb759bf37dfb4c032b204400801440c210a100430420c30041802080214a12306288d40416a47b8da116dcc1016586485127134514424d2304884698e24240132cab640d8216b3fcd4dfbbff7febbf3def5effbcfbdf3cffbe7fdf7fdeb5edcf9d772bfbe95b8
  | 2 => 0x2b9d0cd53547bc93b6d3b4baaadaa957875aade957576a56d5db9794ad76b5b10204041011038082904284828888a0520148a16114510a4294481500a9228490d676f73edbbbc3eedd6fcfd7ddbdf6fe79edfb77bcfb9febbf6e7deffbebeedf00100004000000000401001000100004000008000002000001020084004020019256141c591380c2d44786d38c98e0761168e9611c5b0e62956a1da4e9e2a4d3299908c524443c11269130382252090586120c88430660144193829404543121d666f73adbbbc3eed96ecfc7ddadf6fa79edf377bcf99febbe6c7d6bfbabcede9056113cd81202cac40506d31c91c4645160c90438da0c6011625ca6c1e820db
  | 3 => 0x6da9eac326ec7d352bb8792c63661b89ae97169ac324f19d6a95a25916155b24ffeffffbfffffffffbfeffefffeffffbfffff7fffffdfffffefdff7bffbfdffe298908c124443c112290302822420901861204884304601440918210041411206fbdeed737effdb7bffbfdbeebfebbdfafdfbffbd777fbdfffdfb7ddbf77ffb50204041011038082904284828888a0520148a16114510a4294481500a92284909052112cc8100248440502511411442450204804288a0420012248a640c8204bd462f32acab8436c492c4b45552556a878a55216a8a895a92a24686b52894a4efdfbfbefeefc7f7d6fbd7b7d77775fadfeb75e9eebaef5bd6bb7eaff56dd7b6f
  | 4 => 0x9256153cd91382cad44786d39c99e4765168e9653cdb0e62956a5da6e9eaa4dbfdfbfbefeefc7f7d6fbd7b7d77775fadfeb75e9eebaef5bd6bb7eaff56dd7b6f90421128c810024840040241140144205020400428880420002048224088004a
  | _ => 0
def stateB : Nat → Nat → Nat
  | 5, 0 => 0x100603c0004140000004038060040050000001003018050494000000d02c060140f500000010030180f0454000000802c060140150000001006014010414000000401c060040050000003008018050054000000c020060140f500000020030180100140000004018050040950000001003008010014000000801c060140150000000c06014010294000000400c05008015
  | 5, 1 => 0x402c0503c13500000010030180f0494000000d02c06014015
  | 6, 0 => 0x100601401069400010030181d00400600004038060140f00580001003018050041460000402c06078050058000100b018050041a60000401c06014010598000100b0180503c1960000400c06014150058000000800c060140150000400c060780f055800010060140f0741a6000040180503c1a0818000100b0180f07c00600004038060780503d8000000800c060140f5
  | 6, 1 => 0x40180503c1d04180001003018050600160000400c0603c000518000100e018050740160000400c060781703d8000100b0181e03c006000040180503c1f0698000100e0180503c1060000402c0603c0006580001003018150040060000400c060141d0518000100e0181e03c1d60000400c060600f065800010030181d0041660000001007018050054000100301801058006
  | 6, 2 => 0x400c0605c0507580001003018050041960000400c060780f0658000101c02c060140160000402c0603c01001800000040180503c10500004018050840f06980000004038060140150000402c06014010598000100b018050740160000400c0603c1d0518000100b0180503c2060000400c06004000518000100b0181e03c1d60000402c0601401001800010030181e05c016
  | 6, 3 => 0x100b0180100140001003018050601460000402c060141f00580001003018170041660000400c0605c0f059800000040380603c0050000800c060140f005800010060780503c1a60000400c0605c010018000100b0180503c1460000402c060140106d80001003018180040060000402c060780507d800010030181703c0060000400c0605c050598000100b0180503c1b6
  | 6, 4 => 0x100b018170140160000800c06014010598000000400c0503c0250000400c0605c0f0518000100b018170140f60000400c060781d0058000100b0180503c2260000401c060140f005800010030181e004006000040180503c010698000100301801000196
  | 7, 0 => 0x10030181e0140f001c0001003018170140f6010030180503c00065c000100b0180503c0060000400c060141803d8000100e0180503c1d600000010030180100140400c060780503c0170000402c060140f005800000040180503c1a50000400c0603c1d001800010030180503c1460000402c060780503d80400c0605c0503c0170000402c060140f069800010030180503c156
  | 7, 1 => 0x400c0603c000658000000402c0603c0050000400c06078050758000100b0180503c1f6010030181e0140f051c00010030181803c006010030180503c01059c00010030181e014016010030180503c1d005c000000402c060140150000400c060140f06580400c060140f004007000000100e0180503d40400c060780503c1d70000402c060140f0758000100301817014016
  | 7, 2 => 0x10030180f0040060000400c060140105980001003018050740160000400c060140f059800010030181e03c1d60000400c0601401001800010030181e03c006
  | 8, 0 => 0x10030180503c1d60000400c060140f001800010030180503c0160000400c060780503d8000000402c060140f500000010030180f0014000000400c06014015
  | 9, 0 => 0x400c060140f5
  | _, _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf1e5fe52dbfcdefacbfecac5c9f1bfa4c7062a2bc37f504cc2660af1aac9aeb59e4c1dc08f88e07f7e8042a06c036879626aa8a555cf56b5541644cb483aec2f4077835630ad766304394d36
  | 6, 0 => 0xdc54dd0ad486b795d0a4257ec8181c76be7f5ca2bd6d6a57bd3c56feba84d126b55dee1ab01bebc0add8031bac2e4821ac23c129abc52e46a601cdf4a43f43479f9f5c8599b1f5018daf1f5a898666d487c37c4c85f020ab8399230983048b3282001bfa7b9daa8b73f6e1a2715eec6f7137e4896f9ad4e46f45ed9e6ef2394e693a8d25682ca928679f24b5664ef7ac6559797a634317f7624ebdd261d3c9aa60993a2a6074967d5b7952f45a4c2205597ff5b445db11dc3a7ea3a7398354ef339696393320e3802e732a742d36459028da38d224c8f217242b81901c979b311c72f78411cdb7bc107021dd0d4842df0ca244970b0d04a309f2c61f0834f7e8
  | 6, 1 => 0xfddab525fb7a95a5faa08d62f633ec3cf441f551ecb52eb4e974f62fe5ed42e9e05d71c7df05357bddb393fa
  | 7, 0 => 0xfb451648f581b5f6ef1f4487ebe8f622e31c6ee0e2c7879ad6c4b1f3d41ad426d2bc1d36ca9ee032c70b65aab424807da295884da0f055389c5bd2ce9a8de3c998533e119019352d8e3626dc796bcb5e760d7f747204eab7715c4f2169b5c28767c38f4d670be4ba65ad2dca5e93e9545cb637d84fd6770647ca721043c1dd5329fdd665298823ac239d85bc1f4178fe1ccaee631b30324312da37b0
  | 8, 0 => 0xe58684b3d92ec7c6b743774f92c312fa8eba7e3d463db7320bd4d80d
  | 9, 0 => 0x23c1839
  | _, _ => 0
def CV1 : Nat → Nat
  | 0 => 0xe082101964c80028400200000ac1a1581a1d0002f000300000400a4fc1a13c002b40a1f01a43c1a400000500a18400384002fc0a3700a300000f800300000341a1f41a4a40013c0020000000000281a3219640000014861b0821f4005b9163181a1701a5a40a39400100000741a4a80a10000004001681a328002d48630c00158863541a56000374004e41a324823a01a14082400000fc1a10c004081a300000
  | 1 => 0x5c00100000700039c0a4540a305964048643000200000cc1a1800a1f41a168002041a114002fc0a1000002c001488617d1636c1a1c082100000000a3a80a1c00020c1a4e4002380a4441a1780a30000084002ec005a8823380a58c861d80a124824e8002701a16c1a1d00025c002808612c0a39c00118863f01a1c00a4041a4f400200000881a3ac00288002f8004c596450002040a100000c00045400200000
  | 2 => 0x180a400000f0002780a300000901a15116330005583a5bc0059996494002d41a3cc0a400000b000230002a40a3a116338004581a115163b4002a00a1c8002f000280821f8005e41a3340a14c0a300000c000150002c1964000027c0a4a80022c0a1b40a1680057c1a4a0003f400100000b4861300041c002fc0a11c82404001000005c002901a1800a13800400000840a4240a3c4003d48210c1a4c88640c1a3
  | 3 => 0x34002000005c1a400000ac001041a100000c4864900025c8610000154863481a44c003c0861640a1f00053400255964501a44c0020000084823c8004281a4680014800200000000a37c0a49c864e00a1d81a1400a154002c41a1b00a1000006086140002600a5bc002d41a10000000000700a4f0003a4823dc8213c002c81a1f4823340a3311632c002f81a1c400200000f0824880a1200a100000c80025c1a1
  | 4 => 0x1d163440a3a03a54c821800a318002f80a3bc1a30000000000a81a400000c80a100000bc002cc0a440002140a400000000000000000000ac0a3a41a11c0a3101a40d16388001f8001748232d16310002cc0011c0029c823a0002000004400328001cc0a394005f4002b40023000290005181a32c86124002341a30000039163ac0a18c0a4bd163f40027d16334863e01a1d4823281a18c00100000
  | 5 => 0x4c863141a1400a40000000000d40a400000740a1d81a4500025886460002501a10000008002200a4e88239c1a3b800100000c0005e4004dd1630000040002fc001380a198002f80a308863d01a464001080021086314004c8004e01a4900a3a882488002140015086170002fc824ad964880a3b01a42c0058c00200000348645c82300000580051c0a5c40a500000908610000000000900a16482380863c4004
  | 6 => 0x8002000008c0a1c81a300000a40027c0050516304821a5964640a5c41a314003901a378003d80a10000000000c00a1000008400218004001a59c1a188002d916300000280a149825401a1d40a13c00200000b00a4c4002640025c3a504005580a3d00a4b81a4a0002641a1980a1e800504002940043c0a4b9964bc1a30c004741a1ac8641000280001080a1d01a10000090003f00029c821780029c002
  | 7 => 0x5800520001f1964b082180001a80a16c0a100000d00a385964d80a1dc0026c0a1980a3bc8619c1a4000007800220001ad964180a41082148002e80021c0020000030001e80027c0a3fc002181a300000840a10000064821a88640000000000581a34400205825c8003940a454824a01a4f4864401a12086300000cc00100000d1163ec0a48000360002f88610000000000bc863000000c00200000340a1
  | 8 => 0xc0a1741a5840024c0023c864b08618c001100058886400000581a3b000400000281a36c002ac823ac00228005f40a1e00a330005100a1f800278001501a3280a4e400364004f000134002101a1341a3001a1a01a36c1a400000dc824c4861d4003dc863000002c00280002cc0025c1a10000055163780a3040a4a4002000003c002641a1a4002c81a3d0001480a4
  | _ => 0
def CV2 : Nat → Nat
  | 0 => 0xcc0018083080224803d40084804d400841817c0194804340018083000000000c00194844a800848044800180813c0084804380049944d802140813c0224803000000000000000000000000000b800180844002248034c00180817001141831c0048804b80018081600084803380114083f00018083b80049143100214083000000000a40084084680048803c6b4801a4
  | 1 => 0xc0200183340214084ec0018084080114083600114183c00114183f80224803000000000c80049143f80200181000000000000000000900048803480200183a80018084080194184b40194084b40018083580018084000000000240204184000000000ec0084804000000000000114183000000000e40018081b00200181880224803600018083140018084080204181
  | 2 => 0xb00234804100194084f40210084a00194084600084084980200184e402140830000000007c0048801dc00180833801948442c0214084780214084400018081ac0204184d80114083480049944c80018084ec0049143180084083000000000540210081000000000b00201944f00224803fc0114183f00214083c80048844d00214081f80084803140114083dc0204183
  | 3 => 0xf40201143680084184240018083f40210084600084181000000000240114083040018084f40200181a00049143080049944000204184c00018084c2a048824240204184b00210084b001940849c0049944000000000b400180845402001847800180836c0049944700214084380018081ac0080083f00049143d00018081ac0084803180018084680210083
  | 4 => 0x200114183cc01940847800499443c00841814402011430994180a43c0200181c00114083f800841810000000000000000000801940845914180a3000000000045a24823b80234804700194084000000000dc0200184ec0018081d000180840000000000000000005400491438459940a4980114183500114183000000000fc0194184c80194184000000000000000000
  | 5 => 0x3c00180839002348044800800845c0114083280194844000000000000000000000000000e40114183d002019442c00488446c0018081c40114083540084183200204183000000000f00201944e594180a4fc0214081905a34824000000000d400180819001941841400180830002100844c01940844801141832000488414000180814800848030c011408312b6100a1
  | 6 => 0xe40080081b40080084180214083980210084480114843000000000b802100840000000005c01140831c001808162a0488217800180810000000003c59940a4740210083d80224803700234804a45a34824840084803fc0204183b401141838c00499440000000006c0080083e00200183c40018083700194184280201143a40018081dc01941849c0084184e00114083
  | 7 => 0x440194184f00114803200049944440049944f40210081245a2482306a048824bc0018083000000000600049944980049143640018081980200184900210084140114183c40200183b40084084740018081680049143400049944500200183000000000f40234804880114083580080081c40194084000000000000000000f00194184c800840839c0114843000210084
  | 8 => 0x8eb4800a4280214083f00084184780018081b80224803000000000640234804f8008008424020114302a4800a3880204181d00049143000000000480194844e00018081000000000b80204183a80018081f00194184100018084000000000100018083340080183400084084480018084000000000680204184980018083240049944000000000000000000000000000
  | 9 => 0x680224803900018083640018084e801941846402140819c00840819801941849c0210081000000000a002140840802001832002140838002348040000000008c004884130008480126a4800a39002001817ab6100a19c01948040000000000000000005400491431c0018081700214081940114183500048844400018083840080184a40200184580210083900080083
  | 10 => 0xe40114083e00018084000000000f00018083840018084f8001808186b6100a3e80048844900084804a40080083a80049143cc01948040400180810000000005c0210081fc0114083900080181000000000780049143fc0194084740049143180194084a00048843d40048843300201944b4019408492b6100a304008408172b6100a1000000000
  | 11 => 0x4001808128019408490019408470001808100008418346b6100a4880114083e802348044c0084801a80214084000000000e80200184080018081ec00801843400801842000801810c0084803000000000180049143baa6100a37400180843ea4801a3ec00800810000000001c0018081d80048804c00018084c00114083a80080183b059140a3340049944c40204181
  | 12 => 0x680204184000000000e00084184180224803d40200181
  | _ => 0
def checkCutByIdx (s : Nat) (ws : List Nat) (ci p bits : Nat) : Bool :=
  match ci with
  | 0 => false
  | 1 => checkCutK dom_m11 roots_m11 8 s ws p bits
  | 2 => checkCutK dom_m8 roots_m8 5 s ws p bits
  | 3 => checkCutK dom_m10 roots_m10 8 s ws p bits
  | 4 => checkCutK dom_m12 roots_m12 8 s ws p bits
  | 5 => checkCutK dom_L0 roots_L0 7 s ws p bits
  | _ => false
theorem checkCutByIdx_sound {u ys ci p bits} (hc : checkCutByIdx u ys ci p bits = true) : ¬ RunD dom_m13 (goal_m13 &&& dom_m13) u ys := by
  unfold checkCutByIdx at hc; split at hc
  · contradiction
  · exact checkCutK_sound (by decide) low_m11 hc
  · exact checkCutK_sound (by decide) low_m8 hc
  · exact checkCutK_sound (by decide) low_m10 hc
  · exact checkCutK_sound (by decide) low_m12 hc
  · exact checkCutK_sound (by decide) low_L0 hc
  · contradiction
def cutHitH : Nat → Nat → List Nat → Bool := probe0123 checkCutByIdx CV1 569 CV2 389
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_m13 (goal_m13 &&& dom_m13) u ys :=
  probe0123_sound (fun _ _ _ hc => checkCutByIdx_sound hc) h
def auxOK : Bool := mkAuxOK dom_m13 goal_m13 roots_m13 pairsG mpG WT WP1 WP2 stateB HT NN 35 8 256 74 7 0 4 6 cutHitH
def Z (s : Nat) := mkZ dom_m13 goal_m13 pairsG mpG WT WP1 WP2 stateB HT NN 35 8 256 74 7 0 cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem chk_0 : auxOK && span (Z 5) 19 0 && span (Z 6) 75 0 && span (Z 7) 39 0 && span (Z 8) 7 0 && span (Z 9) 1 0 = true := by decide +kernel
theorem aux_ok : auxOK = true := (bAndL (bAndL (bAndL (bAndL (bAndL chk_0)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z_5_0 : ∀ i, 0 ≤ i → i < 19 → Z 5 i = true := span_ok (bAndR (bAndL (bAndL (bAndL (bAndL chk_0)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z_6_0 : ∀ i, 0 ≤ i → i < 75 → Z 6 i = true := span_ok (bAndR (bAndL (bAndL (bAndL chk_0))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z_7_0 : ∀ i, 0 ≤ i → i < 39 → Z 7 i = true := span_ok (bAndR (bAndL (bAndL chk_0)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z_8_0 : ∀ i, 0 ≤ i → i < 7 → Z 8 i = true := span_ok (bAndR (bAndL chk_0))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z_9_0 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (bAndR chk_0)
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
  fun i hi => z_7_0 i (Nat.zero_le i) hi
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
theorem noCircuit : Lower dom_m13 roots_m13 goal_m13 10 :=
  lower_from_mk (by decide) (by decide) (by decide) aux_ok checked cutHitH_sound
end S_m13
theorem low_m13 : Lower dom_m13 roots_m13 goal_m13 10 := S_m13.noCircuit
def dom_full6 : Nat := 0xffffffffffffffff
def goal_full6 : Nat := 0xfeeefeee1e0e1f00
def roots_full6 : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]
theorem low_full6 : Lower dom_full6 roots_full6 goal_full6 11 :=
  lower_slice (dSub := dom_m13) (TSub := goal_m13) (rootsSub := roots_m13) (L := 10) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [(0xaaaaaaaaaaaaaaaa,13,12)] (by decide) (by decide) low_m13

def target (x : Fin 6 → Bool) : Bool := (18369900228750745344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [10, 2]⟩, ⟨.or, [9, 11]⟩, ⟨.not, [12]⟩, ⟨.and, [13, 3]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [14, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def pt6 (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_full6.testBit r.val = true →
    roots_full6.map (·.testBit r.val) = List.ofFn (pt6 r.val) ∧
    goal_full6.testBit r.val = target (pt6 r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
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
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_130449__k11_aux

theorem PEqualNP.Outside.V_meta_130449__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369900228750745344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369900228750745344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130449__k11_aux.upper, PEqualNP.Outside.V_meta_130449__k11_aux.lower⟩
