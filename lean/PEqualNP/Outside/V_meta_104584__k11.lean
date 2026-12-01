import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_104584__k11_aux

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
def dom : Nat := 0x8000800080008000800080008000800
def goal : Nat := 0x8000800080000000800000000000000
def roots : List Nat := [340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (27, 59), (27, 91), (43, 59), (43, 107), (75, 91), (75, 107), (11, 59), (11, 91), (11, 107), (27, 123), (43, 123), (75, 123),
  (11, 123)]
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
def dom : Nat := 0x88008800880088008800880088008800
def goal : Nat := 0x88008800880000008800800080000000
def roots : List Nat := [320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(170143779648513184874767057851898691584, 27, 31)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction1
namespace Restriction2
def dom : Nat := 0xa000a000a000a000a000a000a000a00
def goal : Nat := 0xa000a00080000000800000000000000
def roots : List Nat := [272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(10633986228032074054672941115743668224, 57, 59)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction2
namespace Restriction3
def dom : Nat := 0xa0000000a0000000a0000000a000000
def goal : Nat := 0xa000000080000000800000000000000
def roots : List Nat := [272225893536750770770699685945414569164, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xff000000ff000000ff000000ff00, 8)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction0.lower
end Restriction3
namespace Restriction4
def dom : Nat := 0xaa000000aa000000aa000000aa000000
def goal : Nat := 0xaa000000a8000000a8000000a0000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(212676479375104141247553555689572925440, 25, 29)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction3.lower)
end Restriction4
namespace Restriction5
def dom : Nat := 0xaa00aa0000000000aa00aa0000000000
def goal : Nat := 0xaa00aa0000000000a800800000000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xf0f0f0f0f0f0f0f0, 60), (0xffff000000000000ffff0000, 16), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction4.lower
end Restriction5
namespace Restriction6
def dom : Nat := 0xaa00aa00aa00aa00
def goal : Nat := 0xa8008000a0000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xf0f0f0f0f0f0f0f0, 60), (0xffff000000000000ffff0000, 16), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction2.lower
end Restriction6
namespace Restriction7
def dom : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa00
def goal : Nat := 0xaa00aa00a8000000a8008000a0000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (13, 29), (15, 31), (15, 47), (25, 29), (27, 31), (27, 59), (27, 91), (41, 105), (43, 47), (43, 59), (43, 107), (45, 47),
  (45, 61), (45, 109), (57, 59), (57, 61), (57, 121), (73, 105), (75, 91), (75, 107), (77, 93), (77, 109), (79, 95), (79, 111),
  (89, 91), (89, 93), (89, 121), (9, 29), (9, 31), (9, 47), (9, 59), (9, 61), (9, 91), (9, 93), (9, 95), (9, 105),
  (9, 107), (9, 109), (9, 111), (9, 121), (13, 127), (15, 127), (25, 127), (27, 127), (41, 127), (43, 127), (45, 127), (57, 127),
  (73, 127), (75, 127), (77, 127), (79, 127), (89, 127), (9, 127)]
def dictW : Nat → Nat
  | 0 => 0x22002200aa00aa0022002200aa00aa00220022002200220022002200220022000a000a000a000a000a000a000a000a000000aa00aa00aa000000aa00aa00aa000000aa000000aa000000aa000000aa0000000000aa00aa0000000000aa00aa000000000000000000aa00aa00aa00aa0000000000000000000a000a000a000a00
  | 1 => 0xa800a000a000a000a800a000a000a000a000a000a000a000a000a000a000a00088008800880088008800880088008800880088008800880080008000800080008800880000000000880088000000000088000000880000008800000088000000880000000000000088000000000000002200aa002200aa002200aa002200aa00
  | 2 => 0xaa00aa0000000000aa00aa0000000000aa00aa0000000000a000a00000000000aa00a000a000a000aa00a000a000a000aa000000aa000000aa000000aa000000aa000000aa000000a0000000a0000000aa00000000000000aa00000000000000a800a800a000a000a800a800a000a000a800a000a800a000a800a000a800a000
  | 3 => 0xaa00aa00aa00aa00aa00000000000000aa00aa00aa00aa00a000a000a000a000aa00aa00aa00aa008800880000000000aa00aa00aa00aa008800000088000000aa00aa00aa00aa008800000000000000aa00aa00aa00aa000000000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xbdcfffe3f8fe1ff0ffffffe007f83ffffe007fffe0bcfff801c7f8
  | 1 => 0xff7fffffffe3ff5d5ffff33f889cef3fffc3f1fe3f7ffffffe3fff
  | 2 => 0x800000001c00008000000007000000000000003ff7ffffffff8f
  | 3 => 0x310c0003c0e01cc430000f0380728a80003301dd8a020000cc0006
  | 4 => 0x4000001c000000080000001c000318c0003c0fc1cc4b0000f03877
  | 5 => 0x3c0000007fe000400000003800330c0003c7e01d08c000701c078
  | 6 => 0x7c80001ff81c01f080007fe00707c00001ff80001f000007fe0000
  | 7 => 0x7e00001fff0001f430007fe3807
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x1e082a8b610000071b54005b000003e0036cfc0000040004220
  | 1 => 0x2be7ddec36c000aa8e33b089000265143d1b800007f3bfe2ddf
  | 2 => 0xfffd4182213c93fff0551444272fffc0100010880000faaebbbd8d
  | 3 => 0xfffd9bebc3ecfffff66baf0b91ffffd55c7313ddbfff5531cc0d56
  | 4 => 0xfffe1e7d56416ffff80c401d220fffddbebe3fcfffff67fbf4fb7f
  | 5 => 0xffffe392affe93ffff8a4abbd84ffff9bfbc7ecfffff87df55d27b
  | 6 => 0xfffffd9ffdbf93fffff57ff66f2fffffd1ffd9b83fffff07ff24c0
  | 7 => 0xffffff1fffdb83fffffbfffbddf
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 4, 0 => 0x317a3dab9bd1cd5
  | 5, 0 => 0x317a4dcd6c5e8e5a9b17a45cd6c5e8e69db17ad1cd6c5e8e6a1b58bd1cd6c5e8e6a5b17a41cd6c5e8e681818bb8c35c5e8e6b1818a38c25061cd189717b51cd605e8e305418bd0c5505dcd185418bb4a35ee2f4735b17a39a46051cd105778bd1cd60628d289417a34a15
  | 6, 0 => 0xc5e8e6ad818a39a25c5e8e6a9817a39a15062f4695418bd1cd5c5e92735b98bd1cd6062f4719418bb9a35
  | 7, 0 => 0x18bd1cd5
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 4, 0 => 0x19f9067b0d8ccfd8
  | 5, 0 => 0xf635c20ef1971e85e7e74a9be5732caccbd38c87c655e0e6b109b522ac1bc064a188d9939ec050709d1a52ef6f8cda3e6d97b3386b8d905769fe809e6327e5d6616936a1611dc2f55f5f13c05ce7bcba3b053ded319b233e3063ee332fdc7409256ca6a7
  | 6, 0 => 0xe6b98786e18a9d26df0c7f51d71acfc4d55c208f870a49ac36ec74582bcdac2013175fbe110d3cdd
  | 7, 0 => 0x870a49ac
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xffad536de590957ecea1cd4ac27e1a5cc2572603b1802cf1ae9f9ead91e0643b870a49ac6ececda86680ddf95d3ec6064fd2f3144b838c364ab39bab4754f54840338fee37e971f811a91e6f059c848d
  | 5, 0 => 0xf1bf2a27e6b98786e37e8e3ee18a9d26df0c7f51de42778cd9c25f3fd78cce11d71acfc4d55c208fd4ad98f1cbe38ae4cb068e25c62e3fedc37073edbd71fadcbcc49f5ab93c217eb14046a6ac442e8eaa3a0026a6b1824aa48f2014a135c6a49d0e3dd48f25a630870a49ac857d431180fe5795807084086dd130fe6b204067603bfe645d6d2277591bf3cd5875f84556e6dfbe54e8fcbe541127fe4f4adb194a1358e947ef847b3788b9b536ec745836db9578360a3f3e35918718353d5500319f7ec62da1505b2bcdac202ab3f01928812afe26a02a151ddc437a1bdd8c3b1b6103af1352de9313175fbe110d3cdd0c698c8307f272bc04f69f57018bf584
  | 5, 1 => 0xfde47fdffd14dbbdfbbcf93c
  | 6, 0 => 0xfd14dbbde37e8e3ede42778cd78cce11bd71fadcb14046a6ac442e8eaa3a0026a6b1824aa48f2014807084086dd130fe603bfe645875f8453788b9b5353d55002da1505b2ab3f01928812afe04f69f57018bf584
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x40000200003c110000000c010400001c510200000c5103000024010100004c11000000140101c0104000030000200000
  | 5, 0 => 0x200000000020000300000000030000200003000040000100003c11000000200000000010000100000c010400002000020000000000000030000000000000040000000001000010000200001000020000000001000040000100001c1100000000000100000c01040000000002c51020000000000000010000400001000010000000004c510340101000040000300000000000000200000401010000100000
  | 5, 1 => 0x10000000002
  | 6, 0 => 0x10000200004000030000200002000040000000004000030000200001000000000100000000010000100000000040000300000
  | _, _ => 0
def widthAt : Nat → Nat
  | 4 => 29
  | 5 => 34
  | 6 => 34
  | 7 => 29
  | _ => 0
def NN : Nat → Nat
  | 4 => 2
  | 5 => 25
  | 6 => 10
  | 7 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 20
  | 5 => 67
  | 6 => 21
  | _ => 0
def facts : List SliceFact := [(Restriction1.dom, Restriction1.roots, Restriction1.goal, 5), (Restriction2.dom, Restriction2.roots, Restriction2.goal, 5), (Restriction4.dom, Restriction4.roots, Restriction4.goal, 5), (Restriction5.dom, Restriction5.roots, Restriction5.goal, 5), (Restriction6.dom, Restriction6.roots, Restriction6.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 30, 5, 128, widthAt, 20, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction1.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction2.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction4.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction5.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction6.lower⟩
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
private theorem tagChecked_24 : ∀ i, 24 ≤ i → i < 30 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 6 24 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 30 → dat.tagsOK i = true := (range_split tagChecked_0 (range_split tagChecked_12 tagChecked_24))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 2 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 2 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → dat.check 4 i = true := z4_0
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
private theorem z5_24 : ∀ i, 24 ≤ i → i < 25 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 1 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 25 → dat.check 5 i = true := (range_split z5_0 (range_split z5_12 z5_24))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 10 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 10 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 10 → dat.check 6 i = true := z6_0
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
  · intro i hi; change i < 0 at hi; omega
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_4 : ∀ i, 4 ≤ i → i < 8 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 4 4 = true)
private theorem rootChecked : ∀ i, 4 ≤ i → i < 8 → dat.root i = true := rootChecked_4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 8 :=
  dat.lower 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Restriction7
namespace Restriction8
def dom : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def goal : Nat := 0xa0a0a0a0a0800000a0008000a0000000
def roots : List Nat := [272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (13, 29), (15, 31), (15, 47), (21, 29), (23, 31), (23, 87), (37, 101), (39, 47), (39, 103), (45, 47), (45, 61), (45, 109),
  (53, 61), (53, 117), (55, 63), (55, 119), (69, 101), (71, 87), (71, 103), (77, 93), (77, 109), (79, 95), (79, 111), (85, 87),
  (85, 93), (85, 117), (5, 29), (5, 31), (5, 47), (5, 61), (5, 63), (5, 87), (5, 93), (5, 95), (5, 101), (5, 103),
  (5, 109), (5, 111), (5, 117), (5, 119), (13, 127), (15, 127), (21, 127), (23, 127), (37, 127), (39, 127), (45, 127), (53, 127),
  (55, 127), (69, 127), (71, 127), (77, 127), (79, 127), (85, 127), (5, 127)]
def dictW : Nat → Nat
  | 0 => 0x8080800080808000808080008080800080800000808000008080000080800000800080008000800080008000800080002020202020202020202020202020202000a000a000a000a000a000a000a000a00000a0a00000a0a00000a0a00000a0a000000000a0a0a0a000000000a0a0a0a00000000000000000a0a0a0a0a0a0a0a0
  | 1 => 0xa0008000a0008000a0008000a0008000a0000000a0000000a0000000a0000000808080808080808080808080808080808080808080808080808080800000000080808080808080808000800080008000808080808080808000000000000000008080808080800000808080808080000080808080000000008080808000000000
  | 2 => 0xa080a080a080a080a000a000a000a000a080a080a080a0808080808080808080a0808080a0808080a0808080a0808080a0800000a0800000a0800000a0800000a000a000a000a000a000a000a000a000a000a000a000a0000000000000000000a000a000a0000000a000a000a0000000a000a00000000000a000a00000000000
  | 3 => 0xa0a08080a0a08080a0a08080a0a08080a0a08080a0a00000a0a08080a0a00000a0a0808080808080a0a0808080808080a0a00000a0a00000a0a00000a0a00000a0a00000a0a00000a0000000a0000000a0a00000a0a000000000000000000000a0a0000000000000a0a0000000000000a080a080a080a080a080a080a080a080
  | 4 => 0xa0a0a0a0808080808080808080808080a0a0a0a0808080800000000000000000a0a0a0a080800000a0a0a0a080800000a0a0a0a000000000a0a0a0a000000000a0a0a0a000000000a000a00000000000a0a0a0a0000000008080808000000000a0a0a0a0000000000000000000000000a0a0a000a0a0a000a0a0a000a0a0a000
  | 5 => 0xa0a0a0a0a0a0a0a00000000000000000a0a0a0a0a0a00000a0a0a0a0a0a00000a0a0a0a0a0a00000a0a00000a0a00000a0a0a0a0a0a000000000000000000000a0a0a0a0a000a000a0a0a0a0a000a000a0a0a0a0a000a000a000a000a000a000a0a0a0a0a0000000a0a0a0a0a0000000a0a0a0a080808080a0a0a0a080808080
  | 6 => 0xa0a0a0a0a0a0a0a0a0a0a0a000000000a0a0a0a0a0a0a0a0a0a00000a0a00000a0a0a0a0a0a0a0a0a000a000a000a000a0a0a0a0a0a0a0a0a0000000a0000000a0a0a0a0a0a0a0a08080808080808080a0a0a0a0a0a0a0a08000800080008000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xcf79ffff0fe3f179cffff1fc3f1ff07ffffff801fc1fffffc00ffff
  | 1 => 0x22140000c1806c042000000300c080100003000036ad5ffff993e49
  | 2 => 0x28040000cc000c5000000198000009400000060d80120000000c180
  | 3 => 0x20040000c0000c00000000000000a9500003360db1520000066c180
  | 4 => 0x30860000f01c0e60000001e00000020000000070000400000000e00
  | 5 => 0x38860000fc1c0e74a80001fb06d8a9500003360db0108000000c030
  | 6 => 0x400000070000008000000e0000000c000000078001d6b00007ecfb7
  | 7 => 0x6b5c0007cde37c86b0000e03c6e0ad500003378db218c000380f038
  | 8 => 0x800000001c0004800000030600000000000000039cf0003f8fe3f
  | 9 => 0x2a540000cd836c500000019800000fc0000007ff801f0000000ffc0
  | 10 => 0x33e60000f1ff8e610c0001e0381c0f80000007fe015fa000066fff6
  | 11 => 0x7c000007fe000087f0000e03ffe10c60001c0781c20000003800000
  | 12 => 0x7c860007fe1c0ef800000ffc0001f950001ffe0db3e020003ff0006
  | 13 => 0x1ff80001ffffe03f8c0003fff038
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x199050f42c00000f041542f1000001c6d5001d8000007c00569f
  | 1 => 0xffff45b1c5856dfffe0b228b00cbfff912c30214b00005527193c49
  | 2 => 0xffff55b1cd876dfffeaa039a0483fffd56c7361db7fffa85044c384
  | 3 => 0xfffe46fad0ad3ffffc0db4a1506ffffd56c7361db7fffaad0e6c3a4
  | 4 => 0xfffe66faf0bd3ffffccc05e02003fff99bebc2f4fffff3070505e84
  | 5 => 0xffff77fbfdbf7ffffeef67fb2edbfffd5fef76bdfffff83edaad43b
  | 6 => 0xffff87df55e877ffff0e0eaa8083fffe031007a007fffbbfdfedfbf
  | 7 => 0xffffd7ffddef7fffffafffbbdeffffff57d737bdb7fffc3efaaf43b
  | 8 => 0xfffff8e4abff89fffff14957af13ffffe012ad4a07ffff3fffafebf
  | 9 => 0xfffffdb5efd7edfffffa0bdea583fffff7d7bfffb7ffffc7255ffc4
  | 10 => 0xfffffefefbffbffffffdfdf7ff7ffffffbfbeffeffffffefaf7fff6
  | 11 => 0xffffff07ff52c1ffffffffffffffffffff7fffebdffffff83ffa960
  | 12 => 0xffffffffffffffffffffbffff5effffffedfff5fb7fffffdbffebf6
  | 13 => 0x3ffffff9fffff27fffffeffffd7b
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0x89c5cf0914399e4cef94f3
  | 3, 0 => 0x89c4ca4c247184c647174be8793485c4cc4be45054be57d34bee7534be4387499c4c84be43c64ce47164
  | 4, 0 => 0xbe47131d7191c4ca5b24713356f91c4cd5be2713356f91c5cd5be47132d6f91c5935be8713216f91c44d5be47d3196691c4cd5be9713356f8dc4cd5be4713317585c4cd5beb710356f95c4cd5be4513356f91c4c95ca4713356faa470d5bed913356f92038d5c24713356f91d7135be46d3356f91c3cd5d24693356f91e4cd5be791c4d6fb994cd5
  | 4, 1 => 0x2f91c5535be4718157391c48d5
  | 5, 0 => 0xbe47133436be471334a6be481c4cd602f91c4c45be891c4cd6cef91c4cd602f91c4cd5be47194cd6be47184cd6be471334060247133405be471340d602f7133415be47133446be485c4cd6c6f91c4cd6beb91c4cd602f9133425be471a4cd6be47dc4cd6be47133466be471338d6bee91c4cd6be471348d602f91c3435be47133426be47133416be47133456d6f91c4cd6d2f91c4cd6be47133486
  | 6, 0 => 0x2f91c4cd5
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0xbc61ca7e70d93da53ed5c23f074438fa
  | 3, 0 => 0xfe0d7456e66efc2daf3cb08ea6caafcb8cb384f384f19ddf742362166741e5994948b78a3e920dc43117cf6c2021f3e8
  | 4, 0 => 0xfbf0dccbfa875c67f7ad9ef1f60ba301f0e85a66e483e8e7d944e55db7813afcb4f60e25b123a8f4a8504103a686fb50a5cd790f9df6f8887b50200a7ab773dd794c98d668690dde6657419c6287ec9e611079e46026ccc75e4c0a21567fbfb846d24bf93fe5a24d3b99bff23b3717343ae32c2c2e24b8ce257aaccb1fa546b5126ec6210fbcbd5502596b0d
  | 5, 0 => 0xfa34fe4df6a1b7fde85cab69e473f61be3450d96dcdb1ffbd944e55dd5fab1a0d5bc8b4fcafbe1fdc25131fac00bccafbc8c58b1b299df5eadb861c1aa5c210ca659324e9df883ec99bae3fa9259d5e78ae410568777f0b184fe132b7fdbec0c771b269775d4a301640aadfd4f4f776e420cca873fb61730122b11a6
  | 6, 0 => 0xd944e55d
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
  ⟨dom, goal, roots, pairs, 54, 6, 128, widthAt, 1, 32, 0,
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
end Restriction8
namespace Restriction9
def dom : Nat := 0x8080808080808080808080808080808
def goal : Nat := 0x8080808080800000800000000000000
def roots : List Nat := [338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(10633986228032074054672941115743668224, 51, 59)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction9
namespace Restriction10
def dom : Nat := 0x88888888888888888888888888888888
def goal : Nat := 0x88888888888800008800800080000000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(170808403787765189503184116671632670848, 27, 31)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction9.lower)
end Restriction10
namespace Restriction11
def dom : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def goal : Nat := 0xa0a0a0a080800000800000000000000
def roots : List Nat := [272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(10675525236735324343949007291977041928, 57, 59)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction9.lower)
end Restriction11
namespace Restriction12
def dom : Nat := 0xa0a00000a0a00000a0a00000a0a0000
def goal : Nat := 0xa0a0000080800000800000000000000
def roots : List Nat := [272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xcccc0000cccc0000cccc0000cccc, 14)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction9.lower
end Restriction12
namespace Restriction13
def dom : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa0000
def goal : Nat := 0xaaaa0000a8880000a8000000a0000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(213507246872663141799301811766485319680, 25, 29)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction12.lower)
end Restriction13
namespace Restriction14
def dom : Nat := 0xaaaaaaaa00000000aaaaaaaa00000000
def goal : Nat := 0xaaaaaaaa00000000a800800000000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(225972207293068319189869249183801671680, 39, 47)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction5.lower)
end Restriction14
namespace Restriction15
def dom : Nat := 0x8800880088008800
def goal : Nat := 0x8800800080000000
def roots : List Nat := [320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xf0f0f0f0f0f0f0f0, 60), (0xffff0000ffff0000, 48), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction0.lower
end Restriction15
namespace Restriction16
def dom : Nat := 0x8888888888888888
def goal : Nat := 0x8800800080000000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(9799982325021313024, 23, 31)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction15.lower)
end Restriction16
namespace Restriction17
def dom : Nat := 0xaaaaaaaaaaaaaaaa
def goal : Nat := 0xa8008000a0000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(9838263505978427528, 45, 47)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction16.lower)
end Restriction17
namespace Restriction18
def dom : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def goal : Nat := 0xaaaaaaaaa8880000a8008000a0000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (13, 29), (15, 31), (15, 47), (19, 83), (21, 29), (23, 31), (23, 87), (25, 29), (27, 31), (27, 59), (27, 91), (33, 97),
  (35, 99), (37, 101), (39, 47), (39, 103), (41, 105), (43, 47), (43, 59), (43, 107), (45, 47), (45, 61), (45, 109), (49, 113),
  (51, 59), (51, 115), (53, 61), (53, 117), (55, 63), (55, 119), (57, 59), (57, 61), (57, 121), (65, 97), (67, 83), (67, 99),
  (69, 101), (71, 87), (71, 103), (73, 105), (75, 91), (75, 107), (77, 93), (77, 109), (79, 95), (79, 111), (81, 83), (81, 113),
  (85, 87), (85, 93), (85, 117), (89, 91), (89, 93), (89, 121), (1, 29), (1, 31), (1, 47), (1, 59), (1, 61), (1, 63),
  (1, 83), (1, 87), (1, 91), (1, 93), (1, 95), (1, 97), (1, 99), (1, 101), (1, 103), (1, 105), (1, 107), (1, 109),
  (1, 111), (1, 113), (1, 115), (1, 117), (1, 119), (1, 121), (13, 127), (15, 127), (19, 127), (21, 127), (23, 127), (25, 127),
  (27, 127), (33, 127), (35, 127), (37, 127), (39, 127), (41, 127), (43, 127), (45, 127), (49, 127), (51, 127), (53, 127), (55, 127),
  (57, 127), (65, 127), (67, 127), (69, 127), (71, 127), (73, 127), (75, 127), (77, 127), (79, 127), (81, 127), (85, 127), (89, 127),
  (1, 127)]
def dictW : Nat → Nat
  | 0 => 0x88888888000000000000000000000000888800008888000000000000000000002a2a2a2a2a2a2a2a00000000000000002222aaaa2222aaaa000000000000000022222222aaaaaaaa00000000000000000a0aaaaa0a0aaaaa00000000000000000a0a0a0aaaaaaaaa00000000000000000000aaaaaaaaaaaa
  | 1 => 0xaaaaaaaaaaaa00000000000000000000aaaaaaaa888888880000000000000000aaaaaaaa000000000000000000000000aaaa8888aaaa88880000000000000000aaaa0000aaaa00000000000000000000aaaa0000000000000000000000000000a0a0a0a0a0a0a0a000000000000000008888888888888888
  | 2 => 0xaaaa0000aaaa0000aaaaaaaaaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000888888888888000088888888888800002222aaaaaaaa00002222aaaaaaaa00000000aaaaaaaa22222222aaaaaaaa00000000aaaaaaaa0000aaaaaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa0000000000000000aaaaaaaaaaaaaaaa
  | 3 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a00aa22aa00aa22aa00aa22aa00aa22aa00aa00aa00aaaaaa00aa00aa00aaaaaa00aa00aa00aa00aa00aa00aa00aa00aa0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaa00000000aaaaaaaa00000000aaaa2222aaaa0000aaaa2222aaaa0000aaaa0000aaaa2222aaaa2222aaaa
  | 4 => 0x2222888822228888222288882222888822222222aaaaaaaa22222222aaaaaaaa22222222888888882222222288888888222222222222aaaa222222222222aaaa22222222222222222222aaaa2222aaaa222222222222222222222222aaaaaaaa2222222222222222222222222222222222220000aaaa000022220000aaaa0000
  | 5 => 0x80808080808080808080808080808080808080808080808080808080000000008080808080800000808080808080000080808080000000008080808000000000808000008080000080800000808000002222aaaaaaaaaaaa2222aaaaaaaaaaaa2222aaaa2222aaaa2222aaaa2222aaaa2222aaaa000000002222aaaa00000000
  | 6 => 0x8888000000000000888800000000000088008800880088008800880088008800880088008800880088008800000000008800880088000000880088008800000088008800000000008800880000000000880000008800000088000000880000008080aaaa8080aaaa8080aaaa8080aaaa80808080aaaaaaaa80808080aaaaaaaa
  | 7 => 0x88888888000000000000000000000000888888008888880088888800000000008888808088888080888880800000000088880000aaaaaaaa88880000aaaaaaaa88880000888800008888000088880000888800008888000088880000000000008888000088880000880000008800000088880000888800000000000000000000
  | 8 => 0x8888888888888888808000008080000088888888888888880000888800008888888888888888888800000000888888888888888888888888000000000000000088888888888800008888888888880000888888888888000000000000000000008888888800000000888888880000000088888888000000008888000000000000
  | 9 => 0x88888888aaaaaaaa88888888aaaaaaaa88888888aaaaaaaa00000000aaaaaaaa888888888888888888888888888888888888888888888888888888880000000088888888888888888888000088880000888888888888888888880000000000008888888888888888880088008800000088888888888888888080808000000000
  | 10 => 0xa080a080a0808080a080a080a0808080a080a080a000a000a080a080a000a000a000a000a000a000a000a000a000a000a000a000a0000000a000a000a0000000a0008000a0008000a0008000a00080008888aaaa8888aaaa8888aaaa8888aaaa8888aaaa8888aaaa0000aaaa0000aaaa8888aaaa0000aaaa8888aaaa0000aaaa
  | 11 => 0xa0a08080a0a08080a0a08080a0a08080a0a08080a0a08080a0a08080a0a00000a0a08080a0a00000a0a08080a0a00000a0a00000aaaaaaaaa0a00000aaaaaaaaa0a00000a0a00000a0a00000a0a00000a0a0000000000000a0a0000000000000a080a080a080a080a080a080a080a080a080a080a080a080a080a080a000a000
  | 12 => 0xa0a0a0a0a0a00000a0a0a0a0a0a00000a0a0a0a0a0a00000a0a08080a0a00000a0a0a0a0a000a000a0a0a0a0a000a000a0a0a0a0a000a000a080a080a000a000a0a0a0a0a0008000a0a0a0a0a0008000a0a0a0a000000000a0a0a0a000000000a0a0a0a0000000008080808000000000a0a0a000a0a0a000a0a0a000a0a0a000
  | 13 => 0xa0aa80aaa0aa80aaa0aa80aaa0aa80aaa0a0aaaaa0a0aaaa0000aaaa0000aaaaa0a0aaaa0000aaaaa0a0aaaa0000aaaaa0a0a0a0aaaaaaaa00000000aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a000a000a0000000a0a0a0a0a0a0a0a0a0008000a0008000a0a0a0a0a0a0a0a00000000000000000
  | 14 => 0xa800a000a000a000a800a000a000a000a8008800a0000000a8008800a0000000a8008000a0008000a8008000a0008000a2a2a2a2a2a2a2a22222222222222222a2a2a2a222222222a2a2a2a222222222a2a22222a2a22222a2a22222a2a22222a0aaa2aaa0aaa2aaa0aaa2aaa0aaa2aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa
  | 15 => 0xa8a88080a0a08080a8a88080a0a08080a8a80000a8a80000a8a80000a8a80000a8a80000a8a80000a8a80000a0a00000a888a888a888a888a000a000a000a000a800a800a800a800a800a800a800a800a800a800a800a800a800a800a000a000a800a800a000a000a800a800a000a000a800a000a800a000a800a000a000a000
  | 16 => 0xa8a8a0a0a8a8a0a0a8a8a0a0a0a0a0a0a8a8a0a0a8a8a0a0a0a0a0a0a0a0a0a0a8a8a0a0a8a8a0a08888000088880000a8a8a0a0a0a0a0a0a8a8a0a0a0a0a0a0a8a8a0a088880000a8a8a0a088880000a8a88888a8a88888a0a00000a0a00000a8a88888a0a00000a8a88888a0a00000a8a8888888888888a8a8888888888888
  | 17 => 0xaa000000aa000000aa000000aa000000a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a0a0a0a0a8a8a8a8a8a88888a0a0a0a0a0a00000a8a8a8a8a0a0a0a0a8a8a8a8a0a0a0a0a8a8a8a8a0a0a0a08888888800000000a8a8a8a888888888a0a0a0a000000000a8a8a0a0a8a8a0a0a8a8a0a0a8a8a0a0
  | 18 => 0xaa00a000aa00a000aa00a000aa00a000aa00a000a000a000a800a000a000a000aa008800aa008800aa008800aa008800aa008800aa008800aa008800aa000000aa008800aa0088000000000000000000aa008800aa000000aa008800aa000000aa008800a0008000aa008800a0008000aa00880000000000aa00880000000000
  | 19 => 0xaa00aa00aa00aa000000000000000000aa00aa00aa000000aa00aa00aa000000aa00aa00aa000000aa008800aa000000aa00aa00aa0000000000000000000000aa00aa00a000a000aa00aa00a000a000aa00aa00a000a000a800a800a000a000aa00aa0000000000aa00aa0000000000aa00aa00000000008800880000000000
  | 20 => 0xaa88aa88aa888888aa00aa00aa000000aa88aa88aa00aa00aa88aa88aa00aa00aa88aa00aa88aa00aa88aa00aa88aa00aa88aa00aa88aa00aa00aa00aa00aa00aa88a888a888a888a800a000a000a000aa880000aa880000aa880000aa880000aa880000aa880000aa880000aa000000aa00aa00aa00aa00aa00aa00aa00aa00
  | 21 => 0xaaaa000000000000aaaa000000000000aaaa0000000000008888000000000000aaaa0000000000000000000000000000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a8a0aaa0a8a0aaa0a8a0aaa0a8a0aa88aa88aa88aa88aa88aa88aa88aa88aa88aa88aa88aa88aa88aa88aa00aa00aa88aa88aa888888aa88aa88aa888888
  | 22 => 0xaaaa0000aaaa0000a0a0000000000000aaaa0000aaaa00008888000088880000aaaa0000aaaa00008888000000000000aaaa0000aaaa00008080000080800000aaaa0000aaaa00002222000022220000aaaa0000aaaa000000000000aaaa0000aaaa0000aaaa00000000000000000000aaaa000088880000aaaa000088880000
  | 23 => 0xaaaa808080808080aaaa808080808080aaaa2222aaaa2222aaaa2222aaaa2222aaaa2222aaaa22222222222222222222aaaa222222222222aaaa222222222222aaaa0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaa00000000aaaaaaaaaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa000000000000
  | 24 => 0xaaaa8888aaaa0000aaaa0000aaaa0000aaaa8888aaaa00008888888800000000aaaa888888888888aaaa888888888888aaaa888888888888aaaa000000000000aaaa8888888888888888888888888888aaaa888800000000aaaa888800000000aaaa8080aaaa80808080808080808080aaaa8080aaaa0000aaaa8080aaaa0000
  | 25 => 0xaaaaa0a0aaaa0000a0a0a0a000000000aaaaa0a0a0a0a0a0aaaaa0a0a0a0a0a0aaaaa0a0a0a0a0a0aaaa000000000000aaaaa0a0a0a0a0a0a8a8a0a0a0a0a0a0aaaa8888aaaa8888aaaa8888aaaa8888aaaa8888aaaa8888aaaa8888aaaa0000aaaa8888aaaa8888aaaa888800000000aaaa8888aaaa0000aaaa8888aaaa0000
  | 26 => 0xaaaaaaaa000000008888000000000000aaaaaaaa000000008080808000000000aaaaaaaa000000002222222200000000aaaaaaaa000000000000aaaa00000000aaaaaaaa000000000000000000000000aaaaaa00aaaaaa00aaaaaa00aaaaaa00aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa0000aaaa8080aaaa0000
  | 27 => 0xaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaa0000aaaa0000aaaaaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaa000000000000aaaaaaaa00000000aa00aa0000000000aaaaaaaa00000000aa00880000000000aaaaaaaa00000000a0a0000000000000aaaaaaaa000000008888888800000000
  | 28 => 0xaaaaaaaa88880000aaaaaaaa00000000aaaaaaaa888800008888888888880000aaaaaaaa888800008888000088880000aaaaaaaa888800000000000000000000aaaaaaaa808080808080808080808080aaaaaaaa80800000aaaaaaaa80800000aaaaaaaa22222222aaaaaaaa22222222aaaaaaaa222222222222222222222222
  | 29 => 0xaaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0aaaaaaaaa0a08080a0a08080a0a08080aaaaaaaaa0a00000a0a00000a0a00000aaaaaaaa88888888aaaaaaaa88888888aaaaaaaa88888888aaaa000088880000aaaaaaaa888888888888888888888888aaaaaaaa888888880000000000000000aaaaaaaa88880000aaaaaaaa88880000
  | 30 => 0xaaaaaaaaaaaa00000000000000000000aaaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaaaaaaa00aa00aa88aa88aa00aa00aaaaaaaaaa00aa00aa00aa00aa00aa00aaaaaaaaaa008800aaaaaaaaaa008800aaaaaaaaaa008800aa008800aa008800aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0a8a8a8a8a0a0a0a0
  | 31 => 0xaaaaaaaaaaaaaaaa0000aaaaaaaaaaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaaaaaaaaaaaaaaaaaa00000000aaaaaaaaaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaa8888aaaa0000aaaaaaaaaaaa0000aaaa0000aaaa0000aaaaaaaaaaaa00008888888888880000
  | 32 => 0xaaaaaaaaaaaaaaaa8888888888880000aaaaaaaaaaaaaaaa8888888800000000aaaaaaaaaaaaaaaa8888000088880000aaaaaaaaaaaaaaaa8888000000000000aaaaaaaaaaaaaaaa8080808080808080aaaaaaaaaaaaaaaa2222aaaa2222aaaaaaaaaaaaaaaaaaaa22222222aaaaaaaaaaaaaaaaaaaaaaaa2222222222222222
  | 33 => 0xaaaaaaaaaaaaaaaaaa00aa00aa00aa00aaaaaaaaaaaaaaaaaa00aa00aa000000aaaaaaaaaaaaaaaaaa008800aa008800aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaa0a0a0a000000000aaaaaaaaaaaaaaaaa0a00000a0a00000aaaaaaaaaaaaaaaaa0008000a0008000aaaaaaaaaaaaaaaa8888888888888888
  | 34 => 0xaaaaaaaaaaaaaaaaaaaaaaaa00000000aaaaaaaaaaaaaaaaaaaa888800000000aaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaaaaaaaaaaaaaaaaaa000088880000aaaaaaaaaaaaaaaaaaaa000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x800ad5fffffffe00000e67897ffc004ffe7ffffff0000070ffffe3e0026cffffffff800003871e3fff0000fffffffffc00000007fffff
  | 1 => 0x52a00000000000001987680000028054000000000000cc001da2002fdf6ffffff8000039ffe7f330015feaffffffc00001ccfff897
  | 2 => 0xf80f800000000000ffc003fc0007c000000000000007fe000000001930d80000000000078e1c0ee000a555800000000000330ed76e
  | 3 => 0xffff800000000000fffffffc0007ffd6000000000007fffffdb8003ffc0000000000003fffff000001f55f800000000001ff8ed7fe
  | 4 => 0xfffad5fffffffffffffe67897fffff83ffffffffffffff801ffffffffc003ffffffffffffc00000fff001ffffffffffc00001ffffffff
  | 5 => 0x8ff07ffffffffe01fff003fffffc7f83f83ffffff00fff801ffe01c2a80aab0000000066d8001daeddffe0abffffffffffffe00712fff
  | 6 => 0xfff07ffffffffffffff003fffffb8003ffc000000ff000001ffffe3ffc1fd5fffffffffffc00fff12f1ff5feaffffffc03fffccfff897
  | 7 => 0xd339b3c9ffffffc61c7e1c78fc45afbef9dffffff1f33f8ffc7e1e6ffde3cfffffff8ffffc7f01f0ff61ef1e73fffffc7c07e3f80f878
  | 8 => 0xf55aff57fffffffe649e67ffc4bfaad6affffffffff324f33c4bfffd56b554ffffffff992799e25122e01501f0000003fc001cc8007f8
  | 9 => 0x7aaaaa54000001ff9b6e647684b7ffd6affffffffffffff33c4bffc2aab56b0000000066db99e25eddfff5aaaffffffffffffccf12897
  | 10 => 0x4002000000000000180000307ffd7fffffffffffffff33ffffffffebfd5ffffffffffff99fff12e0015fe0000000000001ccfff800
  | 11 => 0x884082400000001830180060330442040000000000c180c00300000010208000000000000600180c000081000000000000003000c000
  | 12 => 0x200000000000000000700000000004000000000000000001c023fd1fc9ffffff807ffc60fff0cfffe811ffffffffffffe3000c7ff
  | 13 => 0x5000000000000000198000000500104200000000cc0000381c182800800000000006600001c00000000410000000000000000e0700
  | 14 => 0x500a800000000000198003b400028000000000000000cc000000000002000000000000000000e00000000000000000000000000000
  | 15 => 0x502900000000000cc00cc38000022142000000000060c066018001ffea01ffffffffffffe330007ff
  | 16 => 0x52aa80000000000019876bb400000000000000000000000000000014a80000000000000661da000000a00000000000000033000000
  | 17 => 0xaa40020000000019b6180000300550150200000000cdb0003b40182a8002b0000000066d800000edc154000000000000336c00000000
  | 18 => 0xaa500a8000000019b6198003b40552800000000000cdb0cc0000002a808200000000066d8001c0e00154810000000000336c3000c000
  | 19 => 0xfff52afffffffffffff19876bfffff8007ffffffffffff800001ffc2a94aab0000000066d8661daedc154a54000000000336c330ed000
  | 20 => 0x8000004000000018000000000347fabfd7ffffff00fff8cdfffdbe3fc1fc1ffffff807ffc00fff00f1feafe0ffffffc03ffe337ff807
  | 21 => 0x884482400000001830183860330602240300000000f000c1c3001c300100180000000780000e0000e000080000000000000000700000
  | 22 => 0x20060030000000380001e00003800030000000000000000f000000032112098000000078c060e180ce1908900c00000003c603070c007
  | 23 => 0x28860834000000398301e00603b144304180000001cc180f00301c0801820c0000000e0000780180e1ffec01ffffffffffffe3c0007ff
  | 24 => 0x8064c04000000018001e38700300032600000000000000f1c38000001020000000000000060018000580c806c00000073c003c700077
  | 25 => 0x20064c30000000380001e387038100304180000001c0000f00301c0301930180000000780078e1c00e1808900c00000003c003070c007
  | 26 => 0x2cc64c3600000039e381e38703b966020000000001cf1c001c00000b3000010000000e78e00000000c5980000000000073c7000000000
  | 27 => 0xb8f78f3dfffffe3f83f1fc07c3f57f83f83ffffff1cfff801ffe01e3fd9fc1ffffff807ffc78fff00fffe001ffffffffffffe000007ff
  | 28 => 0xf55edd53fffffffe649fe78f448faaf6ab9ffffffff324ff3c4a3c6f7df7cfffffff8ff9fc7fe3f0ff79ef9e7ffffffc7fc7e3ff0f87f
  | 29 => 0xc00400600000001e0000380003800010000000000000000038000020000010000000060000000000dfbb5aaa7ffffffffcf3ccf12891
  | 30 => 0xe00608600000001f80003f03838700300300000000fc0001f8001c300180180000000780000fc000e1800800c00000003c0000700007
  | 31 => 0x28870834000000398301f80603b1003805c0000001c0000fc001de0801c00c0000000e00007e0000e01d40800c00000003f6c00700007
  | 32 => 0x74ca8000000000001fb873b4155300180000001ccdb0f00001c0801ca8c0000000e00007e1da0e0154e55580000000336c3f0ed76e
  | 33 => 0x2cc74c3600000039e381fb8703b9663261b0000001cf1c0f1c381dcb31402a0000000e78e066000ed0598e986c00000073c703f70e077
  | 34 => 0x2cc76e3600000039e381fbf783b966295000000001cf1c0cc3b40002a993000000000066d878e1c000598e997c00000073c703f70e77f
  | 35 => 0x400800c0000001c0000e00003c01773b75f0000001cfdf0fdfbddfcbb9db8d8000000e7ef87efde0ee554c98600000007336c3c70e070
  | 36 => 0x4a000000000001c19800000000020041060000000e0000700381e002020801000000006003801c000c0010400000000000001c00e0000
  | 37 => 0x4c0840c6000001c1e00e03803c38600200300000000f00001c0001d2820831000000706603801c0f0c9410418000000383301c00e0780
  | 38 => 0xc08700600000001e00e03f80038600300300000000f00001f8001c0021c0000000000000380fe00000000400000000000000000e0000
  | 39 => 0x4f000000000001c1fc00000000020043860000000e0000701fc1e010020830000000700003801c0f00800000000000038000000000000
  | 40 => 0xea0400600000001fb600380003a0068074000000e00007cc001fa10034030000000700003e6000f009e10e18c00000383f81c07f0787
  | 41 => 0x4aa870c0000001c19b6e03f83c02786bd63000000e0fe07cdff5e1d3c35c3b800000707f03e6fe0fde9e10e18c00000383f81c07f0787
  | 42 => 0x6ece6cf6000001f9fb8fe3f73fba7d6bd77000000e0ffb7cdff5fbd3eb5eb1800000707fdbe6ffaf0e955af5d80000038336df37fd7ee
  | 43 => 0xf800000000000000ffc0000000028000000000000000cc000000000000000000000000000000000df9cf9ec000003f3ff1fc7fe7f7
  | 44 => 0x700a8050000001fe000e64000483800007c000000ff000000001fe1c0000000000007f800000000000001f015000000000001ff800768
  | 45 => 0x70060000000001fe0001e00000038028054000000ff0000cc001da1c0140000000007f800066000000e0080040000003fc00030000060
  | 46 => 0xffff80fffffffffffffffc003fffff8007ffffffffffff800001ffdc03e03e0000007f8003ff000ff0e01f0000000003fc001ff800000
  | 47 => 0x88f882400000001830ffc060337aafeafdffffffff324fffc4bfe7d56b554ffffffff992799e25123eabfaaa7fffffffcc93fff12891
  | 48 => 0xaa52aac000000019b619876bb70007d500000000000007fe3b4001e2102090000007fe0c0600180cce01f11f0000003fc001ff80c7f8
  | 49 => 0x700f80f8000001fe000ffc003fc38029500000000ff0000cc3b40002abeaab0000000066dbff1daedc155f00000000000336dff800000
  | 50 => 0x7aafaafc000001ff9b6ffc76bff3d57d57c000000ffcdb7fe3b5fe1eabea800000007fe6dbff1da000e01f55f0000003fc001ff8ed7f8
  | 51 => 0x70064c00000001fe0001e3870001667e61b0000001cf1c7ffc381dcb33e0000000000e78e3ff000000598e986c00000073c703f70e077
  | 52 => 0x3f87f87f000000fffe07fffc1ffdf33f33f8000007ff8e3ffe1cffee01f11f0000003fc001ff80c7f8
  | 53 => 0x50000000000000001980000000020400000000000000c0030000002b54000000000000399e250000000fe0000000000000007ff800
  | 54 => 0x8700000000000000e03f80000004100000000000000700380000001800000000000000078000000000a540000000000000330ed000
  | 55 => 0x8fffff07fffffe01ffffffffc03c7f83f83ffffff00fff801ffe01c003ffc0000000000003fffff000001f000000000000001ff800000
  | 56 => 0x884082400000001830180060330007ff90000000000007ffffe183d57ffd4ffffffff9927fffff123eab5aaa7fffffffcc93ccf12891
  | 57 => 0xfff0000000000000fffffc0000029554000000000000cc3b5da0001402a00000000000066000ed0000000000000000000000000000
  | 58 => 0xaaf80a8000000019b6ffc003b40552955600000000cdb0cc3b5db82a800000000000066d800000000001fff5000000000001ffffff68
  | 59 => 0x2cc64c3600000039e381e38703b9443041a0000001cc180f00301d8801800c0000000e0000780000e0155fff580000000336dffffff6e
  | 60 => 0x4a0fffc4000001c1980ffffffc325041062000000e0cc0700381e18b33ffcd8000000e78e3fffff0ee598edc6c00000073c703f7ef077
  | 61 => 0x70000000000001fe000000000002787ffe3000000e0fe07fffffe1d3c35eb1800000707f03e6ffaf0e9e10e18c00000383f81c07f0787
  | 62 => 0x700ffff8000001fe000fffffffc3807d57c000000ff0007fe3b5fe1c03e03e0000007f8003ff000ff0e00a5550000003fc000330ed768
  | 63 => 0xfff07ffffffffffffff003ffffffff83f83fffffffffff801ffe01fffc003ffffffffffffc00000ffeffe00000000003ffffe00000000
  | 64 => 0x7ff40824000001fffff180060337ffd7fabffffffffffff33ffe25fffeb57fffffffffffff99e25ffffff5aaa7fffffffffffccf12891
  | 65 => 0x7ff52aa8000001fffff19876bb43ffa9500000000fffff8cc3b4001ffd402a0000007ffffc66000ed0ffea0000000003ffffe33000000
  | 66 => 0x7ff64c00000001fffff1e3870003ffb0018000000fffff8f00001c1ffc00010000007ffffc0000000cffea5558000003ffffe330ed76e
  | 67 => 0x7ff870c6000001fffffe03f83c3bffc3860000000ffffff01fc1e01ffe08310000007fffff801c0f0cffec986c000003ffffe3c70e077
  | 68 => 0x7fffaa00000001fffffffc768003fffc07c000000fffffffe001fe1fffe02a0000007fffffff000ed0ffff0000000003fffffff800000
  | 69 => 0xfffffe00000003ffffffffff800
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x2600000421000d98000000000000c000001045908100000000000005800000820807660000000000001c00000001241b7
  | 1 => 0x5800000288b21020000000000002a00000144100c88000000000000c8000018a480522000000000000540000084324095
  | 2 => 0x76000006a9201d98000000000003800000354900800000000000001b8000012864836e000000000000b80000051164326
  | 3 => 0x7e000006a9b21db8000000000003e00000354d90c98000000000001e000001aa6c8408000000000000fc00000d53643b7
  | 4 => 0xfa6daa92421002fd800000000007c76d5490004917fc00000000003e1b6aa4800000bf6000000000000fc00000d53643b7
  | 5 => 0xff00e0156d002dfcdb8000000007f80400ab68016fe010000000002aae312e6d80035aadc000000000abf0db5db600412dfb
  | 6 => 0xfff8edbfff002dfeff8000000007ffc76dfff8016ff7fc000000003fd02a45db400b7f12a000000001fe05402ada847bf895
  | 7 => 0x1333291461c7a1c68f04000000007af8c01723f8ab06e12000000003c3c600b80fc5501709000000001e1e3005c07e2a80b848
  | 8 => 0x155542bb4649c679b44a80000000aaaa13da324e3384a6cc0000000555508ed192719c2512200000002a01f4ffd5258ca005fb
  | 9 => 0x15aa42bb5324c65d684a80000000aaafd3ff76de3384b7ec00000005556e95bb36f19c25ad400000002aaa84768c938ce12891
  | 10 => 0xfffffffe80094408810180000b100000000afffd7fffffe33eff7fc000000057fd0aed5db719f7f12a00000002bfe0524aadb8cfbf804
  | 11 => 0xfffffffe88894c09830180960b37fffffff4444a404c180c04b0113fffffffa222530260c0602582cdfffffffd110090020403012c004
  | 12 => 0xfffffffe0a005801100288f21027fffffff00052a20440144101c8bfffffffa3fe530275f460b7f2cdfffffffd111f9db75643012c5ff
  | 13 => 0xfffffffea0005000000398201007fffffff05052e20cc0144791c9bfffffff828296106600a23c8c09fffffffc1414b883300511e4726
  | 14 => 0xfffffffea00bd44a892398203b57fffffff5005e8254491cc101923fffffffa802f512a248e6080ed5fffffffd4017009512422000448
  | 15 => 0xfffffffeaaa00001124110448007fffffff5505ec25cc91cc791933fffffffaa22f612e2c8e62d8c99fffffffd401fadb5524730407fb
  | 16 => 0xfffffffeaaabdc4b9b6398f6bb77fffffff5555c025cdb088225123fffffffaaa816004490e63da409fffffffd5540a002248730c9200
  | 17 => 0xfffffffeaaabc44b9b619044ab57fffffff5555c425cdb0886b5133fffffffaaaae112e6d844112ad5fffffffd5557009736c22089448
  | 18 => 0xfffffffeaaabd44b9b639864bb57fffffff5555e825cdb1cc325923fffffffaaaaf712e6d8e63daeddfffffffd5557909736c321ad44c
  | 19 => 0xfffffffeaaafdedbbb6398f6bffffffffff5557c36dddb0882257effffffffaaaaf712e6d8e63daeddfffffffd5557b09736c731ed64c
  | 20 => 0xfffffffe080c6e91a004a1920dbffffffff57fdee25eff9cd7ffdbbfffffffabfee212f7fc44b7f899fffffffd5fe0b002ada735ffa04
  | 21 => 0xfffffffe8c8d6e99e305a3960fbffffffff46463748f102d1cb06dffffffff83031ba4780128e4836ffffffffc1818dd23c00947241b7
  | 22 => 0xfffffffec00d66b8a105e1000f9ffffffff600030100002f0800003fffffffa3235ba678c168e583effffffffd191add33c60b472c1f7
  | 23 => 0xfffffffec88d6eb9a305e1960fbffffffff6446b75cd182f0cb07dffffffffb2235bae68c1786583effffffffd801fcdf5524bc2005fb
  | 24 => 0xfffffffecccc6eb1e285e3970dbffffffff66603410a142f1cb8013fffffffb330120850a070a5c009fffffffd981add73c20bc7241f7
  | 25 => 0xfffffffecccd6eb9e385e3970fbffffffff6666b75cf1c2f1cb87dffffffffb3331bac78a178e5c36ffffffffd9998dd63c50bc72e1b7
  | 26 => 0xfffffffecccd6eb9e385e3970fbffffffff6666b75cf1c2f1cb87dffffffffb3335bae78e178e5c3effffffffd999a0173c702840a040
  | 27 => 0xfffffffef8fdeebfa3f5f597cffffffffff67fe845cfbe8a16fe113fffffffb3fc1a0855b578f7f009fffffffd999f0df7d742840a5fb
  | 28 => 0xffffffffddd46bb5669de79f44affffffffeaaeb3de72cef384a7cffffffffbf7f7baff9fd7de7f3fffffffffdf9fbdd7fc7ebef2f9ff
  | 29 => 0xfffffffe0c0c7e91e006abb21dbffffffff05063f48d80354f90edffffffff82031fa46801aa6c876fffffffffbbba477bcf3ace1a8d1
  | 30 => 0xfffffffe0e0e7ed1f806abf23dbffffffff07073f68fc0355f91edffffffff83831fa47c01aafc876ffffffffc181cfda3d00d57647b7
  | 31 => 0xfffffffee88d7eb9a307f9b61fbffffffff7007fb7d5493fc901feffffffffb803fdbeaa49fe480ff7fffffffd5d5fddb7f6cb67ad5ff
  | 32 => 0xfffffffeeccbfc6bcba7fbb73b77fffffff7557f37dddb2f8a257effffffffbaab5fae6cd1fe7da7effffffffdd557f8d736cff3ed76e
  | 33 => 0xfffffffeeccffefbeba7fbb73ffffffffff7667f77df5d2f9cb97fffffffffbb33f53efae8f6894ed5fffffffdd99afd73c70ff76e3f7
  | 34 => 0xfffffffeeeed7eb9f3c7fbf79fbffffffff7776ac5cf9e1ed7bc913fffffffbbbafa1af6f97cf5e899fffffffdd99ffdf7d74ff76e7ff
  | 35 => 0xffffffff000e77d0a80ea9203d9ffffffff7777ff7dfdf3fdfbdffffffffffbbbbffbefef9fefdeffffffffffddddfddf7f7cbe7af5ff
  | 36 => 0xffffffff0a0e01d1b80800402007fffffff85073fe8dc0754f91edffffffffc2831fe46c03aa7c876ffffffffe1400f202201d53e4204
  | 37 => 0xffffffff0c0e7fd1e80eabb23dbffffffff86063fc8f00755d90edffffffffc2839ff46e03aa7c8f6ffffffffe141cffa3701d53e47b7
  | 38 => 0xffffffff0f0c7f91f40eabfa1dbffffffff87863fc8fa0755fd0edffffffffc3c01e405503aafe8409fffffffe1e00b202a81515f4204
  | 39 => 0xffffffff0f0e01d1fc0802482007fffffff87873fe8fe0755fd1edffffffffc3c39ff47f03aafe8f6ffffffffe1e1c03a3f8100490400
  | 40 => 0xffffffffaeafffdbfb6fbbf6bffffffffffd007fbed5497dc901feffffffffe803fdf6aa4bee480ff7fffffffe1e1cffa3f81d57f47b7
  | 41 => 0xffffffffafafffdbff6fbbfebffffffffffd7d73fe8ff27ddff5edffffffffebc3fff6ff4beefe8fffffffffff5e1fffb7fa5f77f47ff
  | 42 => 0xffffffffcecf7ff9fb8febf73fbffffffffd7d7ffedffb7ddff5ffffffffffebebfff6ffdbeeffafffffffffff5f5fffb7fedf77fd7ff
  | 43 => 0xfffffffff0007124000ffd201007ffffffff80028920005ee100803ffffffffc000049000255000001ffffffff9f9efff3ff1fd7fe7f7
  | 44 => 0xfffffffff00fa3fea92d750026cfffffffff807c3ff5494aa0017efffffffffc03e07faa4a55000891ffffffffe017eadd125ffa4076a
  | 45 => 0xfffffffff00fe1fea92df5002247ffffffff807eaff5495ee101dabffffffffc03f47faa4af7080c91ffffffffe01f8bfd5253a80056a
  | 46 => 0xfffffffff00ff7fea92ffd203fdfffffffff807c3ff5494aa0017efffffffffc03fdffaa4bff480ff7ffffffffe01fe3fd525ffa40648
  | 47 => 0xfffffffff8897d2d830ffdb61b37ffffffffaaffbff76dfff94bfefffffffffd57e8ffbb6f5dc259b3ffffffffeaa8e768c93ffe52a91
  | 48 => 0xfffffffffaabdd6f9b6bdcf6bb77ffffffffd503c928927fefb4813ffffffffe23f37feaca75258addfffffffff11fffff565ffb6c7ff
  | 49 => 0xfffffffffaaff7ffbb6ffd64bfdfffffffffd57ecffddb5ee7b5933ffffffffeaaff5be6dbff7daeddfffffffff557e2df36dffac9648
  | 50 => 0xfffffffffaafffffbb6ffdf6bfffffffffffd57ffffddb7fefb5fffffffffffeabfe7feedbff7dac99fffffffff55fffff76dffbed7ff
  | 51 => 0xfffffffffccfe9ffebadf7972267ffffffffe66bfdef1c7ffdb8fdffffffffff335c6f78e3ffc94481fffffffff99aff7bc71fff6e3f7
  | 52 => 0xfffffffffff0012556d9564dc007fffffffff87fffffe97fffd1ffffffffffff33fffffaebffedcffffffffffff99fffffd75fff6e7ff
  | 53 => 0xfffffffffff0512556dbde6dd007ffffffffff82492ab6ceb6fe013ffffffffffc084955b75dd37001ffffffffffe0124aadb2adbf804
  | 54 => 0xfffffffffff0792556dfffffd027ffffffffff83c92ab6fffffe813ffffffffffc184955b77dd37001ffffffffffe0b24aadb7bdffa04
  | 55 => 0xfffffffffff0792556dfffffd027ffffffffff80492ab6cab6fe013ffffffffffc1e4955b7fffff409ffffffffffe0e24aadbffedba00
  | 56 => 0xfffffffffff94d2dd7d9d6dfcb37ffffffffffcbe96ebefffffed9bffffffffffd1eed5db7fffff52bffffffffffe8476aedbaee9b891
  | 57 => 0xfffffffffffbf96fdffffffff267ffffffffffdeeb7effdef7ffdbbffffffffffef55bf7fef79b7ed5fffffffffff702dfbff2ac9bc48
  | 58 => 0xfffffffffffbf56fdfffff6dfb57ffffffffffdeeb7effdef7ffdbbffffffffffee05bf7fe55937891fffffffffff7fadfbffffffff6e
  | 59 => 0xfffffffffffd6fbdf7ddf7dfcfbfffffffffffeb7defbeefbefe7dffffffffffff59ef7df77dd373e7fffffffffff7fadfbffffffff6e
  | 60 => 0xfffffffffffe7ff5fedffffffdbffffffffffff3ffaff6ffffffedffffffffffff5fef7df7fffff7effffffffffffaff7befbfffffbf7
  | 61 => 0xffffffffffff81fffff9564de247fffffffffff3ffaff6ffffffedffffffffffff9ffd7fb7ffffff6ffffffffffffcffebfdbffffffb7
  | 62 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffdb7ff7ffffffffffffbbfffff7bdfff6e
  | 63 => 0xffffffffffff8ffffff956dfeffffffffffffffc4fffffcab6ff133fffffffffffe1fffffe55937bf7ffffffffffff03fffff2ac9bc48
  | 64 => 0xffffffffffffcdfffff9d6dfeb77fffffffffffd5fffffebbeff377fffffffffffe9ffffff5dd37bf7ffffffffffff47fffffaee9bcd9
  | 65 => 0xffffffffffffddfffffbdefffb77fffffffffffecfffffdef7ff933ffffffffffff57ffffef79b7ed5ffffffffffffa3fffff7bcdbe48
  | 66 => 0xffffffffffffe9fffffdf7dfe267ffffffffffff3fffffefba6f7efffffffffffffbffffff7df7fbffffffffffffffbbfffff7bdfff6e
  | 67 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffbefbfdff
  | 68 => 0xfffffffffffff9fffffffffff267ffffffffffffbffffffffb6ffefffffffffffffd7fffffffdb7ed5ffffffffffffe3fffffffedbe48
  | 69 => 0x1fffffffffffff3ffffffffffe4c
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0xd85ca8cdf8e83a9ba590773
  | 3, 0 => 0x7e3b1907746c2e5307c474b214084469a84d635474ae4ee41469ae4f04c46c2e5327c47e3a1407f47e3a19677469a80fa2e47e374a63947e3c52a83469a3cd63e474b01408b46c2e52c4447e3892a8847e3ed8a7747e36ca63b46c2e5587c46c2e51e7c47e3a12a84469a80b63d469a80bc3a47e374ea3b469a50d63a47e368a63b474b4540814
  | 4, 0 => 0x69b45405b262b4d72a9358d55f8e865a8108b066eae5407c569ae5406b1eabf1d0a02f8dd5d2c8501ac6eae968a80b64156c2e5407c35ab61729b359115f8db5017c76afc73a80be3b56c2e54065222c3dba9f2f8ed5b0d2479ac88b0d6ea4cd63b57e375405e1d2bf1cadd4a9ad612dd4a9ac76afa57280d64457e3752a8335ab6172a0331115f8d84e9ac76afc6ea40a63b57e375485f1dac51a6a02f8ed5f8dd4a1ac74afc6eaaca63b569b29406b1d2b6172982a9115b0b95019c88ad3501f4d64c5
  | 4, 1 => 0x7aae5306b222bc172a0309115a6b9501ac7cad35ca810e4c57e3a12a6b1babf1b0a0330ed5c8dd5017c76ad35ca5cd64c56eb6172a03e2bf1dcdd500ed5d2b9491ac82afc78b2d408357e3cd206b1daba572a02b1055d2b95021082ad85ca80c044582b75405f1c2bf1ce95358ed61afc6e94c76ad35ca80e04c57e375405f1caba57297359055a6b93d9ac98ae95ca80e04156c2e5407c2aac31ba95340ed628d34a9ac76ad3501f8d64c57e38996a0442b6172ac2a9115b0b94795488afc6d254d63b5
  | 4, 2 => 0x74ae5585520aba5728f2a9055f8dd4aa1876afc6ea54c63b57e3754a5f192bf1dedd4a8ed5a6d2479ac98ae46ea54d63b56c345405b222bf1f6ce502015d2b92a90466ad35c954983656c33172a0222bf1b08f2a8ed5f8f14a98876ad85ca74d644582b752a6b1c2b4d72a02f1315d2d2479ac82afc71254d63b569ae5405f262bf1d8d1502055f8dd3b1ac76ad351280d64c57e375226b1dab4d7294359315d2b9531ac66afc7b264be3b574ae4f26b20ac25ba95298ed5f8ec6428108ad85ca68d6445
  | 4, 3 => 0x6c341406b222b4d7255260d55f8dd4a9c476ad35ca80c04c57e375725424ab4d72a02c1315d2b95022c58ae95ca81026b57e3752a691daba572a02e9055f8ec6028116ad35c9e8d64c574ae5406020ab617297359115a6a1501ac98ad35ca80b24c57e369725326abf1ba95420ed5a6b94a9ac98afc7dafd408e56c2e54064222bf1cadd5017d5b0b94f1ac88ad85ca80e044574b01406b20abf1e8dd2f8ed5a6b95615498ad35ca3caa4c50036172a03e236172992a9115f8dd501bc76afc7db1540845
  | 4, 4 => 0x34d72a0468b95f8f26e9ac76afc6ea55102b5
  | 5, 0 => 0x83b7572a0359099a6b9501ac981f66c2e55ca035911a1cdd5ca70d64d67e375729e359259f8dd4a9ac761e66c2e558a0359119b0b95023cd64467e37172a0359319f8dd4a9ac76376003f1baa02f8a55a6b9501ac983b67e3cdba95358ed9f8e56eb2d406b6003f1ba95298ed5a6b9501acb64c67e3b18ea035905a28d35ca54d64d674ae5406b2087da10dd5ca78d64467e37596a0419ada0cd35ca80d63b67e3697295359359a6b9501ac982f674ae5408b359059e2d85ca80d64467e361729e359359d2b9501acb64167ab6172a0359119e0d85ca80d64467e3757277268dd9f8fb62a80d6376
  | 5, 1 => 0x8337572a02a9119f8dd52a80be3b669b4572a0359319f8fa57280d64d67e36172a033135a10dd5ca80ce4467e3d9baa02f8ed9d2c85ca80d64167e3a1baa02f8ed9f8dd69a80be3b60036172a02207d5b0d25ca80d64468a3f1ba95358eda0afc6ea80be3b67e3b9bab9501359f8dd4aa40d63b669ae554a0359319f8dd4a9ac762966c2e5406b309119f8f35ca40d64d67e36172a0339359f8dd55a54d63b66c2e5406b2a9119d2b953280d64167e3e9b0a0358ed9a6b954a80d64c686bf1bab9299359f6d85ca80d644674b4572a035905800fc6ea54761f57e361a0a0359359a6b950238d64c6
  | 5, 2 => 0x7e39d96a0358ed9d2b9501ac822c67e375729e2b935800d35ca80aa4c57e3ed5ea0401ad800d35c9ac981c57e3b180a0359059f8dd5017c761167e2e5406b20895800fc6ea54d62957e37540992f8ed800fc5ca80d62556c2e5406b311119d2b9501ac821c67e39572a0359059f8d85ca80d64367e36172a03592d9f8dd4a9ac762b669ae5406b26059a12dd5ca54a64d6003a572a02a905400e95c9ac821c50034d72a0358895b0b957a80d64467e3752a6b310eda28d365a80d63b67e375406b1d89d9f8dd5ca81184d600361406b220595a6b9501ac982167e375246b208ed9d2b9501ac82166
  | 5, 3 => 0x893b162a0359059f8dd5ca80be4c674ae5406b208cd800dd5017c7610569ae5406b260d99f8af501ac9a1a689b4d72a0359359b0b9501acb64467e3752a6b1d87d9ecd85ca80d6446003f1ba5f1d8715f8d85023cd63b67e375729531935a0cd35ca80aa4d67e3ed86af501ad9a6b950234d64c6003f1ba6b1d8795f8dd5ca50d64c669b2972a0359319f8dd4aa20d63b66eb6172a02a9119f8e86ea54d63b67e375a695358ed9f8fb5fa80d64d682bf1ba95358ed9f8e865a80d63767e3b172a0409ad9f8dd4a9aca63b67e3b172a02e905800fc6ea80d627569ae5406b260719f8dd5c9d8d64d6
  | 5, 4 => 0x873f1bab92a1359f8ec632e5406b6003a572a02087d5f8dd5027cbe3b674b4972a0359059a6c95ca80d64d67e375405f1d8419f8dd5ca54d24d67237596a0358ed9b0d15ca80d644674ae5406b2a9059a6b956280d64c669ae5408f359319f8dd4a9acd03b66c2e5406b220459b0b9501ac881366c2e5409935911a0add65a80d638674ae5406b208dd9f8e265a80d63b67e3752a6b1d8459d2b956280d641674ae5408f359059a6b9501ac982e67e3757254268d19b0b9501ac881f67e3ed88a0359359f8dd5017c7638686bf1ba95358ed9f8dd5ca80bc4c669ae54055269319f8dd5017c761c6
  | 5, 5 => 0x7e3ad72a0359059b0b9501ac881c60036172a02a9115f8d85ca74d64d67e375729029935a28d35ca80be4d60034d406b26059400d85c9ac881c569ae5406b260d59a6b9501ac982267e3752a6b1d8e19d2b9501ac8226683b7572a035911800e95ca80d62657e3757295359319a6b9501ac983a6003752a6b1d8415f4d85ca80d64467e37572a8358d1800d35ca80981f569b4972a0359319b0b9501ac881667e3c9bab935935a18fc6ea54d63b6003a5406b208595f8ec64280d637669ae5406b2a9319f8dd50204d63b67e36172a02a8ed800fc5017c761157e375405d208ed9f8dd5017c76326
  | 5, 6 => 0x87bf1baa02f8ed800fc4a9ac761157e3c5ba95358ed9f8dd4aa4cd63b68a3f1baa02f8ed9f8ec5ca48d64167e375405f1d8a5800b9501ac881357e37594a0358e99f8dd4a9ac761067c37572a035911a0cec5ca80d63f6722e5406b208eda20fb56a80d64d67e361406b2d8ed9f8dd5ca9cd64d686b75729335935a10fb57a80d64466c2e5409835911a12dd5ca54d64d67e375729e351359a6cb5ca80d64c67e399b0b9501ad9f8dd5017c76376
  | 6, 0 => 0x3f1f2a03593422cfc6eae5246b26905e24fc6eae5406b263ba5bab9501ac9a16700451a6a0359342cc007e3a9bab95007d9f8dd5ca80d64c1db801b0b9501ac9a1067e3b172a03590420f066eae5406b268fdc00fc7da80d64d0db001f8dd5c9ac9a1d67e37572a03596c98efc6eae5406b26805df8dd69ae5405f26bc51f8dd5ca54d64d77e3757295481ac9aefc6eaf572a035935df8dd5cabd408035bbf1bab95a280d64d78437572a0359102cf077e37572a035935c00fc6eae5406710b00228d35ca809a1f6003f1c0dd5ca80d6d067e37572a0358eddf8dd5ca78d66826b801f8cb501ac761160044962a03593422cfc6eae53c6b26885df8dd5ca80d64c17bbf1f4d85ca80d64d7
  | 6, 1 => 0x7e37572a03393442efc7037572a035935e10fc6ea80d65b1db801f8b9501ac9a1367e3e1bab9501ac9aefc7db75406b2682ddf8e56eae5406b26bbf1baba5ca80d64d77e37586b957a80d6e006eae53c6b268419f8dd65a80d63b1bbbf1d4dd5cabd406b700375404d0f85820cfc6eafd72a035935df8dd5cadd406b26b801f8de6ea80d64d68337572a03591082e007e3a9baa035859a0add5cac5406b26b8020cdd5ca80d64467e3ed5ea03593420efc6eae5406b268a1df8dd5ca81066b26bbf1bab94a9acc44d7843f1f6af501ac9af1469b2d72a035935df8dd5ca80d64d003bf1bab9501ac9a3c77e375729e3593488efc6eb21406b208eddf8dd5ca80d64317bbf1bab9501ac962f7
  | 6, 2 => 0x7e37572a84f1ac9ae007e3b172a02087da10fc6eae53c6b26bbf1f6af501ac9a3777e37572a03593480efc69b0972a035935c00fc7cb75404d0fb3f1bab95019c9a4477e37572953594c9aefc76b7572a035935c00fc6eae5406b11300000d35ca80d64c57e37572a0411ac9af147e37596a0358eddf8dd65a80d63b14bbf1bac45ca80d64d77e37572a03593042efc6eb6172a0358edc00f76eae5404d0fb419f8ec5ca80d64177e3b172a0359046eefc6eae53c6b26875dfadd5cac5406b26b80172a035884221060037572a0359341cc007e37596a01d87d801126eac5404d0fb3f1bac7501ac9a4177e37572a03593494e00003a572a0359055f8dd5ca80be4d08bbf1d4dd5ca80d6627
  | 6, 3 => 0x37572a03593020cfc6eb2d406b1d8addf8dd5ca80d64d073c51f8dc5ca80d64d77e36172ae501ac9af1469ae5406b268edc011469ae5406b10b001f8fb57a809a1f67e3b172b1501ac82e006eb6172a035911800fc76280d6410b33f1bab8501acb64d78a34d72a03596c9aefc6eae5406b3410ddf8dd65a80d6621db801f8dd5ca80d62468937562a0359889aefc6eae5406b21885c00dd5ca80ce4d083001f8a02687c2c1167e3ed8aaf501ac9ae007e375726b268799f8dd5ca78d65426bbf1bab9501ac9a4877e375a6b94a9ac9aefc6eae53c6b26841df8dd5ca80d64c0b380210b9501ac881167e37572a03592c82efc6eae55ca035935e28d35ca80d64d17bc19bab9501ac9a447
  | 6, 4 => 0x7e37572a0391ac9aefc6eae52a6b26845df8ec6eae5406b043c21f6dd5ca80d64477e36172a0359849aefc6e2e5406b31135df8dd5ca80d64d113801a6b9501ac9a4c68837572b1501ac9aefc6eae5407435935c00007e375405f1dabf1bab9501ac884377e37572a03593474e006eae540210f8419f8fb6c2e5406b26bbf1bad45ca80d64d77e37572a03593404efc7cb75406b31135e1afc6eae52a6b26b801f8dd65a80d6296833f1b0b9501ac9aefc7537572a03596ddf8ec5ca80d641133c19a6b9501ac9a417003f1d8b9501ac4cc008334d72a035935800dd5ca80d64d07b001bab95017c9a1067e3759ab9501ac9af0a6eae562a035935e24ec6eac5406b26bc49f8dd5c280d64d7
  | 6, 5 => 0x3f1bab94f1343ed1469ae5406b26885df8d85cabd406b26bbf1bab9501ac9a317843f1bab9501ac98efc7437596a0358eddeedd5ca80d64d17bbf1bad365a80d63b77e37572a03593408f137e37572a035935e0afc6eb2d406b1db801f8d8501ac9a1667e37572a0359348af147e36172a035935df8dd5ca54d66826bbf1bab94f270d64d77e37572a03593448efc6eb5d72a035935df8dd60280d64d20bbf1bab95aa80d64d700421bab9501103ecfc6eae5406b28135e24dd58a80d64d17bbf1bab95019c9a10783bf1bab9501ac86f087e37572a033935df8e75ca80d64d1db801baa0358842c1060037572a03590c20cfc6eb2972a035931df8dd5ca80d64d01b801f8d85ca809a1f6
  | 6, 6 => 0x7e37582b9501ac9ae007e2e540210f845a20dd5cab5406b26bc21f8dd5ca80d6437843f1bab9501ac96efc7dabd5aa035935c00e96ea80d64d0b33f1bab9501ac9a2377e37572a0409ac9aefc6eae5406b260b9e28d35ca80d64d0b3bf1b0b9501acc44d77e37572a0359709ae007bb7572a035885800fc5ca80be4d08b3f1bab9501749a4177e37572a03593454efc6eac1406b2d935e10dd5cabd406b223bf1bab9501ac9a15785b75a6b9501ac9aefc7cb75406b268bddf8dd5ca80d64d23bbf1bab9502109a37700421baa0359102ccfc6eae5408935935c01126eac5406b10b3f1bab9501ac9a147003a5bab9501343ecfc742e5406b268dddf8dd5ca80d64d07bbf1bab95017c9a107
  | 6, 7 => 0x7e37572a03593432e007e3ed5ea0358859f8dd5ca80d64d03bbf1bac95ca80d64d78937562a03593482efc6eae5407335935e20dd69ae5406b26bbf1f6af501ac9a1b700001f8dd4a9ac76afc6eb1572a0358dddf8dd65a80d63b08bc49bab1501ac9a117003f1406b1085822d056eae5406b26911e22fc6eae5406b26bbf1d8b9501ac823f77e37572a0369ac9aefc6eae5406b26861e24fc762e5406b20bbf1bcdd5ca80d64d77e3a9bab9501ac2cefc7dabd406b268bdc00dd5ca54d64d0833f1bab9501ac862d7003f1b0b9501ac76c007e3e5baa035885a10dd5ca80d662223bf1bacf5ca80d64d77e37572a03590c20efc6eae5406b1d821df8ec5ca80d65b20bbf1bab9501ac9a057
  | 6, 8 => 0x3f1baa0359302ccfc6eae53c6b268bde10dd5ca80d65b223bf1d8b9501acd04177e37572a03593044f127e36172a035935df8dc5ca80d64d20bbf9bad35ca80d64d77e3e5baa03593442efc6eae52a6b26841df8dd5ca80d64c1d3b91bab9501ac9a3b77e36172a03596c9aefc742e5406b208eddf8d35ca80d6411dbbf1f2dd501ac9a4177e37572a03590c84e007e37572a02607d9fadd5ca80d64d223bddbab9501ac9a2177e37572a03593460f037e37572a0358ede0add5ca80d64d1c380000d85ca80d64457e37596a0359a076efc6eae5406b26849df8dd5cac9406b26bc49bab1501ac9a2177e37572a0359348cefc712e5406b268ede0cfc6eae5406b263bf1d6dd5ca80d64d7
  | 6, 9 => 0x7e36172a03593422e007e3a972a0358459f8dd6b2e5406b26bbf1b0b9501ac9a1377e37590a0359346ef127e3756ca035935df8dd65a80d63b1c3bf1f6af501acd04d7003f1bab94f1ac42cfc7dabd406b26885df8dd5b280d65b26bbf1d8b9501ac821677fbf1bab9501ac9aee96eae5406b2d935df8dd65ae5406b263801f8dd500843e1667e3758cb9501ac9ae006eb2d406b1d8419f8dd5ca78d64d1a3801f8dd5ca80861f680bf1bab9501ac9aefc6eae5406b2684ddf8e36eae5406b26bbf1bab9501b0d64d77e37572a0359449ae007e2e52a6b268459f8ec642e5406b20bbf1bab950214d64d77e3ed5ea0359689aefc6eae52a9335935e28fc6eae5405f26bc09f8dd5ca80d64d7
  | 6, 10 => 0x823f1bab9501ac9ae007e37572952687da06dd5ca80d64d223bf1bab9501ac9a0677e37572a03593440efc6eb2d406b1d841df8ec5ca80d641163801f6af501ac9a1067e37572a0359389aefc6eae5406e35935e1cfc6eae53c6b26bbf1bab94a9ac9a1e700280d64d0b04420d107e3ed5ea035935c00fc6eae53c5426b3f1bab9501ac8624780375a6b9501ac9aefc7dabd406b26911e10dd5ca80d64408bbf1bab9501ac9a0c77e3cdbab94a9ac9aefc6eae5406b26829df8dd5ca80d64d0bbbf1bad95ca80d64d77e37578b9501ac9ae00762e5406b208419f8dd6aae5406b26bbf1bab950228d64d7003f1bab94a94c9acfc6eae566a035935df8dd501acb6411db80172a02687c22106
  | 6, 11 => 0x20cdd69ae5406b26bbf1b0b9501ac9a167
  | 7, 0 => 0x3f5f8b9501ac9a117003f172a03593c9a1177e37572af501acc44d800401f8dd5ca80d62177e37572b1501acc44d80037572a0359342c107003f1baa0359889a167003f9f8dd5ca80d64d7003f1d8dd5ca809a1f7003f1bac25ca80d64d77e37572a035934822c8003f1babe5ca80d621700449f8b9501ac9a1170037572a035934200878a3f1bacb5ca80d64d8003f172a0359347611700001f8b9501ac42116003f1baa03596c9a3b7003f1bedd501ac9a167003f1a6b9501ac9a4177e37572a035934881687e37572b157a80d64d8003f172a03596c9a117003f1baaf501ac9a1670037572a03593442107003f1a6b9501ac9a117003f1bab1501ac9a1670040df8dd5ca80d64d789421f8dd5ca80d64d87e37572a0359347610800451f8dd501ac9a167003f1bab9501ac42107
  | 7, 1 => 0x7e37572af501ac9a2f800449f8dd5ca809a1f77e37572b1501ac9a2f8003f1bab950134761f700001f8dd5ca80421f6003f176b9501ac9a11700401f8dd5ca80d64d77e37572a0359342c108003f1baa0359345e1678a3f1bab9501ac9a2f8843f1bab9501ac9a168003f172a0359a09a117003f172a035934421177e37572af56a80d64d8003f1bad35ca809a1f700001f8dd5ca80be4d6003f1bab958280d64d700001f8dd5ca80d64c6003f1f6dd5ca80d6217003f172a035934821177e37572a035934421087e37572a03593476378003f1bab9501ac9a0b700001f8dd5ca80ce4d67e37572a035934821087e3edbab9501ac9a2f87e3b1bab958a80d64d8003f1d8dd501ac9a1677e37572a035934221080037572a035934200d77e37596b9501acc44d8843f1bab9501ac9a118
  | 7, 2 => 0x3f1bab9501343e1170000172a03593422106003f1bab9501ac762f77e375a6b9501acc44d8833f1bab9501ac9a41800419f8dd5ca80d64d77e37572a035934823780037572a035934200b7003f1bab9501ac9a3777e37572af501ac9a3b8003f1bab957a80d6217003f172a035934881177e375a6cb5ca80d64d88a449f8dd5ca80d64d800421bab9501ac9a1077e37572b1501ac9a3b8003f1bab958a80d62177e37572af501ac9a1b8003f1baa0359347616700001f8dd501ac421667e37572af501acb64d88a3f1bab9501ac9a3b800451f8dd5ca80d621700001f8dd5ca80d64367e37572a03593476298003f1c2dd5ca80d62177e375a6b957a80d64d87e37572b1501acb64d8003f172a0359342c117003f1baa03596c9a1678a3f1bab9501acb64d8003f1bad3501ac9a167
  | 7, 3 => 0x7e37572af501ac9a2187e37572a03593482268003f1bab9501ac9a2677e37572b1501ac9a218003f1baa0359a09a167003f1bab9501343e167003f1baa035934421678a3f1bab9501ac9a218003f1bab9501ac9a43700001f8dd5ca54d64d6003f1bab9501ac9a4b77e37572af501ac9a4187e3edbab9501ac9a4487e37596b9501ac9a1187e37572b1501ac9a4187e37572af501acb44d8003f1baa03593482167003f1bab9501ac9a297893f1d8dd5ca80d64d87e37572b1501ac9a118003f1baa0359342c117003f1bab950134421f7003f1badc5ca80d64d77e37572a035934762b87e3b1bab9501acb64d8003f1bab950134821f7893f1bab9501acc44d8003f1bab9501ac9a4c77e3edbab9501acd04d87e3edbab9501ac9a2187e37572a0359889a3b8003f1bab9501acc4217
  | 7, 4 => 0x7e3b1bab9501acd04d800449f8dd5ca80d6217883f1bab957a80d64d8003f1bab9501ac762177e37572af501ac9a4487e37572a03596c9a3b8003f1bab9501acb6217003f1baa035934881677e3a1bab9501ac9a3b87e375a6b9501ac9a3b8003f1bab9501ac823b7003f1bad35ca80d621700001bab9501343e106003f1bad85ca80d64d782bf1bab9501ac9a3b800001f8ea6eae5406b67e37572a0359889a218893f1bab9501ac9a2f87e375a6b9501acb64d88a3f1bab9501ac9a1687e37572a035934762f8003f1bab9501ac5e2177e37596b9501acd04d87e37572a0359889a418003f172a03593422107003f1bab950134881f7003edbab9501ac9a107003f1bab95b280d64d700421f8b9501ac9a1177e375a6b9501ac9a2f87e37572af501acd04d80000228d35ca80d64d6
  | 7, 5 => 0x893f1bab9501ac9a4187e37572a03596c9a2187e37572a035934823b87e375a6b9501ac9a218003f1bab9501ac82217003b1bab9501ac9a107893f1bab9501ac9a11800001eedd5ca80d64d6003f1bab9501ac9a1b77e37572a03596c9a418003f1bab9501343e1077e37572a03593476118003f1bab9501ac421177e375a6b9501ac9a41800421f8dd5ca809a1f700415f8dd5ca80d64d7003f9f8dd501ac9a1677e37572a03596c9a11800001f8dd65a80d63b60000224dd58a80d64d60037572a0359889a1077e37572a035934822f87e3edbab9501ac9a108843f1f6dd5ca80d64d87e3b1bab9501ac9a1687e37572a0359345e1180037596b9501ac9a1077e37572a0359889a4480037572af501ac9a10700001baa0359342c10600451bab9501ac9a1077e37572a0359889a168
  | 7, 6 => 0x421f8dd5ca80d63b77e37572a035934883b8003f1bab9501ac88217003f196b9501ac9a1170037572a0359345e10700001f8fb57a80d64d67e37572a0359889a1087e37572a03596c9a448843f1bab9501acc44d8003f1baa0359489a167003f172af501ac9a117003f1bab9501ac88417003f1bab9501ac42167003f172b1501ac9a1177e37596b9501ac9a10800001f8a0359342c116003f5f8dd5ca80d64d77e37572a035934882f87e375a6b9501ac9a1687e37572af501ac9a108893f1bab9501ac9a21800001f8ec5ca80d6416843f1bab957a80d64d87e37572a0359a09a3b8003f1bab9501acd0217003f1baa0359342c10700001f8f96ea80d64d67e37572a0359345e16800421f8dd501ac9a1678a421f8dd5ca80d64d87e37572a035934823f800001f8b9501343e116
  | 7, 7 => 0x3f1bab9501ac9a0d700441f8dd5ca80d64d700001f8dd501343e1667e37572a0359a09a16800451f8dd5ca809a1f77e37572a035934884187e37572a035934421687e37572a0359345e1087e3758ab957a80d64d80037572a035934200970000210dd5ca80d64467e37572a035934881187e37572a0359348216800429f8dd5ca80d64d77e37572af501ac9a3787e37572a0359a09a2187e37572a0359342c11800001f8d85ca80d64d67e37590b9501ac9a418003f1bab9501ac9a0877e37572a035934763887e37572a0359a09a41800449bab9501ac9a107003f1f6dd5ca809a1f70037572a0359347610700001bab9501ac421060042df8dd5ca80d64d77e37572a0359a09a1187e3b1bab9501ac9a1087e37572a035934421180037572a03596c9a107003f172a0359889a117
  | 7, 8 => 0x37572a03593482107003f1bacb5ca809a1f7003f172a0359345e1177e37572a03596c9a108843f1bab9501acb64d8003f1bab95c280d64d700001d2dd5ca80d64d6003f1bab957a809a1f70037572a0359342210700001f8dd5ca78d64d6003f1bab958a809a1f7
  | 8, 0 => 0x1bab9501ac9a1067e37572a03593488efc6eae5406b26859df8dd5ca80d66826bbf1bab9501ac9a2177e37572a03593482efc6eae5406b26845e24fc6eae5406b26bbf1bab9501ac9a3b7003f1bab9501ac42cfc6eae5406b2d935df8dd69ae5406b26bbf1bab9501ac9a2f77e3b1bab9501ac9aefc6eae5406b31135df8dd65ae5406b26bbf1bab957a80d64d77e37572b1501ac9ae007e375406b26859a28fc6eae5406b26b801f8dd5ca809a1f67e3edbab9501ac9ae007e2e5406b268459f8dd5ca80d64d083c21f8dd5ca80d64d7
  | 9, 0 => 0x1f8dd5ca80d64d6
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0xe26265e57bef00176dafb07b
  | 3, 0 => 0xfd2298e1f5cf283af2f6cdbee6c9230ae091f099d70d2e63ba824be3b8769118b225af6a7b46a5996bdcb4c7658a62466371c9ba5254949441d4d23a3d3f370939b17ddd344100b7341ad18533e36223332e6b57322481ed2732d81024c7d81712ce5a4f0f3c4c830c910138
  | 4, 0 => 0x7e679a477e4056c57b922ff47a5a9cf4744605357109c138707074226e59387d6e26e19c6b3cc4626abb9fc969c8c39c68eeacdd66cea3cb65d90ddc650c43a764527b4f63435cfd623986f561ef80415d6c52da5d270c805b213dc750bd54444f643f5b4af93f414767bf7a44d05575417d985f40debf3140a74fcf3fcc53083c4a9f2337ddc97e376cccad36b6517d3637c2cc35459cc3340e679c2b187326288066e1284c85d525d09eca2442f48b2308ca8c227588922241ceca1f7ffe1719d6948115287f451430783c0c39b1070b764c9c0b15d0930970f38908b968970886437c08675708057216c004be537e04accb44029315e601adab6900b856bf
  | 4, 1 => 0xf5773ae6f391820bf355a05ff29d9acaeb65baf5e8d555dde8b739a0e7de5524e6380be6e359a89ae1c77cfae1aab654e16b6ecde0c7e15ae05d1121dffd7ab0dd668c17dc074357db9b2dbadb4e0135da4e9338d62816d3d4962d24d45e291ed10d2f3ad0930352ce701654ce38a6f2cc4a67a5c746398fc6dffb63bef89b20bd3dea57bd067af5bc7f34feb82309cfb4220fc4b04cdb02afd325edaf70dc94aeb94800ad8be4f7ad5271a4abf9fe6da732d75da69b4074a64a486ea37d02e4a352e3c19fa9b17a9ea0f9f09e19e5ee9c9ac5489c03e99e9a501e139897e39893f0ebf08b4533b98b05a0a9894a7584879c5c3f874a18248269b6247f256d96
  | 4, 2 => 0xf93809a8f85e0eb5f57c598c
  | 5, 0 => 0x437a3f2940a23e7f405de0024057e1403f3400cc3ee74a973cef0b3d3bd9c2c13b732eb03b33d8b13ae02d3d3a6235043a0b7beb39b0937b396703f639496f1c39263de03897ae3237e527c23718ec7135cbdba2354e5a033544548d3399a9a6322b72ce3171b7953063c6892fa6751a2f2bb4052d6d8dde29956b1f2863a9c0256d111124a7839c2308702822ced169222f4bc321cda72021c53364218dc4021f5fbeb51d1edd351cdf2e0d1c73ebad19e33b9d1966e09b17d17d601797f30f175e9dbc1591ff0e1375579f11cfcc520fb4adf20f9ffb9b0df6929c0de1bd3d0c8006bd0a510bb408b45d5d0665c71206053d6d05de0ed101720ba5001034fe
  | 5, 1 => 0x8f84a8598f3e81b98e38e5d78e2b6e2a8ce072a08b8d26f28b2818f48a069bec89a38d1a8962130e88a3d64a8781b4a7864d496384f4b2f17ee9cd4d7ea9bace7e2400b37de8f02a7d23a4ae7ccb45827aeacf487a7397227a3441237a05213a78b0fbed7884668b77513d8a74077c9c72cc91006d1ff1c66a7281eb687a5da76781be53676fd44666fa7869669fac74633aae5262a8353e608017a060387a505c21cd785bdf967f5bb9a5f15ba8d34e59a8d223594055ee579f06705734c4cf56cf24ac56570871557575a7557457b8556d8077517609414d3ffe024c9da4cb4c3632c44ba620d049d80979483f921b482abdcc4755c48d458375ae444349aa
  | 5, 2 => 0xde03cdbadce12ac8d90e5551d79b331dd6e3a82bd691969cd5bc14efd516de1bd477f63ed3c5c1b0d2558324cf1edbcfcee2594fcea5e1a5ce3eea2bcd841ef6cd2bd69ccc378229c94b15d4c8718460c7f38c27c7e41e84c6884e49c4c8349fc489e8f2c3815002c2d5abb0c2a62b09bebba6aebe5c0059be217e7fbdb9aaabba837ff5b80c0470b73f5863b71dd040b6c1602ab67085b0b46f144fb4624b7ab3af3deab2cc88dfb1a37fb3af568a87af1f1b25ad628d7bacab8221a94137dba82cadc2a7914517a6f0a7baa25847449f38e2c29e245e8a9decef289d05e5be9a68563497162c799707574093551ab292c98d7a924d6deb91c8a303906e22f7
  | 5, 3 => 0xff1d202afd5c68cbfcde6c55fb5b9aa7fb0b1379fa2e882ff99745c0f81ed420f75087b5f36f7cc1f30c93d3f21a3942f1e763bff086979deffa8c91ee0b9912edaa3dabe5bd618de3798a19e25ab7d0dff192aedfd98f10de8f6692de1e74c3
  | 6, 0 => 0x2e1fe2712d73a3f62d342bbf2c3d0459272ac40c2506af17242b7ccc238992b72303afb921e26cbd215d3e8b2133aafd1e2cadcb1e1f03a61d2f2c851d2aaa5d1d0f60d91cc0c3fe1c99a9681c9666af1c13a81d1b3374301a794a231a60725819db91c619d06064187b60b31878794716bce01416a198a61614c44e15af242b140228b813adb5421203417210cfc0060fb2e6430f76336f0f17a81e0ebca6340cb42fac0b9966550b490c3a0acd8e8c0a3baf800961afc0095e18450835bb7f0773aeb00767a44e075490be06d5982e051dbdb20300898802f6ebe2026855b4024aad670243b80c0219239c019aca21012f66950108642c008579ae0055b262
  | 6, 1 => 0x5ad3898f5a9569c7598e7233595690095726a061566abd0156239f525611b93a55ddfe2f5406f6ce53fcd1585373dcac518ec46350998b0e5074941a5031299e5009308e4f88cb9e4ef9eb024e5d3ffa4d4553c44c4e40474910df0148f50750485e80b7482612e2481932184808a7584802351247e0b69d47d88e9147bf5d3e46e695f446b240c945edfc8b45c30891452aa86e4415ff5544134dcb43d45e594231bc3041fb775f3fe3ba733fbbd3fa3f98c14c3e49dd413cd60f883b2139ac39f980fe39b4482b39349f0437ae63ff3663902035038b8634d3c147348c41c7334acc0e31abef3431408ba830ddcacf2ec3b92a2e89a7fd2e62b9e42e3ed855
  | 6, 2 => 0x822423ff814c95e180bbd504804d8adc7edf195d7eb1f8787ea4d7e17e72a2797df23f867dcbd5657cef5d437c48ee057c48baf97b9c4b837b8ccd0f7b69d75e7b5a202d7b1202b679ff44b37973ffff7819cc6b77d66aec76b0c485753d912773eca14773057ad072465a8471e7f7697062d42f6fc7611f6f32c6ac6efe5d766dabd2706d6322566ce1b8ae6ce014486c0357fb6b8146e26b0cb1026ae4ca89687ec5876782a18a65b77506653d478664cb0e48649d66da63c4a55363aef9566324863262dbf2b160f3cd0e601df7d55ffa80ac5e9ca21e5e91c4355e89d4a15e18ca0b5e10da775c7b343d5c55adbe5c51ca3d5c3e1c8f5c111eb55b3b6e9e
  | 6, 3 => 0xaa05e487a9cd02d8a9bba2b7a9144221a903d56ca7e1a922a619bb66a5bc342ea4b7dd78a42a176aa3774418a30be08ca2188998a206a817a01698049f2505f59e7c77069dcff57a9da0416a9ce40b159c7a24b69b81f2179b5616309b1be91297d7ce3497ce976996e2715196df007796a67a5496138cee95d8af7895d180e695ae664894cdf90994a07a09946e63fd9408c3da915f2b2291165f4e91044c6d90d06a9d8fa9a22f8f6c46fb8dc7025c8d1eafe88cefe8a28c863fed8c4bbe138c22bff98b8e628389d743f989b93d86898df882898386a8881af86786b928e885645cfa8561e66d84fbd54684a25ad883cbcebf834902bc82beda62829953e3
  | 6, 4 => 0xe0c9b25adf650e5cdd7f3338dd5f6814dd007d15dcb73ffad693e47ad606b8d7d5df6d9dd4f5f967d4efae08d3b63210d37cb1b2d2f23d6ed27d4b81d229aeabd18b3183d16a37f2d131e702d0a48b71d059adc4ce197e50cd2a00c4cccb65d8cc90bfb1cb86a85fcb4cab27cae28b3cca11d517c985da3bc935530dc88a4d1cc85fd160c7945cdcc7403b1ac6a74066c6697e21c5ec5e17c47bebc0c310039bc2f78df8c199bc55c027db67be73da1bbe24cc25bcea1e4dbcaac84ebbd6978fbbc7ff48bb1540d1ba40bff6b818df31b7c7f698b506ccc3b255e148b22a7cd7b1a0eed1b0d3badab086e01eb024cbd5af6cc74cad1ce375ac116407aa904416
  | 6, 5 => 0xffed546efc024ebdfba55b46fb97cd72fa8271f5f80ae21ef7d1605ef7adde17f6e2bcacf5d001f8f4c440b8f4c3a748f14d10c3eff7e6b4ee1b88b8ed3a4368ecdadfc5ec4637eceb1fab7aeaaa754fe9e5214fe8c93d5ce80d7b31e79b0a9ae71b6dfae6dc7580e684c254e6708987e62beb0ae619d2bbe5fbbcf4e4d0a93de12d9cf7e0d0f829
  | 7, 0 => 0x3f9bd4833f5c24b93d0a1a5b3c708b653c296db63bf8a1353be6edf43b7404423b28ed843a7c4b02393bedeb3851fea237413f3235790d8e3534d75d33e1b49a336ba426325f906b30efb593302048c92d5453282c21dabc2744178c2685f1de26335cbf22a4a4d2226a748b208947b4203b67df1fbc278b1e9ed3ae1e0351881bda84f31a81e32018f4408c1857e7f81662866415305e1d1481598d13d74615133eb725107615a11061e9bf100cbd440f4affa60cf864ee0c741cd50c5f66520c1848a30bdd995c0b66985b0b1ba72a0a0ad1740957590c07836db407762c350710ad030523b24a04e4720d0377ab9f0325fd4502727a480256a2b4022b5c99
  | 7, 1 => 0x790fdbd37810f1487797f71e767e21ab75adb4447572155f749cf4d473f052527317d19a72e21d0c72b2317771eee56a71cd280a71a183ac6f5d2b426e2bb7836d7bfe6b6ae294066a2cb7c6696536626784098b6752644565df6b8d655a05f8626525d460316ddc5e24c99f5d8886fa5d296b925c18ac225b39304b5af2129c5a3978fc581b47c356b7cdb353fd7c43512d911250b496e84fe2bd334fb810b04f69c3094e2e02f34de6e5444cf5bb1a4c9ce20d4bfa12c64bf645624b9c48cb4b552b1c49d6169a49bb1bf44973fe4549520a55490e797248c75bc347eedb0b479aabb9478142cf46f24eeb46c0502d4560f04c44df2356443280d4427f67ec
  | 7, 2 => 0xb71f6e7db678d2f4b433d529b419178ab3ecb77ab2fcffe3b127799db07eee9eaf62eea6af57dc8bae7012fbae3be049adf4c29aacf82121ac37fca4aafbe1c1a9d7870aa95fe7aba8f63ecea88adb42a6f511bca5a1a6b9a3365ad8a0fe4481a042a86c9fa9b1d99f9477869bcf851399e9e4649576fd6594ca5ae3943aba459333b6c293176e57915425d4902bd5038ec457bb8b96fa148b4fdc658a5170bc897694a989373eaa890ade9a88f020fb882c6cd68825270787b3f97486c08309861b092b84cc5d96845b460c8210036c81e0c4428199a6937fcb2e657efa12c27e5eede87d06e02d7cf2b4b37cccefab7c26d7917aa5103a7a209b4379b2a54e
  | 7, 3 => 0xf7482e67f6e0fde0f5b8b4a7f56714fcf50c1225f4ca29f1f456558cf3e04bd8f15f3630f12db910ef641c05eed23511ed355f23eaa054e8e9dceafde74763e2e73d6a43e648ad10e4cbd83ae4846bcae15880abe0266d79df1a6d77dd346bf5dc2ed423dbe7b674da553afcda2e7899d940a608d91db929d752db85d725a3ebd5116d62d109477ad0c229cbcfc509b5cd9ca5b3cd5c08d4cd38b7e1cc2d4edccb00a18acaad607cca1a7693c9a13362c92d5efdc788bc6bc5d81dabc5a78f94c335f9a0c277190ac238c8a4c02d8a89be4064e6bdfc9063bdf57432bc658b02bc1e6d53bbbaa38abb5d9d65bae24e3cb9828d33b8d5eab1b8a43308b85cff05
  | 7, 4 => 0xffefb69affd62ec8fdcd37e2fd9681aafb5e6b53fb511e4ffb161e59fa2b9ba6f9f7c1baf96e7399f799e17e
  | 8, 0 => 0xff76bc70f4512fc7ecbc64f9dfad734fde9cb3dfd77bbd76d183c896b6a67453b3badaffb373bd50aedee261ac7f26f7a528ac8f8a8906bf7e81189877207e627175eb406ee431186d0304416c5661bf5fb873b2547ebb8f2fa74e9f25ba629523824c3e
  | 9, 0 => 0xd702c34c
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 3, 0 => 0xebf3c034cc4a67a53c34e482
  | 4, 0 => 0xfdfe8f4aee56c13fe998d420e2c6c8b7dff9ec3ad90e5551d4af0317d17b3ac0cc75e42acc2a0c98c5d8b59dbfc4748bbda88455b6a7795fb2308078b22a7cd7a4b7dd789d8683689c6cbb4c99dae83c8850e56287ebb55682be0c8f6a2a07de669fac7465b77506614f69185f197d7c4afa868d48f8d22e40be47003fbbd3fa2e89a7fd29d1fc9328991c0a1d33b72417c69eda152f4c0c0d8d821708b53499064ddf71
  | 5, 0 => 0x3b0901713acbcf07399f79ee3908f8bd373458003507142a33e1b49a325f906b320829f6314c9a2630facbd330854c973064d0a52eee5b942e72e0bf2bdc50732ab726b729df466128dd3cd7285af37427db368627841e7d2685f1de25347e632416ae1322e5890a229fdcc92214f9b420e4498c1f5f85011f034cc11e575b671c9666af1aa28a4619237ed518ca12bc18926027183c8eb317569fff16660944150f38e614630bbc142f505e13d1cd1a11a18c46119d54711166957e0fb21d8f0e2d59040dce9a340d35ca520cac77d50ab870c609ef53a8067a5a90051cf7b404ab6eb30478c03f03e7a86103bef64802ee24190243ad5f01ffd8fa00651045
  | 5, 1 => 0x7bf223a079b2a54e796fe15c782a22067679c81376417077750e49da748d5fcd74748802739d6a9d72e21d0c6e6225096cfe59656ae4ca8969ed15e369a5d80166ae2373663ed01e643df22c63127d8c5e10da775da07a7e5cb79d985bcb51f0596ae00c5883c514573cf7255595df405406f6ce52f475c3524a833751a5c7635199aba2512512aa4fb0b15e4f3fa4a24f380b5f4f37a0974f2790b74dc3bda94d1e82574c6e4e814c4234904bc50d444b50d18449d6ae9147eedb0b47d39ed3477e1b4a47550f424640546c46330dc245eed3c743c5302342fa73ef426bb490423168de41a57a2f4150e3814034ce243fbbd3fa3d4685b13c489e4c3bf9e286
  | 5, 2 => 0xb22a7cd7b1b55db2b0f38be4b07eee9eae2a82ecacf9e470aaa1ac2caa976246aa88a9c4aa1d4638a9216e8ca8f63ecea88adb42a83b7b99a786d0c0a75d7ef7a577679ba5182f64a3db0bb3a3d00ecba2d411c2a2576a7ca1707a60a150e864a06c9e88a061cd6ea008ca149fafd5629f48fd289ebd42e69be8e3379be1665497d7ce3497d67189978ade1896f401da96706ebb9599b858958e42d19352f26991ce2dde90db702b8fb306c38f76b52d8f70202f8d8ac00d8c80e38c8c3b5cec8bd2c3e9889087c5885ebffb8852edff872da1e086e9435b86c08309834f4e328106e226809e50487f67e3a17e771a967d4147467d19c8917cd9e2a27c194ef1
  | 5, 3 => 0xe0d3db4de045a4addfedb7dcdfc82283dee77512dd6ed048dd537366dbc100b3db510796da9744b5d93f92add7f9a480d71ab6d0d702c34cd6be9764d6b416f1d5c058d5d51ff4f4d4501436d422315fd2e89312d1ee7a09d1d1b575d00f235bd0072afccf874f77cf497ccecd5c08d4cc0b1dd2cace5417c8ec68c3c865437bc77f3ae0c66b15c9c561078cc3f173abc28b78bdc17fdff3c0c93997c0bd9654c05af0d2bfc4d862bee6f24cbe3888cebdfc9063bd64cfdabcf0085bbc9b5a3ebb5d9d65ba8b5b8cb9879d5db96da796b8a713b6b7d957e8b7d0c506b78b30abb6ba4a0cb58316b1b4d0a912b48b3c58b44866a4b2a37701b261aef3b25e86fe
  | 5, 4 => 0xff78b359ff043b6afccad212fcba131dfbd1d2c5fb46aa0dfb161e59faf8cb41f9dc0a07f9babae2f96e7399f7a4e982f54bf642f3ef8fe4f37ab222f0f686fbf0eb0ff0f0547b10ef641c05eee0af7eee303cd4edf24aaaec941660ebf2e72eebdbc619eba61f6beba5a4cdeacc66a3ea726248e996f0e8e8bd5c2de827e9c2e74cb022e66e275be648ad10e6386786e570c9c8e3a20e2ce39f7457e316a3cae2d77839e297c0d6e2165d22e1bbc268e1a3bf15e1984df1
  | 6, 0 => 0xc97512d0bbdd3af0bbae6370b6844440b60f0040b5afd290b194ad10ac38ad80a24acbe0a153cae09fd232209da5abf099726a2097c217a09350e54092379f108f0cd5508e25e0108bba7c108a57d7b088c011e08823c0b087b2f60085391950851d08e07dd265707dbf4160738e9b306ea86b406b9650b065904370629a2e505d5301c059c38b905956f19054149de04ff1fd404a068f8047f5713043c7b4c03ea62f803c0ce5c0397198b03789997033e0991033153be0313904802d8081202cb8eee02c9dd3c02b00eec02266d8002079ddd01ea5d7b01e549ac01391376011ccdab0109276601022ec200f8747300f291d400b16a1f0041781c003868fc
  | 6, 1 => 0x197ecac0193c32241912269118a515eb1890f55b18648ad4182591cf1805f4891800ee2517b74d091797ba52174b400d16c2b5e116b0a4b4164e5a861647f47f163082ea16289e7c15f0aa20157f4ed61513296c1493296f146a94001460152f1453fe281425cd421420d1f413d74615138565a113842c421344660a12ffd82212507d49118d653011842d621182a4af10ff5b011099cc4d1085f9cb108273eb107615a11052ae9e10043adb0fe8ef950fb73da30f9646eb0f62eb9d0f2815460f0b54a30efc0d150ef83b360ecb23550e5666a90e52292b0e444a0d0e277fe40d8c8cc90d88e3300d5545000d2c858a0cecf1f70cc3f89f0cc144800cc0eea5
  | 6, 2 => 0x2415740623dc81df23c01ed423bff90523a557dc23824c3e235e3a2d23158a9922df089322492dbe2234f6c9221fdf1d21f9f6d321d87a4c219f196a215951352130fa9a211064cb2106f7282106155d205042f820262e2d2019a52b20111767200407321ff05bc41fe235c91fd111b61fcafa201fb24e741f787a4e1f2671421ef967621ee64f161ec95f3e1ec2640e1ea695431ea1f0d51e9c24c71e96694b1e4f4b9c1e2c06e11e1469251e027f9d1dc4d65a1dabce3d1daa94b51d6b3eb61d61e02b1d11c6701d01c1b11cdf37661c8822c91c3d27ba1c2b2e371c14217c1b0766311adce68d1a80a77a1a65713d1a1ac9f619e65d1519cbff3919ba70ad
  | 6, 3 => 0x2fa74e9f2f8e6d3a2f30a1e12f04a9e72ee585ae2ed51ea02dfae6e12dd941732db57dfa2d9746f02d9043862d5fd78e2d4c1e802ce095b52cda8aad2cb556e12ca1e9822c3eab3a2c3c11d72c3619c82c1016842bc9fa512ba4b2f82b4059fb2b03c7ec2af853f22ae8181b2add83e22acb685a2abc4b2f2ab655462a612a532a5b84192a35dd412a2fd15329e3e5852970650b28e88c0628dfbe9928d7771228a96cad288f84a02861c15627928c12274ccd8b2744178c26feec0826e90c1326de3e1f26ae04a82668607f2636918726360f742613d32d25f6fb5b25f5e0eb25cccc4a25ba629525546c78253d56ba2514b73424a6f2be24713e30245812db
  | 6, 4 => 0x3df10bf63dde79b53db929d93db5c79c3d9eaf733d73f51f3d6705e33cf6bf613cc5573a3c8c649d3c3f938b3c3dda983be6edf43b7ba52d3b3c4c293b16fe1d3b0a406e3abb1e8f3a6fa56b3a46c67c3a236da639fc3f0a398bb03f39402264392d256a38d995a838b6a6cb38326a6f37e2e6c437c266bf37af084a3798c17e376783833759ee1b371192c1369ba4f035c02364356ba64c353548f635004c5934f7f73934ad1f87345aaec4344cd510339bc3403398c654336d4bb6336ba42633019c7332fc211d32d88a9532c8360232c171d6327a5263325f906b3245f1ee31ff7fa431c45ee7316f6831312e3bb130def4eb30ca68883096b0d1300ac254
  | 6, 5 => 0x4bf9e55d4af216924adbe7894abe3c214a48a7994a4676f44a3a45a64a1c633449e6170349cdbda2499b56474978422b4972532249382b0e491f7ac64890e7134867d53548605c6a483abcff4826b3bd47eedb0b479a20f0478aaae247663a5346f0556a46d8bd05467f2f934664a89b4661b4264634489044ece56544ec620f44d5988e44d476b5445fdfc5443d2e5f443a496d43e46cc343e09e10436966c242fe033642da0cd4426fe05542602962425be9f242574bc241ceedd641c246d6417ee9d9416e4573415944f14151950b411668194108064f40dd407040d7ac9a408593d3405aa11d3fcaa8763f6c24a03e77751b3e6f3bed3e4820933e098a4c
  | 6, 6 => 0x594368e5586fb857583fc40157fd43ea57cdccae5797f3455778e19757623b875725ef6c56ec0e3c56ce15de56b1a4df5689a9755603b1ea55fb5ad555e3639d55e2725b55d0c55955abf43b55674c3d554bf1af553ef5cf5538538955292bd354f1197054e66c4c54cd4e2254c3488954c2368954995b9a547ebb8f544afc1a540f415b53cffe8453baa9ac53ba183c53449b5a533cad3652a48cd45285ce13526fe79252131e0a5212feec51950276513cc9bc513c9fcf51302115511d040f50b533bf50b496e850b13bd8509ca9b45075e08a4ffe73874fe4b20e4fadfce64f9a34bf4f69c3094f5317104ebb8e984e27f0064e2621b24e0a105e4c9fe53b
  | 6, 7 => 0x65ff7a1f65eb727165df6b8d657ae5af656b8341653d76a06538d1136533a61764f9409264cd6d8764953b31646daa416405321163bb72dd63a2031863789abc6345773162cac66e62c1b80d625a7b146222d0c1620b2f586020edc85fcd79305fb873b25f4e98e25f1617dd5f15cefa5efed2925ec763305e9e54f05e98628b5e2730dc5e0d7f675df819405ddf92195dc259e75da87cb85d8886fa5d163e5c5ce6d0f95cbd6e375ca90b5e5ca6e1d65c985ec05c4b0a775c3ed7ad5c3ce6b45c0d1e4a5bd0a57f5bc6bbf05b89f2d25b7b587b5b0fce4f5b09e5a75adb1ae05a7925c35a5b36825a4f7ca059fc3cc859b51f1959b29e8c59a9201f59565655
  | 6, 8 => 0x7317d19a7308563672b2317772ac363a72a588fc729b23c8727df3bb719809b27175eb40714d773f70c43d33709307d570769c0e7057d6bf7015589e6ee431186ee3e0d86ed2b3856ea5f9f46e96de1c6e956f376e80653d6e7b006c6e1d741a6e1464b96e04b6696d0304416c8dfd906c76d61e6c605f896c5661bf6c3694116bda49fb6bbee5906bac32ab6b9454f06b79683f6b72fc416b137a526b1048cb6ae294066adb3c4f6ab0d4e66a8828676a7965846a6858186a51eada69e627c169e5c7dd69711722696284c669625cd56900d9df68e52ce868d1bac4686ddcb067ff3232679fa783671a712b6718e58f66c1b3f866722e3966643410662e549f
  | 6, 9 => 0x7f2fed5d7f2a7d317f1dcb787eff203d7e8118987e6d91e97e2ff60f7e2a1adc7dcd83637dbd1f3f7da12c5c7d9ba62d7d3e33807d28135b7d0ae8ca7cccefab7cc2b3f47cb96ed17c59d8bb7c16bce27c0573b47b2dded57b0d917a7b07a9077ad879d07a7c0d9f7a54b1567a4a9cf37a2b9f7879b2ffe579865acc791536a278d9f0e878b4c50d78b2e958789801cb7892169c784a67f57842a09f77ec4d1877c52a5f779bd43277986f627797f71e77207e62771c281176ea6bdc7699b09e764d9b837646d46876285d4675f7357675665766750eff7974da5e2074ad6adf74ac6bcd73d4079873aa908473a1a72f73842914736c78f1735b1736731d0f34
  | 6, 10 => 0x8b8f0f6e8b5e44448b041bbe8afdb78d8ad1348b8a8906bf8a861f488a16162288bc4b2f88a1ee45889bbeb9885b0db38825270787bb022a87b684d587767cbd87628f1187397d338717d1e886c08309866668268666192985fb52498554996185480fd48547a2d88542f2f58509a51a84de15a884b7ba78846c5f748454809c8417c1d683ed84cd83e1084783c5eba5839ff7b1834dd68682fae8a682bdf95482b57bec826e4fe7822c52be820e809181b8adfc8141885381172fb48109a6d88106534080db38da80d25de3809f3922808b8c3d8074fa7f8066fa5780613d8c805c67d3804f208f803e7229802dd5057fc670027fc271797fae58347f842f11
  | 6, 11 => 0x9a82dceb9a53b9a199fbaa1499cef083999609f1998c2eaf99623c0e995536459926c464986066749815b5189778c1e997377bb696066ccd95e9390995e1ff349589464d956a9e40952e4864951379b1950f1e5094ef58a394d9c8b794add98e940c663c940bb13c93f1681993e19b8d93a340fa9378f40e934555919339bc7a92fdc6c292f78c2592f274339295339c92335ae791c66c8091a94f19914fe1659132b108912870ae91007e5790e06b9590da011090b960a8905a5a9d903089878fe982298f6eb48e8f6b330c8ec4eb918ec2120c8e8530668e5a739c8e46d4f78de1ee708d768ae48d3706518cc344078c612fe58c2485b98c2279a68bbe819d
  | 6, 12 => 0xa7762604a7213bdea6e6d6baa6d83426a6d0da30a69709a5a6811f89a671649ba61a9186a5cd33e5a5cc0909a57959e3a56dfa95a556f98fa5552af3a53827e9a528ac8fa4dcfdfca469533fa405732ba401ea21a3b0c825a344fbc5a32863dea2e84005a2d86c7fa2d59507a29473a5a2711bf1a1fa46f8a1f54528a1c2d796a0ecc8e5a0e4b47ea0967dc8a093665ea0867fc0a0776457a0494d07a035a172a028d511a01569e89fdd14b59fb256559f91cb7c9ef86fb99eb0327f9e8d0c2d9e7bcf989e52fa569e37b6149e0100519d314a099cdb5c759cb1a4d19c9f06929c71cd7f9bf2ef239be112bf9bc52afd9b33d96f9b05e59a9b014e6c9ab4a816
  | 6, 13 => 0xb402cdb9b3fc7214b3f363dcb3d9267eb3badaffb3a46506b373bd50b36c89e9b2c4dde2b247b876b223c628b1f870a5b1e97998b17730fab15fce50b15dacddb120faa6b0f7e8c8b0bdaa19b0ac3b76b049a628b0028879afeeb714afdb88aeaf63df26af62eea6af5d5714af50d07faf347c2daf08ff81aedee261aeda8c10aec96beeaec636b5aebdaa0baea91639ae9c61ccae3e580cae1191edada45b83acf4b70cace0365aacbe7cf6ac933f19ac822a25ac7f26f7aba6ae4aab763fb0ab18ce1aab02ea77aafff3e8aafbe1c1aad3de16aa89dbd5aa142087a9f13978a9e95884a9ace44da96f38f8a9610f0ea90df220a8c5511fa819fefba7ee4c92
  | 6, 14 => 0xc06db439c010c0cbc007287ec006bbb2bfeb9d02bf61a5febf4fd889bf08badabe9e9c6bbe675faabdb48f7cbdb07976bd8a0548bd804347bcc375d9bcbc44dabc8632d3bc5ad5dfbc47bc22bc1c8a3ebc196cc7bbd99051bbc510bbbb774edabb70c84fbb634089bb5d9d65bb585c46bb1d6edcbad966e7bab96f76ba974898ba73dfebba5f0b3aba1c5485ba052281b97f6da5b9299ea1b9208cbcb9030fceb8cf5c7ab8a05d88b87cee28b8635ea9b838df49b82b38deb80ae91ab7b864acb7899198b77f6b37b7522236b6d0b3f6b6a67453b633bd9cb603de9ab5dea2afb5796821b54d45f5b5062846b4f5f966b4c8074bb4c160ceb4bc8081b46e9653
  | 6, 15 => 0xccf93609ccd2b85fcca9bf5dcc1c33b8cbe2a012cbc53b8fcbc32266cb9fd9f4cb9e00e9cb89dac5cb823285cb773c86cb56f108cb345cb2cb08b2c1cb08abe9ca9401feca8382a7ca6f2f78ca40fe37ca020851c9e1f58fc9bc1b16c93c079cc93abde8c936c0b1c92a57c7c90695f5c8b9bfecc8b8a6e7c7fcb89cc7c82663c7b32edec71bb2afc6d743f4c6c672bac6a3acf4c69bb23cc644ab49c638904bc6322e40c56ad34ec5475161c4bb53d5c469386cc468a22bc410c061c4084d68c36d19e4c35753e5c335f9a0c3103c4dc30c920cc300c4c3c2b9a714c20536c5c1ed7442c1dd57cdc1c58921c17810b9c12f635cc10c02a4c0f919d2c07b57b4
  | 6, 16 => 0xd744e722d73ba124d702c34cd6fd76f1d6a9e1b6d646c720d645ca9dd62880eed6268b4cd5fcd4a5d5ee7042d5e8b068d5ddde7ad5782252d5116d62d50f726dd4fd8cecd4b32ea1d44fcba7d40a889fd3ff6fb0d3e5e29fd3d8a793d3b88f8fd3acecbfd3775e0ad36b4fe2d3418933d3400bfbd2baa456d2953681d25ded8cd24db490d1dfba3bd183c896d14a92aed117843bd1173f12d0ead32ed0928204d08c9197d06621f4d0269338cfe0d407cfda1748cfb7f147cfa2f08fcf7a9a75cf6eb3bccf07cd0ccef082d6ceead744ce787039ce54dc8ece150f59ce1293bfce04472acdd502fecdcd5b19cdc4c024cd475fbecd3750f7cd1bda4bcd075ec6
  | 6, 17 => 0xe154862fe154504be0e8f1a7e06e138ce0577674e035cdefe032069ae02f1ed5e001cdfbdfff6209dfd048d7dfb316f6dfad734fdf9563dbdee711e6de9cb3dfde8076d0de5a233bde49fea9de49613ede21c457de0ce78addef1c00ddc95720ddc6e01fdd8790cbdd7f7fa6dd537366dd42797edced811edce97cd9dc51798cdc4addfbdc1744c7dbedf035dbe1c032db6df48cdb6009e6db4afcdedb496049db359c8fdb2b7f08dab9cf60da0c3551d9f06c93d9dde5b7d9557ab3d91224a0d911e3ccd90e286cd8cb5a1fd8ac09e0d86e22fcd8406a1bd826de43d7de928dd7ce360cd7aa123bd799fa16d787185dd77d3334d77bbd76d762c718d75e349b
  | 6, 18 => 0xec1593edec127085ec08f6d8eb0a40deeafb04c2eaec76d9ea77bec0ea31b169ea19d21ae9db2893e99f8879e95ca6e4e94d5bdbe93415d0e915ec79e8e08f45e8b33e54e893f0d8e841224ae82d13f0e80c9621e7a6f5fee767f80de6f1b1fee6eab918e6c1a73ae648ad10e6153d91e6144b56e5e5d3dee5deb57de570d5bee5664cf0e55d033ce4e068dde48e339ae4846bcae47533b8e4575726e452de10e4449111e3d19689e3bdf41fe3a435ace35415e2e329a43de310bb00e27a8a78e271d690e2699123e26202ffe2456437e24175dfe238b39ee234859be216495fe20feb70e1fc0caee1f6def9e1984df1e194cb23e182140ce17da214e160681d
  | 6, 19 => 0xfa01c2cff9e76dc3f9da796af9530910f913b5daf8516283f8298770f817b34ff812b6c5f7ac12b7f79205cef7482e67f7131a73f6e0fde0f6b1a857f65b3996f623ca34f5e39abdf5dd1ecef5af79e8f59723a3f5211551f50a6434f4abdb21f4a3956bf480883ff47f6b82f45f95ecf4512fc7f43fe14ef439bc70f3ef78e3f2a98338f285d13bf28218a5f200aa4cf1274a81f1184f44f10fc89ef0dffaf0f0850bdcf05e154ff05b0857f0486a18f006280defdd162fefc7b921efa8e8c2ef768143ef70a484ef6d3057eef35d13ee6e4d85ee6b9575ee4ecfefede29da3ed80e113ed6c5ffbed351922ecbc64f9ec8b680eec8331c7ec588047ec3ba70c
  | 6, 20 => 0xffd23701ff955174ff76bc70ff368de7ff0ca54cfed417b8feaa05c9fe9c7681fe9416c5fe6210f3fddf883bfdbd8815fda38d44fd936aa1fd411d16fd0bff8afcfe7790fccc7d04fc143a04fc058799fc025589fbf545dcfbb82a61fb8f1883fb84f20ffb751e7efb709002fb511e4ffac01d58fa5c9a08fa107fa1
  | 7, 0 => 0x106d146c0fec866a0fe8ef950fa8c63d0f9a7a720f01ec2e0ecd03300e77aa670e62385b0e2f883b0dfc23100da2de750d20bf570cccbc200c2a22040be169dc0bbd10a40b9a4c2d0b8c04240adb96640aa612370a64214009a4605e0992c1e5095361d0086dfbe00849dc3c08216c73080ccf8d0804ff0207f6d7cc07d854f10736c8fe0705713e06dee4d606c989b306b8d0c506914bc906718c8a0668af6505bc0ce305808c59055e139c0521363904da188a04a5b5d404a068f80437cf8b03ea62f803cb12f903b754d702bfb31f0299d49302326b67019af04e018915230138c04600df79a500a4ddeb00985bf600453d9b003a63f10037e95d0018c878
  | 7, 1 => 0x215815ec2146df5820e3fdb820cecc681fdca5321fd111b61f8713971f2501f01f24cc7b1f07ddb81ea8673c1e7998ee1e42298c1e1e489d1e1cee9e1d17a6261cecb6241cc528eb1c70b1791c6723c31c19dd841be26e221bbc93801b8f1f451b3508411b333ea01b0b63071aca24cf1a8d129419847d29189f4de7184f24651808b9a317fd212117e6c3bc177312ea17715f35175ab543173d910b16cf8ba3164cd7de15a7c22a14c3631c1492fe41148bf3ba146186ee1453fe28144a23bd1420d1f413f8686513d4b70b13a03d73137b1dc6131ab8e512ffd82212c0beec12a7c3a31288f2ce1216fdd711ae02671193a656109361c810862986107e65e0
  | 7, 2 => 0x30495aa730356eec300ac25430030f192fc78db12fa24c532f98fead2f5a2fb52f04f8f12e6512982e3af12c2dfae6e12dde5cf52dccd25b2d6064bc2cd211f52c5adaa42c2cfc412bc152852bb651c62b1c3cd12aa6c1d52a2d6a6129fb1f3a29f531f229aa57732990e7c2298eadbb29726adf2911b88528e218b028af9f86288f84a028443bfa2842844527e593f327b9da1d278547b1265c6e9d265a94ea26412ae02609bb7e25ba629525a97f8a253d56ba24fc2eb324a05c1c2424584623fb466823eeb1e323dc81df2355918c231e222a231089ea230e73dd22ea23d022d7047b22982d83226b175c22631db422064cfb21eed57321d87a4c2159c47e
  | 7, 3 => 0x438df7f64380de87433110ae4308cf10428bc33541de519841d2c56a4175ce6d412aee5a411e7f2340e70fc140d0b8b93fcaa8763fc7bd483f2d9bd53f134f9d3ede2c803ecdc0123e8e57b33e22c0333d73f51f3d2691553d1f7e313c47b3ae3bf2932c3bab757d3b35b3d33b16fe1d3b0776c839e1039f39c04c0939a0a0f6399454e7396a6b313810675537d4022c379492c7372afb5037169a8e36f009e936d4b2b536c342bc36b20126368d950634cb2d7e34b6df2434ad1f8734226c96339bc340337707de336310a7333c0b1332e7536632e49f2a32c836023220c57032075c0b3206b06331f8ba17319a83193136d3423124224b3113ce8930e48c90
  | 7, 4 => 0x53917866534aef2d52f494fc5293afe35255e27e51eeb3e351846f245142116151199c4750dd17aa50caed4d50711086500c1f774fb7a5c64f4829dc4f10ba7a4effc0d94efc9d774eb78cd64e87e21f4e5814994e38fa2f4e376a6c4dfffb0a4de925754d8437ee4d2086234d15698c4d0d555d4cd968744ca701db4ca6b5484c9e3b0f4c9b5b164c77bea44c3872a94bdbc0b14a80ec7a4a66c1344a6624b84a4eb32349a89e4548ad817748a6c3d9489e40d748448d854716740346ed402946df04a1466ead82461fc5d8461bc74f45ffcdb045e4d21b45cab9bc45b78b0145831c94454667a54544de2344e2f3d6446094c3443a9a784428a2024392a365
  | 7, 5 => 0x666d6e2766693e9d662de15665c0cba565a4dafd6547ffea64e66203643baca463ebe65463e776c163b476f2636cc83a6305352c62c74b0562a78bc6625892aa61c88bec61c09cf661b68b956159d28460d3871a607e0d5a60056a6a5fd90a5a5fc854285fb375a35f9491a75e8e178b5dd4f3ea5d11edb55ce6d0f95c571b865c4991365c3ce6b45c1fac245c0c2e045a95952c5a5dfc905a1dc10659bb80c35922dd9858aef002579d4b4d578c06de570c439956ec0e3c56c7d78856c42f69568b271956619ae2565d37ad55baa49d55b8aecf55aada07552a43e75520c797551e288154fe378554f7b5b9549da04c54452e19543e8d0653d8961553cfe0ba
  | 7, 6 => 0x7720bdcf76ea6bdc76c2d3f075fbb6d575665766750111c274f41d2674e8a778748f12b674834983739280f0738d0dbb7330dc8572fb4c6672e9069872df013b72b93a4c72aa395e7239eb877217f74871d70bee70e1689a70a6eae4708ae84870824945704a8f4e6fd63caf6fa20fb26f863d206f74b6616f54e0fe6f3882cb6f1172fd6efd924d6eda039b6ed891596e8bffe16e1464b96da510496d22af4d6cf86dc76ccf5be96c1fa9196c05f9516bf6f08a6bc7506b6b1048cb6b0a9d826ae973ba6ae055266a385d3c692b6760686323b5684e9afe67eb9e3367e52b7c67781c2b6758773a67411e726728ee5e66fa00c366db701866d7670966d46c0c
  | 7, 7 => 0x88a1ee4587cddd7c87b8729287ae749d8781335587767cbd8765dd43872f8ced872bc89b86e4edf8864479fe8622101d8616789885b9e20c8535cea0850a0c0984e8d880849dd2c583f370a583b6bd2e82bbf11a82a4d4f68290942681d3904881bc965f81340ff3810da9d980f2a35b808b37aa80673ea78029d3047f3569807f2324a07f1d9d407eba6ef57eb4b8897de0f1727d99c9fb7d5425307d4425157d04cba47ccbed457c9511c57c88e7f47c6042c67c31cd887c16bce27ba8db1b7b6294097b3ec42a7b36e4db7aac69b97a71a83979131e7379021de27879a49e78025f0377eb827e77c28a6a7799788c778ee11b777dbb12776b1cd3776b077d
  | 7, 8 => 0x97582a3c9730d589970d0fb096fff9059647bd8095c80992955519229526fcbd951da9c094892ef8946eeadd94624c84941e15fa93e6dcbb93ca9203935e8c0693455591933a3a39931d02cb92e5936992335ae79222f75291d0925c91d05e8f91864267916ad69990da011090a4bcc29017b3d68fef65858f7c58258f5561428f42c3038f106d508ef4883f8ea5a4788e8293688dde0a8a8dd082558db6daeb8da79c898d46b2298d135b688cda200f8cc8b7518ca572088c82c9138c66b8e68c329d938c22d7fe8bce43098b2b12c78b1ff9138b0200e98af271368ab6bfb78aab53878a6f21a38a145c3189db382789a4ce3a8987b659894c229d8907fc67
  | 7, 9 => 0xabba046baba9bf3aab94aea4ab763fb0aa995de6a9bd0beaa975ee3ba937c689a8d43a4ba8bb5ecda8494c47a819fefba7d7733aa7002c41a69c23f4a5e990dda5e516c9a5cab897a564f112a556f98fa4e1134ca4081e0ea401ea21a389ed4da387cb3aa364c172a2dd6e35a28157e2a1d72c53a1a35a35a16d79dca13f188aa0ed9dc2a02371ec9ff64b739fd7fed99f4e4a199f42052c9f0a95ca9e9316759e916fbf9e0456dc9e03f8169d22e58a9c81d6c49c62b0c59c2c99319c29f8989c1b93169b9223f59b2add7a9b05e59a9a0cdfa6999adf0998dc679498a68aa1985f6cf29859c3ba981608d697b9b23297b7daf09786b827977ef1ba9778c1e9
  | 7, 10 => 0xbc5e5d17bc08cfbebbee72eebb774edabb63ba0abb54cb92bb0e0108ba6d173fba2b9e5cba27a2e7b97b0065b82b38deb8142481b7f1ade0b7df06ccb7ce6897b7899264b76744e1b748805bb6e50986b66f7838b5d44a16b5721c36b53fb4b0b529d6fab4f9220cb4690bdeb45ce707b44866a4b420efb3b415c958b2c12655b2704915b26764b8b1ed8cc5b1e97998b16cdf39b11eceecb093d0b7b057bd4db0347804b010de39af80ee69af162b56aeb353adae9c61ccae3e580cae2ddb30adf21ac2add35c92ad756803ad2544e5ad2346e2ad2132fface3ecd0acde2736acdd1258acc29d22acbe7cf6aca8a53eaca54a6cac84aed6ac232a16abdf9922
  | 7, 11 => 0xcf470d3fcf1bbaddceef3988cece8167cd7dee61cc8f7e1ecc601600cc0c8509cba5b73ecb88c5fecaee327cc9e49f92c9cd9372c99c7a1dc9747cacc94c789dc90cf9c3c8e4e01fc8b9bfecc886d99cc8554915c8150dd3c7b32edec785f981c74489a5c73143e7c70abff5c56ad34ec55e60c7c53903b6c529931ec4faed12c49922f1c498840ec47cf09cc4451d08c419721cc3f3fb30c3e202bac3a00754c3886381c2dc467ac2857f2fc27c73fdc263fc04c1dd57cdc1b1a392c10c02a4c04a8c52c023933cbf77e8f2bf512456bf200db9bf124797be9a89e6be695f7bbe59aefbbdc9aa9ebdbcbcf9bdb6feeabd9bd061bd439f2abce7f762bc676d18
  | 7, 12 => 0xdc664b6cdc12c4f5dbf1184cdbef61f9dbb9a8eada9eb379da5795cad9a573d6d9959052d992d597d97a2451d93cdf69d917dd35d8952e42d8692182d81dc97ed8071dc5d7ada565d7989345d735d4e8d7088fb1d702c34cd6c5a451d6c294c3d6b6cb7ad6ae52a7d6a7a775d6a73c43d6601e94d5c2badbd5b68316d5afa43ad579a559d5643abfd51e46e9d4f3201bd4e007f1d4a4aff9d49ee4cad4718155d41f355dd3ff6fb0d3f4e0ced3e5e29fd3cb3226d3b88f8fd3918e75d3841477d362ff71d362ea72d28f400fd225d49ed1fcc2c0d1cb43a5d1a8149bd19d94e2d196d31fd183c896d10247a6d0e6275cd068fda8cfe773d2cfdf5a80cf6b883b
  | 7, 13 => 0xf47029daf45f95ecf43e12c1f3bf396bf2dc256df24d4b35f1fe08cef1a83581f1941fbdf093c9ddf01cdbf7ef703975eef1e383ee1bcf25ede466b3ede45fc3eddad6c7edbb99aded5e7101ecbc64f9ec60295beb905cfcea7efc84ea5360b2e9db2893e9d25a02e99d359fe92586f2e81e9236e7f02bdfe7ebe216e6f1e799e6bb34efe683c58de626cedfe6229f55e4626c12e452de10e35415e2e32d9212e2c74672e2be95e4e2af959ce297c0d6e15d2244e110a1cde102eb85e0d9326be04f7f57dfc4de83df3ebfe7df15ae09de9cb3dfde7ee7a5de7188f0de477843de2a6b41de0ed8d8ddd51b2cdd8a4ccddcf9058ddcb673bcdc9dbacedc8bbf1f
  | 7, 14 => 0xfff34642ffbdca76ff58368ffead0b06fe5f95f0fe497450fdfb84e2fde58231fdcf2a31fd4f3b6cfd0a45effcfbdfcafcf1f8ccfcdbb10dfc3ca82efc3a7687fc038107fbfd10dbfbeb205afbbeb64ffb36c640fb033933fab9e275fa681ebafa3a5618fa273871fa23bd4cfa01c2cff9ec4deaf9c0c33ef9ada36df9a3c59df95da95df91e1ed6f8feafe9f8e12656f8cb2196f8babc6df867a110f78c149df71be945f6a9fbeaf68f07c9f68586caf578ed5bf53abc6ef4f33bcff49c76a5f49987edf48fc2f6f48e19ecf48799b4
  | 8, 0 => 0xfde69bc6f9ef2490f7131a73d7a4cf54d702c34cd06d2d32cd04f437bfaa9912bbee72eeae3a598370686e705f3a7b795a1c9b02469d79d946660a772f29522928691e86242761f201b9713d
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 3, 0 => 0x20040ea22010140084206
  | 4, 0 => 0x4008420600100207002108180080083400842060008020540324802004210300080103a2100406004044168840900000000040010020681200804000000100000002a2192400812008020042103544402020020020d4432480188401018008410500000004812008040040081c00842068010840d4420080c0000002800000028010840c0040041a8840900000801030000000b0520080c008008320480200
  | 5, 0 => 0x4c13008040042082801001060020020c0020040c00000010000000500108206004004180000001500c92000000000940434806828610080100106000000060040041a886490080100106a0192402c93208040000001d00c92010020020c000000100000001001001060020020c004004180000000800000020020020c0040041a884090080000002000000080000001000400818008010300000008c932080400800832048020000000002000000040000000801001060020020c004004180040081801011050020020c000000140000002b04c020064990402000000040080083001001060020020c00400418008688280100106
  | 5, 1 => 0x100206000000140040081b04c02010020020d0d430804000000153480201a2102402c9320804000000100080103a021a40200000014000000200100106a4a18402000000158260100d04c82010020020c004004180000000801011020020220a0020040c00000020008010300000004000000100064880504c820100000008000000040080083001001060000000a81200804000000100081100a88804000040041a9a40100a04802000020020c0020040c0000002000000020020020c0020040c0000002000000050000000c00000010002008100100106a6900402004004180000002800000050000000ac9320800000000080000006
  | 5, 2 => 0x40021040c004008180000004000000020040041992641008010010640900403094208061a861008000000200000008004004180080083001001060010020744324804000000080100106000000020043441680649008000000400100206000000100000001510c920100000003442048029260100801001060000000400000008004208200100106a2192400004044140000002801001060020020c004044140000002000401020020020c0000000400800830010010600000006000000080040081801011050000000b4432480400000015050c2010000000c0000000a8264100d10812010020020c00404414008008300000004
  | 5, 3 => 0x881200806a064900801001060020020c00000018000000100000002a6202402000000040080083425082010020020c000000019264100510c92010020020c00000010006488000000001a2102402000000100080083001001060000000400400418008088280000004000000020000001400800830000000100000004004004180000001001001060000000b442048040080083204802010010020600400418000000080000002000000040020040c00868828000000100000008c1300804006488000100106001882074032480000800830000000100000009493008040000002204802010000000200000008008008353101201
  | 5, 4 => 0x8010010664990402812008010240100524c0201000000040040041800800832048020100000009503048058260100800000020020020d0140080400000028008110000000004000000168064900800000020020020d014008068086900801001060000000b494308040000002000000020020020c001004080080083001011050000000400400418000000200105105000000040040041a9880900800000010000000c00000014000000200000005
  | 6, 0 => 0x20000000c0000001500122000000000000000016884090000000004000000000000001800000015050c2000000000a0000001698809000000000500000006000000100000002800000050000000349430800000000100000002a620240000000018000000280000001000000040000000a988090080000004000000040000000c00000030010d10500000008000000180040080801011050000000400000018000000151081201000000080000000e024010000000002090044000000000c000000100100106000000050d4308000000002000000034090040200048406a240100204802000001c20309420804000000080000005
  | 6, 1 => 0xa219240200000000000000102806200409004000000000a128410000000004000000060032040698809005010d20100000006004004182c4010040500200000000040000001000000008000000300080200000000100000002000000020000000400000014000000300000004000000080043441400050808000000280a00400000000100000001d3012200a620240000000008000000100000002000000040000000800200800000000300000004000000198260100000000040000000c000000128286100000c010164990402000000040000002800000040000000c000000080000002531012000001c20200000018000000280000006
  | 6, 2 => 0xa021a4000000001000000018000000200100200000000080001080520c12000000000800048406908690000000002a8182400000000080000002000000020000000a000000080000002800000010000000c0000001aa064900001011010000000b44324800000000200000005000000094032480000000020000000500000002000000080042080324c82000000000800000018006008000080100000042014c0488000000002d40c1200a8990400c130080000000028000000500102203503048000000003000000040000000a00000018000508080000006a021a4020000000d92641000000000280a0040000000018000000000084100
  | 6, 3 => 0xa00000010000000183802200000242020000001000000022108020000000008c13008000000002b04c02000000000400000016806490080000002000000020000000800000010000e10140900401404348021284100000000030000000749430800000000300000000000000040000000400000008000000200000006000000080000001d10812000000000c000000080000003400c020000004202000000140000002800000040002420200000018000000280000001000000040000000c0000001000000020000000c00000010000000300000006a8182400000000180000001000000060020220200000010000000200000006
  | 6, 4 => 0xa000000180000001000000060000000c0000000c0000002b24c82000000000a0000000c00000020000000600000004000000080007080800000040020020d51028800000000180000002a62024014c4048040080083000000030000000400000010000000200000006000000040000000c0080083500c9200000000094c204800000000200000002000000041630080000000018010010600000004000000080000001000000030000000550324800000000100000002a021a4020e008800000000280000002001002060000001800000028000000586180400003244040000000800000050000000000304406806490080000005
  | 6, 5 => 0xc00000010000000300000004000142020000000c0000002000000030020220a00000018000000200002100a2192401480488000000001000000040000000a00000010000000100000000000000080000000e0280100800c0100000000060000001000000020000000540080400c1300800000000280000002000000040000000800000018000000400000008000000140000001000000040000000800400418000000280000005409004000030040000000030008010300000008000384028064900000000046098040000000008000000080000004a881c40000000008000000180000006a4a184014c404804000000200000003
  | 6, 6 => 0xa021a40000000014000000180000005a2102402000284000000001304c0200001002060000000a88409000000000400100200000000080000001d310120000000000000000129880900520c1200a021a40000000010000000080012101000000020000000800800830000000600000004000000180000002000c010100000002000000080000002800000050000000a00000014004008180000004a021a4020000000400000028000000500000009443248000000001000000030000000d513008000000003000000046499040151210800000000100100106000000054c2008000000001000c8101a402440000000018000000200000002
  | 6, 7 => 0x20020c00000004000000200000005a0192400000000100000001000000050000000c000000100000001000000040000000a00000010000000200000002000000035100880280649004350c2010000000400000008000000100000002000000020000001800070808180220080a00401014008021a86100d10812000000000a00000018008088280000002a8908400000000100000002d010d200000000040000000c00000018000a100000000020000000c0000003000000060000000200000004000000080000002000000080000001000000010000000600000002000000169060900000801010000420200000008004008180000006
  | 6, 8 => 0x800000014000000200000001a0192400000000120280100000000040000000940434804000000080100106002102020a0088000000001000000040021a20b40324800000000100000003000142034c4048000000001000000020000000800000010000000200000006a42024000a00880000000028000000500000005404348028286100d308120000000006000000100000001800000020b10040140324802a06090000000001a81824000000000218601000000000200000004000000129880900000000040000000c00434404000000200000006a019240200000014000000000000006649904000000000c000000300000006
  | 6, 9 => 0x40000001400000018480e2000000000200000016a0609000010010600100206003004040000002000801036499040000000014006408080000002a0a1840000400418000000200000004000000000000001400000008480e200001902000000000a1a86100801001060000000a0000000c0000003000000040020020cc020080000408808000a1010000000a0000000c0000001510c92000001c20301400802a260100058c02000000000400000008000000254440200a61004000000000800000018010010600000008000000040000002800000040002420200000012886490000000003000000080000000800000014350c200
  | 6, 10 => 0x6000000080000002858c82000000000c00000008000000280000001000000060000000c0000002000000040000000400200404000000280000002a0a18402000000080060880800000020000000551008800000000280000002a210240000000018000000200000001000042020000001a808690000100106000000080032440502401000010010664990401503048000000002000000010010220200000004000000080000005000000060040441400800832048020100000004000000100000002000000030000000600000008000000200000002a8980400000000140000001204802000000000d0942080298809005010d200
  | 6, 11 => 0x1c20000000016806490000000002a0212400000000100000002d00c9200a8192402000000080000002000000030000000a000000080000002000000040000000b503248040000001500c920000000004000000080000002501092000000000c000000080000002000000040000000200000014000000100000004000142020000001a88409008010d105000000081620080000600808000000484a10402004004180040080800000020000000c0000840400000010000000200202202000000100000003000000040000000a0000000c00000010000000440900403094208040000002531092000000000400000004000000100000004
  | 6, 12 => 0x8000000040080083000000040000000d4c42480000000028000000100000002000000100000003000000020000000c0000001400000028000000400000002000384061a861005250c20100000009484048000000002000000036098040200000014000000300000005000000054043480212841005010d2000000000a003204061a86100000000050000000400000012928610080000005a81924000000001400000035440a2000001c200812008000000002c25082000b1804000042040400000008000000500000004000000040000002c350c20000014202c130080400000008010d1010000000400000018000000200000002
  | 6, 13 => 0x40000000000000008000000600000004000000100000001000000020000000cc9320804000000080000006000000054143080292861000000000400000008000000140000000d210d200000000080000840580401000000000500000006163208000000000000000030000000d4c4048000000000800801010001c2034032480000000020000000200000004000000080000002d050c2000000000b5132080000000028000000040900400000000140000001000000030900c400000000040000002d44802000000000400000014000000200000006a8192401414308000000001500122000021820200320404000000100000001
  | 6, 14 => 0x400000014000000300000002a2192400000000080040080800021016098040200000010000000180000000000000054c40480000000020000000300000008120288000000001800000020000000800000014008008300000002000000060000001800000020000000500000008004004180000000d010d20000000002000000180000001d31092000000000a00000018000000300000001000000040000000c00640808480a2000021220200000018000000200000004a01924000000000c000000200000006000000080000000992641008010d105a021a40000200404000108080000003a4a1840000300404000000100000002
  | 6, 15 => 0xa019240200000014000000300000002409004014043480000000020000000000190202000000100040080c2508200000000014c4048068064900510812010000c2000000001800000018010010600014202000000100000002000000020000000a000000100000000a048020100000006000000000000001000000040000000b404348021a86100324c820000000009014008000000001000000040000000c0000001000000024048020000192200000000180000001800000060000000c00000014000000280000003609804000000000800000010000000400100206000000080000002000801030000000400000010000000200000002
  | 6, 16 => 0xc0000000c0000000001001060000000c16320800008688080000006000000080000000a90609000000e1010000000400000018000000100000005000000080000000a0280100800c010100000004000000180000001000000034090040000000012a0649004250820000000004000000140040080800801030000000b5120080000000028000000400000004000000100000003000000050000000c00000014000000200000002409004000020040400030800000000684a1040000000018000000100000005000000080000001000808828000e1010000000600000014000000300000006a210240000000010000000200000003
  | 6, 17 => 0xa0192400000000198260100000000040000000400000008000000280002101a818240200000008000000200000002000000020000000c008088280000002000000094432480692861000000000500000008c13008040000002000000060000000c000000080000001000000020000000a000284000000000000c8100a6202400000000040086080d10c92010000000c0000000c000000103806200a8192400000084040000003000000050020020c000000140000003000000040020220a000000140000000800000060020020c0000000800000030000a1000000000400000008000000100000002000000080000000aa06490000000005
  | 6, 18 => 0x951100800000000180080101a421a4000000000c000000100002101a881c400000000140000001000c410086a18400000000021a8610000000002609804000e0288018040100000000030000000800000010000000100000004a620240200000008000000100109101a4a184000000001400000018000000480a00400000000098260100000000060000000c00000008000000100000004000000040000001800000010000000500000008000000080060080800000050000000a00000008000000200000004a4a18400000284040040081d10c9201000000040020440000000000000000500000004000000180000003000c8100
  | 6, 19 => 0x8000000140000002000000020000000a000284040000002800000026499040000000018000000200000006000000035132080000000005050c200a0a18400004004040000000c25082000000000a000000140000003000000030021a20a0000000800000000000000300000004c93208000040081800000050000000600000008000000280000004000000060000001400000020010010180180400000000100000002324c820080a00402000000080000002000000010020020c000000140000002801001060000000200310400000508080000002a8988400c93208040000000000000040701440000000014000000300000000
  | 6, 20 => 0xc0000000800000060000000c0000001024011000000000200100207484048000000001800000050000000b50324802808490000100106000000020000001a1a861005308020000024202000000160240100540c120100000004000000140000002800000050000000a00324405024010000000004
  | 7, 0 => 0x40000000c00000018000a100000000020000001000848808000210000024202000000180000002800c1100000000080002840400000010008010100100200000084040000001000c8100000242020041040000000008000000400004200004044040000003000000060000000c000000140000001000000010000000200000004000000280000005001882000000000c00000008000a1000021a2000000840000000030008010000004200000000140000003000000060000000400424400000000300000006002082000030040000000008000210000192200002004000086080000021000010820000000008000000200012101
  | 7, 1 => 0x190200000000180000002000000030000000a000000140009080800000060002420000400400000708000000001001082000000001400000030000000400000004000000180000000800000000021820000430400000908000000005002002000000000c000000180000002000000040040440000000028000e101000000020000000400620800000a1000000000c00000018008008000000001002002000000001800000008000e10100080200000000180000001000000060000000c0000001800000028000a10000000000000000100000001000c11000000000a0000000c0000002000000060000000800000018004088000000001
  | 7, 2 => 0x1c2020000000800000028000210000000002000000140086080000000060010020000000018000000300000004000000020000001800200800010410000000008000000180000001000000050000000400000008000908000000005000042020000001400000020000000300000004000384000060080000000040000000a000000100000000800000030019020000000014000908080012100002122000000001000000030000e1000000000c000000140060080001011010000000400304400000000200080100001002000000001400010800000e10000004200000000180000001800121000000000a00000018000000100000006
  | 7, 3 => 0xa000000080000001800000060000000c000000000000002801001000000000c00038400000708000000002000000060000000c000000200000001000000080000000400200800000a1000000000600324404000000300000002000000080000840000000010000000400000004000284000084880000000020000000a0032440400000010000000100000002003004000000002000061000010020000008404006008000002100000000020043040000000010000000400000008004244000000001000000060000000c000000100000001000000040000000a000000000000000800000010000000800000004000000300000001
  | 7, 4 => 0x40000000400000018000e100000000080002840400808800010d101000000080000001800000028001210000212200000384040000000801041000000000a00000010000000000000004001022000040440000010800000210000192200000000040040080000000040000000600008400000000080000004000242000004840000800808000000100000006000000140000002001011000000000400000000000000280012100000000080021040000600800000000000180200004044000000003001081000000000c00000018000000300000006000000080000000800000000000a1010000000c00028400006488000101101
  | 7, 5 => 0x142000000001000000028010d100000000060000000c008408000000006002002000000000800800800000000100014200000000040000000800000050000000600000014000108000000002000000040000000c0000002800000050000000400300400000000180108100000000060000000c00000010000a1000000000a00000018000000200081101001802000003840000640808000e1000000c2000000000800090808010810100000008000000080000001800000040001c200003204040000000800061000000000a00028404000000100000004000000040043440400000028000e1000000000000000010000000100108101
  | 7, 6 => 0xc000000100000002800000060000000a0000001800000020000000600192202003104000000001800000040000000400000004000000200012100000000020000000800000030000000400000008003004000000001000000020000000c000000180005080000000040000000800304404000000180000005000242000000000800090800000000300000002000000100000002000811000021a202000000140007080000000060000000a000000180000002800000020001c200003204000000002000000040000000200420400000000000104100001902000000000c0000001000000010000000400000004000000280002100
  | 7, 7 => 0x6000000140000002800121000018220000000008000000300000004000000020032040000000018000a1000010820000000008000000180000005000000040000001000000010000000500000006000184000009080000000030000000c000000140007080000000060000000a000000000000002800c91000000000200000004000000100000004000242020000000c000000000000001000000020003840000000020010010000080200000000040000002001011010019220000000004000000180081100000000020000001800000028001210000004200003104000000002000000020000000c00000010006488000100100
  | 7, 8 => 0xc00204404008688000000006000000000042040000090800010c10100024200000000080000001000c81000000000c0002840000000008000000400000004004344000080880001011000000000800000008008408000000004001902020043040400000030000000500000006000284000000001800000050021a2000000000800000030008010000000008004244000000000800000060000000c00000000000508080000004000000040000000800000010010d1010000000c000000180040080800c1101000000080000000800400800000000000004200000184000000000800000050000000c00000004000000200000004
  | 7, 9 => 0x2022000000000800000018000000300182202002004000001080000c41000002420000000014004208000000003000000040000001400808800010c10000192200000000040000001800000050010820000000008000000200000006000000020020040000000010010c1000010220000324400006208000000003000242000000000c000000300000005002122020003840000070800000000200000002002044000000001000000010000000c0000000800640800000000000000004004244040020080000000060010220000420400000908000080101000042020032040000000030000a1000001c20200000004000000180000003
  | 7, 10 => 0xa004204000000000800000020000000c000000080000003000000050001c202000284000086880000000060000000c00000008000708000000002000000020000000c0000002001041000001c202000084000060080800c11000000000c00000004000000200000004000000020000000c00010808000e1000019020200028400000000000000002001822000001840000000010000000200000004004244000000000800000010000000a0000000800000010000000600024200000000040060880000000020000000a004304040000001000000020000c200000000080000002801091000000000a00304400000000280000002
  | 7, 11 => 0x10220200018400000000080000006001802000000001800000020000000300188200004004000007080000000030000000c000000140000002000000020001c20000000010000000180081100000000020010040000000028000000500000004000000180084080800000040000000a0000000400050808000000500000002000000100000002800000020019220000028400000000200000002000042020032040000000018000000300000006000000080000000000000040000000c000000080000002800000060000000c0000000800640800000a1000000000c0000000c0000003000000050000000c000000180080880000c0101
  | 7, 12 => 0x14200000000000086880000c11000021a20000200400000108000000004001082000042440000000008010010100208200000000040000000800c0101000000040000000800648800010c10000000004000000000000002000000060021220200048400000000080080100000042000000000c0040080001041000000000c0002840400000028000000600000004000000080001080000000060000000400000008000000300000006001002020000000c000000080002101002182000000001000000000000e1010000000a002104000005080800000030000000c00000014000000100000002000000080031040000200800010c100
  | 7, 13 => 0x1c2000000000c0000002000000000000000a001004000084080000000020001c2020000001000050800010d10000000008000000040064880000c4100000000000000000800000020000000400000008000000100000002001001000000000a00000014000000300000002000242020001840000000030000000200102200000000100005080000000040002420200000010000000200000005000000040002840000000028000000100212200003204000000001800c810000000002000000080001080800000020000000400420400004008000108100000042000000000c00000028010910000000004000000100005080000c0100
  | 7, 14 => 0x40000000400000020000210100180200000000080000002800000060000000200000004000000180000006000242000002840400000030000e10000108200000000140000001000000050000000c000000180080880000c0100001022000000000c006088000000004001822000000000c00000020010c100000000020001840000000030001210000000004000000100007080000c010100000008000000180020080000000030002420000000010008008080000004000000040032040000868800010d100
  | 8, 0 => 0x10000000200000000000000000000000000000020000000400000000000000000000000000000000000000000000000000000200000000000000000000000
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
  | 3 => 27
  | 4 => 131
  | 5 => 216
  | 6 => 354
  | 7 => 267
  | 8 => 25
  | 9 => 1
  | _ => 0
def CN : Nat → Nat
  | 3 => 3
  | 4 => 41
  | 5 => 302
  | 6 => 1311
  | 7 => 948
  | 8 => 19
  | _ => 0
def facts : List SliceFact := [(Restriction7.dom, Restriction7.roots, Restriction7.goal, 8), (Restriction8.dom, Restriction8.roots, Restriction8.goal, 7), (Restriction10.dom, Restriction10.roots, Restriction10.goal, 6), (Restriction11.dom, Restriction11.roots, Restriction11.goal, 6), (Restriction13.dom, Restriction13.roots, Restriction13.goal, 6), (Restriction14.dom, Restriction14.roots, Restriction14.goal, 6), (Restriction17.dom, Restriction17.roots, Restriction17.goal, 6)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 277, 9, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction7.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction8.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction10.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction11.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction13.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction14.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction17.lower⟩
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
private theorem tagChecked_276 : ∀ i, 276 ≤ i → i < 277 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 1 276 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 277 → dat.tagsOK i = true := (range_split (range_split (range_split (range_split tagChecked_0 (range_split tagChecked_12 tagChecked_24)) (range_split tagChecked_36 (range_split tagChecked_48 tagChecked_60))) (range_split (range_split tagChecked_72 (range_split tagChecked_84 tagChecked_96)) (range_split tagChecked_108 (range_split tagChecked_120 tagChecked_132)))) (range_split (range_split (range_split tagChecked_144 (range_split tagChecked_156 tagChecked_168)) (range_split tagChecked_180 (range_split tagChecked_192 tagChecked_204))) (range_split (range_split tagChecked_216 (range_split tagChecked_228 tagChecked_240)) (range_split tagChecked_252 (range_split tagChecked_264 tagChecked_276)))))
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
private theorem z3_24 : ∀ i, 24 ≤ i → i < 27 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 3 24 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 27 → dat.check 3 i = true := (range_split z3_0 (range_split z3_12 z3_24))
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
private theorem z4_120 : ∀ i, 120 ≤ i → i < 131 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 11 120 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 131 → dat.check 4 i = true := (range_split (range_split (range_split z4_0 z4_12) (range_split z4_24 (range_split z4_36 z4_48))) (range_split (range_split z4_60 (range_split z4_72 z4_84)) (range_split z4_96 (range_split z4_108 z4_120))))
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
private theorem z5 : ∀ i, 0 ≤ i → i < 216 → dat.check 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_12) (range_split z5_24 z5_36)) (range_split (range_split z5_48 z5_60) (range_split z5_72 (range_split z5_84 z5_96)))) (range_split (range_split (range_split z5_108 z5_120) (range_split z5_132 z5_144)) (range_split (range_split z5_156 z5_168) (range_split z5_180 (range_split z5_192 z5_204)))))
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
private theorem z6_348 : ∀ i, 348 ≤ i → i < 354 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 6 348 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 354 → dat.check 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_12 z6_24)) (range_split (range_split z6_36 z6_48) (range_split z6_60 z6_72))) (range_split (range_split (range_split z6_84 z6_96) (range_split z6_108 z6_120)) (range_split (range_split z6_132 z6_144) (range_split z6_156 z6_168)))) (range_split (range_split (range_split z6_180 (range_split z6_192 z6_204)) (range_split (range_split z6_216 z6_228) (range_split z6_240 z6_252))) (range_split (range_split (range_split z6_264 z6_276) (range_split z6_288 z6_300)) (range_split (range_split z6_312 z6_324) (range_split z6_336 z6_348)))))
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
private theorem z7_264 : ∀ i, 264 ≤ i → i < 267 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 3 264 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 267 → dat.check 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_12) (range_split z7_24 (range_split z7_36 z7_48))) (range_split (range_split z7_60 (range_split z7_72 z7_84)) (range_split z7_96 (range_split z7_108 z7_120)))) (range_split (range_split (range_split z7_132 (range_split z7_144 z7_156)) (range_split z7_168 (range_split z7_180 z7_192))) (range_split (range_split z7_204 (range_split z7_216 z7_228)) (range_split z7_240 (range_split z7_252 z7_264)))))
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
private theorem z8_24 : ∀ i, 24 ≤ i → i < 25 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 1 24 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 25 → dat.check 8 i = true := (range_split z8_0 (range_split z8_12 z8_24))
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
end Restriction18
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xfffffffff8880000f800c000f0000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(226854911280625642308916404954512140970, 58, 59)]
theorem lower : Lower dom roots goal 11 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction18.lower)
end Top
def target (x : Fin 7 → Bool) : Bool := (340282366918626997314141930881395195904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [10, 5]⟩, ⟨.and, [12, 6]⟩, ⟨.or, [2, 11]⟩, ⟨.and, [14, 9]⟩, ⟨.and, [3, 15]⟩, ⟨.or, [16, 13]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_104584__k11_aux

theorem PEqualNP.Outside.V_meta_104584__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366918626997314141930881395195904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366918626997314141930881395195904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_104584__k11_aux.upper, PEqualNP.Outside.V_meta_104584__k11_aux.lower⟩
