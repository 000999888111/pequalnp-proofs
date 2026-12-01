import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114695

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
def dom : Nat := 0xffff000000000000000000000000
def goal : Nat := 0xeaa8000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def pairs : List (Nat × Nat) := [
  (97, 99), (97, 101), (97, 105), (98, 99), (100, 101), (102, 103), (102, 110), (104, 105), (106, 107), (106, 110), (108, 109), (108, 110),
  (96, 99), (96, 101), (96, 103), (96, 105), (96, 107), (96, 109), (96, 110), (97, 111), (98, 111), (100, 111), (102, 111), (104, 111),
  (106, 111), (108, 111), (96, 111)]
def dictW : Nat → Nat
  | 0 => 0xaaaa000000000000000000000000aa00000000000000000000000000a0a00000000000000000000000008888000000000000000000000000555500000000000000000000000033330000000000000000000000000f0f00000000000000000000000000ff000000000000000000000000
  | 1 => 0xee00000000000000000000000000ecec000000000000000000000000e0e0000000000000000000000000cccc000000000000000000000000cc88000000000000000000000000cc00000000000000000000000000c8c8000000000000000000000000c0c0000000000000000000000000
  | 2 => 0xfaf0000000000000000000000000fa00000000000000000000000000f8f8000000000000000000000000f0f0000000000000000000000000f0a0000000000000000000000000f000000000000000000000000000eeee000000000000000000000000eecc000000000000000000000000
  | 3 => 0xfff0000000000000000000000000ffcc000000000000000000000000ffaa000000000000000000000000ffa0000000000000000000000000ff88000000000000000000000000ff00000000000000000000000000fcfc000000000000000000000000fafa000000000000000000000000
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
  | 3, 0 => 0xd52074e51874d4d874d51674f51474d65074ed1864d35874d51274b51874dd1874d51c74d52244d55874fc9874d51874d5d874d61854a3d874
  | 4, 0 => 0xd50e24d518712834c385354628ea0d51834d518702ea8c38575461c6bed51875d51872aeb3461d7faa30ebac518750518702775461d754930ebaa4587506a8c3a6a8c391754620ebaa30e65
  | 5, 0 => 0xd51874
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xfbf7e8d2f6b36b68d6f83ca5cd3337fdc80b5792ba9c79d7b3ba84cdaf04bcc8984c60ab762190e372276972644bbe5d6398808b59a9ee645012e91a3f7e256e11f3160c0d728911009ba2f2
  | 4, 0 => 0xeefb2e1ceabe6051e7ff0fa7d0cb992cceaa5551cd5f40bac4f0dddabf6fb868a884d7f8a7c12422a32987418fab096572e6bba7575b7ecb5605db4352db954552d57e073f7e256e3cc9bd3e2fa6186c03fbf3fe
  | 5, 0 => 0x3f7e256e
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
  ⟨dom, goal, roots, pairs, 32, 5, 112, widthAt, 1, 32, 0,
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
def dom : Nat := 0xf0000000f0000000000000000000
def goal : Nat := 0xe000000080000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340282366841710300967557013907638845440]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (77, 79), (77, 109), (78, 79), (78, 110), (108, 109), (108, 110), (76, 79), (76, 109), (76, 110), (77, 111), (78, 111), (108, 111),
  (76, 111)]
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
end Restriction1
namespace Restriction2
def dom : Nat := 0xf0000000f0000000f0000000f000
def goal : Nat := 0xe000000080000000a00000008000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(4867778306009768857636055159930880, 46, 110)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction1.lower)
end Restriction2
namespace Restriction3
def dom : Nat := 0xf0f00000f0f00000000000000000
def goal : Nat := 0xe0a0000080800000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xff00ff00ff00ff00, 56)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction2.lower
end Restriction3
namespace Restriction4
def dom : Nat := 0xff000000ff000000000000000000
def goal : Nat := 0xea00000088000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f0, 4), (0xff00ff00ff00ff00, 56)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction2.lower
end Restriction4
namespace Restriction5
def dom : Nat := 0xffff0000ffff0000000000000000
def goal : Nat := 0xeaa8000088880000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (65, 67), (66, 67), (69, 71), (69, 101), (70, 71), (73, 75), (73, 105), (74, 75), (77, 79), (77, 109), (78, 79), (78, 110),
  (97, 99), (97, 101), (97, 105), (98, 99), (100, 101), (102, 103), (102, 110), (104, 105), (106, 107), (106, 110), (108, 109), (108, 110),
  (64, 67), (64, 71), (64, 75), (64, 79), (64, 99), (64, 101), (64, 103), (64, 105), (64, 107), (64, 109), (64, 110), (65, 111),
  (66, 111), (69, 111), (70, 111), (73, 111), (74, 111), (77, 111), (78, 111), (97, 111), (98, 111), (100, 111), (102, 111), (104, 111),
  (106, 111), (108, 111), (64, 111)]
def dictW : Nat → Nat
  | 0 => 0x33ff000033ff000000000000000033330000333300000000000000003030000030300000000000000000222200002222000000000000000011110000111100000000000000000fff00000fff00000000000000000f0f00000f0f000000000000000000ff000000ff0000000000000000
  | 1 => 0x77770000777700000000000000007777000000000000000000000000707000007070000000000000000055ff000055ff0000000000000000555500005555000000000000000050f0000050f0000000000000000050500000505000000000000000004444000044440000000000000000
  | 2 => 0xc0000000c0000000000000000000bbbb0000bbbb0000000000000000aaaa0000aaaa0000000000000000aa000000aa000000000000000000a0a00000a0a00000000000000000a0000000a000000000000000000088880000888800000000000000008800000088000000000000000000
  | 3 => 0xe0e00000e0e00000000000000000e0e0000000000000000000000000e0a00000e0a00000000000000000dddd0000dddd0000000000000000cccc0000cccc0000000000000000cc000000cc000000000000000000c8880000c8880000000000000000c0c00000c0c00000000000000000
  | 4 => 0xeeee0000eeee0000000000000000eeee000000000000000000000000eecc0000eecc0000000000000000ee000000ee000000000000000000ee00000000000000000000000000ecec0000ecec0000000000000000eaea0000eaea0000000000000000eaea000000000000000000000000
  | 5 => 0xfccc0000fccc0000000000000000faf00000faf00000000000000000faf0000000000000000000000000faaa0000faaa0000000000000000faaa000000000000000000000000f8f80000f8f80000000000000000f0f00000f0f00000000000000000f0000000f0000000000000000000
  | 6 => 0xffff000000000000000000000000ff880000ff880000000000000000ff000000ff000000000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xd400fff9200017e7fffcffc3fecccfff9c7871c787fff07f01f
  | 1 => 0xdf5ffff9fe6ffaaabfff25cdb511100060818600aa80000736d
  | 2 => 0xfeaafffff192499180031c30713220006386081555000368c92
  | 3 => 0xffffffffffffefe00003ffc00133300063878e7fd7ffffffc9f
  | 4 => 0x440000006180080000000c000000000000000000000000000
  | 5 => 0x80000001801aaabfff25cdb40554000039b68028000000360
  | 6 => 0x2aaa0006d19244140000c032000200000006000444000060c10
  | 7 => 0x8cc0000c1e3810000001800000310000007867f557ffff8c92
  | 8 => 0x200000060000055dc000da3e78277400033fbe8480000067000
  | 9 => 0x2bff0006dfffe5600000dbc000abe8001b47f91078000300fe0
  | 10 => 0x410000180e00099980031c3c7133300063878e2060000c00f00
  | 11 => 0x6aea001ed1f2499b80031c3df130000063800020ea800c07f6d
  | 12 => 0xfe00003ffc001c3c0007c07f03878000f80fe0
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x7dc6fc3fc0000ca8c6871800007303b01f
  | 1 => 0x5e697e4be0000a8125892000011020910400002a0496248
  | 2 => 0x801481000000118a9ca0700002005204000000400a40800
  | 3 => 0xd41dad4900001a83b5a9200003107295040000473a7b81f
  | 4 => 0xffff4d4864e39fffe821001c03fffcaf894adbffff90c1005a0
  | 5 => 0xffff811481a01fffeffd6fdffffffdffadfbffffffb8c5847e0
  | 6 => 0xffffabf6d3b6fffff432d03683fffeafdb4edbffffc4aa60d14
  | 7 => 0xffffcd5ce5e39ffff9839ca823ffff3573978e7fffd5fb69db7
  | 8 => 0xfffff01f89481ffffdffdefeffffffffffffffffffff0fffa48
  | 9 => 0xffffffffffffffffffc3ffe923ffffefff6ffbfffff8cfc4fe0
  | 10 => 0xfffffe1fff491ffffdffdefeffffff3573978e7fffe08e40f00
  | 11 => 0xffffebfed3f6ffffffbbfdbff3fffff07fb5247ffffffffffff
  | 12 => 0x1fffffc3ffe923ffffefff6ffbfffff8cfc4fe0
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0x237913
  | 3, 0 => 0xca47d14a668d14a669114c2a9914c2981148de6d54
  | 4, 0 => 0x32c298515cb0a595570b5b5545cb06d5297291f6d55cb075b5570ae96d55a668db55699a46d55c296d53970a665515ca99154572a656955c2999b4572b296d45cb06d53572c6a6d55cb1a674540c299914c299e64572a679115c2981b5572c216d35
  | 5, 0 => 0xca99e46d56cb0a5b5446cb0a5b5496cb0a5b5956cb0a5b5506cb0a675516cb0a5b54c6cb0a676d16cb0a5c6d56cb0be96d56cb06d85536cb0a616d56cb0a5b5476cb0a5b5526cb0b9b5546cb0a5b54f6cb0b296d56cb0a646d560326d50405032c299d15032c151815cb0a5b5456cb0a1b5536cb0a5a5516cb0a626d56cb0a5b5426032a5b2c05cb0a5b5436cb0a5b5486cb1a5b5516cb0a5b5d56032c1f6d55
  | 5, 1 => 0x32c292c65030a666d55c299e66d56
  | 6, 0 => 0x32c295465032c1b5415cb0a5b54b6cb0a5b6956cb0a686d56032c296cb5cb0a676d56cb0a5b5516cb0a5b5466cb0a5b5546
  | 7, 0 => 0x32c296d55
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0x603b46ba
  | 3, 0 => 0xcc34e031bb28ba7bb6835f9b42caef253748f1652fcdb452
  | 4, 0 => 0xccf3a29fc2d9afa3c1a43b71a9255b809bc74dc99a46c6448ee1f0088abb28138615cd337c40bd5f780b94e575fc64576e65b49c6c7bec7b5cf2a06f556c0e7a50af94c449b7918b1c29b9070b655984095628f606db5efd00d34a53
  | 5, 0 => 0xef5008deebbc269fdaf7c71cd8e8968ed7d82a13d577f94ed302b87bcd13694dcade5e40c0cecc69bf4eb5d6b5444045a7e9f8b1a69bb1749c861037899b9a448665be31865c5c00860206cb830f8afd81cf34107594a3876efc8262590135bf4e6286c73af3ad8639eab6542613bb8a1f6a05520be376a60acf16180ab6c24906b0006004bf8176016da735
  | 6, 0 => 0xd68e5a1dd1c62b1fc3f6da1cad9b480e7ac4978c6814fe3e3e8eeffa2bf4f13726e08d911d3a7ecc
  | 7, 0 => 0x4f534f7d
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 3, 0 => 0x602a1d8c4f698c12451a879c1b71cc77
  | 4, 0 => 0x93183a7e914f5de590bf0fc65d8fc9e351f520d24f534f7d4cde06524bc436c1380423c3336e1f923290438f2d08bb582c1c12a52689453625240f6c14f5130511eeb33b0f9f676c090e818c07bd3455016da735
  | 5, 0 => 0xfa938a60f03ee257ec7433aae21c7e41d765eff8d3d1e321cf44e277cf09b423c44e1f6ac3f6da1cc0d87870bb00bfdeb37034f2af7f506f9fecaee39b62f4b0925f981c89a791828496de6982d41b077c695dfe7478160770b1deb567aea91f661dcc4a65d4abd46558874262b0bf5462aaa81658a61b7c4f534f7d4eea558a4c9ee74d4c83ad6645f6822e40b787343f7b427b3c05156337faa59133fb2f982f4fe8f82a0e5ea626f23f2926e08d911f71a79b1c7073ea1b61bfd013d11e0d0f43e8810cda279a0b1eb5e80a03065009d67527075473fb057adc8704c21181
  | 6, 0 => 0xc38559f8884f473265d4abd464695bea6440b0604f534f7d4c96d8814b1681b2411c9a744018b2943403d03d2d34d36d2c451db00813eaa0
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 3, 0 => 0x20880401042048061840900c3081201
  | 4, 0 => 0x1044020000108202000000000000001000841020000000041100800000000080000002000000050c10480000000004244020000102202411008000000001000000010010220200000006102090042041200
  | 5, 0 => 0xc20000000004004008000040100000802000001840000010800000a100001082000000840000200800000000100000000000000000000000800000010000000400000004000000080000001000000000000000400000008000000000180200000000040001080000c810000082200003204000000000000000020008020000000004000108000000001001082000003840000000000000000100108200000000080000000800061000000c200001044000000000000c010000000000000084000000000800000010008020000000004000000000006100
  | 6, 0 => 0x20000000800000000000000000000000000000000000000000000000000000400000000000000000000001
  | _, _ => 0
def widthAt : Nat → Nat
  | 2 => 22
  | 3 => 28
  | 4 => 34
  | 5 => 40
  | 6 => 40
  | 7 => 34
  | _ => 0
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 23
  | 5 => 35
  | 6 => 10
  | 7 => 1
  | _ => 0
def CN : Nat → Nat
  | 3 => 4
  | 4 => 21
  | 5 => 56
  | 6 => 14
  | _ => 0
def facts : List SliceFact := [(Restriction0.dom, Restriction0.roots, Restriction0.goal, 6), (Restriction3.dom, Restriction3.roots, Restriction3.goal, 5), (Restriction4.dom, Restriction4.roots, Restriction4.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 51, 6, 112, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xf000f000f000f000f000f000f000f0, 4)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction0.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction3.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction4.lower⟩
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
private theorem tagChecked_48 : ∀ i, 48 ≤ i → i < 51 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 3 48 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 51 → dat.tagsOK i = true := (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 (range_split tagChecked_36 tagChecked_48)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 2 i = true :=
  span_ok (by decide +kernel : span (dat.check 2) 1 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → dat.check 2 i = true := z2_0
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
private theorem z4_12 : ∀ i, 12 ≤ i → i < 23 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 11 12 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 23 → dat.check 4 i = true := (range_split z4_0 z4_12)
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
private theorem z5_24 : ∀ i, 24 ≤ i → i < 35 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 11 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 35 → dat.check 5 i = true := (range_split z5_0 (range_split z5_12 z5_24))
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
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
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
end Restriction5
namespace Restriction6
def dom : Nat := 0xffff0000ffff0000ffff0000ffff
def goal : Nat := 0xeaa8000088880000aaa800008888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(5192217631581220737063458250424320, 46, 110)]
theorem lower : Lower dom roots goal 9 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction5.lower)
end Restriction6
namespace Restriction7
def dom : Nat := 0xffffffff00000000
def goal : Nat := 0xeaaaaaa800000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def pairs : List (Nat × Nat) := [
  (33, 35), (33, 37), (33, 41), (33, 49), (34, 35), (36, 37), (38, 39), (40, 41), (42, 43), (44, 45), (46, 47), (46, 62),
  (48, 49), (50, 51), (52, 53), (54, 55), (54, 62), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62), (32, 35), (32, 37),
  (32, 39), (32, 41), (32, 43), (32, 45), (32, 47), (32, 49), (32, 51), (32, 53), (32, 55), (32, 57), (32, 59), (32, 61),
  (32, 62), (33, 63), (34, 63), (36, 63), (38, 63), (40, 63), (42, 63), (44, 63), (46, 63), (48, 63), (50, 63), (52, 63),
  (54, 63), (56, 63), (58, 63), (60, 63), (32, 63)]
def dictW : Nat → Nat
  | 0 => 0xcc00cc0000000000aa00aa0000000000330033000000000000ffff000000000000cccc000000000000aaaa0000000000005555000000000000333300000000
  | 1 => 0x5500550000000000333333330000000011111111000000000fff0fff000000000f0fffff000000000f0f0f0f000000000f0f00000000000000ff00ff00000000
  | 2 => 0x80808080000000007777777700000000770077000000000055ff0000000000005555ffff00000000555555550000000055550000000000005500ff0000000000
  | 3 => 0xaaaa000000000000aaa0aaa000000000aa88aa8800000000aa00aa0000000000aa00000000000000a8a8a8a800000000a0a0a0a0000000008888888800000000
  | 4 => 0xc0c0000000000000c000c00000000000aaffaaff00000000aaaaffff00000000aaaaaaaa00000000aaaaaa0000000000aaaaa0a000000000aaaa888800000000
  | 5 => 0xcccc000000000000ccc8ccc800000000cc88cc8800000000cc00ff0000000000cc00cc0000000000c8c8c8c800000000c888c88800000000c0c0c0c000000000
  | 6 => 0xea00ea0000000000e0e0e0e000000000e0e0a0a000000000ccddccdd00000000ccccffff00000000ccccdddd00000000cccccccc00000000cccc888800000000
  | 7 => 0xeecceecc00000000eeaaeeaa00000000ee88ee8800000000ee00ee0000000000ee00aa0000000000ecececec00000000eccceccc00000000eaea000000000000
  | 8 => 0xf000f00000000000f000000000000000eeeeeeee00000000eeeeecec00000000eeeecccc00000000eeeeaaaa00000000eeee888800000000eeee000000000000
  | 9 => 0xf0f0fcfc00000000f0f0f0f000000000f0f0f0a000000000f0f0c0c000000000f0f0a0a000000000f0f0000000000000f0c0f0c000000000f0a0f0a000000000
  | 10 => 0xfaaafaaa00000000faaa000000000000fa00fa0000000000f8f8f8f800000000f5f5f5f500000000f300f30000000000f0fff0f000000000f0ff000000000000
  | 11 => 0xfafafafa00000000fafaf8f800000000fafaf0f000000000fafaaaaa00000000fafa000000000000faf8faf800000000faf0faf000000000faf0f0f000000000
  | 12 => 0xff88ff8800000000ff33ff3300000000ff0cff0c00000000ff00ff0000000000ff00aa0000000000ff00330000000000ff00000000000000fcfcfcfc00000000
  | 13 => 0xffcc000000000000ffc0ffc000000000ffaaffaa00000000ffaaff0000000000ffaaaaaa00000000ffaa000000000000ffa8ffa800000000ffa0ffa000000000
  | 14 => 0xffff050500000000ffff000000000000fffcfffc00000000fffafffa00000000fffa000000000000fff0fff000000000ffccffcc00000000ffccff0000000000
  | 15 => 0xffffaa0000000000ffffa8a800000000ffffa0a000000000ffff888800000000ffff808000000000ffff555500000000ffff330000000000ffff0f0f00000000
  | 16 => 0xffffffcc00000000ffffff0000000000fffffafa00000000fffff0f000000000ffffcccc00000000ffffc0c000000000ffffaaaa00000000ffffaa8800000000
  | 17 => 0xfffffff000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xaa0000006a80000800000003e03fbfff801fe100abfffc002af
  | 1 => 0xa0a00000d0280000800000003e1417fff80a05f01fffffc00fff
  | 2 => 0xb3fffffe71fffd999ffff38c67ccc000001c60011e1ffffc1f07f
  | 3 => 0x70f00001f07c06aaaffffc94abf5553fffe4a5417e7ffffcff1ff
  | 4 => 0xfffffffffffffffff7fffffffc1fc000007fe000e1e00003e0f80
  | 5 => 0x7ffffffffffffdc3c00007c1f00fe000003ff000
  | 6 => 0x0
  | 7 => 0x0
  | 8 => 0x10000000078000000000000000000000000000000000000000
  | 9 => 0x80000000c000004000000030023c3ffff83e0ff01fffffc00fff
  | 10 => 0x20a00000606800444000006310002000000018001110000018c40
  | 11 => 0x2a0000006d000145400003635008280000181a0041e00000c0f80
  | 12 => 0xaafffffe6d7ffd57f7fff36bfc0aaa80001b5aa054000000da000
  | 13 => 0x800000006000444000006310020000000300015f5dfffcdfd70
  | 14 => 0x20000000600001555000036b540aaa80001b5aa01000000018000
  | 15 => 0x2aaa00006d6a81050800030343c8280000181a0041400000c0d00
  | 16 => 0x2aaa00006d6a81500800036803ca8000001b400054000000da000
  | 17 => 0x40c000018070020000000c00000aaac0001b5abe55540000dad50
  | 18 => 0x4c0000018e00026000000c700012320000631c808180000300e00
  | 19 => 0x4cee00018e7b826660000c739813300000639c00991000031cc40
  | 20 => 0xfffeffffffff828680000c83a013f3000063fcc09e0000031f000
  | 21 => 0x40c1000180707a0000000c000010300000601c00999800031ce60
  | 22 => 0x4c0000018e00026660000c739813330000639cc0999800031ce60
  | 23 => 0x4ccd00018e737a6660000c739813330000639cc0980200031c00f
  | 24 => 0x70000001f000038280000f80a01c0000007c0000dddc0003def70
  | 25 => 0x70f00001f07c07afafffff97ebdcbc80007c5f20e1e00003e0f80
  | 26 => 0x70010001f0007b8000000f80001c3c00007c1f00e1e00003e0f80
  | 27 => 0x7a000001fd0003c7c0000fe3f01c3c40007c1f1ee1e00003e0f80
  | 28 => 0x7c000001fe0003e7e0000ff3f81ebe80007f5fa0f5e00003faf80
  | 29 => 0xff32ffffff8c83f800000ffc001fbf80007fdfe0f9fa0003fcfef
  | 30 => 0x7f000001ff8007fff7fffffffc1fd400007fe501fe67ffffff19f
  | 31 => 0x7f000001ff8003f800000ffc001fc000007fe000fe000003ff000
  | 32 => 0x7faa0001ffea83fc40000fff101fc040007fe01efe000003ff000
  | 33 => 0x7ffa0001fffe83ff80000fffe01ff340007ffcdeff980003ffe60
  | 34 => 0xfff80003fffe0
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xaa002a88000007f001fdc0000000000000000000a8002a6
  | 1 => 0xa0a050288000078703c1ec000014100a054000001fc007f7
  | 2 => 0x33fe31bff8000199918c6740000cc00c601000001e1c0f07b
  | 3 => 0x80014840000002aaa494ab8000000000000000007e7c6f1ff
  | 4 => 0x80ff487fb80004000a420000002000521000000101e290f84
  | 5 => 0xffff08880422000006aaaed6ab8000341476150800011e029f808
  | 6 => 0xffff7000b00007fffb777539dcffffd333218cc5fffe55544a551
  | 7 => 0xffff7f00b78047fffbe7e5b1f9bfffdebead4fabfffee1e160784
  | 8 => 0xffff7ffeb7bffffffbff85bde33fffdff32decd5fffeff556f559
  | 9 => 0xffff88014c4007fffc040a43003fffdfffadeffffffefffd6f7ff
  | 10 => 0xffffa0a1686807fffd555b6b547fffeaaadb5aa3ffff111298c40
  | 11 => 0xffffaa016d4007fffd555b6b547fffeaaadb5aa3ffff41e2d0f84
  | 12 => 0xffffaaff6d7fbffffd555b6b547fffeaaadb5aa3ffff5556dad51
  | 13 => 0xfffff0f1f87c27fffe666e7398bffff333739cc5ffff5556dad51
  | 14 => 0xfffff0f1f87c27ffff777f7bdcfffffabafb5ea3fffffe03ff808
  | 15 => 0xfffffafbfd7eaffffffffffffffffffebeff5fabffffe1e3f0f84
  | 16 => 0xffffffabffeacfffffffffffffffffffeafffab3fffffe03ff808
  | 17 => 0xffffc0c1c87007fffe000e42003fffffffffffffffffffdffff7b
  | 18 => 0xffffcccdce7317fffe600e72003ffff232731c81ffff999b9ce62
  | 19 => 0xffffccefce7b9ffffe666e7398bffff333739cc5ffff99139cc40
  | 20 => 0xffffcccdce7317fffe868ec3a13ffff3f373fcd5ffff9e039f808
  | 21 => 0xfffffffffffffffffff80ffe023ffffc3c7e1f09ffffdddfdef73
  | 22 => 0xffffff01ffc047fffff7fffbfdffffff3f7f9fcdfffff99bfce62
  | 23 => 0xffffffffffffffffffff7fffdefffffff37ffcd5fffffffffffff
  | 24 => 0xfffff0f1f87c27ffff828fc2a13ffffc007e1001ffffdddfdef73
  | 25 => 0xfffffafbfd7eafffffafafd7ebbffffcbcfe5f2bffffe1e3f0f84
  | 26 => 0xfffffffffffffffffff80ffe023fffffbfffdfeffffff9fbfcfe6
  | 27 => 0xfffffa01fd4007ffffc7cfe3f13fffffffffffffffffffe3fff8c
  | 28 => 0xffffff01ffc047ffffe7eff3f9bffffebeff5fabfffff5e3faf84
  | 29 => 0xffffff01ffc047fffff80ffe023fffffbfffdfeffffffffffffff
  | 30 => 0xffffff89ffe247fffff80ffe023fffffd47ff519fffffe67ff99d
  | 31 => 0xfffffff1fffc67ffffff7fffdefffffff37ffcd5ffffff57ffd59
  | 32 => 0xffffffabffeacffffffc4fff123ffffffffffffffffffff7fffdd
  | 33 => 0xfffffffbfffeefffffff8fffe33fffffffffffffffffff9bffe6a
  | 34 => 0x1fffffffbfffee
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0x644e412346460382347657311e46b4e3122476543c234767526234834e3b234635d31234804e2b2347669282348846312346a5931234644a442347f4e2d234764e3d234767229234
  | 4, 0 => 0x73644e31235644e30231f56c614e3123576644f3123564504e31235644a31232157664482d23576644a3a23576685f3119576634b3123576643531235726a4e312357d6447312357671643623581644e311f576642a23195764e3f3c23576644e3f23576674e2b235644e4a4323586764e2d23576645c3119577644e312357f6d4e311c576524e31235645b3123195644e42311f588644a3123576645131235644e4540185764e3e311c584643127235
  | 4, 1 => 0x76724631235766c5d3123584645c3123576644d312355b554e312357664542b23576644e34235764e312310576644e451d576645a312356a644e3123579644e31235767248312357b644e3123576644e32235644e312314576645f312157c64543123583644e2f23576645e312357d645f3123581644e31205764e312315583644e3023586644b3123581644e301f576645445235765f553119576644e3923587764e2b23576624e312357d644e31235
  | 4, 2 => 0x816c4e3123576644e31235816c4e311f576644e2e23583644e4023576645f3119564564e31235766c4e31235645d5b3123576754e2b235764e312c235767231262357c644e2f235764e37312357c644e30235766428231a576714e2b2357664583123576654e3123576554e31235767257312357e644e312357667543123576634e31235
  | 5, 0 => 0x76644e312623676644e31230167c644e312318676644e4b31236007d644e312357876644e3123676644e36312367664604e2b236007664230e0a500764e312308576644e4523186764e312b231c676644e31230f6766e644e312367666644e31236766a644e312360081644e311f57670644e312367672614e3123676644e31230a67664574e312360076644e3f2357f76644e312368176644e3023676644e312317676644e31231c676644e433123676644e4a3123676644e463123676644e31230768376644e2f2367674644e31236
  | 5, 1 => 0x76644e31230360076634e3123576644e47312367664534e3123676644e312312676644e31230d686764e312b23676644e3123216766b644e3123676644e3123056644e4a31231f68381644e312368276644e3123676644e3123066006a644e3123576644e31231b68676644e3123676644e31252368876644e312368464614e3123681644e31231f60083644e2f23576644e31230c600644e3123045766d644e2d23676684e31231967671644e452360076644e3112576724e473123676644e4c3123676645f4e311967664594e31236
  | 5, 2 => 0x8176644e3123676644e31242368176644e311f676644e31231f67a76644e312360076644e312357675644e3123676644e333123676644e3123026766f644e31236766c4e31231f676644e31231660076645f3119583644e312f23676644e312300676644e312309600766c4e3123576644e312311600644e31120457664604e3123676644e31231a676644e31230b6004e31230804500764e311208576645f4e3123676644e49312368576644e312360076714e2b2358376644e452360076554e3123576644a3123196645f5b4e31236
  | 5, 3 => 0x76644e312304676644e3123136
  | 6, 0 => 0x76644e31230468176644e3123676644e31231f60076644e312357664604e3123676645f4e3123676644e473123676644e31231268676644e3123600644e31230450076644e3112500764e312308576644e31230a676644e31231c676644e4a31236
  | 7, 0 => 0x76644e31235
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0x824cd2f46e4ad30f53f89e6a4f6b75e24b40d60b4526b30b4484509a3cd929c5383263a4316ae5d31c5ae9a01a3cfc4e0974e9e9085b2042069d1bf203ed5055
  | 4, 0 => 0x4bfe12644bd498db458b6cf3438c717a4204230a4111b0e340198f4a3f7981a83bd5a9933b4afc1938486b963302a38f32a1b190321775d2312141cd2f66e8982eeb51212ba80cc32b0d14e82ad89cfd29c96b1629a5ee60276a876025242c7823b3a27521b8b0542106d3a41fb99a5f1f0a095f1e8744311e5d73b71e52d9e61a8bfa3d1a2a67f519d02bad199168751804d83b17c4cdf2159e97cd1535dc2b129b49841201ac12120157aa10cd58e0107df440107a9cf30dcbd03f0d7b1f080a6161df0a51163909e92fe309dbafb209604e85089810a40868d41f08465ec108155436052d294a04e6738d04dbaa61045cdfef01967c070195ed240100d5f1
  | 4, 1 => 0xd8ee3021cb5058dbc9410c54b87dea3294deca499474b50a8946c9cf86c594f07bce41a0746ccff36aef5e8c6a704fbb66b6ea9d62cd90ba60ce022d5fc8218f5fb4155f5b2c321b597f4ce456953e30537111c65330063d51b5ad314d753e23
  | 5, 0 => 0x4e8e89564d753e234d00bdba4b109c02466a38fd4653e98843bfa17c43ba2b0c3fc881f13fbdc8323f788d94390affdd38915a473881d43538486b96354d07ed34d24ccf3204498330d1077b2ea72f2f2e113b5a2b0d14e8297be6142820a0302804c820276a236f269d09f12624cde22585ab042531e9d023f9ff8f23be05e92170acf62004baa01f9a01831f62114f1e52d9e61e08803c1a897fa119120c3918b3a7fb1679ec4e14f8c86414bd8eeb144db43410d3f5ce10abdce00df383df0dcbd03f0d738aef0c8af52b0ac6ab640a716f010a511639097836d50710ec6a06fc9ee105d03a3e05327b68048b5e8f02fe6f9f00ce69a000b82d3100422fa7
  | 5, 1 => 0xfdcbb879f349dff2f3240c55f05b6ea4e376e888dbe8a029cb5c366bcb5058dbc4663467b2c454bcade1afe0a2c87168975ddc3e9690a3ad9474b50a89f3ce09886c2e39884c27bc86c594f083fce5d482f5153782179edc77d8198f76a3b53e734a33a3714e6155664c349062c81d18626c4d755fb4155f5dd1f4ca56953e3052f94a2451bb196a
  | 6, 0 => 0xfdcbb879f3240c55dbe8a029cb5058db82179edc664c34904d00bdba466a38fd34d24ccf2820a0302624cde21679ec4e0ac6ab6405d03a3e048b5e8f
  | 7, 0 => 0xcb5058db
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | _, _ => 0
def widthAt : Nat → Nat
  | 3 => 36
  | 4 => 44
  | 5 => 52
  | 6 => 52
  | 7 => 44
  | _ => 0
def NN : Nat → Nat
  | 3 => 16
  | 4 => 88
  | 5 => 98
  | 6 => 15
  | 7 => 1
  | _ => 0
def CN : Nat → Nat
  | _ => 0
def facts : List SliceFact := []
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 137, 8, 64, widthAt, 1, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xf000f000f000f000f000f000f000f0, 4)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xf000f000f000f000f000f000f000f0, 4)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xf000f000f000f000f000f000f000f0, 4)], [(0xcc00cc00cc00cc00cc00cc00cc00cc, 6)]], false⟩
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
private theorem tagChecked_132 : ∀ i, 132 ≤ i → i < 137 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 5 132 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 137 → dat.tagsOK i = true := (range_split (range_split (range_split tagChecked_0 (range_split tagChecked_12 tagChecked_24)) (range_split tagChecked_36 (range_split tagChecked_48 tagChecked_60))) (range_split (range_split tagChecked_72 (range_split tagChecked_84 tagChecked_96)) (range_split tagChecked_108 (range_split tagChecked_120 tagChecked_132))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_12 : ∀ i, 12 ≤ i → i < 16 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 4 12 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 16 → dat.check 3 i = true := (range_split z3_0 z3_12)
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
private theorem z4_84 : ∀ i, 84 ≤ i → i < 88 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 4 84 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 88 → dat.check 4 i = true := (range_split (range_split (range_split z4_0 z4_12) (range_split z4_24 z4_36)) (range_split (range_split z4_48 z4_60) (range_split z4_72 z4_84)))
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 98 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 2 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 98 → dat.check 5 i = true := (range_split (range_split (range_split z5_0 z5_12) (range_split z5_24 z5_36)) (range_split (range_split z5_48 z5_60) (range_split z5_72 (range_split z5_84 z5_96))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_12 : ∀ i, 12 ≤ i → i < 15 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 3 12 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 15 → dat.check 6 i = true := (range_split z6_0 z6_12)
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
def dom : Nat := 0xffffffff00000000ffffffff00000000
def goal : Nat := 0xeaaaeaa800000000eaaaaaa800000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(340282366841710300949110269838224261120, 46, 110)]
theorem lower : Lower dom roots goal 9 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction7.lower)
end Restriction8
namespace Restriction9
def dom : Nat := 0xffffffffffffffff
def goal : Nat := 0xeaaaaaa8eaaa8888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(18446744069414584320, 5, 37)]
theorem lower : Lower dom roots goal 9 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction7.lower)
end Restriction9
namespace Restriction10
def dom : Nat := 0xffffffffffffffff0000000000000000
def goal : Nat := 0xeaaaeaa8eaaa88880000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(340277174703306882224190799899808235520, 65, 81)]
theorem lower : Lower dom roots goal 9 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction5.lower)
end Restriction10
namespace Restriction11
def dom : Nat := 0xf000f000
def goal : Nat := 0xe0008000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (13, 15), (13, 29), (14, 15), (14, 30), (28, 29), (28, 30), (12, 15), (12, 29), (12, 30), (13, 31), (14, 31), (28, 31),
  (12, 31)]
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
def dom : Nat := 0xf000f000f000f000
def goal : Nat := 0xe000a000e0008000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(17294086451893370880, 13, 45)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction11.lower)
end Restriction12
namespace Restriction13
def dom : Nat := 0xf000f000f000f0000000000000000000
def goal : Nat := 0xe000e000e00080000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(319014719062656211854036510961230151680, 77, 93)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction1.lower)
end Restriction13
namespace Restriction14
def dom : Nat := 0xf000f000f000f000f000f000f000f000
def goal : Nat := 0xe000e000e0008000e000a000e0008000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (13, 15), (13, 29), (13, 45), (14, 15), (14, 30), (28, 29), (28, 30), (44, 45), (46, 47), (46, 62), (46, 110), (60, 61),
  (60, 62), (77, 79), (77, 93), (77, 109), (78, 79), (78, 94), (78, 110), (92, 93), (92, 94), (108, 109), (108, 110), (124, 125),
  (124, 126), (12, 15), (12, 29), (12, 30), (12, 45), (12, 47), (12, 61), (12, 62), (12, 79), (12, 93), (12, 94), (12, 109),
  (12, 110), (12, 125), (12, 126), (13, 127), (14, 127), (28, 127), (44, 127), (46, 127), (60, 127), (77, 127), (78, 127), (92, 127),
  (108, 127), (124, 127), (12, 127)]
def dictW : Nat → Nat
  | 0 => 0xf0008000f0008000f0008000f0008000f0000000f0000000f0000000f0000000e000e000e000e000e000e000e000e000c000c000c000c000c000c000c000c000a000a000a000a000a000a000a000a000800080008000800080008000800080005000500050005000500050005000500030003000300030003000300030003000
  | 1 => 0xf000f000f000f0000000000000000000f000f00080008000f000f00080008000f000f00000000000f000f00000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x41000001c00e0000000000003efbfffff8ffc7b6fffff8f8e7
  | 1 => 0x52400033030c0a48000660618034c00003f38f8490000070718
  | 2 => 0xf800007ff80018e0000f00fc031c0001e01f80
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xfff56ed53d35fffe0488048424002a44ab0b280002a54a8c8a6
  | 1 => 0xfffcfdf36f6f7fff9b366969cbfffffffffffffffd5ab573759
  | 2 => 0x1ffffc07ff9003fffcf9f2dfc6ffff8f1e49f84
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0xa8754
  | 4, 0 => 0xa96435a86525a87435
  | 5, 0 => 0xa86305a8643260a86415a864306a865436a864316
  | 6, 0 => 0xa86435
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0x1798c969
  | 4, 0 => 0xf8b940f3871d9a9f3e1461df
  | 5, 0 => 0xb073d33cad993315a13f1c689542505978fb5d612458f41e
  | 6, 0 => 0x378ea104
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xf35c6964b478f7453a09494c378ea104370de47e216cb2bd133a5779
  | 5, 0 => 0xfbe0ca76f2894c7df0c346d4ee8aad12e5c1ac58de25a7b3da01b973d432cc5ad07a9c3170398f336e27ab7f6bd385026727bd1046a253fa3d675c81378ea10433e48346332b03ba3252feb72d66744f293b547d2816a5f02804b89b1efefbb61e55885619e31345178ca4da1546e7e70d504c13061d233d
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x190e
  | 5, 0 => 0x4310f404d042d75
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
def facts : List SliceFact := [(Restriction2.dom, Restriction2.roots, Restriction2.goal, 5), (Restriction12.dom, Restriction12.roots, Restriction12.goal, 5), (Restriction13.dom, Restriction13.roots, Restriction13.goal, 5), (Restriction11.dom, Restriction11.roots, Restriction11.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 11, 4, 128, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction2.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction12.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction13.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction11.lower⟩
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
end Restriction14
namespace Restriction15
def dom : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def goal : Nat := 0xe0a0e0a0e0a08080e0a0a0a0e0a08080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(319019586840962221640188233472310046720, 22, 30)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction14.lower)
end Restriction15
namespace Restriction16
def dom : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def goal : Nat := 0xea00ea00ea008800ea00aa00ea008800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f0, 4)]
theorem lower : Lower dom roots goal 8 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction15.lower
end Restriction16
namespace Restriction17
def dom : Nat := 0xf0f0f0f0
def goal : Nat := 0xe0a08080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(4026593280, 22, 30)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction11.lower)
end Restriction17
namespace Restriction18
def dom : Nat := 0xffffffff
def goal : Nat := 0xeaaa8888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(4042322160, 26, 30)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction17.lower)
end Restriction18
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xeaaaeaa8eaaa8888eaaaaaa8eaaa8888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (1, 3), (1, 17), (2, 3), (5, 7), (5, 21), (5, 37), (6, 7), (9, 11), (9, 25), (9, 41), (10, 11), (13, 15),
  (13, 29), (13, 45), (14, 15), (14, 30), (16, 17), (18, 19), (20, 21), (22, 23), (22, 30), (24, 25), (26, 27), (26, 30),
  (28, 29), (28, 30), (33, 35), (33, 37), (33, 41), (33, 49), (34, 35), (36, 37), (38, 39), (40, 41), (42, 43), (44, 45),
  (46, 47), (46, 62), (46, 110), (48, 49), (50, 51), (52, 53), (54, 55), (54, 62), (56, 57), (58, 59), (58, 62), (60, 61),
  (60, 62), (65, 67), (65, 81), (66, 67), (69, 71), (69, 85), (69, 101), (70, 71), (73, 75), (73, 89), (73, 105), (74, 75),
  (77, 79), (77, 93), (77, 109), (78, 79), (78, 94), (78, 110), (80, 81), (82, 83), (84, 85), (86, 87), (86, 94), (88, 89),
  (90, 91), (90, 94), (92, 93), (92, 94), (97, 99), (97, 101), (97, 105), (97, 113), (98, 99), (100, 101), (102, 103), (102, 110),
  (104, 105), (106, 107), (106, 110), (108, 109), (108, 110), (112, 113), (114, 115), (116, 117), (118, 119), (118, 126), (120, 121), (122, 123),
  (122, 126), (124, 125), (124, 126), (0, 3), (0, 7), (0, 11), (0, 15), (0, 17), (0, 19), (0, 21), (0, 23), (0, 25),
  (0, 27), (0, 29), (0, 30), (0, 35), (0, 37), (0, 39), (0, 41), (0, 43), (0, 45), (0, 47), (0, 49), (0, 51),
  (0, 53), (0, 55), (0, 57), (0, 59), (0, 61), (0, 62), (0, 67), (0, 71), (0, 75), (0, 79), (0, 81), (0, 83),
  (0, 85), (0, 87), (0, 89), (0, 91), (0, 93), (0, 94), (0, 99), (0, 101), (0, 103), (0, 105), (0, 107), (0, 109),
  (0, 110), (0, 113), (0, 115), (0, 117), (0, 119), (0, 121), (0, 123), (0, 125), (0, 126), (1, 127), (2, 127), (5, 127),
  (6, 127), (9, 127), (10, 127), (13, 127), (14, 127), (16, 127), (18, 127), (20, 127), (22, 127), (24, 127), (26, 127), (28, 127),
  (33, 127), (34, 127), (36, 127), (38, 127), (40, 127), (42, 127), (44, 127), (46, 127), (48, 127), (50, 127), (52, 127), (54, 127),
  (56, 127), (58, 127), (60, 127), (65, 127), (66, 127), (69, 127), (70, 127), (73, 127), (74, 127), (77, 127), (78, 127), (80, 127),
  (82, 127), (84, 127), (86, 127), (88, 127), (90, 127), (92, 127), (97, 127), (98, 127), (100, 127), (102, 127), (104, 127), (106, 127),
  (108, 127), (112, 127), (114, 127), (116, 127), (118, 127), (120, 127), (122, 127), (124, 127), (0, 127)]
def dictW : Nat → Nat
  | 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa055505550555055505550555055505550333033303330333033303330333033300ff00ff00ff00ff00ff00ff00ff00ff0000777700007777000077770000777700007777000000000000777700000000
  | 1 => 0x220022002200220022002200220022001f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1515151515151515151515151515151511ff11ff11ff11ff11ff11ff11ff11ff1133113311331133113311331133113311111111111111111111111111111111110011001100110011001100110011000fff0fff0fff0fff0fff0fff0fff0fff
  | 2 => 0x3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f333333333333333333333333333333333300330033003300330033003300330030f030f030f030f030f030f030f030f0303030303030303030303030303030303000300030003000300030003000300022aa22aa22aa22aa22aa22aa22aa22aa22222222222222222222222222222222
  | 3 => 0x5500550055005500550055005500550050f050f050f050f050f050f050f050f0505050505050505050505050505050505000500050005000500050005000500044cc44cc44cc44cc44cc44cc44cc44cc44444444444444444444444444444444440044004400440044004400440044003fff3fff3fff3fff3fff3fff3fff3fff
  | 4 => 0x666666666666666666666666666666665fff5fff5fff5fff5fff5fff5fff5fff5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f00000000000000005f005f005f005f005f005f005f005f005f005f005f005f00000000000000000055ff55ff55ff55ff55ff55ff55ff55ff55555555555555555555555555555555
  | 5 => 0x77ff77ff77ff77ff77ff77ff77ff77ff77777777777777777777777777777777777777777777777700000000000000007777777700000000777777770000000077770000777700007777000077770000770077007700770077007700770077007700770077007700000000000000000070707070707070707070707070707070
  | 6 => 0xa000a000a000a000a000a000a000a000999999999999999999999999999999998f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f888888888888888888888888888888888800880088008800880088008800880080808080808080808080808080808080800080008000800080008000800080007f007f007f007f007f007f007f007f00
  | 7 => 0xafffafffafffafffafffafffafffafffaf0faf0faf0faf0faf0faf0faf0faf0faaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8888aaaa8888aaaa8888aaaa8888aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa00aa00aa00aa00aa00aa00aa00aa00a888a888a888a888a888a888a888a888a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
  | 8 => 0xc0c0c0c0c0c0c0c0c0c08080c0c08080c0c0c0c0c0c0c0c00000000000000000c000c000c000c000c000c000c000c000bfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbabababababababababababababababab3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
  | 9 => 0xcccccccccccccccccccc8888cccc8888cccccccccccccccc8888888888888888cccccccccccccccc0000000000000000cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc000000000000000000c888c888c888c888c888c888c888c888c888c888c888c8880000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
  | 10 => 0xddffddffddffddffddffddffddffddffddddddddddddddddddddddddddddddddddccddccddccddccddccddccddccddccdd55dd55dd55dd55dd55dd55dd55dd55d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0cfffcfffcfffcfffcfffcfffcfffcfffcdddcdddcdddcdddcdddcdddcdddcdddcccccccccccccccccccccccccccccccc
  | 11 => 0xea00ea00ea00ea00ea00ea00ea00ea00e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e00000000000000000e0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a00000000000000000e000e000e000e000e000e000e000e000df00df00df00df00df00df00df00df00
  | 12 => 0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaaaaaaaaaaeaeaeaeaeaeaeaea0000000000000000eaeaeaeaeaea0000eaeaeaeaeaea0000eaeaeaea00000000eaeaeaea00000000eaea0000eaea0000eaea0000eaea0000eac0eac0eac0eac0eac0eac0eac0eac0eaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaa
  | 13 => 0xeeaaeeaa00000000eeaaeeaa00000000eeaa0000eeaa0000eeaa0000eeaa0000ee88ee88ee88ee88ee88ee88ee88ee88ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00ee000000000000000000ecececececececececececececececececccecccecccecccecccecccecccecccec00ec00ec00ec00ec00ec00ec00ec00
  | 14 => 0xeeeeeeee00000000aaaaaaaa00000000eeeeeeee000000000000000000000000eeee8888eeee8888eeee8888eeee8888eeee0000eeee0000eeee0000eeee0000eecceecceecceecceecceecceecceecceecceecceecceecc0000000000000000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa0000000000000000
  | 15 => 0xeeeeeeeeeeeeeeeeeeee8888eeee8888eeeeeeeeeeeeeeeeeeee0000eeee0000eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeee0000000000000000eeeeeeeeeeee8888eeeeeeeeeeee8888eeeeeeeeeeee0000eeeeeeeeeeee0000eeeeeeee88888888eeeeeeee88888888eeeeeeee00000000eeeeeeee00000000
  | 16 => 0xf1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f00000000000000000f0f0f0f000000000f0f0f0f000000000f000f000f000f000f000f000f000f000f000f000f000f0000000000000000000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
  | 17 => 0xfaaa0000faaa0000faaa0000faaa0000faa0faa000000000faa0faa000000000f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f0f8f0f8f0f8f0f8f0f8f0f8f0f8f0f888f888f888f888f888f888f888f888f555f555f555f555f555f555f555f555f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f333f333f333f333f333f333f333f333
  | 18 => 0xff008800ff008800ff008800ff008800feeefeeefeeefeeefeeefeeefeeefeeefcccfcccfcccfcccfcccfcccfcccfcccfafafafafafafafaaaaaaaaaaaaaaaaafaf0faf0faf0faf0faf0faf0faf0faf0faaafaaafaaafaaafaaafaaafaaafaaafaaafaaafaaafaaa0000000000000000faaafaaa00000000faaafaaa00000000
  | 19 => 0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ff88ff88ff88ff88ff88ff88ff88ff88ff80ff80ff80ff80ff80ff80ff80ff80ff11ff11ff11ff11ff11ff11ff11ff11ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00aa00aa00aa00aa00ff00ff00ff00ff000000000000000000ff00ff0000000000ff00ff0000000000
  | 20 => 0xffff0555ffff0555ffff0555ffff0555ffff0000ffff0000ffff0000ffff0000fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0aaa0aaa0aaa0aaa0fff0fff0fff00000fff0fff0fff00000fff0fff000000000fff0fff000000000fff0fff000000000aaa0aaa000000000ffccffccccccccccffccffcccccccccc
  | 21 => 0xffff8888ffff8888ffff8888ffff8888ffff8800ffff8800ffff8800ffff8800ffff8080ffff8080ffff8080ffff8080ffff8000ffff8000ffff8000ffff8000ffff1155ffff1155ffff1155ffff1155ffff1111ffff1111ffff1111ffff1111ffff1100ffff1100ffff1100ffff1100ffff0cccffff0cccffff0cccffff0ccc
  | 22 => 0xffffffff00000000ffffffff00000000ffffffff00000000aaaaaaaa00000000ffffffff000000000000000000000000fffffff0ffff0000fffffff0ffff0000fffffff0ffff0000ffffaaa0ffff0000ffffeeeeffff0000ffffeeeeffff0000ffffececffffececffffececffffececffffccccffffccccffffccccffffcccc
  | 23 => 0xffffffffffff8888ffffffffffff8888ffffffffffff8800ffffffffffff8800ffffffffffff1111ffffffffffff1111ffffffffffff0000ffffffffffff0000ffffffff88888888ffffffff88888888ffffffff88008800ffffffff88008800ffffffff80808080ffffffff80808080ffffffff11111111ffffffff11111111
  | 24 => 0xffffffffffffffffaaaaaaaaaaaaaaaaffffffffffffffffaa00aa00aa00aa00ffffffffffffffffa0a0a0a0a0a0a0a0ffffffffffffffff8888888888888888ffffffffffffffff8800880088008800ffffffffffffffff3300330033003300ffffffffffffffff1111111111111111ffffffffffffffff0000000000000000
  | 25 => 0xffffffffffffffffffff8888ffff8888ffffffffffffffffffff8800ffff8800ffffffffffffffffffff1111ffff1111ffffffffffffffffffff0000ffff0000ffffffffffffffffeeee0000eeee0000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x952a5454a8a9515fffffffffffffc2509784a03bb09415e1281ddc78f1e1e3c3c787fffffffffffffe0f83fc1f003f83e07f07c01fe03f80ff01fe03fffffffffffffff003ffe007fffc00fff801fffe01fc00000ff00000000000000000001fff0000000007ffc000000
  | 1 => 0xb366cccd999b333fffffffffffffce338f9c6078738c33e7183c3952a5454a8a9515000000000000006d1b40da02221b41503681110000801500020054000000000000000001e0000eec0000780007777ef9f953f3e7e55fffffffffffff9fe7f03fc08887f87c0ff0444
  | 2 => 0xd5ab5416aaad505ffffffffffffff25c97e4a003bc9455f92801dead4aa015552a807fffffffffffff92e48325000064a2a0c9400014285000a0a140000000000000000c8320190000032014064000017efdf9fbf3f7e7ffffffffffffff9fe7ff3fc0ffe7f87fcff07ff
  | 3 => 0x140000005000000000000000000000003b80000000001dc07bf7ee67dddfb99fffffffffffffff3fcffe703c3fce3bff9c1e1fdfb7722eeeddc8bffffffffffffff9fe61f381013e71d87ce0809bf7ef87df5fbe1ffffffffffffffe7f9ffcfc00ff9f8bff3f007f
  | 4 => 0x4489111222244440000000000000304c106083838c10441821c1c20408081010202000000000000001806003001c00600200c00e000000805500020154000000000000000001e000eeec000078007776000402a800100aa000000000000000000f000777600003c003bbb
  | 5 => 0xf7efdddfbbbf777ffffffffffffffe7f9ffce3fbff9c77ff39fdfead5aaab5556aaaffffffffffffff92e4bf251ddde4a2afc94eeed4285050a0a141400000000000000c83201900ee0320140640770099326264c4c989800000000000006398e0c7070f18e09831c3878
  | 6 => 0x2a54aaa95552aaa00000000000000da3681b5c44436baa06d6222152a5554aaa9555000000000000006d1b40dae2221b5d5036b111081020a0414082800000000000000300c006071000c0e801818801fffffbfff7ffefffffffffffffffffffffffc7fffff8fffff3fff
  | 7 => 0x70e1c28387870a000000000000003e0f807c1c400f83f01f06200264c99193332646000000000000018e63831ce03c639e60c7301e13264c88999932200000000000000c731c18e701031cf306398080810204040c081000000000000000601800c03800180780300c000
  | 8 => 0x70e1c2c387870b000000000000003e0f807c1c780f83f01f063c03870e160000000000000000000001f07c03e0e3c00000000000003fffffaffffffebfffffffffffffffffffffff11ffffffffff88fffffbfd57ffeff55ffffffffffffffffff0fff8889ffffc3ffc444
  | 9 => 0x2a56abfd555aaff00000000000000da36f9b5ffff36babe6d7fffffffff7ffffffdfffffffffffffffffffffffe3fffffffffff1ffffffffbbfffffeefffffffffffffffffffffff1f1fffffffff8f8efffffdd8000000000000000000007ffffffff8f8e000000000000
  | 10 => 0x7f01fc03f807f0000000000000003ff0007fe0000ffc001ff80003870e1e1c3c387800000000000001f07c03e0ffc07c1f80f83fe01c3870f0000000000000000000000f83e01f07fe0000000000000099326664ccc999800000000000006398e0c73f0f18e79831cf878
  | 11 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffff000000000000000000000ffffffffffffc000000000000fffc0007fff000000000000000007fffff0000001fffffc000000
  | 12 => 0xe1c387870f0e1e000000000000007c1f00f83ff01f07e03e0ff80
  | 13 => 0x100000004000000000000000000000003800000000001c006ad4aa015552a807fffffffffffff92e48325000064a2a0c940002cd9b3336666cccffffffffffffff38ce3e7181e1ce30cf9c60f0e00000000000000000000000000000000000000000000000000000
  | 14 => 0x150000005400000000000000000000003bb8000000001ddc000000a0000002800000000000000000000001dc0000000000ee000000040000001000000000000000000000000e00000000000700000000220000008800000000000000000000007070000000003838
  | 15 => 0xbf7efdfdf9fbf7ffffffffffffffcff3ff9fe3fff3fc3fe7f9fffd9b366e6cccd9b9fffffffffffffe719c7ce31fc39c619f38cfe1c000805500020154000000000000000001e000eeec00007800777600000000000000000000000000000000000000000000000000000
  | 16 => 0xd5ab5556aaad555ffffffffffffff25c97e4a3bbbc9455f929ddda24588ab111622a800000000000018260bf041ddde0822fc10eeef56ad555aaab5557fffffffffffffc9725f928eeef25157e4a77768912222444488880000000000000609820c107071820883043838
  | 17 => 0x810222040008000000000000000018060031c0400600000c0000040811100000000000000000000000c030018e02000000000000000000080010002000000000000000000000007000000e000018001efdfbbbf777eeefffffffffffffffcff3ff9c7f7ff38effe73fbf
  | 18 => 0x20408280000000000000000000000c0300181c4000000000000000000010002000400000000000000000000000e000001c0000300000000080000000000000000000000000000007000000000000000010204440888111000000000000000300c006380800c710018c040
  | 19 => 0x2a54aaa95002a0000000000000000da3681b5c4443680006d0000152a55540000000000000000000006d1b40dae2220000000000000a952aaa000000000000000000000368da06d71110000000000000408105020a0414000000000000001806003038800607400c0c400
  | 20 => 0x4c9932226664c88000000000000031cc70639c040c73cc18e60205fbf7f7efefdfdffffffffffffffe7f9ffcffe3ff9ffdff3ff1ffefdf3faa7f7cfeabfffffffffffff3fcfe07ff1110ffef81ff888854a95552aaa555400000000000001b46d036b88886d7540dac444
  | 21 => 0xfffffebffffffafffffffffffffffffffffffc47fffffffffe23ffffeff55fffbfd57fffffffffffffffffc3ffe2227ffff0fff1111ebd7aaaf5f5eaa80000000000000febfa1fd71113fafe87f58889fffbfd57ffeff55ffffffffffffffffff0fff8889ffffc3ffc444
  | 22 => 0x31004000c40000000000000000000001f838003800007c1c0000018800000000000000000000000000000fc1c000000000000000000c0010003000000000000000000000007e00000e00001f000e1c385870f0e16000000000000007c1f00f838f01f07e03e0c780
  | 23 => 0x34004000d00000000000000000000001fb80003800007dc0040811982220466000000000000000c030018fc3c031c40063e1e020408cc1110233000000000000000601800c7e1e018e20031f0f010204660000000000000000000000300c0063f0f0000000000000
  | 24 => 0x812000044480000000000000000018067800000006389e000000040010002000400000000000000000c0000180000030000060000020408d81110236000000000000000601800c7ef0018e20031f780000406a808101aa000000000000000000f003f77600703c00fbbb
  | 25 => 0x812237444488dd0000000000000018067831fbfb06389e0c7dfd840911ba000402a800000000000000c033c18fdfd80000f000eeec20488dd00000000000000000000006019e0c7efec00000000000010244000889100000000000000000300cf06000000c713c180000
  | 26 => 0x204083c0000000000000000000000c0300181ff80000000000000152a55dcaaa9577000000000000006d1b40dafe3e1b5d5036bf1f0a952aea5554aba80000000000000368da06d7f110daea81b5f888408107020a041c00000000000000180600303f800607400c0fc00
  | 27 => 0x20420001050800000000000000000c03078000000303a1e00000010004000800100000000000000000600000c00000180000300000081020f0414083c00000000000000300c00607fe00c0e80181ff00408107820a041e00000000000000180600303ff00607400c0ff80
  | 28 => 0x2a54abe95552afa00000000000000da3681b5ffc436baa06d7fe2152a55f40000000000000000000006d1b40daffe20000000000000810a0f5414283d40000000000000300c1e607feecc0e87981ff76408507a80000000000000000000018060f303ff76000000000000
  | 29 => 0x2a560000000800000000000000000da36f800000000001e000000152b00000000000000000000000006d1b7c0000000000000000000a802a005400a80000000000000003680006d00000da0001b4000054015002a00540000000000000001b400036800006d0000da0000
  | 30 => 0x2a56a801555aa0000000000000000da36f9b4000036babe6d0000152b5400aaad500000000000000006d1b7cda00001b5d5f3680000a958000555600000000000000000368dbe0000000daeaf800000054ac0002aab000000000000000001b46df00000006d757c000000
  | 31 => 0x2a56abfd5002a0000000000000000da36f9b5ffff3680006d0000152b55fea801500000000000000006d1b7cdaffff9b40003680000a95aaff000201540000000000000368dbe6d7fffc00007800777654ad57f8000000000000000000001b46df36bfffe000000000000
  | 32 => 0x4c9800026660000000000000000031cc700000000c73cc00000002040818103020600000000000000180600300fc00601e00c03e00102040c0000000000000000000000c03001807e00000000000000054ad57faaab55fe00000000000001b46df36bfffe6d757cdaffff
  | 33 => 0xddb97732eee5dccffffffffffffff3dcf067bf878cf7dc19efc3c264c99993332666000000000000018e63831cfc3c639e60c73e1e13264ccc000001100000000000000c731c18e7e1e000000000707099326660000000000000000000006398e0c73f0f0000000000000
  | 34 => 0x4081030206040c00000000000000300c00601f800c03c01807c007ffeffd5fffbff57fffffffffffffffffc3fffe227ffff0ffff11172e5cdcb9b973700000000000000cf33c19e7efe33cf70679f7f1ab56aead5d5ababfffffffffffffe4b92fc97f77792fabf25fbbb
  | 35 => 0x40010002000400000000000000003000006000000c0000180000020400001030000000000000000001806000000000601e0000000013264ccc999933300000000000000c731c18e7e1e31cf30639f0f099326664ccc999800000000000006398e0c73f0f18e79831cf878
  | 36 => 0x4c9933726664cdc000000000000031cc70639fbf8c73cc18e7dfc204181ab030606a8000000000000180603f00fddde01e0fc03eeed020c0d5000000000000000000000c0301f807eeec000000000000810400040c10000000000000000060180f000000180783c000000
  | 37 => 0x7001c003800700000000000000003e00007c00000f80001f00000356bd5ffabaf57f80000000000001ed7b7fdafffffb5f5ff6bfffdab56aead5d5aba80000000000000f6bda1ed7f113dafa87b5f888993666e800100aa00000000000006398efc73f7f600003c003bbb
  | 38 => 0x70e1c3c387870f000000000000003e0f807c1ff80f83f01f07fc03870e1e0000002800000000000001f07c03e0ffc0000000000ee01c3870f0000000000000000000000f83e01f07fe00000000000000e1c000070f0000000000000000007c1f000000001f07e00000000
  | 39 => 0x70e1c3d387870f400000000000003e0f807c1ffb8f83f01f07fdc3870e1e1c3c387800000000000001f07c03e0ffc07c1f80f83fe01c3870f0e1e1c3c00000000000000f83e01f07fe03e0fc07c1ff01ebd3af875f4ebe1ffffffffffffffcbf20f97ff01f2fe83e5ff80
  | 40 => 0x7cf9f003e7e7c0000000000000003fcff07f80000ff3fc1fe00003e7c0001f3f000000000000000001fe7f800000007f9fe00000001f3e0000000000000000000000000ff3fc00000000000000000000f5e95557afa555400000000000007f5fd036b8889fd7f40dac444
  | 41 => 0xff7dfcabf9f7f2affffffffffffffff3f87fe0444ffc3e1ff82223f80fe01fc03f8000000000000001ff8003ff00007fe000ffc0001f3e7cfcf9f9f3f00000000000000ff3fc1fe7ffe3fcff07f9fff0f9f3e7e000000a800000000000007f9fe0ff3fff0000000003bb8
  | 42 => 0xffbdfc2bfaf7f0affffffffffffffffcf87fe0044ffc5e1ff80227fd4fe01fd53f807fffffffffffffffe483ff00007fe2a0ffc0001fe87f00fea1fc000000000000000fff201ff80003ff1407fe0000feabf957f2afe5400000000000007fe6d0ffc0889ff8543ff0444
  | 43 => 0x7f01fc03f807f0000000000000003ff0007fe0000ffc001ff80003f80fe01fc03f8000000000000001ff8003ff00007fe000ffc0001fc07f00fe01fc000000000000000ffc001ff80003ff0007fe0000fe03f807f00fe0000000000000007fe000ffc0001ff8003ff0000
  | 44 => 0x7ff9fc03f807f0000000000000003ffff07fe0000ffc001ff80003fabfe01feaff8000000000000001ff9b7fff00007ffd5fffc0001fd57feeff55ffb80000000000000ffcda1ffff1f3ffea87fff8f8feabfd57faaff5400000000000007fe6d0fff8889fff543ffc444
  | 45 => 0x7ffe0003fff800000000000000003fffff8000000fffffe0000003fff0000000400000000000000001fffffc00000000000f0000001fff8000000000000000000000000fffffe0000000000000000000fff3f807ffcfe0000000000000007fffe0ffc0001ffff83ff0000
  | 46 => 0x7ffe0003fff800000000000000003fffff8000000fffffe0000003fff0001fffc00000000000000001fffffc0000007fffff0000001fff8000fffe00000000000000000fffffe0000003fffff8000001fffea807fffaa01fffffffffffffffffffc940001ffffff250000
  | 47 => 0x7ffffc03fffff0000000000000003fffffffe0000ffffffff80003ffffe01fffff8000000000000001ffffffff00007fffffffc0003fffff00fffffc03fffffffffffffffffffff80003fffffffe0000fffff807ffffe0000000000000007fffffffc0001ffffffff0000
  | 48 => 0x7ffffffc000000000000000000003ffffffffffff0000000000003fffffff414282800000000000001ffffffffffffe40280c80ee03fffffffaaa95403ffffffffffffffffffffffffff2515064a0000fffffff8000000000000000000007fffffffffffe000000000000
  | 49 => 0x7ffffffc000805500000000000003ffffffffffff00001e001dddbffffffe000002800000000000001ffffffffffff800000000ee01fffffff000001100000000000000ffffffffffffc000000007070fffffff8000000000000000000007fffffffffffe000000000000
  | 50 => 0x7ffffffff807f0000000000000003ffffffffffffffc001ff80007ffffffffd53f807fffffffffffffffffffffffffffe2a0ffc0001ffffffffe01fc000000000000000fffffffffffffff0007fe0000fffffffaa00540000000000000007fffffffffffe6d0000da0000
  | 51 => 0xfffffffff00fe0000000000000007ffffffffffffff8003ff0000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x15142a02a285402509704a033209415c12819900000000000000007870f30f0e1e60781ec0f003f81e07b03c01fc000000000000000035000002a000003b4c004888000953000444000000000000000001a8000015000001da60024440004a98002220
  | 1 => 0x333266a6664cd46318e8c6078718c33a3183c380000000000000015152a72a2a54e2509444a02668941511281334000000000000000fcf9fb9f9f3f71bc6fe3781ffc6f0ff8de0ffe00000000000000000000000000000000000000000000000000000
  | 2 => 0x5040a00a081400501500a0032014054028019000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e7cfdcfcf9fb8de37f1bc0ffe3787fc6f07ff
  | 3 => 0x5050a00a0a14012048224033004805089019800000000000000001999335333266a318c746303c38c619d18c1e1c000000000000000000000000000000000000000000000000000000000000000000001e1c3cc3c387981e07b03c00fe0781ec0f007f
  | 4 => 0x4444880888910104411208303041044482181800000000000000020204004040800802001001800200200400c0000000000000000017d7af9afaf5f34bd2fe978cdfd2f17fa5e66fe000000000000000aaa95415552a824a92e4946664928ab9253332
  | 5 => 0x7776eeaeeeddd56759face37b759c77eb39bdb8000000000000002aaa5505554aa092a4b925199924a2ae494ccc80000000000000014142802828500481208900cc01201422406600000000000000000989930931326121886243060f08609890c3078
  | 6 => 0x8a8b147141628e9aa68d35804da6b0a34d40268000000000000004040800800100148520290c000521800a4200000000000000000020204004000800a42901486000290c005210000000000000000000fefdfddfdfbfbadeb7f5bc6ffeb78ffd6f37ff
  | 7 => 0x8081001000200290a405218000a4300148400000000000000000046468c28c0d1854e538a9cc03c539862a7201e00000000000000020204004000800a42901486000290c0052100000000000000000010102002000400521480a430001486002908000
  | 8 => 0xb0b16096062c12f0bc25e18780bc33097843c00000000000000005858b040000001785e12f0c3c000100000000000000000000000023e3c79c7878f3a7e9f74fe01fe9fc3dd3f00fe0000000000000010102002000400521480a430001486002908000
  | 9 => 0xd5d5aa1aaab543b5ed776bb332ed755ddad9990000000000000005fdfbf7bf3f7ef7fdffeffc3ffdff9ffbfe1ffc000000000000002cecd9ad999b35bcef3b79e1e1ef3ccede70f0e0000000000000016766cd40000005e779dbcf0f0e004000000000
  | 10 => 0xd501aa1aa03543b500476a9112ed5011dac8890000000000000006868d00d051a01d87613b0d980761a84ec2cc000000000000000034346800000000ec3b09d86cc00008000000000000000000000001898b103111620729ca2e536061ca688b94b030
  | 11 => 0xdfdfbe7bebf7cfbfefff7fb37feff5ffdfd9bf8000000000000006aead50d555aa1daf6bbb5d99976baaeed6ccc80000000000000035756a80000000ed7b5ddaeccc8008000000000000000000000001aba800355500076bdae0024441daeab8002220
  | 12 => 0xfffffffffffffff20204184140830401000804c80100a002026407ffffffffffffff840408a08881140401000824240104400212123ffffffffffffffc00000400400080000000012000002000009000000000000000001e1e3c13c1c7827e1f84fc36f01f86e13f0b780
  | 13 => 0xfffffffffffffff40408108181021004002007800400c00803c007ffffffffffffff95152af2aaa55e2509444a26668945511293337ffffffffffffffcece9df9ddd3bf1ac6ba3593f3c6b2ee8d69f9fffffffffffffffe5454abcaaa957894251128999a2515444a4ccd
  | 14 => 0xfffffffffffffff7c7cf9cf9f9f396c5b32d87ff85b0fccb63ffc7ffffffffffffffb83870c70f0e18b02c11603fc02c0784581fe03ffffffffffffffda9ab57b5756af5294a2a51f3354a3a8a94f99bffffffffffffffe9899329333265218862430f0f08619890c7878
  | 15 => 0xfffffffffffffff7f7effefffdffd6f5bfade7fff5bcffeb7bffffffffffffffffffb9b973d73f2e7ab1ac75633fc3ac679d58dfe1fffffffffffffffdfdfbffbfff7ff5bd6feb79fffd6f3ffadeffffffffffffffffffefe55ffdfeabffade2595bcbbbeb795656f5ddf
  | 16 => 0xfffffffffffffff7f7effefffdffd6f5bfade7fff5bcffeb7bffffffffffffffffffbfbf7ff7ffeffeb7adfd6f3fffade7ff5bdffffffffffffffffffd7572ed2eee5da4b52dc969ede92d37725af6f5ffffffffffffffe9899329333265218862430f0f08619890c7878
  | 17 => 0xfffffffffffffff8889115111222a98a60531c848a638814c64247ffffffffffffffc44488a00000014c530298e4240010000000003ffffffffffffffe0204044040808a42901487200290e005219001ffffffffffffffefefdffdfffbffadeb7f5bcfffeb79ffd6f7fff
  | 18 => 0xfffffffffffffffa0a14180000002d0b405a1cc800020000000007ffffffffffffffd555aafaaab55f6d5b46dae666db5d51b6b3337ffffffffffffffeaaad578000000b6ada36d73334008000000001fffffffffffffff111222a2224455314c0a6390914c710298c848
  | 19 => 0xfffffffffffffffaaab55f5556abedab68db5cccdb6baa36d6666fffffffffffffffd555aaf2aaa55f6d5b46dae6668955511293337ffffffffffffffeaaad578000000b6ada36d73334008000000001fffffffffffffff41428328285065a1680b439901687402d0cc80
  | 20 => 0xfffffffffffffff8889115111222a98a60531c848a638814c64247ffffffffffffffdfdfbffbfbf7ff7fdffeffe7ffdffdffbff3fffffffffffffffffeaaad57d555aafb6ada36d73336daea8db5999bfffffffffffffff5556abeaaad57db56d1b6b999b6d7546dacccd
  | 21 => 0xfffffffffffffffafaf5ff5f5ebfedfb7ddbfccffb7faf76fe67ffffffffffffffffd555aafaaab55f6d5b46dae666db5d51b6b3337ffffffffffffffeaaad57d555aafb6ada36d73336daea8db5999bfffffffffffffff41428328285065a1680b439901687402d0cc80
  | 22 => 0xfffffffffffffffcccd995999b32b9ce71739f878e73cc5ce7c3c7ffffffffffffffe666cca0000001ce738b9cfc3c0010000000003fffffffffffffff0306046060c08e43901c87e00390f00721f001fffffffffffffff6162c32c2c5865e1784bc39f01787612f0cf80
  | 23 => 0xffffffffffffffff0f1e19e1e3c33f0fc27e1ff80fc3f09f87fc07fffffffffffffff777eefeeefddfef7bcfdefe7efbdf73f7bf3f7fffffffffffffff3336656666ccae739c5ce7e1e39cf31739f0f1fffffffffffffff999b328000000739ce2e73f0f0004000000000
  | 24 => 0xffffffffffffffffffe001fffc003fffff8012220fffffe0011107ffffffffffffffff80ff0ff01fe1ff8023ff48897fe808ffe444bfffffffffffffffe3e7c77c7cf8efe3f89fc7ff23f8fe27f1ff91fffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 25 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffefffffffffffffffadf7ff5bdfffffffffffffffffffffffff8000000ffffffffffffc008000000001ffffffffffffffffffffc3fffff87ffffffff6665ffffffffb332
  | 26 => 0xffffffffffffffff0f1e180000003f0fc27e1ff800020000000007fffffffffffffff777eefeeefddfef7bcfdefe7efbdf73f7bf3f7fffffffffffffffabaf57f575eaff6bda3ed7f337dafa8fb5f99bfffffffffffffffc1c38338387067a1e80f43f901e87c03d0fc80
  | 27 => 0xffffffffffffffffffe001fffc003fffff8012220fffffe0011107ffffffffffffffff80ff0ff01fe1ff8023ff48897fe808ffe444bfffffffffffffffebefd7fd7dfaffebfabfd7ff37fafeaff5ff9bfffffffffffffffe1e3c33c3c7867e1f84fc3ff01f87e13f0ff80
  | 28 => 0xffffffffffffffffafbf5ff5f7ebffafeaff5ffcdfebfabfd7fe6ffffffffffffffffd7dfaf0000001fd7f57faffe68010000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000007fffffffffffe004000000000
  | 29 => 0xffffffffffffffffffe000fffc003fffff80122205beffe0011107ffffffffffffffffff0000000001fffffc0091100010000000003ffffffffffffffffcafffffd5fffffc4b3ffb777fff6acfffbbbfffffffffffffffffe03fc3fc07f87fe008ffd2225ffa023ff9112
  | 30 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0fffffe1ffffffffd9997fffffffecccbffffffffffffffffff957ffff2affffffe255bbb7fffff894dddbffffffffffffffffffc003fff8007fffff0024441fffffc002220
  | 31 => 0xffffffffffffffffffffffff57ffffffffffffffffffab3ffeeefffffffffffffffffffffffff01fe1fffffffffffffff808ffe444bfffffffffffffffffffffbfff7ffffffffffffffd6fbffadefffffffffffffffffffffffffc0000007fffffffffffe004000000000
  | 32 => 0xfffffffffffffffcccc00199980039ce710012020e73cc40010107ffffffffffffffe060c08c0c1811c8720390fc00721e00e43e003fffffffffffffff0306040000000e43901c87e000008000000001fffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 33 => 0xfffffffffffffffcccd995999b32b9ce71739f878e73cc5ce7c3c7ffffffffffffffe666ccacccd995ce738b9cfc3c739e62e73e1e3fffffffffffffff33366526664cae739c5ce7e1e10cb31218f0f1fffffffffffffff999b328000000739ce2e73f0f0004000000000
  | 34 => 0xfffffffffffffffeaebd5fd5d7abfdaf68fb5fccdf6bea3ed7e66fffffffffffffffe060c08c0c1811c8720390fc00721e00e43e003fffffffffffffff7376e56e6edcaef3bcdde7ede3bcf73779f6f1fffffffffffffffabab5635756ac76bdaeed7f665dafabbb5fb32
  | 35 => 0xfffffffffffffffff01fe1fe03fc3ff0047fe9112ffd011ffc8897fffffffffffffffe7e000fcfc001fe7f980091107f9fe60008883fffffffffffffffbbbf77f777eeff7bde7ef7f3f7defb9fbdf9fbfffffffffffffffd9dbb3bb3b7677b9ee2f73f9f1ee7d8bdcfcf8
  | 36 => 0xffffffffffffffffcfdf9df9fbf3bfcff37f9fff8ff3fcdfe7ffc7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000ffffffffffffc008000000001ffffffffffffffffffc003fff8007fffff0024441fffffc002220
  | 37 => 0xffffffffffffffff021e19e143c33f01007e0dd80fc1a01f86ec07ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffabaf57f575eaff6bda3ed7f337dafa8fb5f99bfffffffffffffffffffffdfffbffffffffffffffeb7dffd6f7fff
  | 38 => 0xffffffffffffffff0f1e19e1e3c33f0fc27e1ff80fc3f09f87fc07fffffffffffffff878f0c70f0e19f87e13f0ffc02c1784581fe03fffffffffffffffc3c7860000000fc3f09f87fe00008000000001fffffffffffffffe1e0003c3c0007e1f840024401f87e10002200
  | 39 => 0xffffffffffffffffcfdf9df9fbf3bfcff37f9fff8ff3fcdfe7ffc7fffffffffffffffd7dfaffafbf5ffd7f57faffe6ff5fd5febff37fffffffffffffffe3e7c77c7cf8efe3f89fc7ff23f8fe27f1ff91fffffffffffffffe1e3c33c3c7867e1f84fc3ff01f87e13f0ff80
  | 40 => 0xffffffffffffffffcfdf81f9fbf03fcff37f9b330ff3fcdfe59987fffffffffffffffe7e000fcfc001fe7f980091107f9fe60008883ffffffffffffffff3f0003e7e000ff3fcc00488816cbf30004441ffffffffffffffff5f6abfebed57ff5fd5b6bdd9bfd7f56daeecd
  | 41 => 0xfffffffffffffffff01fe1fe03fc3ff0047fe9112ffd011ffc8897ffffffffffffffff80ff0ff01fe1ff8023ff48897fe808ffe444bffffffffffffffff3f7e77e7efceff3fcdfe7ffe3fcff37f9fff1ffffffffffffffff9fbf39f3f3e77f9fe6ff3fff0b65f996c7ff8
  | 42 => 0xfffffffffffffffff01fe1fe03fc3ff0047fe9112ffd011ffc8897ffffffffffffffff80ff0ff01fe1ff8023ff48897fe808ffe444bffffffffffffffffc07f87f80ff0ffc011ffa444bff4047ff2225ffffffffffffffffe57fdffcaffbffe259ffd2bbfffa567ff95df
  | 43 => 0xfffffffffffffffff2bfffff57fffff12cffedddfffdab3ffeeeffffffffffffffffff90ffcffa1ff9ff8823ff6ec97fed08fff764bffffffffffffffffc27fd7fc4ffaffc091ffb656bff6247ffb2b5ffffffffffffffffe03fe3fe07fc7fe008ffdb225ffb023ffd912
  | 44 => 0xffffffffffffffffffdfe1fffbfc3ffff77ffb332ffffddffd9997ffffffffffffffffffff0fffffe1ffffffffd9997fffffffecccbfffffffffffffffffbffffff7ffffffdf7ffff7fffffbdffffbfffffffffffffffffff57ffffeaffffff6d9fffbbbffff567ffdddf
  | 45 => 0xffffffffffffffffffe001fffc003fffff8012220fffffe0011107ffffffffffffffffff0007ffe001fffffc0091102df7ff0008883ffffffffffffffffff8000000000fffffe0048880008000000001ffffffffffffffffffbfc3fff7f87fffeefff6665ffffbbffb332
  | 46 => 0xffffffffffffffffffe55ffffcabffffff8956eedfffffe253776fffffffffffffffffff20cfffe419fffffc40b7507fffff101ba83ffffffffffffffffff8457fff08afffffe045a9a3fffff810d4d1ffffffffffffffffffc003fff8007fffff0024441fffffc002220
  | 47 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcffffff9ffffffffffd97fffffffffecbffffffffffffffffffff87fffff0ffffffffecccbffffffff6665ffffffffffffffffffffc3fffff87ffffffff6665ffffffffb332
  | 48 => 0xfffffffffffffffffffffe4140833ffffffffffff102a002026407fffffffffffffffffffff5050a01ffffffffffffa41284480cc03fffffffffffffffffffff8000000ffffffffffffc008000000001fffffffffffffffffffffc0000007fffffffffffe004000000000
  | 49 => 0xfffffffffffffffffffffefffdfffffffffffffff5beffeb7bfffffffffffffffffffffffff70f0e19ffffffffffffac1784581fe03fffffffffffffffffffffa6664caffffffffffffd0cb31218f0f1fffffffffffffffffffffcaaa957ffffffffffffe2555444a4ccd
  | 50 => 0xffffffffffffffffffffffff43ff3fffffffffffffffa11ffeec97fffffffffffffffffffffff01fe1fffffffffffffff808ffe444bfffffffffffffffffffffff80ff0fffffffffffffffc047ff2225fffffffffffffffffffffffc07f87ffffffffffffffe023ff9112
  | 51 => 0x1fffffffffffffffffffffffeafffffffffffffffffff567ffdddf
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0xb34a3d3
  | 3, 0 => 0xc0afa2604a6a14a3d4c9b44a3d4
  | 4, 0 => 0xa6a24a493d5c0a6a34a3d5c0b78f4a3b5c9a6a24a3d5c0a6a2603459b867774345c08f8e503d5c0a68e4a3d5a6a2814a3d5c0b7afa5605c0b7af93715c0a28f4a3d5c0afa2453d5a6a2914a3d5b6a6a54a3d5c7a6a24a3d5b5a6a24a3d5b6af866c3d5a6a24d4a3d5b7a6a44a3d5
  | 5, 0 => 0xb7a69b5b4e3d6c09b867875346c0b7af9f483d6b7af9a864c3d6c7b7af866c3d6b7a69b7d5d346c0a69e867a346c9b7af9b5d3d6c09b8d7874346b7a6a54d4a3d6c0a6867a6c346a69b785d4e3d6b6af9b864c3d6c0bcaf866c3d69b86787674346c0b7af8d6c3d6c0b7af86713a6c0a69b8664346c09b867a74346b7b5af866c3d69b867c7874346c0b79b755d3d6ccb7af9b5d3d69b8678744d346b7af867c6c3d6b6af9e86503d6b7af9e864f3d6b7a69a864a3d6b7af9b845d3d6b7a69a5b503d6b7af866c4d3d6a686776c503d6
  | 5, 1 => 0xb7a69b8567346c08678746c346b6a6866c3d346c0bba69b5e3d6b6ad9b86503d6b6a69e8d503d6b79b867c753d6c0bbaf866c3d6c0a686786c3c6c0bba69e5d3d6c0af9b867b3d6c7b7a6a54a3d6b6aa9b86503d6b7a69a9250386c0b7af9b86606b6a68671503a6c4b7af9b5d3d6b6af9b86803d6c0af86786c3d6b7af9b5d5c3d6c0bca6a54a3d6b6a69b9250386c0b7af9b5d3d6c0a698834a3d6c0b7a6a05b3d6c09b867974346b7b5a6a54a3d6c0b7af9e8d806c79b867874346b7af9b86473d6b7a66c5d4e3d6b6a69b8d80346
  | 5, 2 => 0xc0b7a66c5d3c6c0b7af9b5e3d6c0b29b8674346c9b7a6a54a3d6c0b7a6a560346c0b7af6c5d3d6c0b7a69371346c0a5908f503d6b6a686734c3d6c99b867874346c0a6a5904a3d6b6a686503d2a6b6a6865f503d6b7a6a5814a3d6b7a69b665d346c89b867874346b7af86846c3d6b7a69b945d346b6a69b8667346c09b8678753d6b6a686503d236c0b7a58f4a3d6c0b7afa5453d6b7a686714e3a6c0bfaf866c3d6a69b867e78346c0b7af865f3d6c09b866f6e3469b99867874346c0b7af9b8d716b6a686806c346b7a6a5914a3d6
  | 5, 3 => 0xb6a66c5d503d6c0af9b867b346b6a69b864a3d6b6af9b8680346b7a6a54a493d6a69b868077346c0b7746c5d346b7af9b867f3d6c49b867874346
  | 6, 0 => 0xc0bfaf9b8d503d7c4b7a69e8680347b7af9b86804d3d7a686786c6b503d7b7ad9b8650463d7c0b7a69b805e347c0bbaf9b86483d7c0b7746c5d503d7c3b7ae9b86503d7b7a69b91864a3d7c0b7af86806c347b7a686806c6b347c0b7a69e805d347c6b7a686734c3d7b7a69b92504d387c6b7ae9b86503d7c0a686635f503d7b7a69b8d807c347c0b7af9b5d503d7b7a69b868471347c0b2a6866c503d7c4b7a686806c347c0b7a68660503a7c0bbaf9b8680347c9b7a69b8667347c0a6786c5d503d7b7a6929186503a7c0b7af9b8d4c3d7b7a686503d24237b7a69b99503d287c0b7b1a69b483d7c9b7a69b503d1e7
  | 6, 1 => 0xc4a69b86503d2c7c0b79b8f864a3d7c0bca69b9250387b7a69b675046387c0b79b6e5b503d7b7b5af9b86803d7b7af9b9986483d7c0b7af9b86453d7b7ad9b86504d3d7b7aa9b867c503d7c2b7a69b89503d7c0b7928f86503a7b7a69e8d504d3d7c0b7a69b675d347b7af9b998680347b7b5a69b9250387c0bca69b8d80347c0b79b866762347a69b99785d503d7b7af9b86807c3d7b7aa9b86504d3d7b7a68684734c3d7b7ae9b8684503d7c0b7a66c5b503d7c0b7a692864a3a7c7b7af9b864c3d7b7af9b864c4b3d7b7a69b99805d347b7a68671504d3a7c0b7a6866d3d347b7b5a69b8d80347c0b7af9e8680347
  | 6, 2 => 0xc0bfaf9b86483d7c0b7a686503d307c0b7ad9b866a3d7c9b7a686734c3d7a69b86807876347b7b5ad9b86503d7c0bfaf9b8680347b7b5a69e8d503d7c7b7a69b9250387b7a69b705b503d7c0b7a99b86503d7a69b86807c78347b7a6867c6c3d347c0bca68671503a7b7a686503d23227b7a6996c5d503d7b7a69b84503d287ccb7af9b8d503d7b7b5aa9b86503d7c9b7a686503d2a7b7a69b845d3d347c7b7a69b8d80347c0b7af9b8d803d7c9b7a6865f503d7c0b7af9b8667347c0af9b86503d2c7c0b7afa69b5d3d7c0bbaf9e86503d7a69b8680784d347b7a6866c4d3d347b7b5a68671503a7c4b7a69b8667347
  | 6, 3 => 0xc0b7a69b8634277c9b7a69b5d3d347c7b7a69e8d503d7b7a6928681503a7a6867c786c503d7c0a69b86716f347c0b79b8d8074347b7a69b866746347c0b7a6675f50387b7a686807c6c347a69b84785d503d7c0bca6866c3d347c7b7aa9b86503d7c0b7ac9b86503d7b7a69e86804d347c0b7a69f6a483d7c6b7a69286503a7c0b7a698864a3d700c0b7af9b5d3d6c0b7a686503d2a7c0a69b8d8078347c0b7a6985b503d7c0b7a68d6c3d347a686786c504d3d7c7b7a68671503a7b7a69b84805d347c0bca69e8d503d7c0b7a686713a347c7b7af9b86803d7b7a686806c4d347b7b5a6866c3d347c0b7b0a6865f3d7
  | 6, 4 => 0xc0a69b90864a3d7c0b7a69e8d80347c09b8678743d347c0aa9b8678503d7b7a69b86674d347c0b7af9b865d3d7c0bdaa9b86503d7c4b7ae9b86503d7c0a6929086503a7c0b7af9b866a3d7c1b7a69b87503d7c0b7a69b5d563d7c0bca686806c347c0b7a89b86503d7b7a68673724c3d7c0b7aa9b8680347ccb7af9b86483d7b7a686504d3d237b7a69b845b503d7b7a686503d2a297c7a69b868078347c7b7a6866c3d347c0af9b8680783d7c0bba69b8d80347a68678766c503d7b7a69b86814a3d7ccb7af9b8680347c0b7af86503d2a7b7b5a686806c347c1b7aa9b86503d7c7b7ad9b86503d7c4b7a686503d2a7
  | 6, 5 => 0xc0b786746c3d347c0b7af9b5d3d347c0b7aa866c503d7b7b5a69b8667347c0b7a69b8680367c4b7a69b5d3d347c0b9a69d86503d7c7a686786c503d7c0b7af98864c3d7c09b908f86503d7b7af9e8684503d7c0a686786c3d347b7a69b5b5a503d7b7a69b5d5c3d347b7a69b998d80347b7a6865f50463d7b7b5a686503d237c4b7af9b8d503d7c0beae9b86503d7c3b7a69b8c503d7c0a686503d2c2a7cab7aa9b86503d7c7b7a686806c347c0b7af86806c3d7c9a69b785d503d7c0b7a686675f347c0bbaf9b86803d7c0b7ad9d86503d7b7a686503d2d2a7c0b7a69b5d3d347c9b7a69b805d347c0b7ad9b8680347
  | 6, 6 => 0xc0b7a6989250387c09b86503d2c2b7c0bba69b8d4c3d7c0b7a65f503d387c7b7a69b8667347c0b7af9b86673d7c0af9b8678503d7c0b78680746c347b7aa9b9986503d7c0b7ad9e86503d7b7a686504d3d2a7c7b7a686503d237b7a6865f504d3d7c0a68680786c347c0bba6866c3d347c0b7a69b8367347b7af9b9986803d7c9b7a66c5d503d7c9b7a69b864a3d7c0bca69b8667347c0b786716e503a7c0b0a69b785d3d7c0b7a69371503a7b7a69b676550387c0b7a69b805d347c0bbad9b86503d7c0a69b8d503d2c7c0bba69e8d503d7c9b7a69286503a7c0bca686503d237c0b7a69b8660347c09b86807874347
  | 6, 7 => 0xc0b7a6865f3d347b7a69b996750387b7a69b6a48463d7c09b866f6e503d7c09b86787450347cbb7ae9b86503d7b7b5a686734c3d7c0af9b86503d007c0bca686503d2a7c0bca6865f503d7b7af9b8d504d3d7c0b7a68d503d2a7c5b7a69f50483d7c6b7a68671503a7c0b7a69b8d71347c0a69b8680342c7b7a66c5d5c503d7b7a69b866765347c0a6866f6c503d7c0baae9b86503d7b7b5a686503d2a7b7b5a6865f503d7a69b99868078347c0bfaf9b86803d7c4b7af9b86483d7c0bba686806c347b7a686734d4c3d7b7a69b864a493d7c0b7a6864a3d3a7c0b7b0a66c5d3d7c4b7af9b8680347c08678746c503d7
  | 6, 8 => 0xc0b7a692503a387c0a69b676350387b7a66c5d504d3d7b7a69b864d4a3d7c0b8aa9b86503d7c9b7a68671503a7b7af9b86807c347c0b7a79b86503d7c7b7af9b8d503d7c0a69b867874347b7af9b864d483d7c5b7a686503d237b7a69986503d237b7af9b86804d347c0b7a68680342a7b7a686846c3d347c7b7a686734c3d7c0b7ad9f86503d7c9b7a69b8d80347c0b7af864c3d3a7c0b7a68658503d7c0b7ab9b86503d7c0b7a6503d2a287c0b786503d2b2a7b7b5af9b8d503d7c0bba69b8d803d7c0bba69b8667347c0b7af9b863d1a7ccb7af9b86803d7c7b7a686503d2a7c0bca686734c3d7c7b7a6865f503d7
  | 6, 9 => 0xc0b7a6806c5d347c0af9b868078347c4a69b868078347c0b7af9e8d503d7c0b7a69b86513d7c7b7a66c5d503d7c0b2a69b8680347c7b7a69b864a3d7c4b7a69e8d503d7c0b7a66c5d3d347c0bca66c5d503d7c0bca69b864a3d7c7b7af9b8680347c4b7af9b86803d7b7b5a66c5d503d7b7b5a69b864a3d7c0b7a69c87503d700c09b867874346c9a69b868078347c0b7b0a686713a7b7a67c6c5d503d7b7b5af9b86483d7c9b7a69e8d503d7c0bba686503d2a7c0b8a69b87503d7c0b7aa9b87503d7b7b5af9b8680347
  | 7, 0 => 0xc0b7a69b866a3d328c0b7a69b8650443d800c0b7a686503d237c0b7a69b6a5d503d8c0b7a69b89503d158c0b7a68673504c3d8c0b7a69b5d503d0e8c0b7a69b86503d098c0b7a69b86503d198c0b7ad9b86503d348c0b7a69b86733d348c0b7a69b86503d0e8c0b7a69e8d503d348c0a69b80785d503d8c0a69b86786c503d8c0b7af9b86503d3a8c0b7a69b8650413d8c0b7af9b86503d168c0b7a69b92865037800c0b7a69b503d357c0b7a69286503d3a8c0b7a69b86806c348c0b7a69b82503d138c0a69b866763503d8c0a69b866350483d800c0b7a69e8680347c0b7a69b867150348c0b7a6866c503d0a8c0b7a69b5d503d3a8c0b7a69b86503d148c0b7a693504c3d3a800c0a686786c503d7
  | 7, 1 => 0xc0b7a69b5d59503d800c0b7af9b8650207c0b7a69b86803432800c0b7a69b5d3d167c0b7a69b805d50348c0b7a69b8659503d8c0b7a69b86503d118c0b7a69b86503d0b800c0a69b78503d07700c0b7a69b5d50207c0b7a69b8886503d800c0b7a69b2016077c0b7a69b86805043800c0b7a69b8034077c0a69b8678503d208c0a69b868278503d8c0b7a69b86503d0d8c0b7a69b8b86503d8c0b7a69b868034208c0b7a69b868280348c0b7a69b86503d2f8c0b7ad9b8650483d8c0b7a69b867150338c0b7a69b5d503d348c0b7a69b8d4c3d348c0b7a69b50453d388c0b7a69b8652503d8c0b7a69b86503d238c0b7a6806c5d503d8c0b7a69b503d3a1e800c0b7a69b8667347c0b7a69b86503d398
  | 7, 2 => 0xc0b7a686734c3d3a8c0b7af9b86503d338c0b7a686504c3d158c0b7a69b86504a3d800c0b7a686734c3d700c0b7ae9b86503d7c0b7a69b86503d2a8c0b7af9b9786503d800c0b7a66c503d077c0b7a69b865f503d8c0b7af9b8650483d8c0b7a69b9373503d8c0b7a69b8650403d8c0b7a69b8d803d348c0a69b86503d342c8c0b7a69b86824a3d800c0b7af9b863d167c0b7a6866c503d208c0b7af9b868050348c0b7a686826c503d8c0b7ad9b86503d388c0b7a69b8657503d8c0b7a69b86503d058c0b7a69b675048388c0b7a69b86453d348c0b7a69d86503d328c0b7a6928682503a800c0b7a686503d2a7c0b7a69b675d503d8c0b7a69b5d50483d800c0b7a6865f503d7c0b7a69b8661503d8
  | 7, 3 => 0xc0b7a69b9586453d800c0b7a686503d0c7c0a69b8678503d3a800c0b7af9b8680347c0a69b8678503d168c0b7a69b86803a348c0b7a69b865d3d348c0a69b86503d2e2c8c0b7a69b868034168c0b7aa9b8680503d8c0b7a69b8654503d800c0b7a69b805d347c0b7a69b5d504c3d8c0b7a69b86503d318c0a69b8680783d348c0b7a686503d342a8c0b7a69b86503d268c0b7a69b8650423d8c0b7a69b87503d0a8c0b7a69b503d211e800c0b7a69b5d3d347c0b7a69b866748348c0b7af9b86503d2e8c0b7a69e86503d328c0b7a6868273503d8c0b7a68671503d3a8c0b7aa9b86503d0a800c0b7af9b8d503d7c0b7a69b5d503d388c0b7a69b86503d12800c0b7a69b86340a7c0b7a69b86503d1b8
  | 7, 4 => 0xc0b7a69b865034108c0b7a69b8d503d2e8c0b7a69b865043108c0b7a69b86673d348c0a69b8678503d348c0b7a69b86503d03800c0b7a69b86802e7c0b7a69b92864a3d8c0b7a69b8668503d8c0b7af9b8680503d8c0b7a686503d2e2a8c0b7ae9b86503d338c0b7a69b8655503d8c0b7a69f86503d258c0b7a69b6c5d503d8c0b7a69b8656483d8c0b7a69b8a86503d8c0b7a69f86503d328c0b7a69b8660503d800c0b7a69b503e3d7c0b7a6866c503d168c0b7a686503d3a1f8c0b7a69b8d805034800c0b7a66c5d503d700c0b7a69b864a3d7c0a69b908682503d8c0b7af9b8d503d34800c0b7a69286503a7c0b7a686675f503d8c0b7a6865f50483d8c0b7a686806c3d34800c0b7af9b86483d7
  | 7, 5 => 0xc0a69b868078347c0b7a69b86503d048c0b7a69b8680563d8c0b7a69b86503d1c800c0b7a69e8d503d7c0a69b929086503d800c0b7aa9b86503d700c0b7a68671503a700c0b7af9b86803d7c0b7a69b86503d0f8c0b7a6864c3d3a348c0b7a69b86503f3d8c0b7a69b8680342e800c0b7af9b503d07700c0b79b86503d017c0b7a69b863d341a800c0b7a63d1607027c0b7a69b8653503d8c0b7af9b86503d208c0b7af9b8682503d8c0b7a69b86503d068c0b7a69b86563d1a800c0b7a6502007027c0b7af9b86503d018c0a69b867850483d8c0b7a69b86503d188c0b7a69b9686503d800c0a69b86783d167c0a69b86807850348c0b7a69b86804834800c0a69b867850207c0b7af9b86483d348
  | 7, 6 => 0xc0b7af9b86803d348c0b7a682503d3a388c0a69b8678503d0a8c0b7a69b8669503d8c0b7a69b8680340a8
  | 8, 0 => 0xc0b7a69b865020168c0b7a69b8682503d37900c0b7a69b86805034800c0b7af9b86503d348c0b7a69b86503d3a349c0b7a69b86503d3416900c0b7a69b863d16158c0b7a69b86806c503d9c0b7a69b86503d38259c0b7a69b86504c3d209c0b7a69b8650433d169c0b7a69b86503d38329c0b7a69b865048453d900c0b7a69f86503d388c0b7a69b86503d201a900c0b7a69b8650433d800c0b7a686806c503d8c0b7a69b86503d201d9c0b7a69b958682503d900c0b7a686503d3802800c0b7a69b8656503d800c0b7a69b865d503d800c0b7a69b866a503d8c0b7a69b86503d38209c0b7a69b8680503d0a900c0b7a69b9286503d800c0a69b868078503d8c0b7a69b8650483d329c0b7a69b86503d3a169c0b7a69b86503d161090000c0b7af9b86503d700c0b7a68650483d028
  | 8, 1 => 0xc0b7a69b8650482080000c0a69b8678503d7c0b7a69b86503d34339c0b7a69b8682503d2090000c0b7a69b86201670000c0b7a69b8680347c0b7a69b866a503d389c0b7a69b86503d1613900c0b7a686504c3d3a8c0b7a69b8650483d34900c0b7a69b86503d13800c0b7a69b863d3416800c0b7a69b86503d1a800c0b7a69b9586503d800c0b7a69b86503d1d800c0b7a69b86433d168c0b7a69b86503d3a38900c0b7a69b86503420800c0b7a69b86503d2e800c0b7a69b86565020800c0b7a69b80503d078c0b7a69b8680503d209c0b7a69b868280503d900c0b7a69b86503d33800c0b7a69b86503d178c0b7a69b8650483d3a9c0b7a69b8650483d16900c0b7a69b86503d21800c0b7a69b863d3a16800c0b7a69b863d1610800c0b7a69b8667503d800c0b7a69b86503a208
  | 8, 2 => 0xc0b7a69b8682503d34900c0b7a69b8650453d800c0b7a69b86503d088c0b7a69b8656503d209c0b7a69b868050483d900c0b7a69b86803d16800c0b7a69b868050208c0b7a69b928682503d900c0b7a69b503d16078c0b7a69b86503d20169c0b7a69b8682503d169c0b7a69b8680503d34900c0b7a68682503d3a8c0b7a69b86504c483d900c0b7a69b86483d34800c0b7a69b8650201a800c0b7a69b8650201d8c0b7a69b868250453d9c0b7a69b8682503d089c0b7a69b8680503d3a9c0b7a69b8680503d169c0b7a69b8650483d1790000c0b7a6866c503d7c0b7a69b86503d3a3790000c0b7a6503d07027c0b7a69b866750483d9c0b7a69b86503d342e900c0b7a69b86503d37800c0b7a69b86483d16800c0b7a69b8d503d34800c0b7a69b503d2007800c0b7a69b86503d0a8
  | 8, 3 => 0xc0b7a69b86503d1080000c0b7a69b3d1607700c0b7a69b863d201680000c0b7a69b502007700c0b7a69b86823d16800c0b7a69b86803d34800c0b7a69b86825020800c0b7a69b503d34078c0b7a69b86503d34209
  | 9, 0 => 0xc0b7a69b86503d16800c0b7a69b503d077c0b7a69b86503d208c0b7a69b8682503d8c0b7a69b8680503d8c0b7a69b86503d388c0b7a69b8650483d800c0b7a69b863d16700c0b7a69b8650207c0b7a69b86503d348
  | 10, 0 => 0xc0b7a69b86503d7
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0xabe5d66f
  | 3, 0 => 0xbba3a103b9dd1adb97fb4e2c
  | 4, 0 => 0xf4f95d07f4adc560ec7de586e0ac240fda534a43d452bacdd3041c2fc79f84a2ba347fd4b062fc44ace09a789241004c8ebb64d676e99f3d5f78958b5b9ae39e44e1b3a93d9b57ef3205e81c17de39a1
  | 5, 0 => 0x66e4a4a161630b275c4b012f57ee8ce757a1117455fa9c9154c560a154bd8ada54995a885404af8f53cf8ed2505a3edf4e8e21e34c341bc44c19cc5d493552c4482bff8245cb8d8244bbc39644406ce542acfffb3ef04b2c3dd6a6543d884da43cd698053ba4b47039a10eea38f31c0f3856c50b367feb3735ddcc6d3567f71c330e40e432fbd75e319e55d42f1a98722e7d01432daabde72d4c5c8e286ebacf2783883026c5435d24ff7dcb231048a421d6c7da20cfc25f1f0c4c181da9c4681931595e18cb46ec182ad8cb17c3d14e17c1305b1347b4880fc9e6ec0ec1c9890de76c930dc052b10ac5860c0873363c086a4bbb06e1feef04e805c1019d5c12
  | 5, 1 => 0xfc6db9e0fb31ae8cfb2f65a4ed2dad3ce9b8b848e9579560e911080be1008560dd254a2fdc47576cd8a07c95d7b2b67dd56b7f50cf12a584cc69c07acb9043b8c8487e37bebde9a2bd68057cbce3e6aab222c6d8afdfd696aef3db15a8dce1f39d1ea3a49389d2a091e741748da61f988b99b7a48842a35e87005b8d837ac01782a565518130d9d480aec5eb7fdbdd307ac7667374c19c9b710c8c806f477a136ba8fa7e
  | 6, 0 => 0x2317a3f322b72ba62224b59c2220017320f761db1ff406e11fcc9b651f3190301eedbf461eda36871ebbb5d91e35b3371d474a631c7488231a7a2e201918c48b189c618c186f077816ecb6fb1617a22615dacfb514ac64531494cdb3138c1dc712d11baa12b8712e11b1498211747412108200960fd712b60f90707b0f687b6f0f2972dc0d44874e0d183b540bf930db0a510bdb0a4c9eb909a24d6c0987045008102154075fca97071b9cac0680edf20662c161063da755063cf8fe062610b5061ceb1e05b40bc005aec253059c43f804fd57c204f7a88b0450ff1a044fe0270399095d038e258702de522801e5345301a462fa00b4cd360042f6c20007feea
  | 6, 1 => 0x47d15459471e640f46dc45e5462932bf450bd1a04485c14c4281418c405619ff4043a6733f938eb73f8eb0c83f7f6b9f3f6fcb373f42c3c53ee106a83ed7da2a3e2daae83df5dd293dd6a6543d7d9c223c8862c33c64a5dc3c596da83c0c6ace3a16fc183a166ddf392f070137e1029e36ad36d6369427e536737a8e366015c536159c6635f7e03034d69c6434b0d367341126ab31c98ad330c32f21302315f02fd1f4802db7b6dd2d0a9c992cc60aee2c9715d32c69bd342c32709e29ba3ac42956c70328e206d928b69b422815b09d2719f4fb2649a07025d9f9fb25d2c05b257a4231253b98142511b6c424e2859c23c6a41c2397af01235dcc2323564e10
  | 6, 2 => 0x69644b9f68ff9ce3687c115367ce98f767592c9b66dba8c265ed253465a16650649d3f5f63ff4e5063aecd62636b6cd66338e05a62f0162562b47800628fd0fd626b1cbd61441f6f6120742660f54e78607e052460731b10602923675fb97cf25f931fdc5e79beff5cedc06d5ce8565a5cb03f6b5c864f945a1adcf359493a32589ab6c357a2c54f5696c7d655ae8d8a54f2cd6a54f1e38c54b4a0355456817a54193e545415e4b852b3a3b4529bc718527be4835224baf650bcfc4350364aa14fce30634f8f51304f8ca9084e9d0af74d5b9f9e4d2caa834cebf9294c8a2a074c56ed5d4aaaab2e4a7bc31e49f6e971496ff37249441b534882bac847d2f550
  | 6, 3 => 0x9e8b86709cbc87f09b4e5c069b3d62b89aa80d0099d56f3398e66301988803dc955731489314410692e09ec99231335190fbe41590b510778fbc35c08f0f9e398e3255bb8e1c99008dd21ea48d13d7e28c4b40378a084ff589c6772e89610f67883048f98669acfe860a9774856f886183629efb82edf90f82dddbb481d9076c81b6c2b1819c6831813344a580556de47e87c8ec7e1822777e00c56f7c60c4837bdaa2c779dbdfa7796f74aa79244cb2772c84687667e5ba736d341a7352357d73180e667260a3a571224f6970da8a08708e8648702075467009b5d56fe680746f82c8786ec3445f6d75e1f46d1ccf7c6ca0d6fa6b770dce6ac9759d699340ba
  | 6, 4 => 0xfe15e29ef44e18e3f22a24c2edcebf2aed6e17eced4f6334ecb79110ec110ef8ebaacb09eb1969badfa22450de63d014de0f5690db7bbbfad696333fd557df03d3c10d16d2cff101d26ce00fcfb591f3ccb9ce84cca893e0cbed8656c944f9c3c93ad614c77f94f8c756269bc7238483c5ad1b94c3ba67b2c27c1376bfcb4db3bf283c89bd79c1e0bcd71478bc759a4bba0b0171b9ccc853b79c3839b58f2442b47a5b0eb3caef96b2397be0af9f92f6adda89ffab5ae0e1aa0a0131a96d2479a74aca5aa67edbfba657b98ea5bc6a56a5280a4da4c85283a43550dda319a364a304702ca1f25412a0c17fea
  | 7, 0 => 0x3aa231613aa148663a351e7a37e605ea375ae477372e9e20362d5bd2361792c833ae8986319b8e5830570fee2eff9d632e4bc83a2e36469d2db468492d071ca02c04fb872b12df28283c2560278ed9b7270e2a582673c37624dc62a7245e6b932094dd931fab20e41f9caaf31e8f61481e8bdee31d3a371c1900f4e216a6bbfa15c280ac13cbdd47139d78a812e846a9120beda211f0daeb104452cf0fe0a3c90f8420790e24dd4d0d65140a0cd0bf8e0c7e686a0bbe5b1a0b0c7ae60a057bbf098c9b0c08c3dbf7084a3628071cd20a05cf9954059437fd04c9f26a04593065041bfdb902ef2e2002e0ba90020bae4a00ffc1b100fa8a5300e25da8001a9246
  | 7, 1 => 0x7bde762b7b8112ca7951c4cd788882867810250573d981e473a18ccc72cbac767297e21c70ac46e67054cce26f82c8786c03ff156bcc73d46b9ba26968a692b16778b3eb61c75d4c610f31ef5ddf993e5c864f945c78d19a5c4490c35ac7c3ef5aa1f55a5856fee3579fa98e56eec641556b744053759118530297df5294fadf51e30b994f5fcdb84f51cbd34e6256ed4a18beec4a01284c486f84c247f2a15e467c0d4f462c948045b30bca458dc74144a5626c4489a33b43eb41544209df6e40ebbff84081ec1240609e853fd4a0693f31e5fa3eea1cbf3ea7c3673e42b90e3de139703dd43aa23d8866ff3d7d9c223cea84683cad51bc3b3aabe03ae07a08
  | 7, 2 => 0xe7d4cb94e6e37b06e5eb8390e28c34dde15571dbdb07b11cd9e8f72dd490280ed12662cccef3967bc8b9aa71c6a6c1e6c61896e8c4624078c4395fc9c2e4fa1dbecd91b6be8296b9be681f3bbdbad392bc935aa4b8fa71a1b8831a24b7edbd88b4ff54d8b248e63cb1038972b0380906aface793af8711efa9ed9174a903e65aa4bdf210a47edaa39f2269149cc7cbb79cb06eaf9b29825a9aefa05999bf8e729997dc6a98fe7ecb9786fdd39725c6f294299f2a938a3b3a92ba77ca92a0108f8fb09c8b8ec66e478b3f71e28b2b46378adda8ce896a4d96889ae86587c88f2a868a3aee835202188217bcd08208c27f7eefbb447eb288987e6926327ddaefcb
  | 7, 3 => 0xfc4f595bf334ac54ef3e2a81eb1c1dd0e9c5e798
  | 8, 0 => 0x719fd7cf718778206e0f76f86d6e766c6cd88bfd6c0f35376baab2a466ee38076568cfe16462b50a60658b225f9b69385f941f8d5ee8150d5eb2743b59ffe03c59c22dac5950f1a64fcb43744f66692a4eac42e248b221a54804d5fc42e680694112dc8441040b283fc26b603e3190923c3cbf563c0c633c3976f12735f247c434b0a7fc345b5df933e751362d6425a128b524ff277385372625bb48260a344224e1973524bd5bfd21d7fc3b201dca421e083b981cd684401bc10fb61b4f4f561b184ba21adf64641a67b98d1a2beea617004fd61050b23c0f74b3680e24d1280a3be3dd08f73547084ac7d9075fa7be0414db5503e47f3b023b2f12016dcc22
  | 8, 1 => 0xfd5bd256f699840ff09f62d2f04f0c7deff21729efd60c0ce9a79f97e311e9b8dd17c87bdc6a7cd2da905ee0d98f96bbd32d3fffcffd0e34cb35c262c4eb4ad0c476d9c7be71a00eb8777ed1b7ca3328b7ae280bae19ea50ac08488c9c8a990b97fa38e197188d8f96100360950f3b3b944f7e29930dde61848ab93c8454fbe980a60626801d00d07ceecddf7af43a0378dbb97977ea4f61759e6f817415e35273789424
  | 9, 0 => 0xfc4a8ea8b7e8f329b1eed1ecb14186438c85317c51f7e0ff3939be7b347272a92e27fb1720ead852
  | 10, 0 => 0xf5c1e1c3
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xf6140f94
  | 5, 0 => 0xd2bdef27b86f0829a59e4129966c63a5898915fc4bc5f9cf326a392c1711e015
  | 6, 0 => 0x295f38cb28960a43287be6882853bb7a27a339b42799ee67254ecd1124ead637236587192305187722040379216dd25b208a9a2120535a231fff01eb1fce89b01f7589271e59d8bd1d8250461d6a33d71d39f5361933a8e41900f4e217feb63b17b1d32f165e65bf158637b1139d78a8137e914f13222d371275da44127468531139e6d410c42f2b101c598a100df4c80e56d9b90d57725c0d0105e709991bf20967031e088471fa086771090788c2fe06e150980654bbd3060caa9605e668ee05ce5147054228aa0514139904d040f604c3848604b17fe60451b84e0438f2d0038ace32033c82df0264d99c023b2f1201eea80d0129744500de250d005d70c0
  | 6, 1 => 0x6218a0c4610c28b25ff482cb5f1e15eb5e9bff2f5db521625cf532945c85bd6f59a5d30259122a2e58b9e6fd57e6698f550cf0c5535d295c525cf66c51f18bbd50a98f03509c4f87504dff144fd7a6e24f8881de4f41199e4e1dbad74df990ba4c9c67e64af014714a7578f24a18beec48a7ed4148756c29486e9532472c6e6c46d564c4463b5f90454ddea8454afd2a44accaa2447f4d914411960d4356356142ee3b0a425b312a4079e4523ff8e71b3f50e1033b3aabe03afddb9837f4ee0e37af7ded374422f636fd266a35bfc51f35a7e8603264f2d9302fa5772e2e3d2a2d4bd8982d13af252b71df002afe50902af609bd2a70f5ae2a1e2e3f2990542f
  | 6, 2 => 0x947e25d29471fe5193ff4b4593645a5491504c87913b6f8a90156ded8fb1f6188f5c0f0f8c450f348bf2cdd88bd8099e8b41d8808ae6b7df8a30b4a58959d6a488c639b2883c0d6988354674875b20e687233816868a3aee8662164e84fc2e868454fbe982e0ae81822a73a681893f647fd8b3897f7e6cd67ca3bb6a7c279eae7bdcd14e7bd02a4c7b0849157a2a92f579ff4f2878c032da7888828677f13eb1778056e975b01a637278fbc8726efe1e71eb99b47187782070edd6836f42dc7a6eb538e76e037b1c6db48c116c93660f6c0f35376b1804076a37526f6a33c07869a81c3b68eb0fc86890992a658b777d6403330363fb4e5163beb0dc624e090c
  | 6, 3 => 0xf4a72f36f2cdfdd9ef88a1c9eea4c8f2ed7d470dec063ffdead36ad5e7d4cb94e79b31ffe3587f8ee1a9bec7e0e29c46e027a612dcfa4a2bdba43849db6a595dda5c3b8fd7ac3d46d4e952a3d490280ed2b93977cacc8e60c915049cc7e9c003c65b9f52c21c0661c1bc8440c058e98abe8d62acbcf7f8b7bcf2cd83bc5cfa4bbad31f76b9151fc3b7619609b6df58d9b34f965eb332bd84b2ab86d4b1964dd1affd5b91ad8f8c25ad5170b7a6977100a6530f55a639eea3a60869dfa2f1b078a22a6957a1e05860a1b13be7a0b597e8a012c17b9db4bcd99c38f8fe9bd513229b77ce079b2e73c999a712eb997eda6e98dc9d3d97dface1971fdebd94a03fd5
  | 6, 4 => 0xfecf16f8fe08be59f5c1e1c3
  | 7, 0 => 0x9ab27d408c535f90885d2af086b2aeb084ac7d90828d40007f656a807e1879e07d31eec076e98bb0766d1f2070f36df06a2691b069fe7d6069875500662bcf806541da20613710f05f51d7205f37f7605f36fdd05e763d105d1600005b0601d057c93980519c0860501823904eeddb5049d7081048eca0e043d4e12043a422b04306bc7040e5ca1040a968e03dfbbbe037031be030cc95302e72ec402b4293c0298fa150293f713027538170272cf9a02728723025736bc0253a54402116d1501edcea001e583fd01c0569e01a08058019864510185cb270165cd22013245ac01179dfa00f8c1d300f5797100d9c0a700c4bf4d00b1157500a41fd5009eb6b5
  | 7, 1 => 0x1547f0f5154374e0153f1a571534abcd152170c7151b809814f4850c1490a8d5148617021455474014414c1c14161a5113a0be5a137923ba1363f217131eb463130c372d12eabd0012ea3d1112b56f1b12b0e1e212a986991271c3a611e6198e11b739e3118c460611675b7b114f1f10110559af11049d23105178731050b23c10334e330fa466610f9b0d840f74b3680f6223ca0f11656e0f0a67c00ef2969a0eca37970e1cc9680e00e0d10debaf2e0de116c00d7a25d00d6481e50d2d8d550ccc914b0c9088400c8f2b650c5c6a6e0c17d9380c14031d0bec66400bc5b1920bc0d08a0b761c210b39014a0af343440aab51a80a9a1d4d09e502f209de831f
  | 7, 2 => 0x22912db8224d26ce21bcc22f218db84a20ead85220dd868720852d1f20788fb42058a50320462c191fb992581fafd28b1fa641821f899b8d1f791b291f31ef861f2e66891ea79a7d1e7f65b11d51a5451d2a34b11cda790a1c689f871c13630f1bc1602c1b9e45131b62f1211b4f4f561b393b941b184ba21acd65131aaeea791a99b3b01a6091e31a5ee8db1a4a58311a2879021a25300419b9ac9d19a76b3119a760591982ce6b193e888518c24ac518b70821189b62351869384d186538db184c8f1d184b618417db094d17b1f1c8179eee2917901b1b17793c0e1729ac2717004fd616ba78cd16823768166e7e4a163db58715b4df8115816f43156a3fbe
  | 7, 3 => 0x30e0719130cacdcd3083f10d3060f2c22ff7b87a2f7892502f0cbb1b2ea80e0c2e8533da2e6cc0122e326c032e27fb172db5f2372d85961d2d7e94e42d6737792d6425a12c859eb52c40e5052c071b9c2bc7e4942baaf0ff2b8a005e2b30df8f2af930892ae19a892ae0a1192acad5a72a0b9da829eb283829e9720629e4b49c29dde4ea296e9f10295e02f5294619a228c9a50d28c009ae287ed537287b48c82867bbc1285d3ad02851f6ac27febf4327b0bb2b272d90a526f6ea3726e151e826c347d6269f64dc26909b302646a783263175e02612403d25b89ca6253cda2524e1538d2459c9cf240f05a223badb8a239fb3c5236702ea23652a652308854d
  | 7, 4 => 0x3dc58a483db62f8d3d9719433d54f7093d4d67523d08e3e43cfc29b93caab1e53c86d2203c015fe63b6227353af767d13ab634183a6357ef3a40db203a22def83a102d6f39f766f739a7684f3976f127394daade39443e613939be7b38e503bd38d4915938b98f9a387d5445384d475f381ed65a37b97ecf379848be3773e23b3705802736ed612f36ddb692366308693642ce77358b58c335598b9935274d8c34e19f7b34d68d1334c74b66349c5b0c348fba6c3484fe04347272a9345ab6b333ad471233847d60336f0f1532fffb6932ee024532d5837f328b5c973269f406324e20cf321715ec31ff734f31ea705731692be1313c38bc3138902330fba6b3
  | 7, 5 => 0x49cb776749937817498029884965ea2049507934494a88b649205e3448c74cea48b4e29c483ffd6f4828a1a34803191947afa1324761d006475281cd46bf85b846b286c44656b54245d70f9f45bb241c456728244529ec5c44e90dcf44e2ab7344ad6e67445601c5443ca06143fd8bc443e1ced543b050ca4396e01d438f17a942e6806942939bb4428a315e428207a1427d6dca424790db42390775422a361941d70fd741c92b6a41a49e57413bce0240b3acb9409ede06409798c3401d7b9b401732ea3ffecb513f4ebf883f352b7e3f1cb0923f166ac53ed98ec73ec7cbd73ea3b0213e7c44a53e3caa643e2d079a3e29d6b13e26b45e3dfe63583dd8c6a2
  | 7, 6 => 0x541cc95853a0b41f537b357c531e5a6352f2285e52ac70c7529562f8523fc59f522a5e815227c60d521bf6f451f7e0ff51e0156d51a0fc4851149c19510f0a2a5108d32750fe25d750a5a1bc50930e115090ab1b5082696e50649d0c5000e45c4fcb43744faf28a74f0f43e84ee8a1504e7319354df0cf7e4dccae254dc417684d6e76fb4d685fb34d6057f34d4b17094d3c07334d3bd9974cfbfe6c4ceea4194cb4ec5e4caf83244ca07d654c45d5dd4c428ac44c29766b4c28b95f4c05e5144bfb81d84bf1ac4d4bdfe6ef4bd8a6094babc7494b79131d4b7250814b668bf04b23a1924afd9f9d4aee731c4ac48e834a9218fc4a591ae44a37f1dc4a2c3408
  | 7, 7 => 0x5f9ad7135f941f8d5f1e56515f0935e95ec6f8e15ebc490e5eb2743b5e9bff2f5e51bede5e42577d5e10a89f5d974a875d364f065d301c7e5c2414715c2058195c1f8c9b5be5380a5bc797c65bc633535b106d935adfb81d5ad962665ab989725a8c6a245a5adfc55a209ca259da89f059b137c559950c41598c295a597a0600595aeaaa594eb5f859281fb458e468a258c85cc85868c2525860d43957c4d95c577af2305770a078574127de570a242a56a749b256821d7f564df06a55fcba5e55f3cc3655ed917d55d5e087557d203455677bb2555ce0165541f1965535677c552fd42c552aa4a0550aa78c54cad22054c64f7654a8f4bf548722f0543b4710
  | 7, 8 => 0x6e0a03796df0c2de6dd19be36d6fb2026d5aafc86d52ecea6d40652e6d253b926caa578a6c882f616c5c1e9c6c38737f6bbf2d5f6ba428556b1b0a356add85e16ab5154b6a3ed2b96a1cf36b69e5efb7697308a8696382426955fe29691d0a7f68cbe107686801a1682a4762681eda5067e68a9767c3e56d67c2031c671e3e7266a94fe0669ade20668dcc14663921e365dc17ac65cdf3eb655c9850651d05e96516003b64f549d664c592956469f7f4645dfdf3644d32dc64063a62638e8a5f6373cdf4634875e2630e4e3b62e2a66062c13f4d622efa9a61f4aefb60d99f9b60d0ca6d60cc1644608e39c660658b226057fb06603683fc60098afc5fc392f6
  | 7, 9 => 0x7ea42c0b7e2afdd57e0903ce7d4e3ecd7d315ca37d04b50c7c8723e07c84e8077c820a7a7c31c9b67bfcc9a57b9d69ad7b8142557aa039ff7a6bd4a37a1bcf4779def9047963b2037929e2eb78fb506d78dbb97978d8909078ad8fb778a2755d78324dce7697716c766a3d9c76648e65761fbe0c760f422c75d78646757c15b87568c9af74b0196674a7dee17490962374727a2f7466099473edad5573ca5c4673a7ace573868b3973811ae573789424733222967328e47c73257ecf73193a7172f1e0c872678802723a5a907194813271947caa71536bb06fd929be6fae515f6f5099bd6efde6bd6eedc6ab6eed10646ed9e4fc6e904fff6e7e09516e0e4850
  | 7, 10 => 0x9092b3a09090a65390878eba90339a7e902cfc4c8fe590f18fe080998fad9f5f8fabb5e08fa3fd128ecb14188e7b706d8e028cb38ded55aa8cfaab1f8cd8c9c38c85317c8bc0e65c8bbd1bfc8a4b54908a319f478a093cff89ccc4f089c4f5be8987a09589875e86895da1b289538c11892609d888ceeab788c1b62c88aac8fb889184d18867d5818844953c8811ec49877cfac687338d5d8722ad8686540f02863fa90785f92fff856caf4f85544cfb848574248454fbe98448f0218365e2d4834ce89f82db924682b4f54b82ac303e825d584a82516b7f81b4f33f81785d3580d62360809f1fac8025060b7ff3c8af7f7a65ce7f4aa3967ed858f17eb0e974
  | 7, 11 => 0xa3a7f6f7a2a94d78a258ea28a23ffcf8a23b7522a181d8fda1760350a15aa869a0ba0d73a08c63d1a0494e399f774fc09f5f5ee89f4d7df09efdc5319eb0cf209e98e7899e63c0919e1b2b1d9df9cae89db006fb9d995fb89d024fc49cdea69b9cc332399c58e8729bf457299b85f8159ae6baa79ad9ed959ad747ee9aa44cc39a78d52099971e03996e2540996c843c993a8b8998ec71aa98b1fecb98a48de098961743988b2fa998274bf397fbfdf497cb1e4597c41c6f97a174c69724bbae96da8aaa96a0d51596193021950489d794ac4df5946c2759937c407a933f3d6092eef80d92eaf9ab9252db5c9240b81791eed27b91c7b7a691c03ffd9150864d
  | 7, 12 => 0xb678b77ab630e7cfb5f0e7a4b5a5c65cb59f6a6eb552177eb548296ab4cd9201b4536302b43673f6b3e6c401b3da5699b3b2543ab1eed1ecb1904809b1418643b1007491b0f96e68b0ea23f3b0272785aff810b7afe6703dafb134b8af6a6cacaef68793aedb2019ae61c3a2adddeba3adb5b922ad801850ad7950a8ad5e171cacbdedd1ac9a0a19ac4e05e3abb85ec7ab38ee70aae8e0e1aab0a21daa3c7373aa3241b9aa315f39a8ca6485a8b209aea8010dbfa7dbe306a7a4d89aa7662cc7a6dff239a699b08ea6359b34a5c4a36da5a9a59ca52425ffa4bd4952a47c058ca4390691a42cdaaca417a909a3f4ed17a3ed6193a3e40ea4a3e3e16ca3d68f06
  | 7, 13 => 0xc9a188dec94b3507c86ad1b1c869666fc811cf34c7d25d98c7a95d8ec7a00fa9c6c1715cc5f81a96c538b4f6c528735bc51af397c5011c1cc4e997e3c4b22123c46ee917c4394845c427ab36c3e8ca5dc2463839c23e4c57c124079dc0a42101c06afee8c039d04abfaeaed7be189e95bdc3d337bd440303bd426507bd40faf0bd0b1536bcb359f3bcaef543bc8076ecbc646619bc45a1b8bc442b1abc31745dbc0ed958bba63012bb96df71bb92ffdfbaf833a1badcd94cba75dbadb9ef58b8b9de7689b9b1e844b9307575b92b8342b910f1a3b8f1fb70b8b571b5b8a560e0b8914088b869d37eb861733cb7e8f329b76db4b3b6c1aa33b6b2824bb68c0961
  | 7, 14 => 0xec0ea802ebc895efe8feffc1e8c15cd3e812b6f0e7f3e6d1e5a3d4dae59ed23ce50b4892e3587f8ee2d3b84ae21895b3e16b4a0ae131988ae074b2a9e06c2d80df575d0fdf567410de69b789de628d83ddecdfbcdc88c915dbaddb42dba43849db92a115db491bbbdae720f8da905ee0da80fdb6da6e2087da05e62fd98b1c08d94ef92cd8ff682ed871323ad841a0ced7f695f6d7b3785ad743b827d70e4c2ad5d8fcd0d5c79e67d5bfe599d5b5c8c5d5612559d508bacdd42e6faad32c1cb8d2eb84afd25f6007d226baa8d1b7a653d1a0a4ddd1960941d0b54e9fcfec0070cf55d13bceeaa4e5cd2bef0ecd185292cd17a587cb705d7fcb52294acaefa3eb
  | 7, 15 => 0xff576639ff2cda2afe4770cffd5bd256fc94a001fc4a8ea8fbe055a2fa593347fa2b653af9945c23f9586b22f892e2e9f7ddcddff7d692d8f71c5d18f6e01146f632c59df5c1e1c3f537094af424f299f40563c6f395392ff38f49c2f379ffa3f36248e1f345ed46f2e2dc54f2658af6f2486b57f140d8d8f1223340f11c57ebf10bb1f8efe5197aefc0bf40ee1cf646edcdaa5decfd2484ec475a7b
  | 8, 0 => 0x14332865141ef2651379cd9b132c00b913104e3e12db873b127c0d191211f22111d1d88811a2a76411675b7b0fc2884f0fbb5b380e92f28b0e43a6a20e417f3f0e3bbc5e0e01e1400de931140d7fac5e0d77857f0d3be56b0cfa1c960cd260b50cc041780c5fb4c20c3e92340bd7b74b0bd00dad0ba1486e0b92c6de0b82eccd0b2a6ba20b2993850a6ce5cb09c86712091b1b6908f86c73089539ba0872c606079868f00771061306b6973e05bdf1830577d0a305495f9e050a33670490464503cd63e20238056b020de1b8014df15e01045c7a00de250d00cd92f600c1da4c00bc760100b084d1008213cc00731478006abfe40046e71f00173af1000f2a58
  | 8, 1 => 0x25eba58a25998c78251dd746242c3cd82410105423d1d2f623cfd49523c969c6237879ae235b4fbf2342f58f231d76192300b10122eca22922e9eb6b22ae0416228e34cd2239d34321cbe984216ebe182163d27c2147529c207c9eca203da2e62017e1021ffc0e0f1f8c092d1f4f14e61f0a87241eb12ddc1e35f3271e32c8bd1e0782221d7eef7d1d6fc7331d2354dc1d1706e01d0dc18d1d068fc41cf87dfd1cd1a3d41c8b86661c8006ca1c7609331c59441b1bcc21c51b3864871b28d11a195342a318c00f921866b64a1792595d1775a5f617419b011722cc2d16c85a4d16358f38158ab62a14f566e3149f3611148bf6d11462bca9145f7d2214556bda
  | 8, 2 => 0x3cab3b713c8ff57a3c8c6c9d3c7b23013c184fef3c1289173bfdefc83bdf20f43b66303d3b38d1943ab3211d3a2fa8e239f6b438397e06f839126c7e384527ab383c67303827ee0d37b3d72f37a253e13797dc023751041d367185c235976d0c34d0a83334ce7dfc34a00cf7347c5318345f286033fc92fb334f47523324113b3211652731a832a431695f9d31608b22310c072831068c8b30fae6fb30dc582130c4797b30270e302fe0b9ca2f9ab8592f626d3d2e9f1a022e76dd162e61ab732e402b722cfe8baa2c91b97a2c89ff622c74526f2b8df1b82b4031802b3a2f9d2aedf6af2a9d5e432a60d84a29d4001429860cfb280a416127c86ce026090c95
  | 8, 3 => 0x59c56d2059868d98591d08e259122a2e580dde4e57edc10f57db691a577513cf563374075565c3965539458554d0b2f8546ba13c543b0203542423ce53f6f41853e07d8653cb4be3533f63ac533331dd531e003a52cf270751f39fd2519ed554514654295122e7134f82b7604ef289aa4ee2bc574cd27fc54c59d2854c58b0ad4c45d5dd4b1832bd4b11b40a4aad6eae4a7578f249e94c6949af714b496bcee648a9effc48938a1b472e7e7747283cfd46d85e8846332378462e98eb462b12df4510a4ff44e8257944890725431eface42c7cc4f42a55cae41a420be410dc2ff40c863e5406280f6405819523f1d96c23f16798a3e9dade73e3944cd3d70ba30
  | 8, 4 => 0x7179741c715c1a0770f3e5f970644b31705ab8816fb87c676e0c18906db70c7b6d257f696c9eb5a46c89e82c6c078e116bd1d05a6b98395b6b8e49d56aeaedb26a81586f6a19d39f69edbb7d68c0b16067daac3967c29c5a678dbf05677f119867624c8066c6fe0365266fab652528ee6502caa064b99d7b649c3670648737326410b2bd640412ce63d9eb8963b6c334638bafba6332ef676313027a630997f96303779762a76eed61d162b26190b62a617824c86105122060fb2eb9608ee398607c86715fab27c35f7d64a05f3bbf1d5edbf8195ebb67595d918e7d5ce442d45cdcb0da5c547b085b945d275b010d7c5ab618ce5a5e36e45a53c1d359da9ec3
  | 8, 5 => 0x8e5b58088cb9acb98c4c07cf8c1f5b428bdcf9e08b0ee97089b8d58988e3b4d68810e0768807629087aa9b618706f82d86e829598671ac5c865afeb98601903d85544cfb8514c83384abef3184677c8a83e2842f834016be8339980b82a0e4678193b2e781893f64811e8cb680cf09a47f99ef7f7f2258ab7e584fb77dec1d2a7dac4b4b7d51b0c97d458f287cf59f2c7c7bb2c47c05a95d7c03ef607b55b4627b493b557b2de5a37ae6790d7ad3bdb179c4b23d78c46d78788a64f7784884eb778056e977623a57773e5d8b771d45f776c3ecaf7561f683752b970374ec57d07492c59d743f0c27736897a972903af6725e3fe3723fed65721f221d71925a98
  | 8, 6 => 0xa92eeb01a9100cf8a874d702a856acc2a7ed4b39a7412e11a70358c4a6b9760fa69e6a00a670b501a5def07ca55cca38a46e416ba36c5929a315ebbba2f89961a28107a4a268a012a227ae5ca219cce5a1f99f92a1943298a0bf54d2a0a4390aa01209299ff6874a9fb5a3069fa6f5999f9478ea9f68a8679eff3b5c9ec092859e3c3a429e27089f9d90fc569d40370f9cfae44c9cd4a2cb9c8e39ce9c86e6679c76cc119c4f5c8e9c2d8d1f9bd99abe9b9120009b80417699fc660d99f946b399c0a154995c7e07994f1a6495341da394ca98ed93aecf219322a3da9275bb0c92575625913b6f8a91341b44911353a190034d1b8fc696028f63c2f08e844495
  | 8, 7 => 0xce2cc8fdce234b17cc8d94e3cc464840caa1a423c9fd13e2c9ca4098c99bcf93c95bff45c8e7d80ac8770a04c85ea5f9c81fd3d7c81f031ec6b6a2edc404dde1c3a2b42bc31187b3c2dc83ecc2c75249c26c78aac26484bcc1b73913c1965639c149ce2ac0efa638bfe9b94bbfd55b2dbf90143abf48148cbed9bcd6be0d633fbd392e7ebd0f9ed7bb7ddf0abb477f8abb354a2ebac8c868bac7849db9e80642b9e25203b9b116d9b8f31f33b8e4649cb8c595c8b68033b8b5f3f617b5d464eeb4cd6360b47e50d6b42bd361b42017b7b3ede505b340995cb2c8d7a1b1eed1ecb06ec013b035bc26aee2f3eeade15bcfacb235f3aba741d7ab887303aab81ef7
  | 8, 8 => 0xf410ce99f40d7125f3dacbb1f39b6382f38e5f5bf20c0586f12580fbee1bda18ede0aa74ed71a877ed335ecbeb83b444eb391cdaeb1b118eea3d7e83e9763f82e89cf02be85aecb9e8160beee7d16286e70ad7efe6e2a323e6ca4e6ce66e16dbe5ccaf69e53efb9de491aff4e45ec6a2e4435d46e3e85e36e396119de3016284e2d24b33e2a2ceeee1f58345e0c0605de0152f3adfdc89dbde2c994eddab8c32dd84ae39dc480f84db52d591da943fc1da41b0e6d9fce9a7d9cab7a8d9a671bad8327811d7852c68d73a36a7d6641e43d6622fb0d64eeca0d477408fd3833d98d279f976d17670d6d09d23cad019a6b1d004750ecfdf21a2cf7084efcf511c5e
  | 8, 9 => 0xfffe3a8aff29201cff10122afef4bc78fe62c681fe49a1c1fda2f005fc4a8ea8f7b9b46cf76ff88df63adbedf5c1e1c3f57eb712f4babcce
  | 9, 0 => 0xf8a07337f7c0f4dcf5c1e1c3e6e8fb92e49264a9e059f63ec8e7d80ab8bf67a7af6b4932a85a4709a1649e549ed41d5397b38d5d979e5bba95c6afa98aab6e5f807e4b48805f7c747c18378277cfa2d2757b427b672e5f966151ff5460f664b360d99f9b5b48b5cd5152bc354faac7224d9b76e9448f85d842e3220139d9d411388dcca531b3ba4b29120b7428166d1d2675dec51c0587e8154374e006716fb106379493
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x61081204
  | 5, 0 => 0x1022098420481702a210210440201c0908409441008031820901e1081204
  | 6, 0 => 0xc40824078d1008170840902e30412030000000b8d1008130a6010090440205c88804078c10480f1a2010264440202c40824058c104803126010162041204000000078d20080c0040882e1081205c68804084110081082201020000000300000009891008172820901e2002204000000060000000f100110280000002000000040000001b182090090440203000000058d100817202090200041105c40824058910080f2020902904402040000000584204814000000100000004c408240990104813102090100000002c408240a000000131020902e2041204c408240600000000000000100040100c21024080000000c0000002e0484204
  | 6, 1 => 0xa0000000f2220101e4041204000000018810480b1220102620412052088040800000014000000180000002000000040000001720209021044020120880402000000050820102e2041205c210240991100808822010290440200409004098c1048080000002000411050000000d8c10480b1a2010264440202c40044098810480b22201008000000300000006411008171a2010280000003000000098d100817182090180000002c810240988104813102090200000006c68804098d1008150240102000000060000000d9110080c822010100000004c68804098c10480b20209020000000200000000812008148220101e4440202
  | 6, 2 => 0x60000000c002088210440202c808240800000013102090280000003c48804080000000c00000031044020420880404411008140000001624402050000000c4110081000420820000000200000007842048100000001904402040008220b8d100804000000300000001c4082409842048132020902e3440205ca0824060000000800000008000000600000005880088148220100000000060000000000000008822010100000001c408240800000018000000280000005c210240b853008048220102204802042088040000210413182090080081105c4880404411008171020901e34402050008220800000014000000310440201
  | 6, 3 => 0x59110080b0242102000000012088040181210813084090210440201c81024080000001000000016504120342908408411008140000000904402030008220200100400822010000041105000000040000000c000000180084105c8880404001044131a20102644402010000000c000000100000001800000022088040a4110080b1001102e3480201c48804000000000f084090200000002c810240b8d1008131a2010290440200c21024099110080f102090200000005420804080000000b282090180000002000000018d100810822010180000001c4082408411008140000000000811040000000d89300808822010262406204
  | 6, 4 => 0x13084090200000000
  | 7, 0 => 0xc40824021a3008080020082320c020100082202000184140001082800c0103620804058d200800000308282806201000042080001840f1a20100e3041202000000078c1048000000002320c02000000000581018800000000263041200c88804039110080400400828000a1020d10040400310403026210164440202001802058c104800002088200000006c80824018400880800070816444020100000004000284100020882000061030018820588018808000000221040203c29804018c210808002008200000002c28044018400880b122010080000006000000024110080718201018008510505004402000000171001101624c0200
  | 7, 1 => 0xc208000000100001082e4440201208804000000000c0000001614c020100004204002004100000002800021046418040600000018000000300000002000000059110080b0262100e2040201c888040200028410000000080041104c4082400000000180000002800c4102c608240000018410004208200041104001082098d1008030a6010180041104c608240400104414000000363041202030044040020040c8220101104402012088040b8c1008080020882e4041200000000039110080c006208180002105000000064110080b1a40100800401040000000d881048000000001800000010008220b85200803102090100085105
  | 7, 2 => 0xc000000031a20102310c020300080200000000143440100000000050000000884200808000000100000004c29004059110080b10209016404120000108208411008008220100634402030000000d8c20080c000508100006104c4080400000000100000003604062000001420b8c1048000040082b1040201c808240000018410342010164440202000000061a320800822010063084200000000081a31080318209008000000600082208001004131a20100800000050008220200000014002088210440202c600c40789100808344010080040101c28044018810480b184210100002102c608240000210410346410106841202
  | 7, 3 => 0x1082061a3108080020881b1040202c6082404002104048220100000000060000000841100804344010180002100001802078001880f1820100630412000008020188104804140110100040105208804041a2108031020900800000060000c2080000001b0a6010000000005c61004000000000f102090000000002c000c4018810080f1842100800021040d18040000204413222010100000001000000081a32080508201008004110400004209891008031820901000061040500c4060031040c0000001e3041202c608240381310808822010000081104001802058c10480b0242100310402000000c2058c0188080020882e14c8202
  | 7, 4 => 0xc00008407202090002802202c40824000032040718401010008010300000003881048000000001800811050010820a1a100800000000180080105c099040000000004000508000041104c000c40400008414000000260484200000000021a21080c000108190440202208804019110080c0000002800000040d1804018c104803222010100000001c600c403911008040000000e2041202c610840200000008822010160484200c888040390104800000308010440201000042000000000c0000002800c8100000000080001840c140310163084200641004040032040b1820900620412020d1904018c1008000020882e2440201
  | 7, 5 => 0x108208002004130a64100000841040000c2058800880000000009044020000000004001004081401100620412012088040188008803182090000000001c6082403881048000000000620412020500c402c8200807026410160484200c808240a00210417282090163002201c2990400000284040000002000841030008020a4110080400000028000000200180204000000080003082000801040d080400000000100064083000061020008020800300404000000300040102c61084060020040b180310010440205050044021a32080c00420820000610320880402841008088220101e4440202c48804018810480b18209000000a104
  | 7, 6 => 0x20880404003104180000001e2041202c2804405911008088220100800801040500c4019010481400000028000000400000007901048100020081e2041200c8880402000184100020881000411050000000c0a01880b1820900310c02000d080401881008058860100630412020500c400000084131020900000000000019020000008413126010180002104ca0824058c10080f1803101800000060000000441100817182090080000004c40824058001880482201020004110500080208002004101401100000021020008020b8101880c00010816148020200190205880188031220100e30412000018020588104800140110161002200
  | 7, 7 => 0xc20b84008803102090080006104ca0824058810480c00010820000000000004207852008043420900620412042088040200000017222010102806203c80824000000000000030816404120500000004411008031820900e1002200c4082404002104143420101e304120200100208000000180000001e00062030d08240241100808000000100000004c69004040001840c0000001e04c82010008220a0600880302031016304120220880400002004148220102800000030008020a0000840c140110180002102000042044110080f102090160006200c40824018930080c0020882e2440203c408240000000003282090100006104
  | 7, 8 => 0xc68804080010040b2820901e4440201000822098d1008140040882000000060d10040641100804000000000000003c29904058d20080590401000000000207014400c830080f0203100e3041201000000000021040f2220101000811050000c2081a21080b102090063480201c40804078910080b22201018004010400080200001044171003101e14c02030008020585008804000000200000003420804000010441400208826204120100000009881048170a0110163080203c6100401813208040040082600062030008020b88104800000708180000005c099040181210809886010000006104c808240189100803182090110440200
  | 7, 9 => 0x8020600210408000308001802201000000001a21080b0a01101904402010010820b911008071001101104402010001420a00000014000000180041104c6082400000184080000000000000000010020841100808004008200000004001022080000000b202090010440203000000040000840b1020901e3041201c09084058d2008030a60101000c8103c610840400000018000000300080105c8880402000000180000003068412000000000b81018803182090000002102c608240000104405906010110440200c608240400018414822010100000005208804021a1008088220100e3041200c280440191100807026410190440202
  | 7, 10 => 0x70144020001840c0020882e30412020000000c00310408344210080006105000000040000000b100310000040104c8880402000000100040882e44402020008220041100800342010100084105000000099010480302641010004010000000000000000188220101000c01010000c2098c104804004088280000001c688040984008803024210080006101000000038c104805082010063041202001082058c100804000000300000004000000058c10480322201010000000662080402000084108220100e24c0200c690040600210410000000000006102c080c4078c10480f102090262440203c608240000300403182010100085104
  | 7, 11 => 0x4001004000020080644402020000000c000084140040882310c0202c080c40000000004000308180000001208804038001880b0242101e30842020d080402411008040001082000000010d190404000000140c01101868c820320880400000000080064081e1002202c4880405853208080020082e2002202000000020000000c822010180000005000000041a2108019060100000801040000000c0a01880b1020901000000030000000c000184100020882e444020100082206000000180000002e3041202c298040000000017126010100002104000822059110080c8220101028022020000000041100808000000060484200
  | 7, 12 => 0xc00018400000000310440200c80824001a10080c0040082e3080202c8082400c43008040003081800411020000000000008403122010100000004208804040000000b0a0110110440200000000080000840000400818684120200000000411008030801100e4440202c2990403880088040000003000000030000000d84008808002088262002202000000060020441400400826504120200000001881048100c01101000411042088040400000018342010063040202420804061a21080c0000000000000054210040581320800002008200000005000000059110080b2220100800000000000000c00028410000000362041204
  | 7, 13 => 0x42098d200808000000281802200000042040000001b1840100904402000300440441100808002008063084200c200440600210404002008181802200c29904078800880c3464100104402000d0824020002840c3420900000000060000c204000184048220100800c81020000000c002104118860100604062020000420a00000008002088190440202000802080000000000010818000000007014404060088040064081e204120100108200411008072220100800021010300440400000004822010064440201000000078500880b1a2010206840200001022081a104808822010000000004c200440185320800344010162002200
  | 7, 14 => 0xc206411008030a011006444020100014207800188001c05101e44402010008020400000010342090180002103001902060a0188000000001800401040000000a000000080000002630802030000000a000000181c05100000000010d08040200104414140110000084104c8082400411008001c0510100041102000822081a10480c000308180000004070144018c1048048220100e50412032088040400000008000000163084200c688040a41100803222010180000006c080c4060600880c000108180002104000042044110080f184010000006104c88804040e028804000000364041200c0990404000000183420900310c0203
  | 7, 15 => 0x19110080c0000001800c8102c000c40000000018000308000041103001082084110080c00000008000a1040000c20590104810822010090440202000042040032040800000000684120000000006000000100000003604c82000000000791100807202090064041200208804080000840b2020900000811050000000a0010040318209008000000620880404411008000042082e2440205
  | 8, 0 => 0x188204000000100005080000c41020000000400104410000000200040101000142040031040000000028000a1000008020000104408002088000002104001802040030040400010800000210000000008000000140003081000c81000000c202002104140020880000021020000000a00200400006408080040100001902040010041400620808000210000190200001004080062081000021040000c20a0010040400050808000000400108204000000100005080000801000000000800000010000708000002105000802080000001400000028000e100000042020001840800030800000000500180202000184000000001800c8101
  | 8, 1 => 0x6000184040040082800401010000000a002104000060081000401010010820a0000840400030800000a1010001420a002004000020081000000040000c20400310400000000200041101000802020021040800000020000210000188200003104040000002800021010000c200000184140040081000021010000000800008404000508180002101000000040020041000010828000210000000008000000100003081000c81010000000a000184100001080800c4100000000080000840000010828004110200004206001044000020881000c810300004204000000100040080000401000000c20800310404000000300080101
  | 8, 2 => 0x42000020040000010810008410100108202002004080000002800000040000000a0021040800000010004110000014204003004080000002800021040000c2040010440800030808000a1000000000800018404000308100041100000000060000001400620800000000500108200000084080064081000c410200000008000084000001080800401010000000a000084040064080000c01010000000a000084080060080800061010001c2020001840400208810004110100180200000184000003080800411020000c206003104000020081800000040000000a000084000042080800801000001c20200210400004008280000001
  | 8, 3 => 0x142020000001400600800000000500190200000284080003080000c01020000c2040030040000400808004110100004204001004040003080000801020000420400008404002008080000005001902020000001400010810004010000190204003104000020880000c0102000822020002840400600808000000400000008000184040003080000c010000000008000000100042080800061000010820800038408002008100000002000042020000000c0020880000c81010000420400018404000308000080101000000040002840000600800000000100100200000184000060080000411000000c20000008404002008100084101
  | 8, 4 => 0x8001004080001080000061020000000a001004040020080000061010008220a001044100042080800000030000000a000084000042080800c810000014200000084080042080000c01010000c202000184040003080800061010000c20a0001840400030800000000000080200000184040003081800021000000000000000014006408000040100000142040000000800600818004110100004200000000100003081800000040000420200000018000508000084102000042020010441400420810008410400004200000000000001081000c810200080204000000100000000800021000000c2040000001000640800000a102
  | 8, 5 => 0xc204001004100003080000401010000c2080002841400010800000000200004204002104040020880000061000000c2040010040c00420800000210000000008000084140001082000000050000000a000184040003080000061040000c2000000000400600808000000200180204003204080003081000c8100000822020000001000600800000210100080200002104000003080000411000000420000008408000508000040102000822040010040000030800008410200000000000084080003080000411000008220a003204080042081000021000008220400320400000000200006102001082000000840000000020000a100
  | 8, 6 => 0x180204000284040000002000000040000c2040010041000640808000a1000018020000000000000308080006100001082020010440000010808004010200014200003204040005082800061020000420200000018000108000040100001902000002840800030808000610100004202003004040001080800841030000c20400018404006008100000006000822020000001000000000000210000004200000184080001082800c810000000004000000140001081000061030000000600008404000000280084100001082000000840c0042081000c010100080202000000100003080800841000000c20000104404002088080041102
  | 8, 7 => 0x42040021040400200810000000600000008001004000000002800c01000000c2020000001400208810000a101001802040001840000400800000610400000006000084040020081000401010019020000008404006408080000000000042040010040800000028004110100000008000184000020880800000010008220000200414006408100084102000000060001841000050808000a102000000040030040c004208000002100000042040001840800030800004010100004202000084100003080000c810100004204003204080020881000021000000000a000084080003080000021000008020200100400002008100006102
  | 8, 8 => 0x8020a00320400000508100002102001802020010440c0001080000061000000420400018404006408100000001000142020001840000050808004010000014200000000140020880000021000000c20000018400000108000041102000000020000840400640808004110000004202001004000064080800000030000000c000084000064080000021000000c2040000000c0005081000000050000c200000000040020880800401000000c2040031040400010810004110000004204003204080001080000061020000000a0001840400030810004010000000000001044080020880000021020000420200320404000308280041100
  | 8, 9 => 0x100006101000042000000840800640800000610200080200000184000020880800061000000000c00000000002088000002100
  | 9, 0 => 0x10000000400000000000000080000000000000000000001400000000000000000000000000000080000000000000020000000200000008000000080000000000000040000001000000010000000000000002000000040000000800000050000000600000000000000100000000000000020000000000000000000000000000004000000040000000800000000000000400000010000000100000001
  | _, _ => 0
def widthAt : Nat → Nat
  | 2 => 28
  | 3 => 36
  | 4 => 44
  | 5 => 52
  | 6 => 60
  | 7 => 68
  | 8 => 76
  | 9 => 68
  | 10 => 60
  | _ => 0
def NN : Nat → Nat
  | 2 => 1
  | 3 => 3
  | 4 => 20
  | 5 => 105
  | 6 => 315
  | 7 => 197
  | 8 => 105
  | 9 => 10
  | 10 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 1
  | 5 => 8
  | 6 => 259
  | 7 => 999
  | 8 => 590
  | 9 => 41
  | _ => 0
def facts : List SliceFact := [(Restriction6.dom, Restriction6.roots, Restriction6.goal, 9), (Restriction8.dom, Restriction8.roots, Restriction8.goal, 9), (Restriction9.dom, Restriction9.roots, Restriction9.goal, 9), (Restriction10.dom, Restriction10.roots, Restriction10.goal, 9), (Restriction15.dom, Restriction15.roots, Restriction15.goal, 8), (Restriction16.dom, Restriction16.roots, Restriction16.goal, 8), (Restriction18.dom, Restriction18.roots, Restriction18.goal, 6)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 205, 8, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xf000f000f000f000f000f000f000f0, 4)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction6.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction8.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction9.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction10.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction15.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction16.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction18.lower⟩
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
private theorem tagChecked_204 : ∀ i, 204 ≤ i → i < 205 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 1 204 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 205 → dat.tagsOK i = true := (range_split (range_split (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 tagChecked_36)) (range_split (range_split tagChecked_48 tagChecked_60) (range_split tagChecked_72 (range_split tagChecked_84 tagChecked_96)))) (range_split (range_split (range_split tagChecked_108 tagChecked_120) (range_split tagChecked_132 tagChecked_144)) (range_split (range_split tagChecked_156 tagChecked_168) (range_split tagChecked_180 (range_split tagChecked_192 tagChecked_204)))))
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
private theorem z4_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_12 : ∀ i, 12 ≤ i → i < 20 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 8 12 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 20 → dat.check 4 i = true := (range_split z4_0 z4_12)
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 105 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 9 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 105 → dat.check 5 i = true := (range_split (range_split (range_split z5_0 z5_12) (range_split z5_24 z5_36)) (range_split (range_split z5_48 z5_60) (range_split z5_72 (range_split z5_84 z5_96))))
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
private theorem z6_312 : ∀ i, 312 ≤ i → i < 315 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 3 312 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 315 → dat.check 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_12 z6_24)) (range_split z6_36 (range_split z6_48 z6_60))) (range_split (range_split z6_72 (range_split z6_84 z6_96)) (range_split (range_split z6_108 z6_120) (range_split z6_132 z6_144)))) (range_split (range_split (range_split z6_156 (range_split z6_168 z6_180)) (range_split (range_split z6_192 z6_204) (range_split z6_216 z6_228))) (range_split (range_split z6_240 (range_split z6_252 z6_264)) (range_split (range_split z6_276 z6_288) (range_split z6_300 z6_312)))))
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
private theorem z7_192 : ∀ i, 192 ≤ i → i < 197 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 5 192 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 197 → dat.check 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_12) (range_split z7_24 z7_36)) (range_split (range_split z7_48 z7_60) (range_split z7_72 z7_84))) (range_split (range_split (range_split z7_96 z7_108) (range_split z7_120 z7_132)) (range_split (range_split z7_144 z7_156) (range_split z7_168 (range_split z7_180 z7_192)))))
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
private theorem z8_96 : ∀ i, 96 ≤ i → i < 105 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 9 96 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 105 → dat.check 8 i = true := (range_split (range_split (range_split z8_0 z8_12) (range_split z8_24 z8_36)) (range_split (range_split z8_48 z8_60) (range_split z8_72 (range_split z8_84 z8_96))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 10 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 10 0 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 10 → dat.check 9 i = true := z9_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 10 i = true :=
  span_ok (by decide +kernel : span (dat.check 10) 1 0 = true)
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → dat.check 10 i = true := z10_0
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, dat.check s i = true := by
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
def target (x : Fin 7 → Bool) : Bool := (311926800946425446298666568584683751560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [3, 1]⟩, ⟨.and, [10, 2]⟩, ⟨.and, [8, 12]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [15, 0]⟩, ⟨.and, [16, 11]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_114695

theorem PEqualNP.Outside.L_meta_114695 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 311926800946425446298666568584683751560 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 311926800946425446298666568584683751560 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 311926800946425446298666568584683751560 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (311926800946425446298666568584683751560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_114695.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [3, 1]⟩, ⟨.and, [10, 2]⟩, ⟨.and, [8, 12]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [15, 0]⟩, ⟨.and, [16, 11]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
