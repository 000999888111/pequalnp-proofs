import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_104013__k11_aux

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
def dom : Nat := 0x4400440000000000440044
def goal : Nat := 0x4400400000000000400000
def roots : List Nat := [320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (6, 22), (6, 70), (18, 22), (18, 82), (66, 70), (66, 82), (2, 22), (2, 70), (2, 82), (6, 86), (18, 86), (66, 86),
  (2, 86)]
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
def dom : Nat := 0x440044004400440044004400440044
def goal : Nat := 0x440040004400400044000000400000
def roots : List Nat := [320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(353081573895419248734170701849690112, 18, 50)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction1
namespace Restriction2
def dom : Nat := 0x444444440000000044444444
def goal : Nat := 0x444444400000000040404000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(21045301788772299810300511232, 6, 14)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction2
namespace Restriction3
def dom : Nat := 0x4444000000000000444400000000
def goal : Nat := 0x4440000000000000400000000000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (38, 46), (38, 102), (42, 46), (42, 106), (98, 102), (98, 106), (34, 46), (34, 102), (34, 106), (38, 110), (42, 110), (98, 110),
  (34, 110)]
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
def dom : Nat := 0x44444444000000004444444400000000
def goal : Nat := 0x44444440000000004444400000000000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(90740579899754647641118010542445821952, 34, 50)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction3.lower)
end Restriction4
namespace Restriction5
def dom : Nat := 0x4040404040404040404040404040404
def goal : Nat := 0x4040400040404000404000000000000
def roots : List Nat := [338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (10, 74), (18, 50), (18, 82), (26, 58), (26, 90), (34, 50), (42, 58), (42, 106), (66, 74), (66, 82), (98, 106), (98, 114),
  (2, 50), (2, 58), (2, 74), (2, 82), (2, 90), (2, 106), (2, 114), (10, 122), (18, 122), (26, 122), (34, 122), (42, 122),
  (66, 122), (98, 122), (2, 122)]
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
def dom : Nat := 0x44440000000000004444
def goal : Nat := 0x44400000000000004000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xff000000ff000000ff000000ff00, 8)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction0.lower
end Restriction6
namespace Restriction7
def dom : Nat := 0x44444444444444444444444444444444
def goal : Nat := 0x44444440444444404444400040404000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (6, 14), (6, 22), (6, 70), (10, 14), (10, 74), (18, 22), (18, 50), (18, 82), (26, 30), (26, 58), (26, 90), (34, 50),
  (38, 46), (38, 54), (38, 102), (42, 46), (42, 58), (42, 106), (66, 70), (66, 74), (66, 82), (98, 102), (98, 106), (98, 114),
  (2, 14), (2, 22), (2, 30), (2, 46), (2, 50), (2, 54), (2, 58), (2, 70), (2, 74), (2, 82), (2, 90), (2, 102),
  (2, 106), (2, 114), (6, 126), (10, 126), (18, 126), (26, 126), (34, 126), (38, 126), (42, 126), (66, 126), (98, 126), (2, 126)]
def dictW : Nat → Nat
  | 0 => 0x1111111111111111101010101010101022222222222222220000000000000000444444440000000044444444000000008888000088880000888800008888000110011001100110011001100110011002020202020202020202020202020202004040404040404040404040404040404
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x300000007e0128000038718084000007007f7bfffff8ff8
  | 1 => 0x684000fc7007600000fc00005c0000e3f800
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xffe676912fe2ffd54d4b9719ffc8af24f12f003750db0ed0
  | 1 => 0xffffaffef5bfffff80fe4494fff878e3fa40
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 5, 0 => 0xd6345858d05
  | 6, 0 => 0x58d15
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 5, 0 => 0xf1022370524a7bdc
  | 6, 0 => 0xe3eae80f
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xf0d56a6fe3eae80fde58c3124184b9ad
  | 5, 0 => 0xfc309902f299515fefa137aee3eae80fde33949fde0f9283b7b51b67b77f18869ad223078a0db33d77c65956743dd5ee6ec2a8a2499233473f46ef5b3d25eaba39a0bb84315051c829986e832584b0a513534d650fd62fcd0e8349ec080631f4
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x1a
  | 5, 0 => 0x2c02088e0841040322
  | _, _ => 0
def widthAt : Nat → Nat
  | 5 => 22
  | 6 => 19
  | _ => 0
def NN : Nat → Nat
  | 5 => 2
  | 6 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 4
  | 5 => 24
  | _ => 0
def facts : List SliceFact := [(Restriction1.dom, Restriction1.roots, Restriction1.goal, 5), (Restriction2.dom, Restriction2.roots, Restriction2.goal, 5), (Restriction4.dom, Restriction4.roots, Restriction4.goal, 5), (Restriction5.dom, Restriction5.roots, Restriction5.goal, 4), (Restriction6.dom, Restriction6.roots, Restriction6.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 7, 3, 127, widthAt, 3, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xf0f0f0f0f0f0f0f0, 60)]], false⟩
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
private theorem tagChecked_0 : ∀ i, 0 ≤ i → i < 7 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 7 0 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 7 → dat.tagsOK i = true := tagChecked_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 2 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 2 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → dat.check 5 i = true := z5_0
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
end Restriction7
namespace Restriction8
def dom : Nat := 0x505050500000000050505050
def goal : Nat := 0x504050400000000040404000
def roots : List Nat := [272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xf000f000f000f000f000f000f000f0, 4), (0xff00ff0000000000ff00ff00, 24), (0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction1.lower
end Restriction8
namespace Restriction9
def dom : Nat := 0x50505050000000005050505000000000
def goal : Nat := 0x50505040000000005050400000000000
def roots : List Nat := [272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction4.lower
end Restriction9
namespace Restriction10
def dom : Nat := 0x500050005000500050005000500050
def goal : Nat := 0x500040004000400050000000400000
def roots : List Nat := [272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xf000f000f000f000f000f000f000f0, 4), (0xff00ff0000000000ff00ff00, 24), (0xffff000000000000ffff0000, 16), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction5.lower
end Restriction10
namespace Restriction11
def dom : Nat := 0x50500000000000005050
def goal : Nat := 0x50400000000000004000
def roots : List Nat := [272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xff000000ff000000ff000000ff00, 8)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction0.lower
end Restriction11
namespace Restriction12
def dom : Nat := 0x5050505050505050
def goal : Nat := 0x5050400040404000
def roots : List Nat := [272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xf0f0f0f0f0f0f0f0, 60)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction5.lower
end Restriction12
namespace Restriction13
def dom : Nat := 0x50505050505050505050505050505050
def goal : Nat := 0x50505040504050405050400040404000
def roots : List Nat := [272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (6, 14), (6, 22), (6, 70), (12, 14), (12, 76), (20, 22), (20, 52), (28, 30), (28, 60), (28, 92), (36, 52), (38, 46),
  (38, 54), (38, 102), (44, 46), (44, 60), (44, 108), (68, 70), (68, 76), (84, 86), (84, 92), (84, 116), (100, 102), (100, 108),
  (100, 116), (4, 14), (4, 22), (4, 30), (4, 46), (4, 52), (4, 54), (4, 60), (4, 70), (4, 76), (4, 86), (4, 92),
  (4, 102), (4, 108), (4, 116), (6, 126), (12, 126), (20, 126), (28, 126), (36, 126), (38, 126), (44, 126), (68, 126), (84, 126),
  (100, 126), (4, 126)]
def dictW : Nat → Nat
  | 0 => 0xa0a0a0a0a0a0a0a0000000000000000141414140000000014141414000000002828000028280000282800002828000050405040504050405040504050405040a000a000a000a000a000a000a000a00101010101010101010101010101010100808080808080808080808080808080800000000000000005050505050505050
  | 1 => 0x50505050505050505000500050005000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x940000070e60108000003807fbdffffff1fe23ffffe01ffff
  | 1 => 0x7000007f80001380001c1fc002180000e00f8035800001fb9f
  | 2 => 0x1e50001ffc398
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xffeaa6a572e67ff955e4a78af001aa86d61d400000fe00ddeb
  | 1 => 0xffffc07fc8853fff0f1e1fd40fff33b4e25f8bffbfdedffbbf
  | 2 => 0x3ffff9bffeb9d
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 5, 0 => 0x7653158765326765432676532160653205
  | 6, 0 => 0x765325
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 5, 0 => 0xdb2fa9917adbdd332da29d9b12f2e0f20d854483
  | 6, 0 => 0xae462494
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xf0b56d4fcc099565ae4624945d4442ba188e3d76
  | 5, 0 => 0xc5e65c92b426a0edae4624948b24dddd85bda7e9745045bb713aa6d970eb827469f3c90360ca2c3a5963f23957ca02af5702a87e507608f34318c64735feac932c09b2d920f9321b10a50ed40347cc28
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x2410
  | 5, 0 => 0x6c0694600440600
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
def facts : List SliceFact := [(Restriction8.dom, Restriction8.roots, Restriction8.goal, 5), (Restriction9.dom, Restriction9.roots, Restriction9.goal, 5), (Restriction10.dom, Restriction10.roots, Restriction10.goal, 4), (Restriction11.dom, Restriction11.roots, Restriction11.goal, 4), (Restriction12.dom, Restriction12.roots, Restriction12.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 9, 4, 127, widthAt, 3, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xff00ff00ff00ff00, 56)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction8.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction9.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction10.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction11.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction12.lower⟩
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
end Restriction13
namespace Restriction14
def dom : Nat := 0x5500550000000000550055
def goal : Nat := 0x4400400000000000400000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(82208210112391796133986372, 20, 22)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction14
namespace Restriction15
def dom : Nat := 0x550055005500550000000000000000
def goal : Nat := 0x550040004400400000000000000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xcccccccccccccccc, 62), (0xf000f000f000f000f000f000f000f0, 4)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction5.lower
end Restriction15
namespace Restriction16
def dom : Nat := 0x550055005500550055005500550055
def goal : Nat := 0x550040004400400055000000400000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (6, 22), (6, 70), (16, 48), (18, 22), (18, 50), (18, 82), (20, 22), (20, 52), (32, 48), (34, 50), (36, 52), (38, 54),
  (38, 102), (66, 70), (66, 82), (68, 70), (80, 82), (80, 112), (84, 86), (84, 116), (96, 112), (98, 102), (98, 114), (100, 102),
  (100, 116), (0, 22), (0, 48), (0, 50), (0, 52), (0, 54), (0, 70), (0, 82), (0, 86), (0, 102), (0, 112), (0, 114),
  (0, 116), (6, 118), (16, 118), (18, 118), (20, 118), (32, 118), (34, 118), (36, 118), (38, 118), (66, 118), (68, 118), (80, 118),
  (84, 118), (96, 118), (98, 118), (100, 118), (0, 118)]
def dictW : Nat → Nat
  | 0 => 0xaa00aa0000000000aa00aa0000000154000001540000015400000154000280028002800280028002800280028500050005000500000000000000000a0000000a0000000a0000000a0000110011001100110011001100110011028002800280028002800280028002800055000000550000005500000055
  | 1 => 0x2a802a802a802a8000000000000000550055000000550055005500000055
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x80800006006010d2800181e8eed4dbffce6c679e7e3ffff0ff03
  | 1 => 0x70f0000f80f80060700003c03f12b2400319398694000018c8000
  | 2 => 0x1fc00003ffc001e7e3ffff0ff03
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xffff899860664ffffafab97e9ec0001918a686680000240a0b002
  | 1 => 0xfffff1efd0fca7ffff6fd7d3ff7fffe6e7597997ffff341acb002
  | 2 => 0x3fffff83ffe045ffffe7dfabf96
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 4, 0 => 0x986525
  | 5, 0 => 0x97654269765326976520609752050976215
  | 6, 0 => 0x976525
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 4, 0 => 0xd2cd0cce
  | 5, 0 => 0xb1d2118c839d036f5824a3832a0a2caf0c4d79d8
  | 6, 0 => 0x7deda026
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0x7deda02658f8c4484ccec4493d391ae7
  | 5, 0 => 0xecbf33dae9dc7182d8cea3f2d53f2848b72ceaa3b2ae5e149945f7e37deda0267d729ca65bb54e8459385e6053f81adb4b9a165544db543f2b4867a9281224c52703867526c9db1a21a65fba0df02c45
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x3a
  | 5, 0 => 0x4058004652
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
def facts : List SliceFact := [(Restriction1.dom, Restriction1.roots, Restriction1.goal, 5), (Restriction14.dom, Restriction14.roots, Restriction14.goal, 5), (Restriction10.dom, Restriction10.roots, Restriction10.goal, 4), (Restriction15.dom, Restriction15.roots, Restriction15.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 10, 4, 119, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xf0f0f0f0f0f0f0f0, 60)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction1.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction14.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction10.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction15.lower⟩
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
end Restriction16
namespace Restriction17
def dom : Nat := 0x55550000000000005555
def goal : Nat := 0x55400000000000004000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(322375299432148124058692, 12, 14)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction6.lower)
end Restriction17
namespace Restriction18
def dom : Nat := 0x555555550000000055555555
def goal : Nat := 0x554455400000000040404000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (6, 14), (6, 22), (6, 70), (8, 72), (10, 14), (10, 74), (12, 14), (12, 76), (18, 22), (18, 82), (20, 22), (24, 88),
  (26, 30), (26, 90), (28, 30), (28, 92), (64, 72), (66, 70), (66, 74), (66, 82), (68, 70), (68, 76), (80, 82), (80, 88),
  (84, 86), (84, 92), (0, 14), (0, 22), (0, 30), (0, 70), (0, 72), (0, 74), (0, 76), (0, 82), (0, 86), (0, 88),
  (0, 90), (0, 92), (6, 94), (8, 94), (10, 94), (12, 94), (18, 94), (20, 94), (24, 94), (26, 94), (28, 94), (64, 94),
  (66, 94), (68, 94), (80, 94), (84, 94), (0, 94)]
def dictW : Nat → Nat
  | 0 => 0x2aaaaaaa8000000000000000555500000000000055550000aa00aa0000000000aa00aa0141414140000000014141414222222220000000022222222000000000000000055555555
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x39c000007c7c2929000cc3131c24a80001c666f07ffffc00ffff
  | 1 => 0x1f000007fe0000c7c0003c0ff00
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xffffceb52fc7cffff94fccb575ffffad7abceeee000001c005553
  | 1 => 0x3fffffc7ff5559ffffe1bc8ff02
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 5, 0 => 0x11a216c6886
  | 6, 0 => 0x58d15
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 5, 0 => 0xddf1629c23bfa160
  | 6, 0 => 0xcd1bbf51
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xcd1bbf51
  | 5, 0 => 0xff5967d4ff19f37bf79822c6f18c0fcfee7ff0dde566d1e6d890fc41d7f943c1d3f77d92cd1bbf51c56b4917bfa2ed89ab561c9fa2abf3f2990300e98f7e85658d8050d87a7686d479c8ddc77987cf6173fe0edb6bdf16ad4e72e7724180a2483e3ae1b339bc79fc3387a3c0327eee7c2ff8e66b20f47525082155630715d040
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0xa8708093e1467044
  | _, _ => 0
def widthAt : Nat → Nat
  | 5 => 22
  | 6 => 19
  | _ => 0
def NN : Nat → Nat
  | 5 => 2
  | 6 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 1
  | 5 => 32
  | _ => 0
def facts : List SliceFact := [(Restriction2.dom, Restriction2.roots, Restriction2.goal, 5), (Restriction8.dom, Restriction8.roots, Restriction8.goal, 5), (Restriction14.dom, Restriction14.roots, Restriction14.goal, 5), (Restriction17.dom, Restriction17.roots, Restriction17.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 6, 3, 95, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction2.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction8.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction14.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction17.lower⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_0 : ∀ i, 0 ≤ i → i < 6 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 6 0 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 6 → dat.tagsOK i = true := tagChecked_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 2 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 2 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → dat.check 5 i = true := z5_0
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
end Restriction18
namespace Restriction19
def dom : Nat := 0x55555555000000005555555500000000
def goal : Nat := 0x55555540000000005555400000000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(90741964491122746924681870375370358784, 44, 46)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction4.lower)
end Restriction19
namespace Restriction20
def dom : Nat := 0x5050505050505050505050505050505
def goal : Nat := 0x5050500050405000505000000000000
def roots : List Nat := [272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(5337762618367662171974503645988520964, 80, 82)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction5.lower)
end Restriction20
namespace Restriction21
def dom : Nat := 0x555500000000000055550000
def goal : Nat := 0x554400000000000040400000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xcccc0000cccc0000cccc0000cccc, 14), (0xf0f0f0f000000000f0f0f0f0, 28), (0xff00ff0000000000ff00ff00, 24), (0xffff0000ffff0000, 48)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction5.lower
end Restriction21
namespace Restriction22
def dom : Nat := 0x55550000555500005555000055550000
def goal : Nat := 0x55550000554400005555000040400000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(113425724874693309551397513178057277440, 16, 48)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction21.lower)
end Restriction22
namespace Restriction23
def dom : Nat := 0x4444444444444444
def goal : Nat := 0x4444400040404000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xf0f0f0f0f0f0f0f0, 60)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction5.lower
end Restriction23
namespace Restriction24
def dom : Nat := 0x5555555555555555
def goal : Nat := 0x5555400040404000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(4919131752989213764, 12, 14)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction23.lower)
end Restriction24
namespace Restriction25
def dom : Nat := 0x55555555555555550000000000000000
def goal : Nat := 0x55555540554455400000000000000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xff00ff0000000000ff00ff00, 24), (0xffff0000ffff0000, 48)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction22.lower
end Restriction25
namespace Restriction26
def dom : Nat := 0x55555555555555555555555555555555
def goal : Nat := 0x55555540554455405555400040404000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (6, 14), (6, 22), (6, 70), (8, 72), (10, 14), (10, 74), (12, 14), (12, 76), (16, 48), (18, 22), (18, 50), (18, 82),
  (20, 22), (20, 52), (24, 56), (24, 88), (26, 30), (26, 58), (26, 90), (28, 30), (28, 60), (28, 92), (32, 48), (34, 50),
  (36, 52), (38, 46), (38, 54), (38, 102), (40, 56), (40, 104), (42, 46), (42, 58), (42, 106), (44, 46), (44, 60), (44, 108),
  (64, 72), (66, 70), (66, 74), (66, 82), (68, 70), (68, 76), (80, 82), (80, 88), (80, 112), (84, 86), (84, 92), (84, 116),
  (96, 104), (96, 112), (98, 102), (98, 106), (98, 114), (100, 102), (100, 108), (100, 116), (0, 14), (0, 22), (0, 30), (0, 46),
  (0, 48), (0, 50), (0, 52), (0, 54), (0, 56), (0, 58), (0, 60), (0, 70), (0, 72), (0, 74), (0, 76), (0, 82),
  (0, 86), (0, 88), (0, 90), (0, 92), (0, 102), (0, 104), (0, 106), (0, 108), (0, 112), (0, 114), (0, 116), (6, 126),
  (8, 126), (10, 126), (12, 126), (16, 126), (18, 126), (20, 126), (24, 126), (26, 126), (28, 126), (32, 126), (34, 126), (36, 126),
  (38, 126), (40, 126), (42, 126), (44, 126), (64, 126), (66, 126), (68, 126), (80, 126), (84, 126), (96, 126), (98, 126), (100, 126),
  (0, 126)]
def dictW : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaa000000000000000155555554000000015555555400000002aaa80002aaa80002aaa80002aaa800055005500550055005500550055005500a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a1111111111111111111111111111111100002aaa80002aaa80002aaa80002aaa80000000000000005555555555555555
  | 1 => 0x55555555555555555555000055550000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x4a4c924000000707187079c1863909524a00000007003873a1c38dfcffc0fffffffffe07ffff8001ff00fffffffffff00000fffffffff
  | 1 => 0x7f800000000007ffff800000000383f8000000003fc003fff0000003003f0000000001f800007ffe0000e1c7000000000000ff03fc0f8
  | 2 => 0xff01f80000000fffff0003fff00
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xffffffe4ca667f27197279c996bffffffe956aabcf0978f3a3c79dc0000001e0f012da06f6d40001fa00000000007ff000006d7db7753
  | 1 => 0xffffffffffc007ffffc941244567fffffffc01fe3fe403fff499403ffffffe1f0fed25f9092bfffe05ffffff8ee770d494a5ff23fc0f9
  | 2 => 0x1ffffffffffff6fffffdbdffffae
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 6, 0 => 0x6432106
  | 7, 0 => 0x6543206765432078765432707643216
  | 8, 0 => 0x7654326
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 6, 0 => 0xb62d3070
  | 7, 0 => 0xf2ab55d085cd28e359ae2be61b95c025
  | 8, 0 => 0x5813e585
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 5, 0 => 0x5813e585
  | 6, 0 => 0xfe55d4ddf6d110e8f06e1027ea68650ee5e623cce19cfa64d32dc5a7c17dfab9b8b2900fb6e51c6fb0f0af129388fb7c92211f06907e379889e4911f860ce33e85cd28e384adc3ce838fe33a73ac4a156de1b642698749226936b4b15f6a92285dd66afd5813e5855770e63d549fcdcc52fe4ff04e22b0c04a06ef823f413bdb3da6f57a325df5c82f7a34bc2e0b1a832ab9692b2ab75eea2880d0cf2538466b2533ed691edb481f1ab9436513c189f4068fca67
  | 7, 0 => 0xd5ca97e6d1c8142fce9f4466cbc50c6ac948cf0bc8a51f83be373bccbb7a2376b6bb7a1bb4eb278ab3a97c689fdd6e999abfa51c9a52f8808fdd618f8fd71ce68d339e4b8b9d2d7b8aa0d62089e4911f77b13f9071d6243b6bf85a1c6a7537eb68f7ab2666a2e0ef5f652b475813e58555d69fdc44de389f42e7094c41a877d2402654193f916d3f378fd6de26e68a6e1e1b1fc4198532281842eb661022c8e300c71322
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x60000004840c14200000010508100000c2420012102000030000200000c0a101000020000180000e000080000384840c0000400004000000484040000509100000000000182420000006000030000180000c00003000038284000000e0000900001c244002420600006000008000140000a12100
  | 7, 0 => 0x100000400000000000000180000400002000060000100000800000000020000000000c00000000000000080000c0000c000030000000000000004000000000080000400000000030000080000c0000000002000018000040000000002000008000040000000002
  | _, _ => 0
def widthAt : Nat → Nat
  | 6 => 28
  | 7 => 32
  | 8 => 28
  | _ => 0
def NN : Nat → Nat
  | 6 => 1
  | 7 => 4
  | 8 => 1
  | _ => 0
def CN : Nat → Nat
  | 5 => 1
  | 6 => 45
  | 7 => 41
  | _ => 0
def facts : List SliceFact := [(Restriction7.dom, Restriction7.roots, Restriction7.goal, 7), (Restriction13.dom, Restriction13.roots, Restriction13.goal, 7), (Restriction16.dom, Restriction16.roots, Restriction16.goal, 7), (Restriction18.dom, Restriction18.roots, Restriction18.goal, 7), (Restriction19.dom, Restriction19.roots, Restriction19.goal, 6), (Restriction20.dom, Restriction20.roots, Restriction20.goal, 5), (Restriction17.dom, Restriction17.roots, Restriction17.goal, 5), (Restriction22.dom, Restriction22.roots, Restriction22.goal, 5), (Restriction24.dom, Restriction24.roots, Restriction24.goal, 5), (Restriction25.dom, Restriction25.roots, Restriction25.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 9, 4, 127, widthAt, 21, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction7.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction13.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction16.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction18.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction19.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction20.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction17.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction22.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction24.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction25.lower⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_0 : ∀ i, 0 ≤ i → i < 9 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 9 0 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 9 → dat.tagsOK i = true := tagChecked_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 1 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → dat.check 6 i = true := z6_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 4 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 4 0 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 4 → dat.check 7 i = true := z7_0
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
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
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
end Restriction26
namespace Restriction27
def dom : Nat := 0x8800880000000000880088
def goal : Nat := 0x8800800000000000800000
def roots : List Nat := [320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xaa00aa00aa00aa00aa00aa00aa00aa, 7), (0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xff000000ff000000ff000000ff00, 8), (0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction3.lower
end Restriction27
namespace Restriction28
def dom : Nat := 0x880088008800880088008800880088
def goal : Nat := 0x880080008800800088008000800000
def roots : List Nat := [320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(706163147790838497468341403699380224, 7, 39)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction27.lower)
end Restriction28
namespace Restriction29
def dom : Nat := 0x88880000000000008888
def goal : Nat := 0x88800000000000008000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xaaaa0000aaaa0000aaaa0000aaaa, 15), (0xcccc0000cccc0000cccc0000cccc, 14), (0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction3.lower
end Restriction29
namespace Restriction30
def dom : Nat := 0x8888000088880000888800008888
def goal : Nat := 0x8880000088800000808000008000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(2769182736198567127719665849073664, 7, 39)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction29.lower)
end Restriction30
namespace Restriction31
def dom : Nat := 0x888888880000000088888888
def goal : Nat := 0x888888800000000080808000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xff00ff0000000000ff00ff00, 24), (0xffff0000ffff0000, 48)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction28.lower
end Restriction31
namespace Restriction32
def dom : Nat := 0x8888888888888888
def goal : Nat := 0x8888808080808000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xff000000ff000000ff000000ff00, 8), (0xffff0000ffff0000, 48), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction30.lower
end Restriction32
namespace Restriction33
def dom : Nat := 0x8080808080808080808080808080808
def goal : Nat := 0x8080800080808000808000000000000
def roots : List Nat := [338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (11, 75), (19, 51), (19, 83), (27, 59), (27, 91), (35, 51), (43, 59), (43, 107), (67, 75), (67, 83), (99, 107), (99, 115),
  (3, 51), (3, 59), (3, 75), (3, 83), (3, 91), (3, 107), (3, 115), (11, 123), (19, 123), (27, 123), (35, 123), (43, 123),
  (67, 123), (99, 123), (3, 123)]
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
end Restriction33
namespace Restriction34
def dom : Nat := 0x88888888888888888888888888888888
def goal : Nat := 0x88888880888888808888808080808000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (7, 15), (7, 23), (7, 39), (7, 71), (11, 15), (11, 75), (19, 23), (19, 51), (19, 83), (27, 31), (27, 59), (27, 91),
  (35, 39), (35, 51), (43, 47), (43, 59), (43, 107), (67, 71), (67, 75), (67, 83), (99, 103), (99, 107), (99, 115), (3, 15),
  (3, 23), (3, 31), (3, 39), (3, 47), (3, 51), (3, 59), (3, 71), (3, 75), (3, 83), (3, 91), (3, 103), (3, 107),
  (3, 115), (7, 127), (11, 127), (19, 127), (27, 127), (35, 127), (43, 127), (67, 127), (99, 127), (3, 127)]
def dictW : Nat → Nat
  | 0 => 0x888888888888888800000000000000008888888800000000888888880000000088880000888800008888000088880000880088008800880088008800880088008080808080808080808080808080808008080808080808080808080808080808
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x60000003f005400001ce3000800000003ffdffffffff0
  | 1 => 0x600001f800016000071f000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xffcccd22bf0bfeaaaa5ce31ff913e49497c01bb06dada0
  | 1 => 0xffff01fc24a3ffc3c71f484
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 5, 0 => 0x58d05
  | 6, 0 => 0x58d15
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 5, 0 => 0x850e8ed6
  | 6, 0 => 0x15ca0641
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0x15ca0641
  | 5, 0 => 0xffd34599f6f27bd3dba47e91c769313abe655ad4bb7aea85b9d4d46fb1df148fb179746cb0386185a94b85eb9c4fc9ef9bd6cfc59b5fa1b58e3105fe8bd498527579441b6dcc3be66756c79566ddcd6b6313c2df533478194eb0328a4367abed35713edf3326d8e12e702bb728c91d37234baebf231b2de615ca064105fd4244
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x2890112026480121110d8643
  | _, _ => 0
def widthAt : Nat → Nat
  | 5 => 19
  | 6 => 19
  | _ => 0
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 1
  | 5 => 32
  | _ => 0
def facts : List SliceFact := [(Restriction28.dom, Restriction28.roots, Restriction28.goal, 5), (Restriction30.dom, Restriction30.roots, Restriction30.goal, 5), (Restriction31.dom, Restriction31.roots, Restriction31.goal, 5), (Restriction32.dom, Restriction32.roots, Restriction32.goal, 5), (Restriction33.dom, Restriction33.roots, Restriction33.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 6, 3, 128, widthAt, 3, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction28.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction30.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction31.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction32.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction33.lower⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_0 : ∀ i, 0 ≤ i → i < 6 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 6 0 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 6 → dat.tagsOK i = true := tagChecked_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 1 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → dat.check 5 i = true := z5_0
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
end Restriction34
namespace Restriction35
def dom : Nat := 0xa0a0a0a000000000a0a0a0a0
def goal : Nat := 0xa080a0800000000080808000
def roots : List Nat := [272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction30.lower
end Restriction35
namespace Restriction36
def dom : Nat := 0xaa00aa0000000000aa00aa
def goal : Nat := 0x8800800000000000800000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(164416420224783592267972744, 21, 23)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction27.lower)
end Restriction36
namespace Restriction37
def dom : Nat := 0x5555000000000000555500000000
def goal : Nat := 0x5540000000000000400000000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(1384591368099283563859832924536832, 44, 46)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction3.lower)
end Restriction37
namespace Restriction38
def dom : Nat := 0xaaaa000000000000aaaa
def goal : Nat := 0xaa800000000000008000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xaaaa0000aaaa0000aaaa0000aaaa, 15), (0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction37.lower
end Restriction38
namespace Restriction39
def dom : Nat := 0xaaaaaaaa00000000aaaaaaaa
def goal : Nat := 0xaa88aa800000000080808000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (7, 15), (7, 23), (7, 71), (9, 73), (11, 15), (11, 75), (13, 15), (13, 77), (19, 23), (19, 83), (21, 23), (25, 89),
  (27, 31), (27, 91), (29, 31), (29, 93), (65, 73), (67, 71), (67, 75), (67, 83), (69, 71), (69, 77), (81, 83), (81, 89),
  (85, 87), (85, 93), (1, 15), (1, 23), (1, 31), (1, 71), (1, 73), (1, 75), (1, 77), (1, 83), (1, 87), (1, 89),
  (1, 91), (1, 93), (7, 95), (9, 95), (11, 95), (13, 95), (19, 95), (21, 95), (25, 95), (27, 95), (29, 95), (65, 95),
  (67, 95), (69, 95), (81, 95), (85, 95), (1, 95)]
def dictW : Nat → Nat
  | 0 => 0xaaaaaaaa0000000000000000aaaa000000000000aaaa0000aa00aa0000000000aa00aa00a0a0a0a000000000a0a0a0a08888888800000000888888880000000000000000aaaaaaaa
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x39c000007c7c2929000cc3131c24a80001c666f07ffffc00ffff
  | 1 => 0x1f000007fe0000c7c0003c0ff00
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xffffceb52fc7cffff94fccb575ffffad7abceeee000001c005553
  | 1 => 0x3fffffc7ff5559ffffe1bc8ff02
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 5, 0 => 0xb1a21846885
  | 6, 0 => 0x58d15
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 5, 0 => 0x9b4cc8f5543143a4
  | 6, 0 => 0x4244c9ed
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0x4244c9ed
  | 5, 0 => 0xf41554d3ebe13fc3d9566b5ad72c707ad6a7c023d075acb8cbdb96e2c828d79ac5229ac1c15fa2f0a8d6dd7ea6c01af1a392d06ea3046d6097fba9387d68f1d3798650ae769c164674be281b6a58720068d723f15dc41f465b9009b74ee63c4d4c66a7da4244c9ed374189ff372b5a3422c171d82282fdb60b0235170595c042
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x9d701a9102b4420c
  | _, _ => 0
def widthAt : Nat → Nat
  | 5 => 22
  | 6 => 19
  | _ => 0
def NN : Nat → Nat
  | 5 => 2
  | 6 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 1
  | 5 => 32
  | _ => 0
def facts : List SliceFact := [(Restriction31.dom, Restriction31.roots, Restriction31.goal, 5), (Restriction35.dom, Restriction35.roots, Restriction35.goal, 5), (Restriction36.dom, Restriction36.roots, Restriction36.goal, 5), (Restriction38.dom, Restriction38.roots, Restriction38.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 6, 3, 96, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction31.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction35.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction36.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction38.lower⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_0 : ∀ i, 0 ≤ i → i < 6 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 6 0 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 6 → dat.tagsOK i = true := tagChecked_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 2 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 2 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → dat.check 5 i = true := z5_0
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
end Restriction39
namespace Restriction40
def dom : Nat := 0xa0a00000a0a00000a0a00000a0a0
def goal : Nat := 0xa0a00000a0800000a0a000008000
def roots : List Nat := [272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xaaaa0000aaaa0000aaaa0000aaaa, 15), (0xcccc0000cccc0000cccc0000cccc, 14), (0xf0f00000f0f00000f0f00000f0f0, 12), (0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction4.lower
end Restriction40
namespace Restriction41
def dom : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def goal : Nat := 0xa0a0a0a0a080a080a0a0a0a080808000
def roots : List Nat := [272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(213507246872663141799301811766485319680, 7, 23)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction40.lower)
end Restriction41
namespace Restriction42
def dom : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa
def goal : Nat := 0xaa00a00088008000aa00a000800000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(706163147955254917693124995967352968, 21, 23)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction28.lower)
end Restriction42
namespace Restriction43
def dom : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa
def goal : Nat := 0xaaa00000aa800000a0a000008000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(2769182736843317726583962097191048, 13, 15)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction30.lower)
end Restriction43
namespace Restriction44
def dom : Nat := 0xaaaaaaaaaaaaaaaa
def goal : Nat := 0xaaaaa0a080808000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(9838263505978427528, 13, 15)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction32.lower)
end Restriction44
namespace Restriction45
def dom : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def goal : Nat := 0xa0a0a000a080a000a0a000000000000
def roots : List Nat := [272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(10675525236735324343949007291977041928, 81, 83)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction33.lower)
end Restriction45
namespace Restriction46
def dom : Nat := 0xaa00aa00aa00aa00
def goal : Nat := 0xaa00a00080008000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xf0f0f0f0f0f0f0f0, 60), (0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction33.lower
end Restriction46
namespace Restriction47
def dom : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa00
def goal : Nat := 0xaa00aa00aa00aa00aa00a00080008000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(225972207345681573649550020803276308480, 9, 73)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction46.lower)
end Restriction47
namespace Restriction48
def dom : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa0000
def goal : Nat := 0xaaaa0000aa880000aaaa000080800000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xff000000ff000000ff000000ff00, 8), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction47.lower
end Restriction48
namespace Restriction49
def dom : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def goal : Nat := 0xaaaaaaa0aa88aa80aaaaa0a080808000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (5, 37), (7, 15), (7, 23), (7, 39), (7, 71), (9, 73), (11, 15), (11, 75), (13, 15), (13, 45), (13, 77), (17, 49),
  (19, 23), (19, 51), (19, 83), (21, 23), (21, 53), (25, 57), (25, 89), (27, 31), (27, 59), (27, 91), (29, 31), (29, 61),
  (29, 93), (33, 37), (33, 49), (35, 39), (35, 51), (41, 45), (41, 57), (41, 105), (43, 47), (43, 59), (43, 107), (65, 73),
  (67, 71), (67, 75), (67, 83), (69, 71), (69, 77), (69, 101), (81, 83), (81, 89), (81, 113), (85, 87), (85, 93), (85, 117),
  (97, 101), (97, 105), (97, 113), (99, 103), (99, 107), (99, 115), (1, 15), (1, 23), (1, 31), (1, 37), (1, 39), (1, 45),
  (1, 47), (1, 49), (1, 51), (1, 53), (1, 57), (1, 59), (1, 61), (1, 71), (1, 73), (1, 75), (1, 77), (1, 83),
  (1, 87), (1, 89), (1, 91), (1, 93), (1, 101), (1, 103), (1, 105), (1, 107), (1, 113), (1, 115), (1, 117), (5, 127),
  (7, 127), (9, 127), (11, 127), (13, 127), (17, 127), (19, 127), (21, 127), (25, 127), (27, 127), (29, 127), (33, 127), (35, 127),
  (41, 127), (43, 127), (65, 127), (67, 127), (69, 127), (81, 127), (85, 127), (97, 127), (99, 127), (1, 127)]
def dictW : Nat → Nat
  | 0 => 0xaaaa0000aaaa0000aaaa0000aaaa0000aa00aa00aa00aa00aa00aa00aa00aa00a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0888888888888888888888888888888880a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a00aa00aa00aa00aa00aa00aa00aa00aa0000aaaa0000aaaa0000aaaa0000aaaa0000000000000000aaaaaaaaaaaaaaaa
  | 1 => 0xaaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaaaaaaaaaaaaaaaa00aa00aa00aa00aaaaaaaaaaaaaaaa0000000000000000aaaaaaaa00000000aaaaaaaa00000000aaaaaa00aaaaaa00aaaaaa00aaaaaa00
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xebf6d9ffffffffc71fff8f9e383fcc71ffffffffffff81e01f81fe7f03fffffffffc0ffff8001ffe03ffffffffffc00007ffffffff
  | 1 => 0x180fc0000000003f00007ffe0000338e0000000000007e1fe07e01409260000000038e0007061c7d0a9250000000380077183870de
  | 2 => 0x7fce380000000ffffff87f81f81fc00000000003ffff80000000060f0000000000fc001ff8000000633fe000000000fc07e1ffffe0
  | 3 => 0x1fc3f000000003ffff801fff800
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xf1acd80d871bb50d9a2800000073188e6adb6d01e01f81d0000003c1e0796c0ef6a8001fec0000000007ffc000037edbbb4f
  | 1 => 0xffffffc3e1f8693f10957ffe013fffff8ce771952492fe1fe07e2ffffff0e5327f278e44af265d7ffffffaa5aa55f824f71878f1de
  | 2 => 0xffffffffffc65ffffff87f91fcbfffffffff8003ffffc812444b0fffffffc01ff8fe481ffa4ca827ffffffcff7f9f6fd6ff5ffffe6
  | 3 => 0x3ffffffffffe1bffffed5fffcb4
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 6, 0 => 0xa9643169654106a9542169764306a9743269754206
  | 7, 0 => 0x97654060a975426ca976547ba9765470a9654160a976436a9876547
  | 8, 0 => 0xa976546
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 6, 0 => 0xf5b8b4a79576fd658fef6585882c6cd682a4d4f622631db4
  | 7, 0 => 0xff76bc70f9ef2490b6a6745370686e706d0304415fb873b25f3a7b79
  | 8, 0 => 0xd702c34c
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 5, 0 => 0xd702c34c
  | 6, 0 => 0xfa01c2cff8c5bb54f888940df5605125f3bf396becbc64f9ea01da42e815c096e797c85de61a8958e02326c9dbe7b674da98fdead702c34cd6601e94cece8167c6d375f7c5a78f94c1b1a392bf24cbc8bbee72eeba047cfdb85cff05b45cb81fb1a34252a8d68a06a88adb429c29f8989b8b23859647bd8093c0d6d89345559192335ae78987b65987d4095484bc37de824c71747f9e17df7d54253079f442b572b2317765df6b8d581b47c35293afe350da98b24ee461ec4973fe45471a153f41a6a4433f03c1373d73f51f3c296db638f86707378f1fa3337707de319dc4a12ea7c5032a0bcce828443bfa25ba629525b66ca101b9713d
  | 7, 0 => 0xf7131a73f4512fc7ecbc64f9dfad734fde9cb3dfd7a4cf54d77bbd76d702c34cd183c896d06d2d32cd04f437bfaa9912bbee72eeb3badaffb373bd50aedee261ae3a5983ac7f26f7a528ac8f8a8906bf7e81189877207e627175eb406ee431186c5661bf5f6010305a1c9b02547ebb8f469d79d946660a772fa74e9f2f29522928691e8625ba6295242761f223824c3e01b9713d
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x1105100000038284000000e00004428800084010a20000006000040484000000c0000003080000010000060e101000038000200000400003030808000080000400003000020000000000600000000018000000001000002090800000140c20105100000038000121220000001090808284040000e000030508000000c0000f09100000030084000000200008000018000100000e00001000020000161a20200003
  | 7, 0 => 0x2000000000100000a000000000100000000000000010000000000400000000020000000000000008000010000080000000000000010000000000400008000010000000000c0000200002000018000040000200003000028000000000000003
  | _, _ => 0
def widthAt : Nat → Nat
  | 6 => 28
  | 7 => 32
  | 8 => 28
  | _ => 0
def NN : Nat → Nat
  | 6 => 6
  | 7 => 7
  | 8 => 1
  | _ => 0
def CN : Nat → Nat
  | 5 => 1
  | 6 => 62
  | 7 => 37
  | _ => 0
def facts : List SliceFact := [(Restriction34.dom, Restriction34.roots, Restriction34.goal, 7), (Restriction39.dom, Restriction39.roots, Restriction39.goal, 7), (Restriction41.dom, Restriction41.roots, Restriction41.goal, 6), (Restriction42.dom, Restriction42.roots, Restriction42.goal, 6), (Restriction43.dom, Restriction43.roots, Restriction43.goal, 6), (Restriction44.dom, Restriction44.roots, Restriction44.goal, 6), (Restriction45.dom, Restriction45.roots, Restriction45.goal, 5), (Restriction47.dom, Restriction47.roots, Restriction47.goal, 5), (Restriction48.dom, Restriction48.roots, Restriction48.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 13, 4, 128, widthAt, 21, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction34.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction39.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction41.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction42.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction43.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction44.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction45.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction47.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction48.lower⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_0 : ∀ i, 0 ≤ i → i < 12 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_12 : ∀ i, 12 ≤ i → i < 13 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 1 12 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 13 → dat.tagsOK i = true := (range_split tagChecked_0 tagChecked_12)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 6 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 6 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 6 → dat.check 6 i = true := z6_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 7 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 7 0 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 7 → dat.check 7 i = true := z7_0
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
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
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
end Restriction49
namespace Restriction50
def dom : Nat := 0x88008800880088
def goal : Nat := 0x88008000800000
def roots : List Nat := [320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xaa00aa00aa00aa00aa00aa00aa00aa, 7), (0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xff000000ff000000ff000000ff00, 8), (0xffff0000ffff0000, 48), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction3.lower
end Restriction50
namespace Restriction51
def dom : Nat := 0xaa00aa00aa00aa
def goal : Nat := 0xaa00a000800000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(38281180957114504, 21, 23)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction50.lower)
end Restriction51
namespace Restriction52
def dom : Nat := 0xcc00cc00cc00cc
def goal : Nat := 0xcc008000c00000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction51.lower
end Restriction52
namespace Restriction53
def dom : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc
def goal : Nat := 0xcc00c000cc00c000cc008000c00000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (6, 22), (6, 70), (7, 23), (7, 39), (7, 71), (18, 22), (18, 50), (18, 82), (19, 23), (19, 51), (19, 83), (34, 50),
  (35, 39), (35, 51), (38, 39), (38, 54), (38, 102), (66, 70), (66, 82), (67, 71), (67, 83), (98, 102), (98, 114), (99, 103),
  (99, 115), (2, 22), (2, 23), (2, 39), (2, 50), (2, 51), (2, 54), (2, 70), (2, 71), (2, 82), (2, 83), (2, 102),
  (2, 103), (2, 114), (2, 115), (6, 119), (7, 119), (18, 119), (19, 119), (34, 119), (35, 119), (38, 119), (66, 119), (67, 119),
  (98, 119), (99, 119), (2, 119)]
def dictW : Nat → Nat
  | 0 => 0xcc00cc0000000000cc00cc00000000cc00c000cc00c000cc00c000cc00c0cc000000cc000000cc000000cc0000c000c000c000c000c000c000c000c0c0000000c0000000c0000000c000008800880088008800880088008800880c000c000c000c000c000c000c000c0000cc000000cc000000cc000000cc
  | 1 => 0xcc00cc00cc00cc00c0000000c00000cc00cc00cc00cc0000000000000000cc00cc00c0000000cc00cc00c00000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xa54000660dc73ef3fffff1ff07f9fffffff81f
  | 1 => 0x6700003c3f00009e0000071ffc0300000003f0021800001c01f
  | 2 => 0xf000007f80001e00000ff00003380001e1f800
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xfff008c01024bfff54b661dc70003318aa17600001988ab501a
  | 1 => 0xffff0f3c3f491ffffffffffffffff33baa57f2fff99ceabd13f
  | 2 => 0x1fffff1ffe16dfffffc0ff82497fff87fe1fb6d
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0xa7624
  | 4, 0 => 0x985425976325a75425
  | 5, 0 => 0x97521509742059754216975432697542069765426
  | 6, 0 => 0x975425
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0x3219aff6
  | 4, 0 => 0xc0a51474aa3edbbe139562a3
  | 5, 0 => 0xd4879f12d45ce465d37b3eb68bba8e6b42e565fa265ce29f
  | 6, 0 => 0x9a5c7413
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0x9a5c74136b640ad165040ccd5aadf27257107a8239ba59b507097a49
  | 5, 0 => 0xf958f029f5b87b5feccea65eeb34fb97e4d1e186d7d3ab14d59b8131cecd5e6acbaf0872c3cea0eaae30f0d8a99635b2a2f7f5129a5c741399a9e2358e5188ec89630ee5727fa7df6d46e77268f73895687d3fc95b4a201b3d330d7e33d4bf6e23d16a291f8824b70f27da6e0cee0323088999ce01e27160
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0xd21
  | 5, 0 => 0xc2bbec0a10ca006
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
def facts : List SliceFact := [(Restriction1.dom, Restriction1.roots, Restriction1.goal, 5), (Restriction28.dom, Restriction28.roots, Restriction28.goal, 5), (Restriction52.dom, Restriction52.roots, Restriction52.goal, 5), (Restriction0.dom, Restriction0.roots, Restriction0.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 11, 4, 120, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction1.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction28.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction52.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction0.lower⟩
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
end Restriction53
namespace Restriction54
def dom : Nat := 0xcccc0000cccc0000cccc0000cccc
def goal : Nat := 0xccc00000ccc00000c0800000c000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(2769182736843317726583962097191048, 38, 39)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction30.lower)
end Restriction54
namespace Restriction55
def dom : Nat := 0xcccccccc00000000cccccccc00000000
def goal : Nat := 0xccccccc000000000ccccc08000000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xf0f0f0f000000000f0f0f0f0, 28), (0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction41.lower
end Restriction55
namespace Restriction56
def dom : Nat := 0xcccccccccccccccc
def goal : Nat := 0xccccc080c0c0c000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(9838263505978427528, 38, 39)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction32.lower)
end Restriction56
namespace Restriction57
def dom : Nat := 0xcccccccccccccccccccccccccccccccc
def goal : Nat := 0xccccccc0ccccccc0ccccc080c0c0c000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (6, 14), (6, 22), (6, 70), (7, 15), (7, 23), (7, 39), (7, 71), (10, 14), (10, 74), (11, 15), (11, 75), (18, 22),
  (18, 50), (18, 82), (19, 23), (19, 51), (19, 83), (26, 30), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (34, 50),
  (35, 39), (35, 51), (38, 39), (38, 46), (38, 54), (38, 102), (42, 46), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107),
  (66, 70), (66, 74), (66, 82), (67, 71), (67, 75), (67, 83), (98, 102), (98, 106), (98, 114), (99, 103), (99, 107), (99, 115),
  (2, 14), (2, 15), (2, 22), (2, 23), (2, 30), (2, 31), (2, 39), (2, 46), (2, 47), (2, 50), (2, 51), (2, 54),
  (2, 58), (2, 59), (2, 70), (2, 71), (2, 74), (2, 75), (2, 82), (2, 83), (2, 90), (2, 91), (2, 102), (2, 103),
  (2, 106), (2, 107), (2, 114), (2, 115), (6, 127), (7, 127), (10, 127), (11, 127), (18, 127), (19, 127), (26, 127), (27, 127),
  (34, 127), (35, 127), (38, 127), (42, 127), (43, 127), (66, 127), (67, 127), (98, 127), (99, 127), (2, 127)]
def dictW : Nat → Nat
  | 0 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0000cccc0000cccc0000cccc0000cccc00000c0c00000c0c00000c0c00000c0c000000cc000000cc000000cc000000cc00000000cccccccc00000000cccccccc0000000000000000cccccccccccccccc00000000000000000c0c0c0c0c0c0c0c00000000000000000000cccc0000cccc
  | 1 => 0xccccc0c000000000ccccc0c000000000cccc0000cccc0000cccc0000cccc0000cc00cc00cc00cc00cc0ccc0ccc0ccc0ccc00cc00cc00cc00cc00cc00cc00cc00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c000c0c0c000c0c0c000c0c0c0008888888888888888888888888888888880808080808080808080808080808080
  | 2 => 0xcccccccc00000000cccccccc00000000ccccccc0ccccccc0ccccccc0ccccccc0cccccc88cccccc88cccccc88cccccc88cccccc88cccccc88cccccc8800000000cccccc00cccccc00cccccc00cccccc00cccccc00cccccc00c0c0c000c0c0c000ccccc0c0ccccc0c0ccccc0c0ccccc0c0ccccc0c0ccccc0c0ccccc0c000000000
  | 3 => 0xcccccccccccccccccccccc00cccccc00ccccccccccccccccccccc0c0ccccc0c0cccccccccccccccccccc8888cccc8888cccccccccccccccccccc8080cccc8080cccccccccccccccccccc0000cccc0000ccccccccccccccccc0c0c0c0c0c0c0c0ccccccccccccccccc0c0c000c0c0c000cccccccccccccccc0000000000000000
  | 4 => 0xcccccccccccccccccccccccc00000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x983ffffffffc0fc001fffffe1ffffffffff000fffffffff86ff3ffffffc003f0ffffe021f0ffffffff000fff8007ff
  | 1 => 0xfeff3fffffffffff0ffffe03ff0ffffffffffffff8007fffec33fffffffffff0e001e03e703ffffffffff03f80007f
  | 2 => 0x100c00000000000f00001fc0000000000000000000000054aa800000038e380dc719e000020000000000000000078
  | 3 => 0x100000000000000f000000000f000000000000007ff80086ff3ffffffc003f0ffffe0018cc0000000000fc07e0780
  | 4 => 0x63f00000000003f01fffe0000000000000000000000000013cc00000000000f1ffe1fc0400000000000003c000000
  | 5 => 0x67c000000003f03ffe0000001cff0000000000ffc7fffff56bf800000038e3f0dffffe15a000000000e38fc3000000
  | 6 => 0x783c00000003ffc001ffe001e4030000000fff03c00007f780000000003ffc000000001e0000000000fff000000000
  | 7 => 0x7e3f00000003ffff01fffe01e4f30000000fff03c7ff87f7cbe80000003fff80dfff9e1e0f20000000fff0007ff878
  | 8 => 0x1ff000000000ffffff800000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xff00fc0fc0016dbf7c00000003fff0006dfb6dabb00000000d80000120a924000000000001c300024d0002a9
  | 1 => 0x3cfcd8036db60bb6d40000003c3c1c36dbb6d0007ed00000c0c000124a40000140000000c0c040249025000064
  | 2 => 0xffffc30327fc9249f4492bffffff00009bf000258124a9bffffeaaa95ab8e381dc719e3ffff080816a208205104278
  | 3 => 0xfffff300ff02d01bfe924083ffffc3c3e3c924492fff812ffffccccdecd24bf2bfa5e27ffff33331b3492fc87e0789
  | 4 => 0xfffffcfcfeff6dbf6bfffe6ffffff3f09bfdb6b585b6f9bfffff3f3fffedb5bffffebffffffcfcffc0b6d6ffedb064
  | 5 => 0xffffff00ff03f03ffe924083ffffffffffffffffffffffffffffefeffffefbf7fffffeffffffbfbfc0fbefdfedb560
  | 6 => 0xfffffffff8f3fff6cbfff55bfffffffc9fffffb7d5b6fffffffffff26ffffede16dbf7ffffffffc000fff920492544
  | 7 => 0xfffffffffeffffffebffff7fffffffffffffffffffffffffffffffffdfbfffedffffdfbfffffffff7effffb7ffff7e
  | 8 => 0x3fffffffffc0ffffffedb564
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0x81c4cb46d44cb4
  | 4, 0 => 0x1b5d22c9561340b256075b4cb581b5532d595d638956d030b25585d244956574d125606d32c85
  | 5, 0 => 0x61738d2c966985d3449661758e289661748e2c967985d32c960206d32c958184d12c966574ce2c966da5d130966174d1289661038c2c9681b44c2c9661344f2c966da5d32c96
  | 6, 0 => 0x7985ce30b25d85d338b247761738c2c901c081b38c2c9601838c2470da061138c2c970184ce2c90d9b61744c2c9701830b2460d9a6174ce2c970185d33891d985d64ce2c970185cc24719806174d12c967d85d338b25d844f38c2c9781838c2c91ddb69738c2c976174ce2ca25c061738b244600e30b243098081838c247602061338b25806d85d32c9602060c2c919985ce30b245701738c24709805d338b24266985d138c25d85ce30b24176174ce2c911c05cc2c91826
  | 7, 0 => 0x61744e30b25c081838c2c9601738c2c909985ce30b24776d85ce30b25c060e30b24366985ce30b25c061738c24760185d338b258061730b2466
  | 8, 0 => 0x61738c2c96
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xa98426234dc3cef9
  | 4, 0 => 0xfe037cbaf952021ce42ef75ccede38cbac85a8c8ac642b30a13b75c865ede84232b67e08
  | 5, 0 => 0xc427c264b50984b3aa2ff9c7a75cb3779d87f7048fb98b547669611a6c0f25f1681badc76398394155bd61ed297b8a2e26a3d99711d18ba5
  | 6, 0 => 0xf9f356d5f08484aeed9b910aec24eb25d64be818d2d4c0ebd1fae30bce8b5056be7c87bdbb2ac262ad0ca7f69f788c89998e4ca8996b66338d88adc8830f396880dba3d66e3ceb7669b976f0452853413eeafde83d63c71e3912c21134c9517c259466c3202e62c419fcc2d315abbdc61174e4840efd7ab7049db911022d6278
  | 7, 0 => 0xf5d6c604ec6be652c904e207a3dda8ef9134b14d8554074c6e83e6a36065cc375c14c72a48966bdc
  | 8, 0 => 0xf6deb6b
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 2, 0 => 0x41e013f5
  | 3, 0 => 0x108eea8e
  | 4, 0 => 0xeb165873adfc75709aa7a3e36ab385595d8b9e38204d2969115c1b490e6768d3021357b6
  | 5, 0 => 0xde7c5974dc0fb4c5d89013aad7c64430ca2fd38fc9f30d4bc71ee52ac5b0ad93c5a99cb6c3fb40c7c1dc6126be329674bddd0479b7c09f90b41db31fa18845809b76d87597498b2796f97be1946f8f3092981cc88f21ddd98af262dc893ebd84880fbc1f8482b8307cb8893a78376f8873edfef37257ec506ebb69ce6ab81181659aec986316323f6044a9e05c14c72a5233804e4ab62fa94991f6114781b8444733f45e46d88b3743199072409a572d403afefe3cdaa95b3c6858e73921f44738cbc6e437e3db78306eafbb2a4bb16d26af4889256a15641d6025fc1c9a3809177d58f811c74c630f6deb6b0a19551708d2e5a604c4cacd02881565011c2aa2
  | 5, 1 => 0xf71303b4f3d80b18ec6be652ec64c0c9eb38c1b4e85e20ffe4376213
  | 6, 0 => 0x50436ae94dbdca5b4cd85d434b81e18a4b12a31648d0209a47c8b37147ae2d5a472036e846da9ba343d3ea3e427da1c341f3e70140e1d20940a2c1e4403bfff73e4f832b3c42986c3bf15385399084f838ccdedd38cb025d35b5cfd2354a83a934bdf4293431a40132f7ac4b321de58b3164cac5307f578e2f1bf0432b152d8d2abbc5422a3ab06d2850fa00281410e128109dfd279e3815269b336025b11091250d09b42214fc871f11c0501de66f771a4e8530181e08f3166f5680163452861180d9570f6deb6b0f496e3b0ef423550d8bc8f60cc39a680c39f04409ba52cd09a542eb07ae2942077ac4700776b4a50465a0fc0362beeb024a0c4601f3156d
  | 6, 1 => 0xa7c910e2a797db8da602dceea3dda8efa109e239a05e7bf69fe861dc9f84f0439f0f13729e54e5a29d1ab9909ca65ecf9b3974a19aef5c259abe0e659abcfb5b99aaf67698d3b8b8987d178f97b97ed597077b379559f169953d479b950386df9491f8719394f72f90e19e018fb8c6cd8f68d9068f0c4e028ebaa1288d03b6dc883298c0873fb31786b7113e7d4c318c796333a5792dac8a7595c2437535856773b6823c72f1aa006f13de206ecf487a6e32ac346e2694156c01d4bb69dd238069da9050678bcd316684b4e86665e78f63e35773630dbc8a62eccaa15c8dc1545c01158a59e7333859dcf3f6570c20a0563e241c53e65bd952d1b0ca50da0720
  | 6, 2 => 0xff6431ddff11b9defd735db2fceb1a52f1a8a76cf1461771ef037c99ee7f5eaeecf51264ecce7cd3ecab6c29eb935e90e94cf635e7cf6271e64ae7efe640a8ade5aa1d55e264ea32dfda7e34dddb8d0cddcf74eddd22d32edc3d47d1d9f63586d9895e98d976b716d4fe6191d4d9747fd422cc78d3863295d13a636fceeba55dcea6a253cb26c99fcaf2a741ca79db8cc9a96710c985d4cec923fe05c7e041bec78edf58c6b4e5eac6626b30c62d6633c5e704f4c3fd4e87c0ef9a55c082e7f8c011a39abe99318bbe23ffa6bcb009b1ba91cf95b9fb80fab8dfbb56b4c27112b0d9d657b010e163aeda174babe14c22ab5d93f6ab1d5996a875281b
  | 7, 0 => 0xf80066aaf43c6888f1edaa76f1a8a76cef9bbcadef4a77c6ec26031eec24269ee9b6eb03e4bdef06e12604bfdd93d4aecee3513bcb772d34c01cbea9bb403c40ba098050b26ade1fa04e36a59128992e883298c07cdef90f7940293576e860f273dc0c396432fa985c928a114e4880664e1732a64b12a31648b315aa46ee1b704213c5692cbc57e619bf0bd0115708930fe6e5950f6deb6b0c4efb4e0942adc6
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 2, 0 => 0x85106
  | 3, 0 => 0x544c0203
  | 4, 0 => 0x434c92046498a408002144180042883000000050021a2060000000c000000180000002
  | 5, 0 => 0x10d2148010a40900c24852000010a20c003244140000003000000020019220a0000001400428808000000586a124020000000c0064882000851000010a20c0043440c0086881800c9104869924090d4248000042880c24852010000000e003244140000003434852018490a4020043440d0a409000008510000000006003244159262902000000020021a2020000000400428800010d10400188206000000180042883435092010010a20c003244150a40900000000020021a20600000000000000121481201000000020043440c0042880800000040000000600324414000000042485200000000060000000a1a8490100000005
  | 5, 1 => 0x190a4090000000004000000060032441400000038010d103
  | 6, 0 => 0x102200000000100000000000000050000000a0000000c0000002000c9104000000040000001c00808800000000300000004004244080000002001011010000000600214418006488200000006000000060000000c00010800000000400004202004244000000000800021010010a2000004840800000018010d10000000008002144000000003000000000000000a0000001000000030010d1010000000a0000001400868800000a100000142020021440000000028000e10100202200000000000042883000000030020a2040000000c0042881000000050000000e000484000000002000000030000000c00008400000908080000005
  | 6, 1 => 0x202202004244080000002800000070020a2040000000400000018000000600004200000484000086881800000060010a2020000000c00428800001210100004202002044000000002800c91050000000a0000000c0000001800000000019220a003244140000001800000030021a2000000000400428800000000400000008000284000040880800000050010a2000000001c0001080800000010020a204000000100042880000000040000000a0000001400090800000000300000000000000140084880000c9104000000020000000c008488080085100002022000000001400000028000e1010000000c0043440800428810010d100
  | 6, 2 => 0x14004288000000003000000000000000c00010808010d1040000000e0021440400070810000000400014200004344000000001801051020000000a00424404000000200000002000000060000000c0001080800000070000000e0000001800050808010d102001922080000001c00000020010d1020021a2040043440c00408800000000400000006000000100064882800000060000c204002044040086881000851000000420200214400000000300000006000000060000000800070808010d1010018a2080000001800000018000000400000004002144000005081000000010021a20400000014000000000000005
  | 7, 0 => 0x4000000080000001000000030000000c0000001000000000000000300000004000000000000000800000000000000400000000000000180000002000000040000000000000008000000300000008000000140000000000000020000000000000000000000000000004000000000000001400000008000000500000000000000000000002000000020000000000000000000000000000002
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
  | 4 => 9
  | 5 => 14
  | 6 => 32
  | 7 => 10
  | 8 => 1
  | _ => 0
def CN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | 4 => 9
  | 5 => 71
  | 6 => 191
  | 7 => 40
  | _ => 0
def facts : List SliceFact := [(Restriction7.dom, Restriction7.roots, Restriction7.goal, 7), (Restriction34.dom, Restriction34.roots, Restriction34.goal, 7), (Restriction53.dom, Restriction53.roots, Restriction53.goal, 7), (Restriction54.dom, Restriction54.roots, Restriction54.goal, 6), (Restriction55.dom, Restriction55.roots, Restriction55.goal, 6), (Restriction56.dom, Restriction56.roots, Restriction56.goal, 6), (Restriction2.dom, Restriction2.roots, Restriction2.goal, 5), (Restriction5.dom, Restriction5.roots, Restriction5.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 33, 6, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction7.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction34.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction53.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction54.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction55.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction56.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction2.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction5.lower⟩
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
private theorem tagChecked_24 : ∀ i, 24 ≤ i → i < 33 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 9 24 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 33 → dat.tagsOK i = true := (range_split tagChecked_0 (range_split tagChecked_12 tagChecked_24))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 2 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 2 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → dat.check 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 9 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 9 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → dat.check 4 i = true := z4_0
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
private theorem z6_24 : ∀ i, 24 ≤ i → i < 32 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 8 24 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 32 → dat.check 6 i = true := (range_split z6_0 (range_split z6_12 z6_24))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 10 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 10 0 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 10 → dat.check 7 i = true := z7_0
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
end Restriction57
namespace Restriction58
def dom : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def goal : Nat := 0xf0f0f0e0f0c0f0c0f0f0e0a0c0c0c000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(213510504734706486878980145839540838560, 36, 37)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction13.lower)
end Restriction58
namespace Restriction59
def dom : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal : Nat := 0xff00e000cc00c000ff00a000c00000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(882703934944068647116406244959191210, 36, 37)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction16.lower)
end Restriction59
namespace Restriction60
def dom : Nat := 0xffff0000ffff0000ffff0000ffff
def goal : Nat := 0xffe00000ffc00000e0a00000c000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(3461478421054147158229952621488810, 36, 37)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction43.lower)
end Restriction60
namespace Restriction61
def dom : Nat := 0xffffffff00000000ffffffff00000000
def goal : Nat := 0xffffffe000000000ffffe0a000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(226854911227806867311704675938425896960, 36, 37)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction19.lower)
end Restriction61
namespace Restriction62
def dom : Nat := 0xffffffffffffffff
def goal : Nat := 0xffffe0a0c0c0c000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(12297829382473034410, 36, 37)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction44.lower)
end Restriction62
namespace Restriction63
def dom : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def goal : Nat := 0xff00ff00ff00ff00ff00e000c000c000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(225972207345681573661799998709552949760, 44, 45)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction47.lower)
end Restriction63
namespace Restriction64
def dom : Nat := 0xffffffffffffffff0000000000000000
def goal : Nat := 0xffffffe0ffccffc00000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(226854911280625642296618575572039106560, 100, 101)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction25.lower)
end Restriction64
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xffffffe0ffccffc0ffffe0a0c0c0c000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (5, 37), (6, 14), (6, 22), (6, 70), (7, 15), (7, 23), (7, 39), (7, 71), (8, 72), (9, 73), (10, 14), (10, 74),
  (11, 15), (11, 75), (12, 14), (12, 76), (13, 15), (13, 45), (13, 77), (16, 48), (17, 49), (18, 22), (18, 50), (18, 82),
  (19, 23), (19, 51), (19, 83), (20, 22), (20, 52), (21, 23), (21, 53), (24, 56), (24, 88), (25, 57), (25, 89), (26, 30),
  (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (28, 30), (28, 60), (28, 92), (29, 31), (29, 61), (29, 93), (32, 48),
  (33, 37), (33, 49), (34, 50), (35, 39), (35, 51), (36, 37), (36, 52), (38, 39), (38, 46), (38, 54), (38, 102), (40, 56),
  (40, 104), (41, 45), (41, 57), (41, 105), (42, 46), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (44, 45), (44, 46),
  (44, 60), (44, 108), (64, 72), (65, 73), (66, 70), (66, 74), (66, 82), (67, 71), (67, 75), (67, 83), (68, 70), (68, 76),
  (69, 71), (69, 77), (69, 101), (80, 82), (80, 88), (80, 112), (81, 83), (81, 89), (81, 113), (84, 86), (84, 92), (84, 116),
  (85, 87), (85, 93), (85, 117), (96, 104), (96, 112), (97, 101), (97, 105), (97, 113), (98, 102), (98, 106), (98, 114), (99, 103),
  (99, 107), (99, 115), (100, 101), (100, 102), (100, 108), (100, 116), (0, 14), (0, 15), (0, 22), (0, 23), (0, 30), (0, 31),
  (0, 37), (0, 39), (0, 45), (0, 46), (0, 47), (0, 48), (0, 49), (0, 50), (0, 51), (0, 52), (0, 53), (0, 54),
  (0, 56), (0, 57), (0, 58), (0, 59), (0, 60), (0, 61), (0, 70), (0, 71), (0, 72), (0, 73), (0, 74), (0, 75),
  (0, 76), (0, 77), (0, 82), (0, 83), (0, 86), (0, 87), (0, 88), (0, 89), (0, 90), (0, 91), (0, 92), (0, 93),
  (0, 101), (0, 102), (0, 103), (0, 104), (0, 105), (0, 106), (0, 107), (0, 108), (0, 112), (0, 113), (0, 114), (0, 115),
  (0, 116), (0, 117), (5, 127), (6, 127), (7, 127), (8, 127), (9, 127), (10, 127), (11, 127), (12, 127), (13, 127), (16, 127),
  (17, 127), (18, 127), (19, 127), (20, 127), (21, 127), (24, 127), (25, 127), (26, 127), (27, 127), (28, 127), (29, 127), (32, 127),
  (33, 127), (34, 127), (35, 127), (36, 127), (38, 127), (40, 127), (41, 127), (42, 127), (43, 127), (44, 127), (64, 127), (65, 127),
  (66, 127), (67, 127), (68, 127), (69, 127), (80, 127), (81, 127), (84, 127), (85, 127), (96, 127), (97, 127), (98, 127), (99, 127),
  (100, 127), (0, 127)]
def dictW : Nat → Nat
  | 0 => 0xf0f00000f0f00000f0f00000f0f0000000ff000000ff000000ff000000ff00000000ffffffff00000000ffffffff0000000000000000ffffffffffffffff0000000000000000ffff0000ffff00000000000000000000f0f0f0f0f0f0f0f0000000000000000000ff00ff00ff00ff00000000000000000000ffff0000ffff
  | 1 => 0xe0e0e0e0e0e0e0e0e0e0e0a0e0e0e0a0cccccccccccccccccccccccccccccccccccccccccccccccccccccc00cccccc00aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00ff00ff00ff00ff00ff00ff00ff00ff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000000000000000
  | 2 => 0xf0f0f0f0f0f0f0f0f0f00000f0f00000f0f0f0f0f0f0f0f0f000f000f000f000f0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f00000f0f0f0f0f0f00000f0f0f0f0f000f000f0f0f0f0f000f000f0f0f000f0f0f000f0f0f000f0f0f000f0f00000f0f00000f0f00000f0f00000eeeeeeeeeeeeeeeeeeeeeeaaeeeeeeaa
  | 3 => 0xffff0000ffff00000000ffff0000ffffffff0000ffff00000000000000000000fff0fff0fff0fff0ff00ff00ff00ff00fff0ff00fff0ff00fff0ff00fff0ff00ff00ff00ff00ff00ffffff00ffffff00ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000
  | 4 => 0xffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff0000000000ffffff00ffffff00ff00ff00ff00ff00ffffff00ffffff000000000000000000fffff0f0fffff0f0ffff0000ffff0000ffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ff000000ff000000
  | 5 => 0xffffffffffffffffff00ff00ff00ff00fffffffffffffffff0f00000f0f00000ffffffffffffffff0000000000000000ffffffffffff0000ffffffffffff0000ffffffffffff0000ff00ff00ff000000ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffff0000ff000000ffffffff00000000ffffffff00000000
  | 6 => 0xffffffffffffffffffffffff00000000ffffffffffffffffffffff00ffffff00ffffffffffffffffffff0000ffff0000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x1ffe000000000000000000000000000000001ffffffe0000000021861861c000000000000000000000003c007e07e007807c0ff800007e07e07ffffffffffffff00000000000001ffe0001ffe003fe0003ff8007fffffffffffffffc0000000003ffffff80000007ffff
  | 1 => 0x40308600018700000000000000f000001f00f001f800000001f03fff0fc1f80001ffffffffffffffffff8007ffc0007ff8000000000ff83ff001fffffffffffffffffff0001ffffff0000001fffffffffffe0003fffffffffffffffffffffc0000000003ffffffffffffffffff
  | 2 => 0xbccf79e79e78ffffffffffffff0ffe07e0ff0ffe07e07fe1fe0fc03fffc1f81f81ffffffffffffffffffffffffc0007ff80007ff800fffc3fffe001fffffffffffffffffffe001fffffffffe0000001ffffdf0fc0000000000000000000003fff8007ffc000000000000000000
  | 3 => 0x22000104105000000000000000001c01c000000001c001801c03c4c03196186198000000000000003f000003f03f079c01f807e03cfe300c60061860000000000000000fc00000fc0fc000007e01f80f000aaa9455555540000000000000038e71c738838e01b71c6671732f1
  | 4 => 0x40008618018000000000000000f000000000f001f81f800001f00000c0200618600000000000000000007e00003c000007e007807c000030000186000000000000000000001f800000000001f801e0000000eab9c55d75d4000000000000003fe71c73f83fe01b71fe67f73ef1
  | 5 => 0x43300018600000000000000000f001f81f000000001f801e00000010cc20060060000000000000003c007e07c03c000007e000007c00043300000000000000000000000f001f81f0000000000000000000010c021861800000000000000003c007e00003c007e07e0078000000
  | 6 => 0xf81ffff8000000000000000000000000fffe001fffffffffc000003e07e07e0000000000000000000000003fff8007fff8007ff0043308618618700000000000000f001f81f00f001f81f801e01f03fd0cc21800000000000000000003c007e07c03c007e0000000000000
  | 7 => 0x83c0ffe001ffffffffffffffff0001ffe000ffffffe0000001ffffc0f0000000000000000000000000007ff80000000000000000000004330f81f81f800000000000000f001f81f00fffe001fffe001ffc000c03e07f87e0000000000000000007e00003fff8007ffff807ff00
  | 8 => 0x43f0001ffe0000000000000000f001ffff000000001ffffffe00002ff3de79e79e3fffffffffffffc3fffff83fc3ff81f81ff87f83f0003c0001ffe00000000000000000001ffe0000000001ffffffe000000f00007e0000000000000000000007ff80000000007fff80000000
  | 9 => 0x3c0f81ffff8000000000000000001ffe000fffe001fffffffffc000f03e0000000000000000000000007ff8003fff80000000000000003c0f81f81f8000000000000000001ffe000fffe001fffe001ffc000f0000000000000000000000000007ff8000000000000000000000
  | 10 => 0x7fc0f81f800000000000000000ffffffe000fffe001fffe00000001f003fffe07e000000000000003fff8000003ffffffffff8007ff007c00001f800000000000000000fffe0000000000001fffe00000001f003ff80000000000000000003fff8000003ffffff800000000000
  | 11 => 0x7ffff81f81f800000000000000fffffffffffffe001fffe001ffc01fffc0061800000000000000003fffffffffc0000007e00780000007fff0000000000000000000000ffffffffff0000000000000000001ff03fffff80000000000000003ffffff8003fffffffffffff80000
  | 12 => 0x1ffffff80000000000000000003ffffffffffffffff8000000000007ffff81ffff800000000000000fffffffffffffe001fffffffffc01fffc007ff80000000000000003fffffffffc0000007ffffff80000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xfff83c0000000000449295adb6bede00090000000000000000000030e1ffc0000000001c923e93648792354770000000000000000000003f8cc00000000000000bfe0001ede0019400000000000000000000001f0c0000000000c921a9000000035453
  | 1 => 0x21c00c30007c37248001f24b2496a40000001f536c0000000000000070000c000300c9200054900004a90000000000c90000000000000003ffff00003f0000db6fff00000016db4b697fef800000000000000000003fffffc0000000001db6bffb6dafb7b5477
  | 2 => 0x3de0f33c3c78000db607e0db0db605a06de1b60ac00000000000003f0703c0c0fe332edb5b6d6d00006ff80007ff800ed00000000000003fc00ff0007c376da001f6fbb6d6a40000001fff6c0000000000000ff003fc000001db68007dbe24940000000004ab88
  | 3 => 0xffffffffffff801e0c838307ff3249c81d243249ea5c921a49d53fffffffffffffcc6633cccc99afcbf012497f0bf079c13f82fe17cfeffffffffffff3198cf3332663f2fc04925fc2fc1c504fe0bf85f2fbfffffffffffea55aaaaaa557a878e71c738878e0bb71c6671732f1
  | 4 => 0xffffffffffffc21f00c0c387f3f249b01a00f249fa5f921401f514fffffffffffff080c33030e1cff0007e02803c923407e487927d436ffffffffffffc0030c00c3803c8001f800004000901f921e4800093fffffffffffee77bbeeeeddffcffe73cf7f8ffe7bf73fe6ff77eff
  | 5 => 0xffffffffffffc21f0cc3c3803cf249f81f24c001901f921e49202b3ffffffffffff087c330f001ccfc927e07c93c925007e480007d49affffffffffffc21f0cc3000000f249f81f248001001200000120223ffffffffffff087c30030e1ff3c927e04003c927e97e4879220065
  | 6 => 0xffffffffffff03e3f0fcffff3f4492924a4bfffed5bffffedfffcdbfffffffffffc0f8fc3f3f01ccd124a49292ffff9007fff8007ff12ffffffffffffc21f0cc3c387fff249f81f24f249fa5f921e49f53ffffffffffffff087c330f0e1f03c927e07c93c927e96c00500680c9
  | 7 => 0xfffffffffffffc03ff000007c38925ffe09032486a52494120d514ffffffffffffff00ffc000000022497ff8240000000492504800000ffffffffffffc3fffcfffc0733f6dbfa5f6fffff401fffe001ffe6bffffffffffff0f8ff3f3fe1cff124fe9292ffffb407ffff927ff36
  | 8 => 0xfffffffffffffe1fffc3fff83cfb6dffffb4c49395bfffffff202b3fffffffffffff78ffcf0f1e00236dfff836c36d816c9b786d82b00fffffffffffffc03ff00fff83c8925ffe090449295bffffffe00093fffffffffffff00ffc03f000c22497ff82411248007fff84800000
  | 9 => 0xffffffffffffffe3fffcffff3fcdb7ffeadbfffed5bfffffffffcdbffffffffffffff8ffff3fffc0336dfffab6ffffb56edb7d6deab00ffffffffffffffe3fffcfc0733cdb7ffeadbfffe401fffe121ffc4bffffffffffffff8ffff000000336dfffab6e24900049250484ab00
  | 10 => 0xffffffffffffffffff00fc0730fffffff090ffff401fffe12080003ffffffffffffffffc3f3ffffcffffedb692fffffffffffd25fff53fffffffffffffffff0fcfff830ffffb6da4bcdb795bffff4972ac03fffffffffffffff00003ffff03fffc924003ffffffa492d25a0041
  | 11 => 0xfffffffffffffffffffffc0733ffffffffffffff401fffe121ffe6bffffffffffffffffffff0e00f3ffffffffff2496407f6d7da4abacffffffffffffffffffff000000ffffffffff892500124941212ae23fffffffffffffffffc03fffff3ffffffc243fffffffffffffa0065
  | 12 => 0x3ffffffffffffffffffffffff03ffffffffffffffffedb7d6deabc9ffffffffffffffffffffffff3fffffffffffffffd5bfffffffffefbffffffffffffffffffffffe0f3ffffffffff36de56fffffffcabac
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 5, 0 => 0xb6885a3cd6
  | 6, 0 => 0xc2899a64e31eda689d938c7b6885a65035c0a1f69938c6
  | 7, 0 => 0x2da0e30b2897c2879a65738c802884e30b2847b689a169938c803079a64e3057c2daa89d938c801a64e3091447cb0a2769938c8c2aa1e69938c802885b64e304702d84e30b2857030a1e64e30a7030a1e68e30b702864e30a244702879a64e300702868e30b244702da2169934c702da2285a38c702d64e30a245702164e30a144702d68e30b245702168e30b1447b69a2169938c8b6ba2169938c8
  | 8, 0 => 0xc2da216995ce3240b6169944e3058b6885a65538c2640b6169938c2458b6ca2169938c1240b6885a65338c802da2785a38c2e2da2792169938c9b6aa2169944e326daa885a64e309902da2169938c0a00c2d85a64e3058beda2181a64e3270b6aa2169938c9b689e169938c1240beda1a64e309802da216995ce3200be885a64e304802da2585a64e320002da1938c2897000a2164e30a11c0b6169954e3058032c2885a64e320002da1a38c2c97000a2168e30b11edaa885a65538c9beda2169944e326fb6885a64e309902db2869938c2600b2885a64e304802da2165138c2a00b6885938c2898
  | 8, 1 => 0xb689e169954e3240b6785a64e305802da2169958e3200cada1a64e309802fb6885a38c2e00ca885a64e3048030b6869938c2600c2885a64e3048031b6885a64e320002da2138c2ca702da2169938c1e00b6aa2785938c802da2179938c2a2fb6ca2169938c902da2179a38c2e00b6ca2164e30a802eb6885a64e3232b6885a65138c9cada2169938c2640b6ca2168e30b802da2175a64e3200b6869954e3098000b5a64e30915c002169938c144702da2164e30a1200b6885a64e306802da2168e30b1200b6869938c2488beda2169958e3240b6aa1a64e309802aa2169938c122da2785a65238c9
  | 8, 2 => 0x30b6885938c2a00cada2168e30b8030b6885a38c2e00b6885a64e300802da2769938c2600b6869938c24780289e169938c122da2169944e3049b6885a64e3091240b6885a65838c802fb6169938c1600b6885954e30a8000b6164e30a15c0c2da2769938c8000b6168e30b15c0b6885a65238c802d85e69938c1600b6aa2168e30b8b6ca2169954e3272b689e169938c9000c2879a64e31edaa885e69938c9000a1a64e30911c0b6885a65438c802d85a64e3051200b6885a64e301802da2171a64e322daa885a64e304902885a65138c1200b688e169938c802885a64e3040a00a2169938c2448
  | 8, 3 => 0x2da2168e30b2600a2169938c103802da1a64e3091200cada2164e30a8
  | 9, 0 => 0xb6aa2169938c8beda2169938c802da2164e30a702da2168e30b7b6885e69938c8b6ca2169938c8b6885a64e3048b689e169938c802da1a64e309702885a64e3047b6885a65138c8b6885a64e3098cada2169938c8c2da2169938c8b6885a65538c802d85a64e3057
  | 10, 0 => 0x2da2169938c7
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 5, 0 => 0x2f2c7da8
  | 6, 0 => 0xc7f1728fb006489ea576f4640b9d7ddf
  | 7, 0 => 0xdbaddb42da5aef53da05e62fc4946e84c33e000dc246b3c0bbb15464b72b7904b609b1c3a7ece3e19092b3a07afc5ae474ef5ea3736faf3b6e0e4e386d62b2fa5f5dac625be4994229fc7cac2854879923ef806b22478b581776d82914ed9db0
  | 8, 0 => 0x912dd93690f3fe18894c935b84a2e5e68427055182faf0d38206b937805ec42480349195801d00d07f90ca9778cdc72e779f56d97498593171925a98708e54b06d6bf2f16d29fdc26bddf6566a81586f6403ded462024a2361c86f05602079f25dfabd5058b5df2557edc10f57046115558aa583549420bb52ec2ba84f96a1804e0880db4a4f86e1493d5a9349037f75485f14ef46b914f542a55cae429b4c393d1b38973bcf312b39001da436eb91952d6562bd29b7434b2083192e1d90ce5d1d5483d91be8d94a1bb8e8641986c9dc17ded4c916e7228113aa1fef1379cd9b11d1d88809b2d4370617e63904cbdecd03eb217b02432c68020de1b800c1da4c
  | 8, 1 => 0xfab4de0bf8e3b4b4f1578a1bf146191beea9ec6ceb391cdae89cf02be1bbdfc0dc0f25badb21a509da6730a7d9dea1f7d8929a8bd6cce9dbd275a6bbcea57d58ce6ba23ac9f737dac85ea5f9c4da37fbbfe0fc02bb2a57afb909d4f7b3ce74f9b2c84d3db2acadb8ab3ba194a73d9141a63c6279a37d83c69d666ff29908142f93c2b9709379086792e903039276b204
  | 9, 0 => 0xf9034649c1fff3ebbdf5ef6ab7e8f329af6b4932a85a470995c6afa9807e4b485152bc354faac72239d9d411388dcca529120b742675dec506716fb106379493
  | 10, 0 => 0xf5c1e1c3
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 5, 0 => 0x65821e55427bb9a8
  | 6, 0 => 0xf5c1e1c3cb165abdcaad4420ca675873b2c84d3da9ec493386e6721381341b227d734f8462251a4a54bc24ca4e03fe823c7957e337ccd4c912b683de06390c9f
  | 7, 0 => 0x1d9bdb111d5483d91c00901a1b26c84b1ad1b97a1a1c82fa1808da5c17d729ca17783c4117538c741747b2841747a4081700f7a216454da515bb0baa14919ab41408644a127e57e212473d5211f6db6411e9d468116f460b116600651137573e0f7efd7a0f5d9e8b0f597fd30efe4c790e8ac8920e872fd70d6a8c160d1c33200c99f53e0b981c2b0b59b28b0ad48c120981d3ad095f735f087045ae08701c03078dd356078083df070f36df06fb65e006d1bb8e06716fb10637949305c3c61404d9a7cf04d594b9048d14da045eeff7036691890329895b02dc0894028709f1022d0d77021d153e019a5ee60157cf4600c4bf4d00489980003633fd0026911f
  | 7, 1 => 0x37ff9858379c6cfe378b6cbb3719492936fa617c35f477eb354111dc348f131f3482fb0034155082336a75d53368520a32946e5a322c960f31bfc31131b7b78c31b2982a318f70bd3127fb6c3125078c3100eee130503a852fe77baa2fe3e40c2ea05a0e2e4a7f1b2e196d912c64aae22bf4d7622be03ed72b9192872b41ca342abd197e2a1d0d122a03608a298b847d294f1d8329120b7429040fdf285e56ff283d416127df470727b97a81279501a82735c861272beb0b2675dec5262fe26b2596d74e2536e78d243824ce2434cb1023dfbcf2226056dc219f2c021f7774f91f283d5c1ee619251ec089181e586ace1e342a0d1dfcd02d1de00b151db438bc
  | 7, 2 => 0x4d6eb7ae4d1e16e64cc58bd14c78fead4bdfe6ef4bc78a2c4b669baf4b07dda34aa9bb094a4f47544a37f1dc4a1a944349dbbe0149b3d4d649945e43498b9cf6495fe89048bd04fe4641a09845f8504445f6978b45deb19645db1b5845672f94444d9773443496bf438f985242999380427c286a41d695ec4144679e41290786411f8a5541158549411423c140c0f575404cc28c3fa31c2f3f9036fd3f0f57df3e7193903e4fc0b33d454b8c3d3afd0f3d2e6c6c3caf9c773c73073b3c590d6e3b8c944d3b6a26fb3b23249a3b0b04903ae3513d3a7d46c03a37976c39d9d41139ce8b86399b6b2739754e4b391ea2fc39001da4388fa259388dcca53837d316
  | 7, 3 => 0x672e5f9666683edc665fa6526605d54065e75f666531d4f664ceb8176454f08e643ee7096403ded463a3035962df83d3625ead1d61bbbbc2617c0ceb6138d1b761378ec0612750956065c2ba5fecca4b5fa4d81e5f52a40e5e89c6ed5d99f6c95d503d165c3313965c31f52c5bf676135ae52b595aa0341b59e22f1358a3b9fc5848feaa58375ac257fff2fe57dfe80d57dbce755715c0c6568f65af5633fe3c54a4c734549bb93353f48c9853f2bec353debb955386749d536172af528dd2c4522a5e8151ece33051e87a2a51bce57b518ca213515f20bf5152bc35513cef9551112d5d5082696e5044ee1d4fe8ba424faac7224f9dbc344f13db7d4df42bd2
  | 7, 4 => 0x85cc3ffd859de35385472c48849075ed83aac9fb82e880da82c6aba68272881b821981f681eabb2b807e4b48805f7c748037722e7fdf105f7fbfb8df7facb9a87f90ca977eb3cc007e8379ac7cdb84997c1837827becac2d7bdebd9c7bd700767bb5b45e7b0007fb7a821b737a4b933e79e69e2779ce9be678b1b9db787246c677ccfbf576cb824776a3cf857698947a75d5985975a8b81d758592217525d81874eb744c74df514c7315b47572cb70ab71c820c3709c93377080dce76fec68ee6fa1754a6f3b7ddb6ef53d666e47f1bd6e4473db6e41cc5e6de513aa6d6bf2f16cc15eec6ca827be6be830ce6bcc27db6a1ba304699732bb697569b5695fb721
  | 7, 5 => 0x9d7dc9d49d73e40d9d666ff29d4960629d17a9339d0708709ceb2dc69bcba1c79b2df54e9b0e7add9a2e88599a2d69a299c80ab299a0015f995e7209995da6bc98869346987c034698643a899859b166982a5f6b97fc6ffa96e36a509659b24d95c6afa995b694da95b5ebd894bb0b74937908679350aa7b9330b6b792e1d165926bfe4492660d1992519f6792486e12920b12e69157f40090d6e152905ce86890068b118fac8d168f7bd1178f68bf158e30048f8de145938d4a93738c0a9bdb8bfe8c078b8196138b3775a48af611218aa33c1c8a507f4689d06278894c935b88f513ce8877a2bc885e2fea8774351086c2947586aabcaa8664156685ee4384
  | 7, 6 => 0xb7e8f329b7dee2b4b7c650b5b7b7796bb7ab10d8b6c41454b5f42d7cb5a6deb1b4909157b2da52d4b1c2c106b19e1497b18eab89b1418643b140f2d6b0f2795eaf98fdc3af6b4932af3c1242af01138dad546ae1ad51aa80ad10f855accf0336acac7606ac8d7fadac72c2c6ac68b251abed6a17abc4f92cab7994b4aae93be8a975de2ea85a4709a83b362ba7dd48eea797f572a762367da712e35ba6dacaa1a6c39427a56c9873a4c37b97a4153c0da409c9b5a3ef670ca31b8684a2e566f7a2666041a1f5e37ca17b0f91a175bd3ba170b346a078ffeb9efacf559ef289db9edbb6c19ed10ad89ec24b3a9eb5c11d9e4ad3aa9e4a34b79e32a3f29da66db9
  | 7, 7 => 0xd4d35506d46afd9bd4510c23d405aaf0d3ef8762d3d139b4d39a30c1d2609a95d249e05ad248e7c4d1de7167d0ddf05fcfc73533cf82b708cf2fe83acf0d8ae5ce966204ccd21b16cc3e8690cc2f177ccbd08d46cb2a2603c9ff4197c9a46dfec975bac7c95144b6c7ae841cc5e77dafc5533463c4da37fbc49ee2f1c46525b7c43134a5c429b40cc3bf8b36c3a2b42bc2d62eb4c283453dc26c78aac227f392c1fff3ebc1d182e6c19326e8c00ea11ebfc24c01becd91b6be944e28bdf5ef6abd23a7fabc3f788dbc2cb455bbcdf830bbb51559bb7c1314bb664d64bb3be6bfbb0c7b76bb04d64cbaf97fb2ba9299eaba2b0827b9640798b950fa22b8831a24
  | 7, 8 => 0xf04dfd30efda3c22efa0cd44ef2958c8ee6ee67aee121ff3edf4818fede4c57decb547c0ec8a687dec857abdec194856eb83b444eb7ed08ceb3fdb29eb3e3da6eb2e6691eb26ace1eb07a31ceaa360f7ea9a76a8ea5122c5e9ec327ae9d05c34e9376f0be8a7c7cde80cdafce778de63e67049e9e5c7dff2e554ed10e51cd897e3d7733fe3b33239e3a1bae8e35ec03be35b8220e2efdb1de2e917ffe1bbdfc0e19f4be5e19d91fae0f971d9e0ef8ae1e05cc130dfebbc59df608cb9df50c136df47f0cfdeb3f6fcddf143ccdc8f9c23daf1448cdac2f018d9e87a86d8bf53ded8b9c498d885900cd8759f02d8165404d7863c4dd6829fe2d59c3c38d5361eca
  | 7, 9 => 0xffd182e2ffc52258ff9ffefafec75f9ffe82b478fd8c452afccef0d4fc35a9fffc0bf24afbb5d231fbb2719afb9a9d40fb7386a3fafb3f4efac16430f95f3835f9581c61f9034649f8d493e5f887abe2f7b33ed2f64029f5f5c3ac40f5c1e1c3f5b4e64af598b16bf4e28cfdf4e1acaaf4c568a4f4563f6cf453b4eef42810cbf4176845f3dd8d31f3bb39ddf34dcf26f3132810f1f5f243f1f46c4cf178de23f100cc95f0863f76f055ea45
  | 8, 0 => 0xe99d7590e8372e60e4076d70e3bbc5e0e01e1400d7fac5e0cffca580cfa1c960cd260b50cc041780c859f6e0bd7b74b0bb3c2ec0ba1486e0b7b83700b65a85a0b2a6ba20b1be5f90b172fa80afc23a40af0fb1a0a1d138c0978f91909542e9109500125092b8f9c08ee97cf08b60375089539ba087082ca0836a7ac0793278c074ea96107332d7c06d4a107068f62ed06198fcc05e9753405bdf18305b520ed0577d0a3053e39f6050a3367049d6dc8049046450454a63104237fd402f66af4028c0c5702545a1201a337ca018133db016dcc220156cd3a00fb329900de6d8100d05bba00cd92f600b899dd00b084d100a7c6ae007314780037ac00001054b4
  | 8, 1 => 0x1eeb40381eae64c41e35f3271dfa53131d7e0a4a1d625d581d20df691c1d05681bbb5a841bba68451b7f24921b28d11a1afb66c31ac888a61a9fcc221a83070a1a74f5431a68275a1a3925431a2beea619f3583919c6c4dc18d5444418a750cd1884d9661814e4f417fc49a717e28e5a17d9827217d470b8179cf89417419b011718e96b158010611567d7e4154661ab151e44ce145b8e7c145042191420dcfa13ea649a13e3525113b04710138ec9f9137204e11363f31a135b70b11350c6a7131c22af12a84d06126fdcc21248fc78120851fd11d01b4311b5f326118ff68a11448ad5111f9f9510fcf50c10b499f810adc8780f3e57700f2134290f1c1fb4
  | 8, 2 => 0x2f9ab8592f626d3d2f24a9ea2eb09cc82e402b722d90117c2d3476db2d17b1c32d099ffc2cfe8baa2ce5cc8a2cb515d62c89ff622c7b3ab82c536ffa2c2ea6ad2c2107d92bf09ce82be35a9e2b57d1a32b4356032b111e8d2b00ede02ab77d3a2ab03c452a950ad32a68081829c1e49c29b4e674299086d829860cfb29547039292a725a28ff9b7b28ed15c028aa56f72874f1de2819ef892813a7c1275e4f8b25f302ce25d63f4c25b927b02506e67f248712d32478b27c242c3cd824188f44231d76192300b10122f29f3a22d0bd6922cc87d8225ac53f2239d343222ca4be21e7683221cbe98421b34858213df3fd20d7c705209b60c620644a5a1f46ec6e
  | 8, 3 => 0x3ed8eb393ed789053e9dade73e7b4a083e3f71853e1548593daf50223d454b8c3d43d3a53cb865853cab3b713c7b23013c34df3a3bfdefc83bd8e72a3b9177683b6c5e193b66303d3af1b8743a9ed3123a8cdfbe3a3529f23a27b2b73a17dd903a08e3e339f6b43839e9825539c199623987be443960505639126c7e38c5fb0b388dcca538432ef537befd2a37b85b4337b3d72f37a329a037a253e1372c3fc837256cb335c19ef134ce7dfc349c76be347c531833d7e4a3338d7836336c71be335fc5233316b08e32f7e1ba32e1b0b032a2a9f7329a61ca31e092cf319a664031790a41316c405d31695f9d3166996e31608b223125f6f530dc58212fc44b4a
  | 8, 4 => 0x5147c329514654294f7017184f55b1994eff9c054eac42e24e476e524df4d97a4cd27fc54cbc5d704cb984ea4c9d8e9c4c8dec6b4c7405ab4c72a3bd4c58b0ad4bbe377f4b1918a94af321db4a8961ff4a7a18654a36c10049fa797b49e94c6949af714b4932a12548b258ef48939e9148938a1b485649aa474cb6fe4727ae96462e98eb462486874607535145f771e24522009744e8257944e0203b4493f36c448b81e74479810c4454d5ce441a09f3440db4fa437bd12c42dbd623429993804279d6044243f38c41b954a341a420be41934a8141696c3a4156acdf40d1e0f1406280f64058195240233f1b4003b0793ff3b1183f1d96c23f16798a3eff9d3b
  | 8, 5 => 0x61d650cc617824c86127509560fb2eb960f664b360a201046097cf70605a5510601d7a365fd269615edbf8195ed172ca5d99f6c95c547b085b6696ce5b659f0f5b0e05c35a583a1159d5f68759c6087659c56d2059c099e6595b672e591d08e258ffb6e558ed73af58ca6a1f58c8d45758c4358d58c343a4587d84c258243a84580f5fc257ef773357db691a57c7efc4577513cf56f1b81f56e9808756a36fc75633740755b01864555555085543815a5539458554fda57154f06fea54b93f2354868b3e543b020354314da953fd039a53a4418f5392afef537264d15351cf4e52df7c06528dd2c4528958965213f08251f39fd251a9da3b519ed554516c8299
  | 8, 6 => 0x71892d89717b1bc2714f526b714140a470f3e5f970d44f526fbb95ee6f685f576f4ece2e6f2c5a3f6f08fe476ed286146e35d8106dc06a446da2b07c6cfcf5106c89e82c6c6a5c636c2e5f6b6bfda4656bd1d05a6b98395b6b57cced6b122f7b6aeaedb26ae257ff6abd067b6ab7d1e46a8dd1136a8d91556a6fc41c6a27a20769edbb7d6998abfb6941c9a768eca5f0688bdf6967c29c5a670c5de267082afa65a7f1b465266fab6502caa0649363da648737326454f08e6437c939641b0421640cf25a6409dedf63f19f8563dc6de263d9eb8963b6c334638bafba633cc7f06332ef6762cdb43562a76eed626d93cf626bced96231f3bb6204c1d16203ae78
  | 8, 7 => 0x82913f79827d5e6182703ded81ff527c81ae7a72819c95a780f3754e80c96f7080494b6a80056adc7f8214027f599c087f0e61307efc41e87e69425a7e2ce4147df999f07dd443ca7d7f986b7d51b0c97ccece6f7ca5bef37c7bb2c47c05a95d7ba95b5a7b803d507b7aea557b1107587ae6790d7ad3bdb17a467e047a22df9379f3cd2a793ff9c279061ea478be927e78bca701788a64f777dfaf8977dded847796625a7788a7a5777c8f867777b771773e5d8b76334bb275ee6d4775e033d175545f4b74b36cc27469e82c7415e35273e27d5573971f03733dda067268cf16723fed65721f221d7212fac572018d4271c8d40d71a5f2a171a565177199ee94
  | 8, 8 => 0x94c3cbe194b67a0194a2290594882bcd94468e649429c94c941bb7859322a3da9299023c9205fc5691aa61b5918d9c9d917f8ad6910f0a6290d52f449090c03c9067db2a90034d1b8fc696028f8fdc3b8f84cd5a8f278ce78e5b58088e0f950e8decd2e58da34f8f8cc7c5708c8dea528b4f7ecd8b1580368b0ee9708ad300848a3401928a05908d89b8d58988ad97d088abe5ba889f072c887f30c08873cb31884897f5884555a28810e07687da719987b4ac9b877f784a8706f82d86fb144f86edc978864bd7ce862ad06985f0f54b85af0ce385480ab0850c6a9c84fd79cf8497328f845d7ec683bfafce83a7478f83a0e0fa839a5b0b835cdcbc82abde01
  | 8, 9 => 0xa3292f8ca2a63d0ca227ae5ca2197813a21581d9a20f6877a0926301a01080109fffde659ff6874a9f1b9f6c9efacf559e93ee6a9e73fc739e62666b9e3bcc189e0f73929db0f2129d90fc569d5b89a39d34bf6a9d0da0a69cfae44c9cd4a2cb9ccc07609cb1a1679c8e39ce9c4f5c8e9be095859b5afc4d9b4242899b0738959adfc0409abcb7279a7e89479a6f1c529a305c0c9a035dad99fac0f599aa0465998e4d58998160d8994468d6990ccead98a5411d984d4e83983eef02983e610f9822655197e25c9897c5c2c29778dd5397383e08972ac9ef96a5c512966517d1960fd34d95d4333995c6afa9956aae839525ea329517c59f950be9fd94ca98ed
  | 8, 10 => 0xb3270dbab2d2d6a2b249daa6b2142c42b1da5124b183e53fb16a5c4bb132484ab1137976b0e88e97b0dea830b0d076d1b06ee884b06e6befb0354eefb02493b6afaa3173af98ee4eaf83ab41af686133af49d023af1d0939aee2f3eead88bb71ad4d1b5daccc3484acc67250aca85e22ac3eaf1eabe0c65eaba741d7aba5264aab9bab8fab5c56b6ab4651e4ab38d87dab203577ab1fcc83aa595a22aa0d880ca9fa4a78a9100cf8a8cb6c2ca8839fd4a84de9a8a83ca4a7a720db70a6c1f16da6b9760fa6763d97a670b501a62f3f7da602856ba569f1a2a50e5701a4f191e9a4e38022a4a602daa4289655a41dea36a4153c0da3c24f95a3a58a7da39778b6
  | 8, 11 => 0xc2bf3a08c29e5fdac2795133c26484bcc25cb579c1f11431c1e8a94dc1b73913c13753f0c12647a8c11744f5c0efa638c0d480dec053e708c03029d0c02a8012c01ad720bff50283bfe5cb00bfd55b2dbfb33fd6bf2edc2ebee42264bed74ce8bec66fd8be71a00ebe65a9e7bdfb9810bd4469d2bd392e7ebce2d9c6bc873f25bc6a7a0dbc5c6846bc0a55cebc00cc2dbbe79520bbd4b646bb60d124bb5f6b61bb3ae4b3badf4a12bac7849dbac284fabab47333ba9b8db4b9e80642b99334c9b8e4649cb8cff9d9b8472d5db7dee2b4b73595dfb5f3f617b54842c6b5374793b5303672b482eac9b4694caab45a7560b3dc52cbb3afa625b381a6b7b376b375
  | 8, 12 => 0xd28110d4d24735b6d24594e7d2244704d2189b56d1b88831d1949fdad186c1d0d1726eb0d16b6754d154f218d1299915d10c1cedd09d23cad03adc80cf881a55cf6427dacf511c5ecf043061ceecdc4fcec360adce9ded2ece576246ce2cc8fdcd9f8b86cd9e00d8cd80ec54cd775941ccf977facc293c90caee856bcaad4a3acaa1a423ca80977dc9ca4098c96ef595c9351a77c916d95ac8f2feb0c8e7d80ac8cefa8cc8988117c888a0d0c867ef50c85258bcc81b3b03c7dbda26c67aacabc66fea2bc56a7703c5415871c512e76cc4de855fc4963d96c47e9c4fc4776ec2c452ae14c4285bd0c4214646c3ff0704c3f62800c3dcf01bc34a362ac32b6756
  | 8, 13 => 0xe2ec0fa1e2e7efe7e2bb72e3e2a2ceeee1f58345e1bfd48ce1adf2dee1a00835e192a532e1818708e17e6240e110da6ae0c0605de0a62c1ce0a42080e01f4634e015970ddfb3be4fdf79e331dee2234fdee09818dea6bcfade2c994eddab8c32dd778287dcf776f5dcb44a84dc887696dc78aa70dc0b928cdbf056e6dbd8b98fdbb64e08dbaa70badb975fd1daaed263da943fc1da6a469cda4861d3d99765f8d95d8adad93e8c61d91cca71d90e440bd904eb8ad8c3b196d8b9c498d7fc9dc4d7a911f4d618e329d6011ce1d5fe964bd5aeef57d59e6e1ed56592cad5624fd3d537e7d6d5288c01d4b4c805d477408fd3833d98d3607d44d2b297bcd2af81d9
  | 8, 14 => 0xf1eac91bf1c10ed1f1874119f1686499f0b02ae4f0764fc6f04f0c7df04a7ac4ef96a41eef770331eece37fceea04ff0ee7f03d2ee4528b4ee1bda18ed28ea7aec723957ec43c939ec0f9158ec0e68d9ebd223c1ebb2ce38eb960920eb87f759eb6f964feb2631ebea88a74fea6ea30aea4bb160ea3d7e83ea2a6018e97364a9e91ee5f9e8d369a0e8ac9d5be8439a10e8160beee7d3c92fe7d16286e7aa9f11e74121dae734dc04e70ad7efe6c87117e6be2f5ae68af3d9e66e16dbe6647b16e65118bbe63c48d1e57c90a2e53efb9de49453bee491aff4e47e4ef2e478f815e46a47cce439958fe4308936e37248aae36225aae345870de342017ce311e9b8
  | 8, 15 => 0xfffe3a8affeb6acaffb82d63ff8bf32efee5072cfec75f9ffe6c91c6fe3d5adbfdfe216cfd68515efd08d2c0fcf578c6fcd759f5fca68050fc8c8970fc432861fc42faeffc3801bbfc375eecfc00e577fbe1d7bdfb8b5289fb7386a3fb4d83b3fb025962faec6371faeb5780fabfe53bfa660d3ffa64f7c5f99bd50cf9897f72f8e435c4f8bd02b2f7aafeebf7988980f699840ff65c08bef606c43af5c1e1c3f57b8747f5597891f5501d9cf541f297f53d9a00f521ac97f5081779f50592fff4babccef49da91ff4547f45f419416bf40d7125f3b0e09cf3a410b9f3833b80f34cd559f32f362cf2e325eaf2b3f0edf2857fe8f2373414f227466ef1fcaee5
  | 9, 0 => 0xfd8c2e70fc4a8ea8f8a07337f7c0f4dcf5c1e1c3e6e8fb92e49264a9e0009cf6ddcf75e4d5db65ebcf043061ce310a2ac8e7d80ac1d182e6b8bf67a7b81f6c9eb1eed1ecb1418643a1649e549ed41d53979e5bba8c85317c8aab6e5f805f7c747c18378277cfa2d2757b427b68906bd4672e5f966151ff5460f664b360d99f9b60cb8dd451f7e0ff51bc40eb42e322013939be7b347272a92e27fb1728166d1d20ead8521c0587e8154374e013d784e5
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 5, 0 => 0x2a286903d450d207
  | 6, 0 => 0x1400648830000000c0000000a0054441c00000028000000a000000180043441ea2869038000000500000014000000329aa61020000000c
  | 7, 0 => 0x2a22080000002c00000028000a104000000080000001c00090818000a104000000140000002c000000063544201000000141603880400000030000000b00000012000000030886900800000050000000a0000002c000000580000005000000099532081000a60820000000c000000001a52480400090830480a20200000000004344100003080001091030002c202000000000000003000000050000000c000000142403101000000080001420c0000000c00000030000000b0000000000000010000000200000009000000160000002c00a6080000000060000000a0000001c0000002800000080000c20c0000002400000058000000b
  | 7, 1 => 0x160e028800000000480109103000000181602880000000065354c2020000000a000000240000004848062010000001000000018008688300000002000000100e01880000000008000000c00000012000000182c03100610c92010000000a0000000800000010000000b0002420789510808000000200000007000000054d324808000000500000001000000140000001a9aa61026254c2020000000c00000018000b08000000005ca99240400000018000000280000006a6a98404000000280000004c350c206000000120000001400000028000000500000016000000300084881d354c203000000070d43081a9aa610100000000
  | 7, 2 => 0x10000000180000006000000090700c4000000000800000058000e1000000000a000000282c031000000000c0000c200000000180000000d354c2000002c2000000001400000008000000c0000000a0000001400a68818000000600024206000584100000005000000050000000b8454480400000050000000c000000100000001c0000002000000060000000400000000000000200000000000000040000001800000038000000a0b01c4000000001400a4881800121030002c2020000002c000000080149101002a220600058410000708300000003c4a98400000000042405100d354c20300000010000484180000002800c9106
  | 7, 3 => 0x60052041000a4082000000010000001000000020000000380000005000000140000002000000038000e100000000020000002c000b081800c41060002c2000000001400000000000e106000000060000002400000000000000400000014000000000000006000000070000000c0000002800000058000000c0000000a0e02880800000058000000a0000000a0000002c2c051010000000900000018000000200000000801491000000000e0004841b1aa2101000000050700c4040e02880000000034350c206000000020043441c0000002800c910600000004160188082c051000000a100000000100005840400000048000000b
  | 7, 4 => 0x2c2060000000400000030380a2010b01c40016028804000000380000008c4a8840000000018000000200000003000000119531080800848830000000b0000000b515348041c0310085806201000000061a5248000000004801491010001420c0000002c006408200000002000000180000003000070830000000b0001420200000030000708180000006001922060001841800000045354c2040000000c00000028000000580000003000000100000000400000038000e106000000020000003000000065354c2040002420c000000200000005000000050000000a0000001c0000006000000020001c20000000028000908200000007
  | 7, 5 => 0x120000001000000028000000b001902094d53080000000060000e1040000000e00000030000708300000003001902080042041400000048000a1010002420c0003841000000058000000b0000000c0000001800648830000000b0000001000000024000000480000005000000100001840400000025354c202000000180000001000000000000000c000000180000001c0000005000000020000001600000014000b0800000e1030000000a0000000c0000005d354c20300000019953108029aa6100000000060000000e0005841000000040000000b000000120000001708a69008000e1030000000a0000000000a68825354c204
  | 7, 6 => 0x60000002000000028000000500014200000000080000004d354c2020001c20800424407088490080006100000000180000000c0007082000000000002c2080000001400000058000000a0000000a0000002c000000480000006000000120000001400050820014c10400000016000000281c051000000000b0000000000000014000b081800c91060002c2060000002c00a68820000a106000000060e018800000708000000008c202c4034d530800000b08000000007000000180032041000000000000000200000014120388080000002800000050000000216048808000000500000009000000120000003014031000000000b
  | 7, 7 => 0x160042440400868840000e103000000140052440c000000580000003a6a98400000000300000002d354c20000014206000284000000005e2544201000000141203880400000048000000b00000008160488040000006000000040000c2001603880000000010000000b0000000e0000002c00000010014c1040020820c000000240000006000000040000000000038410000000200000002000000080000000c34a490000012101000000060a018808006488180000004000000180000002400a88838000000b0029220189310800000000200000008000000140000001800000060000000c00000018003204129aa610102806200
  | 7, 8 => 0xb014400000000200000002800000090000000a00000004000b08180000009000000160052041000000008010d106000000080000002000a88838000000ca6a984000a0188040000005000000050000000a0000000c2c07101000000090002c200000000200000006000000000021a2060000001c00050835354c202849924020002840c2c071000000000c000000020000002c00a88808000000a00024202000584000000002e24c42020000000e000000240000001000c91030000c20c0032441800000060000a106000000180000000000000028000000500000010000000140000002800000040000001000018418000000300000007
  | 7, 9 => 0x300000002800000050000000a0000003000000048000000a000000120002840c006488080000007000000080000001400a408200012104a6a0840c00000000000000200000008000000120000000e9aa61010000000b0000000000058410000000380000007000000140000001708a490080000005c4a984000002840c00000038000e106000000140003840c1c0510000000008a6a984040000000c00000020000000b
  | 8, 0 => 0xa0000002000000030000000b0000000c000384000064082001441020001c208000484080000001800161000001c208005304000000000000000050002c2080032440c000508300000005000000120000001c000000300000008002882040054440800000038000000c0002c20400000020000908100000003000000000004841800000020014d102000000180000000c00000018000000800292204000000140003083000000050000000c00000014000000280000005001922040054440c000000280000006000142040005840c0009083000161020002c202000000100000003001491020000000e00000010000000280000005
  | 8, 1 => 0x40000000c00a4880000000040000000c0003840c0000003000161030001c20c0005840c00000018010d102002982060000001400860830014c1020000000a0000001400000030000a100000000060000001800000028000e1020000000c0000001c0000004800000060000000c0000002000a6880000c91000000000c0005840000648830000000c00000014000000180007081000000050000000c000284100007082000000060021a2040043440400000048000000600000006000584080000005000000030002c2080003840c000000280000007000000040000002000070800014d1000000001000000018008488300000008
  | 8, 2 => 0x2a22040002841800000028010d103000000180052440c00848830000000400292202005344080007082000000080002c2000000001800000030000000600192200000000180000001800000060000000a00000028006208000006102000000100003840c00868810000e1000001c2000000001400050818014d1020001420c00028404000b081800000050000001400058400000000280000005000000060000001800000030000000900288200000384100000003000c41000000c20c000184080003080800161040001c2000000003000a608100000007001902080000000c0000004000000020021820c00038410000000400000006
  | 8, 3 => 0x2c204005104000000003000161000000000a0000000c0005080000000070000000c00310408000000600109102000000080000001000620810000e1000001c204000000100000004800000060001c204000000200000002800000070000001000018408000b080000000080000000c000384100000002001441020000000a000000200000001000000080021220400058400000308000000003000000100053040c00000020010d102000000080000000c0007081001091060000000200000030008688180000007000000100000000c00000008000000b00000010000384080000003000161020000000c00000014000000300016102
  | 8, 4 => 0x298200000584100000004000000060000000e000184000000002800000080000c20c0000001000000040000000a00000018000000180000004800000030000000e0000001c0000001800000030000000a0000001800000038000000300024204000000000000002000000060001420600000010000000280000006002982000000001800000040014d10000288204000484080000003800000050029a2000000000000000040000000800000010000000300000002000000050001c2000000002800a48800000000b0000000a00000020000000380016100001882040000003000070800000a1020019220400000018000708100000008
  | 8, 5 => 0x2c206000000180000002800061020000000c00000010006488100000008000000160002840000a68800000000c000000080000000c000000300149100000000100000001400000038000000a0000c2000032440c00000018000e100000000080032440000a6881000000010002c204005244000000002800161040001c200003104000007081000000070002c2000000002000000040000e1000002c204000000100000003800000080000000c0000001000000008000a10000000010000000180007081000000060000000800410418000b0820000e1020001420c0000001c000b081000000050002c20000058408000000600000005
  | 8, 6 => 0x288204005104040009081000121010001c2000003840000000048000e1000000001800058400000b081800000060002c20000058400000000500000001002a220400000024006208100000004000000080053040000000060014910200298208000384080000002000000060000000a0000000c0000003000000060029a20400028400000000280016104000000080054440800070800000a10200000008005344080000005800000060000000c0000001400000030000000400212202000000140000002001491000021a20800000030000308000000006000000100000001c0000001800000060029020800048410000000400000005
  | 8, 7 => 0x298208003244080000002800161020000000e0043440c00050810000000600000006000584000000004000000040000000e0000001800000038014910000000000000000200000002000000030000000a0000001400070800000e10200000010004344100000002801091020000c2040005840000050820000a10000000006005104080009081000000080000000c003104080000003000000030001c200005344080000002800000050001c204000000180000004000161020000000c000000200000006000061000000001000000014000000000000005001882000000000c0000000800000030029820800410418006488000000007
  | 8, 8 => 0x18000000180000003000000050000000c0054440800a8880800161020000000c0053440c00868830014d1020029a2020000000c0009081801091060021a208000384080000003000000070029820400000000000b081001491030000000c000000000000001800121030002c20400000000000508200000005000000080002840c00070800014c1030000000a0000000800000040010d1020000000800048408000b0800014c10000000000000000200064881000000050002c200000000100000005800000060000000a0000001800a8882001491020002c2000000001000000020000e102002122060000001000648810000000c
  | 8, 9 => 0x400000014000308000149102002122040000001800a60800000000600192200000284100000002000000050019220000000014000b080000000050001420400000028000b0800000000300288200000000200000003000000030002420c00534410000000200016102002a22040000002000a4881800000040000000c00000014000000300149100000000060000001400648830014c100000000100000001800a6881000000050002c2040000001c0000002000000060000000c00434418000000400000008000142060000001800000028000a1000000000600000014000000400000005000000080000000800000038000e102
  | 8, 10 => 0x2922000032440800a6081000000080000000c0000001400000040000000c00000014000000280000001001491000000000800000018000000380000006000000060000000400a208100151103000242040002840000868810000e1000000000a0053440c0005080000c410200000008000584000000006000161040000000c0003840800000018000000600000012000000200086881000000040001c20c00018400000000300000008000000160053440800000028000000c0000c20000000020000000280000005000000020000000c0062083000c41020000000a0000001800000040000e1030000001000038418000708100000005
  | 8, 11 => 0x1c20c0000002c000b081000000060000000a0000000c0000004800121040000000800000014000908300016100000142040000000400000018000000600000010000284080000002800000060000c200003244080007081800000010000000c00018408000000300000006000000060053440000070818000e1060001c2040003840400000040010910200188204005244080000002000000080002c206000484180003081000161020002c2020003840800030810000000500192200000000180000002800000080029820000530408000b080000c91020000000c000000100000002800000050002c20000000028000000300000007
  | 8, 12 => 0x60004840c00848818015110200000014000000200000003800000040000000c000000200000002000000010000000a003104000000003000000050002c2000003840000000018014c1000018820c000000180000003800161000000000a0000000000a60800000e106000000000000001000000030000000700000006000000140000002001441020002420400000020000000180000004002902080000000c00a48810000000700000018000584080000003000000080000000c0043441800000020010910300292204000000140005081000000030000000c0000001c00070810000000a001922040000001c00000028000e103
  | 8, 13 => 0xa0004841800000040000000c0029a2080053040800000008000000500000014005244000000002800000040000000c00000014006488100000005002922000000000c00090818000000200000006000000180003080000000040001420000000010000000600000004000000080002840000070818000000500000016000000180000004000000060029820000000030000b08180148104000242080005840800848810000000c000000100000002400000040000e1020001c20600000008000b08180006100000000100054440800000000000000500000006000000140000003000161020000000c00038408000000400000008
  | 8, 14 => 0x19220c00058410000b08000000005002882000000001800030800000a1020029220400000000000000180000006000000100004841000a6081001491000000000a0000001400a8881000c91030021a204003244180000002000c91010000000c00000014000000280000003000000080001840800000030000000c00014200005344100000002000000080001c2000000001800a6080000000070000000a0000001c0086881000000080000000a0000000c000b080000c91060002420400038418006208000000006000000100054441000000040000000600000006000284000007080000000090000001000038400000000200006100
  | 8, 15 => 0x80000002000a6881801091020029a20000000014000000000000005000000100000001800000010000e1000000000a000284080000002800000070000000a005444100064082000000030000000c00000014000000400016100002122040000001c000708200000004002922000000001400a68820000000400000010000584080084881001441000000c204000284000000005800000000000000a0000000c000000500144100000000080054440c000000300000001000000180000001400a4881000000080001c20800000014000000300000005000000080003840000a60810000000a0000001800000014000908300016100
  | 9, 0 => 0x800000010000000200000000000000000000000000000000000000800000008000000180000000000000080000000c0000001000000040000000000000010000000000000002000000000000000000000030000000300000006000000080000000000000020000000c0000000c000000300000002000000020000000000000020000000600000004000000080000000000000020000000000000000000000000000000
  | _, _ => 0
def widthAt : Nat → Nat
  | 5 => 40
  | 6 => 46
  | 7 => 52
  | 8 => 58
  | 9 => 52
  | 10 => 46
  | _ => 0
def NN : Nat → Nat
  | 5 => 1
  | 6 => 4
  | 7 => 24
  | 8 => 100
  | 9 => 16
  | 10 => 1
  | _ => 0
def CN : Nat → Nat
  | 5 => 2
  | 6 => 16
  | 7 => 619
  | 8 => 1024
  | 9 => 44
  | _ => 0
def facts : List SliceFact := [(Restriction26.dom, Restriction26.roots, Restriction26.goal, 9), (Restriction49.dom, Restriction49.roots, Restriction49.goal, 9), (Restriction57.dom, Restriction57.roots, Restriction57.goal, 9), (Restriction58.dom, Restriction58.roots, Restriction58.goal, 8), (Restriction59.dom, Restriction59.roots, Restriction59.goal, 8), (Restriction60.dom, Restriction60.roots, Restriction60.goal, 7), (Restriction18.dom, Restriction18.roots, Restriction18.goal, 7), (Restriction61.dom, Restriction61.roots, Restriction61.goal, 7), (Restriction62.dom, Restriction62.roots, Restriction62.goal, 7), (Restriction63.dom, Restriction63.roots, Restriction63.goal, 6), (Restriction64.dom, Restriction64.roots, Restriction64.goal, 6), (Restriction20.dom, Restriction20.roots, Restriction20.goal, 5), (Restriction22.dom, Restriction22.roots, Restriction22.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 51, 6, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction26.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction49.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction57.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction58.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction59.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction60.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction18.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction61.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction62.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction63.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction64.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction20.lower⟩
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
private theorem tagChecked_48 : ∀ i, 48 ≤ i → i < 51 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 3 48 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 51 → dat.tagsOK i = true := (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 (range_split tagChecked_36 tagChecked_48)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 1 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → dat.check 5 i = true := z5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 4 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 4 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 4 → dat.check 6 i = true := z6_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 12 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 24 → dat.check 7 i = true := (range_split z7_0 z7_12)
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
private theorem z8_96 : ∀ i, 96 ≤ i → i < 100 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 4 96 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 100 → dat.check 8 i = true := (range_split (range_split (range_split z8_0 z8_12) (range_split z8_24 z8_36)) (range_split (range_split z8_48 z8_60) (range_split z8_72 (range_split z8_84 z8_96))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_12 : ∀ i, 12 ≤ i → i < 16 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 4 12 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 16 → dat.check 9 i = true := (range_split z9_0 z9_12)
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
  · intro i hi; change i < 0 at hi; omega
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
def target (x : Fin 7 → Bool) : Bool := (340282364464803769142234884806350520320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [12, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_104013__k11_aux

theorem PEqualNP.Outside.V_meta_104013__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282364464803769142234884806350520320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282364464803769142234884806350520320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_104013__k11_aux.upper, PEqualNP.Outside.V_meta_104013__k11_aux.lower⟩
