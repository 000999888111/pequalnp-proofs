import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_78688__k10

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

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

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

def dom_63 : Nat := 0xffff0000ffff
def goal_63 : Nat := 18369900215343696008
def roots_63 : List Nat :=
  [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def decorated (pairs : List (Nat × Nat)) (w : Nat) : Nat × Nat × Nat :=
  (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)

def liveSearch (dm target mp : Nat) : Nat → List (Nat × Nat × Nat) → Bool
  | 0, ws => ws.any fun w => w.1 == target
  | s + 1, ws =>
      decide (ws.length ≤ s + 2) && coversD mp (s + 1) ws &&
        nextD_decor dm mp (s + 2 - ws.length) ws
          (fun next => liveSearch dm target mp s next)

theorem liveSearch_complete {dm T : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 &&
      !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true) :
    ∀ s ws, RunD dm (T &&& dm) s ws →
      liveSearch dm (T &&& dm) (maskP pairs.length) s (ws.map (decorated pairs)) = true := by
  have hleft : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    have hh := List.all_eq_true.mp hpairs p hp
    simp only [Bool.and_eq_true] at hh
    exact hh.1.1.1
  have hright : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    have hh := List.all_eq_true.mp hpairs p hp
    simp only [Bool.and_eq_true] at hh
    exact hh.1.1.2
  intro s
  induction s with
  | zero =>
    intro ws hw
    rw [zero_done hw rfl]
    simp [liveSearch, decorated]
  | succ s ih =>
    intro ws hw
    simp only [liveSearch, List.length_map, Bool.and_eq_true]
    refine ⟨⟨decide_eq_true (run_len hw), ?_⟩, ?_⟩
    · unfold decorated
      rw [coversD_eq, coversP_ok hd pairs hpairs hw]
    · unfold decorated
      rw [nextD_decor_eq hd pairs hleft hright]
      exact nextD_complete hw s rfl _ (List.Perm.refl _) _
        (fun zs hz => ih zs hz)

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

noncomputable def fastTail (dm target mp : Nat) : Nat → List (Nat × Nat × Nat) → Bool :=
  Nat.rec (motive := fun _ => List (Nat × Nat × Nat) → Bool)
    (fun ws => nextD_decor dm mp (2 - ws.length) ws (fun zs => zs.any fun w => w.1 == target))
    (fun s ih ws => nextD_cov dm mp (s + 1) (s + 3 - ws.length) ws
      (fun zs => decide (zs.length ≤ s + 2) && ih zs))

noncomputable def fastLive (dm target mp : Nat) : Nat → List (Nat × Nat × Nat) → Bool
  | 0, ws => ws.any fun w => w.1 == target
  | s+1, ws => decide (ws.length ≤ s + 2) && coversD mp (s + 1) ws && fastTail dm target mp s ws

theorem fastLive_eq (dm target mp : Nat) (s : Nat) (ws : List (Nat × Nat × Nat)) :
    fastLive dm target mp s ws = liveSearch dm target mp s ws := by
  induction s generalizing ws with
  | zero => rfl
  | succ s ih =>
    cases s with
    | zero => rfl
    | succ s =>
      change (decide (ws.length ≤ s + 3) && coversD mp (s + 2) ws &&
        nextD_cov dm mp (s + 1) (s + 3 - ws.length) ws
          (fun zs => decide (zs.length ≤ s + 2) && fastTail dm target mp s zs)) =
        (decide (ws.length ≤ s + 3) && coversD mp (s + 2) ws &&
          nextD_decor dm mp (s + 3 - ws.length) ws (liveSearch dm target mp (s + 1)))
      rw [nextD_cov_eq]
      have hh : (fun zs => coversD mp (s + 1) zs &&
          (decide (zs.length ≤ s + 2) && fastTail dm target mp s zs)) =
          liveSearch dm target mp (s + 1) := by
        funext zs
        rw [← ih zs]
        simp only [fastLive, Bool.and_assoc, Bool.and_left_comm]
      rw [hh]

def pairs : List (Nat × Nat) := [(6, 7), (12, 14), (40, 44), (34, 42), (1, 33), (1, 3), (40, 41), (12, 44),
  (36, 38), (10, 3), (13, 33), (13, 3), (36, 33), (6, 38), (10, 14), (6, 14),
  (34, 33), (40, 42), (13, 44), (9, 41), (13, 15), (2, 3), (13, 14), (40, 33),
  (5, 37), (6, 3), (36, 37), (36, 44), (5, 3), (5, 33), (5, 38), (9, 3),
  (9, 33), (9, 42), (10, 11), (10, 42), (34, 3), (34, 35), (34, 38)]
def inputWires : List Nat := roots_63.map (· &&& dom_63)
def target : Nat := goal_63 &&& dom_63
def inputDecor := inputWires.map (decorated pairs)

private theorem goodPairs :
    pairs.all (fun p => dom_63.testBit p.1 && dom_63.testBit p.2 &&
      !target.testBit p.1 && target.testBit p.2) = true := by decide +kernel

private theorem noProper :
    ∀ zs ∈ inputWires.sublists, zs ≠ inputWires → unorientedCov pairs zs = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem no4 :
    liveSearch dom_63 target (maskP pairs.length) 4 inputDecor = false := by rw [← fastLive_eq]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem no5 :
    liveSearch dom_63 target (maskP pairs.length) 5 inputDecor = false := by rw [← fastLive_eq]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem no6 :
    liveSearch dom_63 target (maskP pairs.length) 6 inputDecor = false := by rw [← fastLive_eq]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem no7 :
    liveSearch dom_63 target (maskP pairs.length) 7 inputDecor = false := by rw [← fastLive_eq]; decide +kernel

private theorem noFull (s : Nat) (hs : s ≤ 7)
    (h : RunD dom_63 target s inputWires) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h
    change 5 ≤ s + 1 at hl
    omega
  have hsearch := liveSearch_complete (dm := dom_63) (T := goal_63)
    (by decide) pairs goodPairs s inputWires h
  change liveSearch dom_63 target (maskP pairs.length) s inputDecor = true at hsearch
  interval_cases s <;> simp [no4, no5, no6, no7] at hsearch

theorem noCircuit : Lower dom_63 roots_63 goal_63 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
    intro h
    rw [(isConstB_iff _ _).2 h] at h0
    contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ :=
    reach_to_run (by decide +kernel : dom_63 &&& mask256 = dom_63) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist inputWires ∧ ws.Perm zs := by
    refine ⟨inputWires.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd
      (List.Nodup.filter _ (by decide +kernel : inputWires.Nodup))).2 ?_
    intro x
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = inputWires
  · subst zs
    exact noFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (d := dom_63) (T := goal_63)
      (by decide) pairs goodPairs hrun'
    have hbad := noProper zs (List.mem_sublists.mpr hsub) heq
    rw [hcov] at hbad
    contradiction
def skipCost (low : Nat) (bank : List Nat) (wire : Nat) : Nat :=
  if availB low bank wire then 1 else 0

inductive ProjectionRun (low wide target : Nat) : Nat → Nat → List Nat → Prop where
  | done : ProjectionRun low wide target 0 0 [target]
  | perm {s skips xs ys} (eq : xs.Perm ys) :
      ProjectionRun low wide target s skips xs →
      ProjectionRun low wide target s skips ys
  | one {s skips a r} (save : Bool)
      (h0 : negD wide a ≠ 0) (hd : negD wide a ≠ wide)
      (hm : negD wide a ∉ (a :: r)) :
      ProjectionRun low wide target s skips (negD wide a :: kept save a r) →
      ProjectionRun low wide target (s + 1) (skips + skipCost low (a :: r) (negD wide a))
        (a :: r)
  | two {s skips a b r} (conj ka kb : Bool)
      (h0 : (if conj then andD wide a b else orD wide a b) ≠ 0)
      (hd : (if conj then andD wide a b else orD wide a b) ≠ wide)
      (hm : (if conj then andD wide a b else orD wide a b) ∉ (a :: b :: r)) :
      ProjectionRun low wide target s skips
        ((if conj then andD wide a b else orD wide a b) :: kept ka a (kept kb b r)) →
      ProjectionRun low wide target (s + 1)
        (skips + skipCost low (a :: b :: r) (if conj then andD wide a b else orD wide a b))
        (a :: b :: r)

theorem Run.countProjection {wide target s ws} (h : RunD wide target s ws) (low : Nat) :
    ∃ skips, ProjectionRun low wide target s skips ws := by
  induction h using Run.fold with
  | done => exact ⟨0, .done⟩
  | perm eq _ ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k, hk.perm eq⟩
  | one save h0 hd hm _ ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨_, hk.one save h0 hd hm⟩
  | two conj ka kb h0 hd hm _ ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨_, hk.two conj ka kb h0 hd hm⟩

theorem ProjectionRun.toRun {low wide target s skips ws}
    (h : ProjectionRun low wide target s skips ws) : RunD wide target s ws := by
  induction h with
  | done => exact Run.done
  | perm eq _ ih => exact Run.perm eq ih
  | one save h0 hd hm _ ih => exact Run.one save h0 hd hm ih
  | two conj ka kb h0 hd hm _ ih => exact Run.two conj ka kb h0 hd hm ih

private theorem avail_from_live {d w : Nat} {old bank : List Nat}
    (hs : ∀ x ∈ old, Avail d bank x) (hw : Avail d old w) : Avail d bank w := by
  rcases hw with hc | ⟨x, hx, heq⟩
  · exact Or.inl hc
  · exact avail_of_eq heq (hs x hx)

private theorem kept_subset {x : Nat} {tail old : List Nat} (save : Bool)
    (hx : x ∈ old) (ht : tail ⊆ old) : kept save x tail ⊆ old := by
  intro w hw
  rcases (mem_kept save x w tail).mp hw with ⟨_, rfl⟩ | hw
  · exact hx
  · exact ht hw

private theorem projectedStep {d p w z : Nat} {roots bank old tail : List Nat}
    (hp : NatReach d roots p bank) (hs : ∀ x ∈ old, Avail d bank x)
    (keeps : tail ⊆ old) (heq : w &&& d = z &&& d)
    (step : NatReach d roots (p + 1) (z :: bank)) :
    ∃ q next, NatReach d roots q next ∧ (∀ x ∈ w :: tail, Avail d next x) ∧
      q + skipCost d old w = p + 1 := by
  cases skip : availB d old w with
  | false =>
      refine ⟨p + 1, z :: bank, step, ?_, by simp [skipCost, skip]⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inr ⟨z, List.mem_cons_self, heq.symm⟩
      · exact avail_cons _ _ (hs x (keeps hx))
  | true =>
      refine ⟨p, bank, hp, ?_, by simp [skipCost, skip]⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact avail_from_live hs ((availB_iff _ _ _).mp skip)
      · exact hs x (keeps hx)

theorem ProjectionRun.contract {low wide target s skips ws}
    (h : ProjectionRun low wide target s skips ws)
    (hmask : low &&& mask256 = low) (hsub : low &&& wide = low)
    {roots p bank} (hp : NatReach low roots p bank) (hs : ∀ w ∈ ws, Avail low bank w) :
    ∃ q next, NatReach low roots q next ∧ Avail low next target ∧ q + skips = p + s := by
  induction h generalizing p bank with
  | done => exact ⟨p, bank, hp, hs target (by simp), rfl⟩
  | perm eq _ ih => exact ih hp (fun w hw => hs w (eq.mem_iff.mp hw))
  | @one s skips a r save _ _ _ _ ih =>
      have ha := hs a List.mem_cons_self
      have heq : negD wide a &&& low = negD low a &&& low := by
        rw [negD_and_sub hmask hsub]
        simp [negD]
      have step : NatReach low roots (p + 1) (negD low a :: bank) :=
        Or.inl ⟨bank, a, rfl, hp, ha⟩
      have keeps : kept save a r ⊆ a :: r :=
        kept_subset save List.mem_cons_self (fun _ hw => List.mem_cons_of_mem _ hw)
      obtain ⟨p', bank', hr, hav, cost⟩ := projectedStep hp hs keeps heq step
      obtain ⟨q, next, hq, ht, eq⟩ := ih hr hav
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s skips a b r conj ka kb _ _ _ _ ih =>
      have ha := hs a List.mem_cons_self
      have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
      have heq : (if conj then andD wide a b else orD wide a b) &&& low =
          binD low (!conj) a b &&& low := by
        cases conj
        · simpa [binD, orD, Nat.and_assoc, Nat.and_self] using orD_and_sub hsub a b
        · simpa [binD, andD, Nat.and_assoc, Nat.and_self] using andD_and_sub hsub a b
      have step : NatReach low roots (p + 1) (binD low (!conj) a b :: bank) :=
        Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have keeps : kept ka a (kept kb b r) ⊆ a :: b :: r :=
        kept_subset ka List.mem_cons_self
          (kept_subset kb (List.mem_cons_of_mem _ List.mem_cons_self)
            (fun _ hw => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨p', bank', hr, hav, cost⟩ := projectedStep hp hs keeps heq step
      obtain ⟨q, next, hq, ht, eq⟩ := ih hr hav
      exact ⟨q, next, hq, ht, by omega⟩

theorem ProjectionRun.skipBound {low wide target s skips ws roots floor}
    (h : ProjectionRun low wide target s skips ws)
    (hmask : low &&& mask256 = low) (hsub : low &&& wide = low)
    (lower : Lower low roots target floor) (hs : ∀ w ∈ ws, Avail low roots w) :
    floor + skips ≤ s := by
  obtain ⟨q, next, hq, ht, eq⟩ := h.contract hmask hsub (p := 0) rfl hs
  have := lower q next hq ht
  omega

theorem ProjectionRun.atMostOneSkip {low wide target s skips ws roots}
    (h : ProjectionRun low wide target s skips ws) (size : s ≤ 9)
    (hmask : low &&& mask256 = low) (hsub : low &&& wide = low)
    (lower : Lower low roots target 8) (hs : ∀ w ∈ ws, Avail low roots w) :
    skips ≤ 1 := by
  have := h.skipBound hmask hsub lower hs
  omega

private theorem skipCost_perm {low : Nat} {old ws : List Nat} (p : old.Perm ws) (z : Nat) :
    skipCost low old z = skipCost low ws z := by
  have h : availB low old z = availB low ws z := by
    apply Bool.eq_iff_iff.mpr
    simp only [availB_iff, Avail, p.mem_iff]
  simp [skipCost, h]

private theorem unaryMove {dm y a rest s ws} {save : Bool} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm)
    (hm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest)) :
    ∃ next, (negD dm a :: kept save a rest).Perm next ∧ next.headD 0 = negD dm a ∧
      ∀ f : List Nat → Bool, f next = true →
        nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.mp List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  refine ⟨negD dm a :: kept save a (ws.erase a), (keep_perm pr save a).cons _, rfl, ?_⟩
  intro f hf
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  have slack : 1 ≤ s + 2 - ws.length := by
    cases save <;> simp [kept] at hh <;> omega
  have hmem : negD dm a ∉ ws := fun hw => hm (p.mem_iff.mpr hw)
  apply List.any_eq_true.mpr ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]
  left
  rw [Bool.and_eq_true]
  refine ⟨decide_eq_true slack, ?_⟩
  simp only [bne_iff_ne.mpr h0, bne_iff_ne.mpr hd,
    show ws.contains (negD dm a) = false by simp [hmem], Bool.not_false, Bool.true_and]
  cases save with
  | false => simp [kept] at hf; simp [hf]
  | true => simp [kept] at hf hh; simp [hf, show 2 ≤ s + 2 - ws.length by omega]

private theorem binaryMoveSorted {dm y a b rest s ws} {conj ka kb : Bool} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest))) :
    let z := if conj then andD dm a b else orD dm a b
    ∃ next, (z :: kept ka a (kept kb b rest)).Perm next ∧ next.headD 0 = z ∧
      ∀ f : List Nat → Bool, f next = true →
        nextD dm (s + 2 - ws.length) ws f = true := by
  intro z
  have ha := p.mem_iff.mp List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.mp List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  refine ⟨z :: kept ka a (kept kb b ((ws.erase a).erase b)),
    (keep_perm (keep_perm pr kb b) ka a).cons _, rfl, ?_⟩
  intro f hf
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  have hmem : z ∉ ws := fun hw => hm (p.mem_iff.mpr hw)
  apply List.any_eq_true.mpr ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]
  right
  apply List.any_eq_true.mpr ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]
  refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.mpr ⟨conj, by cases conj <;> simp, ?_⟩
  change (z != 0 && z != dm && !(ws.contains z) && _) = true
  simp only [bne_iff_ne.mpr (show z ≠ 0 from h0), bne_iff_ne.mpr (show z ≠ dm from hd),
    show ws.contains z = false by simp [hmem], Bool.not_false, Bool.true_and]
  dsimp only [z] at hf
  cases ka <;> cases kb <;> simp [kept] at hf hh
  · simp [hf]
  · simp [hf, show 1 ≤ s + 2 - ws.length by omega]
  · simp [hf, show 1 ≤ s + 2 - ws.length by omega]
  · simp [hf, show 2 ≤ s + 2 - ws.length by omega]

private theorem binaryMove {dm y a b rest s ws} {conj ka kb : Bool}
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest))) :
    let z := if conj then andD dm a b else orD dm a b
    ∃ next, (z :: kept ka a (kept kb b rest)).Perm next ∧ next.headD 0 = z ∧
      ∀ f : List Nat → Bool, f next = true →
        nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact binaryMoveSorted hab p h0 hd hm h
  · intro z
    have eq : (if conj then andD dm a b else orD dm a b) =
        (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← eq]
      exact fun hw => hm ((List.Perm.swap _ _ _).mem_iff.mp hw)
    have hswap : (kept ka a (kept kb b rest)).Perm (kept kb b (kept ka a rest)) := by
      cases ka <;> cases kb <;> simp [kept]
      exact List.Perm.swap _ _ _
    have hp : (z :: kept ka a (kept kb b rest)).Perm
        ((if conj then andD dm b a else orD dm b a) :: kept kb b (kept ka a rest)) := by
      rw [← eq]
      exact hswap.cons z
    obtain ⟨next, hnext, hhead, hstep⟩ := binaryMoveSorted (ka := kb) (kb := ka) hba
      ((List.Perm.swap _ _ _).trans p) (eq ▸ h0) (eq ▸ hd) hm' (Run.perm hp h)
    exact ⟨next, hp.trans hnext, hhead.trans eq.symm, hstep⟩

def weightedSearch (low dm target mp : Nat) : Nat → Nat → List (Nat × Nat × Nat) → Bool
  | 0, _, ws => ws.any fun w => w.1 == target
  | s + 1, budget, ws =>
      decide (ws.length ≤ s + 2) && coversD mp (s + 1) ws &&
        nextD_decor dm mp (s + 2 - ws.length) ws fun next =>
          let skips := skipCost low (ws.map (·.1)) (next.headD (0, 0, 0)).1
          decide (skips ≤ budget) && weightedSearch low dm target mp s (budget - skips) next

private theorem weightedStep {low dm target s budget : Nat} {wires : List Nat}
    (hd : dm &&& mask256 = dm) (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 &&
      !(target &&& dm).testBit p.1 && (target &&& dm).testBit p.2) = true)
    (run : RunD dm (target &&& dm) (s + 1) wires)
    (nextTrue : nextD dm (s + 2 - wires.length) wires (fun next =>
      let cost := skipCost low wires (next.headD 0)
      decide (cost ≤ budget) &&
        weightedSearch low dm (target &&& dm) (maskP pairs.length) s (budget - cost)
          (next.map (decorated pairs))) = true) :
    weightedSearch low dm (target &&& dm) (maskP pairs.length) (s + 1) budget
      (wires.map (decorated pairs)) = true := by
  have hleft : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    have h := List.all_eq_true.mp hpairs p hp
    simp only [Bool.and_eq_true] at h
    exact h.1.1.1
  have hright : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    have h := List.all_eq_true.mp hpairs p hp
    simp only [Bool.and_eq_true] at h
    exact h.1.1.2
  have bank (xs : List Nat) : (xs.map (decorated pairs)).map (·.1) = xs := by
    simp [List.map_map, Function.comp_def, decorated]
  have head (xs : List Nat) : ((xs.map (decorated pairs)).headD (0, 0, 0)).1 = xs.headD 0 := by
    cases xs <;> rfl
  simp only [weightedSearch, List.length_map, Bool.and_eq_true]
  refine ⟨⟨decide_eq_true (run_len run), ?_⟩, ?_⟩
  · unfold decorated
    rw [coversD_eq, coversP_ok hd pairs hpairs run]
  · have eq (g : List (Nat × Nat × Nat) → Bool) :
        nextD_decor dm (maskP pairs.length) (s + 2 - wires.length)
          (wires.map (decorated pairs)) g =
        nextD dm (s + 2 - wires.length) wires (fun xs => g (xs.map (decorated pairs))) :=
      nextD_decor_eq hd pairs hleft hright _ _ g
    rw [eq]
    simpa only [bank, head] using nextTrue

theorem weightedSearch_complete {low wide target : Nat}
    (hd : wide &&& mask256 = wide) (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => wide.testBit p.1 && wide.testBit p.2 &&
      !(target &&& wide).testBit p.1 && (target &&& wide).testBit p.2) = true)
    {s skips ws} (h : ProjectionRun low wide (target &&& wide) s skips ws) :
    ∀ {ys budget}, ws.Perm ys → skips ≤ budget →
      weightedSearch low wide (target &&& wide) (maskP pairs.length) s budget
        (ys.map (decorated pairs)) = true := by
  induction h with
  | done =>
      intro ys budget p _
      rw [List.perm_singleton.mp p.symm]
      simp [weightedSearch, decorated]
  | perm p _ ih => exact fun q hb => ih (p.trans q) hb
  | @one s skips a r save h0 hdm hm tail ih =>
      intro ys budget p hb
      obtain ⟨next, hperm, hhead, hnext⟩ := unaryMove p h0 hdm hm tail.toRun
      have hcost := skipCost_perm (low := low) p (negD wide a)
      have within : skipCost low ys (negD wide a) ≤ budget := by omega
      have recur := ih hperm (budget := budget - skipCost low ys (negD wide a)) (by omega)
      apply weightedStep hd pairs hpairs (Run.perm p (Run.one save h0 hdm hm tail.toRun))
      apply hnext
      change (decide (skipCost low ys (next.headD 0) ≤ budget) && _) = true
      rw [hhead]
      simp [within, recur]
  | @two s skips a b r conj ka kb h0 hdm hm tail ih =>
      intro ys budget p hb
      obtain ⟨next, hperm, hhead, hnext⟩ := binaryMove p h0 hdm hm tail.toRun
      let z := if conj then andD wide a b else orD wide a b
      have hcost := skipCost_perm (low := low) p z
      have hb' : skips + skipCost low (a :: b :: r) z ≤ budget := hb
      have within : skipCost low ys z ≤ budget := by omega
      have recur := ih hperm (budget := budget - skipCost low ys z) (by omega)
      apply weightedStep hd pairs hpairs (Run.perm p (Run.two conj ka kb h0 hdm hm tail.toRun))
      apply hnext
      change (decide (skipCost low ys (next.headD 0) ≤ budget) && _) = true
      rw [show next.headD 0 = z from hhead]
      simp [within, recur]

def fastWeightedTail (low dm target mp : Nat) : Nat → Nat → List (Nat × Nat × Nat) → Bool
  | 0, budget, ws =>
      nextD_decor dm mp (2 - ws.length) ws fun next =>
        let skips := skipCost low (ws.map Prod.fst) (next.headD (0, 0, 0)).1
        decide (skips ≤ budget) && next.any (fun w => w.1 == target)
  | s + 1, budget, ws =>
      nextD_cov dm mp (s + 1) (s + 3 - ws.length) ws fun next =>
        let skips := skipCost low (ws.map Prod.fst) (next.headD (0, 0, 0)).1
        decide (skips ≤ budget) && decide (next.length ≤ s + 2) &&
          fastWeightedTail low dm target mp s (budget - skips) next

def fastWeightedSearch (low dm target mp : Nat) : Nat → Nat → List (Nat × Nat × Nat) → Bool
  | 0, _, ws => ws.any fun w => w.1 == target
  | s + 1, budget, ws =>
      decide (ws.length ≤ s + 2) && coversD mp (s + 1) ws &&
        fastWeightedTail low dm target mp s budget ws

theorem fastWeightedSearch_eq (low dm target mp s budget : Nat) (ws : List (Nat × Nat × Nat)) :
    fastWeightedSearch low dm target mp s budget ws = weightedSearch low dm target mp s budget ws := by
  induction s generalizing budget ws with
  | zero => rfl
  | succ s ih =>
      cases s with
      | zero => rfl
      | succ s =>
          change (decide (ws.length ≤ s + 3) && coversD mp (s + 2) ws &&
            nextD_cov dm mp (s + 1) (s + 3 - ws.length) ws (fun zs =>
              let skips := skipCost low (ws.map Prod.fst) (zs.headD (0, 0, 0)).1
              decide (skips ≤ budget) && decide (zs.length ≤ s + 2) &&
                fastWeightedTail low dm target mp s (budget - skips) zs)) =
            (decide (ws.length ≤ s + 3) && coversD mp (s + 2) ws &&
              nextD_decor dm mp (s + 3 - ws.length) ws (fun zs =>
                let skips := skipCost low (ws.map Prod.fst) (zs.headD (0, 0, 0)).1
                decide (skips ≤ budget) && weightedSearch low dm target mp (s + 1) (budget - skips) zs))
          rw [nextD_cov_eq]
          congr 2
          funext zs
          dsimp only
          rw [← ih]
          simp only [fastWeightedSearch, Bool.and_assoc, Bool.and_left_comm]

def clipMask : Nat := 0x7fffffffffffffff
def rawRoots : List Nat :=
  [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0,
   xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def clipRoots : List Nat := rawRoots.map (· &&& clipMask)

theorem clippedCofactor : Lower dom_63 roots_63 (goal_63 &&& clipMask) 8 := by
  intro p bank reach available
  exact noCircuit p bank reach (avail_of_eq (by decide) available)

theorem clipRootsAvailable : ∀ w ∈ clipRoots, Avail dom_63 roots_63 w := by
  have checks : clipRoots.all (fun w => availB dom_63 roots_63 w) = true := by decide +kernel
  intro w hw
  exact (availB_iff _ _ _).mp (List.all_eq_true.mp checks w hw)

def targetFunction (x : Fin 6 → Bool) : Bool := goal_63.testBit (tableIndex x)

def pt6 (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val
theorem rawRoots_bits : ∀ r : Fin 64, rawRoots.map (·.testBit r.val) = List.ofFn (pt6 r.val) := by decide +kernel
theorem clipMask_lt : ∀ r : Fin 63, clipMask.testBit r.val = true := by decide +kernel
theorem lower_to_circuit6 (f : (Fin 6 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 64, T.testBit r.val = f (pt6 r.val))
    (hncT : ¬ IsConst clipMask T)
    (hlow : Lower clipMask rawRoots T lb) :
    ∀ t : ℕ, HasCircuitSize 6 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ rawRoots, Avail mask256 rawRoots v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates rawRoots hfan 0 rawRoots rawRoots rfl hsup0
  set out := (execN C.gates rawRoots).getD C.output 0
  have hout : out &&& clipMask = T &&& clipMask := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 63
    · rw [clipMask_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates rawRoots r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [rawRoots_bits ⟨r, by omega⟩] at h2
      have hgd : ((execN C.gates rawRoots).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates rawRoots)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt6 r)).trans (hT ⟨r, by omega⟩).symm)
    · have hd : clipMask.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have h63 : clipMask < 2 ^ 63 := by decide
        exact lt_of_lt_of_le h63 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates rawRoots).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : clipMask &&& mask256 = clipMask := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& clipMask = T &&& clipMask := by
    rw [Nat.and_assoc, Nat.and_comm mask256 clipMask, hd63, hout]
  have hnc_m : ¬ IsConst clipMask (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws63 : ∀ w ∈ ws, Avail clipMask rawRoots w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 clipMask, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach clipMask rawRoots 0 rawRoots from rfl) hws63
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def testPairs : List (Nat × Nat) := [(36, 37), (1, 3), (34, 38), (6, 14), (13, 29), (10, 42), (56, 18), (56, 17),
  (34, 50), (13, 33), (52, 54), (10, 11), (56, 60), (52, 60), (13, 14), (13, 17),
  (5, 37), (20, 21), (40, 42), (52, 33), (10, 26), (13, 44), (10, 14), (13, 3),
  (56, 57), (6, 22), (6, 3), (34, 42), (13, 15), (1, 33), (34, 35), (56, 44),
  (24, 26), (1, 17), (13, 28), (52, 28), (52, 38), (13, 45), (40, 33), (52, 50),
  (6, 38), (52, 44), (24, 28), (20, 22), (16, 17), (20, 17), (34, 33), (6, 18),
  (10, 3), (13, 7), (13, 41), (20, 28), (34, 18), (48, 18), (56, 41), (5, 3),
  (10, 18), (12, 44), (52, 17), (52, 53)]

def searchRoots : List (Nat × Nat × Nat) := clipRoots.map (decorated testPairs)

private theorem clipTableCorrect : ∀ r : Fin 64,
    goal_63.testBit r.val = targetFunction (pt6 r.val) := by decide +kernel

private theorem clipPairCorrect :
    testPairs.all (fun p => clipMask.testBit p.1 && clipMask.testBit p.2 &&
      !(goal_63 &&& clipMask).testBit p.1 && (goal_63 &&& clipMask).testBit p.2) = true :=
  by decide +kernel

private theorem clipProperExcluded :
    ∀ zs ∈ clipRoots.sublists, zs ≠ clipRoots → unorientedCov testPairs zs = false := by
  decide +kernel

namespace SecondProjection

def dom_63 : Nat := 0x5555555555555555
def roots_63 : List Nat :=
  [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def pairs : List (Nat × Nat) := [(16, 18), (10, 14), (34, 42), (12, 28), (6, 38), (56, 42), (52, 44), (34, 50),
  (12, 14), (56, 60), (36, 38), (20, 28), (6, 18), (52, 18), (10, 42), (34, 38),
  (24, 18), (10, 26), (56, 44), (56, 58), (6, 14), (6, 22), (12, 44), (20, 22),
  (24, 28), (36, 44), (56, 26), (10, 18), (20, 18), (34, 18), (40, 42), (40, 44),
  (52, 28), (52, 38), (52, 60), (56, 28)]
def inputWires : List Nat := roots_63.map (· &&& dom_63)
def target : Nat := goal_63 &&& dom_63
def inputDecor := inputWires.map (decorated pairs)

private theorem goodPairs :
    pairs.all (fun p => dom_63.testBit p.1 && dom_63.testBit p.2 &&
      !target.testBit p.1 && target.testBit p.2) = true := by decide +kernel

private theorem noProper :
    ∀ zs ∈ inputWires.sublists, zs ≠ inputWires → unorientedCov pairs zs = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem no4 :
    liveSearch dom_63 target (maskP pairs.length) 4 inputDecor = false := by rw [← fastLive_eq]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem no5 :
    liveSearch dom_63 target (maskP pairs.length) 5 inputDecor = false := by rw [← fastLive_eq]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem no6 :
    liveSearch dom_63 target (maskP pairs.length) 6 inputDecor = false := by rw [← fastLive_eq]; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem no7 :
    liveSearch dom_63 target (maskP pairs.length) 7 inputDecor = false := by rw [← fastLive_eq]; decide +kernel

private theorem noFull (s : Nat) (hs : s ≤ 7)
    (h : RunD dom_63 target s inputWires) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h
    change 5 ≤ s + 1 at hl
    omega
  have hsearch := liveSearch_complete (dm := dom_63) (T := goal_63)
    (by decide) pairs goodPairs s inputWires h
  change liveSearch dom_63 target (maskP pairs.length) s inputDecor = true at hsearch
  interval_cases s <;> simp [no4, no5, no6, no7] at hsearch

theorem noCircuit : Lower dom_63 roots_63 goal_63 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
    intro h
    rw [(isConstB_iff _ _).2 h] at h0
    contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ :=
    reach_to_run (by decide +kernel : dom_63 &&& mask256 = dom_63) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist inputWires ∧ ws.Perm zs := by
    refine ⟨inputWires.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd
      (List.Nodup.filter _ (by decide +kernel : inputWires.Nodup))).2 ?_
    intro x
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = inputWires
  · subst zs
    exact noFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (d := dom_63) (T := goal_63)
      (by decide) pairs goodPairs hrun'
    have hbad := noProper zs (List.mem_sublists.mpr hsub) heq
    rw [hcov] at hbad
    contradiction
end SecondProjection

private theorem available_cost {d w : Nat} {old : List Nat} (h : Avail d old w) :
    skipCost d old w = 1 := by
  simp only [skipCost, (availB_iff _ _ _).mpr h, ite_true]

private theorem constant_unary_available {d dm a : Nat} {rest : List Nat}
    (hm : d &&& mask256 = d) (hd : d &&& dm = d) (h : IsConst d a) :
    Avail d (a :: rest) (negD dm a) := by
  apply avail_of_eq (v := negD d a)
  · rw [negD_and_sub hm hd]
    simp [negD]
  · exact Or.inl (negD_const hm h)

private theorem constant_binary_available {d dm a b : Nat} {rest : List Nat} (c : Bool)
    (hd : d &&& dm = d) (h : IsConst d a ∨ IsConst d b) :
    Avail d (a :: b :: rest) (if c then andD dm a b else orD dm a b) := by
  have hproj : (if c then andD dm a b else orD dm a b) &&& d =
      binD d (!c) a b &&& d := by
    cases c
    · simpa [binD, orD, Nat.and_assoc, Nat.and_self] using orD_and_sub hd a b
    · simpa [binD, andD, Nat.and_assoc, Nat.and_self] using andD_and_sub hd a b
  apply avail_of_eq hproj.symm
  rcases h with ha | hb
  · rcases binD_const_left (!c) ha with h0 | h1 | he
    · exact Or.inl (Or.inl h0)
    · exact Or.inl (Or.inr h1)
    · exact Or.inr ⟨b, by simp, he.symm⟩
  · rw [binD_comm]
    rcases binD_const_left (!c) hb with h0 | h1 | he
    · exact Or.inl (Or.inl h0)
    · exact Or.inl (Or.inr h1)
    · exact Or.inr ⟨a, by simp, he.symm⟩

theorem ProjectionRun.constant_forces_skip {d dm target k skips ws}
    (run : ProjectionRun d dm target k skips ws)
    (hm : d &&& mask256 = d) (hd : d &&& dm = d) (ht : ¬ IsConst d target) :
    ∀ w ∈ ws, IsConst d w → 0 < skips := by
  induction run with
  | done =>
      intro w hw hc
      rw [List.mem_singleton.mp hw] at hc
      exact (ht hc).elim
  | perm hp _ ih =>
      intro w hw hc
      exact ih w (hp.mem_iff.mpr hw) hc
  | @one k skips a rest save _ _ _ _ ih =>
      intro w hw hc
      by_cases hcost : skipCost d (a :: rest) (negD dm a) = 0
      · rcases List.mem_cons.mp hw with rfl | hw
        · have := available_cost (constant_unary_available (rest := rest) hm hd hc)
          omega
        · have contains : w ∈ negD dm a :: kept save a rest :=
            List.mem_cons_of_mem _ ((mem_kept save a w rest).mpr (Or.inr hw))
          have := ih w contains hc
          omega
      · omega
  | @two k skips a b rest c ka kb _ _ _ _ ih =>
      intro w hw hc
      let z := if c then andD dm a b else orD dm a b
      by_cases hcost : skipCost d (a :: b :: rest) z = 0
      · rcases List.mem_cons.mp hw with rfl | hw
        · have := available_cost (constant_binary_available (b := b) (rest := rest) c hd (.inl hc))
          change skipCost d (w :: b :: rest) z = 1 at this
          omega
        · rcases List.mem_cons.mp hw with rfl | hw
          · have := available_cost (constant_binary_available (a := a) (rest := rest) c hd (.inr hc))
            change skipCost d (a :: w :: rest) z = 1 at this
            omega
          · have contains : w ∈ z :: kept ka a (kept kb b rest) :=
              List.mem_cons_of_mem _ ((mem_kept ka a w _).mpr
                (Or.inr ((mem_kept kb b w rest).mpr (Or.inr hw))))
            have := ih w contains hc
            change 0 < skips + skipCost d (a :: b :: rest) z
            omega
      · change 0 < skips + skipCost d (a :: b :: rest) z
        omega

private abbrev SkipPair := Nat × Nat

private def dualAdd (a b : SkipPair) : SkipPair := (a.1+b.1,a.2+b.2)
private def dualSub (a b : SkipPair) : SkipPair := (a.1-b.1,a.2-b.2)
private abbrev dualLE (a b : SkipPair) : Prop := a.1 ≤ b.1 ∧ a.2 ≤ b.2
private def dualCost (d e : Nat) (bank : List Nat) (wire : Nat) : SkipPair :=
  (skipCost d bank wire, skipCost e bank wire)

private theorem dualCost_perm {d e : Nat} {x y : List Nat} (p : x.Perm y) (wire : Nat) :
    dualCost d e x wire = dualCost d e y wire := by
  unfold dualCost
  rw [skipCost_perm p wire, skipCost_perm p wire]

private theorem dualLE_step {cost sum budget : SkipPair} (h : dualLE (dualAdd sum cost) budget) :
    dualLE cost budget ∧ dualLE sum (dualSub budget cost) := by
  simp only [dualLE, dualAdd, dualSub] at h ⊢
  omega

private inductive DualRun (d e dm target : Nat) : Nat → SkipPair → List Nat → Prop where
  | done : DualRun d e dm target 0 (0,0) [target]
  | perm {s skips ws zs} (p : ws.Perm zs) : DualRun d e dm target s skips ws → DualRun d e dm target s skips zs
  | one {s skips a r} (save : Bool)
      (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hm : negD dm a ∉ a :: r) :
      DualRun d e dm target s skips (negD dm a :: kept save a r) →
      DualRun d e dm target (s+1) (dualAdd skips (dualCost d e (a :: r) (negD dm a))) (a :: r)
  | two {s skips a b r} (conj ka kb : Bool)
      (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
      (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
      (hm : (if conj then andD dm a b else orD dm a b) ∉ a :: b :: r) :
      DualRun d e dm target s skips ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b r)) →
      DualRun d e dm target (s+1) (dualAdd skips (dualCost d e (a :: b :: r)
        (if conj then andD dm a b else orD dm a b))) (a :: b :: r)

private theorem DualRun.left {d e dm target s skips ws} (run : DualRun d e dm target s skips ws) :
    ProjectionRun d dm target s skips.1 ws := by
  induction run with
  | done => exact .done
  | perm p _ ih => exact ih.perm p
  | one save h0 hd hm _ ih => exact ih.one save h0 hd hm
  | two conj ka kb h0 hd hm _ ih => exact ih.two conj ka kb h0 hd hm

private theorem DualRun.right {d e dm target s skips ws} (run : DualRun d e dm target s skips ws) :
    ProjectionRun e dm target s skips.2 ws := by
  induction run with
  | done => exact .done
  | perm p _ ih => exact ih.perm p
  | one save h0 hd hm _ ih => exact ih.one save h0 hd hm
  | two conj ka kb h0 hd hm _ ih => exact ih.two conj ka kb h0 hd hm

private theorem Run.countBoth {dm target s ws} (run : RunD dm target s ws) (d e : Nat) :
    ∃ skips, DualRun d e dm target s skips ws := by
  induction run using Run.fold with
  | done => exact ⟨_, .done⟩
  | perm p _ ih => obtain ⟨_,h⟩ := ih; exact ⟨_,h.perm p⟩
  | one save h0 hd hm _ ih => obtain ⟨_,h⟩ := ih; exact ⟨_,h.one save h0 hd hm⟩
  | two conj ka kb h0 hd hm _ ih => obtain ⟨_,h⟩ := ih; exact ⟨_,h.two conj ka kb h0 hd hm⟩

def dualSearch (guard : Nat → SkipPair → List Nat → Bool) (d e dm target mp : Nat) : Nat → SkipPair → List (Nat × Nat × Nat) → Bool
  | 0, _, ws => ws.any fun w => w.1 == target
  | s + 1, budget, ws =>
      guard (s + 1) budget (ws.map (·.1)) && decide (ws.length ≤ s + 2) && coversD mp (s + 1) ws &&
        nextD_decor dm mp (s + 2 - ws.length) ws fun next =>
          let skips := dualCost d e (ws.map (·.1)) (next.headD (0, 0, 0)).1
          decide (dualLE skips budget) && dualSearch guard d e dm target mp s (dualSub budget skips) next

private theorem dualSearchStep {d e dm target s : Nat} {budget : SkipPair} {wires : List Nat}
    (hd : dm &&& mask256 = dm) (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 &&
      !(target &&& dm).testBit p.1 && (target &&& dm).testBit p.2) = true)
    (run : RunD dm (target &&& dm) (s + 1) wires)
    (guard : Nat → SkipPair → List Nat → Bool)
    (valid : guard (s + 1) budget wires = true)
    (nextTrue : nextD dm (s + 2 - wires.length) wires (fun next =>
      let cost := dualCost d e wires (next.headD 0)
      decide (dualLE cost budget) &&
        dualSearch guard d e dm (target &&& dm) (maskP pairs.length) s (dualSub budget cost)
          (next.map (decorated pairs))) = true) :
    dualSearch guard d e dm (target &&& dm) (maskP pairs.length) (s + 1) budget
      (wires.map (decorated pairs)) = true := by
  have hleft : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    have h := List.all_eq_true.mp hpairs p hp
    simp only [Bool.and_eq_true] at h
    exact h.1.1.1
  have hright : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    have h := List.all_eq_true.mp hpairs p hp
    simp only [Bool.and_eq_true] at h
    exact h.1.1.2
  have bank (xs : List Nat) : (xs.map (decorated pairs)).map (·.1) = xs := by
    simp [List.map_map, Function.comp_def, decorated]
  have head (xs : List Nat) : ((xs.map (decorated pairs)).headD (0, 0, 0)).1 = xs.headD 0 := by
    cases xs <;> rfl
  simp only [dualSearch, List.length_map, bank, Bool.and_eq_true]
  refine ⟨⟨⟨valid, decide_eq_true (run_len run)⟩, ?_⟩, ?_⟩
  · unfold decorated
    rw [coversD_eq, coversP_ok hd pairs hpairs run]
  · have eq (g : List (Nat × Nat × Nat) → Bool) :
        nextD_decor dm (maskP pairs.length) (s + 2 - wires.length)
          (wires.map (decorated pairs)) g =
        nextD dm (s + 2 - wires.length) wires (fun xs => g (xs.map (decorated pairs))) :=
      nextD_decor_eq hd pairs hleft hright _ _ g
    rw [eq]
    simpa only [bank, head] using nextTrue

def fastDualTail (guard : Nat → SkipPair → List Nat → Bool) (d e dm target mp : Nat) : Nat → SkipPair → List (Nat × Nat × Nat) → Bool
  | 0, budget, ws =>
      nextD_decor dm mp (2 - ws.length) ws fun next =>
        let skips := dualCost d e (ws.map Prod.fst) (next.headD (0, 0, 0)).1
        decide (dualLE skips budget) && next.any (fun w => w.1 == target)
  | s + 1, budget, ws =>
      nextD_cov dm mp (s + 1) (s + 3 - ws.length) ws fun next =>
        let skips := dualCost d e (ws.map Prod.fst) (next.headD (0, 0, 0)).1
        decide (dualLE skips budget) && decide (next.length ≤ s + 2) &&
                guard (s + 1) (dualSub budget skips) (next.map Prod.fst) &&
          fastDualTail guard d e dm target mp s (dualSub budget skips) next

def fastDualSearch (guard : Nat → SkipPair → List Nat → Bool) (d e dm target mp : Nat) : Nat → SkipPair → List (Nat × Nat × Nat) → Bool
  | 0, _, ws => ws.any fun w => w.1 == target
  | s + 1, budget, ws =>
      guard (s + 1) budget (ws.map Prod.fst) && decide (ws.length ≤ s + 2) && coversD mp (s + 1) ws &&
        fastDualTail guard d e dm target mp s budget ws

theorem fastDualSearch_eq (guard : Nat → SkipPair → List Nat → Bool) (d e dm target mp s : Nat) (budget : SkipPair) (ws : List (Nat × Nat × Nat)) :
    fastDualSearch guard d e dm target mp s budget ws = dualSearch guard d e dm target mp s budget ws := by
  induction s generalizing budget ws with
  | zero => rfl
  | succ s ih =>
      cases s with
      | zero => rfl
      | succ s =>
          change (guard (s + 2) budget (ws.map Prod.fst) && decide (ws.length ≤ s + 3) && coversD mp (s + 2) ws &&
            nextD_cov dm mp (s + 1) (s + 3 - ws.length) ws (fun zs =>
              let skips := dualCost d e (ws.map Prod.fst) (zs.headD (0, 0, 0)).1
              decide (dualLE skips budget) && decide (zs.length ≤ s + 2) &&
                guard (s + 1) (dualSub budget skips) (zs.map Prod.fst) &&
                fastDualTail guard d e dm target mp s (dualSub budget skips) zs)) =
            (guard (s + 2) budget (ws.map Prod.fst) && decide (ws.length ≤ s + 3) && coversD mp (s + 2) ws &&
              nextD_decor dm mp (s + 3 - ws.length) ws (fun zs =>
                let skips := dualCost d e (ws.map Prod.fst) (zs.headD (0, 0, 0)).1
                decide (dualLE skips budget) && dualSearch guard d e dm target mp (s + 1) (dualSub budget skips) zs))
          rw [nextD_cov_eq]
          congr 2
          funext zs
          dsimp only
          rw [← ih]
          simp only [fastDualSearch, Bool.and_assoc, Bool.and_left_comm]

private theorem dualSearch_complete {d e dm target : Nat}
    (hd : dm &&& mask256 = dm) (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 &&
      !(target &&& dm).testBit p.1 && (target &&& dm).testBit p.2) = true)
    (guard : Nat → SkipPair → List Nat → Bool)
    (guardGood : ∀ {s skips budget ws},
      DualRun d e dm (target &&& dm) s skips ws → dualLE skips budget → guard s budget ws = true)
    {s skips ws} (h : DualRun d e dm (target &&& dm) s skips ws) :
    ∀ {ys budget}, ws.Perm ys → dualLE skips budget →
      dualSearch guard d e dm (target &&& dm) (maskP pairs.length) s budget
        (ys.map (decorated pairs)) = true := by
  induction h with
  | done =>
    intro ys budget p _
    rw [List.perm_singleton.mp p.symm]
    simp [dualSearch, decorated]
  | perm p _ ih => exact fun q hb => ih (p.trans q) hb
  | @one s skips a r save h0 hdm hm tail ih =>
    intro ys budget p fits
    obtain ⟨next, hperm, head, hnext⟩ := unaryMove p h0 hdm hm tail.left.toRun
    have step := dualLE_step fits
    rw [dualCost_perm p] at step
    have recur := ih hperm step.2
    have current := DualRun.perm p (DualRun.one save h0 hdm hm tail)
    apply dualSearchStep hd pairs hpairs current.left.toRun guard (guardGood current fits)
    apply hnext
    change (decide (dualLE (dualCost d e ys (next.headD 0)) budget) && _) = true
    rw [head]
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨step.1,recur⟩
  | @two s skips a b r conj ka kb h0 hdm hm tail ih =>
    intro ys budget p fits
    obtain ⟨next, hperm, head, hnext⟩ := binaryMove p h0 hdm hm tail.left.toRun
    have step := dualLE_step fits
    rw [dualCost_perm p] at step
    have recur := ih hperm step.2
    have current := DualRun.perm p (DualRun.two conj ka kb h0 hdm hm tail)
    apply dualSearchStep hd pairs hpairs current.left.toRun guard (guardGood current fits)
    apply hnext
    change (decide (dualLE (dualCost d e ys (next.headD 0)) budget) && _) = true
    rw [head]
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨step.1,recur⟩

private theorem projectedBinConst {d dm a b : Nat} (conj : Bool) (sub : d &&& dm = d)
    (ha : IsConst d a) (hb : IsConst d b) :
    IsConst d (if conj then andD dm a b else orD dm a b) := by
  have project : (if conj then andD dm a b else orD dm a b) &&& d = binD d (!conj) a b &&& d := by
    cases conj
    · simpa [binD,orD,Nat.and_assoc,Nat.and_self] using orD_and_sub sub a b
    · simpa [binD,andD,Nat.and_assoc,Nat.and_self] using andD_and_sub sub a b
  unfold IsConst
  rw [project]
  rcases binD_const_left (!conj) ha with hh | hh | hh
  · exact Or.inl hh
  · exact Or.inr hh
  · rw [hh]
    exact hb

private theorem ProjectionRun.constCount_le {d dm target k skips ws}
    (run : ProjectionRun d dm target k skips ws)
    (masked : d &&& mask256 = d) (sub : d &&& dm = d) (hnc : ¬ IsConst d target) :
    ws.countP (isConstB d) ≤ skips := by
  induction run with
  | done =>
    have hfalse : isConstB d target = false := by
      cases h : isConstB d target
      · rfl
      · exact (hnc ((isConstB_iff _ _).mp h)).elim
    simp [hfalse]
  | perm p _ ih => rwa [← p.countP_eq]
  | @one k skips a r save _ _ _ _ ih =>
    by_cases ha : isConstB d a = true
    · have hc := available_cost (constant_unary_available (rest := r) masked sub ((isConstB_iff _ _).mp ha))
      cases save <;> simp [kept,List.countP_cons,ha,hc] at ih ⊢ <;> omega
    · have hfalse := Bool.eq_false_iff.mpr ha
      cases save <;> simp [kept,List.countP_cons,hfalse] at ih ⊢ <;> omega
  | @two k skips a b r conj ka kb _ _ _ _ ih =>
    let z := if conj then andD dm a b else orD dm a b
    have costA (h : isConstB d a = true) : skipCost d (a :: b :: r) z = 1 :=
      available_cost (constant_binary_available (b:=b) (rest:=r) conj sub (.inl ((isConstB_iff _ _).mp h)))
    have costB (h : isConstB d b = true) : skipCost d (a :: b :: r) z = 1 :=
      available_cost (constant_binary_available (a:=a) (rest:=r) conj sub (.inr ((isConstB_iff _ _).mp h)))
    have hz (ha : isConstB d a = true) (hb : isConstB d b = true) : isConstB d z = true :=
      (isConstB_iff _ _).mpr (projectedBinConst conj sub ((isConstB_iff _ _).mp ha) ((isConstB_iff _ _).mp hb))
    change List.countP (isConstB d) (a :: b :: r) ≤ skips + skipCost d (a :: b :: r) z
    change List.countP (isConstB d) (z :: kept ka a (kept kb b r)) ≤ skips at ih
    cases ha : isConstB d a <;> cases hb : isConstB d b
    · cases ka <;> cases kb <;> simp [kept,List.countP_cons,ha,hb] at ih ⊢ <;> omega
    · have cost := costB hb
      cases ka <;> cases kb <;> simp [kept,List.countP_cons,ha,hb,cost] at ih ⊢ <;> omega
    · have cost := costA ha
      cases ka <;> cases kb <;> simp [kept,List.countP_cons,ha,hb,cost] at ih ⊢ <;> omega
    · have cost := costA ha
      have result := hz ha hb
      cases ka <;> cases kb <;> simp [kept,List.countP_cons,ha,hb,cost,result] at ih ⊢ <;> omega

private theorem secondCofactor : Lower SecondProjection.dom_63 SecondProjection.roots_63
    (goal_63 &&& clipMask) 8 := by
  intro p bank reach available
  exact SecondProjection.noCircuit p bank reach (avail_of_eq (by decide) available)

private theorem secondRootsAvailable : ∀ w ∈ clipRoots,
    Avail SecondProjection.dom_63 SecondProjection.roots_63 w := by
  have checks : clipRoots.all (fun w => availB SecondProjection.dom_63
      SecondProjection.roots_63 w) = true := by decide +kernel
  intro w hw
  exact (availB_iff _ _ _).mp (List.all_eq_true.mp checks w hw)

private def countGuard (_ : Nat) (budget : SkipPair) (ws : List Nat) : Bool :=
  decide (ws.countP (isConstB dom_63) ≤ budget.1) &&
    decide (ws.countP (isConstB SecondProjection.dom_63) ≤ budget.2)

private theorem countGuard_ok {s skips budget ws}
    (run : DualRun dom_63 SecondProjection.dom_63 clipMask (goal_63 &&& clipMask) s skips ws)
    (fits : dualLE skips budget) : countGuard s budget ws = true := by
  have first := run.left.constCount_le (by decide) (by decide) (by unfold IsConst; decide)
  have second := run.right.constCount_le (by decide) (by decide) (by unfold IsConst; decide)
  simp only [countGuard, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨first.trans fits.1, second.trans fits.2⟩

theorem weightedLowerBound
    (exhausted : ∀ k, 8 ≤ k → k ≤ 9 →
      dualSearch countGuard dom_63 SecondProjection.dom_63 clipMask (goal_63 &&& clipMask)
        (maskP testPairs.length) k (k - 8, k - 8) searchRoots = false) :
    Lower clipMask rawRoots goal_63 10 := by
  intro p bank reach value
  by_contra! small
  have nonconstant : ¬ IsConst clipMask goal_63 := by unfold IsConst; decide
  obtain ⟨k, ws, hk, unique, subset, run⟩ :=
    reach_to_run (by decide +kernel : clipMask &&& mask256 = clipMask) nonconstant reach value
  have hperm : ∃ zs, zs.Sublist clipRoots ∧ ws.Perm zs := by
    refine ⟨clipRoots.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup unique
      (List.Nodup.filter _ (by decide +kernel : clipRoots.Nodup))).2 ?_
    intro x
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨subset x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, sub, perm⟩ := hperm
  have run' := Run.perm perm run
  by_cases full : zs = clipRoots
  · subst zs
    obtain ⟨skips, projected⟩ := Run.countBoth run' dom_63 SecondProjection.dom_63
    have first := projected.left.skipBound (by decide) (by decide) clippedCofactor clipRootsAvailable
    have second := projected.right.skipBound (by decide) (by decide) secondCofactor secondRootsAvailable
    have fits : dualLE skips (k - 8, k - 8) := ⟨by omega, by omega⟩
    have actual := dualSearch_complete (by decide) testPairs clipPairCorrect countGuard
      (@countGuard_ok) projected (List.Perm.refl _) fits
    change dualSearch countGuard dom_63 SecondProjection.dom_63 clipMask (goal_63 &&& clipMask)
      (maskP testPairs.length) k (k - 8, k - 8) searchRoots = true at actual
    rw [exhausted k (by omega) (by omega)] at actual
    exact nomatch actual
  · have actual := unorientedCov_ok (by decide) testPairs clipPairCorrect run'
    rw [clipProperExcluded zs (List.mem_sublists.mpr sub) full] at actual
    exact nomatch actual
private def witness : Circuit := ⟨[
  ⟨.or, [0, 2]⟩,
  ⟨.or, [0, 3]⟩,
  ⟨.and, [6, 7]⟩,
  ⟨.and, [1, 8]⟩,
  ⟨.or, [9, 4]⟩,
  ⟨.or, [1, 8]⟩,
  ⟨.or, [6, 7]⟩,
  ⟨.and, [12, 5]⟩,
  ⟨.or, [13, 10]⟩,
  ⟨.and, [11, 14]⟩
], 15⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
theorem upper : HasCircuitSize 6 targetFunction 10 :=
  ⟨witness, by simp [FanInTwo, witness], by decide, by decide +kernel⟩

theorem lowerFromReplay
    (exhausted : ∀ k, 8 ≤ k → k ≤ 9 →
      dualSearch countGuard dom_63 SecondProjection.dom_63 clipMask (goal_63 &&& clipMask)
        (maskP testPairs.length) k (k - 8, k - 8) searchRoots = false) :
    ∀ t, HasCircuitSize 6 targetFunction t → 10 ≤ t :=
  lower_to_circuit6 targetFunction goal_63 10 clipTableCorrect
    (by unfold IsConst; decide) (weightedLowerBound exhausted)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem dualNo8 : dualSearch countGuard dom_63 SecondProjection.dom_63 clipMask
    (goal_63 &&& clipMask) (maskP testPairs.length) 8 (0, 0) searchRoots = false := by
  rw [← fastDualSearch_eq]
  decide +kernel

private def ifOn {α : Type} (condition : Bool) (xs : List α) : List α :=
  if condition then xs else []

private theorem any_ifOn {α : Type} (condition : Bool) (xs : List α) (f : α → Bool) :
    (ifOn condition xs).any f = (condition && xs.any f) := by
  cases condition <;> simp [ifOn]

def nextList (dm mp slack : Nat) (dws : List (Nat × Nat × Nat)) :
    List (List (Nat × Nat × Nat)) :=
  dws.flatMap fun da =>
    let a := da.1
    let ra := dws.erase da
    (ifOn (slack ≥ 1)
      (let w := negD dm a
       ifOn (w != 0 && w != dm && !(dws.any (fun x => x.1 == w)))
         (let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
          [dw :: ra] ++ ifOn (slack ≥ 2) [dw :: da :: ra]))) ++
    ra.flatMap fun db =>
      let b := db.1
      ifOn (a ≤ b)
        (let r := ra.erase db
         [false, true].flatMap fun conj =>
           let w := if conj then andD dm a b else orD dm a b
           ifOn (w != 0 && w != dm && !(dws.any (fun x => x.1 == w)))
             (let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                       else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
              [dw :: r] ++ ifOn (slack ≥ 1) [dw :: da :: r, dw :: db :: r] ++
                ifOn (slack ≥ 2) [dw :: da :: db :: r]))

theorem nextList_any (dm mp slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) :
    (nextList dm mp slack dws).any f = nextD_decor dm mp slack dws f := by
  simp only [nextList, nextD_decor, List.any_flatMap, List.any_append, any_ifOn,
    List.any_cons, List.any_nil, Bool.or_false, Bool.and_assoc, Bool.or_assoc]
def rootSteps : List (List (Nat × Nat × Nat)) :=
  nextList clipMask (maskP testPairs.length) (10 - searchRoots.length) searchRoots

private theorem rootSteps_len : rootSteps.length = 132 := by decide +kernel
private noncomputable def childCheck (ws : List (Nat × Nat × Nat)) : Bool :=
  let spend := dualCost dom_63 SecondProjection.dom_63 (searchRoots.map Prod.fst) (ws.headD (0, 0, 0)).1
  decide (dualLE spend (1,1)) &&
    fastDualSearch countGuard dom_63 SecondProjection.dom_63 clipMask (goal_63 &&& clipMask) (maskP testPairs.length)
      8 (dualSub (1,1) spend) ws

private theorem no9_of_children (allFalse : ∀ i < 132, childCheck (rootSteps.getD i []) = false) :
    dualSearch countGuard dom_63 SecondProjection.dom_63 clipMask (goal_63 &&& clipMask) (maskP testPairs.length)
      9 (1,1) searchRoots = false := by
  have hstep : rootSteps.any childCheck = false := by
    rw [List.any_eq_false]
    intro ws hw
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    have hb : i < 132 := by simpa only [rootSteps_len] using hi
    simpa [List.getD_eq_getElem?_getD, hi] using allFalse i hb
  change (countGuard 9 (1,1) (searchRoots.map Prod.fst) && decide (searchRoots.length ≤ 10) &&
      coversD (maskP testPairs.length) 9 searchRoots &&
      nextD_decor clipMask (maskP testPairs.length) (10 - searchRoots.length) searchRoots
        (fun ws => let spend := dualCost dom_63 SecondProjection.dom_63 (searchRoots.map Prod.fst) (ws.headD (0, 0, 0)).1
          decide (dualLE spend (1,1)) && dualSearch countGuard dom_63 SecondProjection.dom_63 clipMask (goal_63 &&& clipMask)
            (maskP testPairs.length) 8 (dualSub (1,1) spend) ws)) = false
  simp only [← fastDualSearch_eq, ← nextList_any]
  change (_ && rootSteps.any childCheck) = false
  rw [hstep, Bool.and_false]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse0 : childCheck (rootSteps.getD 0 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse1 : childCheck (rootSteps.getD 1 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse2 : childCheck (rootSteps.getD 2 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse3 : childCheck (rootSteps.getD 3 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse4 : childCheck (rootSteps.getD 4 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse5 : childCheck (rootSteps.getD 5 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse6 : childCheck (rootSteps.getD 6 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse7 : childCheck (rootSteps.getD 7 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse8 : childCheck (rootSteps.getD 8 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse9 : childCheck (rootSteps.getD 9 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse10 : childCheck (rootSteps.getD 10 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse11 : childCheck (rootSteps.getD 11 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse12 : childCheck (rootSteps.getD 12 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse13 : childCheck (rootSteps.getD 13 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse14 : childCheck (rootSteps.getD 14 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse15 : childCheck (rootSteps.getD 15 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse16 : childCheck (rootSteps.getD 16 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse17 : childCheck (rootSteps.getD 17 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse18 : childCheck (rootSteps.getD 18 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse19 : childCheck (rootSteps.getD 19 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse20 : childCheck (rootSteps.getD 20 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse21 : childCheck (rootSteps.getD 21 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse22 : childCheck (rootSteps.getD 22 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse23 : childCheck (rootSteps.getD 23 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse24 : childCheck (rootSteps.getD 24 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse25 : childCheck (rootSteps.getD 25 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse26 : childCheck (rootSteps.getD 26 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse27 : childCheck (rootSteps.getD 27 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse28 : childCheck (rootSteps.getD 28 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse29 : childCheck (rootSteps.getD 29 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse30 : childCheck (rootSteps.getD 30 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse31 : childCheck (rootSteps.getD 31 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse32 : childCheck (rootSteps.getD 32 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse33 : childCheck (rootSteps.getD 33 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse34 : childCheck (rootSteps.getD 34 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse35 : childCheck (rootSteps.getD 35 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse36 : childCheck (rootSteps.getD 36 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse37 : childCheck (rootSteps.getD 37 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse38 : childCheck (rootSteps.getD 38 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse39 : childCheck (rootSteps.getD 39 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse40 : childCheck (rootSteps.getD 40 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse41 : childCheck (rootSteps.getD 41 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse42 : childCheck (rootSteps.getD 42 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse43 : childCheck (rootSteps.getD 43 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse44 : childCheck (rootSteps.getD 44 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse45 : childCheck (rootSteps.getD 45 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse46 : childCheck (rootSteps.getD 46 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse47 : childCheck (rootSteps.getD 47 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse48 : childCheck (rootSteps.getD 48 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse49 : childCheck (rootSteps.getD 49 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse50 : childCheck (rootSteps.getD 50 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse51 : childCheck (rootSteps.getD 51 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse52 : childCheck (rootSteps.getD 52 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse53 : childCheck (rootSteps.getD 53 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse54 : childCheck (rootSteps.getD 54 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse55 : childCheck (rootSteps.getD 55 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse56 : childCheck (rootSteps.getD 56 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse57 : childCheck (rootSteps.getD 57 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse58 : childCheck (rootSteps.getD 58 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse59 : childCheck (rootSteps.getD 59 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse60 : childCheck (rootSteps.getD 60 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse61 : childCheck (rootSteps.getD 61 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse62 : childCheck (rootSteps.getD 62 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse63 : childCheck (rootSteps.getD 63 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse64 : childCheck (rootSteps.getD 64 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse65 : childCheck (rootSteps.getD 65 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse66 : childCheck (rootSteps.getD 66 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse67 : childCheck (rootSteps.getD 67 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse68 : childCheck (rootSteps.getD 68 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse69 : childCheck (rootSteps.getD 69 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse70 : childCheck (rootSteps.getD 70 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse71 : childCheck (rootSteps.getD 71 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse72 : childCheck (rootSteps.getD 72 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse73 : childCheck (rootSteps.getD 73 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse74 : childCheck (rootSteps.getD 74 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse75 : childCheck (rootSteps.getD 75 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse76 : childCheck (rootSteps.getD 76 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse77 : childCheck (rootSteps.getD 77 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse78 : childCheck (rootSteps.getD 78 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse79 : childCheck (rootSteps.getD 79 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse80 : childCheck (rootSteps.getD 80 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse81 : childCheck (rootSteps.getD 81 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse82 : childCheck (rootSteps.getD 82 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse83 : childCheck (rootSteps.getD 83 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse84 : childCheck (rootSteps.getD 84 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse85 : childCheck (rootSteps.getD 85 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse86 : childCheck (rootSteps.getD 86 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse87 : childCheck (rootSteps.getD 87 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse88 : childCheck (rootSteps.getD 88 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse89 : childCheck (rootSteps.getD 89 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse90 : childCheck (rootSteps.getD 90 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse91 : childCheck (rootSteps.getD 91 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse92 : childCheck (rootSteps.getD 92 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse93 : childCheck (rootSteps.getD 93 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse94 : childCheck (rootSteps.getD 94 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse95 : childCheck (rootSteps.getD 95 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse96 : childCheck (rootSteps.getD 96 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse97 : childCheck (rootSteps.getD 97 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse98 : childCheck (rootSteps.getD 98 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse99 : childCheck (rootSteps.getD 99 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse100 : childCheck (rootSteps.getD 100 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse101 : childCheck (rootSteps.getD 101 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse102 : childCheck (rootSteps.getD 102 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse103 : childCheck (rootSteps.getD 103 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse104 : childCheck (rootSteps.getD 104 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse105 : childCheck (rootSteps.getD 105 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse106 : childCheck (rootSteps.getD 106 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse107 : childCheck (rootSteps.getD 107 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse108 : childCheck (rootSteps.getD 108 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse109 : childCheck (rootSteps.getD 109 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse110 : childCheck (rootSteps.getD 110 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse111 : childCheck (rootSteps.getD 111 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse112 : childCheck (rootSteps.getD 112 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse113 : childCheck (rootSteps.getD 113 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse114 : childCheck (rootSteps.getD 114 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse115 : childCheck (rootSteps.getD 115 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse116 : childCheck (rootSteps.getD 116 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse117 : childCheck (rootSteps.getD 117 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse118 : childCheck (rootSteps.getD 118 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse119 : childCheck (rootSteps.getD 119 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse120 : childCheck (rootSteps.getD 120 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse121 : childCheck (rootSteps.getD 121 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse122 : childCheck (rootSteps.getD 122 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse123 : childCheck (rootSteps.getD 123 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse124 : childCheck (rootSteps.getD 124 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse125 : childCheck (rootSteps.getD 125 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse126 : childCheck (rootSteps.getD 126 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse127 : childCheck (rootSteps.getD 127 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse128 : childCheck (rootSteps.getD 128 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse129 : childCheck (rootSteps.getD 129 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse130 : childCheck (rootSteps.getD 130 []) = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem childFalse131 : childCheck (rootSteps.getD 131 []) = false := by
  decide +kernel

private theorem dualNo9 : dualSearch countGuard dom_63 SecondProjection.dom_63 clipMask
    (goal_63 &&& clipMask) (maskP testPairs.length) 9 (1, 1) searchRoots = false :=
  no9_of_children (by
  intro i hi
  interval_cases i
  · exact childFalse0
  · exact childFalse1
  · exact childFalse2
  · exact childFalse3
  · exact childFalse4
  · exact childFalse5
  · exact childFalse6
  · exact childFalse7
  · exact childFalse8
  · exact childFalse9
  · exact childFalse10
  · exact childFalse11
  · exact childFalse12
  · exact childFalse13
  · exact childFalse14
  · exact childFalse15
  · exact childFalse16
  · exact childFalse17
  · exact childFalse18
  · exact childFalse19
  · exact childFalse20
  · exact childFalse21
  · exact childFalse22
  · exact childFalse23
  · exact childFalse24
  · exact childFalse25
  · exact childFalse26
  · exact childFalse27
  · exact childFalse28
  · exact childFalse29
  · exact childFalse30
  · exact childFalse31
  · exact childFalse32
  · exact childFalse33
  · exact childFalse34
  · exact childFalse35
  · exact childFalse36
  · exact childFalse37
  · exact childFalse38
  · exact childFalse39
  · exact childFalse40
  · exact childFalse41
  · exact childFalse42
  · exact childFalse43
  · exact childFalse44
  · exact childFalse45
  · exact childFalse46
  · exact childFalse47
  · exact childFalse48
  · exact childFalse49
  · exact childFalse50
  · exact childFalse51
  · exact childFalse52
  · exact childFalse53
  · exact childFalse54
  · exact childFalse55
  · exact childFalse56
  · exact childFalse57
  · exact childFalse58
  · exact childFalse59
  · exact childFalse60
  · exact childFalse61
  · exact childFalse62
  · exact childFalse63
  · exact childFalse64
  · exact childFalse65
  · exact childFalse66
  · exact childFalse67
  · exact childFalse68
  · exact childFalse69
  · exact childFalse70
  · exact childFalse71
  · exact childFalse72
  · exact childFalse73
  · exact childFalse74
  · exact childFalse75
  · exact childFalse76
  · exact childFalse77
  · exact childFalse78
  · exact childFalse79
  · exact childFalse80
  · exact childFalse81
  · exact childFalse82
  · exact childFalse83
  · exact childFalse84
  · exact childFalse85
  · exact childFalse86
  · exact childFalse87
  · exact childFalse88
  · exact childFalse89
  · exact childFalse90
  · exact childFalse91
  · exact childFalse92
  · exact childFalse93
  · exact childFalse94
  · exact childFalse95
  · exact childFalse96
  · exact childFalse97
  · exact childFalse98
  · exact childFalse99
  · exact childFalse100
  · exact childFalse101
  · exact childFalse102
  · exact childFalse103
  · exact childFalse104
  · exact childFalse105
  · exact childFalse106
  · exact childFalse107
  · exact childFalse108
  · exact childFalse109
  · exact childFalse110
  · exact childFalse111
  · exact childFalse112
  · exact childFalse113
  · exact childFalse114
  · exact childFalse115
  · exact childFalse116
  · exact childFalse117
  · exact childFalse118
  · exact childFalse119
  · exact childFalse120
  · exact childFalse121
  · exact childFalse122
  · exact childFalse123
  · exact childFalse124
  · exact childFalse125
  · exact childFalse126
  · exact childFalse127
  · exact childFalse128
  · exact childFalse129
  · exact childFalse130
  · exact childFalse131
)

theorem lower : ∀ t, HasCircuitSize 6 targetFunction t → 10 ≤ t := by
  apply lowerFromReplay
  intro k lo hi
  interval_cases k
  · exact dualNo8
  · exact dualNo9

end PEqualNP.Outside.V_meta_78688__k10

theorem PEqualNP.Outside.V_meta_78688__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369900215343696008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369900215343696008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_78688__k10.upper, PEqualNP.Outside.V_meta_78688__k10.lower⟩
