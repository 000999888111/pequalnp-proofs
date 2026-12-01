import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100697__k10_aux

def tabT : ℕ := 0xffa0a0a0cc000000 * 2 ^ 64 + 0xc000000000000000

def fn (x : Fin 7 → Bool) : Bool := tabT.testBit (PEqualNP.MetaComplexity.tableIndex x)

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

theorem Run.done {d y : Nat} : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {d y : Nat} {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {d y : Nat} {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {d y : Nat} {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {d y : Nat} {P : ∀ t ws, RunD d y t ws → Prop}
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

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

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

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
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
  [mask256 / (2 ^ 1 + 1) * 2 ^ 1,
   mask256 / (2 ^ 2 + 1) * 2 ^ 2,
   mask256 / (2 ^ 4 + 1) * 2 ^ 4,
   mask256 / (2 ^ 8 + 1) * 2 ^ 8,
   mask256 / (2 ^ 16 + 1) * 2 ^ 16,
   mask256 / (2 ^ 32 + 1) * 2 ^ 32,
   mask256 / (2 ^ 64 + 1) * 2 ^ 64,
   mask256 / (2 ^ 128 + 1) * 2 ^ 128]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def nlet (a : Nat) (f : Nat → Nat) : Nat :=
  match a with
  | 0 => f 0
  | n + 1 => f (n + 1)

def pc64 (w : Nat) : Nat :=
  nlet (Nat.sub w (Nat.land (Nat.shiftRight w 1) 6148914691236517205)) fun a =>
  nlet (Nat.add (Nat.land a 3689348814741910323) (Nat.land (Nat.shiftRight a 2) 3689348814741910323)) fun b =>
  Nat.land (Nat.shiftRight (Nat.mul (Nat.land (Nat.add b (Nat.shiftRight b 4)) 1085102592571150095)
    72340172838076673) 56) 255

def pcW (w : Nat) : Nat :=
  Nat.add (pc64 (Nat.land w 18446744073709551615)) (pc64 (Nat.shiftRight w 64))

def ckey (xv y : Nat) (zs : List Nat) : Nat :=
  zs.foldl (fun t w =>
    nlet (Nat.land w xv) fun a =>
    nlet (Nat.add (Nat.add (Nat.add (Nat.mul (pcW a) 4225) (Nat.mul (pcW w) 65)) (pcW (Nat.land a y))) 1) fun h =>
    Nat.add t (Nat.land (Nat.add (Nat.mul (Nat.mul h h) 2654435761) (Nat.mul h 40503)) 4294967295)) 0

def ckeys (xs : List Nat) (y : Nat) (zs : List Nat) : List Nat := xs.map (fun xv => ckey xv y zs)

def cselStep (st : List Nat × List (Nat × Nat)) (c : Nat × Nat × Nat × Nat) : List Nat × List (Nat × Nat) :=
  let ki := st.1.getD c.1 0
  let kj := st.1.getD c.2.1 0
  if kj < ki then ((st.1.set c.1 kj).set c.2.1 ki, (c.2.2.1, c.2.2.2) :: st.2) else st

def forceL : List Nat → (List Nat → List (Nat × Nat)) → List (Nat × Nat)
  | [], k => k []
  | a :: t, k =>
    match a with
    | 0 => forceL t (fun r => k (0 :: r))
    | n + 1 => forceL t (fun r => k ((n + 1) :: r))

def csel (keys : List Nat) (net : List (Nat × Nat × Nat × Nat)) : List (Nat × Nat) :=
  forceL keys (fun ks => (net.foldl cselStep (ks, [])).2.reverse)

def capply (dm y : Nat) (ms : List (Nat × Nat)) (zs : List Nat) : List Nat :=
  ms.foldl (fun acc m =>
    if moveOK256 m && (applyMoves [m] dm == dm) && (applyMoves [m] y == y) then acc.map (applyMoves [m])
    else acc) zs

theorem capply_runD {dm Y u} : ∀ (ms : List (Nat × Nat)) (zs : List Nat),
    RunD dm Y u zs → RunD dm Y u (capply dm Y ms zs)
  | [], _, h => h
  | m :: rest, zs, h => by
    have h1 : RunD dm Y u (if moveOK256 m && (applyMoves [m] dm == dm) && (applyMoves [m] Y == Y)
        then zs.map (applyMoves [m]) else zs) := by
      split
      · next hc =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exact applyMoves_runD [m] (by simp [hc.1.1]) hc.1.2 hc.2 h
      · exact h
    exact capply_runD rest _ h1

def nletB (a : Nat) (f : Nat → Bool) : Bool :=
  match a with
  | 0 => f 0
  | n + 1 => f (n + 1)

theorem nletB_eq (a : Nat) (f : Nat → Bool) : nletB a f = f a := by
  unfold nletB; cases a <;> rfl

def crange (cp : Nat → Nat) (chk : Nat → Bool) (h : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | f + 1, j, e =>
    if j = e then false
    else nletB (cp j) fun x =>
      if Nat.shiftRight x 16 = h then chk (Nat.land x 65535)
      else crange cp chk h f (j + 1) e

theorem crange_sound {cp : Nat → Nat} {chk : Nat → Bool} {h : Nat} :
    ∀ (f j e : Nat), crange cp chk h f j e = true → ∃ k, chk k = true
  | 0, _, _, hh => by simp [crange] at hh
  | f + 1, j, e, hh => by
    rw [crange] at hh
    split at hh
    · contradiction
    · rw [nletB_eq] at hh
      split at hh
      · exact ⟨_, hh⟩
      · exact crange_sound f _ _ hh

def iprobe (ht : Nat → Nat) (n h : Nat) : Nat → Nat → Nat
  | 0, _ => n
  | f + 1, i => if ht i = h then i else iprobe ht n h f (i + 1)

def goalT : Nat := tabT

def dom_d15_15 : Nat := (9223512776490647552 * 18446744073709551616 + 9223512776490647552)
set_option maxRecDepth 100000 in
def roots_d15_15 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd15_15_pairsG : List (Nat × Nat) := [(31, 63), (31, 95), (47, 63), (47, 111), (79, 95), (79, 111)]
set_option maxRecDepth 100000 in
def Sd15_15_r1sG : List Nat := [31, 31, 47, 47, 79, 79]
set_option maxRecDepth 100000 in
def Sd15_15_r2sG : List Nat := [63, 95, 63, 111, 95, 111]
def Sd15_15_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd15_15_pool6G : List Nat := []
def Sd15_15_xsM : List Nat := roots_d15_15.map (· &&& dom_d15_15)
def Sd15_15_goalM : Nat := goalT &&& dom_d15_15
def Sd15_15_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd15_15_dictT : Nat → List Nat
  | 0 => [(9223372039002259456 * 18446744073709551616 + 9223372039002259456), (9223512774343131136 * 18446744073709551616 + 9223512774343131136), (9223512776490647552 * 18446744073709551616 + 0)]
  | _ => []
def Sd15_15_wireAt (i : Nat) : Nat := (Sd15_15_dictT (i / 64)).getD (i % 64) 0
def Sd15_15_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd15_15_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd15_15_stT : Nat → Nat → List (List Nat)
  | 2 => Sd15_15_stT_L2
  | 3 => Sd15_15_stT_L3
  | _ => fun _ => []
def Sd15_15_SS (s j : Nat) : List Nat := ((Sd15_15_stT s (j / 64)).getD (j % 64) []).map Sd15_15_wireAt
def Sd15_15_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd15_15_SS s j).map (fun w => (w, projBit Sd15_15_r1sG w, projBit Sd15_15_r2sG w))
theorem Sd15_15_SD_eq (s j : Nat) :
    Sd15_15_SD s j = (Sd15_15_SS s j).map (fun w => (w, projBit Sd15_15_r1sG w, projBit Sd15_15_r2sG w)) := rfl
def Sd15_15_htAt (s i : Nat) : Nat := hk 0 (Sd15_15_SS s i)
def Sd15_15_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd15_15_btT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd15_15_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd15_15_btT : Nat → Nat → List Nat
  | 2 => Sd15_15_btT_L2
  | 3 => Sd15_15_btT_L3
  | _ => fun _ => []
def Sd15_15_btAt (s b : Nat) : Nat := (Sd15_15_btT s (b / 64)).getD (b % 64) 0
def Sd15_15_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd15_15_htAt s) (Sd15_15_NN s) h1 4 (Sd15_15_btAt s (h1 % Sd15_15_BM s))
def Sd15_15_idx (s : Nat) (zs : List Nat) : Nat := Sd15_15_idxH s (hk 0 zs)
def Sd15_15_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd15_15_CM : Nat → Nat
  | _ => 1
def Sd15_15_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd15_15_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd15_15_cbAt (s b : Nat) : Nat := (Sd15_15_cbT s (b / 64)).getD (b % 64) 0
def Sd15_15_cpAt (s i : Nat) : Nat := (Sd15_15_cpT s (i / 64)).getD (i % 64) 0
def Sd15_15_cvAt (k : Nat) : Nat :=
  let e := (Sd15_15_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd15_15_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd15_15_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd15_15_cpAt s) (fun k => Sd15_15_checkCutByIdx s ws (Sd15_15_cvAt k)) (h1 / Sd15_15_CM s) 12
    (Sd15_15_cbAt s (h1 % Sd15_15_CM s)) (Sd15_15_cbAt s (h1 % Sd15_15_CM s + 1))
def Sd15_15_cutHit (s : Nat) (ws : List Nat) : Bool := Sd15_15_cutHitH s (hk 0 ws) ws
theorem Sd15_15_cutHitH_sound {u ys} (h : Sd15_15_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d15_15 Sd15_15_goalM u ys := by
  unfold Sd15_15_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd15_15_checkCutByIdx u ys (Sd15_15_cvAt k) = true := hk1
  unfold Sd15_15_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd15_15_cutHit_sound {u ys} (h : Sd15_15_cutHit u ys = true) : ¬ RunD dom_d15_15 Sd15_15_goalM u ys := Sd15_15_cutHitH_sound h
def Sd15_15_symsG : List (List (Nat × Nat)) := []
theorem Sd15_15_symsG_ok : Sd15_15_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d15_15 == dom_d15_15) && (applyMoves ms Sd15_15_goalM == Sd15_15_goalM)) = true := by decide +kernel
def Sd15_15_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (4294901760 * 18446744073709551616 + 4294901760), 16), (1, 2, 18446744069414584320, 32), (0, 1, (4294901760 * 18446744073709551616 + 4294901760), 16)]
set_option maxRecDepth 100000 in
def Sd15_15_xsG : List Nat := [(9223372039002259456 * 18446744073709551616 + 9223372039002259456), (9223512774343131136 * 18446744073709551616 + 9223512774343131136), (9223512776490647552 * 18446744073709551616 + 0)]
def Sd15_15_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd15_15_symsG cz (hk 0 cz)
def Sd15_15_oriC (zs : List Nat) : List Nat := capply dom_d15_15 Sd15_15_goalM (csel (ckeys Sd15_15_xsG Sd15_15_goalM zs) Sd15_15_netG) zs
def Sd15_15_ori (zs : List Nat) : List Nat := Sd15_15_oriP (Sd15_15_oriC zs)
theorem Sd15_15_ori_ok {u ys} (h : RunD dom_d15_15 Sd15_15_goalM u ys) : RunD dom_d15_15 Sd15_15_goalM u (Sd15_15_ori ys) :=
  pickMin_runD 0 (Sd15_15_oriC ys) (capply_runD (csel (ckeys Sd15_15_xsG Sd15_15_goalM ys) Sd15_15_netG) ys h) Sd15_15_symsG (Sd15_15_oriC ys) (hk 0 (Sd15_15_oriC ys)) Sd15_15_symsG_ok (capply_runD (csel (ckeys Sd15_15_xsG Sd15_15_goalM ys) Sd15_15_netG) ys h)
def Sd15_15_Z (s : Nat) := bar dom_d15_15 Sd15_15_goalM Sd15_15_pairsG Sd15_15_r1sG Sd15_15_r2sG Sd15_15_mpG Sd15_15_SD Sd15_15_SS Sd15_15_NN Sd15_15_htAt Sd15_15_idxH Sd15_15_ori 0 Sd15_15_pool6G Sd15_15_cutHitH s
theorem Sd15_15_z0 : ∀ i, 0 ≤ i → i < 0 → Sd15_15_Z 0 i = true := by omega
theorem Sd15_15_z1 : ∀ i, 0 ≤ i → i < 0 → Sd15_15_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_15_z2 : ∀ i, 0 ≤ i → i < 1 → Sd15_15_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd15_15_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_15_z3 : ∀ i, 0 ≤ i → i < 1 → Sd15_15_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd15_15_Z 3) 1 0 = true)
theorem Sd15_15_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd15_15_NN s, Sd15_15_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd15_15_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_15_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_15_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_15_z3 i (Nat.zero_le i) hi
def Sd15_15_RootG (s : Nat) : Bool :=
  scr dom_d15_15 Sd15_15_goalM s Sd15_15_pool6G Sd15_15_xsM || Sd15_15_cutHit s (Sd15_15_ori Sd15_15_xsM) || found Sd15_15_SS Sd15_15_NN Sd15_15_idx s (Sd15_15_ori Sd15_15_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_15_rootChecked : span Sd15_15_RootG 2 2 = true := by decide +kernel
theorem Sd15_15_proper_failG : ∀ zs ∈ Sd15_15_xsM.sublists, zs ≠ Sd15_15_xsM → unorientedCov Sd15_15_pairsG zs = false := by decide +kernel
theorem Sd15_15_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d15_15 Sd15_15_goalM s Sd15_15_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd15_15_rootChecked s hmin (by omega)
  unfold Sd15_15_RootG at hr
  rw [scr_no Sd15_15_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd15_15_cutHit_sound hcut (Sd15_15_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd15_15_SD_eq (by decide +kernel) Sd15_15_ori_ok Sd15_15_cutHitH_sound Sd15_15_checked s hs _ hf.1 (Run.perm hf.2 (Sd15_15_ori_ok h))
theorem Sd15_15_noCircuit : Lower dom_d15_15 roots_d15_15 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d15_15 goalT := by
    have h0 : isConstB dom_d15_15 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd15_15_xsM ∧ ws.Perm zs := by
    refine ⟨Sd15_15_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd15_15_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd15_15_xsM
  · subst heq; exact Sd15_15_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd15_15_pairsG (by decide +kernel) hrun'
    have hbad := Sd15_15_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d15_15 : Lower dom_d15_15 roots_d15_15 goalT 4 := Sd15_15_noCircuit

def dom_d11_11 : Nat := (9799982325021313024 * 18446744073709551616 + 9799982325021313024)
set_option maxRecDepth 100000 in
def roots_d11_11 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d11_11 : Lower dom_d11_11 roots_d11_11 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9223512776490647552 * 18446744073709551616 + 9223512776490647552), 59, 63)] (by decide +kernel) (by decide +kernel) low_d15_15

def dom_d13_13 : Nat := (11529390970613309440 * 18446744073709551616 + 11529390970613309440)
set_option maxRecDepth 100000 in
def roots_d13_13 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d13_13 : Lower dom_d13_13 roots_d13_13 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9223512776490647552 * 18446744073709551616 + 9223512776490647552), 61, 63)] (by decide +kernel) (by decide +kernel) low_d15_15

def dom_d43_43 : Nat := (9799982322739576832 * 18446744073709551616 + 9799982322739576832)
set_option maxRecDepth 100000 in
def roots_d43_43 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def Sd43_43_pairsG : List (Nat × Nat) := [(47, 63), (47, 111), (59, 63), (59, 123), (107, 111), (107, 123)]
set_option maxRecDepth 100000 in
def Sd43_43_r1sG : List Nat := [47, 47, 59, 59, 107, 107]
set_option maxRecDepth 100000 in
def Sd43_43_r2sG : List Nat := [63, 111, 63, 123, 111, 123]
def Sd43_43_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd43_43_pool6G : List Nat := []
def Sd43_43_xsM : List Nat := roots_d43_43.map (· &&& dom_d43_43)
def Sd43_43_goalM : Nat := goalT &&& dom_d43_43
def Sd43_43_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd43_43_dictT : Nat → List Nat
  | 0 => [(9223512774343131136 * 18446744073709551616 + 9223512774343131136), (9799832789158199296 * 18446744073709551616 + 9799832789158199296), (9799982322739576832 * 18446744073709551616 + 0)]
  | _ => []
def Sd43_43_wireAt (i : Nat) : Nat := (Sd43_43_dictT (i / 64)).getD (i % 64) 0
def Sd43_43_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd43_43_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd43_43_stT : Nat → Nat → List (List Nat)
  | 2 => Sd43_43_stT_L2
  | 3 => Sd43_43_stT_L3
  | _ => fun _ => []
def Sd43_43_SS (s j : Nat) : List Nat := ((Sd43_43_stT s (j / 64)).getD (j % 64) []).map Sd43_43_wireAt
def Sd43_43_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd43_43_SS s j).map (fun w => (w, projBit Sd43_43_r1sG w, projBit Sd43_43_r2sG w))
theorem Sd43_43_SD_eq (s j : Nat) :
    Sd43_43_SD s j = (Sd43_43_SS s j).map (fun w => (w, projBit Sd43_43_r1sG w, projBit Sd43_43_r2sG w)) := rfl
def Sd43_43_htAt (s i : Nat) : Nat := hk 0 (Sd43_43_SS s i)
def Sd43_43_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd43_43_btT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd43_43_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd43_43_btT : Nat → Nat → List Nat
  | 2 => Sd43_43_btT_L2
  | 3 => Sd43_43_btT_L3
  | _ => fun _ => []
def Sd43_43_btAt (s b : Nat) : Nat := (Sd43_43_btT s (b / 64)).getD (b % 64) 0
def Sd43_43_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd43_43_htAt s) (Sd43_43_NN s) h1 4 (Sd43_43_btAt s (h1 % Sd43_43_BM s))
def Sd43_43_idx (s : Nat) (zs : List Nat) : Nat := Sd43_43_idxH s (hk 0 zs)
def Sd43_43_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd43_43_CM : Nat → Nat
  | _ => 1
def Sd43_43_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd43_43_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd43_43_cbAt (s b : Nat) : Nat := (Sd43_43_cbT s (b / 64)).getD (b % 64) 0
def Sd43_43_cpAt (s i : Nat) : Nat := (Sd43_43_cpT s (i / 64)).getD (i % 64) 0
def Sd43_43_cvAt (k : Nat) : Nat :=
  let e := (Sd43_43_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd43_43_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd43_43_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd43_43_cpAt s) (fun k => Sd43_43_checkCutByIdx s ws (Sd43_43_cvAt k)) (h1 / Sd43_43_CM s) 12
    (Sd43_43_cbAt s (h1 % Sd43_43_CM s)) (Sd43_43_cbAt s (h1 % Sd43_43_CM s + 1))
def Sd43_43_cutHit (s : Nat) (ws : List Nat) : Bool := Sd43_43_cutHitH s (hk 0 ws) ws
theorem Sd43_43_cutHitH_sound {u ys} (h : Sd43_43_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d43_43 Sd43_43_goalM u ys := by
  unfold Sd43_43_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd43_43_checkCutByIdx u ys (Sd43_43_cvAt k) = true := hk1
  unfold Sd43_43_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd43_43_cutHit_sound {u ys} (h : Sd43_43_cutHit u ys = true) : ¬ RunD dom_d43_43 Sd43_43_goalM u ys := Sd43_43_cutHitH_sound h
def Sd43_43_symsG : List (List (Nat × Nat)) := []
theorem Sd43_43_symsG_ok : Sd43_43_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d43_43 == dom_d43_43) && (applyMoves ms Sd43_43_goalM == Sd43_43_goalM)) = true := by decide +kernel
def Sd43_43_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (264913582878960 * 18446744073709551616 + 264913582878960), 12), (1, 2, 18446462603027742720, 48), (0, 1, (264913582878960 * 18446744073709551616 + 264913582878960), 12)]
set_option maxRecDepth 100000 in
def Sd43_43_xsG : List Nat := [(9223512774343131136 * 18446744073709551616 + 9223512774343131136), (9799832789158199296 * 18446744073709551616 + 9799832789158199296), (9799982322739576832 * 18446744073709551616 + 0)]
def Sd43_43_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd43_43_symsG cz (hk 0 cz)
def Sd43_43_oriC (zs : List Nat) : List Nat := capply dom_d43_43 Sd43_43_goalM (csel (ckeys Sd43_43_xsG Sd43_43_goalM zs) Sd43_43_netG) zs
def Sd43_43_ori (zs : List Nat) : List Nat := Sd43_43_oriP (Sd43_43_oriC zs)
theorem Sd43_43_ori_ok {u ys} (h : RunD dom_d43_43 Sd43_43_goalM u ys) : RunD dom_d43_43 Sd43_43_goalM u (Sd43_43_ori ys) :=
  pickMin_runD 0 (Sd43_43_oriC ys) (capply_runD (csel (ckeys Sd43_43_xsG Sd43_43_goalM ys) Sd43_43_netG) ys h) Sd43_43_symsG (Sd43_43_oriC ys) (hk 0 (Sd43_43_oriC ys)) Sd43_43_symsG_ok (capply_runD (csel (ckeys Sd43_43_xsG Sd43_43_goalM ys) Sd43_43_netG) ys h)
def Sd43_43_Z (s : Nat) := bar dom_d43_43 Sd43_43_goalM Sd43_43_pairsG Sd43_43_r1sG Sd43_43_r2sG Sd43_43_mpG Sd43_43_SD Sd43_43_SS Sd43_43_NN Sd43_43_htAt Sd43_43_idxH Sd43_43_ori 0 Sd43_43_pool6G Sd43_43_cutHitH s
theorem Sd43_43_z0 : ∀ i, 0 ≤ i → i < 0 → Sd43_43_Z 0 i = true := by omega
theorem Sd43_43_z1 : ∀ i, 0 ≤ i → i < 0 → Sd43_43_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd43_43_z2 : ∀ i, 0 ≤ i → i < 1 → Sd43_43_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd43_43_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd43_43_z3 : ∀ i, 0 ≤ i → i < 1 → Sd43_43_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd43_43_Z 3) 1 0 = true)
theorem Sd43_43_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd43_43_NN s, Sd43_43_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd43_43_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd43_43_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd43_43_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd43_43_z3 i (Nat.zero_le i) hi
def Sd43_43_RootG (s : Nat) : Bool :=
  scr dom_d43_43 Sd43_43_goalM s Sd43_43_pool6G Sd43_43_xsM || Sd43_43_cutHit s (Sd43_43_ori Sd43_43_xsM) || found Sd43_43_SS Sd43_43_NN Sd43_43_idx s (Sd43_43_ori Sd43_43_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd43_43_rootChecked : span Sd43_43_RootG 2 2 = true := by decide +kernel
theorem Sd43_43_proper_failG : ∀ zs ∈ Sd43_43_xsM.sublists, zs ≠ Sd43_43_xsM → unorientedCov Sd43_43_pairsG zs = false := by decide +kernel
theorem Sd43_43_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d43_43 Sd43_43_goalM s Sd43_43_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd43_43_rootChecked s hmin (by omega)
  unfold Sd43_43_RootG at hr
  rw [scr_no Sd43_43_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd43_43_cutHit_sound hcut (Sd43_43_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd43_43_SD_eq (by decide +kernel) Sd43_43_ori_ok Sd43_43_cutHitH_sound Sd43_43_checked s hs _ hf.1 (Run.perm hf.2 (Sd43_43_ori_ok h))
theorem Sd43_43_noCircuit : Lower dom_d43_43 roots_d43_43 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d43_43 goalT := by
    have h0 : isConstB dom_d43_43 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd43_43_xsM ∧ ws.Perm zs := by
    refine ⟨Sd43_43_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd43_43_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd43_43_xsM
  · subst heq; exact Sd43_43_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd43_43_pairsG (by decide +kernel) hrun'
    have hbad := Sd43_43_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d43_43 : Lower dom_d43_43 roots_d43_43 goalT 4 := Sd43_43_noCircuit

def dom_d41_41 : Nat := (12249977903424471040 * 18446744073709551616 + 12249977903424471040)
set_option maxRecDepth 100000 in
def roots_d41_41 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d41_41 : Lower dom_d41_41 roots_d41_41 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9799982322739576832 * 18446744073709551616 + 9799982322739576832), 61, 63)] (by decide +kernel) (by decide +kernel) low_d43_43

def dom_d29_29 : Nat := (11529215048752824320 * 18446744073709551616 + 11529215048752824320)
set_option maxRecDepth 100000 in
def roots_d29_29 : List Nat := [xs256.getD 1 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd29_29_pairsG : List (Nat × Nat) := [(31, 63), (31, 95), (61, 63), (61, 125), (93, 95), (93, 125)]
set_option maxRecDepth 100000 in
def Sd29_29_r1sG : List Nat := [31, 31, 61, 61, 93, 93]
set_option maxRecDepth 100000 in
def Sd29_29_r2sG : List Nat := [63, 95, 63, 125, 95, 125]
def Sd29_29_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd29_29_pool6G : List Nat := []
def Sd29_29_xsM : List Nat := roots_d29_29.map (· &&& dom_d29_29)
def Sd29_29_goalM : Nat := goalT &&& dom_d29_29
def Sd29_29_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd29_29_dictT : Nat → List Nat
  | 0 => [(9223372039002259456 * 18446744073709551616 + 9223372039002259456), (11529215046068469760 * 18446744073709551616 + 11529215046068469760), (11529215048752824320 * 18446744073709551616 + 0)]
  | _ => []
def Sd29_29_wireAt (i : Nat) : Nat := (Sd29_29_dictT (i / 64)).getD (i % 64) 0
def Sd29_29_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd29_29_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd29_29_stT : Nat → Nat → List (List Nat)
  | 2 => Sd29_29_stT_L2
  | 3 => Sd29_29_stT_L3
  | _ => fun _ => []
def Sd29_29_SS (s j : Nat) : List Nat := ((Sd29_29_stT s (j / 64)).getD (j % 64) []).map Sd29_29_wireAt
def Sd29_29_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd29_29_SS s j).map (fun w => (w, projBit Sd29_29_r1sG w, projBit Sd29_29_r2sG w))
theorem Sd29_29_SD_eq (s j : Nat) :
    Sd29_29_SD s j = (Sd29_29_SS s j).map (fun w => (w, projBit Sd29_29_r1sG w, projBit Sd29_29_r2sG w)) := rfl
def Sd29_29_htAt (s i : Nat) : Nat := hk 0 (Sd29_29_SS s i)
def Sd29_29_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd29_29_btT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd29_29_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd29_29_btT : Nat → Nat → List Nat
  | 2 => Sd29_29_btT_L2
  | 3 => Sd29_29_btT_L3
  | _ => fun _ => []
def Sd29_29_btAt (s b : Nat) : Nat := (Sd29_29_btT s (b / 64)).getD (b % 64) 0
def Sd29_29_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd29_29_htAt s) (Sd29_29_NN s) h1 4 (Sd29_29_btAt s (h1 % Sd29_29_BM s))
def Sd29_29_idx (s : Nat) (zs : List Nat) : Nat := Sd29_29_idxH s (hk 0 zs)
def Sd29_29_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd29_29_CM : Nat → Nat
  | _ => 1
def Sd29_29_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd29_29_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd29_29_cbAt (s b : Nat) : Nat := (Sd29_29_cbT s (b / 64)).getD (b % 64) 0
def Sd29_29_cpAt (s i : Nat) : Nat := (Sd29_29_cpT s (i / 64)).getD (i % 64) 0
def Sd29_29_cvAt (k : Nat) : Nat :=
  let e := (Sd29_29_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd29_29_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd29_29_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd29_29_cpAt s) (fun k => Sd29_29_checkCutByIdx s ws (Sd29_29_cvAt k)) (h1 / Sd29_29_CM s) 12
    (Sd29_29_cbAt s (h1 % Sd29_29_CM s)) (Sd29_29_cbAt s (h1 % Sd29_29_CM s + 1))
def Sd29_29_cutHit (s : Nat) (ws : List Nat) : Bool := Sd29_29_cutHitH s (hk 0 ws) ws
theorem Sd29_29_cutHitH_sound {u ys} (h : Sd29_29_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d29_29 Sd29_29_goalM u ys := by
  unfold Sd29_29_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd29_29_checkCutByIdx u ys (Sd29_29_cvAt k) = true := hk1
  unfold Sd29_29_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd29_29_cutHit_sound {u ys} (h : Sd29_29_cutHit u ys = true) : ¬ RunD dom_d29_29 Sd29_29_goalM u ys := Sd29_29_cutHitH_sound h
def Sd29_29_symsG : List (List (Nat × Nat)) := []
theorem Sd29_29_symsG_ok : Sd29_29_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d29_29 == dom_d29_29) && (applyMoves ms Sd29_29_goalM == Sd29_29_goalM)) = true := by decide +kernel
def Sd29_29_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (3435973836 * 18446744073709551616 + 3435973836), 30), (1, 2, 18446744069414584320, 32), (0, 1, (3435973836 * 18446744073709551616 + 3435973836), 30)]
set_option maxRecDepth 100000 in
def Sd29_29_xsG : List Nat := [(9223372039002259456 * 18446744073709551616 + 9223372039002259456), (11529215046068469760 * 18446744073709551616 + 11529215046068469760), (11529215048752824320 * 18446744073709551616 + 0)]
def Sd29_29_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd29_29_symsG cz (hk 0 cz)
def Sd29_29_oriC (zs : List Nat) : List Nat := capply dom_d29_29 Sd29_29_goalM (csel (ckeys Sd29_29_xsG Sd29_29_goalM zs) Sd29_29_netG) zs
def Sd29_29_ori (zs : List Nat) : List Nat := Sd29_29_oriP (Sd29_29_oriC zs)
theorem Sd29_29_ori_ok {u ys} (h : RunD dom_d29_29 Sd29_29_goalM u ys) : RunD dom_d29_29 Sd29_29_goalM u (Sd29_29_ori ys) :=
  pickMin_runD 0 (Sd29_29_oriC ys) (capply_runD (csel (ckeys Sd29_29_xsG Sd29_29_goalM ys) Sd29_29_netG) ys h) Sd29_29_symsG (Sd29_29_oriC ys) (hk 0 (Sd29_29_oriC ys)) Sd29_29_symsG_ok (capply_runD (csel (ckeys Sd29_29_xsG Sd29_29_goalM ys) Sd29_29_netG) ys h)
def Sd29_29_Z (s : Nat) := bar dom_d29_29 Sd29_29_goalM Sd29_29_pairsG Sd29_29_r1sG Sd29_29_r2sG Sd29_29_mpG Sd29_29_SD Sd29_29_SS Sd29_29_NN Sd29_29_htAt Sd29_29_idxH Sd29_29_ori 0 Sd29_29_pool6G Sd29_29_cutHitH s
theorem Sd29_29_z0 : ∀ i, 0 ≤ i → i < 0 → Sd29_29_Z 0 i = true := by omega
theorem Sd29_29_z1 : ∀ i, 0 ≤ i → i < 0 → Sd29_29_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd29_29_z2 : ∀ i, 0 ≤ i → i < 1 → Sd29_29_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd29_29_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd29_29_z3 : ∀ i, 0 ≤ i → i < 1 → Sd29_29_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd29_29_Z 3) 1 0 = true)
theorem Sd29_29_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd29_29_NN s, Sd29_29_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd29_29_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd29_29_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd29_29_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd29_29_z3 i (Nat.zero_le i) hi
def Sd29_29_RootG (s : Nat) : Bool :=
  scr dom_d29_29 Sd29_29_goalM s Sd29_29_pool6G Sd29_29_xsM || Sd29_29_cutHit s (Sd29_29_ori Sd29_29_xsM) || found Sd29_29_SS Sd29_29_NN Sd29_29_idx s (Sd29_29_ori Sd29_29_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd29_29_rootChecked : span Sd29_29_RootG 2 2 = true := by decide +kernel
theorem Sd29_29_proper_failG : ∀ zs ∈ Sd29_29_xsM.sublists, zs ≠ Sd29_29_xsM → unorientedCov Sd29_29_pairsG zs = false := by decide +kernel
theorem Sd29_29_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d29_29 Sd29_29_goalM s Sd29_29_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd29_29_rootChecked s hmin (by omega)
  unfold Sd29_29_RootG at hr
  rw [scr_no Sd29_29_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd29_29_cutHit_sound hcut (Sd29_29_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd29_29_SD_eq (by decide +kernel) Sd29_29_ori_ok Sd29_29_cutHitH_sound Sd29_29_checked s hs _ hf.1 (Run.perm hf.2 (Sd29_29_ori_ok h))
theorem Sd29_29_noCircuit : Lower dom_d29_29 roots_d29_29 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d29_29 goalT := by
    have h0 : isConstB dom_d29_29 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd29_29_xsM ∧ ws.Perm zs := by
    refine ⟨Sd29_29_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd29_29_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd29_29_xsM
  · subst heq; exact Sd29_29_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd29_29_pairsG (by decide +kernel) hrun'
    have hbad := Sd29_29_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d29_29 : Lower dom_d29_29 roots_d29_29 goalT 4 := Sd29_29_noCircuit

def dom_d25_25 : Nat := (12249790989299875840 * 18446744073709551616 + 12249790989299875840)
set_option maxRecDepth 100000 in
def roots_d25_25 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d25_25 : Lower dom_d25_25 roots_d25_25 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((11529215048752824320 * 18446744073709551616 + 11529215048752824320), 59, 63)] (by decide +kernel) (by decide +kernel) low_d29_29

def dom_d73_73 : Nat := (12249977906276641280 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d73_73 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd73_73_pairsG : List (Nat × Nat) := [(75, 91), (77, 109), (79, 95), (79, 111), (89, 91), (89, 121), (93, 95), (93, 125), (105, 109), (105, 121), (107, 111), (107, 123)]
set_option maxRecDepth 100000 in
def Sd73_73_r1sG : List Nat := [75, 77, 79, 79, 89, 89, 93, 93, 105, 105, 107, 107]
set_option maxRecDepth 100000 in
def Sd73_73_r2sG : List Nat := [91, 109, 95, 111, 91, 121, 95, 125, 109, 121, 111, 123]
def Sd73_73_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd73_73_pool6G : List Nat := []
def Sd73_73_xsM : List Nat := roots_d73_73.map (· &&& dom_d73_73)
def Sd73_73_goalM : Nat := goalT &&& dom_d73_73
def Sd73_73_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd73_73_dictT : Nat → List Nat
  | 0 => [(9799982325021313024 * 18446744073709551616 + 0), (11529390970613309440 * 18446744073709551616 + 0), (12249790989299875840 * 18446744073709551616 + 0), (12249977903424471040 * 18446744073709551616 + 0)]
  | _ => []
def Sd73_73_wireAt (i : Nat) : Nat := (Sd73_73_dictT (i / 64)).getD (i % 64) 0
def Sd73_73_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd73_73_stT : Nat → Nat → List (List Nat)
  | 3 => Sd73_73_stT_L3
  | _ => fun _ => []
def Sd73_73_SS (s j : Nat) : List Nat := ((Sd73_73_stT s (j / 64)).getD (j % 64) []).map Sd73_73_wireAt
def Sd73_73_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd73_73_SS s j).map (fun w => (w, projBit Sd73_73_r1sG w, projBit Sd73_73_r2sG w))
theorem Sd73_73_SD_eq (s j : Nat) :
    Sd73_73_SD s j = (Sd73_73_SS s j).map (fun w => (w, projBit Sd73_73_r1sG w, projBit Sd73_73_r2sG w)) := rfl
def Sd73_73_htAt (s i : Nat) : Nat := hk 0 (Sd73_73_SS s i)
def Sd73_73_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd73_73_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd73_73_btT : Nat → Nat → List Nat
  | 3 => Sd73_73_btT_L3
  | _ => fun _ => []
def Sd73_73_btAt (s b : Nat) : Nat := (Sd73_73_btT s (b / 64)).getD (b % 64) 0
def Sd73_73_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd73_73_htAt s) (Sd73_73_NN s) h1 4 (Sd73_73_btAt s (h1 % Sd73_73_BM s))
def Sd73_73_idx (s : Nat) (zs : List Nat) : Nat := Sd73_73_idxH s (hk 0 zs)
def Sd73_73_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd73_73_CM : Nat → Nat
  | _ => 1
def Sd73_73_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd73_73_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd73_73_cbAt (s b : Nat) : Nat := (Sd73_73_cbT s (b / 64)).getD (b % 64) 0
def Sd73_73_cpAt (s i : Nat) : Nat := (Sd73_73_cpT s (i / 64)).getD (i % 64) 0
def Sd73_73_cvAt (k : Nat) : Nat :=
  let e := (Sd73_73_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd73_73_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd73_73_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd73_73_cpAt s) (fun k => Sd73_73_checkCutByIdx s ws (Sd73_73_cvAt k)) (h1 / Sd73_73_CM s) 12
    (Sd73_73_cbAt s (h1 % Sd73_73_CM s)) (Sd73_73_cbAt s (h1 % Sd73_73_CM s + 1))
def Sd73_73_cutHit (s : Nat) (ws : List Nat) : Bool := Sd73_73_cutHitH s (hk 0 ws) ws
theorem Sd73_73_cutHitH_sound {u ys} (h : Sd73_73_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d73_73 Sd73_73_goalM u ys := by
  unfold Sd73_73_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd73_73_checkCutByIdx u ys (Sd73_73_cvAt k) = true := hk1
  unfold Sd73_73_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd73_73_cutHit_sound {u ys} (h : Sd73_73_cutHit u ys = true) : ¬ RunD dom_d73_73 Sd73_73_goalM u ys := Sd73_73_cutHitH_sound h
def Sd73_73_symsG : List (List (Nat × Nat)) := [[((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((4294901760 * 18446744073709551616 + 4294901760), 16)]]
theorem Sd73_73_symsG_ok : Sd73_73_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d73_73 == dom_d73_73) && (applyMoves ms Sd73_73_goalM == Sd73_73_goalM)) = true := by decide +kernel
def Sd73_73_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd73_73_xsG : List Nat := []
def Sd73_73_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd73_73_symsG cz (hk 0 cz)
def Sd73_73_oriC (zs : List Nat) : List Nat := capply dom_d73_73 Sd73_73_goalM (csel (ckeys Sd73_73_xsG Sd73_73_goalM zs) Sd73_73_netG) zs
def Sd73_73_ori (zs : List Nat) : List Nat := Sd73_73_oriP (Sd73_73_oriC zs)
theorem Sd73_73_ori_ok {u ys} (h : RunD dom_d73_73 Sd73_73_goalM u ys) : RunD dom_d73_73 Sd73_73_goalM u (Sd73_73_ori ys) :=
  pickMin_runD 0 (Sd73_73_oriC ys) (capply_runD (csel (ckeys Sd73_73_xsG Sd73_73_goalM ys) Sd73_73_netG) ys h) Sd73_73_symsG (Sd73_73_oriC ys) (hk 0 (Sd73_73_oriC ys)) Sd73_73_symsG_ok (capply_runD (csel (ckeys Sd73_73_xsG Sd73_73_goalM ys) Sd73_73_netG) ys h)
def Sd73_73_Z (s : Nat) := bar dom_d73_73 Sd73_73_goalM Sd73_73_pairsG Sd73_73_r1sG Sd73_73_r2sG Sd73_73_mpG Sd73_73_SD Sd73_73_SS Sd73_73_NN Sd73_73_htAt Sd73_73_idxH Sd73_73_ori 0 Sd73_73_pool6G Sd73_73_cutHitH s
theorem Sd73_73_z0 : ∀ i, 0 ≤ i → i < 0 → Sd73_73_Z 0 i = true := by omega
theorem Sd73_73_z1 : ∀ i, 0 ≤ i → i < 0 → Sd73_73_Z 1 i = true := by omega
theorem Sd73_73_z2 : ∀ i, 0 ≤ i → i < 0 → Sd73_73_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd73_73_z3 : ∀ i, 0 ≤ i → i < 1 → Sd73_73_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd73_73_Z 3) 1 0 = true)
theorem Sd73_73_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd73_73_NN s, Sd73_73_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd73_73_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd73_73_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd73_73_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd73_73_z3 i (Nat.zero_le i) hi
def Sd73_73_RootG (s : Nat) : Bool :=
  scr dom_d73_73 Sd73_73_goalM s Sd73_73_pool6G Sd73_73_xsM || Sd73_73_cutHit s (Sd73_73_ori Sd73_73_xsM) || found Sd73_73_SS Sd73_73_NN Sd73_73_idx s (Sd73_73_ori Sd73_73_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd73_73_rootChecked : span Sd73_73_RootG 1 3 = true := by decide +kernel
theorem Sd73_73_proper_failG : ∀ zs ∈ Sd73_73_xsM.sublists, zs ≠ Sd73_73_xsM → unorientedCov Sd73_73_pairsG zs = false := by decide +kernel
theorem Sd73_73_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d73_73 Sd73_73_goalM s Sd73_73_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd73_73_rootChecked s hmin (by omega)
  unfold Sd73_73_RootG at hr
  rw [scr_no Sd73_73_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd73_73_cutHit_sound hcut (Sd73_73_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd73_73_SD_eq (by decide +kernel) Sd73_73_ori_ok Sd73_73_cutHitH_sound Sd73_73_checked s hs _ hf.1 (Run.perm hf.2 (Sd73_73_ori_ok h))
theorem Sd73_73_noCircuit : Lower dom_d73_73 roots_d73_73 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d73_73 goalT := by
    have h0 : isConstB dom_d73_73 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd73_73_xsM ∧ ws.Perm zs := by
    refine ⟨Sd73_73_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd73_73_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd73_73_xsM
  · subst heq; exact Sd73_73_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd73_73_pairsG (by decide +kernel) hrun'
    have hbad := Sd73_73_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d73_73 : Lower dom_d73_73 roots_d73_73 goalT 4 := Sd73_73_noCircuit

def dom_d9_9 : Nat := (12249977906276641280 * 18446744073709551616 + 12249977906276641280)
set_option maxRecDepth 100000 in
def roots_d9_9 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd9_9_pairsG : List (Nat × Nat) := [(27, 91), (31, 63), (31, 95), (45, 109), (47, 63), (47, 111), (57, 121), (59, 63), (59, 123), (61, 63), (61, 125), (75, 91), (77, 109), (79, 95), (79, 111), (89, 91), (89, 121), (93, 95), (93, 125), (105, 109), (105, 121), (107, 111), (107, 123)]
set_option maxRecDepth 100000 in
def Sd9_9_r1sG : List Nat := [27, 31, 31, 45, 47, 47, 57, 59, 59, 61, 61, 75, 77, 79, 79, 89, 89, 93, 93, 105, 105, 107, 107]
set_option maxRecDepth 100000 in
def Sd9_9_r2sG : List Nat := [91, 63, 95, 109, 63, 111, 121, 63, 123, 63, 125, 91, 109, 95, 111, 91, 121, 95, 125, 109, 121, 111, 123]
def Sd9_9_mpG : Nat := 2 ^ 23 - 1
set_option maxRecDepth 100000 in
def Sd9_9_pool6G : List Nat := []
def Sd9_9_xsM : List Nat := roots_d9_9.map (· &&& dom_d9_9)
def Sd9_9_goalM : Nat := goalT &&& dom_d9_9
def Sd9_9_NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def Sd9_9_dictT : Nat → List Nat
  | 0 => [12249977906276641280, (9799982325021313024 * 18446744073709551616 + 9799982325021313024), (11529390970613309440 * 18446744073709551616 + 11529390970613309440), (12249790989299875840 * 18446744073709551616 + 12249790989299875840), (12249977903424471040 * 18446744073709551616 + 12249977903424471040), (12249977906276641280 * 18446744073709551616 + 0)]
  | _ => []
def Sd9_9_wireAt (i : Nat) : Nat := (Sd9_9_dictT (i / 64)).getD (i % 64) 0
def Sd9_9_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4]]
  | _ => []
def Sd9_9_stT_L6 : Nat → List (List Nat)
  | 0 => [[1, 2, 3, 4, 5]]
  | _ => []
def Sd9_9_stT : Nat → Nat → List (List Nat)
  | 5 => Sd9_9_stT_L5
  | 6 => Sd9_9_stT_L6
  | _ => fun _ => []
def Sd9_9_SS (s j : Nat) : List Nat := ((Sd9_9_stT s (j / 64)).getD (j % 64) []).map Sd9_9_wireAt
def Sd9_9_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd9_9_SS s j).map (fun w => (w, projBit Sd9_9_r1sG w, projBit Sd9_9_r2sG w))
theorem Sd9_9_SD_eq (s j : Nat) :
    Sd9_9_SD s j = (Sd9_9_SS s j).map (fun w => (w, projBit Sd9_9_r1sG w, projBit Sd9_9_r2sG w)) := rfl
def Sd9_9_htAt (s i : Nat) : Nat := hk 0 (Sd9_9_SS s i)
def Sd9_9_BM : Nat → Nat
  | 5 => 2
  | 6 => 2
  | _ => 1
def Sd9_9_btT_L5 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd9_9_btT_L6 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd9_9_btT : Nat → Nat → List Nat
  | 5 => Sd9_9_btT_L5
  | 6 => Sd9_9_btT_L6
  | _ => fun _ => []
def Sd9_9_btAt (s b : Nat) : Nat := (Sd9_9_btT s (b / 64)).getD (b % 64) 0
def Sd9_9_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd9_9_htAt s) (Sd9_9_NN s) h1 4 (Sd9_9_btAt s (h1 % Sd9_9_BM s))
def Sd9_9_idx (s : Nat) (zs : List Nat) : Nat := Sd9_9_idxH s (hk 0 zs)
def Sd9_9_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)]
  | _ => []
def Sd9_9_CM : Nat → Nat
  | 4 => 1
  | 5 => 10
  | _ => 1
def Sd9_9_cpT_L4 : Nat → List Nat
  | 0 => [71909461524480]
  | _ => []
def Sd9_9_cpT_L5 : Nat → List Nat
  | 0 => [9428285915138, 863215288321, 5917056172034, 12955753447424, 14302973001731, 7190946119680, 7269552816129, 7931723579392, 17486015627266, 21868175163392, 7717091278848, 22424702156800, 6817512357890, 9988857331716, 11746786017281, 20046365196290, 6957915111427, 11615806423040, 16777031319552]
  | _ => []
def Sd9_9_cpT : Nat → Nat → List Nat
  | 4 => Sd9_9_cpT_L4
  | 5 => Sd9_9_cpT_L5
  | _ => fun _ => []
def Sd9_9_cbT_L4 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd9_9_cbT_L5 : Nat → List Nat
  | 0 => [0, 0, 1, 1, 2, 5, 6, 10, 12, 16, 19]
  | _ => []
def Sd9_9_cbT : Nat → Nat → List Nat
  | 4 => Sd9_9_cbT_L4
  | 5 => Sd9_9_cbT_L5
  | _ => fun _ => []
def Sd9_9_cbAt (s b : Nat) : Nat := (Sd9_9_cbT s (b / 64)).getD (b % 64) 0
def Sd9_9_cpAt (s i : Nat) : Nat := (Sd9_9_cpT s (i / 64)).getD (i % 64) 0
def Sd9_9_cvAt (k : Nat) : Nat :=
  let e := (Sd9_9_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd9_9_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d11_11 roots_d11_11 5 s ws hint
  | 1 => checkCutEntry dom_d13_13 roots_d13_13 5 s ws hint
  | 2 => checkCutEntry dom_d41_41 roots_d41_41 5 s ws hint
  | 3 => checkCutEntry dom_d25_25 roots_d25_25 5 s ws hint
  | 4 => checkCutEntry dom_d73_73 roots_d73_73 4 s ws hint
  | _ => false
def Sd9_9_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd9_9_cpAt s) (fun k => Sd9_9_checkCutByIdx s ws (Sd9_9_cvAt k)) (h1 / Sd9_9_CM s) 12
    (Sd9_9_cbAt s (h1 % Sd9_9_CM s)) (Sd9_9_cbAt s (h1 % Sd9_9_CM s + 1))
def Sd9_9_cutHit (s : Nat) (ws : List Nat) : Bool := Sd9_9_cutHitH s (hk 0 ws) ws
theorem Sd9_9_cutHitH_sound {u ys} (h : Sd9_9_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d9_9 Sd9_9_goalM u ys := by
  unfold Sd9_9_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd9_9_checkCutByIdx u ys (Sd9_9_cvAt k) = true := hk1
  unfold Sd9_9_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d13_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d41_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d25_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d73_73 _ hc
  · contradiction
theorem Sd9_9_cutHit_sound {u ys} (h : Sd9_9_cutHit u ys = true) : ¬ RunD dom_d9_9 Sd9_9_goalM u ys := Sd9_9_cutHitH_sound h
def Sd9_9_symsG : List (List (Nat × Nat)) := [[((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((4294901760 * 18446744073709551616 + 4294901760), 16)]]
theorem Sd9_9_symsG_ok : Sd9_9_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d9_9 == dom_d9_9) && (applyMoves ms Sd9_9_goalM == Sd9_9_goalM)) = true := by decide +kernel
def Sd9_9_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd9_9_xsG : List Nat := []
def Sd9_9_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd9_9_symsG cz (hk 0 cz)
def Sd9_9_oriC (zs : List Nat) : List Nat := capply dom_d9_9 Sd9_9_goalM (csel (ckeys Sd9_9_xsG Sd9_9_goalM zs) Sd9_9_netG) zs
def Sd9_9_ori (zs : List Nat) : List Nat := Sd9_9_oriP (Sd9_9_oriC zs)
theorem Sd9_9_ori_ok {u ys} (h : RunD dom_d9_9 Sd9_9_goalM u ys) : RunD dom_d9_9 Sd9_9_goalM u (Sd9_9_ori ys) :=
  pickMin_runD 0 (Sd9_9_oriC ys) (capply_runD (csel (ckeys Sd9_9_xsG Sd9_9_goalM ys) Sd9_9_netG) ys h) Sd9_9_symsG (Sd9_9_oriC ys) (hk 0 (Sd9_9_oriC ys)) Sd9_9_symsG_ok (capply_runD (csel (ckeys Sd9_9_xsG Sd9_9_goalM ys) Sd9_9_netG) ys h)
def Sd9_9_Z (s : Nat) := bar dom_d9_9 Sd9_9_goalM Sd9_9_pairsG Sd9_9_r1sG Sd9_9_r2sG Sd9_9_mpG Sd9_9_SD Sd9_9_SS Sd9_9_NN Sd9_9_htAt Sd9_9_idxH Sd9_9_ori 0 Sd9_9_pool6G Sd9_9_cutHitH s
theorem Sd9_9_z0 : ∀ i, 0 ≤ i → i < 0 → Sd9_9_Z 0 i = true := by omega
theorem Sd9_9_z1 : ∀ i, 0 ≤ i → i < 0 → Sd9_9_Z 1 i = true := by omega
theorem Sd9_9_z2 : ∀ i, 0 ≤ i → i < 0 → Sd9_9_Z 2 i = true := by omega
theorem Sd9_9_z3 : ∀ i, 0 ≤ i → i < 0 → Sd9_9_Z 3 i = true := by omega
theorem Sd9_9_z4 : ∀ i, 0 ≤ i → i < 0 → Sd9_9_Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd9_9_z5 : ∀ i, 0 ≤ i → i < 1 → Sd9_9_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd9_9_Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd9_9_z6 : ∀ i, 0 ≤ i → i < 1 → Sd9_9_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd9_9_Z 6) 1 0 = true)
theorem Sd9_9_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd9_9_NN s, Sd9_9_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd9_9_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd9_9_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd9_9_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd9_9_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd9_9_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd9_9_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd9_9_z6 i (Nat.zero_le i) hi
def Sd9_9_RootG (s : Nat) : Bool :=
  scr dom_d9_9 Sd9_9_goalM s Sd9_9_pool6G Sd9_9_xsM || Sd9_9_cutHit s (Sd9_9_ori Sd9_9_xsM) || found Sd9_9_SS Sd9_9_NN Sd9_9_idx s (Sd9_9_ori Sd9_9_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd9_9_rootChecked : span Sd9_9_RootG 3 4 = true := by decide +kernel
theorem Sd9_9_proper_failG : ∀ zs ∈ Sd9_9_xsM.sublists, zs ≠ Sd9_9_xsM → unorientedCov Sd9_9_pairsG zs = false := by decide +kernel
theorem Sd9_9_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d9_9 Sd9_9_goalM s Sd9_9_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd9_9_rootChecked s hmin (by omega)
  unfold Sd9_9_RootG at hr
  rw [scr_no Sd9_9_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd9_9_cutHit_sound hcut (Sd9_9_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd9_9_SD_eq (by decide +kernel) Sd9_9_ori_ok Sd9_9_cutHitH_sound Sd9_9_checked s hs _ hf.1 (Run.perm hf.2 (Sd9_9_ori_ok h))
theorem Sd9_9_noCircuit : Lower dom_d9_9 roots_d9_9 goalT 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d9_9 goalT := by
    have h0 : isConstB dom_d9_9 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd9_9_xsM ∧ ws.Perm zs := by
    refine ⟨Sd9_9_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd9_9_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd9_9_xsM
  · subst heq; exact Sd9_9_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd9_9_pairsG (by decide +kernel) hrun'
    have hbad := Sd9_9_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d9_9 : Lower dom_d9_9 roots_d9_9 goalT 7 := Sd9_9_noCircuit

def dom_d29_28 : Nat := (5764607524376412160 * 18446744073709551616 + 5764607524376412160)
set_option maxRecDepth 100000 in
def roots_d29_28 : List Nat := [xs256.getD 1 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd29_28_pairsG : List (Nat × Nat) := [(30, 62), (30, 94), (60, 62), (60, 124), (92, 94), (92, 124)]
set_option maxRecDepth 100000 in
def Sd29_28_r1sG : List Nat := [30, 30, 60, 60, 92, 92]
set_option maxRecDepth 100000 in
def Sd29_28_r2sG : List Nat := [62, 94, 62, 124, 94, 124]
def Sd29_28_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd29_28_pool6G : List Nat := []
def Sd29_28_xsM : List Nat := roots_d29_28.map (· &&& dom_d29_28)
def Sd29_28_goalM : Nat := goalT &&& dom_d29_28
def Sd29_28_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd29_28_dictT : Nat → List Nat
  | 0 => [(4611686019501129728 * 18446744073709551616 + 4611686019501129728), (5764607523034234880 * 18446744073709551616 + 5764607523034234880), (5764607524376412160 * 18446744073709551616 + 0)]
  | _ => []
def Sd29_28_wireAt (i : Nat) : Nat := (Sd29_28_dictT (i / 64)).getD (i % 64) 0
def Sd29_28_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd29_28_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd29_28_stT : Nat → Nat → List (List Nat)
  | 2 => Sd29_28_stT_L2
  | 3 => Sd29_28_stT_L3
  | _ => fun _ => []
def Sd29_28_SS (s j : Nat) : List Nat := ((Sd29_28_stT s (j / 64)).getD (j % 64) []).map Sd29_28_wireAt
def Sd29_28_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd29_28_SS s j).map (fun w => (w, projBit Sd29_28_r1sG w, projBit Sd29_28_r2sG w))
theorem Sd29_28_SD_eq (s j : Nat) :
    Sd29_28_SD s j = (Sd29_28_SS s j).map (fun w => (w, projBit Sd29_28_r1sG w, projBit Sd29_28_r2sG w)) := rfl
def Sd29_28_htAt (s i : Nat) : Nat := hk 0 (Sd29_28_SS s i)
def Sd29_28_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd29_28_btT_L2 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd29_28_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd29_28_btT : Nat → Nat → List Nat
  | 2 => Sd29_28_btT_L2
  | 3 => Sd29_28_btT_L3
  | _ => fun _ => []
def Sd29_28_btAt (s b : Nat) : Nat := (Sd29_28_btT s (b / 64)).getD (b % 64) 0
def Sd29_28_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd29_28_htAt s) (Sd29_28_NN s) h1 4 (Sd29_28_btAt s (h1 % Sd29_28_BM s))
def Sd29_28_idx (s : Nat) (zs : List Nat) : Nat := Sd29_28_idxH s (hk 0 zs)
def Sd29_28_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd29_28_CM : Nat → Nat
  | _ => 1
def Sd29_28_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd29_28_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd29_28_cbAt (s b : Nat) : Nat := (Sd29_28_cbT s (b / 64)).getD (b % 64) 0
def Sd29_28_cpAt (s i : Nat) : Nat := (Sd29_28_cpT s (i / 64)).getD (i % 64) 0
def Sd29_28_cvAt (k : Nat) : Nat :=
  let e := (Sd29_28_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd29_28_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd29_28_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd29_28_cpAt s) (fun k => Sd29_28_checkCutByIdx s ws (Sd29_28_cvAt k)) (h1 / Sd29_28_CM s) 12
    (Sd29_28_cbAt s (h1 % Sd29_28_CM s)) (Sd29_28_cbAt s (h1 % Sd29_28_CM s + 1))
def Sd29_28_cutHit (s : Nat) (ws : List Nat) : Bool := Sd29_28_cutHitH s (hk 0 ws) ws
theorem Sd29_28_cutHitH_sound {u ys} (h : Sd29_28_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d29_28 Sd29_28_goalM u ys := by
  unfold Sd29_28_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd29_28_checkCutByIdx u ys (Sd29_28_cvAt k) = true := hk1
  unfold Sd29_28_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd29_28_cutHit_sound {u ys} (h : Sd29_28_cutHit u ys = true) : ¬ RunD dom_d29_28 Sd29_28_goalM u ys := Sd29_28_cutHitH_sound h
def Sd29_28_symsG : List (List (Nat × Nat)) := []
theorem Sd29_28_symsG_ok : Sd29_28_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d29_28 == dom_d29_28) && (applyMoves ms Sd29_28_goalM == Sd29_28_goalM)) = true := by decide +kernel
def Sd29_28_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (3435973836 * 18446744073709551616 + 3435973836), 30), (1, 2, 18446744069414584320, 32), (0, 1, (3435973836 * 18446744073709551616 + 3435973836), 30)]
set_option maxRecDepth 100000 in
def Sd29_28_xsG : List Nat := [(4611686019501129728 * 18446744073709551616 + 4611686019501129728), (5764607523034234880 * 18446744073709551616 + 5764607523034234880), (5764607524376412160 * 18446744073709551616 + 0)]
def Sd29_28_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd29_28_symsG cz (hk 0 cz)
def Sd29_28_oriC (zs : List Nat) : List Nat := capply dom_d29_28 Sd29_28_goalM (csel (ckeys Sd29_28_xsG Sd29_28_goalM zs) Sd29_28_netG) zs
def Sd29_28_ori (zs : List Nat) : List Nat := Sd29_28_oriP (Sd29_28_oriC zs)
theorem Sd29_28_ori_ok {u ys} (h : RunD dom_d29_28 Sd29_28_goalM u ys) : RunD dom_d29_28 Sd29_28_goalM u (Sd29_28_ori ys) :=
  pickMin_runD 0 (Sd29_28_oriC ys) (capply_runD (csel (ckeys Sd29_28_xsG Sd29_28_goalM ys) Sd29_28_netG) ys h) Sd29_28_symsG (Sd29_28_oriC ys) (hk 0 (Sd29_28_oriC ys)) Sd29_28_symsG_ok (capply_runD (csel (ckeys Sd29_28_xsG Sd29_28_goalM ys) Sd29_28_netG) ys h)
def Sd29_28_Z (s : Nat) := bar dom_d29_28 Sd29_28_goalM Sd29_28_pairsG Sd29_28_r1sG Sd29_28_r2sG Sd29_28_mpG Sd29_28_SD Sd29_28_SS Sd29_28_NN Sd29_28_htAt Sd29_28_idxH Sd29_28_ori 0 Sd29_28_pool6G Sd29_28_cutHitH s
theorem Sd29_28_z0 : ∀ i, 0 ≤ i → i < 0 → Sd29_28_Z 0 i = true := by omega
theorem Sd29_28_z1 : ∀ i, 0 ≤ i → i < 0 → Sd29_28_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd29_28_z2 : ∀ i, 0 ≤ i → i < 1 → Sd29_28_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd29_28_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd29_28_z3 : ∀ i, 0 ≤ i → i < 1 → Sd29_28_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd29_28_Z 3) 1 0 = true)
theorem Sd29_28_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd29_28_NN s, Sd29_28_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd29_28_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd29_28_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd29_28_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd29_28_z3 i (Nat.zero_le i) hi
def Sd29_28_RootG (s : Nat) : Bool :=
  scr dom_d29_28 Sd29_28_goalM s Sd29_28_pool6G Sd29_28_xsM || Sd29_28_cutHit s (Sd29_28_ori Sd29_28_xsM) || found Sd29_28_SS Sd29_28_NN Sd29_28_idx s (Sd29_28_ori Sd29_28_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd29_28_rootChecked : span Sd29_28_RootG 2 2 = true := by decide +kernel
theorem Sd29_28_proper_failG : ∀ zs ∈ Sd29_28_xsM.sublists, zs ≠ Sd29_28_xsM → unorientedCov Sd29_28_pairsG zs = false := by decide +kernel
theorem Sd29_28_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d29_28 Sd29_28_goalM s Sd29_28_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd29_28_rootChecked s hmin (by omega)
  unfold Sd29_28_RootG at hr
  rw [scr_no Sd29_28_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd29_28_cutHit_sound hcut (Sd29_28_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd29_28_SD_eq (by decide +kernel) Sd29_28_ori_ok Sd29_28_cutHitH_sound Sd29_28_checked s hs _ hf.1 (Run.perm hf.2 (Sd29_28_ori_ok h))
theorem Sd29_28_noCircuit : Lower dom_d29_28 roots_d29_28 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d29_28 goalT := by
    have h0 : isConstB dom_d29_28 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd29_28_xsM ∧ ws.Perm zs := by
    refine ⟨Sd29_28_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd29_28_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd29_28_xsM
  · subst heq; exact Sd29_28_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd29_28_pairsG (by decide +kernel) hrun'
    have hbad := Sd29_28_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d29_28 : Lower dom_d29_28 roots_d29_28 goalT 4 := Sd29_28_noCircuit

def dom_d13_12 : Nat := (5764695485306654720 * 18446744073709551616 + 5764695485306654720)
set_option maxRecDepth 100000 in
def roots_d13_12 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d13_12 : Lower dom_d13_12 roots_d13_12 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((5764607524376412160 * 18446744073709551616 + 5764607524376412160), 46, 62)] (by decide +kernel) (by decide +kernel) low_d29_28

def dom_d14_14 : Nat := (13835269164735971328 * 18446744073709551616 + 13835269164735971328)
set_option maxRecDepth 100000 in
def roots_d14_14 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d14_14 : Lower dom_d14_14 roots_d14_14 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9223512776490647552 * 18446744073709551616 + 9223512776490647552), 110, 111)] (by decide +kernel) (by decide +kernel) low_d15_15

def dom_d76_76 : Nat := (17294086455919964160 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d76_76 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd76_76_pairsG : List (Nat × Nat) := [(77, 109), (78, 94), (79, 95), (79, 111), (92, 94), (92, 124), (93, 95), (93, 125), (108, 109), (108, 124), (110, 111), (110, 126)]
set_option maxRecDepth 100000 in
def Sd76_76_r1sG : List Nat := [77, 78, 79, 79, 92, 92, 93, 93, 108, 108, 110, 110]
set_option maxRecDepth 100000 in
def Sd76_76_r2sG : List Nat := [109, 94, 95, 111, 94, 124, 95, 125, 109, 124, 111, 126]
def Sd76_76_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd76_76_pool6G : List Nat := []
def Sd76_76_xsM : List Nat := roots_d76_76.map (· &&& dom_d76_76)
def Sd76_76_goalM : Nat := goalT &&& dom_d76_76
def Sd76_76_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd76_76_dictT : Nat → List Nat
  | 0 => [(11529390970613309440 * 18446744073709551616 + 0), (13835269164735971328 * 18446744073709551616 + 0), (17293822573129236480 * 18446744073709551616 + 0), (17294086451893370880 * 18446744073709551616 + 0)]
  | _ => []
def Sd76_76_wireAt (i : Nat) : Nat := (Sd76_76_dictT (i / 64)).getD (i % 64) 0
def Sd76_76_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd76_76_stT : Nat → Nat → List (List Nat)
  | 3 => Sd76_76_stT_L3
  | _ => fun _ => []
def Sd76_76_SS (s j : Nat) : List Nat := ((Sd76_76_stT s (j / 64)).getD (j % 64) []).map Sd76_76_wireAt
def Sd76_76_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd76_76_SS s j).map (fun w => (w, projBit Sd76_76_r1sG w, projBit Sd76_76_r2sG w))
theorem Sd76_76_SD_eq (s j : Nat) :
    Sd76_76_SD s j = (Sd76_76_SS s j).map (fun w => (w, projBit Sd76_76_r1sG w, projBit Sd76_76_r2sG w)) := rfl
def Sd76_76_htAt (s i : Nat) : Nat := hk 0 (Sd76_76_SS s i)
def Sd76_76_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd76_76_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd76_76_btT : Nat → Nat → List Nat
  | 3 => Sd76_76_btT_L3
  | _ => fun _ => []
def Sd76_76_btAt (s b : Nat) : Nat := (Sd76_76_btT s (b / 64)).getD (b % 64) 0
def Sd76_76_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd76_76_htAt s) (Sd76_76_NN s) h1 4 (Sd76_76_btAt s (h1 % Sd76_76_BM s))
def Sd76_76_idx (s : Nat) (zs : List Nat) : Nat := Sd76_76_idxH s (hk 0 zs)
def Sd76_76_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd76_76_CM : Nat → Nat
  | _ => 1
def Sd76_76_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd76_76_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd76_76_cbAt (s b : Nat) : Nat := (Sd76_76_cbT s (b / 64)).getD (b % 64) 0
def Sd76_76_cpAt (s i : Nat) : Nat := (Sd76_76_cpT s (i / 64)).getD (i % 64) 0
def Sd76_76_cvAt (k : Nat) : Nat :=
  let e := (Sd76_76_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd76_76_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd76_76_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd76_76_cpAt s) (fun k => Sd76_76_checkCutByIdx s ws (Sd76_76_cvAt k)) (h1 / Sd76_76_CM s) 12
    (Sd76_76_cbAt s (h1 % Sd76_76_CM s)) (Sd76_76_cbAt s (h1 % Sd76_76_CM s + 1))
def Sd76_76_cutHit (s : Nat) (ws : List Nat) : Bool := Sd76_76_cutHitH s (hk 0 ws) ws
theorem Sd76_76_cutHitH_sound {u ys} (h : Sd76_76_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d76_76 Sd76_76_goalM u ys := by
  unfold Sd76_76_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd76_76_checkCutByIdx u ys (Sd76_76_cvAt k) = true := hk1
  unfold Sd76_76_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd76_76_cutHit_sound {u ys} (h : Sd76_76_cutHit u ys = true) : ¬ RunD dom_d76_76 Sd76_76_goalM u ys := Sd76_76_cutHitH_sound h
def Sd76_76_symsG : List (List (Nat × Nat)) := [[((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), ((4294901760 * 18446744073709551616 + 4294901760), 16)]]
theorem Sd76_76_symsG_ok : Sd76_76_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d76_76 == dom_d76_76) && (applyMoves ms Sd76_76_goalM == Sd76_76_goalM)) = true := by decide +kernel
def Sd76_76_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd76_76_xsG : List Nat := []
def Sd76_76_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd76_76_symsG cz (hk 0 cz)
def Sd76_76_oriC (zs : List Nat) : List Nat := capply dom_d76_76 Sd76_76_goalM (csel (ckeys Sd76_76_xsG Sd76_76_goalM zs) Sd76_76_netG) zs
def Sd76_76_ori (zs : List Nat) : List Nat := Sd76_76_oriP (Sd76_76_oriC zs)
theorem Sd76_76_ori_ok {u ys} (h : RunD dom_d76_76 Sd76_76_goalM u ys) : RunD dom_d76_76 Sd76_76_goalM u (Sd76_76_ori ys) :=
  pickMin_runD 0 (Sd76_76_oriC ys) (capply_runD (csel (ckeys Sd76_76_xsG Sd76_76_goalM ys) Sd76_76_netG) ys h) Sd76_76_symsG (Sd76_76_oriC ys) (hk 0 (Sd76_76_oriC ys)) Sd76_76_symsG_ok (capply_runD (csel (ckeys Sd76_76_xsG Sd76_76_goalM ys) Sd76_76_netG) ys h)
def Sd76_76_Z (s : Nat) := bar dom_d76_76 Sd76_76_goalM Sd76_76_pairsG Sd76_76_r1sG Sd76_76_r2sG Sd76_76_mpG Sd76_76_SD Sd76_76_SS Sd76_76_NN Sd76_76_htAt Sd76_76_idxH Sd76_76_ori 0 Sd76_76_pool6G Sd76_76_cutHitH s
theorem Sd76_76_z0 : ∀ i, 0 ≤ i → i < 0 → Sd76_76_Z 0 i = true := by omega
theorem Sd76_76_z1 : ∀ i, 0 ≤ i → i < 0 → Sd76_76_Z 1 i = true := by omega
theorem Sd76_76_z2 : ∀ i, 0 ≤ i → i < 0 → Sd76_76_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd76_76_z3 : ∀ i, 0 ≤ i → i < 1 → Sd76_76_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd76_76_Z 3) 1 0 = true)
theorem Sd76_76_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd76_76_NN s, Sd76_76_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd76_76_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd76_76_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd76_76_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd76_76_z3 i (Nat.zero_le i) hi
def Sd76_76_RootG (s : Nat) : Bool :=
  scr dom_d76_76 Sd76_76_goalM s Sd76_76_pool6G Sd76_76_xsM || Sd76_76_cutHit s (Sd76_76_ori Sd76_76_xsM) || found Sd76_76_SS Sd76_76_NN Sd76_76_idx s (Sd76_76_ori Sd76_76_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd76_76_rootChecked : span Sd76_76_RootG 1 3 = true := by decide +kernel
theorem Sd76_76_proper_failG : ∀ zs ∈ Sd76_76_xsM.sublists, zs ≠ Sd76_76_xsM → unorientedCov Sd76_76_pairsG zs = false := by decide +kernel
theorem Sd76_76_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d76_76 Sd76_76_goalM s Sd76_76_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd76_76_rootChecked s hmin (by omega)
  unfold Sd76_76_RootG at hr
  rw [scr_no Sd76_76_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd76_76_cutHit_sound hcut (Sd76_76_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd76_76_SD_eq (by decide +kernel) Sd76_76_ori_ok Sd76_76_cutHitH_sound Sd76_76_checked s hs _ hf.1 (Run.perm hf.2 (Sd76_76_ori_ok h))
theorem Sd76_76_noCircuit : Lower dom_d76_76 roots_d76_76 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d76_76 goalT := by
    have h0 : isConstB dom_d76_76 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd76_76_xsM ∧ ws.Perm zs := by
    refine ⟨Sd76_76_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd76_76_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd76_76_xsM
  · subst heq; exact Sd76_76_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd76_76_pairsG (by decide +kernel) hrun'
    have hbad := Sd76_76_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d76_76 : Lower dom_d76_76 roots_d76_76 goalT 4 := Sd76_76_noCircuit

def dom_d12_12 : Nat := (17294086455919964160 * 18446744073709551616 + 17294086455919964160)
set_option maxRecDepth 100000 in
def roots_d12_12 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd12_12_pairsG : List (Nat × Nat) := [(30, 62), (30, 94), (31, 63), (31, 95), (45, 109), (46, 62), (47, 63), (47, 111), (60, 62), (60, 124), (61, 63), (61, 125), (77, 109), (78, 94), (79, 95), (79, 111), (92, 94), (92, 124), (93, 95), (93, 125), (108, 109), (108, 124), (110, 111), (110, 126)]
set_option maxRecDepth 100000 in
def Sd12_12_r1sG : List Nat := [30, 30, 31, 31, 45, 46, 47, 47, 60, 60, 61, 61, 77, 78, 79, 79, 92, 92, 93, 93, 108, 108, 110, 110]
set_option maxRecDepth 100000 in
def Sd12_12_r2sG : List Nat := [62, 94, 63, 95, 109, 62, 63, 111, 62, 124, 63, 125, 109, 94, 95, 111, 94, 124, 95, 125, 109, 124, 111, 126]
def Sd12_12_mpG : Nat := 2 ^ 24 - 1
set_option maxRecDepth 100000 in
def Sd12_12_pool6G : List Nat := []
def Sd12_12_xsM : List Nat := roots_d12_12.map (· &&& dom_d12_12)
def Sd12_12_goalM : Nat := goalT &&& dom_d12_12
def Sd12_12_NN : Nat → Nat
  | 4 => 1
  | 5 => 3
  | 6 => 1
  | _ => 0
def Sd12_12_dictT : Nat → List Nat
  | 0 => [(13835269164735971328 * 18446744073709551616 + 13835269164735971328), (16141076990114439168 * 18446744073709551616 + 16141076990114439168), (17293822573129236480 * 18446744073709551616 + 17293822573129236480), (17294086451893370880 * 18446744073709551616 + 17294086451893370880), (17294086455919964160 * 18446744073709551616 + 0), 17294086455919964160, (11529390970613309440 * 18446744073709551616 + 11529390970613309440), (17294086451893370880 * 18446744073709551616 + 0), (13835058058503389184 * 18446744073709551616 + 13835058058503389184)]
  | _ => []
def Sd12_12_wireAt (i : Nat) : Nat := (Sd12_12_dictT (i / 64)).getD (i % 64) 0
def Sd12_12_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4]]
  | _ => []
def Sd12_12_stT_L5 : Nat → List (List Nat)
  | 0 => [[5, 6, 0, 2, 3], [6, 0, 2, 7, 3, 4], [6, 8, 0, 2, 3, 4]]
  | _ => []
def Sd12_12_stT_L6 : Nat → List (List Nat)
  | 0 => [[6, 0, 2, 3, 4]]
  | _ => []
def Sd12_12_stT : Nat → Nat → List (List Nat)
  | 4 => Sd12_12_stT_L4
  | 5 => Sd12_12_stT_L5
  | 6 => Sd12_12_stT_L6
  | _ => fun _ => []
def Sd12_12_SS (s j : Nat) : List Nat := ((Sd12_12_stT s (j / 64)).getD (j % 64) []).map Sd12_12_wireAt
def Sd12_12_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd12_12_SS s j).map (fun w => (w, projBit Sd12_12_r1sG w, projBit Sd12_12_r2sG w))
theorem Sd12_12_SD_eq (s j : Nat) :
    Sd12_12_SD s j = (Sd12_12_SS s j).map (fun w => (w, projBit Sd12_12_r1sG w, projBit Sd12_12_r2sG w)) := rfl
def Sd12_12_htAt (s i : Nat) : Nat := hk 0 (Sd12_12_SS s i)
def Sd12_12_BM : Nat → Nat
  | 4 => 2
  | 5 => 5
  | 6 => 2
  | _ => 1
def Sd12_12_btT_L4 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd12_12_btT_L5 : Nat → List Nat
  | 0 => [0, 2, 2, 2, 2]
  | _ => []
def Sd12_12_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd12_12_btT : Nat → Nat → List Nat
  | 4 => Sd12_12_btT_L4
  | 5 => Sd12_12_btT_L5
  | 6 => Sd12_12_btT_L6
  | _ => fun _ => []
def Sd12_12_btAt (s b : Nat) : Nat := (Sd12_12_btT s (b / 64)).getD (b % 64) 0
def Sd12_12_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd12_12_htAt s) (Sd12_12_NN s) h1 4 (Sd12_12_btAt s (h1 % Sd12_12_BM s))
def Sd12_12_idx (s : Nat) (zs : List Nat) : Nat := Sd12_12_idxH s (hk 0 zs)
def Sd12_12_hdT : Nat → List (Nat × Nat)
  | 0 => [(2, 0), (0, 0), (262401, 0), (4, 0), (3, 0), (1, 0)]
  | _ => []
def Sd12_12_CM : Nat → Nat
  | 4 => 4
  | 5 => 12
  | _ => 1
def Sd12_12_cpT_L4 : Nat → List Nat
  | 0 => [44692910833664, 36078710620160, 53812291371009, 60213154676738, 52245238448129, 70313120825347]
  | _ => []
def Sd12_12_cpT_L5 : Nat → List Nat
  | 0 => [12925886070785, 22139439218693, 3000430428163, 5194264477697, 19801880264705, 13069796900865, 14552232230916, 19646684069889, 22904280776704, 18041731547136, 10732237946881, 18554744995844, 21880165171200, 22741436530689, 5260078284801, 7543420092420, 11206422495233, 17937430413313, 23270780633091, 2371024125952, 5475032432644, 10151889731588, 11035383431168]
  | _ => []
def Sd12_12_cpT : Nat → Nat → List Nat
  | 4 => Sd12_12_cpT_L4
  | 5 => Sd12_12_cpT_L5
  | _ => fun _ => []
def Sd12_12_cbT_L4 : Nat → List Nat
  | 0 => [0, 0, 1, 4, 6]
  | _ => []
def Sd12_12_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 3, 5, 9, 10, 12, 12, 14, 15, 16, 19, 23]
  | _ => []
def Sd12_12_cbT : Nat → Nat → List Nat
  | 4 => Sd12_12_cbT_L4
  | 5 => Sd12_12_cbT_L5
  | _ => fun _ => []
def Sd12_12_cbAt (s b : Nat) : Nat := (Sd12_12_cbT s (b / 64)).getD (b % 64) 0
def Sd12_12_cpAt (s i : Nat) : Nat := (Sd12_12_cpT s (i / 64)).getD (i % 64) 0
def Sd12_12_cvAt (k : Nat) : Nat :=
  let e := (Sd12_12_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd12_12_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d13_12 roots_d13_12 5 s ws hint
  | 1 => checkCutEntry dom_d13_13 roots_d13_13 5 s ws hint
  | 2 => checkCutEntry dom_d14_14 roots_d14_14 5 s ws hint
  | 3 => checkCutEntry dom_d29_28 roots_d29_28 4 s ws hint
  | 4 => checkCutEntry dom_d76_76 roots_d76_76 4 s ws hint
  | _ => false
def Sd12_12_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd12_12_cpAt s) (fun k => Sd12_12_checkCutByIdx s ws (Sd12_12_cvAt k)) (h1 / Sd12_12_CM s) 12
    (Sd12_12_cbAt s (h1 % Sd12_12_CM s)) (Sd12_12_cbAt s (h1 % Sd12_12_CM s + 1))
def Sd12_12_cutHit (s : Nat) (ws : List Nat) : Bool := Sd12_12_cutHitH s (hk 0 ws) ws
theorem Sd12_12_cutHitH_sound {u ys} (h : Sd12_12_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d12_12 Sd12_12_goalM u ys := by
  unfold Sd12_12_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd12_12_checkCutByIdx u ys (Sd12_12_cvAt k) = true := hk1
  unfold Sd12_12_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d13_12 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d13_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d14_14 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d29_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d76_76 _ hc
  · contradiction
theorem Sd12_12_cutHit_sound {u ys} (h : Sd12_12_cutHit u ys = true) : ¬ RunD dom_d12_12 Sd12_12_goalM u ys := Sd12_12_cutHitH_sound h
def Sd12_12_symsG : List (List (Nat × Nat)) := []
theorem Sd12_12_symsG_ok : Sd12_12_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d12_12 == dom_d12_12) && (applyMoves ms Sd12_12_goalM == Sd12_12_goalM)) = true := by decide +kernel
def Sd12_12_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, 18446744069414584320, 32)]
set_option maxRecDepth 100000 in
def Sd12_12_xsG : List Nat := [(17294086451893370880 * 18446744073709551616 + 17294086451893370880), (17294086455919964160 * 18446744073709551616 + 0)]
def Sd12_12_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd12_12_symsG cz (hk 0 cz)
def Sd12_12_oriC (zs : List Nat) : List Nat := capply dom_d12_12 Sd12_12_goalM (csel (ckeys Sd12_12_xsG Sd12_12_goalM zs) Sd12_12_netG) zs
def Sd12_12_ori (zs : List Nat) : List Nat := Sd12_12_oriP (Sd12_12_oriC zs)
theorem Sd12_12_ori_ok {u ys} (h : RunD dom_d12_12 Sd12_12_goalM u ys) : RunD dom_d12_12 Sd12_12_goalM u (Sd12_12_ori ys) :=
  pickMin_runD 0 (Sd12_12_oriC ys) (capply_runD (csel (ckeys Sd12_12_xsG Sd12_12_goalM ys) Sd12_12_netG) ys h) Sd12_12_symsG (Sd12_12_oriC ys) (hk 0 (Sd12_12_oriC ys)) Sd12_12_symsG_ok (capply_runD (csel (ckeys Sd12_12_xsG Sd12_12_goalM ys) Sd12_12_netG) ys h)
def Sd12_12_Z (s : Nat) := bar dom_d12_12 Sd12_12_goalM Sd12_12_pairsG Sd12_12_r1sG Sd12_12_r2sG Sd12_12_mpG Sd12_12_SD Sd12_12_SS Sd12_12_NN Sd12_12_htAt Sd12_12_idxH Sd12_12_ori 0 Sd12_12_pool6G Sd12_12_cutHitH s
theorem Sd12_12_z0 : ∀ i, 0 ≤ i → i < 0 → Sd12_12_Z 0 i = true := by omega
theorem Sd12_12_z1 : ∀ i, 0 ≤ i → i < 0 → Sd12_12_Z 1 i = true := by omega
theorem Sd12_12_z2 : ∀ i, 0 ≤ i → i < 0 → Sd12_12_Z 2 i = true := by omega
theorem Sd12_12_z3 : ∀ i, 0 ≤ i → i < 0 → Sd12_12_Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd12_12_z4 : ∀ i, 0 ≤ i → i < 1 → Sd12_12_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd12_12_Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd12_12_z5 : ∀ i, 0 ≤ i → i < 3 → Sd12_12_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd12_12_Z 5) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd12_12_z6 : ∀ i, 0 ≤ i → i < 1 → Sd12_12_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd12_12_Z 6) 1 0 = true)
theorem Sd12_12_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd12_12_NN s, Sd12_12_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd12_12_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd12_12_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd12_12_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd12_12_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd12_12_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd12_12_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd12_12_z6 i (Nat.zero_le i) hi
def Sd12_12_RootG (s : Nat) : Bool :=
  scr dom_d12_12 Sd12_12_goalM s Sd12_12_pool6G Sd12_12_xsM || Sd12_12_cutHit s (Sd12_12_ori Sd12_12_xsM) || found Sd12_12_SS Sd12_12_NN Sd12_12_idx s (Sd12_12_ori Sd12_12_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd12_12_rootChecked : span Sd12_12_RootG 3 4 = true := by decide +kernel
theorem Sd12_12_proper_failG : ∀ zs ∈ Sd12_12_xsM.sublists, zs ≠ Sd12_12_xsM → unorientedCov Sd12_12_pairsG zs = false := by decide +kernel
theorem Sd12_12_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d12_12 Sd12_12_goalM s Sd12_12_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd12_12_rootChecked s hmin (by omega)
  unfold Sd12_12_RootG at hr
  rw [scr_no Sd12_12_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd12_12_cutHit_sound hcut (Sd12_12_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd12_12_SD_eq (by decide +kernel) Sd12_12_ori_ok Sd12_12_cutHitH_sound Sd12_12_checked s hs _ hf.1 (Run.perm hf.2 (Sd12_12_ori_ok h))
theorem Sd12_12_noCircuit : Lower dom_d12_12 roots_d12_12 goalT 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d12_12 goalT := by
    have h0 : isConstB dom_d12_12 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd12_12_xsM ∧ ws.Perm zs := by
    refine ⟨Sd12_12_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd12_12_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd12_12_xsM
  · subst heq; exact Sd12_12_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd12_12_pairsG (by decide +kernel) hrun'
    have hbad := Sd12_12_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d12_12 : Lower dom_d12_12 roots_d12_12 goalT 7 := Sd12_12_noCircuit

def dom_d10_10 : Nat := (14699973487531969536 * 18446744073709551616 + 14699973487531969536)
set_option maxRecDepth 100000 in
def roots_d10_10 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d10_10 : Lower dom_d10_10 roots_d10_10 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9799982325021313024 * 18446744073709551616 + 9799982325021313024), 110, 111)] (by decide +kernel) (by decide +kernel) low_d11_11

def dom_d42_42 : Nat := (14699973484109365248 * 18446744073709551616 + 14699973484109365248)
set_option maxRecDepth 100000 in
def roots_d42_42 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d42_42 : Lower dom_d42_42 roots_d42_42 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9799982322739576832 * 18446744073709551616 + 9799982322739576832), 110, 111)] (by decide +kernel) (by decide +kernel) low_d43_43

def dom_d25_24 : Nat := (6124895494649937920 * 18446744073709551616 + 6124895494649937920)
set_option maxRecDepth 100000 in
def roots_d25_24 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d25_24 : Lower dom_d25_24 roots_d25_24 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((5764607524376412160 * 18446744073709551616 + 5764607524376412160), 58, 62)] (by decide +kernel) (by decide +kernel) low_d29_28

def dom_d72_72 : Nat := (18374966859414961920 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d72_72 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d72_72 : Lower dom_d72_72 roots_d72_72 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((12249977906276641280 * 18446744073709551616 + 0), 108, 109)] (by decide +kernel) (by decide +kernel) low_d73_73

def dom_d44_44 : Nat := (17294086451893370880 * 18446744073709551616 + 17294086451893370880)
set_option maxRecDepth 100000 in
def roots_d44_44 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 6 0]

def Sd44_44_pairsG : List (Nat × Nat) := [(45, 109), (46, 62), (47, 63), (47, 111), (60, 62), (60, 124), (61, 63), (61, 125), (108, 109), (108, 124), (110, 111), (110, 126)]
set_option maxRecDepth 100000 in
def Sd44_44_r1sG : List Nat := [45, 46, 47, 47, 60, 60, 61, 61, 108, 108, 110, 110]
set_option maxRecDepth 100000 in
def Sd44_44_r2sG : List Nat := [109, 62, 63, 111, 62, 124, 63, 125, 109, 124, 111, 126]
def Sd44_44_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd44_44_pool6G : List Nat := []
def Sd44_44_xsM : List Nat := roots_d44_44.map (· &&& dom_d44_44)
def Sd44_44_goalM : Nat := goalT &&& dom_d44_44
def Sd44_44_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd44_44_dictT : Nat → List Nat
  | 0 => [(11529390967928913920 * 18446744073709551616 + 11529390967928913920), (13835269161514696704 * 18446744073709551616 + 13835269161514696704), (17293822569102704640 * 18446744073709551616 + 17293822569102704640), (17294086451893370880 * 18446744073709551616 + 0)]
  | _ => []
def Sd44_44_wireAt (i : Nat) : Nat := (Sd44_44_dictT (i / 64)).getD (i % 64) 0
def Sd44_44_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd44_44_stT : Nat → Nat → List (List Nat)
  | 3 => Sd44_44_stT_L3
  | _ => fun _ => []
def Sd44_44_SS (s j : Nat) : List Nat := ((Sd44_44_stT s (j / 64)).getD (j % 64) []).map Sd44_44_wireAt
def Sd44_44_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd44_44_SS s j).map (fun w => (w, projBit Sd44_44_r1sG w, projBit Sd44_44_r2sG w))
theorem Sd44_44_SD_eq (s j : Nat) :
    Sd44_44_SD s j = (Sd44_44_SS s j).map (fun w => (w, projBit Sd44_44_r1sG w, projBit Sd44_44_r2sG w)) := rfl
def Sd44_44_htAt (s i : Nat) : Nat := hk 0 (Sd44_44_SS s i)
def Sd44_44_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd44_44_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd44_44_btT : Nat → Nat → List Nat
  | 3 => Sd44_44_btT_L3
  | _ => fun _ => []
def Sd44_44_btAt (s b : Nat) : Nat := (Sd44_44_btT s (b / 64)).getD (b % 64) 0
def Sd44_44_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd44_44_htAt s) (Sd44_44_NN s) h1 4 (Sd44_44_btAt s (h1 % Sd44_44_BM s))
def Sd44_44_idx (s : Nat) (zs : List Nat) : Nat := Sd44_44_idxH s (hk 0 zs)
def Sd44_44_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd44_44_CM : Nat → Nat
  | _ => 1
def Sd44_44_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd44_44_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd44_44_cbAt (s b : Nat) : Nat := (Sd44_44_cbT s (b / 64)).getD (b % 64) 0
def Sd44_44_cpAt (s i : Nat) : Nat := (Sd44_44_cpT s (i / 64)).getD (i % 64) 0
def Sd44_44_cvAt (k : Nat) : Nat :=
  let e := (Sd44_44_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd44_44_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd44_44_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd44_44_cpAt s) (fun k => Sd44_44_checkCutByIdx s ws (Sd44_44_cvAt k)) (h1 / Sd44_44_CM s) 12
    (Sd44_44_cbAt s (h1 % Sd44_44_CM s)) (Sd44_44_cbAt s (h1 % Sd44_44_CM s + 1))
def Sd44_44_cutHit (s : Nat) (ws : List Nat) : Bool := Sd44_44_cutHitH s (hk 0 ws) ws
theorem Sd44_44_cutHitH_sound {u ys} (h : Sd44_44_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d44_44 Sd44_44_goalM u ys := by
  unfold Sd44_44_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd44_44_checkCutByIdx u ys (Sd44_44_cvAt k) = true := hk1
  unfold Sd44_44_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd44_44_cutHit_sound {u ys} (h : Sd44_44_cutHit u ys = true) : ¬ RunD dom_d44_44 Sd44_44_goalM u ys := Sd44_44_cutHitH_sound h
def Sd44_44_symsG : List (List (Nat × Nat)) := [[((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), (18446462603027742720, 48)]]
theorem Sd44_44_symsG_ok : Sd44_44_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d44_44 == dom_d44_44) && (applyMoves ms Sd44_44_goalM == Sd44_44_goalM)) = true := by decide +kernel
def Sd44_44_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd44_44_xsG : List Nat := []
def Sd44_44_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd44_44_symsG cz (hk 0 cz)
def Sd44_44_oriC (zs : List Nat) : List Nat := capply dom_d44_44 Sd44_44_goalM (csel (ckeys Sd44_44_xsG Sd44_44_goalM zs) Sd44_44_netG) zs
def Sd44_44_ori (zs : List Nat) : List Nat := Sd44_44_oriP (Sd44_44_oriC zs)
theorem Sd44_44_ori_ok {u ys} (h : RunD dom_d44_44 Sd44_44_goalM u ys) : RunD dom_d44_44 Sd44_44_goalM u (Sd44_44_ori ys) :=
  pickMin_runD 0 (Sd44_44_oriC ys) (capply_runD (csel (ckeys Sd44_44_xsG Sd44_44_goalM ys) Sd44_44_netG) ys h) Sd44_44_symsG (Sd44_44_oriC ys) (hk 0 (Sd44_44_oriC ys)) Sd44_44_symsG_ok (capply_runD (csel (ckeys Sd44_44_xsG Sd44_44_goalM ys) Sd44_44_netG) ys h)
def Sd44_44_Z (s : Nat) := bar dom_d44_44 Sd44_44_goalM Sd44_44_pairsG Sd44_44_r1sG Sd44_44_r2sG Sd44_44_mpG Sd44_44_SD Sd44_44_SS Sd44_44_NN Sd44_44_htAt Sd44_44_idxH Sd44_44_ori 0 Sd44_44_pool6G Sd44_44_cutHitH s
theorem Sd44_44_z0 : ∀ i, 0 ≤ i → i < 0 → Sd44_44_Z 0 i = true := by omega
theorem Sd44_44_z1 : ∀ i, 0 ≤ i → i < 0 → Sd44_44_Z 1 i = true := by omega
theorem Sd44_44_z2 : ∀ i, 0 ≤ i → i < 0 → Sd44_44_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd44_44_z3 : ∀ i, 0 ≤ i → i < 1 → Sd44_44_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd44_44_Z 3) 1 0 = true)
theorem Sd44_44_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd44_44_NN s, Sd44_44_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd44_44_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd44_44_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd44_44_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd44_44_z3 i (Nat.zero_le i) hi
def Sd44_44_RootG (s : Nat) : Bool :=
  scr dom_d44_44 Sd44_44_goalM s Sd44_44_pool6G Sd44_44_xsM || Sd44_44_cutHit s (Sd44_44_ori Sd44_44_xsM) || found Sd44_44_SS Sd44_44_NN Sd44_44_idx s (Sd44_44_ori Sd44_44_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd44_44_rootChecked : span Sd44_44_RootG 1 3 = true := by decide +kernel
theorem Sd44_44_proper_failG : ∀ zs ∈ Sd44_44_xsM.sublists, zs ≠ Sd44_44_xsM → unorientedCov Sd44_44_pairsG zs = false := by decide +kernel
theorem Sd44_44_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d44_44 Sd44_44_goalM s Sd44_44_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd44_44_rootChecked s hmin (by omega)
  unfold Sd44_44_RootG at hr
  rw [scr_no Sd44_44_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd44_44_cutHit_sound hcut (Sd44_44_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd44_44_SD_eq (by decide +kernel) Sd44_44_ori_ok Sd44_44_cutHitH_sound Sd44_44_checked s hs _ hf.1 (Run.perm hf.2 (Sd44_44_ori_ok h))
theorem Sd44_44_noCircuit : Lower dom_d44_44 roots_d44_44 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d44_44 goalT := by
    have h0 : isConstB dom_d44_44 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd44_44_xsM ∧ ws.Perm zs := by
    refine ⟨Sd44_44_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd44_44_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd44_44_xsM
  · subst heq; exact Sd44_44_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd44_44_pairsG (by decide +kernel) hrun'
    have hbad := Sd44_44_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d44_44 : Lower dom_d44_44 roots_d44_44 goalT 4 := Sd44_44_noCircuit

def dom_d8_8 : Nat := (18374966859414961920 * 18446744073709551616 + 18374966859414961920)
set_option maxRecDepth 100000 in
def roots_d8_8 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd8_8_pairsG : List (Nat × Nat) := [(26, 90), (27, 91), (30, 62), (30, 94), (31, 63), (31, 95), (45, 109), (46, 62), (47, 63), (47, 111), (56, 120), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (60, 62), (60, 124), (61, 63), (61, 125), (74, 90), (75, 91), (77, 109), (78, 94), (79, 95), (79, 111), (88, 90), (88, 120), (89, 91), (89, 121), (92, 94), (92, 124), (93, 95), (93, 125), (104, 120), (105, 109), (105, 121), (106, 122), (107, 111), (107, 123), (108, 109), (108, 124), (110, 111), (110, 126)]
set_option maxRecDepth 100000 in
def Sd8_8_r1sG : List Nat := [26, 27, 30, 30, 31, 31, 45, 46, 47, 47, 56, 57, 58, 58, 59, 59, 60, 60, 61, 61, 74, 75, 77, 78, 79, 79, 88, 88, 89, 89, 92, 92, 93, 93, 104, 105, 105, 106, 107, 107, 108, 108, 110, 110]
set_option maxRecDepth 100000 in
def Sd8_8_r2sG : List Nat := [90, 91, 62, 94, 63, 95, 109, 62, 63, 111, 120, 121, 62, 122, 63, 123, 62, 124, 63, 125, 90, 91, 109, 94, 95, 111, 90, 120, 91, 121, 94, 124, 95, 125, 120, 109, 121, 122, 111, 123, 109, 124, 111, 126]
def Sd8_8_mpG : Nat := 2 ^ 44 - 1
set_option maxRecDepth 100000 in
def Sd8_8_pool6G : List Nat := []
def Sd8_8_xsM : List Nat := roots_d8_8.map (· &&& dom_d8_8)
def Sd8_8_goalM : Nat := goalT &&& dom_d8_8
def Sd8_8_NN : Nat → Nat
  | 3 => 1
  | 4 => 8
  | 5 => 20
  | 6 => 50
  | 7 => 14
  | 8 => 1
  | _ => 0
def Sd8_8_dictT : Nat → List Nat
  | 0 => [(12249977906276641280 * 18446744073709551616 + 12249977906276641280), (17294086451893370880 * 18446744073709551616 + 17294086451893370880), (18374686483949813760 * 18446744073709551616 + 0), (18374966858559258624 * 18446744073709551616 + 14699749187159851008), (14699749187159851008 * 18446744073709551616 + 14699749187159851008), (17294086455919964160 * 18446744073709551616 + 17294086455919964160), (18374966855136706560 * 18446744073709551616 + 14699749183737298944), (18374966855136706560 * 18446744073709551616 + 18374966855136706560), (17294086455919964160 * 18446744073709551616 + 13835058058503389184), (18374686479671623680 * 18446744073709551616 + 0), (18374966859414961920 * 18446744073709551616 + 0), (18374966855136706560 * 18446744073709551616 + 0), (14699749187159851008 * 18446744073709551616 + 0), (18374686483949813760 * 18446744073709551616 + 18374686483949813760), (18374686479671623680 * 18446744073709551616 + 18374686479671623680), (14699973487531969536 * 18446744073709551616 + 14699973487531969536), (12249977903424471040 * 18446744073709551616 + 0), (12249977906276641280 * 18446744073709551616 + 0), (263882790727680 * 18446744073709551616 + 17294086455919964160), (3422604288 * 18446744073709551616 + 14699973487531969536), (11529390967928913920 * 18446744073709551616 + 11529390967928913920), (18374966859414961920 * 18446744073709551616 + 14699749187159851008), 18374966859414961920, (3674993371882992384 * 18446744073709551616 + 18374966859414961920), (3675217672255110912 * 18446744073709551616 + 3675217672255110912), (14699973487531969536 * 18446744073709551616 + 0), (280375465148160 * 18446744073709551616 + 280375465148160), (280379743338240 * 18446744073709551616 + 280379743338240), (14699749183737298944 * 18446744073709551616 + 14699749183737298944), (280375465148160 * 18446744073709551616 + 18374966859414961920), (17293822569102704640 * 18446744073709551616 + 17293822569102704640), (12249977903424471040 * 18446744073709551616 + 12249977903424471040), (4278255360 * 18446744073709551616 + 4278255360), (3674993371882992384 * 18446744073709551616 + 3674993371882992384), (4278255360 * 18446744073709551616 + 18374966859414961920), (17294086451893370880 * 18446744073709551616 + 0), (13835058058503389184 * 18446744073709551616 + 13835058058503389184), (1080880407521591040 * 18446744073709551616 + 1080880407521591040)]
  | _ => []
def Sd8_8_wireAt (i : Nat) : Nat := (Sd8_8_dictT (i / 64)).getD (i % 64) 0
def Sd8_8_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd8_8_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 4, 5, 2, 6], [0, 5, 2, 7, 3], [0, 4, 8, 2, 7], [0, 4, 1, 9, 10], [0, 4, 1, 2, 11], [0, 12, 5, 13, 6], [0, 1, 13, 3, 10], [0, 5, 14, 3, 10]]
  | _ => []
def Sd8_8_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 15, 5, 14, 2, 11], [0, 4, 5, 13, 6, 10], [16, 15, 1, 13, 11, 10], [0, 15, 1, 14, 2, 10], [17, 15, 1, 13, 11, 10], [0, 15, 1, 2, 13, 11], [0, 4, 5, 14, 11, 10], [18, 0, 15, 13, 7, 10], [0, 4, 1, 14, 10], [0, 15, 1, 9, 13, 10], [0, 4, 5, 2, 11, 7], [19, 0, 5, 13, 7, 10], [20, 15, 1, 13, 11, 10], [0, 4, 1, 13, 11, 10], [0, 4, 5, 9, 7, 10], [0, 5, 13, 7, 3, 10], [0, 4, 5, 2, 7, 21], [0, 12, 5, 13, 7, 21], [0, 4, 1, 2, 7, 10], [0, 4, 8, 13, 7, 10]]
  | _ => []
def Sd8_8_stT_L6 : Nat → List (List Nat)
  | 0 => [[22, 0, 15, 1, 13, 7, 10], [0, 4, 5, 14, 7, 10], [23, 0, 15, 5, 13, 7, 10], [0, 15, 1, 2, 13, 7, 10], [24, 0, 15, 5, 13, 7, 10], [0, 15, 5, 2, 13, 11, 7], [22, 0, 15, 1, 13, 7], [22, 0, 4, 5, 13, 7, 10], [17, 25, 15, 5, 13, 7, 10], [20, 15, 1, 13, 7, 10], [0, 15, 5, 14, 2, 7, 10], [22, 26, 0, 15, 5, 7], [0, 4, 5, 2, 7, 10], [27, 0, 15, 5, 13, 7, 10], [22, 0, 4, 5, 13, 7], [0, 28, 4, 5, 13, 7, 10], [29, 0, 15, 5, 13, 7, 10], [0, 12, 15, 5, 13, 7, 10], [0, 4, 25, 5, 13, 7, 10], [17, 15, 1, 13, 7, 10], [0, 15, 30, 1, 13, 7, 10], [22, 31, 15, 5, 13, 7, 10], [0, 15, 5, 9, 13, 7, 10], [32, 26, 0, 15, 5, 10], [0, 15, 1, 14, 13, 10], [33, 17, 5, 13, 7, 10], [32, 0, 4, 5, 13, 10], [22, 31, 15, 5, 13, 7], [0, 4, 15, 5, 2, 7, 10], [0, 4, 5, 13, 7, 10, 21], [26, 33, 0, 5, 7, 10], [16, 15, 5, 13, 11, 7, 10], [34, 0, 15, 5, 13, 7, 10], [0, 15, 35, 1, 13, 7, 10], [0, 36, 15, 5, 13, 7, 10], [17, 15, 5, 13, 11, 7, 10], [22, 17, 15, 5, 13, 7], [0, 15, 1, 13, 11, 10], [22, 32, 0, 15, 5, 13], [0, 15, 5, 14, 13, 11, 10], [0, 15, 30, 5, 13, 7, 10], [24, 0, 4, 5, 13, 7, 10], [24, 0, 5, 13, 7, 10], [37, 0, 15, 13, 7, 10], [0, 4, 5, 13, 11, 7, 10], [22, 33, 0, 5, 13, 7], [26, 0, 15, 1, 7, 10], [0, 4, 1, 13, 7, 10], [32, 17, 15, 5, 13, 10], [0, 12, 4, 5, 13, 7, 10]]
  | _ => []
def Sd8_8_stT_L7 : Nat → List (List Nat)
  | 0 => [[31, 15, 5, 13, 7, 10], [33, 0, 5, 13, 7, 10], [26, 0, 15, 5, 7, 10], [0, 15, 5, 14, 13, 7, 10], [22, 0, 15, 5, 13, 7], [17, 15, 5, 13, 7, 10], [22, 0, 15, 5, 13, 7, 10], [0, 4, 5, 13, 7, 10], [0, 4, 15, 5, 13, 7, 10], [0, 15, 5, 2, 13, 7, 10], [0, 15, 1, 13, 7, 10], [0, 25, 15, 5, 13, 7, 10], [0, 15, 5, 13, 11, 7, 10], [32, 0, 15, 5, 13, 10]]
  | _ => []
def Sd8_8_stT_L8 : Nat → List (List Nat)
  | 0 => [[0, 15, 5, 13, 7, 10]]
  | _ => []
def Sd8_8_stT : Nat → Nat → List (List Nat)
  | 3 => Sd8_8_stT_L3
  | 4 => Sd8_8_stT_L4
  | 5 => Sd8_8_stT_L5
  | 6 => Sd8_8_stT_L6
  | 7 => Sd8_8_stT_L7
  | 8 => Sd8_8_stT_L8
  | _ => fun _ => []
def Sd8_8_SS (s j : Nat) : List Nat := ((Sd8_8_stT s (j / 64)).getD (j % 64) []).map Sd8_8_wireAt
def Sd8_8_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd8_8_SS s j).map (fun w => (w, projBit Sd8_8_r1sG w, projBit Sd8_8_r2sG w))
theorem Sd8_8_SD_eq (s j : Nat) :
    Sd8_8_SD s j = (Sd8_8_SS s j).map (fun w => (w, projBit Sd8_8_r1sG w, projBit Sd8_8_r2sG w)) := rfl
def Sd8_8_htAt (s i : Nat) : Nat := hk 0 (Sd8_8_SS s i)
def Sd8_8_BM : Nat → Nat
  | 3 => 2
  | 4 => 13
  | 5 => 31
  | 6 => 76
  | 7 => 22
  | 8 => 2
  | _ => 1
def Sd8_8_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd8_8_btT_L4 : Nat → List Nat
  | 0 => [0, 0, 0, 1, 1, 1, 1, 2, 4, 5, 6, 7, 8]
  | _ => []
def Sd8_8_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 1, 1, 2, 2, 3, 3, 3, 3, 4, 5, 8, 8, 8, 8, 9, 10, 11, 11, 11, 12, 14, 15, 16, 18, 19, 19, 19, 19, 19]
  | _ => []
def Sd8_8_btT_L6 : Nat → List Nat
  | 0 => [0, 0, 2, 2, 3, 3, 5, 6, 6, 6, 7, 8, 9, 10, 10, 11, 12, 12, 14, 15, 17, 17, 17, 18, 19, 20, 20, 21, 21, 21, 22, 22, 22, 23, 25, 26, 26, 27, 28, 28, 28, 29, 30, 30, 31, 31, 33, 34, 35, 35, 36, 37, 37, 38, 39, 39, 39, 39, 39, 43, 44, 44, 45, 45]
  | 1 => [46, 46, 47, 47, 47, 49, 49, 49, 49, 49, 49, 49]
  | _ => []
def Sd8_8_btT_L7 : Nat → List Nat
  | 0 => [0, 0, 2, 2, 5, 5, 5, 6, 6, 6, 7, 8, 9, 9, 9, 9, 11, 11, 11, 12, 12, 13]
  | _ => []
def Sd8_8_btT_L8 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd8_8_btT : Nat → Nat → List Nat
  | 3 => Sd8_8_btT_L3
  | 4 => Sd8_8_btT_L4
  | 5 => Sd8_8_btT_L5
  | 6 => Sd8_8_btT_L6
  | 7 => Sd8_8_btT_L7
  | 8 => Sd8_8_btT_L8
  | _ => fun _ => []
def Sd8_8_btAt (s b : Nat) : Nat := (Sd8_8_btT s (b / 64)).getD (b % 64) 0
def Sd8_8_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd8_8_htAt s) (Sd8_8_NN s) h1 4 (Sd8_8_btAt s (h1 % Sd8_8_BM s))
def Sd8_8_idx (s : Nat) (zs : List Nat) : Nat := Sd8_8_idxH s (hk 0 zs)
def Sd8_8_hdT : Nat → List (Nat × Nat)
  | 0 => [(803074, 0), (859816067840, 0), (4, 0), (6, 0), (540932, 0), (1342980610, 0), (3, 0), (2, 0), (786691, 0), (823132674, 0), (786689, 0), (1, 0), (803072, 0), (524544, 0), (1107821056, 0), (1048834, 0), (5, 0), (839664128, 0), (0, 0), (7, 0), (262403, 0), (1107837441, 0), (822608384, 0), (540929, 0), (819457, 0), (839401985, 0), (839385600, 0), (1097984, 0), (1124876800, 0), (786690, 0), (1081601, 0), (1048833, 0), (73985, 0), (57601, 0), (41217, 0), (1097985, 0), (73984, 0), (1048832, 0), (8448, 0), (1065217, 0), (819456, 0), (1081600, 0), (41216, 0), (24833, 0), (57600, 0)]
  | _ => []
def Sd8_8_CM : Nat → Nat
  | 3 => 1
  | 4 => 13
  | 5 => 60
  | 6 => 139
  | 7 => 18
  | _ => 1
def Sd8_8_cpT_L3 : Nat → List Nat
  | 0 => [202125757186048]
  | _ => []
def Sd8_8_cpT_L4 : Nat → List Nat
  | 0 => [10902976790537, 8431561998344, 1900044025859, 5468213018626, 18868625080322, 2547865550851, 6084198006791, 21299632209922, 2076874768388, 3580567355396, 20095939379211, 1080526635009, 3839404933126, 14655432753162, 19793034543104, 2760530395141, 10219321098244, 10770882625536, 4911499444225, 1474091548674, 11643040169987, 13970792710150, 6286464647170, 9401069404164]
  | _ => []
def Sd8_8_cpT_L5 : Nat → List Nat
  | 0 => [199671152642, 2290179244035, 2328492572676, 3240570388482, 459143905282, 4230441533447, 548976001026, 2528056573963, 2576179593223, 4421736923138, 99243786246, 2794525622278, 163666526210, 2237971103751, 3636286193666, 4593479254032, 319558057987, 418054078468, 4277407318018, 570649346064, 608980893696, 662548447236, 1969497767942, 2252471664654, 2794595221525, 4177306255385, 311791910927, 2427488174080, 4279118921734, 609742356482, 3097251872786, 3456139198482, 4232543797250, 2917635522566, 4677628264450, 3748510040070, 4427244306432, 156193718276, 2874843987994, 3781729976322, 252713959438, 4191425527814, 3704888098842, 4471680991244, 1916736372747, 3418231078918, 377375883276, 2074332561417, 2155408654342, 3158018228237, 3604212482048, 3915401396228, 4203770019857, 52093059084, 237300744194, 2112617119766, 3826954993668, 885177843729, 1545469952020, 3720220966926, 1685657223189, 4092689252356, 696452775940, 2095457107989]
  | 1 => [2676452294680, 3833412780034, 1235120226322, 2278592151564, 137805168651, 3715277193234, 4155035287570, 915642187778, 2527933693967, 2572303990786, 1712519774224, 1216563642370, 2880986218502, 3021670187016, 2717829431321, 283171487751, 2980550213636, 3496449671176, 3194676314118, 21038235651, 121496535053, 1961946447890, 2228536606731, 1426068996115, 2140783640583, 3569182048284, 4168495136770, 4315318648854, 3049342238724, 3661233651716, 4167089455110, 4467568279560, 2183312900098, 2432449445894, 1168242900998, 2055037386770, 2710374055942, 3498377805850, 2022712803341, 2289302962199, 3179803967515, 310135816197, 2201549996039, 3063282466818, 4595999899651, 1329105797126, 2486196961288, 2713852116994, 4227855810566, 648518828045, 1790365990916, 2496639336464, 3589601296388, 4501679112194, 2552989351959]
  | _ => []
def Sd8_8_cpT_L6 : Nat → List Nat
  | 0 => [1343658852383, 43136319517, 282880573446, 1565841293314, 1978861617158, 303133949988, 473363906566, 265035513866, 647129202700, 1206105866242, 1390479015943, 1521974575144, 1867788255238, 1897447358474, 1133382074392, 1203967229960, 198875217936, 1672579121154, 1687573430285, 145356357663, 613287329794, 45275807750, 334361001991, 403926679558, 1402752860167, 926406803469, 1501758750722, 400148594725, 1990026330118, 1453705920522, 1560526258199, 707463413783, 1149886857218, 632966479878, 1907094716428, 993204305930, 672724877319, 1406565941287, 10278928399, 814410498058, 1553419730946, 547484663814, 589018562583, 1372577267714, 727869685798, 1319621885983, 887235608583, 1777425055755, 1156066377764, 1318628491293, 1617838931983, 1457660100610, 1576712929286, 873113452567, 234742153246, 1903658991652, 247733420035, 1576152596519, 43773394946, 695272210434, 1031315390470, 23667408902, 90122747917, 569010094118]
  | 1 => [1824049659910, 566269050913, 853305327629, 1425875533826, 1455073263631, 140247433218, 269606125586, 26214465554, 29183246343, 132574740511, 1313969143819, 1910804447250, 1676292784132, 1884905472013, 177167138849, 583815397382, 759786569743, 936079065129, 1575427440683, 1883494285335, 755236601883, 1500930506752, 36129800194, 913296588802, 1798024921100, 18568249350, 1586491686922, 145972592656, 1169945002026, 749009371154, 840319434792, 1612210241540, 1612399116294, 1439752847383, 198336118786, 1238891692034, 1726045880333, 387773759494, 979251232791, 1883534000131, 168231895042, 1025924268039, 1709854556191, 795419738114, 800457424919, 1059967336464, 1295053422598, 1582358003744, 230833979404, 533677998112, 961985249286, 1293463781394, 1531060748319, 264290762786, 330634821655, 440575328258, 1267564806157, 596177715239, 1743711109164, 1771733647400, 233075376134, 997687099392, 1304675418119, 2008484085804]
  | 2 => [295896285191, 295955922957, 2017502756898, 563384418315, 772102225926, 1065632333834, 1253324619817, 131668705298, 504341266443, 572427796490, 9714335750, 679807615007, 805723701254, 1781260615686, 574013571080, 924131983366, 1108705214477, 740317659144, 963756818444, 1568635617321, 1584851517484, 317141418019, 1531532804114, 838056869921, 1253519654941, 139634737152, 1770413096966, 1811916783618, 1882363133958, 1995356962828, 361533931532, 1964286672902, 670658723847, 1350142197773, 1847215259691, 1023748079622, 300469190658, 1629946839042, 1711120056356, 536528355358, 138561912832, 184383045634, 1289379577858, 914986369026, 1836497371148, 536467996678, 1340199206935, 1922048786438, 1912502812716, 1512069988354, 426622255106, 819076792327, 1552260464676, 484441456656, 1222499631134, 1349217288205, 1378016296972, 1425231577090, 219122302982, 805465817120, 1157225578498, 151290511366, 775239434253, 1415126908928]
  | 3 => [1539611164714, 1982532222983, 949725626376, 406407413772, 1051679260695, 1364248887334, 1012606173197, 1433873612818, 1008760782861, 1782282584095, 250849919007, 558474723351, 1464313249833, 19045679110, 120165826566, 900176674829, 1289078046751, 1507464839204, 271444738050, 1219156705292, 279740153858, 1559199481866, 96082460687, 185680134146, 627008536586, 1535837732880, 468974239755, 809090416640, 1868410060806, 1942837002277, 1579794300930, 35922903046, 307087278082, 487316914182, 503392043032, 536677646349, 655537668123, 1404432023581, 207362195458, 266945167395, 387704750086, 842192977930, 1048171905060, 157898768397, 266129702943, 83564757003, 1708897533958, 674670575618, 1107301761042, 1515711758338, 1661955014691, 1574479265802, 358474711046, 846883323922, 929460518952, 1796643160077, 1253118246914, 1626113179654, 1871310356510, 1586251956240, 669454303243, 1111491674116, 1963166662663, 602971570186]
  | 4 => [1616074178562, 329573793798, 57850069022, 137483845664, 901188616221, 1770041311234, 272665477122, 868600643590, 1123057664012, 390893338631, 1119212273676, 489961095186, 1156318101511, 819300335647, 1138974720008, 1877759033350, 398410842125, 709225218054, 1545246408727, 589097730079, 613055463447]
  | _ => []
def Sd8_8_cpT_L7 : Nat → List Nat
  | 0 => [11394360279042, 13671523614738, 14353104502802, 22805086215, 6539821645842, 3452866723846, 6386858917906, 8359113719826, 7918746730507, 10915537027083, 6648876040199, 10223543779346, 11730182078475, 11889219862530, 13126355451922, 2082883043346, 3941789859858, 14342206980107, 1489556865030, 12829262479378, 14225723490310, 493393412114, 7587320692754, 4531596427275, 5260635144203, 7617015644178, 10535033372679, 9872439115783, 4345977700363, 7359441207307, 4110111670283, 5978755694603, 9585862705170, 11848175976459, 15509960589318]
  | _ => []
def Sd8_8_cpT : Nat → Nat → List Nat
  | 3 => Sd8_8_cpT_L3
  | 4 => Sd8_8_cpT_L4
  | 5 => Sd8_8_cpT_L5
  | 6 => Sd8_8_cpT_L6
  | 7 => Sd8_8_cpT_L7
  | _ => fun _ => []
def Sd8_8_cbT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd8_8_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 2, 5, 8, 10, 11, 13, 15, 16, 18, 19, 22, 24]
  | _ => []
def Sd8_8_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 4, 5, 6, 10, 12, 15, 15, 16, 19, 26, 28, 29, 32, 33, 35, 35, 37, 40, 42, 44, 46, 52, 52, 53, 57, 58, 58, 60, 62, 66, 68, 71, 74, 75, 78, 78, 78, 79, 81, 82, 83, 83, 87, 87, 92, 94, 96, 98, 99, 99, 102, 105, 105, 109, 112, 113, 116, 118, 119]
  | _ => []
def Sd8_8_cbT_L6 : Nat → List Nat
  | 0 => [0, 1, 5, 7, 14, 16, 19, 21, 21, 25, 27, 29, 31, 33, 34, 35, 36, 38, 38, 41, 44, 45, 46, 48, 50, 51, 53, 54, 56, 57, 58, 61, 65, 69, 71, 71, 76, 78, 84, 86, 87, 89, 91, 93, 93, 97, 98, 99, 101, 101, 104, 104, 107, 111, 112, 117, 121, 124, 127, 128, 131, 134, 134, 135]
  | 1 => [136, 138, 142, 145, 149, 151, 153, 156, 158, 160, 160, 163, 164, 166, 166, 167, 168, 170, 171, 173, 176, 177, 177, 177, 177, 178, 181, 186, 189, 194, 195, 198, 200, 202, 203, 205, 206, 210, 212, 214, 217, 218, 222, 223, 228, 230, 234, 235, 237, 237, 239, 243, 243, 244, 246, 248, 251, 252, 253, 255, 255, 256, 257, 258]
  | 2 => [261, 262, 264, 265, 267, 267, 269, 272, 274, 275, 277, 277]
  | _ => []
def Sd8_8_cbT_L7 : Nat → List Nat
  | 0 => [0, 3, 5, 5, 7, 8, 10, 15, 17, 18, 21, 22, 23, 27, 28, 30, 31, 33, 35]
  | _ => []
def Sd8_8_cbT : Nat → Nat → List Nat
  | 3 => Sd8_8_cbT_L3
  | 4 => Sd8_8_cbT_L4
  | 5 => Sd8_8_cbT_L5
  | 6 => Sd8_8_cbT_L6
  | 7 => Sd8_8_cbT_L7
  | _ => fun _ => []
def Sd8_8_cbAt (s b : Nat) : Nat := (Sd8_8_cbT s (b / 64)).getD (b % 64) 0
def Sd8_8_cpAt (s i : Nat) : Nat := (Sd8_8_cpT s (i / 64)).getD (i % 64) 0
def Sd8_8_cvAt (k : Nat) : Nat :=
  let e := (Sd8_8_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd8_8_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d9_9 roots_d9_9 7 s ws hint
  | 1 => checkCutEntry dom_d12_12 roots_d12_12 7 s ws hint
  | 2 => checkCutEntry dom_d10_10 roots_d10_10 6 s ws hint
  | 3 => checkCutEntry dom_d42_42 roots_d42_42 5 s ws hint
  | 4 => checkCutEntry dom_d25_24 roots_d25_24 5 s ws hint
  | 5 => checkCutEntry dom_d72_72 roots_d72_72 5 s ws hint
  | 6 => checkCutEntry dom_d44_44 roots_d44_44 4 s ws hint
  | 7 => checkCutEntry dom_d41_41 roots_d41_41 5 s ws hint
  | _ => false
def Sd8_8_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd8_8_cpAt s) (fun k => Sd8_8_checkCutByIdx s ws (Sd8_8_cvAt k)) (h1 / Sd8_8_CM s) 12
    (Sd8_8_cbAt s (h1 % Sd8_8_CM s)) (Sd8_8_cbAt s (h1 % Sd8_8_CM s + 1))
def Sd8_8_cutHit (s : Nat) (ws : List Nat) : Bool := Sd8_8_cutHitH s (hk 0 ws) ws
theorem Sd8_8_cutHitH_sound {u ys} (h : Sd8_8_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d8_8 Sd8_8_goalM u ys := by
  unfold Sd8_8_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd8_8_checkCutByIdx u ys (Sd8_8_cvAt k) = true := hk1
  unfold Sd8_8_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d9_9 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d12_12 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d10_10 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d42_42 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d25_24 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d72_72 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d44_44 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d41_41 _ hc
  · contradiction
theorem Sd8_8_cutHit_sound {u ys} (h : Sd8_8_cutHit u ys = true) : ¬ RunD dom_d8_8 Sd8_8_goalM u ys := Sd8_8_cutHitH_sound h
def Sd8_8_symsG : List (List (Nat × Nat)) := []
theorem Sd8_8_symsG_ok : Sd8_8_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d8_8 == dom_d8_8) && (applyMoves ms Sd8_8_goalM == Sd8_8_goalM)) = true := by decide +kernel
def Sd8_8_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd8_8_xsG : List Nat := []
def Sd8_8_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd8_8_symsG cz (hk 0 cz)
def Sd8_8_oriC (zs : List Nat) : List Nat := capply dom_d8_8 Sd8_8_goalM (csel (ckeys Sd8_8_xsG Sd8_8_goalM zs) Sd8_8_netG) zs
def Sd8_8_ori (zs : List Nat) : List Nat := Sd8_8_oriP (Sd8_8_oriC zs)
theorem Sd8_8_ori_ok {u ys} (h : RunD dom_d8_8 Sd8_8_goalM u ys) : RunD dom_d8_8 Sd8_8_goalM u (Sd8_8_ori ys) :=
  pickMin_runD 0 (Sd8_8_oriC ys) (capply_runD (csel (ckeys Sd8_8_xsG Sd8_8_goalM ys) Sd8_8_netG) ys h) Sd8_8_symsG (Sd8_8_oriC ys) (hk 0 (Sd8_8_oriC ys)) Sd8_8_symsG_ok (capply_runD (csel (ckeys Sd8_8_xsG Sd8_8_goalM ys) Sd8_8_netG) ys h)
def Sd8_8_Z (s : Nat) := bar dom_d8_8 Sd8_8_goalM Sd8_8_pairsG Sd8_8_r1sG Sd8_8_r2sG Sd8_8_mpG Sd8_8_SD Sd8_8_SS Sd8_8_NN Sd8_8_htAt Sd8_8_idxH Sd8_8_ori 0 Sd8_8_pool6G Sd8_8_cutHitH s
theorem Sd8_8_z0 : ∀ i, 0 ≤ i → i < 0 → Sd8_8_Z 0 i = true := by omega
theorem Sd8_8_z1 : ∀ i, 0 ≤ i → i < 0 → Sd8_8_Z 1 i = true := by omega
theorem Sd8_8_z2 : ∀ i, 0 ≤ i → i < 0 → Sd8_8_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd8_8_z3 : ∀ i, 0 ≤ i → i < 1 → Sd8_8_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd8_8_Z 3) 1 0 = true)
theorem Sd8_8_z4_0 : span (Sd8_8_Z 4) 4 0 = true := by decide +kernel
theorem Sd8_8_z4_1 : span (Sd8_8_Z 4) 4 4 = true := by decide +kernel
theorem Sd8_8_z4 : ∀ i, 0 ≤ i → i < 8 → Sd8_8_Z 4 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd8_8_z4_0 i (by omega) (by omega) else span_ok Sd8_8_z4_1 i (by omega) (by omega))
theorem Sd8_8_z5_0 : span (Sd8_8_Z 5) 4 0 = true := by decide +kernel
theorem Sd8_8_z5_1 : span (Sd8_8_Z 5) 4 4 = true := by decide +kernel
theorem Sd8_8_z5_2 : span (Sd8_8_Z 5) 4 8 = true := by decide +kernel
theorem Sd8_8_z5_3 : span (Sd8_8_Z 5) 4 12 = true := by decide +kernel
theorem Sd8_8_z5_4 : span (Sd8_8_Z 5) 4 16 = true := by decide +kernel
theorem Sd8_8_z5 : ∀ i, 0 ≤ i → i < 20 → Sd8_8_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 8 then (if h1 : i < 4 then span_ok Sd8_8_z5_0 i (by omega) (by omega) else span_ok Sd8_8_z5_1 i (by omega) (by omega)) else (if h1 : i < 12 then span_ok Sd8_8_z5_2 i (by omega) (by omega) else (if h2 : i < 16 then span_ok Sd8_8_z5_3 i (by omega) (by omega) else span_ok Sd8_8_z5_4 i (by omega) (by omega))))
theorem Sd8_8_z6_0 : span (Sd8_8_Z 6) 4 0 = true := by decide +kernel
theorem Sd8_8_z6_1 : span (Sd8_8_Z 6) 4 4 = true := by decide +kernel
theorem Sd8_8_z6_2 : span (Sd8_8_Z 6) 4 8 = true := by decide +kernel
theorem Sd8_8_z6_3 : span (Sd8_8_Z 6) 4 12 = true := by decide +kernel
theorem Sd8_8_z6_4 : span (Sd8_8_Z 6) 4 16 = true := by decide +kernel
theorem Sd8_8_z6_5 : span (Sd8_8_Z 6) 4 20 = true := by decide +kernel
theorem Sd8_8_z6_6 : span (Sd8_8_Z 6) 4 24 = true := by decide +kernel
theorem Sd8_8_z6_7 : span (Sd8_8_Z 6) 4 28 = true := by decide +kernel
theorem Sd8_8_z6_8 : span (Sd8_8_Z 6) 4 32 = true := by decide +kernel
theorem Sd8_8_z6_9 : span (Sd8_8_Z 6) 4 36 = true := by decide +kernel
theorem Sd8_8_z6_10 : span (Sd8_8_Z 6) 4 40 = true := by decide +kernel
theorem Sd8_8_z6_11 : span (Sd8_8_Z 6) 4 44 = true := by decide +kernel
theorem Sd8_8_z6_12 : span (Sd8_8_Z 6) 2 48 = true := by decide +kernel
theorem Sd8_8_z6 : ∀ i, 0 ≤ i → i < 50 → Sd8_8_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 24 then (if h1 : i < 12 then (if h2 : i < 4 then span_ok Sd8_8_z6_0 i (by omega) (by omega) else (if h3 : i < 8 then span_ok Sd8_8_z6_1 i (by omega) (by omega) else span_ok Sd8_8_z6_2 i (by omega) (by omega))) else (if h2 : i < 16 then span_ok Sd8_8_z6_3 i (by omega) (by omega) else (if h3 : i < 20 then span_ok Sd8_8_z6_4 i (by omega) (by omega) else span_ok Sd8_8_z6_5 i (by omega) (by omega)))) else (if h1 : i < 36 then (if h2 : i < 28 then span_ok Sd8_8_z6_6 i (by omega) (by omega) else (if h3 : i < 32 then span_ok Sd8_8_z6_7 i (by omega) (by omega) else span_ok Sd8_8_z6_8 i (by omega) (by omega))) else (if h2 : i < 44 then (if h3 : i < 40 then span_ok Sd8_8_z6_9 i (by omega) (by omega) else span_ok Sd8_8_z6_10 i (by omega) (by omega)) else (if h3 : i < 48 then span_ok Sd8_8_z6_11 i (by omega) (by omega) else span_ok Sd8_8_z6_12 i (by omega) (by omega)))))
theorem Sd8_8_z7_0 : span (Sd8_8_Z 7) 4 0 = true := by decide +kernel
theorem Sd8_8_z7_1 : span (Sd8_8_Z 7) 4 4 = true := by decide +kernel
theorem Sd8_8_z7_2 : span (Sd8_8_Z 7) 4 8 = true := by decide +kernel
theorem Sd8_8_z7_3 : span (Sd8_8_Z 7) 2 12 = true := by decide +kernel
theorem Sd8_8_z7 : ∀ i, 0 ≤ i → i < 14 → Sd8_8_Z 7 i = true := fun i _ hi =>
  (if h0 : i < 8 then (if h1 : i < 4 then span_ok Sd8_8_z7_0 i (by omega) (by omega) else span_ok Sd8_8_z7_1 i (by omega) (by omega)) else (if h1 : i < 12 then span_ok Sd8_8_z7_2 i (by omega) (by omega) else span_ok Sd8_8_z7_3 i (by omega) (by omega)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd8_8_z8 : ∀ i, 0 ≤ i → i < 1 → Sd8_8_Z 8 i = true :=
  span_ok (by decide +kernel : span (Sd8_8_Z 8) 1 0 = true)
theorem Sd8_8_checked (s : Nat) (hs : s ≤ 8) : ∀ i < Sd8_8_NN s, Sd8_8_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd8_8_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_8_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_8_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_8_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_8_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_8_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_8_z6 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_8_z7 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_8_z8 i (Nat.zero_le i) hi
def Sd8_8_RootG (s : Nat) : Bool :=
  scr dom_d8_8 Sd8_8_goalM s Sd8_8_pool6G Sd8_8_xsM || Sd8_8_cutHit s (Sd8_8_ori Sd8_8_xsM) || found Sd8_8_SS Sd8_8_NN Sd8_8_idx s (Sd8_8_ori Sd8_8_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd8_8_rootChecked : span Sd8_8_RootG 4 5 = true := by decide +kernel
theorem Sd8_8_proper_failG : ∀ zs ∈ Sd8_8_xsM.sublists, zs ≠ Sd8_8_xsM → unorientedCov Sd8_8_pairsG zs = false := by decide +kernel
theorem Sd8_8_noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_d8_8 Sd8_8_goalM s Sd8_8_xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok Sd8_8_rootChecked s hmin (by omega)
  unfold Sd8_8_RootG at hr
  rw [scr_no Sd8_8_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd8_8_cutHit_sound hcut (Sd8_8_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd8_8_SD_eq (by decide +kernel) Sd8_8_ori_ok Sd8_8_cutHitH_sound Sd8_8_checked s hs _ hf.1 (Run.perm hf.2 (Sd8_8_ori_ok h))
theorem Sd8_8_noCircuit : Lower dom_d8_8 roots_d8_8 goalT 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d8_8 goalT := by
    have h0 : isConstB dom_d8_8 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd8_8_xsM ∧ ws.Perm zs := by
    refine ⟨Sd8_8_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd8_8_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd8_8_xsM
  · subst heq; exact Sd8_8_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd8_8_pairsG (by decide +kernel) hrun'
    have hbad := Sd8_8_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d8_8 : Lower dom_d8_8 roots_d8_8 goalT 9 := Sd8_8_noCircuit

def dom_127 : Nat := (18446744073709551615 * 18446744073709551616 + 18446744073709551615)
set_option maxRecDepth 100000 in
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_127 : Lower dom_127 roots_127 goalT 10 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((18374966859414961920 * 18446744073709551616 + 18374966859414961920), 54, 62)] (by decide +kernel) (by decide +kernel) low_d8_8

def pt7 (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val
theorem roots_127_bits : ∀ r : Fin 128, roots_127.map (·.testBit r.val) = List.ofFn (pt7 r.val) := by decide +kernel
theorem dom_127_lt : ∀ r : Fin 128, dom_127.testBit r.val = true := by decide +kernel
theorem lower_to_circuitN (f : (Fin 7 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 128, T.testBit r.val = f (pt7 r.val))
    (hncT : ¬ IsConst dom_127 T)
    (hlow : Lower dom_127 roots_127 T lb) :
    ∀ t : ℕ, HasCircuitSize 7 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_127, Avail mask256 roots_127 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_127 hfan 0 roots_127 roots_127 rfl hsup0
  set out := (execN C.gates roots_127).getD C.output 0
  have hout : out &&& dom_127 = T &&& dom_127 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 128
    · rw [dom_127_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots_127 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_127_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots_127).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_127)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt7 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : dom_127.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have hrw : dom_127 < 2 ^ 128 := by decide
        exact lt_of_lt_of_le hrw (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_127).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_127 &&& mask256 = dom_127 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_127 = T &&& dom_127 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63, hout]
  have hnc_m : ¬ IsConst dom_127 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws63 : ∀ w ∈ ws, Avail dom_127 roots_127 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_127 roots_127 0 roots_127 from rfl) hws63
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

theorem hTN : ∀ r : Fin 128, goalT.testBit r.val = fn (pt7 r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 fn t → 10 ≤ t :=
  lower_to_circuitN fn goalT 10 hTN (by unfold IsConst; decide +kernel) low_127

def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_100697__k10_aux

theorem PEqualNP.Outside.V_meta_100697__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (339787164347696648577986978386538397696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (339787164347696648577986978386538397696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_100697__k10_aux.upper, PEqualNP.Outside.V_meta_100697__k10_aux.lower⟩
