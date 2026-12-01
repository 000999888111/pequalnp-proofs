import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_103837__k10_aux

def tabT : ℕ := 0xffeeffc0f0c0f0c0 * 2 ^ 64 + 0xffaa000000000000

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

theorem noCircuit_gen {dom goal cap : Nat} {roots : List Nat} {pairs : List (Nat × Nat)}
    (hd : dom &&& mask256 = dom) (h0 : isConstB dom goal = false)
    (hnd : (roots.map (· &&& dom)).Nodup)
    (hp : pairs.all (fun p => dom.testBit p.1 && dom.testBit p.2 && !(goal &&& dom).testBit p.1 &&
      (goal &&& dom).testBit p.2) = true)
    (hproper : ∀ zs ∈ (roots.map (· &&& dom)).sublists, zs ≠ roots.map (· &&& dom) →
      unorientedCov pairs zs = false)
    (hfull : ∀ s, s ≤ cap → RunD dom (goal &&& dom) s (roots.map (· &&& dom)) → False) :
    Lower dom roots goal (cap + 1) := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom goal := by
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd', hws_sub, hrun⟩ := reach_to_run hd hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist (roots.map (· &&& dom)) ∧ ws.Perm zs := by
    refine ⟨(roots.map (· &&& dom)).filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd' (List.Nodup.filter _ hnd)).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = roots.map (· &&& dom)
  · subst heq; exact hfull s (by omega) hrun'
  · have hcov := unorientedCov_ok hd pairs hp hrun'
    have hbad := hproper zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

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

def dom_d39_34 : Nat := (289360691284934656 * 18446744073709551616 + 289360691284934656)
set_option maxRecDepth 100000 in
def roots_d39_34 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def Sd39_34_pairsG : List (Nat × Nat) := [(42, 58), (42, 106), (50, 58), (50, 114), (98, 106), (98, 114)]
set_option maxRecDepth 100000 in
def Sd39_34_r1sG : List Nat := [42, 42, 50, 50, 98, 98]
set_option maxRecDepth 100000 in
def Sd39_34_r2sG : List Nat := [58, 106, 58, 114, 106, 114]
def Sd39_34_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd39_34_pool6G : List Nat := []
def Sd39_34_xsM : List Nat := roots_d39_34.map (· &&& dom_d39_34)
def Sd39_34_goalM : Nat := goalT &&& dom_d39_34
def Sd39_34_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd39_34_dictT : Nat → List Nat
  | 0 => [(288234774198222848 * 18446744073709551616 + 288234774198222848), (289356276058554368 * 18446744073709551616 + 289356276058554368), (289360691284934656 * 18446744073709551616 + 0)]
  | _ => []
def Sd39_34_wireAt (i : Nat) : Nat := (Sd39_34_dictT (i / 64)).getD (i % 64) 0
def Sd39_34_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd39_34_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd39_34_stT : Nat → Nat → List (List Nat)
  | 2 => Sd39_34_stT_L2
  | 3 => Sd39_34_stT_L3
  | _ => fun _ => []
def Sd39_34_SS (s j : Nat) : List Nat := ((Sd39_34_stT s (j / 64)).getD (j % 64) []).map Sd39_34_wireAt
def Sd39_34_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd39_34_SS s j).map (fun w => (w, projBit Sd39_34_r1sG w, projBit Sd39_34_r2sG w))
theorem Sd39_34_SD_eq (s j : Nat) :
    Sd39_34_SD s j = (Sd39_34_SS s j).map (fun w => (w, projBit Sd39_34_r1sG w, projBit Sd39_34_r2sG w)) := rfl
def Sd39_34_htAt (s i : Nat) : Nat := hk 0 (Sd39_34_SS s i)
def Sd39_34_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd39_34_btT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd39_34_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd39_34_btT : Nat → Nat → List Nat
  | 2 => Sd39_34_btT_L2
  | 3 => Sd39_34_btT_L3
  | _ => fun _ => []
def Sd39_34_btAt (s b : Nat) : Nat := (Sd39_34_btT s (b / 64)).getD (b % 64) 0
def Sd39_34_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd39_34_htAt s) (Sd39_34_NN s) h1 4 (Sd39_34_btAt s (h1 % Sd39_34_BM s))
def Sd39_34_idx (s : Nat) (zs : List Nat) : Nat := Sd39_34_idxH s (hk 0 zs)
def Sd39_34_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd39_34_CM : Nat → Nat
  | _ => 1
def Sd39_34_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd39_34_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd39_34_cbAt (s b : Nat) : Nat := (Sd39_34_cbT s (b / 64)).getD (b % 64) 0
def Sd39_34_cpAt (s i : Nat) : Nat := (Sd39_34_cpT s (i / 64)).getD (i % 64) 0
def Sd39_34_cvAt (k : Nat) : Nat :=
  let e := (Sd39_34_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd39_34_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd39_34_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd39_34_cpAt s) (fun k => Sd39_34_checkCutByIdx s ws (Sd39_34_cvAt k)) (h1 / Sd39_34_CM s) 12
    (Sd39_34_cbAt s (h1 % Sd39_34_CM s)) (Sd39_34_cbAt s (h1 % Sd39_34_CM s + 1))
def Sd39_34_cutHit (s : Nat) (ws : List Nat) : Bool := Sd39_34_cutHitH s (hk 0 ws) ws
theorem Sd39_34_cutHitH_sound {u ys} (h : Sd39_34_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d39_34 Sd39_34_goalM u ys := by
  unfold Sd39_34_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd39_34_checkCutByIdx u ys (Sd39_34_cvAt k) = true := hk1
  unfold Sd39_34_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd39_34_cutHit_sound {u ys} (h : Sd39_34_cutHit u ys = true) : ¬ RunD dom_d39_34 Sd39_34_goalM u ys := Sd39_34_cutHitH_sound h
def Sd39_34_symsG : List (List (Nat × Nat)) := []
theorem Sd39_34_symsG_ok : Sd39_34_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d39_34 == dom_d39_34) && (applyMoves ms Sd39_34_goalM == Sd39_34_goalM)) = true := by decide +kernel
def Sd39_34_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (280375465148160 * 18446744073709551616 + 280375465148160), 8), (1, 2, 18446462603027742720, 48), (0, 1, (280375465148160 * 18446744073709551616 + 280375465148160), 8)]
set_option maxRecDepth 100000 in
def Sd39_34_xsG : List Nat := [(288234774198222848 * 18446744073709551616 + 288234774198222848), (289356276058554368 * 18446744073709551616 + 289356276058554368), (289360691284934656 * 18446744073709551616 + 0)]
def Sd39_34_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd39_34_symsG cz (hk 0 cz)
def Sd39_34_oriC (zs : List Nat) : List Nat := capply dom_d39_34 Sd39_34_goalM (csel (ckeys Sd39_34_xsG Sd39_34_goalM zs) Sd39_34_netG) zs
def Sd39_34_ori (zs : List Nat) : List Nat := Sd39_34_oriP (Sd39_34_oriC zs)
theorem Sd39_34_ori_ok {u ys} (h : RunD dom_d39_34 Sd39_34_goalM u ys) : RunD dom_d39_34 Sd39_34_goalM u (Sd39_34_ori ys) :=
  pickMin_runD 0 (Sd39_34_oriC ys) (capply_runD (csel (ckeys Sd39_34_xsG Sd39_34_goalM ys) Sd39_34_netG) ys h) Sd39_34_symsG (Sd39_34_oriC ys) (hk 0 (Sd39_34_oriC ys)) Sd39_34_symsG_ok (capply_runD (csel (ckeys Sd39_34_xsG Sd39_34_goalM ys) Sd39_34_netG) ys h)
def Sd39_34_Z (s : Nat) := bar dom_d39_34 Sd39_34_goalM Sd39_34_pairsG Sd39_34_r1sG Sd39_34_r2sG Sd39_34_mpG Sd39_34_SD Sd39_34_SS Sd39_34_NN Sd39_34_htAt Sd39_34_idxH Sd39_34_ori 0 Sd39_34_pool6G Sd39_34_cutHitH s
theorem Sd39_34_z0 : ∀ i, 0 ≤ i → i < 0 → Sd39_34_Z 0 i = true := by omega
theorem Sd39_34_z1 : ∀ i, 0 ≤ i → i < 0 → Sd39_34_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd39_34_z2 : ∀ i, 0 ≤ i → i < 1 → Sd39_34_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd39_34_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd39_34_z3 : ∀ i, 0 ≤ i → i < 1 → Sd39_34_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd39_34_Z 3) 1 0 = true)
theorem Sd39_34_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd39_34_NN s, Sd39_34_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd39_34_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd39_34_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd39_34_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd39_34_z3 i (Nat.zero_le i) hi
def Sd39_34_RootG (s : Nat) : Bool :=
  scr dom_d39_34 Sd39_34_goalM s Sd39_34_pool6G Sd39_34_xsM || Sd39_34_cutHit s (Sd39_34_ori Sd39_34_xsM) || found Sd39_34_SS Sd39_34_NN Sd39_34_idx s (Sd39_34_ori Sd39_34_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd39_34_rootChecked : span Sd39_34_RootG 2 2 = true := by decide +kernel
theorem Sd39_34_proper_failG : ∀ zs ∈ Sd39_34_xsM.sublists, zs ≠ Sd39_34_xsM → unorientedCov Sd39_34_pairsG zs = false := by decide +kernel
theorem Sd39_34_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d39_34 Sd39_34_goalM s Sd39_34_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd39_34_rootChecked s hmin (by omega)
  unfold Sd39_34_RootG at hr
  rw [scr_no Sd39_34_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd39_34_cutHit_sound hcut (Sd39_34_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd39_34_SD_eq (by decide +kernel) Sd39_34_ori_ok Sd39_34_cutHitH_sound Sd39_34_checked s hs _ hf.1 (Run.perm hf.2 (Sd39_34_ori_ok h))
theorem Sd39_34_noCircuit : Lower dom_d39_34 roots_d39_34 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd39_34_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd39_34_proper_failG Sd39_34_noRunFull
theorem low_d39_34 : Lower dom_d39_34 roots_d39_34 goalT 4 := Sd39_34_noCircuit

def dom_d7_2 : Nat := (289360691352306692 * 18446744073709551616 + 289360691352306692)
set_option maxRecDepth 100000 in
def roots_d7_2 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_2 : Lower dom_d7_2 roots_d7_2 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((289360691284934656 * 18446744073709551616 + 289360691284934656), 26, 58)] (by decide +kernel) (by decide +kernel) low_d39_34

def dom_d19_18 : Nat := (4919056694140731392 * 18446744073709551616 + 4919056694140731392)
set_option maxRecDepth 100000 in
def roots_d19_18 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd19_18_pairsG : List (Nat × Nat) := [(22, 86), (26, 58), (30, 62), (30, 94), (50, 58), (50, 114), (54, 62), (54, 118), (82, 86), (82, 114), (90, 94), (90, 122)]
set_option maxRecDepth 100000 in
def Sd19_18_r1sG : List Nat := [22, 26, 30, 30, 50, 50, 54, 54, 82, 82, 90, 90]
set_option maxRecDepth 100000 in
def Sd19_18_r2sG : List Nat := [86, 58, 62, 94, 58, 114, 62, 118, 86, 114, 94, 122]
def Sd19_18_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd19_18_pool6G : List Nat := []
def Sd19_18_xsM : List Nat := roots_d19_18.map (· &&& dom_d19_18)
def Sd19_18_goalM : Nat := goalT &&& dom_d19_18
def Sd19_18_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd19_18_dictT : Nat → List Nat
  | 0 => [(4629700418014806016 * 18446744073709551616 + 4629700418014806016), (4899916395719950336 * 18446744073709551616 + 4899916395719950336), (4919056692995424256 * 18446744073709551616 + 4919056692995424256), (4919056694140731392 * 18446744073709551616 + 0)]
  | _ => []
def Sd19_18_wireAt (i : Nat) : Nat := (Sd19_18_dictT (i / 64)).getD (i % 64) 0
def Sd19_18_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd19_18_stT : Nat → Nat → List (List Nat)
  | 3 => Sd19_18_stT_L3
  | _ => fun _ => []
def Sd19_18_SS (s j : Nat) : List Nat := ((Sd19_18_stT s (j / 64)).getD (j % 64) []).map Sd19_18_wireAt
def Sd19_18_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd19_18_SS s j).map (fun w => (w, projBit Sd19_18_r1sG w, projBit Sd19_18_r2sG w))
theorem Sd19_18_SD_eq (s j : Nat) :
    Sd19_18_SD s j = (Sd19_18_SS s j).map (fun w => (w, projBit Sd19_18_r1sG w, projBit Sd19_18_r2sG w)) := rfl
def Sd19_18_htAt (s i : Nat) : Nat := hk 0 (Sd19_18_SS s i)
def Sd19_18_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd19_18_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd19_18_btT : Nat → Nat → List Nat
  | 3 => Sd19_18_btT_L3
  | _ => fun _ => []
def Sd19_18_btAt (s b : Nat) : Nat := (Sd19_18_btT s (b / 64)).getD (b % 64) 0
def Sd19_18_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd19_18_htAt s) (Sd19_18_NN s) h1 4 (Sd19_18_btAt s (h1 % Sd19_18_BM s))
def Sd19_18_idx (s : Nat) (zs : List Nat) : Nat := Sd19_18_idxH s (hk 0 zs)
def Sd19_18_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd19_18_CM : Nat → Nat
  | _ => 1
def Sd19_18_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd19_18_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd19_18_cbAt (s b : Nat) : Nat := (Sd19_18_cbT s (b / 64)).getD (b % 64) 0
def Sd19_18_cpAt (s i : Nat) : Nat := (Sd19_18_cpT s (i / 64)).getD (i % 64) 0
def Sd19_18_cvAt (k : Nat) : Nat :=
  let e := (Sd19_18_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd19_18_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd19_18_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd19_18_cpAt s) (fun k => Sd19_18_checkCutByIdx s ws (Sd19_18_cvAt k)) (h1 / Sd19_18_CM s) 12
    (Sd19_18_cbAt s (h1 % Sd19_18_CM s)) (Sd19_18_cbAt s (h1 % Sd19_18_CM s + 1))
def Sd19_18_cutHit (s : Nat) (ws : List Nat) : Bool := Sd19_18_cutHitH s (hk 0 ws) ws
theorem Sd19_18_cutHitH_sound {u ys} (h : Sd19_18_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d19_18 Sd19_18_goalM u ys := by
  unfold Sd19_18_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd19_18_checkCutByIdx u ys (Sd19_18_cvAt k) = true := hk1
  unfold Sd19_18_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd19_18_cutHit_sound {u ys} (h : Sd19_18_cutHit u ys = true) : ¬ RunD dom_d19_18 Sd19_18_goalM u ys := Sd19_18_cutHitH_sound h
def Sd19_18_symsG : List (List (Nat × Nat)) := [[((67555025218437360 * 18446744073709551616 + 67555025218437360), 4), (18446744069414584320, 32)]]
theorem Sd19_18_symsG_ok : Sd19_18_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d19_18 == dom_d19_18) && (applyMoves ms Sd19_18_goalM == Sd19_18_goalM)) = true := by decide +kernel
def Sd19_18_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd19_18_xsG : List Nat := []
def Sd19_18_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd19_18_symsG cz (hk 0 cz)
def Sd19_18_oriC (zs : List Nat) : List Nat := capply dom_d19_18 Sd19_18_goalM (csel (ckeys Sd19_18_xsG Sd19_18_goalM zs) Sd19_18_netG) zs
def Sd19_18_ori (zs : List Nat) : List Nat := Sd19_18_oriP (Sd19_18_oriC zs)
theorem Sd19_18_ori_ok {u ys} (h : RunD dom_d19_18 Sd19_18_goalM u ys) : RunD dom_d19_18 Sd19_18_goalM u (Sd19_18_ori ys) :=
  pickMin_runD 0 (Sd19_18_oriC ys) (capply_runD (csel (ckeys Sd19_18_xsG Sd19_18_goalM ys) Sd19_18_netG) ys h) Sd19_18_symsG (Sd19_18_oriC ys) (hk 0 (Sd19_18_oriC ys)) Sd19_18_symsG_ok (capply_runD (csel (ckeys Sd19_18_xsG Sd19_18_goalM ys) Sd19_18_netG) ys h)
def Sd19_18_Z (s : Nat) := bar dom_d19_18 Sd19_18_goalM Sd19_18_pairsG Sd19_18_r1sG Sd19_18_r2sG Sd19_18_mpG Sd19_18_SD Sd19_18_SS Sd19_18_NN Sd19_18_htAt Sd19_18_idxH Sd19_18_ori 0 Sd19_18_pool6G Sd19_18_cutHitH s
theorem Sd19_18_z0 : ∀ i, 0 ≤ i → i < 0 → Sd19_18_Z 0 i = true := by omega
theorem Sd19_18_z1 : ∀ i, 0 ≤ i → i < 0 → Sd19_18_Z 1 i = true := by omega
theorem Sd19_18_z2 : ∀ i, 0 ≤ i → i < 0 → Sd19_18_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd19_18_z3 : ∀ i, 0 ≤ i → i < 1 → Sd19_18_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd19_18_Z 3) 1 0 = true)
theorem Sd19_18_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd19_18_NN s, Sd19_18_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd19_18_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd19_18_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd19_18_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd19_18_z3 i (Nat.zero_le i) hi
def Sd19_18_RootG (s : Nat) : Bool :=
  scr dom_d19_18 Sd19_18_goalM s Sd19_18_pool6G Sd19_18_xsM || Sd19_18_cutHit s (Sd19_18_ori Sd19_18_xsM) || found Sd19_18_SS Sd19_18_NN Sd19_18_idx s (Sd19_18_ori Sd19_18_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd19_18_rootChecked : span Sd19_18_RootG 1 3 = true := by decide +kernel
theorem Sd19_18_proper_failG : ∀ zs ∈ Sd19_18_xsM.sublists, zs ≠ Sd19_18_xsM → unorientedCov Sd19_18_pairsG zs = false := by decide +kernel
theorem Sd19_18_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d19_18 Sd19_18_goalM s Sd19_18_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd19_18_rootChecked s hmin (by omega)
  unfold Sd19_18_RootG at hr
  rw [scr_no Sd19_18_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd19_18_cutHit_sound hcut (Sd19_18_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd19_18_SD_eq (by decide +kernel) Sd19_18_ori_ok Sd19_18_cutHitH_sound Sd19_18_checked s hs _ hf.1 (Run.perm hf.2 (Sd19_18_ori_ok h))
theorem Sd19_18_noCircuit : Lower dom_d19_18 roots_d19_18 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd19_18_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd19_18_proper_failG Sd19_18_noRunFull
theorem low_d19_18 : Lower dom_d19_18 roots_d19_18 goalT 4 := Sd19_18_noCircuit

def dom_d35_34 : Nat := (4919131751843889152 * 18446744073709551616 + 4919131751843889152)
set_option maxRecDepth 100000 in
def roots_d35_34 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d35_34 : Lower dom_d35_34 roots_d35_34 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4629771060558954496 * 18446744073709551616 + 4629771060558954496), 98, 102)] (by decide +kernel) (by decide +kernel) low_d39_34

def dom_d11_10 : Nat := (4899991162510656512 * 18446744073709551616 + 4899991162510656512)
set_option maxRecDepth 100000 in
def roots_d11_10 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d11_10 : List (Nat × Nat) := [((280375465148160 * 18446744073709551616 + 280375465148160), 8)]
theorem lowT_d11_10 : Lower dom_d19_18 roots_d19_18 (applyMoves isoMv_d11_10 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d19_18
theorem low_d11_10 : Lower dom_d11_10 roots_d11_10 goalT 4 :=
  lower_iso isoMv_d11_10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d11_10

def dom_d3_2 : Nat := (4919131752989213764 * 18446744073709551616 + 4919131752989213764)
set_option maxRecDepth 100000 in
def roots_d3_2 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd3_2_pairsG : List (Nat × Nat) := [(6, 70), (14, 78), (22, 86), (26, 58), (30, 62), (30, 94), (38, 102), (42, 58), (42, 106), (46, 62), (46, 110), (50, 58), (50, 114), (54, 62), (54, 118), (66, 70), (74, 78), (74, 106), (82, 86), (82, 114), (90, 94), (90, 122), (98, 102), (98, 106), (98, 114)]
set_option maxRecDepth 100000 in
def Sd3_2_r1sG : List Nat := [6, 14, 22, 26, 30, 30, 38, 42, 42, 46, 46, 50, 50, 54, 54, 66, 74, 74, 82, 82, 90, 90, 98, 98, 98]
set_option maxRecDepth 100000 in
def Sd3_2_r2sG : List Nat := [70, 78, 86, 58, 62, 94, 102, 58, 106, 62, 110, 58, 114, 62, 118, 70, 78, 106, 86, 114, 94, 122, 102, 106, 114]
def Sd3_2_mpG : Nat := 2 ^ 25 - 1
set_option maxRecDepth 100000 in
def Sd3_2_pool6G : List Nat := []
def Sd3_2_xsM : List Nat := roots_d3_2.map (· &&& dom_d3_2)
def Sd3_2_goalM : Nat := goalT &&& dom_d3_2
def Sd3_2_NN : Nat → Nat
  | 4 => 1
  | 5 => 5
  | 6 => 1
  | _ => 0
def Sd3_2_dictT : Nat → List Nat
  | 0 => [(4629771061636907072 * 18446744073709551616 + 4919131752989213764), (4899991162510656512 * 18446744073709551616 + 4899991162510656512), (4919056694140731392 * 18446744073709551616 + 4919056694140731392), (4919131751843889152 * 18446744073709551616 + 4919131751843889152), (4919131752989213764 * 18446744073709551616 + 0), (4629771061636907072 * 18446744073709551616 + 4629771061636907072), (4899991162510656512 * 18446744073709551616 + 0), (19140590478557252 * 18446744073709551616 + 19140590478557252), (4899916395719950336 * 18446744073709551616 + 4899916395719950336), 4919131752989213764]
  | _ => []
def Sd3_2_wireAt (i : Nat) : Nat := (Sd3_2_dictT (i / 64)).getD (i % 64) 0
def Sd3_2_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4]]
  | _ => []
def Sd3_2_stT_L5 : Nat → List (List Nat)
  | 0 => [[5, 6, 1, 2, 3, 4], [7, 5, 2, 3, 4], [5, 8, 1, 2, 3, 4], [9, 5, 1, 2, 3, 4], [9, 5, 1, 2, 3]]
  | _ => []
def Sd3_2_stT_L6 : Nat → List (List Nat)
  | 0 => [[5, 1, 2, 3, 4]]
  | _ => []
def Sd3_2_stT : Nat → Nat → List (List Nat)
  | 4 => Sd3_2_stT_L4
  | 5 => Sd3_2_stT_L5
  | 6 => Sd3_2_stT_L6
  | _ => fun _ => []
def Sd3_2_SS (s j : Nat) : List Nat := ((Sd3_2_stT s (j / 64)).getD (j % 64) []).map Sd3_2_wireAt
def Sd3_2_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd3_2_SS s j).map (fun w => (w, projBit Sd3_2_r1sG w, projBit Sd3_2_r2sG w))
theorem Sd3_2_SD_eq (s j : Nat) :
    Sd3_2_SD s j = (Sd3_2_SS s j).map (fun w => (w, projBit Sd3_2_r1sG w, projBit Sd3_2_r2sG w)) := rfl
def Sd3_2_htAt (s i : Nat) : Nat := hk 0 (Sd3_2_SS s i)
def Sd3_2_BM : Nat → Nat
  | 4 => 2
  | 5 => 8
  | 6 => 2
  | _ => 1
def Sd3_2_btT_L4 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd3_2_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 2, 2, 2, 2, 4, 5]
  | _ => []
def Sd3_2_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd3_2_btT : Nat → Nat → List Nat
  | 4 => Sd3_2_btT_L4
  | 5 => Sd3_2_btT_L5
  | 6 => Sd3_2_btT_L6
  | _ => fun _ => []
def Sd3_2_btAt (s b : Nat) : Nat := (Sd3_2_btT s (b / 64)).getD (b % 64) 0
def Sd3_2_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd3_2_htAt s) (Sd3_2_NN s) h1 4 (Sd3_2_btAt s (h1 % Sd3_2_BM s))
def Sd3_2_idx (s : Nat) (zs : List Nat) : Nat := Sd3_2_idxH s (hk 0 zs)
def Sd3_2_hdT : Nat → List (Nat × Nat)
  | 0 => [(3, 0), (0, 0), (1, 0), (2, 0)]
  | _ => []
def Sd3_2_CM : Nat → Nat
  | 4 => 3
  | 5 => 11
  | _ => 1
def Sd3_2_cpT_L4 : Nat → List Nat
  | 0 => [65971324452866, 20526061125632, 8172472172544, 13529026002945]
  | _ => []
def Sd3_2_cpT_L5 : Nat → List Nat
  | 0 => [4270098612226, 18520440373250, 2191734931459, 8047045836803, 22367121113089, 4255024807939, 5252995678209, 17963437654017, 7113983852545, 19891771998209, 3689734340609, 8237621051393, 5377721368579, 11274514006018, 19804727148546, 7962193625091, 8417068318723, 9448541192193, 10527640584193, 14549780856833]
  | _ => []
def Sd3_2_cpT : Nat → Nat → List Nat
  | 4 => Sd3_2_cpT_L4
  | 5 => Sd3_2_cpT_L5
  | _ => fun _ => []
def Sd3_2_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 2, 4]
  | _ => []
def Sd3_2_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 5, 5, 8, 9, 10, 12, 15, 15, 20, 20]
  | _ => []
def Sd3_2_cbT : Nat → Nat → List Nat
  | 4 => Sd3_2_cbT_L4
  | 5 => Sd3_2_cbT_L5
  | _ => fun _ => []
def Sd3_2_cbAt (s b : Nat) : Nat := (Sd3_2_cbT s (b / 64)).getD (b % 64) 0
def Sd3_2_cpAt (s i : Nat) : Nat := (Sd3_2_cpT s (i / 64)).getD (i % 64) 0
def Sd3_2_cvAt (k : Nat) : Nat :=
  let e := (Sd3_2_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd3_2_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d7_2 roots_d7_2 5 s ws hint
  | 1 => checkCutEntry dom_d19_18 roots_d19_18 4 s ws hint
  | 2 => checkCutEntry dom_d35_34 roots_d35_34 5 s ws hint
  | 3 => checkCutEntry dom_d11_10 roots_d11_10 4 s ws hint
  | _ => false
def Sd3_2_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd3_2_cpAt s) (fun k => Sd3_2_checkCutByIdx s ws (Sd3_2_cvAt k)) (h1 / Sd3_2_CM s) 12
    (Sd3_2_cbAt s (h1 % Sd3_2_CM s)) (Sd3_2_cbAt s (h1 % Sd3_2_CM s + 1))
def Sd3_2_cutHit (s : Nat) (ws : List Nat) : Bool := Sd3_2_cutHitH s (hk 0 ws) ws
theorem Sd3_2_cutHitH_sound {u ys} (h : Sd3_2_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d3_2 Sd3_2_goalM u ys := by
  unfold Sd3_2_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd3_2_checkCutByIdx u ys (Sd3_2_cvAt k) = true := hk1
  unfold Sd3_2_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_18 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d35_34 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_10 _ hc
  · contradiction
theorem Sd3_2_cutHit_sound {u ys} (h : Sd3_2_cutHit u ys = true) : ¬ RunD dom_d3_2 Sd3_2_goalM u ys := Sd3_2_cutHitH_sound h
def Sd3_2_symsG : List (List (Nat × Nat)) := []
theorem Sd3_2_symsG_ok : Sd3_2_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d3_2 == dom_d3_2) && (applyMoves ms Sd3_2_goalM == Sd3_2_goalM)) = true := by decide +kernel
def Sd3_2_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (280375465148160 * 18446744073709551616 + 280375465148160), 8)]
set_option maxRecDepth 100000 in
def Sd3_2_xsG : List Nat := [(4899991162510656512 * 18446744073709551616 + 4899991162510656512), (4919056694140731392 * 18446744073709551616 + 4919056694140731392)]
def Sd3_2_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd3_2_symsG cz (hk 0 cz)
def Sd3_2_oriC (zs : List Nat) : List Nat := capply dom_d3_2 Sd3_2_goalM (csel (ckeys Sd3_2_xsG Sd3_2_goalM zs) Sd3_2_netG) zs
def Sd3_2_ori (zs : List Nat) : List Nat := Sd3_2_oriP (Sd3_2_oriC zs)
theorem Sd3_2_ori_ok {u ys} (h : RunD dom_d3_2 Sd3_2_goalM u ys) : RunD dom_d3_2 Sd3_2_goalM u (Sd3_2_ori ys) :=
  pickMin_runD 0 (Sd3_2_oriC ys) (capply_runD (csel (ckeys Sd3_2_xsG Sd3_2_goalM ys) Sd3_2_netG) ys h) Sd3_2_symsG (Sd3_2_oriC ys) (hk 0 (Sd3_2_oriC ys)) Sd3_2_symsG_ok (capply_runD (csel (ckeys Sd3_2_xsG Sd3_2_goalM ys) Sd3_2_netG) ys h)
def Sd3_2_Z (s : Nat) := bar dom_d3_2 Sd3_2_goalM Sd3_2_pairsG Sd3_2_r1sG Sd3_2_r2sG Sd3_2_mpG Sd3_2_SD Sd3_2_SS Sd3_2_NN Sd3_2_htAt Sd3_2_idxH Sd3_2_ori 0 Sd3_2_pool6G Sd3_2_cutHitH s
theorem Sd3_2_z0 : ∀ i, 0 ≤ i → i < 0 → Sd3_2_Z 0 i = true := by omega
theorem Sd3_2_z1 : ∀ i, 0 ≤ i → i < 0 → Sd3_2_Z 1 i = true := by omega
theorem Sd3_2_z2 : ∀ i, 0 ≤ i → i < 0 → Sd3_2_Z 2 i = true := by omega
theorem Sd3_2_z3 : ∀ i, 0 ≤ i → i < 0 → Sd3_2_Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd3_2_z4 : ∀ i, 0 ≤ i → i < 1 → Sd3_2_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd3_2_Z 4) 1 0 = true)
theorem Sd3_2_z5_0 : span (Sd3_2_Z 5) 4 0 = true := by decide +kernel
theorem Sd3_2_z5_1 : span (Sd3_2_Z 5) 1 4 = true := by decide +kernel
theorem Sd3_2_z5 : ∀ i, 0 ≤ i → i < 5 → Sd3_2_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd3_2_z5_0 i (by omega) (by omega) else span_ok Sd3_2_z5_1 i (by omega) (by omega))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd3_2_z6 : ∀ i, 0 ≤ i → i < 1 → Sd3_2_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd3_2_Z 6) 1 0 = true)
theorem Sd3_2_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd3_2_NN s, Sd3_2_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd3_2_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_2_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_2_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_2_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_2_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_2_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_2_z6 i (Nat.zero_le i) hi
def Sd3_2_RootG (s : Nat) : Bool :=
  scr dom_d3_2 Sd3_2_goalM s Sd3_2_pool6G Sd3_2_xsM || Sd3_2_cutHit s (Sd3_2_ori Sd3_2_xsM) || found Sd3_2_SS Sd3_2_NN Sd3_2_idx s (Sd3_2_ori Sd3_2_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd3_2_rootChecked : span Sd3_2_RootG 3 4 = true := by decide +kernel
theorem Sd3_2_proper_failG : ∀ zs ∈ Sd3_2_xsM.sublists, zs ≠ Sd3_2_xsM → unorientedCov Sd3_2_pairsG zs = false := by decide +kernel
theorem Sd3_2_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d3_2 Sd3_2_goalM s Sd3_2_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd3_2_rootChecked s hmin (by omega)
  unfold Sd3_2_RootG at hr
  rw [scr_no Sd3_2_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd3_2_cutHit_sound hcut (Sd3_2_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd3_2_SD_eq (by decide +kernel) Sd3_2_ori_ok Sd3_2_cutHitH_sound Sd3_2_checked s hs _ hf.1 (Run.perm hf.2 (Sd3_2_ori_ok h))
theorem Sd3_2_noCircuit : Lower dom_d3_2 roots_d3_2 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd3_2_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd3_2_proper_failG Sd3_2_noRunFull
theorem low_d3_2 : Lower dom_d3_2 roots_d3_2 goalT 7 := Sd3_2_noCircuit

def dom_d1_0 : Nat := (6148914691236517205 * 18446744073709551616 + 6148914691236517205)
set_option maxRecDepth 100000 in
def roots_d1_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d1_0 : Lower dom_d1_0 roots_d1_0 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4919131752989213764 * 18446744073709551616 + 4919131752989213764), 68, 70)] (by decide +kernel) (by decide +kernel) low_d3_2

def dom_d2_2 : Nat := (14757395258967641292 * 18446744073709551616 + 14757395258967641292)
set_option maxRecDepth 100000 in
def roots_d2_2 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d2_2 : Lower dom_d2_2 roots_d2_2 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9838263505978427528 * 18446744073709551616 + 9838263505978427528), 50, 51)] (by decide +kernel) (by decide +kernel) low_d3_2

def dom_d5_0 : Nat := (361700864190383365 * 18446744073709551616 + 361700864190383365)
set_option maxRecDepth 100000 in
def roots_d5_0 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d5_0 : Lower dom_d5_0 roots_d5_0 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((289360691352306692 * 18446744073709551616 + 289360691352306692), 112, 114)] (by decide +kernel) (by decide +kernel) low_d7_2

def dom_d4_0 : Nat := (1085102592571150095 * 18446744073709551616 + 1085102592571150095)
set_option maxRecDepth 100000 in
def roots_d4_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d4_0 : Lower dom_d4_0 roots_d4_0 goalT 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((723401728380766730 * 18446744073709551616 + 723401728380766730), 48, 49)] (by decide +kernel) (by decide +kernel) low_d5_0

def dom_d17_16 : Nat := (6148820867675914240 * 18446744073709551616 + 6148820867675914240)
set_option maxRecDepth 100000 in
def roots_d17_16 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d17_16 : Lower dom_d17_16 roots_d17_16 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4919056694140731392 * 18446744073709551616 + 4919056694140731392), 84, 86)] (by decide +kernel) (by decide +kernel) low_d19_18

def dom_d26_18 : Nat := (57420895262343168 * 18446744073709551616 + 57420895262343168)
set_option maxRecDepth 100000 in
def roots_d26_18 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d26_18 : List (Nat × Nat) := [((723401728380766730 * 18446744073709551616 + 723401728380766730), 3), ((47851476196393130 * 18446744073709551616 + 47851476196393130), 7), (18446744069414584320, 32)]
theorem lowT_d26_18 : Lower dom_d19_18 roots_d19_18 (applyMoves isoMv_d26_18 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d19_18
theorem low_d26_18 : Lower dom_d26_18 roots_d26_18 goalT 4 :=
  lower_iso isoMv_d26_18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d26_18

def dom_d24_16 : Nat := (71776119077928960 * 18446744073709551616 + 71776119077928960)
set_option maxRecDepth 100000 in
def roots_d24_16 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d24_16 : Lower dom_d24_16 roots_d24_16 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((57420895262343168 * 18446744073709551616 + 57420895262343168), 84, 86)] (by decide +kernel) (by decide +kernel) low_d26_18

def dom_d22_20 : Nat := (3472275313511104512 * 18446744073709551616 + 3472275313511104512)
set_option maxRecDepth 100000 in
def roots_d22_20 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d22_20 : List (Nat × Nat) := [((723401728380766730 * 18446744073709551616 + 723401728380766730), 3), ((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), ((4278255360 * 18446744073709551616 + 4278255360), 24), (18374966859414961920, 56)]
theorem lowT_d22_20 : Lower dom_d19_18 roots_d19_18 (applyMoves isoMv_d22_20 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d19_18
theorem low_d22_20 : Lower dom_d22_20 roots_d22_20 goalT 4 :=
  lower_iso isoMv_d22_20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d22_20

def dom_d18_16 : Nat := (3689292520605548544 * 18446744073709551616 + 3689292520605548544)
set_option maxRecDepth 100000 in
def roots_d18_16 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d18_16 : Lower dom_d18_16 roots_d18_16 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((3472275313511104512 * 18446744073709551616 + 3472275313511104512), 88, 92)] (by decide +kernel) (by decide +kernel) low_d22_20

def dom_d21_20 : Nat := (5787125522518507520 * 18446744073709551616 + 5787125522518507520)
set_option maxRecDepth 100000 in
def roots_d21_20 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d21_20 : List (Nat × Nat) := [((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((4278255360 * 18446744073709551616 + 4278255360), 24)]
theorem lowT_d21_20 : Lower dom_d19_18 roots_d19_18 (applyMoves isoMv_d21_20 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d19_18
theorem low_d21_20 : Lower dom_d21_20 roots_d21_20 goalT 4 :=
  lower_iso isoMv_d21_20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d21_20

def dom_d20_20 : Nat := (17361376567555522560 * 18446744073709551616 + 17361376567555522560)
set_option maxRecDepth 100000 in
def roots_d20_20 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d20_20 : Lower dom_d20_20 roots_d20_20 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((11574251045037015040 * 18446744073709551616 + 11574251045037015040), 52, 53)] (by decide +kernel) (by decide +kernel) low_d21_20

def dom_d82_80 : Nat := (3689292520605548544 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d82_80 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def isoMv_d82_80 : List (Nat × Nat) := [((723401728380766730 * 18446744073709551616 + 723401728380766730), 3), ((47851476196393130 * 18446744073709551616 + 47851476196393130), 7), ((2863311530 * 18446744073709551616 + 2863311530), 31), (12297829382473034410, 63), ((187647121205930 * 18446744073709551616 + 187647121205930), 15), ((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1)]
theorem lowT_d82_80 : Lower dom_d19_18 roots_d19_18 (applyMoves isoMv_d82_80 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d19_18
theorem low_d82_80 : Lower dom_d82_80 roots_d82_80 goalT 4 :=
  lower_iso isoMv_d82_80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d82_80

def dom_d80_80 : Nat := (18446462603027742720 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d80_80 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

theorem low_d80_80 : Lower dom_d80_80 roots_d80_80 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((14757170082422194176 * 18446744073709551616 + 0), 84, 86)] (by decide +kernel) (by decide +kernel) low_d82_80

def dom_d16_16 : Nat := (18446462603027742720 * 18446744073709551616 + 18446462603027742720)
set_option maxRecDepth 100000 in
def roots_d16_16 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd16_16_pairsG : List (Nat × Nat) := [(17, 49), (19, 51), (21, 53), (22, 86), (23, 55), (23, 87), (24, 56), (25, 57), (26, 58), (27, 59), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (48, 49), (48, 56), (50, 51), (50, 58), (50, 114), (52, 53), (52, 60), (54, 55), (54, 62), (54, 118), (81, 113), (82, 86), (82, 114), (83, 87), (83, 115), (84, 86), (84, 92), (85, 87), (85, 93), (85, 117), (88, 92), (88, 120), (89, 93), (89, 121), (90, 94), (90, 122), (91, 95), (91, 123), (112, 113), (112, 114), (112, 120), (116, 117), (116, 118), (116, 124)]
set_option maxRecDepth 100000 in
def Sd16_16_r1sG : List Nat := [17, 19, 21, 22, 23, 23, 24, 25, 26, 27, 28, 28, 29, 29, 30, 30, 31, 31, 48, 48, 50, 50, 50, 52, 52, 54, 54, 54, 81, 82, 82, 83, 83, 84, 84, 85, 85, 85, 88, 88, 89, 89, 90, 90, 91, 91, 112, 112, 112, 116, 116, 116]
set_option maxRecDepth 100000 in
def Sd16_16_r2sG : List Nat := [49, 51, 53, 86, 55, 87, 56, 57, 58, 59, 60, 92, 61, 93, 62, 94, 63, 95, 49, 56, 51, 58, 114, 53, 60, 55, 62, 118, 113, 86, 114, 87, 115, 86, 92, 87, 93, 117, 92, 120, 93, 121, 94, 122, 95, 123, 113, 114, 120, 117, 118, 124]
def Sd16_16_mpG : Nat := 2 ^ 52 - 1
set_option maxRecDepth 100000 in
def Sd16_16_pool6G : List Nat := []
def Sd16_16_xsM : List Nat := roots_d16_16.map (· &&& dom_d16_16)
def Sd16_16_goalM : Nat := goalT &&& dom_d16_16
def Sd16_16_NN : Nat → Nat
  | 6 => 1
  | _ => 0
def Sd16_16_dictT : Nat → List Nat
  | 0 => [(12297641735351828480 * 18446744073709551616 + 12297641735351828480), (14757170082422194176 * 18446744073709551616 + 14757170082422194176), (17361376567555522560 * 18446744073709551616 + 17361376567555522560), (18374686483949813760 * 18446744073709551616 + 18374686483949813760), (18446462598732840960 * 18446744073709551616 + 18446462598732840960), (18446462603027742720 * 18446744073709551616 + 0)]
  | _ => []
def Sd16_16_wireAt (i : Nat) : Nat := (Sd16_16_dictT (i / 64)).getD (i % 64) 0
def Sd16_16_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4, 5]]
  | _ => []
def Sd16_16_stT : Nat → Nat → List (List Nat)
  | 6 => Sd16_16_stT_L6
  | _ => fun _ => []
def Sd16_16_SS (s j : Nat) : List Nat := ((Sd16_16_stT s (j / 64)).getD (j % 64) []).map Sd16_16_wireAt
def Sd16_16_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd16_16_SS s j).map (fun w => (w, projBit Sd16_16_r1sG w, projBit Sd16_16_r2sG w))
theorem Sd16_16_SD_eq (s j : Nat) :
    Sd16_16_SD s j = (Sd16_16_SS s j).map (fun w => (w, projBit Sd16_16_r1sG w, projBit Sd16_16_r2sG w)) := rfl
def Sd16_16_htAt (s i : Nat) : Nat := hk 0 (Sd16_16_SS s i)
def Sd16_16_BM : Nat → Nat
  | 6 => 2
  | _ => 1
def Sd16_16_btT_L6 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd16_16_btT : Nat → Nat → List Nat
  | 6 => Sd16_16_btT_L6
  | _ => fun _ => []
def Sd16_16_btAt (s b : Nat) : Nat := (Sd16_16_btT s (b / 64)).getD (b % 64) 0
def Sd16_16_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd16_16_htAt s) (Sd16_16_NN s) h1 4 (Sd16_16_btAt s (h1 % Sd16_16_BM s))
def Sd16_16_idx (s : Nat) (zs : List Nat) : Nat := Sd16_16_idxH s (hk 0 zs)
def Sd16_16_hdT : Nat → List (Nat × Nat)
  | 0 => [(1, 0), (2, 0), (3, 0), (4, 0), (0, 0)]
  | _ => []
def Sd16_16_CM : Nat → Nat
  | 5 => 4
  | _ => 1
def Sd16_16_cpT_L5 : Nat → List Nat
  | 0 => [42605976682499, 9317193089025, 33987394273282, 56261920292868, 59469540622340, 3375094824960, 25142766927872]
  | _ => []
def Sd16_16_cpT : Nat → Nat → List Nat
  | 5 => Sd16_16_cpT_L5
  | _ => fun _ => []
def Sd16_16_cbT_L5 : Nat → List Nat
  | 0 => [0, 1, 5, 6, 7]
  | _ => []
def Sd16_16_cbT : Nat → Nat → List Nat
  | 5 => Sd16_16_cbT_L5
  | _ => fun _ => []
def Sd16_16_cbAt (s b : Nat) : Nat := (Sd16_16_cbT s (b / 64)).getD (b % 64) 0
def Sd16_16_cpAt (s i : Nat) : Nat := (Sd16_16_cpT s (i / 64)).getD (i % 64) 0
def Sd16_16_cvAt (k : Nat) : Nat :=
  let e := (Sd16_16_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd16_16_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d17_16 roots_d17_16 5 s ws hint
  | 1 => checkCutEntry dom_d24_16 roots_d24_16 5 s ws hint
  | 2 => checkCutEntry dom_d18_16 roots_d18_16 5 s ws hint
  | 3 => checkCutEntry dom_d20_20 roots_d20_20 5 s ws hint
  | 4 => checkCutEntry dom_d80_80 roots_d80_80 5 s ws hint
  | _ => false
def Sd16_16_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd16_16_cpAt s) (fun k => Sd16_16_checkCutByIdx s ws (Sd16_16_cvAt k)) (h1 / Sd16_16_CM s) 12
    (Sd16_16_cbAt s (h1 % Sd16_16_CM s)) (Sd16_16_cbAt s (h1 % Sd16_16_CM s + 1))
def Sd16_16_cutHit (s : Nat) (ws : List Nat) : Bool := Sd16_16_cutHitH s (hk 0 ws) ws
theorem Sd16_16_cutHitH_sound {u ys} (h : Sd16_16_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d16_16 Sd16_16_goalM u ys := by
  unfold Sd16_16_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd16_16_checkCutByIdx u ys (Sd16_16_cvAt k) = true := hk1
  unfold Sd16_16_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d17_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d24_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d18_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d20_20 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d80_80 _ hc
  · contradiction
theorem Sd16_16_cutHit_sound {u ys} (h : Sd16_16_cutHit u ys = true) : ¬ RunD dom_d16_16 Sd16_16_goalM u ys := Sd16_16_cutHitH_sound h
def Sd16_16_symsG : List (List (Nat × Nat)) := []
theorem Sd16_16_symsG_ok : Sd16_16_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d16_16 == dom_d16_16) && (applyMoves ms Sd16_16_goalM == Sd16_16_goalM)) = true := by decide +kernel
def Sd16_16_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd16_16_xsG : List Nat := []
def Sd16_16_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd16_16_symsG cz (hk 0 cz)
def Sd16_16_oriC (zs : List Nat) : List Nat := capply dom_d16_16 Sd16_16_goalM (csel (ckeys Sd16_16_xsG Sd16_16_goalM zs) Sd16_16_netG) zs
def Sd16_16_ori (zs : List Nat) : List Nat := Sd16_16_oriP (Sd16_16_oriC zs)
theorem Sd16_16_ori_ok {u ys} (h : RunD dom_d16_16 Sd16_16_goalM u ys) : RunD dom_d16_16 Sd16_16_goalM u (Sd16_16_ori ys) :=
  pickMin_runD 0 (Sd16_16_oriC ys) (capply_runD (csel (ckeys Sd16_16_xsG Sd16_16_goalM ys) Sd16_16_netG) ys h) Sd16_16_symsG (Sd16_16_oriC ys) (hk 0 (Sd16_16_oriC ys)) Sd16_16_symsG_ok (capply_runD (csel (ckeys Sd16_16_xsG Sd16_16_goalM ys) Sd16_16_netG) ys h)
def Sd16_16_Z (s : Nat) := bar dom_d16_16 Sd16_16_goalM Sd16_16_pairsG Sd16_16_r1sG Sd16_16_r2sG Sd16_16_mpG Sd16_16_SD Sd16_16_SS Sd16_16_NN Sd16_16_htAt Sd16_16_idxH Sd16_16_ori 0 Sd16_16_pool6G Sd16_16_cutHitH s
theorem Sd16_16_z0 : ∀ i, 0 ≤ i → i < 0 → Sd16_16_Z 0 i = true := by omega
theorem Sd16_16_z1 : ∀ i, 0 ≤ i → i < 0 → Sd16_16_Z 1 i = true := by omega
theorem Sd16_16_z2 : ∀ i, 0 ≤ i → i < 0 → Sd16_16_Z 2 i = true := by omega
theorem Sd16_16_z3 : ∀ i, 0 ≤ i → i < 0 → Sd16_16_Z 3 i = true := by omega
theorem Sd16_16_z4 : ∀ i, 0 ≤ i → i < 0 → Sd16_16_Z 4 i = true := by omega
theorem Sd16_16_z5 : ∀ i, 0 ≤ i → i < 0 → Sd16_16_Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd16_16_z6 : ∀ i, 0 ≤ i → i < 1 → Sd16_16_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd16_16_Z 6) 1 0 = true)
theorem Sd16_16_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd16_16_NN s, Sd16_16_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd16_16_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd16_16_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd16_16_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd16_16_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd16_16_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd16_16_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd16_16_z6 i (Nat.zero_le i) hi
def Sd16_16_RootG (s : Nat) : Bool :=
  scr dom_d16_16 Sd16_16_goalM s Sd16_16_pool6G Sd16_16_xsM || Sd16_16_cutHit s (Sd16_16_ori Sd16_16_xsM) || found Sd16_16_SS Sd16_16_NN Sd16_16_idx s (Sd16_16_ori Sd16_16_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd16_16_rootChecked : span Sd16_16_RootG 2 5 = true := by decide +kernel
theorem Sd16_16_proper_failG : ∀ zs ∈ Sd16_16_xsM.sublists, zs ≠ Sd16_16_xsM → unorientedCov Sd16_16_pairsG zs = false := by decide +kernel
theorem Sd16_16_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d16_16 Sd16_16_goalM s Sd16_16_xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok Sd16_16_rootChecked s hmin (by omega)
  unfold Sd16_16_RootG at hr
  rw [scr_no Sd16_16_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd16_16_cutHit_sound hcut (Sd16_16_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd16_16_SD_eq (by decide +kernel) Sd16_16_ori_ok Sd16_16_cutHitH_sound Sd16_16_checked s hs _ hf.1 (Run.perm hf.2 (Sd16_16_ori_ok h))
theorem Sd16_16_noCircuit : Lower dom_d16_16 roots_d16_16 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd16_16_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd16_16_proper_failG Sd16_16_noRunFull
theorem low_d16_16 : Lower dom_d16_16 roots_d16_16 goalT 7 := Sd16_16_noCircuit

def dom_d33_32 : Nat := (6148914689804861440 * 18446744073709551616 + 6148914689804861440)
set_option maxRecDepth 100000 in
def roots_d33_32 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d33_32 : Lower dom_d33_32 roots_d33_32 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4919131751843889152 * 18446744073709551616 + 4919131751843889152), 100, 102)] (by decide +kernel) (by decide +kernel) low_d35_34

def dom_d32_32 : Nat := (18446744069414584320 * 18446744073709551616 + 18446744069414584320)
set_option maxRecDepth 100000 in
def roots_d32_32 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d32_32 : Lower dom_d32_32 roots_d32_32 goalT 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((12297829379609722880 * 18446744073709551616 + 12297829379609722880), 48, 49)] (by decide +kernel) (by decide +kernel) low_d33_32

def dom_d81_64 : Nat := (93823560602965 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d81_64 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def Sd81_64_pairsG : List (Nat × Nat) := [(66, 70), (68, 70), (68, 76), (72, 76), (72, 104), (74, 78), (74, 106), (96, 104), (98, 102), (98, 106), (100, 102), (100, 108)]
set_option maxRecDepth 100000 in
def Sd81_64_r1sG : List Nat := [66, 68, 68, 72, 72, 74, 74, 96, 98, 98, 100, 100]
set_option maxRecDepth 100000 in
def Sd81_64_r2sG : List Nat := [70, 70, 76, 76, 104, 78, 106, 104, 102, 106, 102, 108]
def Sd81_64_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd81_64_pool6G : List Nat := []
def Sd81_64_xsM : List Nat := roots_d81_64.map (· &&& dom_d81_64)
def Sd81_64_goalM : Nat := goalT &&& dom_d81_64
def Sd81_64_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd81_64_dictT : Nat → List Nat
  | 0 => [(75058848482372 * 18446744073709551616 + 0), (88304527626320 * 18446744073709551616 + 0), (93458488382720 * 18446744073709551616 + 0), (93823560581120 * 18446744073709551616 + 0)]
  | _ => []
def Sd81_64_wireAt (i : Nat) : Nat := (Sd81_64_dictT (i / 64)).getD (i % 64) 0
def Sd81_64_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd81_64_stT : Nat → Nat → List (List Nat)
  | 3 => Sd81_64_stT_L3
  | _ => fun _ => []
def Sd81_64_SS (s j : Nat) : List Nat := ((Sd81_64_stT s (j / 64)).getD (j % 64) []).map Sd81_64_wireAt
def Sd81_64_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd81_64_SS s j).map (fun w => (w, projBit Sd81_64_r1sG w, projBit Sd81_64_r2sG w))
theorem Sd81_64_SD_eq (s j : Nat) :
    Sd81_64_SD s j = (Sd81_64_SS s j).map (fun w => (w, projBit Sd81_64_r1sG w, projBit Sd81_64_r2sG w)) := rfl
def Sd81_64_htAt (s i : Nat) : Nat := hk 0 (Sd81_64_SS s i)
def Sd81_64_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd81_64_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd81_64_btT : Nat → Nat → List Nat
  | 3 => Sd81_64_btT_L3
  | _ => fun _ => []
def Sd81_64_btAt (s b : Nat) : Nat := (Sd81_64_btT s (b / 64)).getD (b % 64) 0
def Sd81_64_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd81_64_htAt s) (Sd81_64_NN s) h1 4 (Sd81_64_btAt s (h1 % Sd81_64_BM s))
def Sd81_64_idx (s : Nat) (zs : List Nat) : Nat := Sd81_64_idxH s (hk 0 zs)
def Sd81_64_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd81_64_CM : Nat → Nat
  | _ => 1
def Sd81_64_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd81_64_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd81_64_cbAt (s b : Nat) : Nat := (Sd81_64_cbT s (b / 64)).getD (b % 64) 0
def Sd81_64_cpAt (s i : Nat) : Nat := (Sd81_64_cpT s (i / 64)).getD (i % 64) 0
def Sd81_64_cvAt (k : Nat) : Nat :=
  let e := (Sd81_64_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd81_64_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd81_64_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd81_64_cpAt s) (fun k => Sd81_64_checkCutByIdx s ws (Sd81_64_cvAt k)) (h1 / Sd81_64_CM s) 12
    (Sd81_64_cbAt s (h1 % Sd81_64_CM s)) (Sd81_64_cbAt s (h1 % Sd81_64_CM s + 1))
def Sd81_64_cutHit (s : Nat) (ws : List Nat) : Bool := Sd81_64_cutHitH s (hk 0 ws) ws
theorem Sd81_64_cutHitH_sound {u ys} (h : Sd81_64_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d81_64 Sd81_64_goalM u ys := by
  unfold Sd81_64_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd81_64_checkCutByIdx u ys (Sd81_64_cvAt k) = true := hk1
  unfold Sd81_64_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd81_64_cutHit_sound {u ys} (h : Sd81_64_cutHit u ys = true) : ¬ RunD dom_d81_64 Sd81_64_goalM u ys := Sd81_64_cutHitH_sound h
def Sd81_64_symsG : List (List (Nat × Nat)) := [[((3435973836 * 18446744073709551616 + 3435973836), 30), ((67555025218437360 * 18446744073709551616 + 67555025218437360), 4)]]
theorem Sd81_64_symsG_ok : Sd81_64_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d81_64 == dom_d81_64) && (applyMoves ms Sd81_64_goalM == Sd81_64_goalM)) = true := by decide +kernel
def Sd81_64_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd81_64_xsG : List Nat := []
def Sd81_64_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd81_64_symsG cz (hk 0 cz)
def Sd81_64_oriC (zs : List Nat) : List Nat := capply dom_d81_64 Sd81_64_goalM (csel (ckeys Sd81_64_xsG Sd81_64_goalM zs) Sd81_64_netG) zs
def Sd81_64_ori (zs : List Nat) : List Nat := Sd81_64_oriP (Sd81_64_oriC zs)
theorem Sd81_64_ori_ok {u ys} (h : RunD dom_d81_64 Sd81_64_goalM u ys) : RunD dom_d81_64 Sd81_64_goalM u (Sd81_64_ori ys) :=
  pickMin_runD 0 (Sd81_64_oriC ys) (capply_runD (csel (ckeys Sd81_64_xsG Sd81_64_goalM ys) Sd81_64_netG) ys h) Sd81_64_symsG (Sd81_64_oriC ys) (hk 0 (Sd81_64_oriC ys)) Sd81_64_symsG_ok (capply_runD (csel (ckeys Sd81_64_xsG Sd81_64_goalM ys) Sd81_64_netG) ys h)
def Sd81_64_Z (s : Nat) := bar dom_d81_64 Sd81_64_goalM Sd81_64_pairsG Sd81_64_r1sG Sd81_64_r2sG Sd81_64_mpG Sd81_64_SD Sd81_64_SS Sd81_64_NN Sd81_64_htAt Sd81_64_idxH Sd81_64_ori 0 Sd81_64_pool6G Sd81_64_cutHitH s
theorem Sd81_64_z0 : ∀ i, 0 ≤ i → i < 0 → Sd81_64_Z 0 i = true := by omega
theorem Sd81_64_z1 : ∀ i, 0 ≤ i → i < 0 → Sd81_64_Z 1 i = true := by omega
theorem Sd81_64_z2 : ∀ i, 0 ≤ i → i < 0 → Sd81_64_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd81_64_z3 : ∀ i, 0 ≤ i → i < 1 → Sd81_64_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd81_64_Z 3) 1 0 = true)
theorem Sd81_64_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd81_64_NN s, Sd81_64_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd81_64_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd81_64_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd81_64_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd81_64_z3 i (Nat.zero_le i) hi
def Sd81_64_RootG (s : Nat) : Bool :=
  scr dom_d81_64 Sd81_64_goalM s Sd81_64_pool6G Sd81_64_xsM || Sd81_64_cutHit s (Sd81_64_ori Sd81_64_xsM) || found Sd81_64_SS Sd81_64_NN Sd81_64_idx s (Sd81_64_ori Sd81_64_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd81_64_rootChecked : span Sd81_64_RootG 1 3 = true := by decide +kernel
theorem Sd81_64_proper_failG : ∀ zs ∈ Sd81_64_xsM.sublists, zs ≠ Sd81_64_xsM → unorientedCov Sd81_64_pairsG zs = false := by decide +kernel
theorem Sd81_64_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d81_64 Sd81_64_goalM s Sd81_64_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd81_64_rootChecked s hmin (by omega)
  unfold Sd81_64_RootG at hr
  rw [scr_no Sd81_64_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd81_64_cutHit_sound hcut (Sd81_64_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd81_64_SD_eq (by decide +kernel) Sd81_64_ori_ok Sd81_64_cutHitH_sound Sd81_64_checked s hs _ hf.1 (Run.perm hf.2 (Sd81_64_ori_ok h))
theorem Sd81_64_noCircuit : Lower dom_d81_64 roots_d81_64 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd81_64_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd81_64_proper_failG Sd81_64_noRunFull
theorem low_d81_64 : Lower dom_d81_64 roots_d81_64 goalT 4 := Sd81_64_noCircuit

def dom_d65_64 : Nat := (6148914691236517205 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d65_64 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d65_64 : Lower dom_d65_64 roots_d65_64 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((6148820867675914240 * 18446744073709551616 + 0), 98, 114)] (by decide +kernel) (by decide +kernel) low_d81_64

def dom_d67_65 : Nat := (2459565876494606882 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d67_65 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d67_65 : List (Nat × Nat) := [((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), (18374966859414961920, 56), ((280375465148160 * 18446744073709551616 + 280375465148160), 8)]
theorem lowT_d67_65 : Lower dom_d19_18 roots_d19_18 (applyMoves isoMv_d67_65 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d19_18
theorem low_d67_65 : Lower dom_d67_65 roots_d67_65 goalT 4 :=
  lower_iso isoMv_d67_65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d67_65

def dom_d65_65 : Nat := (12297829382473034410 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d65_65 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d65_65 : Lower dom_d65_65 roots_d65_65 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9838263505978427528 * 18446744073709551616 + 0), 69, 71)] (by decide +kernel) (by decide +kernel) low_d67_65

def dom_d88_80 : Nat := (71776119077928960 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d88_80 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def isoMv_d88_80 : List (Nat × Nat) := [((723401728380766730 * 18446744073709551616 + 723401728380766730), 3), ((47851476196393130 * 18446744073709551616 + 47851476196393130), 7), ((3435973836 * 18446744073709551616 + 3435973836), 30), (14757395258967641292, 62), ((225176545447116 * 18446744073709551616 + 225176545447116), 14)]
theorem lowT_d88_80 : Lower dom_d19_18 roots_d19_18 (applyMoves isoMv_d88_80 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d19_18
theorem low_d88_80 : Lower dom_d88_80 roots_d88_80 goalT 4 :=
  lower_iso isoMv_d88_80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d88_80

def dom_d72_64 : Nat := (71777214294589695 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d72_64 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d72_64 : Lower dom_d72_64 roots_d72_64 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((71776119077928960 * 18446744073709551616 + 0), 97, 113)] (by decide +kernel) (by decide +kernel) low_d88_80

def dom_d104_96 : Nat := (71777214277877760 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d104_96 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def isoMv_d104_96 : List (Nat × Nat) := [((723401728380766730 * 18446744073709551616 + 723401728380766730), 3), ((47851476196393130 * 18446744073709551616 + 47851476196393130), 7), ((3435973836 * 18446744073709551616 + 3435973836), 30), (18446462603027742720, 48)]
theorem lowT_d104_96 : Lower dom_d19_18 roots_d19_18 (applyMoves isoMv_d104_96 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d19_18
theorem low_d104_96 : Lower dom_d104_96 roots_d104_96 goalT 4 :=
  lower_iso isoMv_d104_96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d104_96

def dom_d96_96 : Nat := (18446744069414584320 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d96_96 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

theorem low_d96_96 : Lower dom_d96_96 roots_d96_96 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((18374966855136706560 * 18446744073709551616 + 0), 96, 104)] (by decide +kernel) (by decide +kernel) low_d104_96

def dom_d64_64 : Nat := (18446744073709551615 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d64_64 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd64_64_pairsG : List (Nat × Nat) := [(66, 70), (67, 71), (68, 70), (68, 76), (69, 71), (69, 77), (72, 76), (72, 104), (73, 77), (73, 105), (74, 78), (74, 106), (75, 79), (75, 107), (81, 113), (82, 86), (82, 114), (83, 87), (83, 115), (84, 86), (84, 92), (85, 87), (85, 93), (85, 117), (88, 92), (88, 120), (89, 93), (89, 121), (90, 94), (90, 122), (91, 95), (91, 123), (96, 104), (97, 105), (97, 113), (98, 102), (98, 106), (98, 114), (99, 103), (99, 107), (99, 115), (100, 102), (100, 108), (101, 103), (101, 109), (101, 117), (112, 113), (112, 114), (112, 120), (116, 117), (116, 118), (116, 124)]
set_option maxRecDepth 100000 in
def Sd64_64_r1sG : List Nat := [66, 67, 68, 68, 69, 69, 72, 72, 73, 73, 74, 74, 75, 75, 81, 82, 82, 83, 83, 84, 84, 85, 85, 85, 88, 88, 89, 89, 90, 90, 91, 91, 96, 97, 97, 98, 98, 98, 99, 99, 99, 100, 100, 101, 101, 101, 112, 112, 112, 116, 116, 116]
set_option maxRecDepth 100000 in
def Sd64_64_r2sG : List Nat := [70, 71, 70, 76, 71, 77, 76, 104, 77, 105, 78, 106, 79, 107, 113, 86, 114, 87, 115, 86, 92, 87, 93, 117, 92, 120, 93, 121, 94, 122, 95, 123, 104, 105, 113, 102, 106, 114, 103, 107, 115, 102, 108, 103, 109, 117, 113, 114, 120, 117, 118, 124]
def Sd64_64_mpG : Nat := 2 ^ 52 - 1
set_option maxRecDepth 100000 in
def Sd64_64_pool6G : List Nat := []
def Sd64_64_xsM : List Nat := roots_d64_64.map (· &&& dom_d64_64)
def Sd64_64_goalM : Nat := goalT &&& dom_d64_64
def Sd64_64_NN : Nat → Nat
  | 6 => 1
  | _ => 0
def Sd64_64_dictT : Nat → List Nat
  | 0 => [(12297829382473034410 * 18446744073709551616 + 0), (14757395258967641292 * 18446744073709551616 + 0), (17361641481138401520 * 18446744073709551616 + 0), (18374966859414961920 * 18446744073709551616 + 0), (18446462603027742720 * 18446744073709551616 + 0), (18446744069414584320 * 18446744073709551616 + 0)]
  | _ => []
def Sd64_64_wireAt (i : Nat) : Nat := (Sd64_64_dictT (i / 64)).getD (i % 64) 0
def Sd64_64_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4, 5]]
  | _ => []
def Sd64_64_stT : Nat → Nat → List (List Nat)
  | 6 => Sd64_64_stT_L6
  | _ => fun _ => []
def Sd64_64_SS (s j : Nat) : List Nat := ((Sd64_64_stT s (j / 64)).getD (j % 64) []).map Sd64_64_wireAt
def Sd64_64_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd64_64_SS s j).map (fun w => (w, projBit Sd64_64_r1sG w, projBit Sd64_64_r2sG w))
theorem Sd64_64_SD_eq (s j : Nat) :
    Sd64_64_SD s j = (Sd64_64_SS s j).map (fun w => (w, projBit Sd64_64_r1sG w, projBit Sd64_64_r2sG w)) := rfl
def Sd64_64_htAt (s i : Nat) : Nat := hk 0 (Sd64_64_SS s i)
def Sd64_64_BM : Nat → Nat
  | 6 => 2
  | _ => 1
def Sd64_64_btT_L6 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd64_64_btT : Nat → Nat → List Nat
  | 6 => Sd64_64_btT_L6
  | _ => fun _ => []
def Sd64_64_btAt (s b : Nat) : Nat := (Sd64_64_btT s (b / 64)).getD (b % 64) 0
def Sd64_64_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd64_64_htAt s) (Sd64_64_NN s) h1 4 (Sd64_64_btAt s (h1 % Sd64_64_BM s))
def Sd64_64_idx (s : Nat) (zs : List Nat) : Nat := Sd64_64_idxH s (hk 0 zs)
def Sd64_64_hdT : Nat → List (Nat × Nat)
  | 0 => [(2, 0), (0, 0), (3, 0), (1, 0)]
  | _ => []
def Sd64_64_CM : Nat → Nat
  | 5 => 5
  | _ => 1
def Sd64_64_cpT_L5 : Nat → List Nat
  | 0 => [31515481538561, 51358229135363, 20030497423362, 33073082662915, 8546920890368, 18837477064705, 50212893884417, 22425153044480]
  | _ => []
def Sd64_64_cpT : Nat → Nat → List Nat
  | 5 => Sd64_64_cpT_L5
  | _ => fun _ => []
def Sd64_64_cbT_L5 : Nat → List Nat
  | 0 => [0, 1, 2, 4, 7, 8]
  | _ => []
def Sd64_64_cbT : Nat → Nat → List Nat
  | 5 => Sd64_64_cbT_L5
  | _ => fun _ => []
def Sd64_64_cbAt (s b : Nat) : Nat := (Sd64_64_cbT s (b / 64)).getD (b % 64) 0
def Sd64_64_cpAt (s i : Nat) : Nat := (Sd64_64_cpT s (i / 64)).getD (i % 64) 0
def Sd64_64_cvAt (k : Nat) : Nat :=
  let e := (Sd64_64_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd64_64_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d65_64 roots_d65_64 5 s ws hint
  | 1 => checkCutEntry dom_d65_65 roots_d65_65 5 s ws hint
  | 2 => checkCutEntry dom_d72_64 roots_d72_64 5 s ws hint
  | 3 => checkCutEntry dom_d96_96 roots_d96_96 5 s ws hint
  | _ => false
def Sd64_64_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd64_64_cpAt s) (fun k => Sd64_64_checkCutByIdx s ws (Sd64_64_cvAt k)) (h1 / Sd64_64_CM s) 12
    (Sd64_64_cbAt s (h1 % Sd64_64_CM s)) (Sd64_64_cbAt s (h1 % Sd64_64_CM s + 1))
def Sd64_64_cutHit (s : Nat) (ws : List Nat) : Bool := Sd64_64_cutHitH s (hk 0 ws) ws
theorem Sd64_64_cutHitH_sound {u ys} (h : Sd64_64_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d64_64 Sd64_64_goalM u ys := by
  unfold Sd64_64_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd64_64_checkCutByIdx u ys (Sd64_64_cvAt k) = true := hk1
  unfold Sd64_64_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d65_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d65_65 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d72_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d96_96 _ hc
  · contradiction
theorem Sd64_64_cutHit_sound {u ys} (h : Sd64_64_cutHit u ys = true) : ¬ RunD dom_d64_64 Sd64_64_goalM u ys := Sd64_64_cutHitH_sound h
def Sd64_64_symsG : List (List (Nat × Nat)) := []
theorem Sd64_64_symsG_ok : Sd64_64_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d64_64 == dom_d64_64) && (applyMoves ms Sd64_64_goalM == Sd64_64_goalM)) = true := by decide +kernel
def Sd64_64_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd64_64_xsG : List Nat := []
def Sd64_64_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd64_64_symsG cz (hk 0 cz)
def Sd64_64_oriC (zs : List Nat) : List Nat := capply dom_d64_64 Sd64_64_goalM (csel (ckeys Sd64_64_xsG Sd64_64_goalM zs) Sd64_64_netG) zs
def Sd64_64_ori (zs : List Nat) : List Nat := Sd64_64_oriP (Sd64_64_oriC zs)
theorem Sd64_64_ori_ok {u ys} (h : RunD dom_d64_64 Sd64_64_goalM u ys) : RunD dom_d64_64 Sd64_64_goalM u (Sd64_64_ori ys) :=
  pickMin_runD 0 (Sd64_64_oriC ys) (capply_runD (csel (ckeys Sd64_64_xsG Sd64_64_goalM ys) Sd64_64_netG) ys h) Sd64_64_symsG (Sd64_64_oriC ys) (hk 0 (Sd64_64_oriC ys)) Sd64_64_symsG_ok (capply_runD (csel (ckeys Sd64_64_xsG Sd64_64_goalM ys) Sd64_64_netG) ys h)
def Sd64_64_Z (s : Nat) := bar dom_d64_64 Sd64_64_goalM Sd64_64_pairsG Sd64_64_r1sG Sd64_64_r2sG Sd64_64_mpG Sd64_64_SD Sd64_64_SS Sd64_64_NN Sd64_64_htAt Sd64_64_idxH Sd64_64_ori 0 Sd64_64_pool6G Sd64_64_cutHitH s
theorem Sd64_64_z0 : ∀ i, 0 ≤ i → i < 0 → Sd64_64_Z 0 i = true := by omega
theorem Sd64_64_z1 : ∀ i, 0 ≤ i → i < 0 → Sd64_64_Z 1 i = true := by omega
theorem Sd64_64_z2 : ∀ i, 0 ≤ i → i < 0 → Sd64_64_Z 2 i = true := by omega
theorem Sd64_64_z3 : ∀ i, 0 ≤ i → i < 0 → Sd64_64_Z 3 i = true := by omega
theorem Sd64_64_z4 : ∀ i, 0 ≤ i → i < 0 → Sd64_64_Z 4 i = true := by omega
theorem Sd64_64_z5 : ∀ i, 0 ≤ i → i < 0 → Sd64_64_Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd64_64_z6 : ∀ i, 0 ≤ i → i < 1 → Sd64_64_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd64_64_Z 6) 1 0 = true)
theorem Sd64_64_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd64_64_NN s, Sd64_64_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd64_64_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd64_64_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd64_64_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd64_64_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd64_64_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd64_64_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd64_64_z6 i (Nat.zero_le i) hi
def Sd64_64_RootG (s : Nat) : Bool :=
  scr dom_d64_64 Sd64_64_goalM s Sd64_64_pool6G Sd64_64_xsM || Sd64_64_cutHit s (Sd64_64_ori Sd64_64_xsM) || found Sd64_64_SS Sd64_64_NN Sd64_64_idx s (Sd64_64_ori Sd64_64_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd64_64_rootChecked : span Sd64_64_RootG 2 5 = true := by decide +kernel
theorem Sd64_64_proper_failG : ∀ zs ∈ Sd64_64_xsM.sublists, zs ≠ Sd64_64_xsM → unorientedCov Sd64_64_pairsG zs = false := by decide +kernel
theorem Sd64_64_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d64_64 Sd64_64_goalM s Sd64_64_xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok Sd64_64_rootChecked s hmin (by omega)
  unfold Sd64_64_RootG at hr
  rw [scr_no Sd64_64_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd64_64_cutHit_sound hcut (Sd64_64_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd64_64_SD_eq (by decide +kernel) Sd64_64_ori_ok Sd64_64_cutHitH_sound Sd64_64_checked s hs _ hf.1 (Run.perm hf.2 (Sd64_64_ori_ok h))
theorem Sd64_64_noCircuit : Lower dom_d64_64 roots_d64_64 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd64_64_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd64_64_proper_failG Sd64_64_noRunFull
theorem low_d64_64 : Lower dom_d64_64 roots_d64_64 goalT 7 := Sd64_64_noCircuit

def dom_d11_8 : Nat := (1224997790627664128 * 18446744073709551616 + 1224997790627664128)
set_option maxRecDepth 100000 in
def roots_d11_8 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d11_8 : List (Nat × Nat) := [((225176545447116 * 18446744073709551616 + 225176545447116), 14), ((3435973836 * 18446744073709551616 + 3435973836), 30), ((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), (14757395258967641292, 62), ((868082074056920076 * 18446744073709551616 + 868082074056920076), 2)]
theorem lowT_d11_8 : Lower dom_d81_64 roots_d81_64 (applyMoves isoMv_d11_8 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d81_64
theorem low_d11_8 : Lower dom_d11_8 roots_d11_8 goalT 4 :=
  lower_iso isoMv_d11_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d11_8

def dom_d10_2 : Nat := (57421771435671756 * 18446744073709551616 + 57421771435671756)
set_option maxRecDepth 100000 in
def roots_d10_2 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d10_2 : Lower dom_d10_2 roots_d10_2 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((57420895262343168 * 18446744073709551616 + 57420895262343168), 35, 51)] (by decide +kernel) (by decide +kernel) low_d26_18

def dom_d8_0 : Nat := (71777214294589695 * 18446744073709551616 + 71777214294589695)
set_option maxRecDepth 100000 in
def roots_d8_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d8_0 : Lower dom_d8_0 roots_d8_0 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((57421771435671756 * 18446744073709551616 + 57421771435671756), 68, 70)] (by decide +kernel) (by decide +kernel) low_d10_2

def dom_d11_9 : Nat := (2449995581255328256 * 18446744073709551616 + 2449995581255328256)
set_option maxRecDepth 100000 in
def roots_d11_9 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d11_9 : List (Nat × Nat) := [((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), ((280375465148160 * 18446744073709551616 + 280375465148160), 8)]
theorem lowT_d11_9 : Lower dom_d19_18 roots_d19_18 (applyMoves isoMv_d11_9 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d19_18
theorem low_d11_9 : Lower dom_d11_9 roots_d11_9 goalT 4 :=
  lower_iso isoMv_d11_9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d11_9

def dom_d3_1 : Nat := (2459565876494606882 * 18446744073709551616 + 2459565876494606882)
set_option maxRecDepth 100000 in
def roots_d3_1 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d3_1 : Lower dom_d3_1 roots_d3_1 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2449995581255328256 * 18446744073709551616 + 2449995581255328256), 69, 77)] (by decide +kernel) (by decide +kernel) low_d11_9

def dom_d11_11 : Nat := (9799982325021313024 * 18446744073709551616 + 9799982325021313024)
set_option maxRecDepth 100000 in
def roots_d11_11 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd11_11_pairsG : List (Nat × Nat) := [(15, 79), (27, 59), (31, 63), (31, 95), (43, 59), (43, 107), (47, 63), (47, 111), (75, 79), (75, 107), (91, 95), (91, 123)]
set_option maxRecDepth 100000 in
def Sd11_11_r1sG : List Nat := [15, 27, 31, 31, 43, 43, 47, 47, 75, 75, 91, 91]
set_option maxRecDepth 100000 in
def Sd11_11_r2sG : List Nat := [79, 59, 63, 95, 59, 107, 63, 111, 79, 107, 95, 123]
def Sd11_11_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd11_11_pool6G : List Nat := []
def Sd11_11_xsM : List Nat := roots_d11_11.map (· &&& dom_d11_11)
def Sd11_11_goalM : Nat := goalT &&& dom_d11_11
def Sd11_11_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd11_11_dictT : Nat → List Nat
  | 0 => [(9223512776490647552 * 18446744073709551616 + 9223512776490647552), (9799832791439900672 * 18446744073709551616 + 9799832791439900672), (9799982322739576832 * 18446744073709551616 + 9799982322739576832), (9799982325021313024 * 18446744073709551616 + 0)]
  | _ => []
def Sd11_11_wireAt (i : Nat) : Nat := (Sd11_11_dictT (i / 64)).getD (i % 64) 0
def Sd11_11_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd11_11_stT : Nat → Nat → List (List Nat)
  | 3 => Sd11_11_stT_L3
  | _ => fun _ => []
def Sd11_11_SS (s j : Nat) : List Nat := ((Sd11_11_stT s (j / 64)).getD (j % 64) []).map Sd11_11_wireAt
def Sd11_11_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd11_11_SS s j).map (fun w => (w, projBit Sd11_11_r1sG w, projBit Sd11_11_r2sG w))
theorem Sd11_11_SD_eq (s j : Nat) :
    Sd11_11_SD s j = (Sd11_11_SS s j).map (fun w => (w, projBit Sd11_11_r1sG w, projBit Sd11_11_r2sG w)) := rfl
def Sd11_11_htAt (s i : Nat) : Nat := hk 0 (Sd11_11_SS s i)
def Sd11_11_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd11_11_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd11_11_btT : Nat → Nat → List Nat
  | 3 => Sd11_11_btT_L3
  | _ => fun _ => []
def Sd11_11_btAt (s b : Nat) : Nat := (Sd11_11_btT s (b / 64)).getD (b % 64) 0
def Sd11_11_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd11_11_htAt s) (Sd11_11_NN s) h1 4 (Sd11_11_btAt s (h1 % Sd11_11_BM s))
def Sd11_11_idx (s : Nat) (zs : List Nat) : Nat := Sd11_11_idxH s (hk 0 zs)
def Sd11_11_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd11_11_CM : Nat → Nat
  | _ => 1
def Sd11_11_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd11_11_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd11_11_cbAt (s b : Nat) : Nat := (Sd11_11_cbT s (b / 64)).getD (b % 64) 0
def Sd11_11_cpAt (s i : Nat) : Nat := (Sd11_11_cpT s (i / 64)).getD (i % 64) 0
def Sd11_11_cvAt (k : Nat) : Nat :=
  let e := (Sd11_11_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd11_11_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd11_11_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd11_11_cpAt s) (fun k => Sd11_11_checkCutByIdx s ws (Sd11_11_cvAt k)) (h1 / Sd11_11_CM s) 12
    (Sd11_11_cbAt s (h1 % Sd11_11_CM s)) (Sd11_11_cbAt s (h1 % Sd11_11_CM s + 1))
def Sd11_11_cutHit (s : Nat) (ws : List Nat) : Bool := Sd11_11_cutHitH s (hk 0 ws) ws
theorem Sd11_11_cutHitH_sound {u ys} (h : Sd11_11_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d11_11 Sd11_11_goalM u ys := by
  unfold Sd11_11_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd11_11_checkCutByIdx u ys (Sd11_11_cvAt k) = true := hk1
  unfold Sd11_11_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd11_11_cutHit_sound {u ys} (h : Sd11_11_cutHit u ys = true) : ¬ RunD dom_d11_11 Sd11_11_goalM u ys := Sd11_11_cutHitH_sound h
def Sd11_11_symsG : List (List (Nat × Nat)) := [[((264913582878960 * 18446744073709551616 + 264913582878960), 12), (18446744069414584320, 32)]]
theorem Sd11_11_symsG_ok : Sd11_11_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d11_11 == dom_d11_11) && (applyMoves ms Sd11_11_goalM == Sd11_11_goalM)) = true := by decide +kernel
def Sd11_11_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd11_11_xsG : List Nat := []
def Sd11_11_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd11_11_symsG cz (hk 0 cz)
def Sd11_11_oriC (zs : List Nat) : List Nat := capply dom_d11_11 Sd11_11_goalM (csel (ckeys Sd11_11_xsG Sd11_11_goalM zs) Sd11_11_netG) zs
def Sd11_11_ori (zs : List Nat) : List Nat := Sd11_11_oriP (Sd11_11_oriC zs)
theorem Sd11_11_ori_ok {u ys} (h : RunD dom_d11_11 Sd11_11_goalM u ys) : RunD dom_d11_11 Sd11_11_goalM u (Sd11_11_ori ys) :=
  pickMin_runD 0 (Sd11_11_oriC ys) (capply_runD (csel (ckeys Sd11_11_xsG Sd11_11_goalM ys) Sd11_11_netG) ys h) Sd11_11_symsG (Sd11_11_oriC ys) (hk 0 (Sd11_11_oriC ys)) Sd11_11_symsG_ok (capply_runD (csel (ckeys Sd11_11_xsG Sd11_11_goalM ys) Sd11_11_netG) ys h)
def Sd11_11_Z (s : Nat) := bar dom_d11_11 Sd11_11_goalM Sd11_11_pairsG Sd11_11_r1sG Sd11_11_r2sG Sd11_11_mpG Sd11_11_SD Sd11_11_SS Sd11_11_NN Sd11_11_htAt Sd11_11_idxH Sd11_11_ori 0 Sd11_11_pool6G Sd11_11_cutHitH s
theorem Sd11_11_z0 : ∀ i, 0 ≤ i → i < 0 → Sd11_11_Z 0 i = true := by omega
theorem Sd11_11_z1 : ∀ i, 0 ≤ i → i < 0 → Sd11_11_Z 1 i = true := by omega
theorem Sd11_11_z2 : ∀ i, 0 ≤ i → i < 0 → Sd11_11_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd11_11_z3 : ∀ i, 0 ≤ i → i < 1 → Sd11_11_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd11_11_Z 3) 1 0 = true)
theorem Sd11_11_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd11_11_NN s, Sd11_11_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd11_11_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd11_11_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd11_11_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd11_11_z3 i (Nat.zero_le i) hi
def Sd11_11_RootG (s : Nat) : Bool :=
  scr dom_d11_11 Sd11_11_goalM s Sd11_11_pool6G Sd11_11_xsM || Sd11_11_cutHit s (Sd11_11_ori Sd11_11_xsM) || found Sd11_11_SS Sd11_11_NN Sd11_11_idx s (Sd11_11_ori Sd11_11_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd11_11_rootChecked : span Sd11_11_RootG 1 3 = true := by decide +kernel
theorem Sd11_11_proper_failG : ∀ zs ∈ Sd11_11_xsM.sublists, zs ≠ Sd11_11_xsM → unorientedCov Sd11_11_pairsG zs = false := by decide +kernel
theorem Sd11_11_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d11_11 Sd11_11_goalM s Sd11_11_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd11_11_rootChecked s hmin (by omega)
  unfold Sd11_11_RootG at hr
  rw [scr_no Sd11_11_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd11_11_cutHit_sound hcut (Sd11_11_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd11_11_SD_eq (by decide +kernel) Sd11_11_ori_ok Sd11_11_cutHitH_sound Sd11_11_checked s hs _ hf.1 (Run.perm hf.2 (Sd11_11_ori_ok h))
theorem Sd11_11_noCircuit : Lower dom_d11_11 roots_d11_11 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd11_11_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd11_11_proper_failG Sd11_11_noRunFull
theorem low_d11_11 : Lower dom_d11_11 roots_d11_11 goalT 4 := Sd11_11_noCircuit

def dom_d3_3 : Nat := (9838263505978427528 * 18446744073709551616 + 9838263505978427528)
set_option maxRecDepth 100000 in
def roots_d3_3 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d3_3 : Lower dom_d3_3 roots_d3_3 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9799982325021313024 * 18446744073709551616 + 9799982325021313024), 99, 107)] (by decide +kernel) (by decide +kernel) low_d11_11

def dom_d81_65 : Nat := (187647121205930 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d81_65 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def isoMv_d81_65 : List (Nat × Nat) := [((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), ((723401728380766730 * 18446744073709551616 + 723401728380766730), 3), (12297829382473034410, 63), ((187647121205930 * 18446744073709551616 + 187647121205930), 15), ((4278255360 * 18446744073709551616 + 4278255360), 24)]
theorem lowT_d81_65 : Lower dom_d19_18 roots_d19_18 (applyMoves isoMv_d81_65 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d19_18
theorem low_d81_65 : Lower dom_d81_65 roots_d81_65 goalT 4 :=
  lower_iso isoMv_d81_65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d81_65

def dom_d17_1 : Nat := (187647121205930 * 18446744073709551616 + 187647121205930)
set_option maxRecDepth 100000 in
def roots_d17_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d17_1 : Lower dom_d17_1 roots_d17_1 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((187647121205930 * 18446744073709551616 + 0), 7, 71)] (by decide +kernel) (by decide +kernel) low_d81_65

def dom_d1_1 : Nat := (12297829382473034410 * 18446744073709551616 + 12297829382473034410)
set_option maxRecDepth 100000 in
def roots_d1_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd1_1_pairsG : List (Nat × Nat) := [(7, 71), (13, 77), (15, 79), (17, 49), (19, 51), (21, 53), (23, 55), (23, 87), (25, 57), (27, 59), (29, 61), (29, 93), (31, 63), (31, 95), (33, 49), (35, 51), (37, 53), (39, 55), (39, 103), (41, 57), (41, 105), (43, 59), (43, 107), (45, 61), (45, 109), (47, 63), (47, 111), (67, 71), (69, 71), (69, 77), (73, 77), (73, 105), (75, 79), (75, 107), (81, 113), (83, 87), (83, 115), (85, 87), (85, 93), (85, 117), (89, 93), (89, 121), (91, 95), (91, 123), (97, 105), (97, 113), (99, 103), (99, 107), (99, 115), (101, 103), (101, 109), (101, 117)]
set_option maxRecDepth 100000 in
def Sd1_1_r1sG : List Nat := [7, 13, 15, 17, 19, 21, 23, 23, 25, 27, 29, 29, 31, 31, 33, 35, 37, 39, 39, 41, 41, 43, 43, 45, 45, 47, 47, 67, 69, 69, 73, 73, 75, 75, 81, 83, 83, 85, 85, 85, 89, 89, 91, 91, 97, 97, 99, 99, 99, 101, 101, 101]
set_option maxRecDepth 100000 in
def Sd1_1_r2sG : List Nat := [71, 77, 79, 49, 51, 53, 55, 87, 57, 59, 61, 93, 63, 95, 49, 51, 53, 55, 103, 57, 105, 59, 107, 61, 109, 63, 111, 71, 71, 77, 77, 105, 79, 107, 113, 87, 115, 87, 93, 117, 93, 121, 95, 123, 105, 113, 103, 107, 115, 103, 109, 117]
def Sd1_1_mpG : Nat := 2 ^ 52 - 1
set_option maxRecDepth 100000 in
def Sd1_1_pool6G : List Nat := []
def Sd1_1_xsM : List Nat := roots_d1_1.map (· &&& dom_d1_1)
def Sd1_1_goalM : Nat := goalT &&& dom_d1_1
def Sd1_1_NN : Nat → Nat
  | 6 => 1
  | _ => 0
def Sd1_1_dictT : Nat → List Nat
  | 0 => [(9838263505978427528 * 18446744073709551616 + 9838263505978427528), (11574427654092267680 * 18446744073709551616 + 11574427654092267680), (12249977906276641280 * 18446744073709551616 + 12249977906276641280), (12297641735351828480 * 18446744073709551616 + 12297641735351828480), (12297829379609722880 * 18446744073709551616 + 12297829379609722880), (12297829382473034410 * 18446744073709551616 + 0)]
  | _ => []
def Sd1_1_wireAt (i : Nat) : Nat := (Sd1_1_dictT (i / 64)).getD (i % 64) 0
def Sd1_1_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4, 5]]
  | _ => []
def Sd1_1_stT : Nat → Nat → List (List Nat)
  | 6 => Sd1_1_stT_L6
  | _ => fun _ => []
def Sd1_1_SS (s j : Nat) : List Nat := ((Sd1_1_stT s (j / 64)).getD (j % 64) []).map Sd1_1_wireAt
def Sd1_1_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd1_1_SS s j).map (fun w => (w, projBit Sd1_1_r1sG w, projBit Sd1_1_r2sG w))
theorem Sd1_1_SD_eq (s j : Nat) :
    Sd1_1_SD s j = (Sd1_1_SS s j).map (fun w => (w, projBit Sd1_1_r1sG w, projBit Sd1_1_r2sG w)) := rfl
def Sd1_1_htAt (s i : Nat) : Nat := hk 0 (Sd1_1_SS s i)
def Sd1_1_BM : Nat → Nat
  | 6 => 2
  | _ => 1
def Sd1_1_btT_L6 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd1_1_btT : Nat → Nat → List Nat
  | 6 => Sd1_1_btT_L6
  | _ => fun _ => []
def Sd1_1_btAt (s b : Nat) : Nat := (Sd1_1_btT s (b / 64)).getD (b % 64) 0
def Sd1_1_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd1_1_htAt s) (Sd1_1_NN s) h1 4 (Sd1_1_btAt s (h1 % Sd1_1_BM s))
def Sd1_1_idx (s : Nat) (zs : List Nat) : Nat := Sd1_1_idxH s (hk 0 zs)
def Sd1_1_hdT : Nat → List (Nat × Nat)
  | 0 => [(1, 0), (0, 0), (3, 0), (2, 0)]
  | _ => []
def Sd1_1_CM : Nat → Nat
  | 5 => 4
  | _ => 1
def Sd1_1_cpT_L5 : Nat → List Nat
  | 0 => [41086982815747, 2016259407872, 59954680496131, 5980338716673, 14787021766657, 17994642096130, 39768797544449]
  | _ => []
def Sd1_1_cpT : Nat → Nat → List Nat
  | 5 => Sd1_1_cpT_L5
  | _ => fun _ => []
def Sd1_1_cbT_L5 : Nat → List Nat
  | 0 => [0, 1, 1, 3, 7]
  | _ => []
def Sd1_1_cbT : Nat → Nat → List Nat
  | 5 => Sd1_1_cbT_L5
  | _ => fun _ => []
def Sd1_1_cbAt (s b : Nat) : Nat := (Sd1_1_cbT s (b / 64)).getD (b % 64) 0
def Sd1_1_cpAt (s i : Nat) : Nat := (Sd1_1_cpT s (i / 64)).getD (i % 64) 0
def Sd1_1_cvAt (k : Nat) : Nat :=
  let e := (Sd1_1_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd1_1_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d3_1 roots_d3_1 5 s ws hint
  | 1 => checkCutEntry dom_d3_3 roots_d3_3 5 s ws hint
  | 2 => checkCutEntry dom_d65_65 roots_d65_65 5 s ws hint
  | 3 => checkCutEntry dom_d17_1 roots_d17_1 5 s ws hint
  | _ => false
def Sd1_1_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd1_1_cpAt s) (fun k => Sd1_1_checkCutByIdx s ws (Sd1_1_cvAt k)) (h1 / Sd1_1_CM s) 12
    (Sd1_1_cbAt s (h1 % Sd1_1_CM s)) (Sd1_1_cbAt s (h1 % Sd1_1_CM s + 1))
def Sd1_1_cutHit (s : Nat) (ws : List Nat) : Bool := Sd1_1_cutHitH s (hk 0 ws) ws
theorem Sd1_1_cutHitH_sound {u ys} (h : Sd1_1_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d1_1 Sd1_1_goalM u ys := by
  unfold Sd1_1_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd1_1_checkCutByIdx u ys (Sd1_1_cvAt k) = true := hk1
  unfold Sd1_1_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d3_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d3_3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d65_65 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d17_1 _ hc
  · contradiction
theorem Sd1_1_cutHit_sound {u ys} (h : Sd1_1_cutHit u ys = true) : ¬ RunD dom_d1_1 Sd1_1_goalM u ys := Sd1_1_cutHitH_sound h
def Sd1_1_symsG : List (List (Nat × Nat)) := []
theorem Sd1_1_symsG_ok : Sd1_1_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d1_1 == dom_d1_1) && (applyMoves ms Sd1_1_goalM == Sd1_1_goalM)) = true := by decide +kernel
def Sd1_1_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd1_1_xsG : List Nat := []
def Sd1_1_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd1_1_symsG cz (hk 0 cz)
def Sd1_1_oriC (zs : List Nat) : List Nat := capply dom_d1_1 Sd1_1_goalM (csel (ckeys Sd1_1_xsG Sd1_1_goalM zs) Sd1_1_netG) zs
def Sd1_1_ori (zs : List Nat) : List Nat := Sd1_1_oriP (Sd1_1_oriC zs)
theorem Sd1_1_ori_ok {u ys} (h : RunD dom_d1_1 Sd1_1_goalM u ys) : RunD dom_d1_1 Sd1_1_goalM u (Sd1_1_ori ys) :=
  pickMin_runD 0 (Sd1_1_oriC ys) (capply_runD (csel (ckeys Sd1_1_xsG Sd1_1_goalM ys) Sd1_1_netG) ys h) Sd1_1_symsG (Sd1_1_oriC ys) (hk 0 (Sd1_1_oriC ys)) Sd1_1_symsG_ok (capply_runD (csel (ckeys Sd1_1_xsG Sd1_1_goalM ys) Sd1_1_netG) ys h)
def Sd1_1_Z (s : Nat) := bar dom_d1_1 Sd1_1_goalM Sd1_1_pairsG Sd1_1_r1sG Sd1_1_r2sG Sd1_1_mpG Sd1_1_SD Sd1_1_SS Sd1_1_NN Sd1_1_htAt Sd1_1_idxH Sd1_1_ori 0 Sd1_1_pool6G Sd1_1_cutHitH s
theorem Sd1_1_z0 : ∀ i, 0 ≤ i → i < 0 → Sd1_1_Z 0 i = true := by omega
theorem Sd1_1_z1 : ∀ i, 0 ≤ i → i < 0 → Sd1_1_Z 1 i = true := by omega
theorem Sd1_1_z2 : ∀ i, 0 ≤ i → i < 0 → Sd1_1_Z 2 i = true := by omega
theorem Sd1_1_z3 : ∀ i, 0 ≤ i → i < 0 → Sd1_1_Z 3 i = true := by omega
theorem Sd1_1_z4 : ∀ i, 0 ≤ i → i < 0 → Sd1_1_Z 4 i = true := by omega
theorem Sd1_1_z5 : ∀ i, 0 ≤ i → i < 0 → Sd1_1_Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd1_1_z6 : ∀ i, 0 ≤ i → i < 1 → Sd1_1_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd1_1_Z 6) 1 0 = true)
theorem Sd1_1_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd1_1_NN s, Sd1_1_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd1_1_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_1_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_1_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_1_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_1_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_1_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_1_z6 i (Nat.zero_le i) hi
def Sd1_1_RootG (s : Nat) : Bool :=
  scr dom_d1_1 Sd1_1_goalM s Sd1_1_pool6G Sd1_1_xsM || Sd1_1_cutHit s (Sd1_1_ori Sd1_1_xsM) || found Sd1_1_SS Sd1_1_NN Sd1_1_idx s (Sd1_1_ori Sd1_1_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd1_1_rootChecked : span Sd1_1_RootG 2 5 = true := by decide +kernel
theorem Sd1_1_proper_failG : ∀ zs ∈ Sd1_1_xsM.sublists, zs ≠ Sd1_1_xsM → unorientedCov Sd1_1_pairsG zs = false := by decide +kernel
theorem Sd1_1_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d1_1 Sd1_1_goalM s Sd1_1_xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok Sd1_1_rootChecked s hmin (by omega)
  unfold Sd1_1_RootG at hr
  rw [scr_no Sd1_1_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd1_1_cutHit_sound hcut (Sd1_1_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd1_1_SD_eq (by decide +kernel) Sd1_1_ori_ok Sd1_1_cutHitH_sound Sd1_1_checked s hs _ hf.1 (Run.perm hf.2 (Sd1_1_ori_ok h))
theorem Sd1_1_noCircuit : Lower dom_d1_1 roots_d1_1 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd1_1_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd1_1_proper_failG Sd1_1_noRunFull
theorem low_d1_1 : Lower dom_d1_1 roots_d1_1 goalT 7 := Sd1_1_noCircuit

def dom_d3_0 : Nat := (1229782938247303441 * 18446744073709551616 + 1229782938247303441)
set_option maxRecDepth 100000 in
def roots_d3_0 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d3_0 : Lower dom_d3_0 roots_d3_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1224997790627664128 * 18446744073709551616 + 1224997790627664128), 48, 56)] (by decide +kernel) (by decide +kernel) low_d11_8

def dom_d38_32 : Nat := (217020518463700992 * 18446744073709551616 + 217020518463700992)
set_option maxRecDepth 100000 in
def roots_d38_32 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def isoMv_d38_32 : List (Nat × Nat) := [((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), ((264913582878960 * 18446744073709551616 + 264913582878960), 12), (18446744069414584320, 32)]
theorem lowT_d38_32 : Lower dom_d81_64 roots_d81_64 (applyMoves isoMv_d38_32 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d81_64
theorem low_d38_32 : Lower dom_d38_32 roots_d38_32 goalT 4 :=
  lower_iso isoMv_d38_32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d38_32

def dom_d6_0 : Nat := (217020518514230019 * 18446744073709551616 + 217020518514230019)
set_option maxRecDepth 100000 in
def roots_d6_0 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d6_0 : Lower dom_d6_0 roots_d6_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((217020518463700992 * 18446744073709551616 + 217020518463700992), 17, 49)] (by decide +kernel) (by decide +kernel) low_d38_32

def dom_d2_0 : Nat := (3689348814741910323 * 18446744073709551616 + 3689348814741910323)
set_option maxRecDepth 100000 in
def roots_d2_0 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd2_0_pairsG : List (Nat × Nat) := [(12, 76), (13, 77), (17, 49), (21, 53), (24, 56), (25, 57), (28, 60), (28, 92), (29, 61), (29, 93), (33, 49), (37, 53), (40, 56), (40, 104), (41, 57), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (48, 49), (48, 56), (52, 53), (52, 60), (68, 76), (69, 77), (72, 76), (72, 104), (73, 77), (73, 105), (81, 113), (84, 92), (85, 93), (85, 117), (88, 92), (88, 120), (89, 93), (89, 121), (96, 104), (97, 105), (97, 113), (100, 108), (101, 109), (101, 117), (112, 113), (112, 120), (116, 117), (116, 124)]
set_option maxRecDepth 100000 in
def Sd2_0_r1sG : List Nat := [12, 13, 17, 21, 24, 25, 28, 28, 29, 29, 33, 37, 40, 40, 41, 41, 44, 44, 45, 45, 48, 48, 52, 52, 68, 69, 72, 72, 73, 73, 81, 84, 85, 85, 88, 88, 89, 89, 96, 97, 97, 100, 101, 101, 112, 112, 116, 116]
set_option maxRecDepth 100000 in
def Sd2_0_r2sG : List Nat := [76, 77, 49, 53, 56, 57, 60, 92, 61, 93, 49, 53, 56, 104, 57, 105, 60, 108, 61, 109, 49, 56, 53, 60, 76, 77, 76, 104, 77, 105, 113, 92, 93, 117, 92, 120, 93, 121, 104, 105, 113, 108, 109, 117, 113, 120, 117, 124]
def Sd2_0_mpG : Nat := 2 ^ 48 - 1
set_option maxRecDepth 100000 in
def Sd2_0_pool6G : List Nat := []
def Sd2_0_xsM : List Nat := roots_d2_0.map (· &&& dom_d2_0)
def Sd2_0_goalM : Nat := goalT &&& dom_d2_0
def Sd2_0_NN : Nat → Nat
  | 6 => 1
  | _ => 0
def Sd2_0_dictT : Nat → List Nat
  | 0 => [(2459565876494606882 * 18446744073709551616 + 2459565876494606882), (3472328296227680304 * 18446744073709551616 + 3472328296227680304), (3674993371882992384 * 18446744073709551616 + 3674993371882992384), (3689292520605548544 * 18446744073709551616 + 3689292520605548544), (3689348813882916864 * 18446744073709551616 + 3689348813882916864), (3689348814741910323 * 18446744073709551616 + 0)]
  | _ => []
def Sd2_0_wireAt (i : Nat) : Nat := (Sd2_0_dictT (i / 64)).getD (i % 64) 0
def Sd2_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4, 5]]
  | _ => []
def Sd2_0_stT : Nat → Nat → List (List Nat)
  | 6 => Sd2_0_stT_L6
  | _ => fun _ => []
def Sd2_0_SS (s j : Nat) : List Nat := ((Sd2_0_stT s (j / 64)).getD (j % 64) []).map Sd2_0_wireAt
def Sd2_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd2_0_SS s j).map (fun w => (w, projBit Sd2_0_r1sG w, projBit Sd2_0_r2sG w))
theorem Sd2_0_SD_eq (s j : Nat) :
    Sd2_0_SD s j = (Sd2_0_SS s j).map (fun w => (w, projBit Sd2_0_r1sG w, projBit Sd2_0_r2sG w)) := rfl
def Sd2_0_htAt (s i : Nat) : Nat := hk 0 (Sd2_0_SS s i)
def Sd2_0_BM : Nat → Nat
  | 6 => 2
  | _ => 1
def Sd2_0_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd2_0_btT : Nat → Nat → List Nat
  | 6 => Sd2_0_btT_L6
  | _ => fun _ => []
def Sd2_0_btAt (s b : Nat) : Nat := (Sd2_0_btT s (b / 64)).getD (b % 64) 0
def Sd2_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd2_0_htAt s) (Sd2_0_NN s) h1 4 (Sd2_0_btAt s (h1 % Sd2_0_BM s))
def Sd2_0_idx (s : Nat) (zs : List Nat) : Nat := Sd2_0_idxH s (hk 0 zs)
def Sd2_0_hdT : Nat → List (Nat × Nat)
  | 0 => [(1, 0), (3, 0), (2, 0), (0, 0)]
  | _ => []
def Sd2_0_CM : Nat → Nat
  | 5 => 3
  | _ => 1
def Sd2_0_cpT_L5 : Nat → List Nat
  | 0 => [12049937661952, 64072667824131, 19140412899329, 29786384695298, 71789272760323]
  | _ => []
def Sd2_0_cpT : Nat → Nat → List Nat
  | 5 => Sd2_0_cpT_L5
  | _ => fun _ => []
def Sd2_0_cbT_L5 : Nat → List Nat
  | 0 => [0, 0, 2, 5]
  | _ => []
def Sd2_0_cbT : Nat → Nat → List Nat
  | 5 => Sd2_0_cbT_L5
  | _ => fun _ => []
def Sd2_0_cbAt (s b : Nat) : Nat := (Sd2_0_cbT s (b / 64)).getD (b % 64) 0
def Sd2_0_cpAt (s i : Nat) : Nat := (Sd2_0_cpT s (i / 64)).getD (i % 64) 0
def Sd2_0_cvAt (k : Nat) : Nat :=
  let e := (Sd2_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd2_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d3_0 roots_d3_0 5 s ws hint
  | 1 => checkCutEntry dom_d3_1 roots_d3_1 5 s ws hint
  | 2 => checkCutEntry dom_d6_0 roots_d6_0 5 s ws hint
  | 3 => checkCutEntry dom_d11_8 roots_d11_8 4 s ws hint
  | _ => false
def Sd2_0_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd2_0_cpAt s) (fun k => Sd2_0_checkCutByIdx s ws (Sd2_0_cvAt k)) (h1 / Sd2_0_CM s) 12
    (Sd2_0_cbAt s (h1 % Sd2_0_CM s)) (Sd2_0_cbAt s (h1 % Sd2_0_CM s + 1))
def Sd2_0_cutHit (s : Nat) (ws : List Nat) : Bool := Sd2_0_cutHitH s (hk 0 ws) ws
theorem Sd2_0_cutHitH_sound {u ys} (h : Sd2_0_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d2_0 Sd2_0_goalM u ys := by
  unfold Sd2_0_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd2_0_checkCutByIdx u ys (Sd2_0_cvAt k) = true := hk1
  unfold Sd2_0_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d3_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d3_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d6_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_8 _ hc
  · contradiction
theorem Sd2_0_cutHit_sound {u ys} (h : Sd2_0_cutHit u ys = true) : ¬ RunD dom_d2_0 Sd2_0_goalM u ys := Sd2_0_cutHitH_sound h
def Sd2_0_symsG : List (List (Nat × Nat)) := [[((723401728380766730 * 18446744073709551616 + 723401728380766730), 3), ((4278255360 * 18446744073709551616 + 4278255360), 24), (18446462603027742720, 48)]]
theorem Sd2_0_symsG_ok : Sd2_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d2_0 == dom_d2_0) && (applyMoves ms Sd2_0_goalM == Sd2_0_goalM)) = true := by decide +kernel
def Sd2_0_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd2_0_xsG : List Nat := []
def Sd2_0_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd2_0_symsG cz (hk 0 cz)
def Sd2_0_oriC (zs : List Nat) : List Nat := capply dom_d2_0 Sd2_0_goalM (csel (ckeys Sd2_0_xsG Sd2_0_goalM zs) Sd2_0_netG) zs
def Sd2_0_ori (zs : List Nat) : List Nat := Sd2_0_oriP (Sd2_0_oriC zs)
theorem Sd2_0_ori_ok {u ys} (h : RunD dom_d2_0 Sd2_0_goalM u ys) : RunD dom_d2_0 Sd2_0_goalM u (Sd2_0_ori ys) :=
  pickMin_runD 0 (Sd2_0_oriC ys) (capply_runD (csel (ckeys Sd2_0_xsG Sd2_0_goalM ys) Sd2_0_netG) ys h) Sd2_0_symsG (Sd2_0_oriC ys) (hk 0 (Sd2_0_oriC ys)) Sd2_0_symsG_ok (capply_runD (csel (ckeys Sd2_0_xsG Sd2_0_goalM ys) Sd2_0_netG) ys h)
def Sd2_0_Z (s : Nat) := bar dom_d2_0 Sd2_0_goalM Sd2_0_pairsG Sd2_0_r1sG Sd2_0_r2sG Sd2_0_mpG Sd2_0_SD Sd2_0_SS Sd2_0_NN Sd2_0_htAt Sd2_0_idxH Sd2_0_ori 0 Sd2_0_pool6G Sd2_0_cutHitH s
theorem Sd2_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd2_0_Z 0 i = true := by omega
theorem Sd2_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd2_0_Z 1 i = true := by omega
theorem Sd2_0_z2 : ∀ i, 0 ≤ i → i < 0 → Sd2_0_Z 2 i = true := by omega
theorem Sd2_0_z3 : ∀ i, 0 ≤ i → i < 0 → Sd2_0_Z 3 i = true := by omega
theorem Sd2_0_z4 : ∀ i, 0 ≤ i → i < 0 → Sd2_0_Z 4 i = true := by omega
theorem Sd2_0_z5 : ∀ i, 0 ≤ i → i < 0 → Sd2_0_Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd2_0_z6 : ∀ i, 0 ≤ i → i < 1 → Sd2_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd2_0_Z 6) 1 0 = true)
theorem Sd2_0_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd2_0_NN s, Sd2_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd2_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd2_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd2_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd2_0_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd2_0_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd2_0_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd2_0_z6 i (Nat.zero_le i) hi
def Sd2_0_RootG (s : Nat) : Bool :=
  scr dom_d2_0 Sd2_0_goalM s Sd2_0_pool6G Sd2_0_xsM || Sd2_0_cutHit s (Sd2_0_ori Sd2_0_xsM) || found Sd2_0_SS Sd2_0_NN Sd2_0_idx s (Sd2_0_ori Sd2_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd2_0_rootChecked : span Sd2_0_RootG 2 5 = true := by decide +kernel
theorem Sd2_0_proper_failG : ∀ zs ∈ Sd2_0_xsM.sublists, zs ≠ Sd2_0_xsM → unorientedCov Sd2_0_pairsG zs = false := by decide +kernel
theorem Sd2_0_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d2_0 Sd2_0_goalM s Sd2_0_xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok Sd2_0_rootChecked s hmin (by omega)
  unfold Sd2_0_RootG at hr
  rw [scr_no Sd2_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd2_0_cutHit_sound hcut (Sd2_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd2_0_SD_eq (by decide +kernel) Sd2_0_ori_ok Sd2_0_cutHitH_sound Sd2_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd2_0_ori_ok h))
theorem Sd2_0_noCircuit : Lower dom_d2_0 roots_d2_0 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd2_0_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd2_0_proper_failG Sd2_0_noRunFull
theorem low_d2_0 : Lower dom_d2_0 roots_d2_0 goalT 7 := Sd2_0_noCircuit

def dom_d37_32 : Nat := (361700864106168320 * 18446744073709551616 + 361700864106168320)
set_option maxRecDepth 100000 in
def roots_d37_32 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d37_32 : Lower dom_d37_32 roots_d37_32 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((289360691284934656 * 18446744073709551616 + 289360691284934656), 112, 114)] (by decide +kernel) (by decide +kernel) low_d39_34

def dom_d36_32 : Nat := (1085102592318504960 * 18446744073709551616 + 1085102592318504960)
set_option maxRecDepth 100000 in
def roots_d36_32 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d36_32 : Lower dom_d36_32 roots_d36_32 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((723401728212336640 * 18446744073709551616 + 723401728212336640), 48, 49)] (by decide +kernel) (by decide +kernel) low_d37_32

def dom_d42_34 : Nat := (57421771422302208 * 18446744073709551616 + 57421771422302208)
set_option maxRecDepth 100000 in
def roots_d42_34 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def isoMv_d42_34 : List (Nat × Nat) := [((723401728380766730 * 18446744073709551616 + 723401728380766730), 3), ((47851476196393130 * 18446744073709551616 + 47851476196393130), 7), (18446462603027742720, 48), ((4294901760 * 18446744073709551616 + 4294901760), 16)]
theorem lowT_d42_34 : Lower dom_d19_18 roots_d19_18 (applyMoves isoMv_d42_34 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d19_18
theorem low_d42_34 : Lower dom_d42_34 roots_d42_34 goalT 4 :=
  lower_iso isoMv_d42_34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d42_34

def dom_d40_32 : Nat := (71777214277877760 * 18446744073709551616 + 71777214277877760)
set_option maxRecDepth 100000 in
def roots_d40_32 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d40_32 : Lower dom_d40_32 roots_d40_32 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((57421771422302208 * 18446744073709551616 + 57421771422302208), 100, 102)] (by decide +kernel) (by decide +kernel) low_d42_34

def dom_d5_4 : Nat := (5787213827046133840 * 18446744073709551616 + 5787213827046133840)
set_option maxRecDepth 100000 in
def roots_d5_4 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d5_4 : Lower dom_d5_4 roots_d5_4 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((5787125522518507520 * 18446744073709551616 + 5787125522518507520), 44, 60)] (by decide +kernel) (by decide +kernel) low_d21_20

def dom_d4_4 : Nat := (17361641481138401520 * 18446744073709551616 + 17361641481138401520)
set_option maxRecDepth 100000 in
def roots_d4_4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d4_4 : Lower dom_d4_4 roots_d4_4 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((11574427654092267680 * 18446744073709551616 + 11574427654092267680), 52, 53)] (by decide +kernel) (by decide +kernel) low_d5_4

def dom_d63_50 : Nat := (1125899906842624 * 18446744073709551616 + 1125899906842624)
set_option maxRecDepth 100000 in
def roots_d63_50 : List Nat := [xs256.getD 6 0]

theorem low_d63_50 : Lower dom_d63_50 roots_d63_50 goalT 0 := fun _ _ _ _ => Nat.zero_le _

def dom_d31_18 : Nat := (1125899907104768 * 18446744073709551616 + 1125899907104768)
set_option maxRecDepth 100000 in
def roots_d31_18 : List Nat := [xs256.getD 5 0, xs256.getD 6 0]

theorem low_d31_18 : Lower dom_d31_18 roots_d31_18 goalT 1 := lower_base (by decide +kernel)

def dom_d15_2 : Nat := (1125917086973956 * 18446744073709551616 + 1125917086973956)
set_option maxRecDepth 100000 in
def roots_d15_2 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d15_2 : Lower dom_d15_2 roots_d15_2 goalT 2 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1125899907104768 * 18446744073709551616 + 1125899907104768), 98, 114)] (by decide +kernel) (by decide +kernel) low_d31_18

def dom_d13_0 : Nat := (1407396358717445 * 18446744073709551616 + 1407396358717445)
set_option maxRecDepth 100000 in
def roots_d13_0 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d13_0 : Lower dom_d13_0 roots_d13_0 goalT 3 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1125917086973956 * 18446744073709551616 + 1125917086973956), 112, 114)] (by decide +kernel) (by decide +kernel) low_d15_2

def dom_d111_33 : Nat := 562958543355904
set_option maxRecDepth 100000 in
def roots_d111_33 : List Nat := [xs256.getD 4 0]

theorem low_d111_33 : Lower dom_d111_33 roots_d111_33 goalT 0 := fun _ _ _ _ => Nat.zero_le _

def dom_d39_33 : Nat := (144680345642467328 * 18446744073709551616 + 144680345642467328)
set_option maxRecDepth 100000 in
def roots_d39_33 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d39_33 : Lower dom_d39_33 roots_d39_33 goalT 2 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((144117387099111424 * 18446744073709551616 + 144117387099111424), 97, 105), ((144680345642467328 * 18446744073709551616 + 0), 41, 105)] (by decide +kernel) (by decide +kernel) low_d111_33

def dom_d33_33 : Nat := (12297829379609722880 * 18446744073709551616 + 12297829379609722880)
set_option maxRecDepth 100000 in
def roots_d33_33 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d33_33 : Lower dom_d33_33 roots_d33_33 goalT 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9838263503687778304 * 18446744073709551616 + 9838263503687778304), 101, 103), ((11574427651397386240 * 18446744073709551616 + 11574427651397386240), 99, 103)] (by decide +kernel) (by decide +kernel) low_d39_33

def dom_d63_40 : Nat := (1099511627776 * 18446744073709551616 + 1099511627776)
set_option maxRecDepth 100000 in
def roots_d63_40 : List Nat := [xs256.getD 6 0]

theorem low_d63_40 : Lower dom_d63_40 roots_d63_40 goalT 0 := fun _ _ _ _ => Nat.zero_le _

def dom_d31_8 : Nat := (1099511628032 * 18446744073709551616 + 1099511628032)
set_option maxRecDepth 100000 in
def roots_d31_8 : List Nat := [xs256.getD 5 0, xs256.getD 6 0]

theorem low_d31_8 : Lower dom_d31_8 roots_d31_8 goalT 1 := lower_base (by decide +kernel)

def dom_d119_68 : Nat := (4112 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d119_68 : List Nat := [xs256.getD 3 0]

theorem low_d119_68 : Lower dom_d119_68 roots_d119_68 goalT 0 := fun _ _ _ _ => Nat.zero_le _

def dom_d117_68 : Nat := (20560 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d117_68 : List Nat := [xs256.getD 1 0, xs256.getD 3 0]

theorem low_d117_68 : Lower dom_d117_68 roots_d117_68 goalT 1 := lower_base (by decide +kernel)

def dom_d68_68 : Nat := (17361641481138401520 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d68_68 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d68_68 : Lower dom_d68_68 roots_d68_68 goalT 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((11574427654092267680 * 18446744073709551616 + 0), 116, 117), ((17361376567555522560 * 18446744073709551616 + 0), 101, 117), ((17361641477096079360 * 18446744073709551616 + 0), 85, 117)] (by decide +kernel) (by decide +kernel) low_d117_68

def dom_d37_36 : Nat := (5787213825698693120 * 18446744073709551616 + 5787213825698693120)
set_option maxRecDepth 100000 in
def roots_d37_36 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def isoMv_d37_36 : List (Nat × Nat) := [((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((4278255360 * 18446744073709551616 + 4278255360), 24), ((280375465148160 * 18446744073709551616 + 280375465148160), 8)]
theorem lowT_d37_36 : Lower dom_d19_18 roots_d19_18 (applyMoves isoMv_d37_36 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d19_18
theorem low_d37_36 : Lower dom_d37_36 roots_d37_36 goalT 4 :=
  lower_iso isoMv_d37_36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d37_36

def dom_d36_36 : Nat := (17361641477096079360 * 18446744073709551616 + 17361641477096079360)
set_option maxRecDepth 100000 in
def roots_d36_36 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d36_36 : Lower dom_d36_36 roots_d36_36 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((11574427651397386240 * 18446744073709551616 + 11574427651397386240), 52, 53)] (by decide +kernel) (by decide +kernel) low_d37_36

def dom_d95_74 : Nat := (4398046512128 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d95_74 : List Nat := [xs256.getD 5 0]

theorem low_d95_74 : Lower dom_d95_74 roots_d95_74 goalT 0 := fun _ _ _ _ => Nat.zero_le _

def dom_d87_66 : Nat := (4415226381316 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d87_66 : List Nat := [xs256.getD 3 0, xs256.getD 5 0]

theorem low_d87_66 : Lower dom_d87_66 roots_d87_66 goalT 1 := lower_base (by decide +kernel)

def dom_d83_66 : Nat := (75058848482372 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d83_66 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

theorem low_d83_66 : Lower dom_d83_66 roots_d83_66 goalT 2 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((70643622101056 * 18446744073709551616 + 0), 66, 70)] (by decide +kernel) (by decide +kernel) low_d87_66

def dom_d95_72 : Nat := (1099511628032 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d95_72 : List Nat := [xs256.getD 5 0]

theorem low_d95_72 : Lower dom_d95_72 roots_d95_72 goalT 0 := fun _ _ _ _ => Nat.zero_le _

def dom_d87_64 : Nat := (1103806595329 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d87_64 : List Nat := [xs256.getD 3 0, xs256.getD 5 0]

theorem low_d87_64 : Lower dom_d87_64 roots_d87_64 goalT 1 := lower_base (by decide +kernel)

def dom_d69_64 : Nat := (361700864190383365 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d69_64 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d69_64 : Lower dom_d69_64 roots_d69_64 goalT 3 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((289360691352306692 * 18446744073709551616 + 0), 112, 114), ((361695345157406720 * 18446744073709551616 + 0), 98, 114)] (by decide +kernel) (by decide +kernel) low_d87_64

def dom_d68_64 : Nat := (1085102592571150095 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d68_64 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d68_64 : Lower dom_d68_64 roots_d68_64 goalT 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((723401728380766730 * 18446744073709551616 + 0), 112, 113)] (by decide +kernel) (by decide +kernel) low_d69_64

def dom_d125_68 : Nat := (80 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d125_68 : List Nat := [xs256.getD 1 0]

theorem low_d125_68 : Lower dom_d125_68 roots_d125_68 goalT 0 := fun _ _ _ _ => Nat.zero_le _

def dom_d76_68 : Nat := (67555025218437360 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d76_68 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d76_68 : Lower dom_d76_68 roots_d76_68 goalT 3 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((45036683478958240 * 18446744073709551616 + 0), 116, 117), ((67553994426286080 * 18446744073709551616 + 0), 101, 117), ((67555025202708480 * 18446744073709551616 + 0), 85, 117)] (by decide +kernel) (by decide +kernel) low_d125_68

def dom_127 : Nat := (18446744073709551615 * 18446744073709551616 + 18446744073709551615)
set_option maxRecDepth 100000 in
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def S127_pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (12, 76), (13, 77), (14, 78), (15, 79), (17, 49), (19, 51), (21, 53), (22, 86), (23, 55), (23, 87), (24, 56), (25, 57), (26, 58), (27, 59), (28, 60), (28, 92), (33, 49), (35, 51), (37, 53), (39, 55), (40, 56), (41, 57), (42, 58), (43, 59), (44, 60), (45, 61), (48, 49), (48, 56), (50, 51), (50, 58), (52, 53), (52, 60), (54, 55), (54, 62), (66, 70), (67, 71), (68, 70), (68, 76), (69, 71), (69, 77), (72, 76), (73, 77), (74, 78), (75, 79), (82, 86), (83, 87), (84, 86), (84, 92), (85, 87), (85, 93), (88, 92), (89, 93), (96, 104), (97, 105), (100, 102), (101, 103), (112, 113), (112, 114), (116, 117), (116, 118)]
set_option maxRecDepth 100000 in
def S127_r1sG : List Nat := [6, 7, 12, 13, 14, 15, 17, 19, 21, 22, 23, 23, 24, 25, 26, 27, 28, 28, 33, 35, 37, 39, 40, 41, 42, 43, 44, 45, 48, 48, 50, 50, 52, 52, 54, 54, 66, 67, 68, 68, 69, 69, 72, 73, 74, 75, 82, 83, 84, 84, 85, 85, 88, 89, 96, 97, 100, 101, 112, 112, 116, 116]
set_option maxRecDepth 100000 in
def S127_r2sG : List Nat := [70, 71, 76, 77, 78, 79, 49, 51, 53, 86, 55, 87, 56, 57, 58, 59, 60, 92, 49, 51, 53, 55, 56, 57, 58, 59, 60, 61, 49, 56, 51, 58, 53, 60, 55, 62, 70, 71, 70, 76, 71, 77, 76, 77, 78, 79, 86, 87, 86, 92, 87, 93, 92, 93, 104, 105, 102, 103, 113, 114, 117, 118]
def S127_mpG : Nat := 2 ^ 62 - 1
set_option maxRecDepth 100000 in
def S127_pool6G : List Nat := [80648134680141, 80466669105513, 50681409457996, 98223273241164, 26707020375912, 99189625878092, 107852591418694, 51866803726392, 91389578144598, 72921906630002, 49594763208825, 47640585780328, 47335358285416, 72950795417970, 111468551419953, 57378135960117, 72921622395250, 80573844173672, 127669604480348, 59795028654194, 45445709968177, 32264317650744, 96890945957481, 47778884245096, 49599950121528, 107817087880262, 52111748788855, 44174161836136, 41980711823208, 55053314241394, 45441666668140, 92492967079756, 50968869562730, 51003380939378, 15625884622151, 99382677687608, 41164181369137, 108179042873704, 109045720438386, 32229945340469]
def S127_xsM : List Nat := roots_127.map (· &&& dom_127)
def S127_goalM : Nat := goalT &&& dom_127
def S127_NN : Nat → Nat
  | 4 => 6
  | 5 => 24
  | 6 => 86
  | 7 => 75
  | 8 => 21
  | 9 => 1
  | _ => 0
def S127_dictT : Nat → List Nat
  | 0 => [(17361641481138401520 * 18446744073709551616 + 0), (18432388630850633676 * 18446744073709551616 + 18374966859414961920), (18441677528422547456 * 18446744073709551616 + 18422537230001766400), (18446744069414584320 * 18446744073709551616 + 18446744069414584320), (18441958921796059136 * 18446744073709551616 + 18422818331321958400), (18446462603027742720 * 18446744073709551616 + 18446462603027742720), (18422537230001766400 * 18446744073709551616 + 18422537230001766400), (12297829382473034410 * 18446744073709551616 + 12297829382473034410), (17361641481138401520 * 18446744073709551616 + 17361641481138401520), (18446742978476179200 * 18446744073709551616 + 18446462598732840960), (18422818331321958400 * 18446744073709551616 + 18422818331321958400), (18446727516357980400 * 18446744073709551616 + 18446462598732840960), (18441958926089912302 * 18446744073709551616 + 18422818335611355050), (18374966859414961920 * 18446744073709551616 + 0), (18446462598732840960 * 18446744073709551616 + 18446462598732840960), (14757395258967641292 * 18446744073709551616 + 0), (18374966859414961920 * 18446744073709551616 + 18374966859414961920), (16557351571215 * 18446744073709551616 + 281474976710655), (14757395258967641292 * 18446744073709551616 + 14757395258967641292), (281470681808895 * 18446744073709551616 + 281470681808895), (18446744073709551615 * 18446744073709551616 + 0), (18422818335611355050 * 18446744073709551616 + 18422818335611355050), (14355442858917939 * 18446744073709551616 + 71777214294589695), (18442521884381737200 * 18446744073709551616 + 0), (14757382013086384320 * 18446744073709551616 + 14757170078986272768), (71777214294589695 * 18446744073709551616 + 71777214294589695), (1085102592571150095 * 18446744073709551616 + 1085102592571150095), (281474976710655 * 18446744073709551616 + 281474976710655), (16557351571215 * 18446744073709551616 + 16557351571215), (18422537225712435200 * 18446744073709551616 + 18422537225712435200), 18446744073709551615, (57421771435671756 * 18446744073709551616 + 57421771435671756), (14757382013086384320 * 18446744073709551616 + 14757382013086384320), (18446727516357980400 * 18446744073709551616 + 18446727516357980400), (4294967295 * 18446744073709551616 + 4294967295), (1085102592571150095 * 18446744073709551616 + 0), (18446744073709551615 * 18446744073709551616 + 18446462598732840960), (18442521884381737200 * 18446744073709551616 + 18442521884381737200), (18442521884633399280 * 18446744073709551616 + 0), (18446742978476179200 * 18446744073709551616 + 18446742978476179200), (18446744073709551615 * 18446744073709551616 + 18446744069414584320), (18374966855136706560 * 18446744073709551616 + 18374966855136706560), (18446727516357980400 * 18446744073709551616 + 0), (17348130476094714048 * 18446744073709551616 + 17294086455919964160), (18445336677098516720 * 18446744073709551616 + 18445336677098516720), (23925742387593215 * 18446744073709551616 + 23925742387593215), (18446744073709551615 * 18446744073709551616 + 18422818331321958400), (24206843707785215 * 18446744073709551616 + 24206843707785215), (18374686483949813760 * 18446744073709551616 + 18374686483949813760), (18446744069414584320 * 18446744073709551616 + 0), (18446462603027742720 * 18446744073709551616 + 0), (18442521884633399280 * 18446744073709551616 + 18442521884633399280)]
  | _ => []
def S127_wireAt (i : Nat) : Nat := (S127_dictT (i / 64)).getD (i % 64) 0
def S127_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3], [0, 1, 4, 5], [0, 6, 1, 3], [7, 8, 1, 9], [0, 10, 1, 5], [7, 1, 11]]
  | _ => []
def S127_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 12, 5, 3], [7, 8, 13, 1, 14], [15, 8, 13, 6, 3], [15, 0, 16, 10, 5], [17, 7, 18, 16], [19, 7, 0, 1, 3], [8, 1, 4, 5, 20], [7, 15, 8, 16, 9], [15, 8, 13, 10, 5], [7, 18, 0, 16, 9], [8, 10, 1, 5, 20], [18, 16, 21, 11], [8, 1, 2, 3, 20], [0, 21, 1, 5, 3], [22, 7, 0, 5, 3], [7, 18, 16, 23, 14], [7, 24, 16, 11], [7, 15, 16, 11], [25, 7, 18, 11], [19, 18, 0, 16, 10], [7, 0, 1, 14], [8, 6, 1, 3, 20], [15, 0, 16, 6, 3], [26, 7, 1, 14, 20]]
  | _ => []
def S127_stT_L6 : Nat → List (List Nat)
  | 0 => [[27, 7, 18, 0, 16], [25, 18, 8, 10, 5, 20], [28, 7, 18, 16, 14, 20], [18, 8, 16, 10, 14, 20], [18, 0, 16, 21, 14], [18, 8, 16, 29, 3, 20], [7, 18, 16, 14, 11], [18, 0, 16, 6, 3], [15, 8, 16, 6, 3, 20], [30, 25, 7, 18, 8, 14], [25, 7, 15, 0, 5, 3], [25, 26, 7, 18, 14, 20], [7, 15, 8, 13, 16, 14], [31, 25, 7, 0, 5, 3], [7, 32, 16, 14, 33, 20], [18, 8, 16, 29, 20], [7, 18, 16, 11, 20], [7, 15, 0, 16, 14], [7, 18, 16, 23, 5, 3], [18, 0, 16, 10, 5, 20], [34, 7, 8, 1, 5, 20], [7, 18, 16, 5, 11], [35, 7, 18, 16, 14, 20], [27, 25, 7, 18, 8, 20], [7, 8, 1, 14, 3, 20], [25, 18, 8, 21, 14, 20], [34, 18, 8, 16, 6, 20], [7, 18, 8, 16, 9, 20], [25, 18, 8, 6, 3, 20], [25, 7, 18, 8, 14, 36], [30, 18, 8, 16, 10, 5], [7, 18, 16, 37, 14, 20], [26, 18, 16, 10, 5, 20], [7, 18, 8, 16, 38, 14], [7, 8, 1, 14, 20], [25, 7, 18, 14, 33, 20], [22, 7, 8, 5, 3, 20], [30, 26, 7, 18, 16, 14], [25, 7, 18, 0, 14], [18, 0, 13, 21, 5, 3], [25, 7, 15, 8, 14, 20], [7, 18, 8, 16, 39, 36], [31, 25, 7, 8, 14, 20], [18, 0, 16, 6, 3, 20], [19, 18, 0, 16, 21, 3], [18, 8, 16, 6, 40], [7, 0, 16, 1, 5, 3], [7, 18, 16, 33, 3, 36], [7, 18, 41, 16, 14, 33, 20], [7, 18, 0, 13, 16, 14], [18, 8, 13, 10, 5, 20], [26, 7, 1, 5, 3, 20], [27, 26, 7, 18, 16, 20], [15, 0, 16, 21, 5, 3], [18, 0, 16, 6, 5, 3], [26, 18, 16, 21, 14, 20], [19, 18, 8, 16, 10, 20], [26, 18, 16, 6, 3, 20], [7, 18, 16, 14, 42, 3], [7, 43, 1, 5, 3, 20], [7, 18, 16, 11], [7, 18, 16, 33, 36], [30, 18, 8, 16, 6, 3], [26, 7, 18, 16, 14, 36]]
  | 1 => [[19, 7, 15, 0, 16, 3], [18, 16, 10, 44, 5, 20], [18, 0, 16, 10, 5], [15, 8, 16, 10, 5, 20], [7, 18, 16, 14, 42], [26, 7, 15, 16, 14, 20], [8, 1, 12, 5, 3, 20], [7, 18, 8, 41, 14, 39, 20], [8, 21, 1, 5, 3, 20], [45, 18, 8, 16, 5, 20], [7, 18, 16, 5, 42, 3], [18, 8, 13, 6, 3, 20], [19, 7, 8, 1, 3, 20], [25, 18, 0, 21, 5, 3], [7, 8, 13, 1, 5, 3], [18, 8, 16, 10, 5, 46], [47, 18, 8, 16, 3, 20], [25, 7, 18, 0, 14, 20], [19, 25, 7, 18, 0, 3], [7, 8, 16, 1, 14, 20], [15, 8, 13, 21, 5, 3], [7, 0, 1, 5, 3]]
  | _ => []
def S127_stT_L7 : Nat → List (List Nat)
  | 0 => [[7, 18, 8, 16, 14, 3, 36], [19, 26, 7, 18, 16, 3, 20], [19, 25, 7, 18, 8, 3, 20], [26, 18, 16, 21, 5, 3, 20], [18, 8, 16, 21, 14, 20], [25, 18, 8, 21, 5, 3, 20], [19, 7, 18, 0, 16, 3], [19, 7, 18, 8, 16, 40], [7, 18, 8, 13, 16, 14, 20], [18, 0, 16, 21, 5, 3], [18, 8, 16, 21, 5, 40], [34, 25, 7, 18, 8, 5, 20], [18, 8, 16, 21, 14, 3, 20], [30, 19, 7, 18, 8, 16, 3], [7, 18, 0, 13, 16, 5, 3], [7, 15, 8, 13, 16, 5, 3], [30, 18, 8, 16, 21, 5, 3], [7, 18, 16, 5, 33, 3, 20], [7, 18, 8, 16, 14, 39, 20], [7, 18, 16, 14, 33, 20], [30, 34, 7, 18, 8, 16, 5], [26, 7, 18, 16, 14, 20], [25, 26, 7, 18, 5, 3, 20], [25, 7, 18, 8, 14, 20], [19, 7, 18, 0, 16, 3, 20], [18, 0, 16, 21, 5, 3, 20], [18, 8, 16, 10, 5, 20], [7, 18, 0, 16, 14], [25, 7, 18, 0, 5, 3], [25, 7, 18, 8, 5, 40], [7, 18, 8, 16, 14, 39, 3, 20], [7, 18, 16, 14, 33, 3, 20], [25, 7, 18, 8, 14, 3, 20], [30, 26, 7, 18, 16, 5, 3], [30, 7, 18, 8, 16, 14], [30, 25, 7, 18, 8, 5, 3], [18, 8, 16, 10, 5, 3, 20], [7, 18, 8, 41, 16, 14, 20], [7, 18, 0, 48, 16, 5, 3], [18, 8, 16, 6, 5, 3, 20], [19, 7, 15, 8, 16, 3, 20], [15, 8, 16, 21, 5, 3, 20], [30, 7, 18, 8, 16, 14, 3], [7, 18, 0, 16, 14, 20], [25, 7, 18, 0, 5, 3, 20], [34, 7, 15, 8, 16, 5, 20], [25, 7, 18, 8, 16, 14, 20], [7, 18, 8, 16, 14, 33, 20], [7, 8, 1, 5, 3, 20], [25, 7, 18, 0, 16, 5, 3], [26, 7, 15, 16, 5, 3, 20], [7, 15, 8, 16, 14, 20], [25, 7, 15, 8, 5, 3, 20], [7, 18, 8, 16, 14, 49, 20], [7, 18, 16, 37, 5, 3, 20], [7, 15, 0, 16, 5, 3], [7, 18, 8, 16, 38, 5, 3], [31, 25, 7, 8, 5, 3, 20], [7, 8, 16, 1, 5, 3, 20], [7, 15, 8, 16, 14, 3, 20], [18, 8, 13, 21, 5, 3, 20], [7, 18, 8, 16, 14, 36], [18, 8, 16, 6, 3, 20], [7, 18, 0, 16, 50, 5, 3]]
  | 1 => [[7, 18, 8, 16, 51, 14, 20], [27, 7, 18, 8, 16, 20], [19, 18, 8, 16, 21, 3, 20], [7, 18, 8, 16, 38, 5, 3, 20], [26, 7, 18, 16, 14, 5, 20], [25, 7, 18, 8, 14, 5, 20], [7, 18, 0, 16, 14, 5], [27, 7, 18, 8, 16, 3, 20], [34, 19, 7, 18, 8, 16, 20], [35, 7, 18, 16, 5, 3, 20], [34, 18, 8, 16, 21, 5, 20]]
  | _ => []
def S127_stT_L8 : Nat → List (List Nat)
  | 0 => [[7, 18, 8, 16, 51, 5, 3, 20], [25, 7, 18, 8, 16, 5, 3, 20], [7, 18, 8, 16, 5, 49, 3, 20], [7, 18, 8, 16, 5, 40], [26, 7, 18, 16, 5, 3, 20], [30, 7, 18, 8, 16, 5, 3], [7, 18, 8, 41, 16, 5, 3, 20], [7, 18, 8, 13, 16, 5, 3, 20], [7, 18, 0, 16, 5, 3, 20], [7, 18, 8, 16, 14, 3, 20], [7, 18, 8, 16, 14, 20], [25, 7, 18, 8, 5, 3, 20], [7, 18, 8, 48, 16, 5, 3, 20], [7, 15, 8, 16, 5, 3, 20], [34, 7, 18, 8, 16, 5, 20], [7, 18, 8, 16, 14, 5, 3, 20], [7, 18, 8, 16, 50, 5, 3, 20], [7, 18, 8, 16, 14, 5, 20], [7, 18, 0, 16, 5, 3], [18, 8, 16, 21, 5, 3, 20], [19, 7, 18, 8, 16, 3, 20]]
  | _ => []
def S127_stT_L9 : Nat → List (List Nat)
  | 0 => [[7, 18, 8, 16, 5, 3, 20]]
  | _ => []
def S127_stT : Nat → Nat → List (List Nat)
  | 4 => S127_stT_L4
  | 5 => S127_stT_L5
  | 6 => S127_stT_L6
  | 7 => S127_stT_L7
  | 8 => S127_stT_L8
  | 9 => S127_stT_L9
  | _ => fun _ => []
def S127_SS (s j : Nat) : List Nat := ((S127_stT s (j / 64)).getD (j % 64) []).map S127_wireAt
def S127_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (S127_SS s j).map (fun w => (w, projBit S127_r1sG w, projBit S127_r2sG w))
theorem S127_SD_eq (s j : Nat) :
    S127_SD s j = (S127_SS s j).map (fun w => (w, projBit S127_r1sG w, projBit S127_r2sG w)) := rfl
def S127_htAt (s i : Nat) : Nat := hk 0 (S127_SS s i)
def S127_BM : Nat → Nat
  | 4 => 10
  | 5 => 37
  | 6 => 130
  | 7 => 113
  | 8 => 32
  | 9 => 2
  | _ => 1
def S127_btT_L4 : Nat → List Nat
  | 0 => [0, 0, 2, 2, 2, 3, 3, 5, 5, 6]
  | _ => []
def S127_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 2, 2, 3, 4, 7, 7, 8, 8, 9, 11, 12, 12, 14, 14, 14, 14, 14, 14, 15, 16, 16, 16, 16, 18, 18, 19, 20, 20, 20, 20, 20, 21, 21, 22, 23]
  | _ => []
def S127_btT_L6 : Nat → List Nat
  | 0 => [0, 1, 1, 2, 4, 7, 7, 8, 9, 9, 10, 11, 12, 13, 13, 14, 15, 15, 16, 16, 16, 16, 16, 17, 17, 18, 18, 18, 19, 19, 19, 20, 20, 20, 22, 22, 23, 23, 23, 26, 26, 29, 29, 29, 29, 29, 29, 31, 32, 33, 33, 33, 35, 35, 35, 37, 38, 38, 38, 38, 38, 38, 40, 41]
  | 1 => [41, 41, 42, 43, 43, 44, 45, 46, 46, 46, 46, 49, 49, 49, 51, 51, 52, 53, 53, 53, 55, 56, 57, 61, 62, 64, 65, 66, 66, 66, 66, 66, 66, 66, 66, 67, 69, 69, 69, 69, 69, 71, 71, 71, 72, 72, 72, 73, 73, 74, 74, 74, 76, 78, 79, 80, 80, 81, 81, 81, 82, 82, 82, 85]
  | 2 => [85, 85]
  | _ => []
def S127_btT_L7 : Nat → List Nat
  | 0 => [0, 1, 2, 3, 5, 6, 6, 6, 8, 9, 11, 11, 11, 11, 12, 15, 16, 17, 17, 18, 18, 18, 18, 18, 18, 20, 22, 25, 25, 27, 27, 27, 28, 30, 30, 30, 32, 32, 33, 35, 38, 39, 40, 40, 41, 41, 42, 42, 42, 42, 43, 44, 45, 45, 45, 46, 46, 46, 47, 48, 48, 48, 48, 49]
  | 1 => [50, 50, 50, 50, 52, 54, 55, 55, 55, 55, 57, 57, 58, 58, 59, 60, 60, 60, 60, 60, 60, 61, 61, 62, 63, 64, 65, 66, 66, 69, 70, 70, 70, 70, 70, 71, 71, 71, 73, 74, 75, 75, 75, 75, 75, 75, 75, 75, 75]
  | _ => []
def S127_btT_L8 : Nat → List Nat
  | 0 => [0, 0, 0, 0, 0, 2, 3, 3, 4, 4, 6, 6, 9, 10, 11, 11, 12, 13, 13, 13, 13, 14, 16, 18, 19, 20, 20, 20, 20, 20, 20, 21]
  | _ => []
def S127_btT_L9 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def S127_btT : Nat → Nat → List Nat
  | 4 => S127_btT_L4
  | 5 => S127_btT_L5
  | 6 => S127_btT_L6
  | 7 => S127_btT_L7
  | 8 => S127_btT_L8
  | 9 => S127_btT_L9
  | _ => fun _ => []
def S127_btAt (s b : Nat) : Nat := (S127_btT s (b / 64)).getD (b % 64) 0
def S127_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (S127_htAt s) (S127_NN s) h1 4 (S127_btAt s (h1 % S127_BM s))
def S127_idx (s : Nat) (zs : List Nat) : Nat := S127_idxH s (hk 0 zs)
def S127_hdT : Nat → List (Nat × Nat)
  | 0 => [(528652, 0), (438029232532358400, 2), (20, 0), (528657, 0), (990953209598980, 0), (1268566747005956, 0), (2380495572739072, 0), (1267192804992001, 0), (2380495573226497, 0), (17, 0), (2253832458617856, 0), (129760510724, 0), (1151677514497, 0), (1221386326789, 0), (22, 0), (946508223233, 0), (1929351807748, 0), (2032644932363, 0), (151566226310145, 0), (151566226310144, 0), (2032644932360, 0), (1221386130177, 0), (2380495574008832, 0), (1151694291714, 0), (1179352118346752, 0), (2380495572739073, 0), (12, 0), (950547518212, 0), (1220581540612, 0), (1174934017, 0), (847283753733, 0), (906498561, 0), (2032644932352, 0), (950546801412, 0), (826319365, 0), (2032644932353, 0), (528641, 0), (1065225, 0), (906498562, 0), (1410093573, 0), (626016781, 0), (786698, 0), (26, 0), (889721357, 0), (9, 0), (1483396399873, 0), (1946795119361, 0), (1649721861, 0), (25, 0), (1775181546240, 0), (675653370624, 0), (10, 0), (823556, 0), (1152411501312, 0), (1496281301760, 0), (1500067685120, 0), (911491588, 0), (1775181546241, 0), (1152683901697, 0), (1220677210881, 0), (1175196165, 0), (1097986, 0), (1125401099, 0), (1483396399872, 0)]
  | 1 => [(1220313105153, 0), (1448310477569, 0), (807173, 0), (1649738245, 0), (1125401096, 0), (1220311868161, 0), (18, 0), (1124114946, 0), (369156612, 0), (1151694275328, 0), (1152226169601, 0), (24, 0), (369156613, 0), (1391679554305, 0), (1359028740, 0), (1175196164, 0), (1644974597, 0), (643056130, 0), (945435198209, 0), (6, 0), (41221, 0), (945433961217, 0), (1124602370, 0), (1496281301761, 0), (555409793793, 0), (1327367, 0), (19, 0), (1151593628417, 0), (1152410231552, 0), (1097999, 0), (1097992, 0), (826352133, 0), (675653387008, 0), (1151592325889, 0), (542409218, 0), (1220311802625, 0), (110150146, 0), (1152410231553, 0), (1220311835393, 0), (810861060, 0), (109859333, 0), (1174934018, 0), (1500118520577, 0), (1448133122, 0), (809558532, 0), (13, 0), (1081600, 0), (1448133120, 0), (809558533, 0), (1179943427, 0), (945433895681, 0), (1343751, 0), (807177, 0), (1124684289, 0), (57605, 0), (1220677210882, 0), (528653, 0), (1175224832, 0), (1496281285376, 0), (819456, 0), (1443631621, 0), (1615614469, 0), (1097991, 0), (945433944833, 0)]
  | 2 => [(786702, 0), (1615417857, 0), (1391679554304, 0), (1443664388, 0), (555427840769, 0), (1125401090, 0), (130023953153, 0), (1500067701504, 0), (1380612, 0), (1666515461, 0), (809574916, 0), (2, 0), (58794500, 0), (809542149, 0), (1081616, 0), (542409217, 0), (1125401089, 0), (42000901, 0), (5, 0), (810828292, 0), (1946745340673, 0), (1359012356, 0), (1152683901696, 0), (542392833, 0), (1097985, 0), (827068933, 0), (129755517697, 0), (1220313121538, 0), (1124114944, 0), (790788, 0), (1085700, 0), (1125384704, 0), (1175196163, 0), (1327368, 0), (1359012353, 0), (1360265728, 0), (1343748, 0), (1097995, 0), (1343746, 0), (1125401088, 0), (4, 0), (1380611, 0), (1343745, 0), (1376517, 0), (3, 0), (73988, 0), (57604, 0), (528642, 0), (110150144, 0), (1632682497, 0), (1413538304, 0), (15, 0), (41218, 0), (1327371, 0), (57602, 0), (1124098561, 0), (1410384386, 0), (1632682496, 0), (1343747, 0), (1125155329, 0), (1, 0), (1359012352, 0), (1124164096, 0), (1124164097, 0)]
  | 3 => [(1097984, 0), (790789, 0), (41229, 0), (1327361, 0), (110150145, 0), (1393836548, 0), (1413538305, 0), (1358995969, 0), (1380608, 0), (1632666112, 0), (1048839, 0), (21, 0), (643039744, 0), (0, 0), (1327362, 0), (1327364, 0), (1310976, 0), (790787, 0), (1124602369, 0), (16, 0), (1124114945, 0), (73989, 0), (1377059328, 0), (1414009345, 0), (23, 0), (57613, 0), (786695, 0), (1443385856, 0), (1358995968, 0), (1065229, 0), (1376516, 0), (7, 0), (1124098560, 0), (1125155328, 0), (1081613, 0), (1413521920, 0), (1360052737, 0), (840188416, 0), (610561, 0), (1380616, 0), (541155841, 0), (1632666113, 0), (1410384384, 0), (100704768, 0), (90372, 0), (1448133121, 0), (1360133, 0), (1097988, 0), (14, 0), (823557, 0), (1360130, 0), (1377042944, 0), (1410384385, 0), (1377059332, 0), (1360132, 0), (541090305, 0), (1443385857, 0), (541123073, 0), (911491587, 0), (541139457, 0), (1413521921, 0), (1649459712, 0), (1343752, 0), (1377059329, 0)]
  | 4 => [(1327360, 0), (840188417, 0), (810844675, 0), (1125155330, 0), (41217, 0), (1327363, 0), (90368, 0), (1081601, 0), (41216, 0), (8, 0), (90369, 0), (11, 0), (819457, 0), (545025, 0), (1360128, 0), (1380609, 0), (1081602, 0), (24832, 0), (57600, 0), (24833, 0), (1376514, 0), (57601, 0), (1380610, 0), (73984, 0), (545024, 0), (73986, 0), (1376512, 0), (73985, 0), (41220, 0), (1343744, 0), (1360129, 0), (1376513, 0), (90373, 0)]
  | _ => []
def S127_CM : Nat → Nat
  | 3 => 5
  | 4 => 34
  | 5 => 187
  | 6 => 349
  | 7 => 341
  | 8 => 27
  | _ => 1
def S127_cpT_L3 : Nat → List Nat
  | 0 => [10898048745474, 23448815992835, 27956640612356, 704519405568, 38131079708673, 25191820886016, 32260848549890, 10502475350017, 46074234273797]
  | _ => []
def S127_cpT_L4 : Nat → List Nat
  | 0 => [7147064262658, 8068802150433, 329595420682, 2440218083345, 2564875485204, 4901763743752, 5116984164354, 8222316036098, 1488099213326, 4121592725510, 4710915637250, 606539284482, 1866500472847, 2303481348113, 7718295502880, 1290760028166, 3258323435522, 3129749143552, 7837134880768, 496646488076, 6953162965010, 3269402886153, 4079163080712, 4720742367257, 6189774471196, 7480824234015, 2405095964690, 3622985465878, 3948497731608, 4537820643331, 7102235082769, 112531406855, 6289376477213, 5040697573393, 1295172435981, 8278583672866, 5004435587099, 4392625438730, 4981948350466, 7955296616450, 282594377737, 6909496197150, 2032096509954, 2473652453378, 3529356148738, 2533964709907, 3123287621634, 58562641926, 127079350280, 6703816704000, 6740882817048, 410255163403, 4585706553352, 1789341270019, 3133114351634, 7686015483926, 8275338395657, 131698393090, 4834752069658, 6822746193922, 6832217522193, 2760902115349, 3812865212439, 4952726044695]
  | 1 => [6730822844416, 2255956213776, 5783183294490]
  | _ => []
def S127_cpT_L5 : Nat → List Nat
  | 0 => [1073914445863, 989676568638, 1176250482690, 931971137615, 1156852547663, 800029540408, 854118367351, 867774365778, 817007099953, 78274363441, 80375644174, 376384061499, 1157178654734, 1441183760447, 1504863715410, 31096963114, 321341751373, 593682563136, 925943398457, 193733263397, 962239922220, 1123242672165, 359710195794, 549419024484, 711568785520, 1232572055554, 1258365124754, 442964639800, 696989974560, 590148862035, 1123223928867, 1456948445252, 1267482558505, 1024376832032, 254251368450, 1234914508837, 1235957121103, 667333230697, 955447967836, 67671556138, 611054846058, 661971468314, 1312359121045, 525677821984, 1247651102734, 1326096777366, 18552193053, 853064679456, 1422188085250, 462134181982, 634041532523, 1401686720664, 214813376563, 470609428575, 765602168864, 864213925972, 1418665656473, 1268116553801, 971379638355, 1020804595777, 1196887834764, 377893027924, 1071158001797, 487469940745]
  | 1 => [257287585806, 838368952399, 1022819958913, 1023064932482, 552659255357, 660049035266, 128968032316, 515399548995, 403897712729, 1144778653698, 1271134289957, 302681620517, 1369913688108, 148116078594, 267563892738, 718210596946, 1058081341572, 1104378069126, 270609154121, 1108829208618, 1112125538439, 1132001230925, 138843848765, 218285211650, 565014560835, 677840224324, 1210477969549, 753598595186, 988318531643, 1160058241161, 1348517888083, 841141518454, 1166049083430, 1202968068105, 1300047593507, 399147270231, 546898444370, 1029145231411, 1248130170917, 96481968154, 944447553568, 1187237986339, 833074692166, 1275825356924, 457223962685, 583360118888, 1300317601815, 1435769700506, 1063654391882, 995171696642, 1205651898468, 394019995685, 142037090366, 269865582624, 498044239912, 675171008622, 1284304732162, 1301456224322, 1335985176608, 304793649228, 530876465233, 597252440096, 679173816387, 1434839351298]
  | 2 => [1438258495580, 532125909083, 1435417247758, 108751421496, 159110070339, 116667187258, 407153016892, 516395827235, 156302704706, 1352578564247, 1190261424249, 1403326431341, 17329684516, 344050696272, 651147477056, 807688470645, 1404807741484, 382702518357, 338477776928, 871240826945, 198913097772, 1288236826688, 1297797414914, 91571748890, 889506562170, 8331657251, 26857898025, 40931557419, 343839277135, 605776576598, 918942122109, 993716142124, 1100870451254, 1122651144252, 1235029917841, 143083307072, 474197524576, 1091125706812, 1366055387251, 310951739427, 924971958309, 986104922240, 1227520016386, 153256722483, 186813382656, 373521973331, 789941715059, 1209806749783, 838754762811, 924156690469, 399480717400, 757869445171, 1216333480078, 103363051574, 164702060612, 212055556167, 277001273418, 411736277053, 447741558876, 1061904842787, 44906250285, 1030526009353, 1058639642650, 92366176306]
  | 3 => [765653418054, 514803105858, 790492414013, 953618858054, 556677857381, 1158485770290, 257895759904, 496886153267, 448574455901, 940582436926, 829074112569, 1066388357233, 916040843343, 594341265434, 1384197587062, 1132565299279, 1474830991433, 22617456679, 366832058403, 471037575205, 86583607328, 1231721791632, 297629581338, 381551771699, 501583708224, 750890778737, 1296022306895, 630328524871, 536971706467, 1375266144259, 1380397940815, 195519905827, 639730253932, 1324713443377, 1485014106155, 1186526593163, 730007011390, 1150061183112, 587525455977, 856048205945, 912565010502, 997987319810, 1069113213037, 1341072736337, 21397372954, 152680136769, 685605388388, 743714717766, 1130214522917, 616447803462, 948708638722, 810309386322, 731368914944, 950209085500, 1417140043846, 23912316968, 93145989172, 589590823003, 398529134678, 918683648060, 486525173858, 1452528042054, 1053432414339, 1226680172635]
  | 4 => [51263438894, 741087313974, 855386554488, 1128931721283, 120194072635, 353830240335, 1210950090787, 1245827891237, 1411527475241, 504541544507, 1491065700431, 883960053798, 1350220447776, 539960606795, 1092283596835, 364275630082, 710597214267, 886197583898, 967760019583, 1210406993987, 166075629637, 476448358481, 614995787811, 235179016223, 696312791091, 702885920803, 1416170635324, 1491218595995, 724426424361, 830154604649, 966819774534, 1296453074988, 1319753547855, 700194619503, 1228046205071, 1443134767136, 180589887554, 324444094515, 18818203685, 906024255612, 1504838877223, 570668089446, 1076209975298, 1095818412085, 405066285146, 1286693388358, 1012064125052, 795507622004, 1307584888886, 6544949257, 300651184203, 963339616321, 1081631965210, 601588629513, 1154766471170, 1360532930609, 105820913719, 115283853369, 176942547000, 930475474976, 572308979815, 1039942221875, 739460513837, 1146363248722]
  | 5 => [19335675942, 65076920367, 98311012405, 1085104324652, 1278963417155, 142684389439, 177549541446, 423081082951, 1137397334042, 1208020041765, 1229617692728, 875542609923, 232955117640, 549026529350, 76969672752, 314449330178, 440027054171, 930853552187, 92955017267, 357180768337, 508911747104, 1108801617983, 1278405378181, 428452216864, 475415052385, 595170295864, 1295228272788, 43119542316, 339750879310, 1287807107219, 663340187757, 1061386321955, 1404609101856, 665876365344, 1082926825515, 1188655005801, 1365200207922, 891797831803, 257707671615, 363031101472, 508941172806, 469927657472, 554891149314, 588439748643, 946786205766, 1101687488573, 548975280160, 925539958910, 1228629934124, 436912980002, 890074169379, 1172335820938]
  | _ => []
def S127_cpT_L6_g0 : Nat → List Nat
  | 0 => [586036019392, 740605821099, 244611874857, 706036039872, 327756546079, 124937568322, 650207952940, 799426150567, 131080061046, 346896466155, 785178492959, 180597031100, 299253432466, 769866793021, 118740484304, 126281777233, 534345810119, 603309473982, 605555130619, 611632480423, 214994845840, 406959030464, 430585086110, 220247163103, 603422195756, 72495005740, 486933069995, 614126649480, 118132703311, 86825631895, 323179905196, 427538972914, 777421258796, 7727480958, 20134822045, 105457582282, 165594792150, 287312773305, 355119398973, 398401142942, 33468055727, 53893071031, 65597341885, 79432450205, 12145721427, 457779314894, 470854336623, 85948760143, 190125703194, 424681472051, 55397843128, 115070337168, 590760968297, 213456322731, 108235784377, 298580771049, 398403895380, 596151042241, 755504054387, 788825374907, 447198986407, 554219929767, 110528954548, 711249887452]
  | 1 => [26726957085, 67948708007, 156807332007, 629649899701, 171900403836, 278702325966, 312970445019, 324318658721, 310899769491, 214609166507, 240096772179, 705126989987, 785336762569, 247099752508, 547200303148, 342977216556, 310252929062, 100577902760, 230797148384, 320043614426, 587942264915, 245984067613, 407085318288, 409765478586, 495781281830, 368123314220, 163900227628, 230414024868, 441470091379, 219725299795, 310181495018, 95410520066, 100124786739, 773009178834, 20563427496, 454650691797, 36625318065, 51337035940, 95003410629, 132526964903, 610723102930, 609512259694, 631159455951, 209636884540, 263605518373, 303736815773, 312174379189, 761856262146, 66652405812, 107400331467, 688548348097, 58542981164, 409911099443, 584304558237, 4989976720, 56508743847, 111060254887, 523381309625, 759778443295, 761354846397, 552581857398, 283909095598, 410455113843, 453109809242]
  | 2 => [615384613104, 108945014904, 127468765347, 526665777326, 96748109939, 475447033917, 538816413782, 699046166559, 726390341886, 410034569260, 719104966780, 153196298277, 707015868590, 729124962355, 656803561630, 687871754278, 633406226563, 749658243216, 95202312390, 150787063952, 750571552877, 374724165849, 320182091859, 571324825670, 784502423596, 553426354347, 783268839468, 132862246921, 292215259245, 387341942851, 557972062435, 603186594007, 641278869587, 771860332801, 196180771025, 594369970202, 178550669341, 181230829728, 801780007058, 90144047148, 794902003970, 493221642408, 777911533739, 576463044776, 553527935185, 158722949332, 374349365419, 456573255923, 163306930202, 283337883699, 415292981274, 407363125392, 776395030685, 248599216295, 502308405299, 598834544811, 743365673216, 147228197040, 258316566701, 258934767772, 645478940828, 756567310510, 75449696415, 135109017683]
  | 3 => [505686261791, 508220080376, 664727191698, 376864571538, 397427736816, 631911153917, 52897710106, 38996607137, 169271754870, 317863821378, 613268455450, 155150188588, 234921590961, 268402688214, 21901476009, 92703555717, 426046783671, 649359655056, 13206159522, 418463154413, 720029352110, 117924692161, 487224049808, 670561271979, 74394828861, 553838510295, 475975909596, 521190441111, 658008571998, 696254005475, 279751884951, 549380554926, 22800498858, 416971030714, 521392488655, 732448555097, 788180041779, 148268974232, 392980922536, 352500646124, 491484283051, 391103250483, 63680610414, 52085915829, 219618738333, 436595589204, 634280542347, 290107687126, 694398877816, 342315499727, 271941238889, 748989251628, 46992916603, 89345228994, 176320413913, 674571157698, 740048240821, 97373585583, 276291715298, 221529833595, 347487207583, 498902302894, 69938184383, 202831036447]
  | 4 => [509954293826, 18577096869, 615018070042, 235867668546, 705665761306, 58452410553, 348944138425, 336941088935, 387726573657, 236847260, 21593063581, 455251591345, 706833219622, 89504678074, 227733405757, 508858925305, 168410218655, 241993973871, 6464012325, 219788935372, 281740902489, 330877304888, 142799208479, 227314499775, 315711160346, 766353670325, 78594441408, 471842357399, 48723722411, 55439458335, 69858820269, 169867149497, 730149224619, 33524416541, 283824685286, 356169023571, 169642033368, 164983734443, 177723670598, 376165695726, 423640563856, 577843101853, 258689400861, 714070491326, 36814520371, 240716611770, 310463365259, 362056319007, 800214352032, 740041818236, 149979660332, 267560681696, 564972159042, 745508110454, 454285393946, 491313561837, 556004999177, 601513328684, 748700893221, 94244962313, 332549652591, 795025080508, 132217241766, 195586621538]
  | 5 => [467356025030, 793286869043, 101170610259, 272315187244, 88287281313, 270753726621, 464653844563, 573809033396, 647894204601, 185876218029, 772972675216, 376928010291, 701253681303, 153472663663, 251981660323, 794469859510, 419809067087, 647896105135, 693860499613, 329975070803, 656795762749, 700376809551, 204996411418, 268983533620, 559381151987, 141121028267, 691288342695, 754209915065, 36832411826, 599534141614, 612915478557, 2607939615, 357074206829, 585012674745, 514783510685, 633977241815, 440218878096, 477718773821, 600865439805, 25919422490, 94837014724, 268949127262, 584787558579, 593087758548, 801097711642, 501614575740, 1715077181, 282608533732, 314662977741, 192783450283, 112246259827, 145567580370, 195105914909, 233964240940, 405115306130, 657369464898, 607075303601, 89872138334, 483811721277, 648402305033, 775595884701, 68828397758, 93330669686, 581086150899]
  | 6 => [385359872162, 417505804332, 431999746214, 318669062317, 477964140790, 790616867053, 12181962912, 294622920735, 297303081169, 697174392916, 641290731724, 377966690477, 758521593974, 774470828126, 54887252012, 743411941533, 804455317763, 302588035098, 344427528359, 427998314673, 152235802707, 469325316147, 7028080798, 769991835804, 238428815404, 744953806899, 383060607070, 443764637888, 611539878125, 699936538668, 754160697470, 187175272531, 654978514981, 156116385985, 198889701549, 468992786461, 176551690425, 443539521701, 731988230367, 123511046170, 291407790240, 763868938399, 490803822839, 563567394845, 590989754535, 19738853543, 175114354866, 28240904365, 360093253743, 706873983133, 70838845501, 155713863785, 500983988395, 551981088919, 745885728797, 649026601141, 684811812982, 216463507678, 528424173737, 536225185949, 567373004967, 685960396965, 193805549629, 384490405917]
  | 7 => [157060825132, 441064947738, 155827241004, 213026013220, 455962198187, 128539557939, 750162739361, 92335964221, 175626584090, 282188906723, 211684229149, 469949612277, 693305212998, 253428957235, 332187631677, 682626056338, 506883408037, 669106176029, 246491054141, 391855472812, 30697521278, 162752692410, 258549350429, 330510368838, 403808583867, 76189859960, 88852594875, 370916327589, 430032617579, 514228224070, 543527469100, 661415788664, 789121466429, 64813203644, 202289447083, 329483026639, 738249015551, 2060386461, 470032777260, 661348941868, 675746807859, 179752861914, 485746933917, 38532087987, 171005313061, 181997404271, 335690989647, 273172922539, 469197062270, 486726369341, 186210713759, 297299083471, 388013490214, 661679308991, 555758714911, 783080226983, 23212458155, 120043733159, 393873719502, 407479255257, 448589201593, 262929317949, 439838113999, 2920415343]
  | _ => []
def S127_cpT_L6_g1 : Nat → List Nat
  | 0 => [19007864998, 62445519035, 94095933611, 99980935367, 239963930713, 292071538920, 592176873645, 632130764911, 33290125486, 286355685607, 7133724831, 118222094543, 285875372083, 344301830348, 693054210077, 12269060257, 46623359156, 92587753646, 204536217766, 441024643218, 269512212665, 373515747496, 260761125071, 17028743332, 137665314895, 200192753884, 586736926940, 797280960627, 16707682467, 194180612201, 32894943399, 188457484507, 203971297482, 366558970093, 35370041470, 405927100573, 790292463801, 379708964969, 386939814040, 149596667935, 403224723539, 587847761951, 187351892114, 732352741569, 23598727340, 532901199938, 688822878269, 52669382838, 103652982867, 112676110541, 374761652255, 550590021693, 248187322434, 611215474873, 802107621568, 664549392489, 93879664684, 101848580296, 560653664431, 466990727364, 555387387948, 599266558113, 215302930653, 760303779891]
  | 1 => [125685268559, 805992202269, 23919919130, 33561772034, 519471693861, 668841410790, 717585580076, 738928951340, 789493842087, 61861658767, 89526960323, 93564567676, 39288111222, 78394491053, 394908205056, 332361236531, 678074843197, 204359532705, 283385790693, 643706126365, 103689289839, 245322481889, 586378772637, 173233799194, 711801634991, 411900903595, 516456382610, 582973849629, 673583661094, 579259138241, 651323441263, 34931540112, 36467114160, 277755985934, 333457260638, 469350678749, 534717857948, 579932389586, 305172512961, 379450360047, 103331070153, 571799437417, 664737611832, 59813789882, 254544576698, 728987729951, 122100318402, 416138068209, 544407420979, 306611945556, 670788681757, 53720973412, 80175300801, 110827864229, 551971717191, 720145088645, 80108454048, 617686827068, 594126307389, 745366225089, 19852427403, 286239883410, 564853276877, 570285162691]
  | 2 => [686686077132, 765803626700, 798790189221, 211835617447, 311178166303, 437455618208, 514089549998, 574063837341, 802041692384, 787501613107, 791267705037, 333992165413, 395907825846, 114540806350, 616341897468, 128254214353, 315293368464, 577776255037, 163672162517, 261935792189, 589955074, 505932939308, 72935211068, 288939573331, 168821719255, 339585531965, 542231625978, 702715330721, 530584305874, 671656444097, 153937445075, 303247523923, 109284425864, 495514681427, 585065037855, 746423845050, 167901790352, 29112008774, 407480041681, 679639646239, 468631355394, 660721958921, 646018629797, 55229481103, 271786115110, 351507316946, 206313357396, 793245974755, 285977673780, 95556468787, 406314746087, 468667531508, 557064192026, 28658630716, 109027852492, 474518651024, 478330355858]
  | _ => []
def S127_cpT_L6 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => S127_cpT_L6_g0 (c % 8)
  | 1 => S127_cpT_L6_g1 (c % 8)
  | _ => []
def S127_cpT_L7_g0 : Nat → List Nat
  | 0 => [42148626688, 104639234236, 431353954450, 284302835904, 359376748739, 370381684859, 163700932801, 266255597836, 437363015872, 694990078013, 91723726884, 670842552404, 698498613453, 315242905877, 776073249039, 823209296158, 177164910710, 630665969725, 27585741056, 400744775903, 180645921024, 140044337375, 651436228754, 589987119272, 633654214921, 383783207105, 386038628498, 562977046680, 603633156235, 96748699904, 130330656794, 208807264521, 227175628883, 118385606849, 278085959819, 397247185014, 695322738896, 721811472607, 313185796362, 394832969867, 458429628525, 624417243288, 306259951811, 374444523688, 240222404780, 649166127261, 714887725100, 768179372178, 362944004268, 497367515407, 540677570669, 746873946291, 139512053899, 762193510661, 40287731883, 273024549087, 274423939334, 484283842669, 695799120141, 334866874563, 586452697344, 654234878144, 125064380460, 344544313512]
  | 1 => [469238939861, 513054998611, 653447921810, 67213852708, 699132543168, 690977964200, 354453618856, 397517783296, 532948844712, 26763460869, 326217564186, 454078890152, 721105649836, 327624622190, 152115413184, 223498535175, 399528820882, 2862940365, 237024968977, 669037953163, 672470597778, 305377575051, 448642089106, 464388554938, 789697659154, 148970995756, 276673331310, 186908606610, 46313242816, 182977888339, 355034792203, 647357268077, 768499318956, 598074392627, 36828414120, 217618645248, 497815715963, 510880841993, 243532628120, 723092832512, 739752018059, 233697181963, 10004070660, 454145474732, 631382737067, 698196033728, 7945846828, 123555741848, 131635544252, 203571069198, 635367456961, 788869415176, 535084400792, 752273522840, 224182731008, 31129010315, 377242910976, 448808288424, 787378012312, 785467506834, 367216951471, 571516715052, 305517363463, 483189981220]
  | 2 => [495556427971, 244048986377, 326927646829, 673214431400, 32227328169, 530660917443, 531591921715, 59274625068, 474682949771, 801482014927, 526135197864, 700287156333, 121149980811, 437053620484, 502856941763, 658698797317, 680036663340, 708266098834, 741686050925, 235203919908, 395069423816, 758158983446, 255503630610, 336109043851, 473567789208, 680880832621, 782701756623, 487662551186, 590965571736, 760394154152, 113874698432, 310195978386, 563535675597, 216850694339, 386655781016, 617103229080, 617610936492, 455058653294, 208835051720, 231923712272, 361070461037, 62923407552, 305812734035, 474254213386, 503677059236, 594114773248, 278934782144, 650675880104, 360893841594, 393331409068, 154199785624, 184347263085, 410461143186, 313090769035, 445520216100, 596125810834, 718646935704, 6900613272, 357531582587, 364812632236, 439192387784, 660985544890, 506852278483, 230509248595]
  | 3 => [393332523217, 800083607723, 332543951111, 589159202955, 460276498476, 655928328253, 562243240108, 819026592014, 331005100302, 349283680463, 607104467083, 139888230606, 752357802264, 216039096459, 49515462917, 338603409686, 719457026092, 115384320146, 432186130640, 665942163679, 697645990156, 59951415484, 67308945608, 303609610433, 241082892456, 308195819688, 542332027080, 775447118030, 146631688236, 236218613912, 98800369725, 537546522792, 692153417923, 93369598218, 424500396068, 744430305472, 727257907395, 8427602092, 51478724772, 183793352896, 292745380008, 391098269888, 459604885540, 135876968616, 317746970763, 62133698767, 275181338770, 316801024109, 416634634409, 436026933331, 446581637164, 262880493739, 371269697728, 734359257149, 134381175040, 241308729536, 556158353600, 303065727199, 794334396588, 222838063155, 687574941835, 776409841803, 231855751338, 799030378688]
  | 4 => [114552602880, 654698545434, 138650648768, 506792968338, 525123846316, 655484584019, 413447684291, 416606519519, 665507528813, 238643511466, 456480522448, 21045837992, 141970243772, 145794662436, 341638381833, 417519435944, 702285086925, 344075600040, 595261915415, 700274049188, 372126974233, 735306252440, 432621027485, 582887145737, 211708739736, 463294562496, 557490831546, 607058133101, 289837809873, 469031649432, 509687758987, 335339651240, 339405111347, 478589157571, 654888927495, 415392661696, 471206592797, 502700245248, 355891544270, 483531292840, 198989644037, 680823030045, 268998607020, 39864303804, 158675566848, 84597080272, 293465882668, 506616283400, 545880670415, 559620161744, 26390233296, 336485220558, 359193313480, 394005184794, 280405344395, 289162723467, 713573925151, 29592191182, 94460510400, 314803683389, 101154160886, 597927526671, 599934697664, 157901783212]
  | 5 => [253391143112, 426094428431, 530835374366, 805152293104, 43509219520, 504792809640, 611413786650, 10676928707, 79834120392, 133942411469, 188020621535, 518532300992, 295397359677, 248075714724, 350384488721, 101024596160, 261815206144, 330633642255, 560773464243, 726624501946, 807165362399, 254084776128, 443488338003, 511711838269, 249552634079, 682795663443, 742162301199, 612231938304, 674553921708, 813944143933, 416935444745, 598810558671, 805862506653, 330978164992, 417189593171, 596467056815, 264653766802, 76789121288, 311149592832, 313608831002, 379698806936, 392085438729, 506094289105, 406586130607, 784638869540, 809431335190, 441139003544, 33630322950, 292272603359, 557722697896, 578819653839, 305854087314, 531609485356, 384990707851, 481911243016, 598640623901, 375505682598, 7132545176, 223565906091, 396194480337, 56970903744, 301005602980, 675186147523, 195109781643]
  | 6 => [308342554668, 407533125668, 470956638400, 593733681423, 699297235200, 795092189467, 518712524957, 824181129487, 174927839378, 507699724456, 537731793064, 309524037683, 521439215898, 532176502958, 270679277776, 298304274708, 355272556800, 792288624786, 822440427603, 237092405453, 41217884196, 134813909180, 270800650408, 361277686031, 368863150354, 537827410092, 97122255056, 510902796398, 576426410269, 816565387432, 335393587392, 213978513679, 216250581138, 571890532521, 648082620654, 485759713419, 573232840730, 736768950411, 72095301771, 78676492544, 622690304083, 681842508043, 94876598418, 229591417024, 464079028508, 667354398746, 477818519825, 623067791628, 207273918659, 56034394304, 97781678266, 524635471923, 753554030815, 393354215612, 448104497323, 224275988589, 458412196096, 812470370479, 177019682973, 249515540703, 306833916056, 824250532013, 655568470225, 718362575000]
  | 7 => [808828928256, 190483660974, 568995283096, 204223152392, 126068392136, 414207574299, 468297842860, 650107420716, 823058563260, 50116821187, 265530048680, 443296514319, 604099772568, 793064046767, 388238475308, 461645480131, 461250756754, 806528024756, 106792812712, 486171017391, 242552799276, 9819455611, 140540117259, 147137495208, 531610992779, 561101406259, 581587697803, 4854972477, 120708792587, 797765140685, 290289549464, 313934676051, 497602592932, 577682866259, 475373043900, 229949571229, 443064516808, 766730043560, 297152872640, 407687331992, 493474152594, 577115914408, 37750964480, 55462199559, 482557690029, 569933955224, 589178667269, 163445801106, 497139318990, 621224984843, 624597336232, 800381403288, 273162240182, 434332696748, 798470897834, 196444684557, 483899998376, 112566862088, 462212956352, 684642533427, 467397640360, 543664308419, 591761047675, 721232593089]
  | _ => []
def S127_cpT_L7_g1 : Nat → List Nat
  | 0 => [728480219308, 219290599624, 337477959832, 368534749464, 209958666397, 190178787480, 412847571090, 535368695960, 548090806444, 721269489951, 208720887976, 788285882656, 80760864963, 275273482496, 616805367979, 291473588370, 291373711546, 440279302253, 643554672684, 752540254376, 199334363331, 472650088509, 500543783058, 143356526800, 532561854610, 77295386668, 386837577779, 420872978541, 453579440211, 239495151888, 301538410696, 201702244435, 277806645471, 677648793875, 823922130996, 263473856658, 556410470673, 336895344845, 720626057388, 322045083853, 752644128914, 102268666048, 246713811139, 487246528658, 124917579944, 197956600016, 419496788120, 115197018195, 658242470083, 354268283048, 390589448228, 206241005707, 669522788560, 234756898962, 308102496456, 508179513608, 788793262124, 804500602916, 162779693251, 404053426436, 718789738774, 740961943613, 207820030144, 428960514187]
  | 1 => [319155142824, 94033412179, 641885470771, 670991384832, 650589175980, 410847412392, 446158667947, 156868739264, 187991457984, 424586903744, 551081017405, 728207982731, 86781460685, 201451962429, 372880113856, 637624385724, 687660597456, 454839173266, 775003635904, 189441573010, 354468299031, 407036100747, 321928822976, 690071142546, 234347954432, 817744576680, 495968780568, 725591458048, 799329485079, 552028012696, 296764178707, 394986913944, 617708519594, 646572736704, 663207411880, 740261298371, 89612681481, 191498027180, 242160828452, 344080515123, 517831917714, 39643709608, 472608276516, 465172693254, 696127455509, 179132498188, 298577690816, 348657614958, 678034538696, 46528594095, 138269819075, 389855641856, 226288206003, 232114421952, 277357854915, 549949341740, 605932749023, 318826545360, 9704833060, 146989842694, 494380908712, 824300732624, 260619698443, 487970701498]
  | 2 => [23168811268, 337889001555, 395931353283, 220317679825, 476744056876, 719643214012, 729158844562, 744905310377, 29701767251, 327251722412, 687845474340, 260013162642, 220026962066, 315781546207, 472440897675, 108780519563, 277738684608, 325390631120, 81553195231, 131525443645, 197519540488, 443786395816, 460070846610, 478450811088, 736077873358, 783212871872, 754344067218, 450760212564, 378905755853, 635613544712, 21021589760, 321514569896, 428135546906, 335254061248, 526495777024, 543154962571, 800063357100, 112119119933, 602377224428, 170671407272, 685670793408]
  | _ => []
def S127_cpT_L7 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => S127_cpT_L7_g0 (c % 8)
  | 1 => S127_cpT_L7_g1 (c % 8)
  | _ => []
def S127_cpT_L8 : Nat → List Nat
  | 0 => [889149653197, 1403872673931, 4343020585165, 2229902114984, 2906218889355, 6642044043469, 1913051349180, 5874959581330, 10095236087976, 10161596137660, 6926603780284, 8039943700668, 3759098691789, 2127341486268, 9032390475964, 9842758385832, 5951059591373, 7287301800141, 8575137415373, 6943803834536, 792380309709, 5045645934764, 7027258818699, 8686223949970, 9426751127720, 2734926659772, 7990831087821, 1901091094667, 5032599290061, 3317205958824, 4299216846987, 7313626759356, 9973589016748, 1613098188946, 6782164140171, 600535597202, 1733702713516, 2518094643405, 3157842264236, 10249459859644, 2570698162364, 5453292765372, 426602922156, 9258539679890, 4067310764237, 7740403548365, 6559141986509, 1699059138748, 8297660285133, 3600910188749, 8349494214844, 9600275775693]
  | _ => []
def S127_cpT : Nat → Nat → List Nat
  | 3 => S127_cpT_L3
  | 4 => S127_cpT_L4
  | 5 => S127_cpT_L5
  | 6 => S127_cpT_L6
  | 7 => S127_cpT_L7
  | 8 => S127_cpT_L8
  | _ => fun _ => []
def S127_cbT_L3 : Nat → List Nat
  | 0 => [0, 3, 5, 7, 9, 9]
  | _ => []
def S127_cbT_L4 : Nat → List Nat
  | 0 => [0, 2, 3, 8, 11, 15, 17, 19, 20, 21, 26, 31, 33, 34, 35, 36, 36, 37, 40, 42, 45, 47, 48, 50, 51, 53, 53, 57, 59, 60, 61, 64, 65, 67, 67]
  | _ => []
def S127_cbT_L5 : Nat → List Nat
  | 0 => [0, 1, 3, 5, 8, 9, 11, 11, 15, 16, 17, 19, 21, 21, 22, 23, 25, 27, 29, 32, 32, 33, 34, 34, 37, 39, 43, 46, 46, 46, 46, 49, 52, 57, 58, 58, 61, 61, 63, 64, 68, 70, 72, 75, 77, 82, 86, 86, 91, 95, 96, 96, 99, 100, 103, 106, 108, 109, 112, 113, 115, 116, 119, 121]
  | 1 => [122, 123, 129, 131, 133, 134, 136, 137, 138, 140, 143, 145, 146, 148, 151, 151, 153, 158, 158, 162, 163, 165, 166, 167, 171, 176, 178, 178, 180, 181, 181, 182, 186, 188, 190, 191, 193, 196, 196, 198, 198, 200, 202, 204, 205, 207, 209, 211, 211, 212, 214, 219, 219, 220, 220, 223, 227, 228, 230, 236, 239, 241, 243, 243]
  | 2 => [244, 247, 250, 250, 252, 254, 256, 259, 260, 263, 264, 265, 267, 267, 269, 269, 271, 276, 277, 279, 284, 289, 292, 294, 294, 297, 300, 302, 303, 303, 304, 305, 309, 312, 316, 316, 318, 320, 325, 325, 331, 332, 334, 337, 337, 338, 343, 346, 347, 350, 353, 357, 358, 361, 365, 366, 369, 370, 370, 372]
  | _ => []
def S127_cbT_L6 : Nat → List Nat
  | 0 => [0, 2, 4, 4, 5, 8, 9, 11, 14, 20, 23, 25, 26, 26, 28, 29, 33, 40, 40, 41, 44, 47, 48, 50, 53, 54, 60, 62, 64, 68, 72, 72, 73, 74, 75, 77, 79, 80, 81, 85, 85, 85, 88, 89, 89, 90, 93, 93, 94, 94, 95, 98, 98, 100, 101, 102, 104, 105, 107, 112, 115, 116, 118, 124]
  | 1 => [125, 129, 130, 132, 132, 137, 137, 139, 141, 141, 142, 144, 145, 146, 148, 149, 150, 153, 155, 162, 164, 167, 168, 169, 171, 172, 173, 176, 176, 179, 181, 182, 183, 185, 185, 185, 190, 192, 195, 195, 196, 198, 199, 203, 204, 206, 207, 210, 211, 213, 214, 216, 218, 222, 224, 224, 228, 229, 231, 232, 233, 234, 235, 239]
  | 2 => [241, 242, 243, 243, 243, 244, 248, 249, 251, 253, 254, 257, 259, 261, 263, 265, 269, 272, 274, 274, 278, 282, 284, 289, 289, 291, 292, 293, 298, 298, 300, 300, 300, 300, 305, 306, 308, 309, 310, 315, 318, 321, 322, 324, 325, 326, 329, 331, 333, 334, 336, 338, 339, 341, 342, 345, 345, 348, 351, 352, 354, 356, 358, 359]
  | 3 => [364, 365, 366, 368, 369, 369, 370, 376, 377, 381, 384, 387, 390, 394, 395, 398, 401, 404, 406, 408, 410, 415, 417, 418, 420, 423, 426, 429, 431, 434, 436, 439, 440, 441, 446, 447, 448, 450, 453, 455, 458, 461, 464, 465, 466, 466, 467, 468, 470, 473, 481, 485, 486, 489, 491, 495, 498, 498, 502, 504, 505, 509, 511, 511]
  | 4 => [514, 520, 522, 527, 529, 532, 534, 535, 537, 537, 540, 542, 546, 546, 548, 549, 551, 554, 556, 556, 559, 561, 564, 564, 567, 568, 571, 574, 576, 576, 578, 585, 588, 590, 591, 593, 596, 597, 599, 599, 601, 601, 605, 607, 614, 615, 616, 617, 618, 619, 622, 624, 625, 627, 631, 631, 632, 633, 634, 636, 641, 642, 643, 647]
  | 5 => [649, 650, 651, 653, 655, 658, 658, 658, 660, 662, 664, 667, 668, 670, 672, 674, 676, 677, 679, 680, 682, 683, 686, 688, 689, 691, 693, 693, 697, 697]
  | _ => []
def S127_cbT_L7 : Nat → List Nat
  | 0 => [0, 3, 6, 10, 13, 16, 17, 18, 20, 21, 21, 23, 25, 29, 33, 34, 38, 42, 42, 43, 44, 48, 49, 52, 54, 58, 59, 59, 62, 67, 69, 70, 71, 71, 73, 74, 77, 77, 78, 80, 81, 85, 89, 91, 92, 92, 97, 98, 102, 105, 105, 106, 107, 109, 110, 110, 115, 116, 118, 118, 119, 123, 124, 126]
  | 1 => [129, 129, 132, 135, 138, 138, 140, 144, 147, 150, 150, 150, 153, 154, 155, 155, 158, 161, 163, 165, 166, 169, 174, 175, 176, 178, 181, 183, 185, 186, 190, 191, 194, 196, 196, 196, 198, 200, 202, 203, 204, 205, 206, 206, 209, 213, 213, 214, 214, 216, 220, 222, 225, 225, 228, 229, 233, 235, 235, 237, 242, 243, 246, 249]
  | 2 => [251, 254, 254, 256, 258, 262, 265, 267, 272, 273, 276, 278, 280, 283, 284, 287, 289, 291, 291, 294, 294, 296, 296, 298, 299, 301, 305, 306, 309, 310, 310, 311, 313, 316, 319, 323, 324, 324, 327, 332, 333, 333, 333, 333, 335, 341, 344, 347, 349, 350, 353, 354, 356, 356, 356, 357, 363, 363, 366, 366, 367, 368, 371, 371]
  | 3 => [373, 376, 377, 380, 382, 383, 383, 390, 392, 392, 395, 398, 400, 403, 404, 410, 414, 415, 416, 419, 420, 420, 422, 426, 428, 430, 432, 433, 434, 435, 435, 437, 439, 442, 446, 447, 449, 451, 452, 457, 462, 462, 464, 466, 467, 468, 469, 469, 469, 469, 470, 470, 472, 475, 478, 480, 482, 483, 486, 490, 495, 500, 503, 505]
  | 4 => [506, 507, 508, 513, 516, 516, 517, 520, 522, 524, 525, 527, 528, 528, 532, 535, 537, 537, 538, 538, 539, 541, 543, 547, 549, 551, 553, 553, 556, 559, 561, 562, 563, 565, 570, 574, 576, 577, 580, 581, 583, 588, 591, 593, 595, 595, 598, 600, 602, 602, 603, 604, 604, 605, 606, 612, 617, 619, 621, 623, 625, 628, 633, 634]
  | 5 => [638, 639, 640, 643, 648, 650, 650, 651, 651, 652, 655, 658, 666, 667, 667, 668, 670, 673, 677, 679, 680, 681]
  | _ => []
def S127_cbT_L8 : Nat → List Nat
  | 0 => [0, 3, 6, 10, 12, 13, 16, 16, 19, 20, 25, 27, 27, 29, 30, 33, 35, 38, 40, 42, 44, 45, 45, 46, 46, 47, 49, 52]
  | _ => []
def S127_cbT : Nat → Nat → List Nat
  | 3 => S127_cbT_L3
  | 4 => S127_cbT_L4
  | 5 => S127_cbT_L5
  | 6 => S127_cbT_L6
  | 7 => S127_cbT_L7
  | 8 => S127_cbT_L8
  | _ => fun _ => []
def S127_cbAt (s b : Nat) : Nat := (S127_cbT s (b / 64)).getD (b % 64) 0
def S127_cpAt (s i : Nat) : Nat := (S127_cpT s (i / 64)).getD (i % 64) 0
def S127_cvAt (k : Nat) : Nat :=
  let e := (S127_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def S127_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d1_0 roots_d1_0 8 s ws hint
  | 1 => checkCutEntry dom_d2_2 roots_d2_2 8 s ws hint
  | 2 => checkCutEntry dom_d4_0 roots_d4_0 7 s ws hint
  | 3 => checkCutEntry dom_d16_16 roots_d16_16 7 s ws hint
  | 4 => checkCutEntry dom_d32_32 roots_d32_32 7 s ws hint
  | 5 => checkCutEntry dom_d64_64 roots_d64_64 7 s ws hint
  | 6 => checkCutEntry dom_d11_8 roots_d11_8 4 s ws hint
  | 7 => checkCutEntry dom_d8_0 roots_d8_0 6 s ws hint
  | 8 => checkCutEntry dom_d1_1 roots_d1_1 7 s ws hint
  | 9 => checkCutEntry dom_d17_1 roots_d17_1 5 s ws hint
  | 10 => checkCutEntry dom_d104_96 roots_d104_96 4 s ws hint
  | 11 => checkCutEntry dom_d2_0 roots_d2_0 7 s ws hint
  | 12 => checkCutEntry dom_d81_64 roots_d81_64 4 s ws hint
  | 13 => checkCutEntry dom_d36_32 roots_d36_32 6 s ws hint
  | 14 => checkCutEntry dom_d40_32 roots_d40_32 5 s ws hint
  | 15 => checkCutEntry dom_d4_4 roots_d4_4 6 s ws hint
  | 16 => checkCutEntry dom_d24_16 roots_d24_16 5 s ws hint
  | 17 => checkCutEntry dom_d81_65 roots_d81_65 4 s ws hint
  | 18 => checkCutEntry dom_d13_0 roots_d13_0 3 s ws hint
  | 19 => checkCutEntry dom_d33_33 roots_d33_33 4 s ws hint
  | 20 => checkCutEntry dom_d31_8 roots_d31_8 1 s ws hint
  | 21 => checkCutEntry dom_d88_80 roots_d88_80 4 s ws hint
  | 22 => checkCutEntry dom_d68_68 roots_d68_68 4 s ws hint
  | 23 => checkCutEntry dom_d36_36 roots_d36_36 5 s ws hint
  | 24 => checkCutEntry dom_d83_66 roots_d83_66 2 s ws hint
  | 25 => checkCutEntry dom_d68_64 roots_d68_64 4 s ws hint
  | 26 => checkCutEntry dom_d76_68 roots_d76_68 3 s ws hint
  | _ => false
def S127_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (S127_cpAt s) (fun k => S127_checkCutByIdx s ws (S127_cvAt k)) (h1 / S127_CM s) 12
    (S127_cbAt s (h1 % S127_CM s)) (S127_cbAt s (h1 % S127_CM s + 1))
def S127_cutHit (s : Nat) (ws : List Nat) : Bool := S127_cutHitH s (hk 0 ws) ws
theorem S127_cutHitH_sound {u ys} (h : S127_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 S127_goalM u ys := by
  unfold S127_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : S127_checkCutByIdx u ys (S127_cvAt k) = true := hk1
  unfold S127_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d1_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d2_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d16_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d32_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d64_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d8_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d1_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d17_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d104_96 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d2_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d81_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d36_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d40_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d24_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d81_65 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d13_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d33_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d31_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d88_80 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d68_68 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d36_36 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d83_66 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d68_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d76_68 _ hc
  · contradiction
theorem S127_cutHit_sound {u ys} (h : S127_cutHit u ys = true) : ¬ RunD dom_127 S127_goalM u ys := S127_cutHitH_sound h
def S127_symsG : List (List (Nat × Nat)) := []
theorem S127_symsG_ok : S127_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms S127_goalM == S127_goalM)) = true := by decide +kernel
def S127_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def S127_xsG : List Nat := []
def S127_oriP (cz : List Nat) : List Nat := pickMin 0 cz S127_symsG cz (hk 0 cz)
def S127_oriC (zs : List Nat) : List Nat := capply dom_127 S127_goalM (csel (ckeys S127_xsG S127_goalM zs) S127_netG) zs
def S127_ori (zs : List Nat) : List Nat := S127_oriP (S127_oriC zs)
theorem S127_ori_ok {u ys} (h : RunD dom_127 S127_goalM u ys) : RunD dom_127 S127_goalM u (S127_ori ys) :=
  pickMin_runD 0 (S127_oriC ys) (capply_runD (csel (ckeys S127_xsG S127_goalM ys) S127_netG) ys h) S127_symsG (S127_oriC ys) (hk 0 (S127_oriC ys)) S127_symsG_ok (capply_runD (csel (ckeys S127_xsG S127_goalM ys) S127_netG) ys h)
def S127_Z (s : Nat) := bar dom_127 S127_goalM S127_pairsG S127_r1sG S127_r2sG S127_mpG S127_SD S127_SS S127_NN S127_htAt S127_idxH S127_ori 0 S127_pool6G S127_cutHitH s
theorem S127_z0 : ∀ i, 0 ≤ i → i < 0 → S127_Z 0 i = true := by omega
theorem S127_z1 : ∀ i, 0 ≤ i → i < 0 → S127_Z 1 i = true := by omega
theorem S127_z2 : ∀ i, 0 ≤ i → i < 0 → S127_Z 2 i = true := by omega
theorem S127_z3 : ∀ i, 0 ≤ i → i < 0 → S127_Z 3 i = true := by omega
theorem S127_z4_0 : span (S127_Z 4) 4 0 = true := by decide +kernel
theorem S127_z4_1 : span (S127_Z 4) 2 4 = true := by decide +kernel
theorem S127_z4 : ∀ i, 0 ≤ i → i < 6 → S127_Z 4 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok S127_z4_0 i (by omega) (by omega) else span_ok S127_z4_1 i (by omega) (by omega))
theorem S127_z5_0 : span (S127_Z 5) 4 0 = true := by decide +kernel
theorem S127_z5_1 : span (S127_Z 5) 4 4 = true := by decide +kernel
theorem S127_z5_2 : span (S127_Z 5) 4 8 = true := by decide +kernel
theorem S127_z5_3 : span (S127_Z 5) 4 12 = true := by decide +kernel
theorem S127_z5_4 : span (S127_Z 5) 4 16 = true := by decide +kernel
theorem S127_z5_5 : span (S127_Z 5) 4 20 = true := by decide +kernel
theorem S127_z5 : ∀ i, 0 ≤ i → i < 24 → S127_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 12 then (if h1 : i < 4 then span_ok S127_z5_0 i (by omega) (by omega) else (if h2 : i < 8 then span_ok S127_z5_1 i (by omega) (by omega) else span_ok S127_z5_2 i (by omega) (by omega))) else (if h1 : i < 16 then span_ok S127_z5_3 i (by omega) (by omega) else (if h2 : i < 20 then span_ok S127_z5_4 i (by omega) (by omega) else span_ok S127_z5_5 i (by omega) (by omega))))
theorem S127_z6_0 : span (S127_Z 6) 4 0 = true := by decide +kernel
theorem S127_z6_1 : span (S127_Z 6) 4 4 = true := by decide +kernel
theorem S127_z6_2 : span (S127_Z 6) 4 8 = true := by decide +kernel
theorem S127_z6_3 : span (S127_Z 6) 4 12 = true := by decide +kernel
theorem S127_z6_4 : span (S127_Z 6) 4 16 = true := by decide +kernel
theorem S127_z6_5 : span (S127_Z 6) 4 20 = true := by decide +kernel
theorem S127_z6_6 : span (S127_Z 6) 4 24 = true := by decide +kernel
theorem S127_z6_7 : span (S127_Z 6) 4 28 = true := by decide +kernel
theorem S127_z6_8 : span (S127_Z 6) 4 32 = true := by decide +kernel
theorem S127_z6_9 : span (S127_Z 6) 4 36 = true := by decide +kernel
theorem S127_z6_10 : span (S127_Z 6) 4 40 = true := by decide +kernel
theorem S127_z6_11 : span (S127_Z 6) 4 44 = true := by decide +kernel
theorem S127_z6_12 : span (S127_Z 6) 4 48 = true := by decide +kernel
theorem S127_z6_13 : span (S127_Z 6) 4 52 = true := by decide +kernel
theorem S127_z6_14 : span (S127_Z 6) 4 56 = true := by decide +kernel
theorem S127_z6_15 : span (S127_Z 6) 4 60 = true := by decide +kernel
theorem S127_z6_16 : span (S127_Z 6) 4 64 = true := by decide +kernel
theorem S127_z6_17 : span (S127_Z 6) 4 68 = true := by decide +kernel
theorem S127_z6_18 : span (S127_Z 6) 4 72 = true := by decide +kernel
theorem S127_z6_19 : span (S127_Z 6) 4 76 = true := by decide +kernel
theorem S127_z6_20 : span (S127_Z 6) 4 80 = true := by decide +kernel
theorem S127_z6_21 : span (S127_Z 6) 2 84 = true := by decide +kernel
theorem S127_z6 : ∀ i, 0 ≤ i → i < 86 → S127_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 44 then (if h1 : i < 20 then (if h2 : i < 8 then (if h3 : i < 4 then span_ok S127_z6_0 i (by omega) (by omega) else span_ok S127_z6_1 i (by omega) (by omega)) else (if h3 : i < 12 then span_ok S127_z6_2 i (by omega) (by omega) else (if h4 : i < 16 then span_ok S127_z6_3 i (by omega) (by omega) else span_ok S127_z6_4 i (by omega) (by omega)))) else (if h2 : i < 32 then (if h3 : i < 24 then span_ok S127_z6_5 i (by omega) (by omega) else (if h4 : i < 28 then span_ok S127_z6_6 i (by omega) (by omega) else span_ok S127_z6_7 i (by omega) (by omega))) else (if h3 : i < 36 then span_ok S127_z6_8 i (by omega) (by omega) else (if h4 : i < 40 then span_ok S127_z6_9 i (by omega) (by omega) else span_ok S127_z6_10 i (by omega) (by omega))))) else (if h1 : i < 64 then (if h2 : i < 52 then (if h3 : i < 48 then span_ok S127_z6_11 i (by omega) (by omega) else span_ok S127_z6_12 i (by omega) (by omega)) else (if h3 : i < 56 then span_ok S127_z6_13 i (by omega) (by omega) else (if h4 : i < 60 then span_ok S127_z6_14 i (by omega) (by omega) else span_ok S127_z6_15 i (by omega) (by omega)))) else (if h2 : i < 76 then (if h3 : i < 68 then span_ok S127_z6_16 i (by omega) (by omega) else (if h4 : i < 72 then span_ok S127_z6_17 i (by omega) (by omega) else span_ok S127_z6_18 i (by omega) (by omega))) else (if h3 : i < 80 then span_ok S127_z6_19 i (by omega) (by omega) else (if h4 : i < 84 then span_ok S127_z6_20 i (by omega) (by omega) else span_ok S127_z6_21 i (by omega) (by omega))))))
theorem S127_z7_0 : span (S127_Z 7) 4 0 = true := by decide +kernel
theorem S127_z7_1 : span (S127_Z 7) 4 4 = true := by decide +kernel
theorem S127_z7_2 : span (S127_Z 7) 4 8 = true := by decide +kernel
theorem S127_z7_3 : span (S127_Z 7) 4 12 = true := by decide +kernel
theorem S127_z7_4 : span (S127_Z 7) 4 16 = true := by decide +kernel
theorem S127_z7_5 : span (S127_Z 7) 4 20 = true := by decide +kernel
theorem S127_z7_6 : span (S127_Z 7) 4 24 = true := by decide +kernel
theorem S127_z7_7 : span (S127_Z 7) 4 28 = true := by decide +kernel
theorem S127_z7_8 : span (S127_Z 7) 4 32 = true := by decide +kernel
theorem S127_z7_9 : span (S127_Z 7) 4 36 = true := by decide +kernel
theorem S127_z7_10 : span (S127_Z 7) 4 40 = true := by decide +kernel
theorem S127_z7_11 : span (S127_Z 7) 4 44 = true := by decide +kernel
theorem S127_z7_12 : span (S127_Z 7) 4 48 = true := by decide +kernel
theorem S127_z7_13 : span (S127_Z 7) 4 52 = true := by decide +kernel
theorem S127_z7_14 : span (S127_Z 7) 4 56 = true := by decide +kernel
theorem S127_z7_15 : span (S127_Z 7) 4 60 = true := by decide +kernel
theorem S127_z7_16 : span (S127_Z 7) 4 64 = true := by decide +kernel
theorem S127_z7_17 : span (S127_Z 7) 4 68 = true := by decide +kernel
theorem S127_z7_18 : span (S127_Z 7) 3 72 = true := by decide +kernel
theorem S127_z7 : ∀ i, 0 ≤ i → i < 75 → S127_Z 7 i = true := fun i _ hi =>
  (if h0 : i < 36 then (if h1 : i < 16 then (if h2 : i < 8 then (if h3 : i < 4 then span_ok S127_z7_0 i (by omega) (by omega) else span_ok S127_z7_1 i (by omega) (by omega)) else (if h3 : i < 12 then span_ok S127_z7_2 i (by omega) (by omega) else span_ok S127_z7_3 i (by omega) (by omega))) else (if h2 : i < 24 then (if h3 : i < 20 then span_ok S127_z7_4 i (by omega) (by omega) else span_ok S127_z7_5 i (by omega) (by omega)) else (if h3 : i < 28 then span_ok S127_z7_6 i (by omega) (by omega) else (if h4 : i < 32 then span_ok S127_z7_7 i (by omega) (by omega) else span_ok S127_z7_8 i (by omega) (by omega))))) else (if h1 : i < 56 then (if h2 : i < 44 then (if h3 : i < 40 then span_ok S127_z7_9 i (by omega) (by omega) else span_ok S127_z7_10 i (by omega) (by omega)) else (if h3 : i < 48 then span_ok S127_z7_11 i (by omega) (by omega) else (if h4 : i < 52 then span_ok S127_z7_12 i (by omega) (by omega) else span_ok S127_z7_13 i (by omega) (by omega)))) else (if h2 : i < 64 then (if h3 : i < 60 then span_ok S127_z7_14 i (by omega) (by omega) else span_ok S127_z7_15 i (by omega) (by omega)) else (if h3 : i < 68 then span_ok S127_z7_16 i (by omega) (by omega) else (if h4 : i < 72 then span_ok S127_z7_17 i (by omega) (by omega) else span_ok S127_z7_18 i (by omega) (by omega))))))
theorem S127_z8_0 : span (S127_Z 8) 4 0 = true := by decide +kernel
theorem S127_z8_1 : span (S127_Z 8) 4 4 = true := by decide +kernel
theorem S127_z8_2 : span (S127_Z 8) 4 8 = true := by decide +kernel
theorem S127_z8_3 : span (S127_Z 8) 4 12 = true := by decide +kernel
theorem S127_z8_4 : span (S127_Z 8) 4 16 = true := by decide +kernel
theorem S127_z8_5 : span (S127_Z 8) 1 20 = true := by decide +kernel
theorem S127_z8 : ∀ i, 0 ≤ i → i < 21 → S127_Z 8 i = true := fun i _ hi =>
  (if h0 : i < 12 then (if h1 : i < 4 then span_ok S127_z8_0 i (by omega) (by omega) else (if h2 : i < 8 then span_ok S127_z8_1 i (by omega) (by omega) else span_ok S127_z8_2 i (by omega) (by omega))) else (if h1 : i < 16 then span_ok S127_z8_3 i (by omega) (by omega) else (if h2 : i < 20 then span_ok S127_z8_4 i (by omega) (by omega) else span_ok S127_z8_5 i (by omega) (by omega))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S127_z9 : ∀ i, 0 ≤ i → i < 1 → S127_Z 9 i = true :=
  span_ok (by decide +kernel : span (S127_Z 9) 1 0 = true)
theorem S127_checked (s : Nat) (hs : s ≤ 9) : ∀ i < S127_NN s, S127_Z s i = true := by
  interval_cases s
  · exact fun i hi => S127_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S127_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S127_z2 i (Nat.zero_le i) hi
  · exact fun i hi => S127_z3 i (Nat.zero_le i) hi
  · exact fun i hi => S127_z4 i (Nat.zero_le i) hi
  · exact fun i hi => S127_z5 i (Nat.zero_le i) hi
  · exact fun i hi => S127_z6 i (Nat.zero_le i) hi
  · exact fun i hi => S127_z7 i (Nat.zero_le i) hi
  · exact fun i hi => S127_z8 i (Nat.zero_le i) hi
  · exact fun i hi => S127_z9 i (Nat.zero_le i) hi
def S127_RootG (s : Nat) : Bool :=
  scr dom_127 S127_goalM s S127_pool6G S127_xsM || S127_cutHit s (S127_ori S127_xsM) || found S127_SS S127_NN S127_idx s (S127_ori S127_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S127_rootChecked : span S127_RootG 4 6 = true := by decide +kernel
theorem S127_proper_failG : ∀ zs ∈ S127_xsM.sublists, zs ≠ S127_xsM → unorientedCov S127_pairsG zs = false := by decide +kernel
theorem S127_noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_127 S127_goalM s S127_xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok S127_rootChecked s hmin (by omega)
  unfold S127_RootG at hr
  rw [scr_no S127_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S127_cutHit_sound hcut (S127_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S127_SD_eq (by decide +kernel) S127_ori_ok S127_cutHitH_sound S127_checked s hs _ hf.1 (Run.perm hf.2 (S127_ori_ok h))
theorem S127_noCircuit : Lower dom_127 roots_127 goalT 10 :=
  noCircuit_gen (cap := 9) (pairs := S127_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) S127_proper_failG S127_noRunFull
theorem low_127 : Lower dom_127 roots_127 goalT 10 := S127_noCircuit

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
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_103837__k10_aux

theorem PEqualNP.Outside.V_meta_103837__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340194092878250623523414096395647320064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340194092878250623523414096395647320064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_103837__k10_aux.upper, PEqualNP.Outside.V_meta_103837__k10_aux.lower⟩
