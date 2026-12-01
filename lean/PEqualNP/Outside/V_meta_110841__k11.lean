import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_110841__k11_aux

def tabT : ℕ := 0xfffff0c0ff000000 * 2 ^ 64 + 0xea00c00000000000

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

def dom_d71_68 : Nat := (1157442765409226768 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d71_68 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd71_68_pairsG : List (Nat × Nat) := [(76, 92), (76, 108), (84, 92), (84, 116), (100, 108), (100, 116)]
set_option maxRecDepth 100000 in
def Sd71_68_r1sG : List Nat := [76, 76, 84, 84, 100, 100]
set_option maxRecDepth 100000 in
def Sd71_68_r2sG : List Nat := [92, 108, 92, 116, 108, 116]
def Sd71_68_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd71_68_pool6G : List Nat := []
def Sd71_68_xsM : List Nat := roots_d71_68.map (· &&& dom_d71_68)
def Sd71_68_goalM : Nat := goalT &&& dom_d71_68
def Sd71_68_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd71_68_dictT : Nat → List Nat
  | 0 => [(1152939097061330944 * 18446744073709551616 + 0), (1157425104503701504 * 18446744073709551616 + 0), (1157442765139738624 * 18446744073709551616 + 0)]
  | _ => []
def Sd71_68_wireAt (i : Nat) : Nat := (Sd71_68_dictT (i / 64)).getD (i % 64) 0
def Sd71_68_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd71_68_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd71_68_stT : Nat → Nat → List (List Nat)
  | 2 => Sd71_68_stT_L2
  | 3 => Sd71_68_stT_L3
  | _ => fun _ => []
def Sd71_68_SS (s j : Nat) : List Nat := ((Sd71_68_stT s (j / 64)).getD (j % 64) []).map Sd71_68_wireAt
def Sd71_68_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd71_68_SS s j).map (fun w => (w, projBit Sd71_68_r1sG w, projBit Sd71_68_r2sG w))
theorem Sd71_68_SD_eq (s j : Nat) :
    Sd71_68_SD s j = (Sd71_68_SS s j).map (fun w => (w, projBit Sd71_68_r1sG w, projBit Sd71_68_r2sG w)) := rfl
def Sd71_68_htAt (s i : Nat) : Nat := hk 0 (Sd71_68_SS s i)
def Sd71_68_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd71_68_btT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd71_68_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd71_68_btT : Nat → Nat → List Nat
  | 2 => Sd71_68_btT_L2
  | 3 => Sd71_68_btT_L3
  | _ => fun _ => []
def Sd71_68_btAt (s b : Nat) : Nat := (Sd71_68_btT s (b / 64)).getD (b % 64) 0
def Sd71_68_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd71_68_htAt s) (Sd71_68_NN s) h1 4 (Sd71_68_btAt s (h1 % Sd71_68_BM s))
def Sd71_68_idx (s : Nat) (zs : List Nat) : Nat := Sd71_68_idxH s (hk 0 zs)
def Sd71_68_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd71_68_CM : Nat → Nat
  | _ => 1
def Sd71_68_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd71_68_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd71_68_cbAt (s b : Nat) : Nat := (Sd71_68_cbT s (b / 64)).getD (b % 64) 0
def Sd71_68_cpAt (s i : Nat) : Nat := (Sd71_68_cpT s (i / 64)).getD (i % 64) 0
def Sd71_68_cvAt (k : Nat) : Nat :=
  let e := (Sd71_68_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd71_68_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd71_68_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd71_68_cpAt s) (fun k => Sd71_68_checkCutByIdx s ws (Sd71_68_cvAt k)) (h1 / Sd71_68_CM s) 12
    (Sd71_68_cbAt s (h1 % Sd71_68_CM s)) (Sd71_68_cbAt s (h1 % Sd71_68_CM s + 1))
def Sd71_68_cutHit (s : Nat) (ws : List Nat) : Bool := Sd71_68_cutHitH s (hk 0 ws) ws
theorem Sd71_68_cutHitH_sound {u ys} (h : Sd71_68_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d71_68 Sd71_68_goalM u ys := by
  unfold Sd71_68_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd71_68_checkCutByIdx u ys (Sd71_68_cvAt k) = true := hk1
  unfold Sd71_68_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd71_68_cutHit_sound {u ys} (h : Sd71_68_cutHit u ys = true) : ¬ RunD dom_d71_68 Sd71_68_goalM u ys := Sd71_68_cutHitH_sound h
def Sd71_68_symsG : List (List (Nat × Nat)) := []
theorem Sd71_68_symsG_ok : Sd71_68_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d71_68 == dom_d71_68) && (applyMoves ms Sd71_68_goalM == Sd71_68_goalM)) = true := by decide +kernel
def Sd71_68_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (280375465148160 * 18446744073709551616 + 280375465148160), 8), (1, 2, (4294901760 * 18446744073709551616 + 4294901760), 16), (0, 1, (280375465148160 * 18446744073709551616 + 280375465148160), 8)]
set_option maxRecDepth 100000 in
def Sd71_68_xsG : List Nat := [(1152939097061330944 * 18446744073709551616 + 0), (1157425104503701504 * 18446744073709551616 + 0), (1157442765139738624 * 18446744073709551616 + 0)]
def Sd71_68_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd71_68_symsG cz (hk 0 cz)
def Sd71_68_oriC (zs : List Nat) : List Nat := capply dom_d71_68 Sd71_68_goalM (csel (ckeys Sd71_68_xsG Sd71_68_goalM zs) Sd71_68_netG) zs
def Sd71_68_ori (zs : List Nat) : List Nat := Sd71_68_oriP (Sd71_68_oriC zs)
theorem Sd71_68_ori_ok {u ys} (h : RunD dom_d71_68 Sd71_68_goalM u ys) : RunD dom_d71_68 Sd71_68_goalM u (Sd71_68_ori ys) :=
  pickMin_runD 0 (Sd71_68_oriC ys) (capply_runD (csel (ckeys Sd71_68_xsG Sd71_68_goalM ys) Sd71_68_netG) ys h) Sd71_68_symsG (Sd71_68_oriC ys) (hk 0 (Sd71_68_oriC ys)) Sd71_68_symsG_ok (capply_runD (csel (ckeys Sd71_68_xsG Sd71_68_goalM ys) Sd71_68_netG) ys h)
def Sd71_68_Z (s : Nat) := bar dom_d71_68 Sd71_68_goalM Sd71_68_pairsG Sd71_68_r1sG Sd71_68_r2sG Sd71_68_mpG Sd71_68_SD Sd71_68_SS Sd71_68_NN Sd71_68_htAt Sd71_68_idxH Sd71_68_ori 0 Sd71_68_pool6G Sd71_68_cutHitH s
theorem Sd71_68_z0 : ∀ i, 0 ≤ i → i < 0 → Sd71_68_Z 0 i = true := by omega
theorem Sd71_68_z1 : ∀ i, 0 ≤ i → i < 0 → Sd71_68_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd71_68_z2 : ∀ i, 0 ≤ i → i < 1 → Sd71_68_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd71_68_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd71_68_z3 : ∀ i, 0 ≤ i → i < 1 → Sd71_68_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd71_68_Z 3) 1 0 = true)
theorem Sd71_68_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd71_68_NN s, Sd71_68_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd71_68_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd71_68_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd71_68_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd71_68_z3 i (Nat.zero_le i) hi
def Sd71_68_RootG (s : Nat) : Bool :=
  scr dom_d71_68 Sd71_68_goalM s Sd71_68_pool6G Sd71_68_xsM || Sd71_68_cutHit s (Sd71_68_ori Sd71_68_xsM) || found Sd71_68_SS Sd71_68_NN Sd71_68_idx s (Sd71_68_ori Sd71_68_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd71_68_rootChecked : span Sd71_68_RootG 2 2 = true := by decide +kernel
theorem Sd71_68_proper_failG : ∀ zs ∈ Sd71_68_xsM.sublists, zs ≠ Sd71_68_xsM → unorientedCov Sd71_68_pairsG zs = false := by decide +kernel
theorem Sd71_68_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d71_68 Sd71_68_goalM s Sd71_68_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd71_68_rootChecked s hmin (by omega)
  unfold Sd71_68_RootG at hr
  rw [scr_no Sd71_68_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd71_68_cutHit_sound hcut (Sd71_68_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd71_68_SD_eq (by decide +kernel) Sd71_68_ori_ok Sd71_68_cutHitH_sound Sd71_68_checked s hs _ hf.1 (Run.perm hf.2 (Sd71_68_ori_ok h))
theorem Sd71_68_noCircuit : Lower dom_d71_68 roots_d71_68 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd71_68_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd71_68_proper_failG Sd71_68_noRunFull
theorem low_d71_68 : Lower dom_d71_68 roots_d71_68 goalT 4 := Sd71_68_noCircuit

def dom_d7_4 : Nat := (1157442765409226768 * 18446744073709551616 + 1157442765409226768)
set_option maxRecDepth 100000 in
def roots_d7_4 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_4 : Lower dom_d7_4 roots_d7_4 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1157442765409226768 * 18446744073709551616 + 0), 28, 92)] (by decide +kernel) (by decide +kernel) low_d71_68

def dom_d23_22 : Nat := (4629700418014806016 * 18446744073709551616 + 4629700418014806016)
set_option maxRecDepth 100000 in
def roots_d23_22 : List Nat := [xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd23_22_pairsG : List (Nat × Nat) := [(30, 62), (30, 94), (54, 62), (54, 118), (86, 94), (86, 118)]
set_option maxRecDepth 100000 in
def Sd23_22_r1sG : List Nat := [30, 30, 54, 54, 86, 86]
set_option maxRecDepth 100000 in
def Sd23_22_r2sG : List Nat := [62, 94, 62, 118, 94, 118]
def Sd23_22_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd23_22_pool6G : List Nat := []
def Sd23_22_xsM : List Nat := roots_d23_22.map (· &&& dom_d23_22)
def Sd23_22_goalM : Nat := goalT &&& dom_d23_22
def Sd23_22_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd23_22_dictT : Nat → List Nat
  | 0 => [(4611686019501129728 * 18446744073709551616 + 4611686019501129728), (4629700416936869888 * 18446744073709551616 + 4629700416936869888), (4629700418014806016 * 18446744073709551616 + 0)]
  | _ => []
def Sd23_22_wireAt (i : Nat) : Nat := (Sd23_22_dictT (i / 64)).getD (i % 64) 0
def Sd23_22_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd23_22_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd23_22_stT : Nat → Nat → List (List Nat)
  | 2 => Sd23_22_stT_L2
  | 3 => Sd23_22_stT_L3
  | _ => fun _ => []
def Sd23_22_SS (s j : Nat) : List Nat := ((Sd23_22_stT s (j / 64)).getD (j % 64) []).map Sd23_22_wireAt
def Sd23_22_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd23_22_SS s j).map (fun w => (w, projBit Sd23_22_r1sG w, projBit Sd23_22_r2sG w))
theorem Sd23_22_SD_eq (s j : Nat) :
    Sd23_22_SD s j = (Sd23_22_SS s j).map (fun w => (w, projBit Sd23_22_r1sG w, projBit Sd23_22_r2sG w)) := rfl
def Sd23_22_htAt (s i : Nat) : Nat := hk 0 (Sd23_22_SS s i)
def Sd23_22_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd23_22_btT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd23_22_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd23_22_btT : Nat → Nat → List Nat
  | 2 => Sd23_22_btT_L2
  | 3 => Sd23_22_btT_L3
  | _ => fun _ => []
def Sd23_22_btAt (s b : Nat) : Nat := (Sd23_22_btT s (b / 64)).getD (b % 64) 0
def Sd23_22_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd23_22_htAt s) (Sd23_22_NN s) h1 4 (Sd23_22_btAt s (h1 % Sd23_22_BM s))
def Sd23_22_idx (s : Nat) (zs : List Nat) : Nat := Sd23_22_idxH s (hk 0 zs)
def Sd23_22_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd23_22_CM : Nat → Nat
  | _ => 1
def Sd23_22_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd23_22_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd23_22_cbAt (s b : Nat) : Nat := (Sd23_22_cbT s (b / 64)).getD (b % 64) 0
def Sd23_22_cpAt (s i : Nat) : Nat := (Sd23_22_cpT s (i / 64)).getD (i % 64) 0
def Sd23_22_cvAt (k : Nat) : Nat :=
  let e := (Sd23_22_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd23_22_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd23_22_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd23_22_cpAt s) (fun k => Sd23_22_checkCutByIdx s ws (Sd23_22_cvAt k)) (h1 / Sd23_22_CM s) 12
    (Sd23_22_cbAt s (h1 % Sd23_22_CM s)) (Sd23_22_cbAt s (h1 % Sd23_22_CM s + 1))
def Sd23_22_cutHit (s : Nat) (ws : List Nat) : Bool := Sd23_22_cutHitH s (hk 0 ws) ws
theorem Sd23_22_cutHitH_sound {u ys} (h : Sd23_22_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d23_22 Sd23_22_goalM u ys := by
  unfold Sd23_22_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd23_22_checkCutByIdx u ys (Sd23_22_cvAt k) = true := hk1
  unfold Sd23_22_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd23_22_cutHit_sound {u ys} (h : Sd23_22_cutHit u ys = true) : ¬ RunD dom_d23_22 Sd23_22_goalM u ys := Sd23_22_cutHitH_sound h
def Sd23_22_symsG : List (List (Nat × Nat)) := []
theorem Sd23_22_symsG_ok : Sd23_22_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d23_22 == dom_d23_22) && (applyMoves ms Sd23_22_goalM == Sd23_22_goalM)) = true := by decide +kernel
def Sd23_22_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (4278255360 * 18446744073709551616 + 4278255360), 24), (1, 2, 18446744069414584320, 32), (0, 1, (4278255360 * 18446744073709551616 + 4278255360), 24)]
set_option maxRecDepth 100000 in
def Sd23_22_xsG : List Nat := [(4611686019501129728 * 18446744073709551616 + 4611686019501129728), (4629700416936869888 * 18446744073709551616 + 4629700416936869888), (4629700418014806016 * 18446744073709551616 + 0)]
def Sd23_22_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd23_22_symsG cz (hk 0 cz)
def Sd23_22_oriC (zs : List Nat) : List Nat := capply dom_d23_22 Sd23_22_goalM (csel (ckeys Sd23_22_xsG Sd23_22_goalM zs) Sd23_22_netG) zs
def Sd23_22_ori (zs : List Nat) : List Nat := Sd23_22_oriP (Sd23_22_oriC zs)
theorem Sd23_22_ori_ok {u ys} (h : RunD dom_d23_22 Sd23_22_goalM u ys) : RunD dom_d23_22 Sd23_22_goalM u (Sd23_22_ori ys) :=
  pickMin_runD 0 (Sd23_22_oriC ys) (capply_runD (csel (ckeys Sd23_22_xsG Sd23_22_goalM ys) Sd23_22_netG) ys h) Sd23_22_symsG (Sd23_22_oriC ys) (hk 0 (Sd23_22_oriC ys)) Sd23_22_symsG_ok (capply_runD (csel (ckeys Sd23_22_xsG Sd23_22_goalM ys) Sd23_22_netG) ys h)
def Sd23_22_Z (s : Nat) := bar dom_d23_22 Sd23_22_goalM Sd23_22_pairsG Sd23_22_r1sG Sd23_22_r2sG Sd23_22_mpG Sd23_22_SD Sd23_22_SS Sd23_22_NN Sd23_22_htAt Sd23_22_idxH Sd23_22_ori 0 Sd23_22_pool6G Sd23_22_cutHitH s
theorem Sd23_22_z0 : ∀ i, 0 ≤ i → i < 0 → Sd23_22_Z 0 i = true := by omega
theorem Sd23_22_z1 : ∀ i, 0 ≤ i → i < 0 → Sd23_22_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd23_22_z2 : ∀ i, 0 ≤ i → i < 1 → Sd23_22_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd23_22_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd23_22_z3 : ∀ i, 0 ≤ i → i < 1 → Sd23_22_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd23_22_Z 3) 1 0 = true)
theorem Sd23_22_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd23_22_NN s, Sd23_22_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd23_22_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd23_22_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd23_22_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd23_22_z3 i (Nat.zero_le i) hi
def Sd23_22_RootG (s : Nat) : Bool :=
  scr dom_d23_22 Sd23_22_goalM s Sd23_22_pool6G Sd23_22_xsM || Sd23_22_cutHit s (Sd23_22_ori Sd23_22_xsM) || found Sd23_22_SS Sd23_22_NN Sd23_22_idx s (Sd23_22_ori Sd23_22_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd23_22_rootChecked : span Sd23_22_RootG 2 2 = true := by decide +kernel
theorem Sd23_22_proper_failG : ∀ zs ∈ Sd23_22_xsM.sublists, zs ≠ Sd23_22_xsM → unorientedCov Sd23_22_pairsG zs = false := by decide +kernel
theorem Sd23_22_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d23_22 Sd23_22_goalM s Sd23_22_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd23_22_rootChecked s hmin (by omega)
  unfold Sd23_22_RootG at hr
  rw [scr_no Sd23_22_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd23_22_cutHit_sound hcut (Sd23_22_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd23_22_SD_eq (by decide +kernel) Sd23_22_ori_ok Sd23_22_cutHitH_sound Sd23_22_checked s hs _ hf.1 (Run.perm hf.2 (Sd23_22_ori_ok h))
theorem Sd23_22_noCircuit : Lower dom_d23_22 roots_d23_22 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd23_22_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd23_22_proper_failG Sd23_22_noRunFull
theorem low_d23_22 : Lower dom_d23_22 roots_d23_22 goalT 4 := Sd23_22_noCircuit

def dom_d21_20 : Nat := (5787125522518507520 * 18446744073709551616 + 5787125522518507520)
set_option maxRecDepth 100000 in
def roots_d21_20 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d21_20 : Lower dom_d21_20 roots_d21_20 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4629700418014806016 * 18446744073709551616 + 4629700418014806016), 60, 62)] (by decide +kernel) (by decide +kernel) low_d23_22

def dom_d7_6 : Nat := (4629771061636907072 * 18446744073709551616 + 4629771061636907072)
set_option maxRecDepth 100000 in
def roots_d7_6 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_6 : Lower dom_d7_6 roots_d7_6 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4629700418014806016 * 18446744073709551616 + 4629700418014806016), 78, 94)] (by decide +kernel) (by decide +kernel) low_d23_22

def dom_d53_36 : Nat := (88304527605760 * 18446744073709551616 + 88304527605760)
set_option maxRecDepth 100000 in
def roots_d53_36 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 6 0]

def isoMv_d53_36 : List (Nat × Nat) := [((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), ((225176545447116 * 18446744073709551616 + 225176545447116), 14), (18446744069414584320, 32)]
theorem lowT_d53_36 : Lower dom_d71_68 roots_d71_68 (applyMoves isoMv_d53_36 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d71_68
theorem low_d53_36 : Lower dom_d53_36 roots_d53_36 goalT 4 :=
  lower_iso isoMv_d53_36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d53_36

def dom_d21_4 : Nat := (88304527626320 * 18446744073709551616 + 88304527626320)
set_option maxRecDepth 100000 in
def roots_d21_4 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d21_4 : Lower dom_d21_4 roots_d21_4 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((88304527605760 * 18446744073709551616 + 88304527605760), 14, 46)] (by decide +kernel) (by decide +kernel) low_d53_36

def dom_d37_36 : Nat := (5787213825698693120 * 18446744073709551616 + 5787213825698693120)
set_option maxRecDepth 100000 in
def roots_d37_36 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d37_36 : Lower dom_d37_36 roots_d37_36 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((5787125521171087360 * 18446744073709551616 + 5787125521171087360), 100, 116)] (by decide +kernel) (by decide +kernel) low_d53_36

def dom_d69_68 : Nat := (5787213827046133840 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d69_68 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d69_68 : Lower dom_d69_68 roots_d69_68 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4629771061636907072 * 18446744073709551616 + 0), 100, 102)] (by decide +kernel) (by decide +kernel) low_d71_68

def dom_d13_12 : Nat := (5764695485306654720 * 18446744073709551616 + 5764695485306654720)
set_option maxRecDepth 100000 in
def roots_d13_12 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd13_12_pairsG : List (Nat × Nat) := [(14, 46), (28, 92), (30, 62), (30, 94), (44, 46), (44, 108), (60, 62), (60, 124), (76, 92), (76, 108), (78, 94), (78, 110)]
set_option maxRecDepth 100000 in
def Sd13_12_r1sG : List Nat := [14, 28, 30, 30, 44, 44, 60, 60, 76, 76, 78, 78]
set_option maxRecDepth 100000 in
def Sd13_12_r2sG : List Nat := [46, 92, 62, 94, 46, 108, 62, 124, 92, 108, 94, 110]
def Sd13_12_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd13_12_pool6G : List Nat := []
def Sd13_12_xsM : List Nat := roots_d13_12.map (· &&& dom_d13_12)
def Sd13_12_goalM : Nat := goalT &&& dom_d13_12
def Sd13_12_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd13_12_dictT : Nat → List Nat
  | 0 => [(4611756388245323776 * 18446744073709551616 + 4611756388245323776), (5764607524376412160 * 18446744073709551616 + 5764607524376412160), (5764695483964456960 * 18446744073709551616 + 5764695483964456960), (5764695485306654720 * 18446744073709551616 + 0)]
  | _ => []
def Sd13_12_wireAt (i : Nat) : Nat := (Sd13_12_dictT (i / 64)).getD (i % 64) 0
def Sd13_12_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd13_12_stT : Nat → Nat → List (List Nat)
  | 3 => Sd13_12_stT_L3
  | _ => fun _ => []
def Sd13_12_SS (s j : Nat) : List Nat := ((Sd13_12_stT s (j / 64)).getD (j % 64) []).map Sd13_12_wireAt
def Sd13_12_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd13_12_SS s j).map (fun w => (w, projBit Sd13_12_r1sG w, projBit Sd13_12_r2sG w))
theorem Sd13_12_SD_eq (s j : Nat) :
    Sd13_12_SD s j = (Sd13_12_SS s j).map (fun w => (w, projBit Sd13_12_r1sG w, projBit Sd13_12_r2sG w)) := rfl
def Sd13_12_htAt (s i : Nat) : Nat := hk 0 (Sd13_12_SS s i)
def Sd13_12_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd13_12_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd13_12_btT : Nat → Nat → List Nat
  | 3 => Sd13_12_btT_L3
  | _ => fun _ => []
def Sd13_12_btAt (s b : Nat) : Nat := (Sd13_12_btT s (b / 64)).getD (b % 64) 0
def Sd13_12_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd13_12_htAt s) (Sd13_12_NN s) h1 4 (Sd13_12_btAt s (h1 % Sd13_12_BM s))
def Sd13_12_idx (s : Nat) (zs : List Nat) : Nat := Sd13_12_idxH s (hk 0 zs)
def Sd13_12_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd13_12_CM : Nat → Nat
  | _ => 1
def Sd13_12_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd13_12_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd13_12_cbAt (s b : Nat) : Nat := (Sd13_12_cbT s (b / 64)).getD (b % 64) 0
def Sd13_12_cpAt (s i : Nat) : Nat := (Sd13_12_cpT s (i / 64)).getD (i % 64) 0
def Sd13_12_cvAt (k : Nat) : Nat :=
  let e := (Sd13_12_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd13_12_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd13_12_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd13_12_cpAt s) (fun k => Sd13_12_checkCutByIdx s ws (Sd13_12_cvAt k)) (h1 / Sd13_12_CM s) 12
    (Sd13_12_cbAt s (h1 % Sd13_12_CM s)) (Sd13_12_cbAt s (h1 % Sd13_12_CM s + 1))
def Sd13_12_cutHit (s : Nat) (ws : List Nat) : Bool := Sd13_12_cutHitH s (hk 0 ws) ws
theorem Sd13_12_cutHitH_sound {u ys} (h : Sd13_12_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d13_12 Sd13_12_goalM u ys := by
  unfold Sd13_12_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd13_12_checkCutByIdx u ys (Sd13_12_cvAt k) = true := hk1
  unfold Sd13_12_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd13_12_cutHit_sound {u ys} (h : Sd13_12_cutHit u ys = true) : ¬ RunD dom_d13_12 Sd13_12_goalM u ys := Sd13_12_cutHitH_sound h
def Sd13_12_symsG : List (List (Nat × Nat)) := [[((225176545447116 * 18446744073709551616 + 225176545447116), 14), (18446744069414584320, 32)]]
theorem Sd13_12_symsG_ok : Sd13_12_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d13_12 == dom_d13_12) && (applyMoves ms Sd13_12_goalM == Sd13_12_goalM)) = true := by decide +kernel
def Sd13_12_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd13_12_xsG : List Nat := []
def Sd13_12_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd13_12_symsG cz (hk 0 cz)
def Sd13_12_oriC (zs : List Nat) : List Nat := capply dom_d13_12 Sd13_12_goalM (csel (ckeys Sd13_12_xsG Sd13_12_goalM zs) Sd13_12_netG) zs
def Sd13_12_ori (zs : List Nat) : List Nat := Sd13_12_oriP (Sd13_12_oriC zs)
theorem Sd13_12_ori_ok {u ys} (h : RunD dom_d13_12 Sd13_12_goalM u ys) : RunD dom_d13_12 Sd13_12_goalM u (Sd13_12_ori ys) :=
  pickMin_runD 0 (Sd13_12_oriC ys) (capply_runD (csel (ckeys Sd13_12_xsG Sd13_12_goalM ys) Sd13_12_netG) ys h) Sd13_12_symsG (Sd13_12_oriC ys) (hk 0 (Sd13_12_oriC ys)) Sd13_12_symsG_ok (capply_runD (csel (ckeys Sd13_12_xsG Sd13_12_goalM ys) Sd13_12_netG) ys h)
def Sd13_12_Z (s : Nat) := bar dom_d13_12 Sd13_12_goalM Sd13_12_pairsG Sd13_12_r1sG Sd13_12_r2sG Sd13_12_mpG Sd13_12_SD Sd13_12_SS Sd13_12_NN Sd13_12_htAt Sd13_12_idxH Sd13_12_ori 0 Sd13_12_pool6G Sd13_12_cutHitH s
theorem Sd13_12_z0 : ∀ i, 0 ≤ i → i < 0 → Sd13_12_Z 0 i = true := by omega
theorem Sd13_12_z1 : ∀ i, 0 ≤ i → i < 0 → Sd13_12_Z 1 i = true := by omega
theorem Sd13_12_z2 : ∀ i, 0 ≤ i → i < 0 → Sd13_12_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd13_12_z3 : ∀ i, 0 ≤ i → i < 1 → Sd13_12_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd13_12_Z 3) 1 0 = true)
theorem Sd13_12_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd13_12_NN s, Sd13_12_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd13_12_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd13_12_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd13_12_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd13_12_z3 i (Nat.zero_le i) hi
def Sd13_12_RootG (s : Nat) : Bool :=
  scr dom_d13_12 Sd13_12_goalM s Sd13_12_pool6G Sd13_12_xsM || Sd13_12_cutHit s (Sd13_12_ori Sd13_12_xsM) || found Sd13_12_SS Sd13_12_NN Sd13_12_idx s (Sd13_12_ori Sd13_12_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd13_12_rootChecked : span Sd13_12_RootG 1 3 = true := by decide +kernel
theorem Sd13_12_proper_failG : ∀ zs ∈ Sd13_12_xsM.sublists, zs ≠ Sd13_12_xsM → unorientedCov Sd13_12_pairsG zs = false := by decide +kernel
theorem Sd13_12_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d13_12 Sd13_12_goalM s Sd13_12_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd13_12_rootChecked s hmin (by omega)
  unfold Sd13_12_RootG at hr
  rw [scr_no Sd13_12_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd13_12_cutHit_sound hcut (Sd13_12_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd13_12_SD_eq (by decide +kernel) Sd13_12_ori_ok Sd13_12_cutHitH_sound Sd13_12_checked s hs _ hf.1 (Run.perm hf.2 (Sd13_12_ori_ok h))
theorem Sd13_12_noCircuit : Lower dom_d13_12 roots_d13_12 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd13_12_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd13_12_proper_failG Sd13_12_noRunFull
theorem low_d13_12 : Lower dom_d13_12 roots_d13_12 goalT 4 := Sd13_12_noCircuit

def dom_d5_4 : Nat := (5787213827046133840 * 18446744073709551616 + 5787213827046133840)
set_option maxRecDepth 100000 in
def roots_d5_4 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd5_4_pairsG : List (Nat × Nat) := [(14, 46), (28, 92), (30, 62), (30, 94), (38, 46), (38, 102), (44, 46), (44, 108), (52, 116), (54, 62), (54, 118), (60, 62), (60, 124), (70, 102), (76, 92), (76, 108), (78, 94), (78, 110), (84, 92), (84, 116), (86, 94), (86, 118), (100, 102), (100, 108), (100, 116)]
set_option maxRecDepth 100000 in
def Sd5_4_r1sG : List Nat := [14, 28, 30, 30, 38, 38, 44, 44, 52, 54, 54, 60, 60, 70, 76, 76, 78, 78, 84, 84, 86, 86, 100, 100, 100]
set_option maxRecDepth 100000 in
def Sd5_4_r2sG : List Nat := [46, 92, 62, 94, 46, 102, 46, 108, 116, 62, 118, 62, 124, 102, 92, 108, 94, 110, 92, 116, 94, 118, 102, 108, 116]
def Sd5_4_mpG : Nat := 2 ^ 25 - 1
set_option maxRecDepth 100000 in
def Sd5_4_pool6G : List Nat := []
def Sd5_4_xsM : List Nat := roots_d5_4.map (· &&& dom_d5_4)
def Sd5_4_goalM : Nat := goalT &&& dom_d5_4
def Sd5_4_NN : Nat → Nat
  | 4 => 1
  | 5 => 13
  | 6 => 8
  | 7 => 1
  | _ => 0
def Sd5_4_dictT : Nat → List Nat
  | 0 => [(4629771061636907072 * 18446744073709551616 + 4629771061636907072), (5764695483964456960 * 18446744073709551616 + 5764695483964456960), (5764695485306654720 * 18446744073709551616 + 0), (5787125522518507520 * 18446744073709551616 + 5787125522518507520), (5787213825698693120 * 18446744073709551616 + 0), (5764695483964456960 * 18446744073709551616 + 0), (5764695485306654720 * 18446744073709551616 + 5764695485306654720), (5787213825698693120 * 18446744073709551616 + 5787213825698693120), (5787213827046133840 * 18446744073709551616 + 0), (1347440720 * 18446744073709551616 + 1347440720), (22518341739479120 * 18446744073709551616 + 22518341739479120), (5787125522518507520 * 18446744073709551616 + 0), (5787213483448729600 * 18446744073709551616 + 5787213483448729600), 5787213827046133840, (88304527626320 * 18446744073709551616 + 88304527626320), (22518341739479120 * 18446744073709551616 + 5787213827046133840), (1347440720 * 18446744073709551616 + 5787213827046133840)]
  | _ => []
def Sd5_4_wireAt (i : Nat) : Nat := (Sd5_4_dictT (i / 64)).getD (i % 64) 0
def Sd5_4_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4]]
  | _ => []
def Sd5_4_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 5, 6, 3, 7, 8], [9, 10, 0, 3, 8], [10, 0, 6, 11, 7, 8], [0, 1, 6, 12, 7, 8], [13, 14, 0, 6, 7], [0, 2, 6, 3, 4, 7], [13, 9, 0, 6, 3], [15, 0, 6, 3, 7, 8], [10, 0, 11, 7, 8], [16, 0, 6, 3, 7, 8], [10, 0, 3, 7, 8], [14, 10, 0, 7, 8], [0, 1, 2, 3, 7, 8]]
  | _ => []
def Sd5_4_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 6, 3, 4, 7, 8], [0, 6, 3, 7, 8], [14, 0, 6, 7, 8], [10, 0, 6, 3, 7, 8], [0, 2, 6, 3, 7, 8], [10, 0, 3, 7, 8], [9, 0, 6, 3, 8], [0, 6, 11, 7, 8]]
  | _ => []
def Sd5_4_stT_L7 : Nat → List (List Nat)
  | 0 => [[0, 6, 3, 7, 8]]
  | _ => []
def Sd5_4_stT : Nat → Nat → List (List Nat)
  | 4 => Sd5_4_stT_L4
  | 5 => Sd5_4_stT_L5
  | 6 => Sd5_4_stT_L6
  | 7 => Sd5_4_stT_L7
  | _ => fun _ => []
def Sd5_4_SS (s j : Nat) : List Nat := ((Sd5_4_stT s (j / 64)).getD (j % 64) []).map Sd5_4_wireAt
def Sd5_4_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd5_4_SS s j).map (fun w => (w, projBit Sd5_4_r1sG w, projBit Sd5_4_r2sG w))
theorem Sd5_4_SD_eq (s j : Nat) :
    Sd5_4_SD s j = (Sd5_4_SS s j).map (fun w => (w, projBit Sd5_4_r1sG w, projBit Sd5_4_r2sG w)) := rfl
def Sd5_4_htAt (s i : Nat) : Nat := hk 0 (Sd5_4_SS s i)
def Sd5_4_BM : Nat → Nat
  | 4 => 2
  | 5 => 20
  | 6 => 13
  | 7 => 2
  | _ => 1
def Sd5_4_btT_L4 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd5_4_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 2, 3, 3, 5, 5, 5, 6, 6, 6, 6, 7, 7, 9, 9, 9, 10, 11, 13]
  | _ => []
def Sd5_4_btT_L6 : Nat → List Nat
  | 0 => [0, 0, 0, 1, 2, 2, 2, 3, 5, 5, 7, 8, 8]
  | _ => []
def Sd5_4_btT_L7 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd5_4_btT : Nat → Nat → List Nat
  | 4 => Sd5_4_btT_L4
  | 5 => Sd5_4_btT_L5
  | 6 => Sd5_4_btT_L6
  | 7 => Sd5_4_btT_L7
  | _ => fun _ => []
def Sd5_4_btAt (s b : Nat) : Nat := (Sd5_4_btT s (b / 64)).getD (b % 64) 0
def Sd5_4_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd5_4_htAt s) (Sd5_4_NN s) h1 4 (Sd5_4_btAt s (h1 % Sd5_4_BM s))
def Sd5_4_idx (s : Nat) (zs : List Nat) : Nat := Sd5_4_idxH s (hk 0 zs)
def Sd5_4_hdT : Nat → List (Nat × Nat)
  | 0 => [(4, 0), (6, 0), (0, 0), (2, 0), (299268, 0), (9, 0), (5, 0), (803072, 0), (3, 0), (8, 0), (524547, 0), (819456, 0), (1, 0), (803074, 0), (819460, 0), (540931, 0), (524545, 0), (7, 0)]
  | _ => []
def Sd5_4_CM : Nat → Nat
  | 3 => 2
  | 4 => 6
  | 5 => 37
  | 6 => 7
  | _ => 1
def Sd5_4_cpT_L3 : Nat → List Nat
  | 0 => [583724171264, 97658571128832]
  | _ => []
def Sd5_4_cpT_L4 : Nat → List Nat
  | 0 => [3010289664004, 12634642513920, 28690128961536, 44884296335362, 2082746269698, 2470269222915, 21941631582208, 5069653671941, 16378112704518, 1336151572481, 37884871049223]
  | _ => []
def Sd5_4_cpT_L5 : Nat → List Nat
  | 0 => [2766914912268, 3668250722317, 965693800455, 571571306496, 6277354618886, 2021610291203, 3036264857602, 4786733187078, 4828748906498, 2229829369862, 2942868389896, 4348655763461, 5207223697414, 1617764483078, 2045881155585, 6064677650446, 3431440908296, 4672602636304, 4918396911633, 5531170570252, 649072082946, 7278534524930, 568946720776, 1805881638925, 2639171944463, 2844154527744, 3702722461696, 5429151924226, 6152306294798, 6814321016840, 213657059328, 3740206825472, 118049931266, 4803292626946, 248138498055, 2545186504707, 4856792416268, 740059250691, 4463164325895, 6004673150981, 1023177129986, 3324913385472, 4570473496579, 2752806387712, 6341151621120, 2940923543554, 4594124259329, 5012971913222, 412674818058, 1271242752012, 7287348199424, 170069524486, 185930350600, 2141285318658, 4072181727238, 607883689995, 1285268176897, 775274364933, 1383180402690, 4117845966856, 5284924620809, 5598206230530, 6143492554760, 1675476795398]
  | 1 => [3190210822154, 5960926232576, 2567680491529, 343367745545, 1201935679500, 2605164855310, 3052994035720, 4153596968968]
  | _ => []
def Sd5_4_cpT_L6 : Nat → List Nat
  | 0 => [11318222651404, 25388832587779, 898939158534, 5408222150658, 29236187365388, 6719426199560, 7311096676354, 19769664733184, 28696945950722, 38518840688640, 15544881774595, 29590518890498]
  | _ => []
def Sd5_4_cpT : Nat → Nat → List Nat
  | 3 => Sd5_4_cpT_L3
  | 4 => Sd5_4_cpT_L4
  | 5 => Sd5_4_cpT_L5
  | 6 => Sd5_4_cpT_L6
  | _ => fun _ => []
def Sd5_4_cbT_L3 : Nat → List Nat
  | 0 => [0, 1, 2]
  | _ => []
def Sd5_4_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 4, 6, 7, 9, 11]
  | _ => []
def Sd5_4_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 3, 5, 7, 9, 11, 13, 14, 16, 20, 22, 25, 30, 32, 33, 34, 37, 39, 40, 40, 40, 43, 44, 45, 45, 45, 48, 51, 55, 56, 57, 60, 63, 66, 67, 70, 72]
  | _ => []
def Sd5_4_cbT_L6 : Nat → List Nat
  | 0 => [0, 0, 2, 5, 7, 8, 10, 12]
  | _ => []
def Sd5_4_cbT : Nat → Nat → List Nat
  | 3 => Sd5_4_cbT_L3
  | 4 => Sd5_4_cbT_L4
  | 5 => Sd5_4_cbT_L5
  | 6 => Sd5_4_cbT_L6
  | _ => fun _ => []
def Sd5_4_cbAt (s b : Nat) : Nat := (Sd5_4_cbT s (b / 64)).getD (b % 64) 0
def Sd5_4_cpAt (s i : Nat) : Nat := (Sd5_4_cpT s (i / 64)).getD (i % 64) 0
def Sd5_4_cvAt (k : Nat) : Nat :=
  let e := (Sd5_4_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd5_4_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d7_4 roots_d7_4 5 s ws hint
  | 1 => checkCutEntry dom_d21_20 roots_d21_20 5 s ws hint
  | 2 => checkCutEntry dom_d7_6 roots_d7_6 5 s ws hint
  | 3 => checkCutEntry dom_d21_4 roots_d21_4 5 s ws hint
  | 4 => checkCutEntry dom_d37_36 roots_d37_36 5 s ws hint
  | 5 => checkCutEntry dom_d69_68 roots_d69_68 5 s ws hint
  | 6 => checkCutEntry dom_d13_12 roots_d13_12 4 s ws hint
  | 7 => checkCutEntry dom_d23_22 roots_d23_22 4 s ws hint
  | 8 => checkCutEntry dom_d53_36 roots_d53_36 4 s ws hint
  | 9 => checkCutEntry dom_d71_68 roots_d71_68 4 s ws hint
  | _ => false
def Sd5_4_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd5_4_cpAt s) (fun k => Sd5_4_checkCutByIdx s ws (Sd5_4_cvAt k)) (h1 / Sd5_4_CM s) 12
    (Sd5_4_cbAt s (h1 % Sd5_4_CM s)) (Sd5_4_cbAt s (h1 % Sd5_4_CM s + 1))
def Sd5_4_cutHit (s : Nat) (ws : List Nat) : Bool := Sd5_4_cutHitH s (hk 0 ws) ws
theorem Sd5_4_cutHitH_sound {u ys} (h : Sd5_4_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d5_4 Sd5_4_goalM u ys := by
  unfold Sd5_4_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd5_4_checkCutByIdx u ys (Sd5_4_cvAt k) = true := hk1
  unfold Sd5_4_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d21_20 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_6 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d21_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d37_36 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d69_68 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d13_12 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d23_22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d53_36 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d71_68 _ hc
  · contradiction
theorem Sd5_4_cutHit_sound {u ys} (h : Sd5_4_cutHit u ys = true) : ¬ RunD dom_d5_4 Sd5_4_goalM u ys := Sd5_4_cutHitH_sound h
def Sd5_4_symsG : List (List (Nat × Nat)) := [[((225176545447116 * 18446744073709551616 + 225176545447116), 14), (18446744069414584320, 32)]]
theorem Sd5_4_symsG_ok : Sd5_4_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d5_4 == dom_d5_4) && (applyMoves ms Sd5_4_goalM == Sd5_4_goalM)) = true := by decide +kernel
def Sd5_4_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd5_4_xsG : List Nat := []
def Sd5_4_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd5_4_symsG cz (hk 0 cz)
def Sd5_4_oriC (zs : List Nat) : List Nat := capply dom_d5_4 Sd5_4_goalM (csel (ckeys Sd5_4_xsG Sd5_4_goalM zs) Sd5_4_netG) zs
def Sd5_4_ori (zs : List Nat) : List Nat := Sd5_4_oriP (Sd5_4_oriC zs)
theorem Sd5_4_ori_ok {u ys} (h : RunD dom_d5_4 Sd5_4_goalM u ys) : RunD dom_d5_4 Sd5_4_goalM u (Sd5_4_ori ys) :=
  pickMin_runD 0 (Sd5_4_oriC ys) (capply_runD (csel (ckeys Sd5_4_xsG Sd5_4_goalM ys) Sd5_4_netG) ys h) Sd5_4_symsG (Sd5_4_oriC ys) (hk 0 (Sd5_4_oriC ys)) Sd5_4_symsG_ok (capply_runD (csel (ckeys Sd5_4_xsG Sd5_4_goalM ys) Sd5_4_netG) ys h)
def Sd5_4_Z (s : Nat) := bar dom_d5_4 Sd5_4_goalM Sd5_4_pairsG Sd5_4_r1sG Sd5_4_r2sG Sd5_4_mpG Sd5_4_SD Sd5_4_SS Sd5_4_NN Sd5_4_htAt Sd5_4_idxH Sd5_4_ori 0 Sd5_4_pool6G Sd5_4_cutHitH s
theorem Sd5_4_z0 : ∀ i, 0 ≤ i → i < 0 → Sd5_4_Z 0 i = true := by omega
theorem Sd5_4_z1 : ∀ i, 0 ≤ i → i < 0 → Sd5_4_Z 1 i = true := by omega
theorem Sd5_4_z2 : ∀ i, 0 ≤ i → i < 0 → Sd5_4_Z 2 i = true := by omega
theorem Sd5_4_z3 : ∀ i, 0 ≤ i → i < 0 → Sd5_4_Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd5_4_z4 : ∀ i, 0 ≤ i → i < 1 → Sd5_4_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd5_4_Z 4) 1 0 = true)
theorem Sd5_4_z5_0 : span (Sd5_4_Z 5) 4 0 = true := by decide +kernel
theorem Sd5_4_z5_1 : span (Sd5_4_Z 5) 4 4 = true := by decide +kernel
theorem Sd5_4_z5_2 : span (Sd5_4_Z 5) 4 8 = true := by decide +kernel
theorem Sd5_4_z5_3 : span (Sd5_4_Z 5) 1 12 = true := by decide +kernel
theorem Sd5_4_z5 : ∀ i, 0 ≤ i → i < 13 → Sd5_4_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 8 then (if h1 : i < 4 then span_ok Sd5_4_z5_0 i (by omega) (by omega) else span_ok Sd5_4_z5_1 i (by omega) (by omega)) else (if h1 : i < 12 then span_ok Sd5_4_z5_2 i (by omega) (by omega) else span_ok Sd5_4_z5_3 i (by omega) (by omega)))
theorem Sd5_4_z6_0 : span (Sd5_4_Z 6) 4 0 = true := by decide +kernel
theorem Sd5_4_z6_1 : span (Sd5_4_Z 6) 4 4 = true := by decide +kernel
theorem Sd5_4_z6 : ∀ i, 0 ≤ i → i < 8 → Sd5_4_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd5_4_z6_0 i (by omega) (by omega) else span_ok Sd5_4_z6_1 i (by omega) (by omega))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd5_4_z7 : ∀ i, 0 ≤ i → i < 1 → Sd5_4_Z 7 i = true :=
  span_ok (by decide +kernel : span (Sd5_4_Z 7) 1 0 = true)
theorem Sd5_4_checked (s : Nat) (hs : s ≤ 7) : ∀ i < Sd5_4_NN s, Sd5_4_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd5_4_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_4_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_4_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_4_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_4_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_4_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_4_z6 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_4_z7 i (Nat.zero_le i) hi
def Sd5_4_RootG (s : Nat) : Bool :=
  scr dom_d5_4 Sd5_4_goalM s Sd5_4_pool6G Sd5_4_xsM || Sd5_4_cutHit s (Sd5_4_ori Sd5_4_xsM) || found Sd5_4_SS Sd5_4_NN Sd5_4_idx s (Sd5_4_ori Sd5_4_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd5_4_rootChecked : span Sd5_4_RootG 4 4 = true := by decide +kernel
theorem Sd5_4_proper_failG : ∀ zs ∈ Sd5_4_xsM.sublists, zs ≠ Sd5_4_xsM → unorientedCov Sd5_4_pairsG zs = false := by decide +kernel
theorem Sd5_4_noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_d5_4 Sd5_4_goalM s Sd5_4_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd5_4_rootChecked s hmin (by omega)
  unfold Sd5_4_RootG at hr
  rw [scr_no Sd5_4_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd5_4_cutHit_sound hcut (Sd5_4_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd5_4_SD_eq (by decide +kernel) Sd5_4_ori_ok Sd5_4_cutHitH_sound Sd5_4_checked s hs _ hf.1 (Run.perm hf.2 (Sd5_4_ori_ok h))
theorem Sd5_4_noCircuit : Lower dom_d5_4 roots_d5_4 goalT 8 :=
  noCircuit_gen (cap := 7) (pairs := Sd5_4_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd5_4_proper_failG Sd5_4_noRunFull
theorem low_d5_4 : Lower dom_d5_4 roots_d5_4 goalT 8 := Sd5_4_noCircuit

def dom_d1_0 : Nat := (6148914691236517205 * 18446744073709551616 + 6148914691236517205)
set_option maxRecDepth 100000 in
def roots_d1_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d1_0 : Lower dom_d1_0 roots_d1_0 goalT 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((5787213827046133840 * 18446744073709551616 + 5787213827046133840), 42, 46)] (by decide +kernel) (by decide +kernel) low_d5_4

def dom_d15_13 : Nat := (2305878194122661888 * 18446744073709551616 + 2305878194122661888)
set_option maxRecDepth 100000 in
def roots_d15_13 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d15_13 : List (Nat × Nat) := [((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), ((280375465148160 * 18446744073709551616 + 280375465148160), 8)]
theorem lowT_d15_13 : Lower dom_d23_22 roots_d23_22 (applyMoves isoMv_d15_13 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d23_22
theorem low_d15_13 : Lower dom_d15_13 roots_d15_13 goalT 4 :=
  lower_iso isoMv_d15_13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d15_13

def dom_d39_37 : Nat := (2314885530279477248 * 18446744073709551616 + 2314885530279477248)
set_option maxRecDepth 100000 in
def roots_d39_37 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def isoMv_d39_37 : List (Nat × Nat) := [((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), ((4294901760 * 18446744073709551616 + 4294901760), 16)]
theorem lowT_d39_37 : Lower dom_d23_22 roots_d23_22 (applyMoves isoMv_d39_37 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d23_22
theorem low_d39_37 : Lower dom_d39_37 roots_d39_37 goalT 4 :=
  lower_iso isoMv_d39_37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d39_37

def dom_d7_5 : Nat := (2314885530818453536 * 18446744073709551616 + 2314885530818453536)
set_option maxRecDepth 100000 in
def roots_d7_5 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd7_5_pairsG : List (Nat × Nat) := [(29, 61), (29, 93), (45, 61), (45, 109), (53, 61), (53, 117), (77, 93), (77, 109), (85, 93), (85, 117), (101, 109), (101, 117)]
set_option maxRecDepth 100000 in
def Sd7_5_r1sG : List Nat := [29, 29, 45, 45, 53, 53, 77, 77, 85, 85, 101, 101]
set_option maxRecDepth 100000 in
def Sd7_5_r2sG : List Nat := [61, 93, 61, 109, 61, 117, 93, 109, 93, 117, 109, 117]
def Sd7_5_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd7_5_pool6G : List Nat := []
def Sd7_5_xsM : List Nat := roots_d7_5.map (· &&& dom_d7_5)
def Sd7_5_goalM : Nat := goalT &&& dom_d7_5
def Sd7_5_NN : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 3
  | 6 => 1
  | _ => 0
def Sd7_5_dictT : Nat → List Nat
  | 0 => [(2305878194122661888 * 18446744073709551616 + 2305878194122661888), (2314850208468434944 * 18446744073709551616 + 2314850208468434944), (2314850209007403008 * 18446744073709551616 + 0), (2314885530279477248 * 18446744073709551616 + 0), (538976288 * 18446744073709551616 + 2314885530818453536), (2314850209007403008 * 18446744073709551616 + 2314850209007403008), (2314885530279477248 * 18446744073709551616 + 2314885530279477248), (2314885530818453536 * 18446744073709551616 + 0), (2305843009213693952 * 18446744073709551616 + 2305843009213693952), (35321811050528 * 18446744073709551616 + 35321811050528), (9007336695791648 * 18446744073709551616 + 9007336695791648)]
  | _ => []
def Sd7_5_wireAt (i : Nat) : Nat := (Sd7_5_dictT (i / 64)).getD (i % 64) 0
def Sd7_5_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd7_5_stT_L4 : Nat → List (List Nat)
  | 0 => [[4, 0, 5, 6, 7], [8, 0, 5, 6, 7], [0, 2, 5, 3, 6], [9, 10, 6, 7]]
  | _ => []
def Sd7_5_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 5, 6, 7], [10, 5, 6, 7], [0, 5, 3, 6, 7]]
  | _ => []
def Sd7_5_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 5, 6, 7]]
  | _ => []
def Sd7_5_stT : Nat → Nat → List (List Nat)
  | 3 => Sd7_5_stT_L3
  | 4 => Sd7_5_stT_L4
  | 5 => Sd7_5_stT_L5
  | 6 => Sd7_5_stT_L6
  | _ => fun _ => []
def Sd7_5_SS (s j : Nat) : List Nat := ((Sd7_5_stT s (j / 64)).getD (j % 64) []).map Sd7_5_wireAt
def Sd7_5_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd7_5_SS s j).map (fun w => (w, projBit Sd7_5_r1sG w, projBit Sd7_5_r2sG w))
theorem Sd7_5_SD_eq (s j : Nat) :
    Sd7_5_SD s j = (Sd7_5_SS s j).map (fun w => (w, projBit Sd7_5_r1sG w, projBit Sd7_5_r2sG w)) := rfl
def Sd7_5_htAt (s i : Nat) : Nat := hk 0 (Sd7_5_SS s i)
def Sd7_5_BM : Nat → Nat
  | 3 => 2
  | 4 => 7
  | 5 => 5
  | 6 => 2
  | _ => 1
def Sd7_5_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd7_5_btT_L4 : Nat → List Nat
  | 0 => [0, 1, 1, 1, 1, 3, 4]
  | _ => []
def Sd7_5_btT_L5 : Nat → List Nat
  | 0 => [0, 1, 2, 3, 3]
  | _ => []
def Sd7_5_btT_L6 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd7_5_btT : Nat → Nat → List Nat
  | 3 => Sd7_5_btT_L3
  | 4 => Sd7_5_btT_L4
  | 5 => Sd7_5_btT_L5
  | 6 => Sd7_5_btT_L6
  | _ => fun _ => []
def Sd7_5_btAt (s b : Nat) : Nat := (Sd7_5_btT s (b / 64)).getD (b % 64) 0
def Sd7_5_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd7_5_htAt s) (Sd7_5_NN s) h1 4 (Sd7_5_btAt s (h1 % Sd7_5_BM s))
def Sd7_5_idx (s : Nat) (zs : List Nat) : Nat := Sd7_5_idxH s (hk 0 zs)
def Sd7_5_hdT : Nat → List (Nat × Nat)
  | 0 => [(1, 0), (0, 0)]
  | _ => []
def Sd7_5_CM : Nat → Nat
  | 2 => 1
  | 3 => 3
  | 4 => 5
  | 5 => 2
  | _ => 1
def Sd7_5_cpT_L2 : Nat → List Nat
  | 0 => [278538108534784]
  | _ => []
def Sd7_5_cpT_L3 : Nat → List Nat
  | 0 => [4949260697601, 74860905562112, 68749546094593, 69487938699265]
  | _ => []
def Sd7_5_cpT_L4 : Nat → List Nat
  | 0 => [2969556418561, 30524150579200, 19817124397057, 20038625984513, 19733072183296, 43995389296640, 44758673522688, 14278282575873]
  | _ => []
def Sd7_5_cpT_L5 : Nat → List Nat
  | 0 => [49332680523776, 50096564994049]
  | _ => []
def Sd7_5_cpT : Nat → Nat → List Nat
  | 2 => Sd7_5_cpT_L2
  | 3 => Sd7_5_cpT_L3
  | 4 => Sd7_5_cpT_L4
  | 5 => Sd7_5_cpT_L5
  | _ => fun _ => []
def Sd7_5_cbT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd7_5_cbT_L3 : Nat → List Nat
  | 0 => [0, 2, 2, 4]
  | _ => []
def Sd7_5_cbT_L4 : Nat → List Nat
  | 0 => [0, 2, 4, 7, 8, 8]
  | _ => []
def Sd7_5_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 2]
  | _ => []
def Sd7_5_cbT : Nat → Nat → List Nat
  | 2 => Sd7_5_cbT_L2
  | 3 => Sd7_5_cbT_L3
  | 4 => Sd7_5_cbT_L4
  | 5 => Sd7_5_cbT_L5
  | _ => fun _ => []
def Sd7_5_cbAt (s b : Nat) : Nat := (Sd7_5_cbT s (b / 64)).getD (b % 64) 0
def Sd7_5_cpAt (s i : Nat) : Nat := (Sd7_5_cpT s (i / 64)).getD (i % 64) 0
def Sd7_5_cvAt (k : Nat) : Nat :=
  let e := (Sd7_5_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd7_5_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d15_13 roots_d15_13 4 s ws hint
  | 1 => checkCutEntry dom_d39_37 roots_d39_37 4 s ws hint
  | _ => false
def Sd7_5_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd7_5_cpAt s) (fun k => Sd7_5_checkCutByIdx s ws (Sd7_5_cvAt k)) (h1 / Sd7_5_CM s) 12
    (Sd7_5_cbAt s (h1 % Sd7_5_CM s)) (Sd7_5_cbAt s (h1 % Sd7_5_CM s + 1))
def Sd7_5_cutHit (s : Nat) (ws : List Nat) : Bool := Sd7_5_cutHitH s (hk 0 ws) ws
theorem Sd7_5_cutHitH_sound {u ys} (h : Sd7_5_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d7_5 Sd7_5_goalM u ys := by
  unfold Sd7_5_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd7_5_checkCutByIdx u ys (Sd7_5_cvAt k) = true := hk1
  unfold Sd7_5_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d15_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d39_37 _ hc
  · contradiction
theorem Sd7_5_cutHit_sound {u ys} (h : Sd7_5_cutHit u ys = true) : ¬ RunD dom_d7_5 Sd7_5_goalM u ys := Sd7_5_cutHitH_sound h
def Sd7_5_symsG : List (List (Nat × Nat)) := []
theorem Sd7_5_symsG_ok : Sd7_5_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d7_5 == dom_d7_5) && (applyMoves ms Sd7_5_goalM == Sd7_5_goalM)) = true := by decide +kernel
def Sd7_5_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (280375465148160 * 18446744073709551616 + 280375465148160), 8), (1, 2, (4294901760 * 18446744073709551616 + 4294901760), 16), (2, 3, 18446744069414584320, 32), (0, 1, (280375465148160 * 18446744073709551616 + 280375465148160), 8), (1, 2, (4294901760 * 18446744073709551616 + 4294901760), 16), (0, 1, (280375465148160 * 18446744073709551616 + 280375465148160), 8)]
set_option maxRecDepth 100000 in
def Sd7_5_xsG : List Nat := [(2305878194122661888 * 18446744073709551616 + 2305878194122661888), (2314850209007403008 * 18446744073709551616 + 2314850209007403008), (2314885530279477248 * 18446744073709551616 + 2314885530279477248), (2314885530818453536 * 18446744073709551616 + 0)]
def Sd7_5_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd7_5_symsG cz (hk 0 cz)
def Sd7_5_oriC (zs : List Nat) : List Nat := capply dom_d7_5 Sd7_5_goalM (csel (ckeys Sd7_5_xsG Sd7_5_goalM zs) Sd7_5_netG) zs
def Sd7_5_ori (zs : List Nat) : List Nat := Sd7_5_oriP (Sd7_5_oriC zs)
theorem Sd7_5_ori_ok {u ys} (h : RunD dom_d7_5 Sd7_5_goalM u ys) : RunD dom_d7_5 Sd7_5_goalM u (Sd7_5_ori ys) :=
  pickMin_runD 0 (Sd7_5_oriC ys) (capply_runD (csel (ckeys Sd7_5_xsG Sd7_5_goalM ys) Sd7_5_netG) ys h) Sd7_5_symsG (Sd7_5_oriC ys) (hk 0 (Sd7_5_oriC ys)) Sd7_5_symsG_ok (capply_runD (csel (ckeys Sd7_5_xsG Sd7_5_goalM ys) Sd7_5_netG) ys h)
def Sd7_5_Z (s : Nat) := bar dom_d7_5 Sd7_5_goalM Sd7_5_pairsG Sd7_5_r1sG Sd7_5_r2sG Sd7_5_mpG Sd7_5_SD Sd7_5_SS Sd7_5_NN Sd7_5_htAt Sd7_5_idxH Sd7_5_ori 0 Sd7_5_pool6G Sd7_5_cutHitH s
theorem Sd7_5_z0 : ∀ i, 0 ≤ i → i < 0 → Sd7_5_Z 0 i = true := by omega
theorem Sd7_5_z1 : ∀ i, 0 ≤ i → i < 0 → Sd7_5_Z 1 i = true := by omega
theorem Sd7_5_z2 : ∀ i, 0 ≤ i → i < 0 → Sd7_5_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd7_5_z3 : ∀ i, 0 ≤ i → i < 1 → Sd7_5_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd7_5_Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd7_5_z4 : ∀ i, 0 ≤ i → i < 4 → Sd7_5_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd7_5_Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd7_5_z5 : ∀ i, 0 ≤ i → i < 3 → Sd7_5_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd7_5_Z 5) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd7_5_z6 : ∀ i, 0 ≤ i → i < 1 → Sd7_5_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd7_5_Z 6) 1 0 = true)
theorem Sd7_5_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd7_5_NN s, Sd7_5_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd7_5_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd7_5_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd7_5_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd7_5_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd7_5_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd7_5_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd7_5_z6 i (Nat.zero_le i) hi
def Sd7_5_RootG (s : Nat) : Bool :=
  scr dom_d7_5 Sd7_5_goalM s Sd7_5_pool6G Sd7_5_xsM || Sd7_5_cutHit s (Sd7_5_ori Sd7_5_xsM) || found Sd7_5_SS Sd7_5_NN Sd7_5_idx s (Sd7_5_ori Sd7_5_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd7_5_rootChecked : span Sd7_5_RootG 4 3 = true := by decide +kernel
theorem Sd7_5_proper_failG : ∀ zs ∈ Sd7_5_xsM.sublists, zs ≠ Sd7_5_xsM → unorientedCov Sd7_5_pairsG zs = false := by decide +kernel
theorem Sd7_5_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d7_5 Sd7_5_goalM s Sd7_5_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd7_5_rootChecked s hmin (by omega)
  unfold Sd7_5_RootG at hr
  rw [scr_no Sd7_5_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd7_5_cutHit_sound hcut (Sd7_5_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd7_5_SD_eq (by decide +kernel) Sd7_5_ori_ok Sd7_5_cutHitH_sound Sd7_5_checked s hs _ hf.1 (Run.perm hf.2 (Sd7_5_ori_ok h))
theorem Sd7_5_noCircuit : Lower dom_d7_5 roots_d7_5 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd7_5_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd7_5_proper_failG Sd7_5_noRunFull
theorem low_d7_5 : Lower dom_d7_5 roots_d7_5 goalT 7 := Sd7_5_noCircuit

def dom_d3_1 : Nat := (2459565876494606882 * 18446744073709551616 + 2459565876494606882)
set_option maxRecDepth 100000 in
def roots_d3_1 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d3_1 : Lower dom_d3_1 roots_d3_1 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2314885530818453536 * 18446744073709551616 + 2314885530818453536), 105, 109)] (by decide +kernel) (by decide +kernel) low_d7_5

def dom_d1_1 : Nat := (12297829382473034410 * 18446744073709551616 + 12297829382473034410)
set_option maxRecDepth 100000 in
def roots_d1_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d1_1 : Lower dom_d1_1 roots_d1_1 goalT 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9838263505978427528 * 18446744073709551616 + 9838263505978427528), 45, 47)] (by decide +kernel) (by decide +kernel) low_d3_1

def dom_d2_0 : Nat := (3689348814741910323 * 18446744073709551616 + 3689348814741910323)
set_option maxRecDepth 100000 in
def roots_d2_0 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d2_0 : Lower dom_d2_0 roots_d2_0 goalT 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 56, 57)] (by decide +kernel) (by decide +kernel) low_d3_1

def dom_d4_4 : Nat := (17361641481138401520 * 18446744073709551616 + 17361641481138401520)
set_option maxRecDepth 100000 in
def roots_d4_4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d4_4 : Lower dom_d4_4 roots_d4_4 goalT 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((11574427654092267680 * 18446744073709551616 + 11574427654092267680), 60, 61)] (by decide +kernel) (by decide +kernel) low_d5_4

def dom_d41_40 : Nat := (6124988951712235520 * 18446744073709551616 + 6124988951712235520)
set_option maxRecDepth 100000 in
def roots_d41_40 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def isoMv_d41_40 : List (Nat × Nat) := [((4042322160 * 18446744073709551616 + 4042322160), 28), ((67555025218437360 * 18446744073709551616 + 67555025218437360), 4)]
theorem lowT_d41_40 : Lower dom_d13_12 roots_d13_12 (applyMoves isoMv_d41_40 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d13_12
theorem low_d41_40 : Lower dom_d41_40 roots_d41_40 goalT 4 :=
  lower_iso isoMv_d41_40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d41_40

def dom_d49_32 : Nat := (93823560581120 * 18446744073709551616 + 93823560581120)
set_option maxRecDepth 100000 in
def roots_d49_32 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

theorem low_d49_32 : Lower dom_d49_32 roots_d49_32 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((88304527605760 * 18446744073709551616 + 88304527605760), 42, 46)] (by decide +kernel) (by decide +kernel) low_d53_36

def dom_d35_34 : Nat := (4919131751843889152 * 18446744073709551616 + 4919131751843889152)
set_option maxRecDepth 100000 in
def roots_d35_34 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def isoMv_d35_34 : List (Nat × Nat) := [((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((3435973836 * 18446744073709551616 + 3435973836), 30), ((57421771435671756 * 18446744073709551616 + 57421771435671756), 6)]
theorem lowT_d35_34 : Lower dom_d13_12 roots_d13_12 (applyMoves isoMv_d35_34 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d13_12
theorem low_d35_34 : Lower dom_d35_34 roots_d35_34 goalT 4 :=
  lower_iso isoMv_d35_34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d35_34

def dom_d33_32 : Nat := (6148914689804861440 * 18446744073709551616 + 6148914689804861440)
set_option maxRecDepth 100000 in
def roots_d33_32 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def Sd33_32_pairsG : List (Nat × Nat) := [(38, 46), (38, 102), (42, 46), (44, 46), (44, 108), (48, 112), (50, 114), (52, 116), (54, 62), (54, 118), (56, 120), (58, 62), (58, 122), (60, 62), (60, 124), (96, 112), (98, 102), (98, 114), (100, 102), (100, 108), (100, 116), (104, 108), (104, 120), (106, 110), (106, 122)]
set_option maxRecDepth 100000 in
def Sd33_32_r1sG : List Nat := [38, 38, 42, 44, 44, 48, 50, 52, 54, 54, 56, 58, 58, 60, 60, 96, 98, 98, 100, 100, 100, 104, 104, 106, 106]
set_option maxRecDepth 100000 in
def Sd33_32_r2sG : List Nat := [46, 102, 46, 46, 108, 112, 114, 116, 62, 118, 120, 62, 122, 62, 124, 112, 102, 114, 102, 108, 116, 108, 120, 110, 122]
def Sd33_32_mpG : Nat := 2 ^ 25 - 1
set_option maxRecDepth 100000 in
def Sd33_32_pool6G : List Nat := []
def Sd33_32_xsM : List Nat := roots_d33_32.map (· &&& dom_d33_32)
def Sd33_32_goalM : Nat := goalT &&& dom_d33_32
def Sd33_32_NN : Nat → Nat
  | 4 => 1
  | 5 => 5
  | 6 => 1
  | _ => 0
def Sd33_32_dictT : Nat → List Nat
  | 0 => [(4919131751843889152 * 18446744073709551616 + 4919131751843889152), (5787213825698693120 * 18446744073709551616 + 5787213825698693120), (6124988951712235520 * 18446744073709551616 + 6124988951712235520), (6148820866244280320 * 18446744073709551616 + 6148914689804861440), (6148914689804861440 * 18446744073709551616 + 0), (4899991161369788416 * 18446744073709551616 + 4899991161369788416), (6148820866244280320 * 18446744073709551616 + 6148820866244280320), 6148914689804861440, (1229782937960972288 * 18446744073709551616 + 1229782937960972288), (4919131751843889152 * 18446744073709551616 + 0)]
  | _ => []
def Sd33_32_wireAt (i : Nat) : Nat := (Sd33_32_dictT (i / 64)).getD (i % 64) 0
def Sd33_32_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4]]
  | _ => []
def Sd33_32_stT_L5 : Nat → List (List Nat)
  | 0 => [[5, 0, 1, 2, 6, 4], [7, 0, 1, 2, 6], [8, 1, 2, 6, 4], [7, 0, 1, 2, 6, 4], [9, 0, 1, 2, 6, 4]]
  | _ => []
def Sd33_32_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 6, 4]]
  | _ => []
def Sd33_32_stT : Nat → Nat → List (List Nat)
  | 4 => Sd33_32_stT_L4
  | 5 => Sd33_32_stT_L5
  | 6 => Sd33_32_stT_L6
  | _ => fun _ => []
def Sd33_32_SS (s j : Nat) : List Nat := ((Sd33_32_stT s (j / 64)).getD (j % 64) []).map Sd33_32_wireAt
def Sd33_32_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd33_32_SS s j).map (fun w => (w, projBit Sd33_32_r1sG w, projBit Sd33_32_r2sG w))
theorem Sd33_32_SD_eq (s j : Nat) :
    Sd33_32_SD s j = (Sd33_32_SS s j).map (fun w => (w, projBit Sd33_32_r1sG w, projBit Sd33_32_r2sG w)) := rfl
def Sd33_32_htAt (s i : Nat) : Nat := hk 0 (Sd33_32_SS s i)
def Sd33_32_BM : Nat → Nat
  | 4 => 2
  | 5 => 8
  | 6 => 2
  | _ => 1
def Sd33_32_btT_L4 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd33_32_btT_L5 : Nat → List Nat
  | 0 => [0, 1, 1, 1, 2, 3, 3, 3]
  | _ => []
def Sd33_32_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd33_32_btT : Nat → Nat → List Nat
  | 4 => Sd33_32_btT_L4
  | 5 => Sd33_32_btT_L5
  | 6 => Sd33_32_btT_L6
  | _ => fun _ => []
def Sd33_32_btAt (s b : Nat) : Nat := (Sd33_32_btT s (b / 64)).getD (b % 64) 0
def Sd33_32_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd33_32_htAt s) (Sd33_32_NN s) h1 4 (Sd33_32_btAt s (h1 % Sd33_32_BM s))
def Sd33_32_idx (s : Nat) (zs : List Nat) : Nat := Sd33_32_idxH s (hk 0 zs)
def Sd33_32_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (3, 0), (1, 0), (2, 0)]
  | _ => []
def Sd33_32_CM : Nat → Nat
  | 4 => 3
  | 5 => 11
  | _ => 1
def Sd33_32_cpT_L4 : Nat → List Nat
  | 0 => [36624144203777, 37694932451330, 21942332555264, 85762144010241]
  | _ => []
def Sd33_32_cpT_L5 : Nat → List Nat
  | 0 => [2576617766912, 7947686969344, 3239804076032, 5984272515072, 10532159225856, 11366561808384, 19994110918659, 5876331315202, 14713683705856, 12331378999298, 22570300932099, 13848919932931, 15868732571651, 16350003068928, 17065811640320, 7420815605762, 1349291802627, 9481294774275, 10341597118464, 23348111802370]
  | _ => []
def Sd33_32_cpT : Nat → Nat → List Nat
  | 4 => Sd33_32_cpT_L4
  | 5 => Sd33_32_cpT_L5
  | _ => fun _ => []
def Sd33_32_cbT_L4 : Nat → List Nat
  | 0 => [0, 2, 2, 4]
  | _ => []
def Sd33_32_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 2, 7, 9, 9, 9, 11, 15, 16, 16, 20]
  | _ => []
def Sd33_32_cbT : Nat → Nat → List Nat
  | 4 => Sd33_32_cbT_L4
  | 5 => Sd33_32_cbT_L5
  | _ => fun _ => []
def Sd33_32_cbAt (s b : Nat) : Nat := (Sd33_32_cbT s (b / 64)).getD (b % 64) 0
def Sd33_32_cpAt (s i : Nat) : Nat := (Sd33_32_cpT s (i / 64)).getD (i % 64) 0
def Sd33_32_cvAt (k : Nat) : Nat :=
  let e := (Sd33_32_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd33_32_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d37_36 roots_d37_36 5 s ws hint
  | 1 => checkCutEntry dom_d41_40 roots_d41_40 4 s ws hint
  | 2 => checkCutEntry dom_d49_32 roots_d49_32 5 s ws hint
  | 3 => checkCutEntry dom_d35_34 roots_d35_34 4 s ws hint
  | _ => false
def Sd33_32_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd33_32_cpAt s) (fun k => Sd33_32_checkCutByIdx s ws (Sd33_32_cvAt k)) (h1 / Sd33_32_CM s) 12
    (Sd33_32_cbAt s (h1 % Sd33_32_CM s)) (Sd33_32_cbAt s (h1 % Sd33_32_CM s + 1))
def Sd33_32_cutHit (s : Nat) (ws : List Nat) : Bool := Sd33_32_cutHitH s (hk 0 ws) ws
theorem Sd33_32_cutHitH_sound {u ys} (h : Sd33_32_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d33_32 Sd33_32_goalM u ys := by
  unfold Sd33_32_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd33_32_checkCutByIdx u ys (Sd33_32_cvAt k) = true := hk1
  unfold Sd33_32_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d37_36 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d41_40 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d49_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d35_34 _ hc
  · contradiction
theorem Sd33_32_cutHit_sound {u ys} (h : Sd33_32_cutHit u ys = true) : ¬ RunD dom_d33_32 Sd33_32_goalM u ys := Sd33_32_cutHitH_sound h
def Sd33_32_symsG : List (List (Nat × Nat)) := []
theorem Sd33_32_symsG_ok : Sd33_32_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d33_32 == dom_d33_32) && (applyMoves ms Sd33_32_goalM == Sd33_32_goalM)) = true := by decide +kernel
def Sd33_32_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (57421771435671756 * 18446744073709551616 + 57421771435671756), 6)]
set_option maxRecDepth 100000 in
def Sd33_32_xsG : List Nat := [(4919131751843889152 * 18446744073709551616 + 4919131751843889152), (6124988951712235520 * 18446744073709551616 + 6124988951712235520)]
def Sd33_32_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd33_32_symsG cz (hk 0 cz)
def Sd33_32_oriC (zs : List Nat) : List Nat := capply dom_d33_32 Sd33_32_goalM (csel (ckeys Sd33_32_xsG Sd33_32_goalM zs) Sd33_32_netG) zs
def Sd33_32_ori (zs : List Nat) : List Nat := Sd33_32_oriP (Sd33_32_oriC zs)
theorem Sd33_32_ori_ok {u ys} (h : RunD dom_d33_32 Sd33_32_goalM u ys) : RunD dom_d33_32 Sd33_32_goalM u (Sd33_32_ori ys) :=
  pickMin_runD 0 (Sd33_32_oriC ys) (capply_runD (csel (ckeys Sd33_32_xsG Sd33_32_goalM ys) Sd33_32_netG) ys h) Sd33_32_symsG (Sd33_32_oriC ys) (hk 0 (Sd33_32_oriC ys)) Sd33_32_symsG_ok (capply_runD (csel (ckeys Sd33_32_xsG Sd33_32_goalM ys) Sd33_32_netG) ys h)
def Sd33_32_Z (s : Nat) := bar dom_d33_32 Sd33_32_goalM Sd33_32_pairsG Sd33_32_r1sG Sd33_32_r2sG Sd33_32_mpG Sd33_32_SD Sd33_32_SS Sd33_32_NN Sd33_32_htAt Sd33_32_idxH Sd33_32_ori 0 Sd33_32_pool6G Sd33_32_cutHitH s
theorem Sd33_32_z0 : ∀ i, 0 ≤ i → i < 0 → Sd33_32_Z 0 i = true := by omega
theorem Sd33_32_z1 : ∀ i, 0 ≤ i → i < 0 → Sd33_32_Z 1 i = true := by omega
theorem Sd33_32_z2 : ∀ i, 0 ≤ i → i < 0 → Sd33_32_Z 2 i = true := by omega
theorem Sd33_32_z3 : ∀ i, 0 ≤ i → i < 0 → Sd33_32_Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd33_32_z4 : ∀ i, 0 ≤ i → i < 1 → Sd33_32_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd33_32_Z 4) 1 0 = true)
theorem Sd33_32_z5_0 : span (Sd33_32_Z 5) 4 0 = true := by decide +kernel
theorem Sd33_32_z5_1 : span (Sd33_32_Z 5) 1 4 = true := by decide +kernel
theorem Sd33_32_z5 : ∀ i, 0 ≤ i → i < 5 → Sd33_32_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd33_32_z5_0 i (by omega) (by omega) else span_ok Sd33_32_z5_1 i (by omega) (by omega))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd33_32_z6 : ∀ i, 0 ≤ i → i < 1 → Sd33_32_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd33_32_Z 6) 1 0 = true)
theorem Sd33_32_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd33_32_NN s, Sd33_32_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd33_32_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd33_32_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd33_32_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd33_32_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd33_32_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd33_32_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd33_32_z6 i (Nat.zero_le i) hi
def Sd33_32_RootG (s : Nat) : Bool :=
  scr dom_d33_32 Sd33_32_goalM s Sd33_32_pool6G Sd33_32_xsM || Sd33_32_cutHit s (Sd33_32_ori Sd33_32_xsM) || found Sd33_32_SS Sd33_32_NN Sd33_32_idx s (Sd33_32_ori Sd33_32_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd33_32_rootChecked : span Sd33_32_RootG 3 4 = true := by decide +kernel
theorem Sd33_32_proper_failG : ∀ zs ∈ Sd33_32_xsM.sublists, zs ≠ Sd33_32_xsM → unorientedCov Sd33_32_pairsG zs = false := by decide +kernel
theorem Sd33_32_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d33_32 Sd33_32_goalM s Sd33_32_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd33_32_rootChecked s hmin (by omega)
  unfold Sd33_32_RootG at hr
  rw [scr_no Sd33_32_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd33_32_cutHit_sound hcut (Sd33_32_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd33_32_SD_eq (by decide +kernel) Sd33_32_ori_ok Sd33_32_cutHitH_sound Sd33_32_checked s hs _ hf.1 (Run.perm hf.2 (Sd33_32_ori_ok h))
theorem Sd33_32_noCircuit : Lower dom_d33_32 roots_d33_32 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd33_32_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd33_32_proper_failG Sd33_32_noRunFull
theorem low_d33_32 : Lower dom_d33_32 roots_d33_32 goalT 7 := Sd33_32_noCircuit

def dom_d32_32 : Nat := (18446744069414584320 * 18446744073709551616 + 18446744069414584320)
set_option maxRecDepth 100000 in
def roots_d32_32 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d32_32 : Lower dom_d32_32 roots_d32_32 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((12297829379609722880 * 18446744073709551616 + 12297829379609722880), 56, 57)] (by decide +kernel) (by decide +kernel) low_d33_32

def dom_d37_37 : Nat := (11574427651397386240 * 18446744073709551616 + 11574427651397386240)
set_option maxRecDepth 100000 in
def roots_d37_37 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d37_37 : Lower dom_d37_37 roots_d37_37 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9259542121117908992 * 18446744073709551616 + 9259542121117908992), 45, 47)] (by decide +kernel) (by decide +kernel) low_d39_37

def dom_d38_36 : Nat := (3472328295419215872 * 18446744073709551616 + 3472328295419215872)
set_option maxRecDepth 100000 in
def roots_d38_36 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d38_36 : Lower dom_d38_36 roots_d38_36 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2314885530279477248 * 18446744073709551616 + 2314885530279477248), 60, 61)] (by decide +kernel) (by decide +kernel) low_d39_37

def dom_d36_36 : Nat := (17361641477096079360 * 18446744073709551616 + 17361641477096079360)
set_option maxRecDepth 100000 in
def roots_d36_36 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def Sd36_36_pairsG : List (Nat × Nat) := [(38, 46), (38, 102), (39, 47), (39, 103), (44, 46), (44, 108), (45, 47), (45, 61), (45, 109), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (60, 61), (60, 62), (60, 124), (100, 102), (100, 108), (100, 116), (101, 103), (101, 109), (101, 117)]
set_option maxRecDepth 100000 in
def Sd36_36_r1sG : List Nat := [38, 38, 39, 39, 44, 44, 45, 45, 45, 52, 53, 53, 54, 54, 55, 55, 60, 60, 60, 100, 100, 100, 101, 101, 101]
set_option maxRecDepth 100000 in
def Sd36_36_r2sG : List Nat := [46, 102, 47, 103, 46, 108, 47, 61, 109, 116, 61, 117, 62, 118, 63, 119, 61, 62, 124, 102, 108, 116, 103, 109, 117]
def Sd36_36_mpG : Nat := 2 ^ 25 - 1
set_option maxRecDepth 100000 in
def Sd36_36_pool6G : List Nat := []
def Sd36_36_xsM : List Nat := roots_d36_36.map (· &&& dom_d36_36)
def Sd36_36_goalM : Nat := goalT &&& dom_d36_36
def Sd36_36_NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 6
  | 6 => 1
  | _ => 0
def Sd36_36_dictT : Nat → List Nat
  | 0 => [(11574427651397386240 * 18446744073709551616 + 11574427651397386240), (17348130472055537664 * 18446744073709551616 + 13889313181676863488), (17361376563513262080 * 18446744073709551616 + 17361376563513262080), (17361641477096079360 * 18446744073709551616 + 17294086451893370880), (13889313181676863488 * 18446744073709551616 + 13889313181676863488), (17294086451893370880 * 18446744073709551616 + 0), (17294086451893370880 * 18446744073709551616 + 17294086451893370880), (17361640446303928320 * 18446744073709551616 + 17361376563513262080), (17361641477096079360 * 18446744073709551616 + 0), 17361641477096079360, (67555025202708480 * 18446744073709551616 + 67555025202708480)]
  | _ => []
def Sd36_36_wireAt (i : Nat) : Nat := (Sd36_36_dictT (i / 64)).getD (i % 64) 0
def Sd36_36_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd36_36_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 4, 5, 2, 3], [0, 4, 6, 7, 8], [0, 6, 1, 2, 8]]
  | _ => []
def Sd36_36_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 4, 6, 2, 8, 3], [9, 0, 4, 6, 2], [10, 0, 4, 6, 2, 8], [0, 4, 5, 6, 2, 8], [9, 0, 4, 6, 2, 8], [10, 0, 4, 2, 8]]
  | _ => []
def Sd36_36_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 4, 6, 2, 8]]
  | _ => []
def Sd36_36_stT : Nat → Nat → List (List Nat)
  | 3 => Sd36_36_stT_L3
  | 4 => Sd36_36_stT_L4
  | 5 => Sd36_36_stT_L5
  | 6 => Sd36_36_stT_L6
  | _ => fun _ => []
def Sd36_36_SS (s j : Nat) : List Nat := ((Sd36_36_stT s (j / 64)).getD (j % 64) []).map Sd36_36_wireAt
def Sd36_36_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd36_36_SS s j).map (fun w => (w, projBit Sd36_36_r1sG w, projBit Sd36_36_r2sG w))
theorem Sd36_36_SD_eq (s j : Nat) :
    Sd36_36_SD s j = (Sd36_36_SS s j).map (fun w => (w, projBit Sd36_36_r1sG w, projBit Sd36_36_r2sG w)) := rfl
def Sd36_36_htAt (s i : Nat) : Nat := hk 0 (Sd36_36_SS s i)
def Sd36_36_BM : Nat → Nat
  | 3 => 2
  | 4 => 5
  | 5 => 10
  | 6 => 2
  | _ => 1
def Sd36_36_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd36_36_btT_L4 : Nat → List Nat
  | 0 => [0, 0, 0, 2, 2]
  | _ => []
def Sd36_36_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 0, 0, 0, 1, 1, 3, 3, 5]
  | _ => []
def Sd36_36_btT_L6 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd36_36_btT : Nat → Nat → List Nat
  | 3 => Sd36_36_btT_L3
  | 4 => Sd36_36_btT_L4
  | 5 => Sd36_36_btT_L5
  | 6 => Sd36_36_btT_L6
  | _ => fun _ => []
def Sd36_36_btAt (s b : Nat) : Nat := (Sd36_36_btT s (b / 64)).getD (b % 64) 0
def Sd36_36_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd36_36_htAt s) (Sd36_36_NN s) h1 4 (Sd36_36_btAt s (h1 % Sd36_36_BM s))
def Sd36_36_idx (s : Nat) (zs : List Nat) : Nat := Sd36_36_idxH s (hk 0 zs)
def Sd36_36_hdT : Nat → List (Nat × Nat)
  | 0 => [(3, 0), (1, 0), (0, 0), (2, 0)]
  | _ => []
def Sd36_36_CM : Nat → Nat
  | 4 => 4
  | 5 => 16
  | _ => 1
def Sd36_36_cpT_L4 : Nat → List Nat
  | 0 => [3458738356224, 51772310159362, 22435871719426, 35797555281923, 5407662538753, 38470181519362, 49223396818945]
  | _ => []
def Sd36_36_cpT_L5 : Nat → List Nat
  | 0 => [6071953850368, 6083890839552, 5692376023040, 16168517238787, 2031144468480, 12034269577218, 205073547266, 16973145440258, 1275340128257, 2099454279682, 9179854077955, 432432676867, 9636483497985, 9663861424131, 10460597649410, 12213391261698, 5267649986562, 6091764137986, 14782630658050, 5608967897090, 111905472515, 4179392069635, 8069258084355, 298764664835, 7358199431168, 12871659552770, 13695773704194, 5936502865922, 12701803020288, 14506909040643]
  | _ => []
def Sd36_36_cpT : Nat → Nat → List Nat
  | 4 => Sd36_36_cpT_L4
  | 5 => Sd36_36_cpT_L5
  | _ => fun _ => []
def Sd36_36_cbT_L4 : Nat → List Nat
  | 0 => [0, 2, 4, 5, 7]
  | _ => []
def Sd36_36_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 2, 4, 6, 8, 11, 16, 19, 19, 20, 20, 23, 23, 27, 28, 30]
  | _ => []
def Sd36_36_cbT : Nat → Nat → List Nat
  | 4 => Sd36_36_cbT_L4
  | 5 => Sd36_36_cbT_L5
  | _ => fun _ => []
def Sd36_36_cbAt (s b : Nat) : Nat := (Sd36_36_cbT s (b / 64)).getD (b % 64) 0
def Sd36_36_cpAt (s i : Nat) : Nat := (Sd36_36_cpT s (i / 64)).getD (i % 64) 0
def Sd36_36_cvAt (k : Nat) : Nat :=
  let e := (Sd36_36_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd36_36_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d37_36 roots_d37_36 5 s ws hint
  | 1 => checkCutEntry dom_d37_37 roots_d37_37 5 s ws hint
  | 2 => checkCutEntry dom_d38_36 roots_d38_36 5 s ws hint
  | 3 => checkCutEntry dom_d53_36 roots_d53_36 4 s ws hint
  | _ => false
def Sd36_36_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd36_36_cpAt s) (fun k => Sd36_36_checkCutByIdx s ws (Sd36_36_cvAt k)) (h1 / Sd36_36_CM s) 12
    (Sd36_36_cbAt s (h1 % Sd36_36_CM s)) (Sd36_36_cbAt s (h1 % Sd36_36_CM s + 1))
def Sd36_36_cutHit (s : Nat) (ws : List Nat) : Bool := Sd36_36_cutHitH s (hk 0 ws) ws
theorem Sd36_36_cutHitH_sound {u ys} (h : Sd36_36_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d36_36 Sd36_36_goalM u ys := by
  unfold Sd36_36_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd36_36_checkCutByIdx u ys (Sd36_36_cvAt k) = true := hk1
  unfold Sd36_36_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d37_36 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d37_37 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d38_36 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d53_36 _ hc
  · contradiction
theorem Sd36_36_cutHit_sound {u ys} (h : Sd36_36_cutHit u ys = true) : ¬ RunD dom_d36_36 Sd36_36_goalM u ys := Sd36_36_cutHitH_sound h
def Sd36_36_symsG : List (List (Nat × Nat)) := []
theorem Sd36_36_symsG_ok : Sd36_36_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d36_36 == dom_d36_36) && (applyMoves ms Sd36_36_goalM == Sd36_36_goalM)) = true := by decide +kernel
def Sd36_36_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd36_36_xsG : List Nat := []
def Sd36_36_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd36_36_symsG cz (hk 0 cz)
def Sd36_36_oriC (zs : List Nat) : List Nat := capply dom_d36_36 Sd36_36_goalM (csel (ckeys Sd36_36_xsG Sd36_36_goalM zs) Sd36_36_netG) zs
def Sd36_36_ori (zs : List Nat) : List Nat := Sd36_36_oriP (Sd36_36_oriC zs)
theorem Sd36_36_ori_ok {u ys} (h : RunD dom_d36_36 Sd36_36_goalM u ys) : RunD dom_d36_36 Sd36_36_goalM u (Sd36_36_ori ys) :=
  pickMin_runD 0 (Sd36_36_oriC ys) (capply_runD (csel (ckeys Sd36_36_xsG Sd36_36_goalM ys) Sd36_36_netG) ys h) Sd36_36_symsG (Sd36_36_oriC ys) (hk 0 (Sd36_36_oriC ys)) Sd36_36_symsG_ok (capply_runD (csel (ckeys Sd36_36_xsG Sd36_36_goalM ys) Sd36_36_netG) ys h)
def Sd36_36_Z (s : Nat) := bar dom_d36_36 Sd36_36_goalM Sd36_36_pairsG Sd36_36_r1sG Sd36_36_r2sG Sd36_36_mpG Sd36_36_SD Sd36_36_SS Sd36_36_NN Sd36_36_htAt Sd36_36_idxH Sd36_36_ori 0 Sd36_36_pool6G Sd36_36_cutHitH s
theorem Sd36_36_z0 : ∀ i, 0 ≤ i → i < 0 → Sd36_36_Z 0 i = true := by omega
theorem Sd36_36_z1 : ∀ i, 0 ≤ i → i < 0 → Sd36_36_Z 1 i = true := by omega
theorem Sd36_36_z2 : ∀ i, 0 ≤ i → i < 0 → Sd36_36_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd36_36_z3 : ∀ i, 0 ≤ i → i < 1 → Sd36_36_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd36_36_Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd36_36_z4 : ∀ i, 0 ≤ i → i < 3 → Sd36_36_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd36_36_Z 4) 3 0 = true)
theorem Sd36_36_z5_0 : span (Sd36_36_Z 5) 4 0 = true := by decide +kernel
theorem Sd36_36_z5_1 : span (Sd36_36_Z 5) 2 4 = true := by decide +kernel
theorem Sd36_36_z5 : ∀ i, 0 ≤ i → i < 6 → Sd36_36_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd36_36_z5_0 i (by omega) (by omega) else span_ok Sd36_36_z5_1 i (by omega) (by omega))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd36_36_z6 : ∀ i, 0 ≤ i → i < 1 → Sd36_36_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd36_36_Z 6) 1 0 = true)
theorem Sd36_36_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd36_36_NN s, Sd36_36_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd36_36_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd36_36_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd36_36_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd36_36_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd36_36_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd36_36_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd36_36_z6 i (Nat.zero_le i) hi
def Sd36_36_RootG (s : Nat) : Bool :=
  scr dom_d36_36 Sd36_36_goalM s Sd36_36_pool6G Sd36_36_xsM || Sd36_36_cutHit s (Sd36_36_ori Sd36_36_xsM) || found Sd36_36_SS Sd36_36_NN Sd36_36_idx s (Sd36_36_ori Sd36_36_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd36_36_rootChecked : span Sd36_36_RootG 3 4 = true := by decide +kernel
theorem Sd36_36_proper_failG : ∀ zs ∈ Sd36_36_xsM.sublists, zs ≠ Sd36_36_xsM → unorientedCov Sd36_36_pairsG zs = false := by decide +kernel
theorem Sd36_36_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d36_36 Sd36_36_goalM s Sd36_36_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd36_36_rootChecked s hmin (by omega)
  unfold Sd36_36_RootG at hr
  rw [scr_no Sd36_36_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd36_36_cutHit_sound hcut (Sd36_36_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd36_36_SD_eq (by decide +kernel) Sd36_36_ori_ok Sd36_36_cutHitH_sound Sd36_36_checked s hs _ hf.1 (Run.perm hf.2 (Sd36_36_ori_ok h))
theorem Sd36_36_noCircuit : Lower dom_d36_36 roots_d36_36 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd36_36_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd36_36_proper_failG Sd36_36_noRunFull
theorem low_d36_36 : Lower dom_d36_36 roots_d36_36 goalT 7 := Sd36_36_noCircuit

def dom_d23_17 : Nat := (144678138062962688 * 18446744073709551616 + 144678138062962688)
set_option maxRecDepth 100000 in
def roots_d23_17 : List Nat := [xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d23_17 : List (Nat × Nat) := [((723401728380766730 * 18446744073709551616 + 723401728380766730), 3), ((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), (18446462603027742720, 48), ((4294901760 * 18446744073709551616 + 4294901760), 16)]
theorem lowT_d23_17 : Lower dom_d71_68 roots_d71_68 (applyMoves isoMv_d23_17 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d71_68
theorem low_d23_17 : Lower dom_d23_17 roots_d23_17 goalT 4 :=
  lower_iso isoMv_d23_17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d23_17

def dom_d22_16 : Nat := (217017207094444032 * 18446744073709551616 + 217017207094444032)
set_option maxRecDepth 100000 in
def roots_d22_16 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d22_16 : Lower dom_d22_16 roots_d22_16 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((144678138062962688 * 18446744073709551616 + 144678138062962688), 56, 57)] (by decide +kernel) (by decide +kernel) low_d23_17

def dom_d11_9 : Nat := (2449995581255328256 * 18446744073709551616 + 2449995581255328256)
set_option maxRecDepth 100000 in
def roots_d11_9 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d11_9 : Lower dom_d11_9 roots_d11_9 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2305878194122661888 * 18446744073709551616 + 2305878194122661888), 105, 109)] (by decide +kernel) (by decide +kernel) low_d15_13

def dom_d9_9 : Nat := (12249977906276641280 * 18446744073709551616 + 12249977906276641280)
set_option maxRecDepth 100000 in
def roots_d9_9 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d9_9 : Lower dom_d9_9 roots_d9_9 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9799982325021313024 * 18446744073709551616 + 9799982325021313024), 45, 47)] (by decide +kernel) (by decide +kernel) low_d11_9

def dom_d8_8 : Nat := (18374966859414961920 * 18446744073709551616 + 18374966859414961920)
set_option maxRecDepth 100000 in
def roots_d8_8 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d8_8 : Lower dom_d8_8 roots_d8_8 goalT 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((12249977906276641280 * 18446744073709551616 + 12249977906276641280), 56, 57)] (by decide +kernel) (by decide +kernel) low_d9_9

def dom_d67_64 : Nat := (1229782938247303441 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d67_64 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d67_64 : Lower dom_d67_64 roots_d67_64 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1157442765409226768 * 18446744073709551616 + 0), 104, 108)] (by decide +kernel) (by decide +kernel) low_d71_68

def dom_d65_64 : Nat := (6148914691236517205 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d65_64 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d65_64 : Lower dom_d65_64 roots_d65_64 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4919131752989213764 * 18446744073709551616 + 0), 100, 102)] (by decide +kernel) (by decide +kernel) low_d67_64

def dom_d40_40 : Nat := (18374966855136706560 * 18446744073709551616 + 18374966855136706560)
set_option maxRecDepth 100000 in
def roots_d40_40 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d40_40 : Lower dom_d40_40 roots_d40_40 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((12249977903424471040 * 18446744073709551616 + 12249977903424471040), 56, 57)] (by decide +kernel) (by decide +kernel) low_d41_40

def dom_d23_19 : Nat := (578712552251850752 * 18446744073709551616 + 578712552251850752)
set_option maxRecDepth 100000 in
def roots_d23_19 : List Nat := [xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d23_19 : List (Nat × Nat) := [((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), ((723401728380766730 * 18446744073709551616 + 723401728380766730), 3)]
theorem lowT_d23_19 : Lower dom_d23_22 roots_d23_22 (applyMoves isoMv_d23_19 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d23_22
theorem low_d23_19 : Lower dom_d23_19 roots_d23_19 goalT 4 :=
  lower_iso isoMv_d23_19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d23_19

def dom_d7_3 : Nat := (578721382704613384 * 18446744073709551616 + 578721382704613384)
set_option maxRecDepth 100000 in
def roots_d7_3 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_3 : Lower dom_d7_3 roots_d7_3 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((578712552251850752 * 18446744073709551616 + 578712552251850752), 43, 59)] (by decide +kernel) (by decide +kernel) low_d23_19

def dom_d23_23 : Nat := (9259400836029612032 * 18446744073709551616 + 9259400836029612032)
set_option maxRecDepth 100000 in
def roots_d23_23 : List Nat := [xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd23_23_pairsG : List (Nat × Nat) := [(31, 63), (31, 95), (55, 63), (55, 119), (87, 95), (87, 119)]
set_option maxRecDepth 100000 in
def Sd23_23_r1sG : List Nat := [31, 31, 55, 55, 87, 87]
set_option maxRecDepth 100000 in
def Sd23_23_r2sG : List Nat := [63, 95, 63, 119, 95, 119]
def Sd23_23_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd23_23_pool6G : List Nat := []
def Sd23_23_xsM : List Nat := roots_d23_23.map (· &&& dom_d23_23)
def Sd23_23_goalM : Nat := goalT &&& dom_d23_23
def Sd23_23_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd23_23_dictT : Nat → List Nat
  | 0 => [(9223372039002259456 * 18446744073709551616 + 9223372039002259456), (9259400833873739776 * 18446744073709551616 + 9259400833873739776), (9259400836029612032 * 18446744073709551616 + 0)]
  | _ => []
def Sd23_23_wireAt (i : Nat) : Nat := (Sd23_23_dictT (i / 64)).getD (i % 64) 0
def Sd23_23_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd23_23_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd23_23_stT : Nat → Nat → List (List Nat)
  | 2 => Sd23_23_stT_L2
  | 3 => Sd23_23_stT_L3
  | _ => fun _ => []
def Sd23_23_SS (s j : Nat) : List Nat := ((Sd23_23_stT s (j / 64)).getD (j % 64) []).map Sd23_23_wireAt
def Sd23_23_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd23_23_SS s j).map (fun w => (w, projBit Sd23_23_r1sG w, projBit Sd23_23_r2sG w))
theorem Sd23_23_SD_eq (s j : Nat) :
    Sd23_23_SD s j = (Sd23_23_SS s j).map (fun w => (w, projBit Sd23_23_r1sG w, projBit Sd23_23_r2sG w)) := rfl
def Sd23_23_htAt (s i : Nat) : Nat := hk 0 (Sd23_23_SS s i)
def Sd23_23_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd23_23_btT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd23_23_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd23_23_btT : Nat → Nat → List Nat
  | 2 => Sd23_23_btT_L2
  | 3 => Sd23_23_btT_L3
  | _ => fun _ => []
def Sd23_23_btAt (s b : Nat) : Nat := (Sd23_23_btT s (b / 64)).getD (b % 64) 0
def Sd23_23_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd23_23_htAt s) (Sd23_23_NN s) h1 4 (Sd23_23_btAt s (h1 % Sd23_23_BM s))
def Sd23_23_idx (s : Nat) (zs : List Nat) : Nat := Sd23_23_idxH s (hk 0 zs)
def Sd23_23_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd23_23_CM : Nat → Nat
  | _ => 1
def Sd23_23_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd23_23_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd23_23_cbAt (s b : Nat) : Nat := (Sd23_23_cbT s (b / 64)).getD (b % 64) 0
def Sd23_23_cpAt (s i : Nat) : Nat := (Sd23_23_cpT s (i / 64)).getD (i % 64) 0
def Sd23_23_cvAt (k : Nat) : Nat :=
  let e := (Sd23_23_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd23_23_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd23_23_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd23_23_cpAt s) (fun k => Sd23_23_checkCutByIdx s ws (Sd23_23_cvAt k)) (h1 / Sd23_23_CM s) 12
    (Sd23_23_cbAt s (h1 % Sd23_23_CM s)) (Sd23_23_cbAt s (h1 % Sd23_23_CM s + 1))
def Sd23_23_cutHit (s : Nat) (ws : List Nat) : Bool := Sd23_23_cutHitH s (hk 0 ws) ws
theorem Sd23_23_cutHitH_sound {u ys} (h : Sd23_23_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d23_23 Sd23_23_goalM u ys := by
  unfold Sd23_23_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd23_23_checkCutByIdx u ys (Sd23_23_cvAt k) = true := hk1
  unfold Sd23_23_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd23_23_cutHit_sound {u ys} (h : Sd23_23_cutHit u ys = true) : ¬ RunD dom_d23_23 Sd23_23_goalM u ys := Sd23_23_cutHitH_sound h
def Sd23_23_symsG : List (List (Nat × Nat)) := []
theorem Sd23_23_symsG_ok : Sd23_23_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d23_23 == dom_d23_23) && (applyMoves ms Sd23_23_goalM == Sd23_23_goalM)) = true := by decide +kernel
def Sd23_23_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (4278255360 * 18446744073709551616 + 4278255360), 24), (1, 2, 18446744069414584320, 32), (0, 1, (4278255360 * 18446744073709551616 + 4278255360), 24)]
set_option maxRecDepth 100000 in
def Sd23_23_xsG : List Nat := [(9223372039002259456 * 18446744073709551616 + 9223372039002259456), (9259400833873739776 * 18446744073709551616 + 9259400833873739776), (9259400836029612032 * 18446744073709551616 + 0)]
def Sd23_23_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd23_23_symsG cz (hk 0 cz)
def Sd23_23_oriC (zs : List Nat) : List Nat := capply dom_d23_23 Sd23_23_goalM (csel (ckeys Sd23_23_xsG Sd23_23_goalM zs) Sd23_23_netG) zs
def Sd23_23_ori (zs : List Nat) : List Nat := Sd23_23_oriP (Sd23_23_oriC zs)
theorem Sd23_23_ori_ok {u ys} (h : RunD dom_d23_23 Sd23_23_goalM u ys) : RunD dom_d23_23 Sd23_23_goalM u (Sd23_23_ori ys) :=
  pickMin_runD 0 (Sd23_23_oriC ys) (capply_runD (csel (ckeys Sd23_23_xsG Sd23_23_goalM ys) Sd23_23_netG) ys h) Sd23_23_symsG (Sd23_23_oriC ys) (hk 0 (Sd23_23_oriC ys)) Sd23_23_symsG_ok (capply_runD (csel (ckeys Sd23_23_xsG Sd23_23_goalM ys) Sd23_23_netG) ys h)
def Sd23_23_Z (s : Nat) := bar dom_d23_23 Sd23_23_goalM Sd23_23_pairsG Sd23_23_r1sG Sd23_23_r2sG Sd23_23_mpG Sd23_23_SD Sd23_23_SS Sd23_23_NN Sd23_23_htAt Sd23_23_idxH Sd23_23_ori 0 Sd23_23_pool6G Sd23_23_cutHitH s
theorem Sd23_23_z0 : ∀ i, 0 ≤ i → i < 0 → Sd23_23_Z 0 i = true := by omega
theorem Sd23_23_z1 : ∀ i, 0 ≤ i → i < 0 → Sd23_23_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd23_23_z2 : ∀ i, 0 ≤ i → i < 1 → Sd23_23_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd23_23_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd23_23_z3 : ∀ i, 0 ≤ i → i < 1 → Sd23_23_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd23_23_Z 3) 1 0 = true)
theorem Sd23_23_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd23_23_NN s, Sd23_23_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd23_23_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd23_23_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd23_23_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd23_23_z3 i (Nat.zero_le i) hi
def Sd23_23_RootG (s : Nat) : Bool :=
  scr dom_d23_23 Sd23_23_goalM s Sd23_23_pool6G Sd23_23_xsM || Sd23_23_cutHit s (Sd23_23_ori Sd23_23_xsM) || found Sd23_23_SS Sd23_23_NN Sd23_23_idx s (Sd23_23_ori Sd23_23_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd23_23_rootChecked : span Sd23_23_RootG 2 2 = true := by decide +kernel
theorem Sd23_23_proper_failG : ∀ zs ∈ Sd23_23_xsM.sublists, zs ≠ Sd23_23_xsM → unorientedCov Sd23_23_pairsG zs = false := by decide +kernel
theorem Sd23_23_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d23_23 Sd23_23_goalM s Sd23_23_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd23_23_rootChecked s hmin (by omega)
  unfold Sd23_23_RootG at hr
  rw [scr_no Sd23_23_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd23_23_cutHit_sound hcut (Sd23_23_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd23_23_SD_eq (by decide +kernel) Sd23_23_ori_ok Sd23_23_cutHitH_sound Sd23_23_checked s hs _ hf.1 (Run.perm hf.2 (Sd23_23_ori_ok h))
theorem Sd23_23_noCircuit : Lower dom_d23_23 roots_d23_23 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd23_23_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd23_23_proper_failG Sd23_23_noRunFull
theorem low_d23_23 : Lower dom_d23_23 roots_d23_23 goalT 4 := Sd23_23_noCircuit

def dom_d7_7 : Nat := (9259542123273814144 * 18446744073709551616 + 9259542123273814144)
set_option maxRecDepth 100000 in
def roots_d7_7 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_7 : Lower dom_d7_7 roots_d7_7 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9259400836029612032 * 18446744073709551616 + 9259400836029612032), 79, 95)] (by decide +kernel) (by decide +kernel) low_d23_23

def dom_d67_67 : Nat := (9838263505978427528 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d67_67 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd67_67_pairsG : List (Nat × Nat) := [(71, 103), (75, 91), (79, 95), (79, 111), (83, 91), (83, 115), (87, 95), (87, 119), (99, 103), (99, 115), (107, 111), (107, 123)]
set_option maxRecDepth 100000 in
def Sd67_67_r1sG : List Nat := [71, 75, 79, 79, 83, 83, 87, 87, 99, 99, 107, 107]
set_option maxRecDepth 100000 in
def Sd67_67_r2sG : List Nat := [103, 91, 95, 111, 91, 115, 95, 119, 103, 115, 111, 123]
def Sd67_67_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd67_67_pool6G : List Nat := []
def Sd67_67_xsM : List Nat := roots_d67_67.map (· &&& dom_d67_67)
def Sd67_67_goalM : Nat := goalT &&& dom_d67_67
def Sd67_67_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd67_67_dictT : Nat → List Nat
  | 0 => [(9259542123273814144 * 18446744073709551616 + 0), (9799982325021313024 * 18446744073709551616 + 0), (9838113388281462784 * 18446744073709551616 + 0), (9838263503687778304 * 18446744073709551616 + 0)]
  | _ => []
def Sd67_67_wireAt (i : Nat) : Nat := (Sd67_67_dictT (i / 64)).getD (i % 64) 0
def Sd67_67_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd67_67_stT : Nat → Nat → List (List Nat)
  | 3 => Sd67_67_stT_L3
  | _ => fun _ => []
def Sd67_67_SS (s j : Nat) : List Nat := ((Sd67_67_stT s (j / 64)).getD (j % 64) []).map Sd67_67_wireAt
def Sd67_67_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd67_67_SS s j).map (fun w => (w, projBit Sd67_67_r1sG w, projBit Sd67_67_r2sG w))
theorem Sd67_67_SD_eq (s j : Nat) :
    Sd67_67_SD s j = (Sd67_67_SS s j).map (fun w => (w, projBit Sd67_67_r1sG w, projBit Sd67_67_r2sG w)) := rfl
def Sd67_67_htAt (s i : Nat) : Nat := hk 0 (Sd67_67_SS s i)
def Sd67_67_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd67_67_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd67_67_btT : Nat → Nat → List Nat
  | 3 => Sd67_67_btT_L3
  | _ => fun _ => []
def Sd67_67_btAt (s b : Nat) : Nat := (Sd67_67_btT s (b / 64)).getD (b % 64) 0
def Sd67_67_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd67_67_htAt s) (Sd67_67_NN s) h1 4 (Sd67_67_btAt s (h1 % Sd67_67_BM s))
def Sd67_67_idx (s : Nat) (zs : List Nat) : Nat := Sd67_67_idxH s (hk 0 zs)
def Sd67_67_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd67_67_CM : Nat → Nat
  | _ => 1
def Sd67_67_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd67_67_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd67_67_cbAt (s b : Nat) : Nat := (Sd67_67_cbT s (b / 64)).getD (b % 64) 0
def Sd67_67_cpAt (s i : Nat) : Nat := (Sd67_67_cpT s (i / 64)).getD (i % 64) 0
def Sd67_67_cvAt (k : Nat) : Nat :=
  let e := (Sd67_67_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd67_67_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd67_67_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd67_67_cpAt s) (fun k => Sd67_67_checkCutByIdx s ws (Sd67_67_cvAt k)) (h1 / Sd67_67_CM s) 12
    (Sd67_67_cbAt s (h1 % Sd67_67_CM s)) (Sd67_67_cbAt s (h1 % Sd67_67_CM s + 1))
def Sd67_67_cutHit (s : Nat) (ws : List Nat) : Bool := Sd67_67_cutHitH s (hk 0 ws) ws
theorem Sd67_67_cutHitH_sound {u ys} (h : Sd67_67_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d67_67 Sd67_67_goalM u ys := by
  unfold Sd67_67_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd67_67_checkCutByIdx u ys (Sd67_67_cvAt k) = true := hk1
  unfold Sd67_67_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd67_67_cutHit_sound {u ys} (h : Sd67_67_cutHit u ys = true) : ¬ RunD dom_d67_67 Sd67_67_goalM u ys := Sd67_67_cutHitH_sound h
def Sd67_67_symsG : List (List (Nat × Nat)) := [[((67555025218437360 * 18446744073709551616 + 67555025218437360), 4), ((4294901760 * 18446744073709551616 + 4294901760), 16)]]
theorem Sd67_67_symsG_ok : Sd67_67_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d67_67 == dom_d67_67) && (applyMoves ms Sd67_67_goalM == Sd67_67_goalM)) = true := by decide +kernel
def Sd67_67_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd67_67_xsG : List Nat := []
def Sd67_67_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd67_67_symsG cz (hk 0 cz)
def Sd67_67_oriC (zs : List Nat) : List Nat := capply dom_d67_67 Sd67_67_goalM (csel (ckeys Sd67_67_xsG Sd67_67_goalM zs) Sd67_67_netG) zs
def Sd67_67_ori (zs : List Nat) : List Nat := Sd67_67_oriP (Sd67_67_oriC zs)
theorem Sd67_67_ori_ok {u ys} (h : RunD dom_d67_67 Sd67_67_goalM u ys) : RunD dom_d67_67 Sd67_67_goalM u (Sd67_67_ori ys) :=
  pickMin_runD 0 (Sd67_67_oriC ys) (capply_runD (csel (ckeys Sd67_67_xsG Sd67_67_goalM ys) Sd67_67_netG) ys h) Sd67_67_symsG (Sd67_67_oriC ys) (hk 0 (Sd67_67_oriC ys)) Sd67_67_symsG_ok (capply_runD (csel (ckeys Sd67_67_xsG Sd67_67_goalM ys) Sd67_67_netG) ys h)
def Sd67_67_Z (s : Nat) := bar dom_d67_67 Sd67_67_goalM Sd67_67_pairsG Sd67_67_r1sG Sd67_67_r2sG Sd67_67_mpG Sd67_67_SD Sd67_67_SS Sd67_67_NN Sd67_67_htAt Sd67_67_idxH Sd67_67_ori 0 Sd67_67_pool6G Sd67_67_cutHitH s
theorem Sd67_67_z0 : ∀ i, 0 ≤ i → i < 0 → Sd67_67_Z 0 i = true := by omega
theorem Sd67_67_z1 : ∀ i, 0 ≤ i → i < 0 → Sd67_67_Z 1 i = true := by omega
theorem Sd67_67_z2 : ∀ i, 0 ≤ i → i < 0 → Sd67_67_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd67_67_z3 : ∀ i, 0 ≤ i → i < 1 → Sd67_67_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd67_67_Z 3) 1 0 = true)
theorem Sd67_67_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd67_67_NN s, Sd67_67_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd67_67_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd67_67_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd67_67_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd67_67_z3 i (Nat.zero_le i) hi
def Sd67_67_RootG (s : Nat) : Bool :=
  scr dom_d67_67 Sd67_67_goalM s Sd67_67_pool6G Sd67_67_xsM || Sd67_67_cutHit s (Sd67_67_ori Sd67_67_xsM) || found Sd67_67_SS Sd67_67_NN Sd67_67_idx s (Sd67_67_ori Sd67_67_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd67_67_rootChecked : span Sd67_67_RootG 1 3 = true := by decide +kernel
theorem Sd67_67_proper_failG : ∀ zs ∈ Sd67_67_xsM.sublists, zs ≠ Sd67_67_xsM → unorientedCov Sd67_67_pairsG zs = false := by decide +kernel
theorem Sd67_67_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d67_67 Sd67_67_goalM s Sd67_67_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd67_67_rootChecked s hmin (by omega)
  unfold Sd67_67_RootG at hr
  rw [scr_no Sd67_67_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd67_67_cutHit_sound hcut (Sd67_67_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd67_67_SD_eq (by decide +kernel) Sd67_67_ori_ok Sd67_67_cutHitH_sound Sd67_67_checked s hs _ hf.1 (Run.perm hf.2 (Sd67_67_ori_ok h))
theorem Sd67_67_noCircuit : Lower dom_d67_67 roots_d67_67 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd67_67_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd67_67_proper_failG Sd67_67_noRunFull
theorem low_d67_67 : Lower dom_d67_67 roots_d67_67 goalT 4 := Sd67_67_noCircuit

def dom_d11_11 : Nat := (9799982325021313024 * 18446744073709551616 + 9799982325021313024)
set_option maxRecDepth 100000 in
def roots_d11_11 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d11_11 : List (Nat × Nat) := [(18374966859414961920, 56)]
theorem lowT_d11_11 : Lower dom_d67_67 roots_d67_67 (applyMoves isoMv_d11_11 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d67_67
theorem low_d11_11 : Lower dom_d11_11 roots_d11_11 goalT 4 :=
  lower_iso isoMv_d11_11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d11_11

def dom_d3_3 : Nat := (9838263505978427528 * 18446744073709551616 + 9838263505978427528)
set_option maxRecDepth 100000 in
def roots_d3_3 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd3_3_pairsG : List (Nat × Nat) := [(15, 47), (27, 59), (27, 91), (31, 63), (31, 95), (39, 47), (39, 103), (43, 47), (43, 59), (51, 59), (51, 115), (55, 63), (55, 119), (71, 103), (75, 91), (79, 95), (79, 111), (83, 91), (83, 115), (87, 95), (87, 119), (99, 103), (99, 115), (107, 111), (107, 123)]
set_option maxRecDepth 100000 in
def Sd3_3_r1sG : List Nat := [15, 27, 27, 31, 31, 39, 39, 43, 43, 51, 51, 55, 55, 71, 75, 79, 79, 83, 83, 87, 87, 99, 99, 107, 107]
set_option maxRecDepth 100000 in
def Sd3_3_r2sG : List Nat := [47, 59, 91, 63, 95, 47, 103, 47, 59, 59, 115, 63, 119, 103, 91, 95, 111, 91, 115, 95, 119, 103, 115, 111, 123]
def Sd3_3_mpG : Nat := 2 ^ 25 - 1
set_option maxRecDepth 100000 in
def Sd3_3_pool6G : List Nat := []
def Sd3_3_xsM : List Nat := roots_d3_3.map (· &&& dom_d3_3)
def Sd3_3_goalM : Nat := goalT &&& dom_d3_3
def Sd3_3_NN : Nat → Nat
  | 5 => 5
  | 6 => 1
  | _ => 0
def Sd3_3_dictT : Nat → List Nat
  | 0 => [(2290649224 * 18446744073709551616 + 2290649224), (9259542123273814144 * 18446744073709551616 + 9259542123273814144), (9799982325021313024 * 18446744073709551616 + 9799982325021313024), (9838113388281462784 * 18446744073709551616 + 9838113388281462784), (9838263505978427528 * 18446744073709551616 + 0), (9799982322739576832 * 18446744073709551616 + 9799982322739576832), (9838263503687778304 * 18446744073709551616 + 9838263503687778304), (9799982325021313024 * 18446744073709551616 + 0), (38281180957114504 * 18446744073709551616 + 38281180957114504)]
  | _ => []
def Sd3_3_wireAt (i : Nat) : Nat := (Sd3_3_dictT (i / 64)).getD (i % 64) 0
def Sd3_3_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4], [1, 5, 2, 3, 6, 4], [1, 7, 2, 3, 6, 4], [8, 1, 3, 6, 4], [0, 1, 2, 3, 6, 4]]
  | _ => []
def Sd3_3_stT_L6 : Nat → List (List Nat)
  | 0 => [[1, 2, 3, 6, 4]]
  | _ => []
def Sd3_3_stT : Nat → Nat → List (List Nat)
  | 5 => Sd3_3_stT_L5
  | 6 => Sd3_3_stT_L6
  | _ => fun _ => []
def Sd3_3_SS (s j : Nat) : List Nat := ((Sd3_3_stT s (j / 64)).getD (j % 64) []).map Sd3_3_wireAt
def Sd3_3_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd3_3_SS s j).map (fun w => (w, projBit Sd3_3_r1sG w, projBit Sd3_3_r2sG w))
theorem Sd3_3_SD_eq (s j : Nat) :
    Sd3_3_SD s j = (Sd3_3_SS s j).map (fun w => (w, projBit Sd3_3_r1sG w, projBit Sd3_3_r2sG w)) := rfl
def Sd3_3_htAt (s i : Nat) : Nat := hk 0 (Sd3_3_SS s i)
def Sd3_3_BM : Nat → Nat
  | 5 => 8
  | 6 => 2
  | _ => 1
def Sd3_3_btT_L5 : Nat → List Nat
  | 0 => [0, 1, 1, 1, 2, 2, 3, 4]
  | _ => []
def Sd3_3_btT_L6 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd3_3_btT : Nat → Nat → List Nat
  | 5 => Sd3_3_btT_L5
  | 6 => Sd3_3_btT_L6
  | _ => fun _ => []
def Sd3_3_btAt (s b : Nat) : Nat := (Sd3_3_btT s (b / 64)).getD (b % 64) 0
def Sd3_3_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd3_3_htAt s) (Sd3_3_NN s) h1 4 (Sd3_3_btAt s (h1 % Sd3_3_BM s))
def Sd3_3_idx (s : Nat) (zs : List Nat) : Nat := Sd3_3_idxH s (hk 0 zs)
def Sd3_3_hdT : Nat → List (Nat × Nat)
  | 0 => [(4, 0), (0, 0), (2, 0), (1, 0), (3, 0)]
  | _ => []
def Sd3_3_CM : Nat → Nat
  | 4 => 3
  | 5 => 11
  | _ => 1
def Sd3_3_cpT_L4 : Nat → List Nat
  | 0 => [427003543552, 60736844464130, 30456943869953, 92908770623488, 84887416930307]
  | _ => []
def Sd3_3_cpT_L5 : Nat → List Nat
  | 0 => [12544039518212, 8782853767169, 1953490075652, 8100228431873, 9467167703044, 8306439225345, 13603027484673, 4406799237122, 12801412497409, 20454802128898, 8979873267716, 3940723261441, 134978535425, 4081669636097, 4606144086018, 8887001350145, 13547173117953, 21022428692483, 5139064029186, 10737481744388]
  | _ => []
def Sd3_3_cpT : Nat → Nat → List Nat
  | 4 => Sd3_3_cpT_L4
  | 5 => Sd3_3_cpT_L5
  | _ => fun _ => []
def Sd3_3_cbT_L4 : Nat → List Nat
  | 0 => [0, 2, 4, 5]
  | _ => []
def Sd3_3_cbT_L5 : Nat → List Nat
  | 0 => [0, 1, 2, 5, 7, 7, 10, 11, 12, 13, 18, 20]
  | _ => []
def Sd3_3_cbT : Nat → Nat → List Nat
  | 4 => Sd3_3_cbT_L4
  | 5 => Sd3_3_cbT_L5
  | _ => fun _ => []
def Sd3_3_cbAt (s b : Nat) : Nat := (Sd3_3_cbT s (b / 64)).getD (b % 64) 0
def Sd3_3_cpAt (s i : Nat) : Nat := (Sd3_3_cpT s (i / 64)).getD (i % 64) 0
def Sd3_3_cvAt (k : Nat) : Nat :=
  let e := (Sd3_3_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd3_3_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d7_3 roots_d7_3 5 s ws hint
  | 1 => checkCutEntry dom_d7_7 roots_d7_7 5 s ws hint
  | 2 => checkCutEntry dom_d67_67 roots_d67_67 4 s ws hint
  | 3 => checkCutEntry dom_d23_19 roots_d23_19 4 s ws hint
  | 4 => checkCutEntry dom_d11_11 roots_d11_11 4 s ws hint
  | _ => false
def Sd3_3_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd3_3_cpAt s) (fun k => Sd3_3_checkCutByIdx s ws (Sd3_3_cvAt k)) (h1 / Sd3_3_CM s) 12
    (Sd3_3_cbAt s (h1 % Sd3_3_CM s)) (Sd3_3_cbAt s (h1 % Sd3_3_CM s + 1))
def Sd3_3_cutHit (s : Nat) (ws : List Nat) : Bool := Sd3_3_cutHitH s (hk 0 ws) ws
theorem Sd3_3_cutHitH_sound {u ys} (h : Sd3_3_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d3_3 Sd3_3_goalM u ys := by
  unfold Sd3_3_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd3_3_checkCutByIdx u ys (Sd3_3_cvAt k) = true := hk1
  unfold Sd3_3_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d67_67 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d23_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_11 _ hc
  · contradiction
theorem Sd3_3_cutHit_sound {u ys} (h : Sd3_3_cutHit u ys = true) : ¬ RunD dom_d3_3 Sd3_3_goalM u ys := Sd3_3_cutHitH_sound h
def Sd3_3_symsG : List (List (Nat × Nat)) := []
theorem Sd3_3_symsG_ok : Sd3_3_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d3_3 == dom_d3_3) && (applyMoves ms Sd3_3_goalM == Sd3_3_goalM)) = true := by decide +kernel
def Sd3_3_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, 18374966859414961920, 56)]
set_option maxRecDepth 100000 in
def Sd3_3_xsG : List Nat := [(9799982325021313024 * 18446744073709551616 + 9799982325021313024), (9838263505978427528 * 18446744073709551616 + 0)]
def Sd3_3_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd3_3_symsG cz (hk 0 cz)
def Sd3_3_oriC (zs : List Nat) : List Nat := capply dom_d3_3 Sd3_3_goalM (csel (ckeys Sd3_3_xsG Sd3_3_goalM zs) Sd3_3_netG) zs
def Sd3_3_ori (zs : List Nat) : List Nat := Sd3_3_oriP (Sd3_3_oriC zs)
theorem Sd3_3_ori_ok {u ys} (h : RunD dom_d3_3 Sd3_3_goalM u ys) : RunD dom_d3_3 Sd3_3_goalM u (Sd3_3_ori ys) :=
  pickMin_runD 0 (Sd3_3_oriC ys) (capply_runD (csel (ckeys Sd3_3_xsG Sd3_3_goalM ys) Sd3_3_netG) ys h) Sd3_3_symsG (Sd3_3_oriC ys) (hk 0 (Sd3_3_oriC ys)) Sd3_3_symsG_ok (capply_runD (csel (ckeys Sd3_3_xsG Sd3_3_goalM ys) Sd3_3_netG) ys h)
def Sd3_3_Z (s : Nat) := bar dom_d3_3 Sd3_3_goalM Sd3_3_pairsG Sd3_3_r1sG Sd3_3_r2sG Sd3_3_mpG Sd3_3_SD Sd3_3_SS Sd3_3_NN Sd3_3_htAt Sd3_3_idxH Sd3_3_ori 0 Sd3_3_pool6G Sd3_3_cutHitH s
theorem Sd3_3_z0 : ∀ i, 0 ≤ i → i < 0 → Sd3_3_Z 0 i = true := by omega
theorem Sd3_3_z1 : ∀ i, 0 ≤ i → i < 0 → Sd3_3_Z 1 i = true := by omega
theorem Sd3_3_z2 : ∀ i, 0 ≤ i → i < 0 → Sd3_3_Z 2 i = true := by omega
theorem Sd3_3_z3 : ∀ i, 0 ≤ i → i < 0 → Sd3_3_Z 3 i = true := by omega
theorem Sd3_3_z4 : ∀ i, 0 ≤ i → i < 0 → Sd3_3_Z 4 i = true := by omega
theorem Sd3_3_z5_0 : span (Sd3_3_Z 5) 4 0 = true := by decide +kernel
theorem Sd3_3_z5_1 : span (Sd3_3_Z 5) 1 4 = true := by decide +kernel
theorem Sd3_3_z5 : ∀ i, 0 ≤ i → i < 5 → Sd3_3_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd3_3_z5_0 i (by omega) (by omega) else span_ok Sd3_3_z5_1 i (by omega) (by omega))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd3_3_z6 : ∀ i, 0 ≤ i → i < 1 → Sd3_3_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd3_3_Z 6) 1 0 = true)
theorem Sd3_3_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd3_3_NN s, Sd3_3_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd3_3_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_3_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_3_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_3_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_3_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_3_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_3_z6 i (Nat.zero_le i) hi
def Sd3_3_RootG (s : Nat) : Bool :=
  scr dom_d3_3 Sd3_3_goalM s Sd3_3_pool6G Sd3_3_xsM || Sd3_3_cutHit s (Sd3_3_ori Sd3_3_xsM) || found Sd3_3_SS Sd3_3_NN Sd3_3_idx s (Sd3_3_ori Sd3_3_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd3_3_rootChecked : span Sd3_3_RootG 3 4 = true := by decide +kernel
theorem Sd3_3_proper_failG : ∀ zs ∈ Sd3_3_xsM.sublists, zs ≠ Sd3_3_xsM → unorientedCov Sd3_3_pairsG zs = false := by decide +kernel
theorem Sd3_3_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d3_3 Sd3_3_goalM s Sd3_3_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd3_3_rootChecked s hmin (by omega)
  unfold Sd3_3_RootG at hr
  rw [scr_no Sd3_3_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd3_3_cutHit_sound hcut (Sd3_3_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd3_3_SD_eq (by decide +kernel) Sd3_3_ori_ok Sd3_3_cutHitH_sound Sd3_3_checked s hs _ hf.1 (Run.perm hf.2 (Sd3_3_ori_ok h))
theorem Sd3_3_noCircuit : Lower dom_d3_3 roots_d3_3 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd3_3_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd3_3_proper_failG Sd3_3_noRunFull
theorem low_d3_3 : Lower dom_d3_3 roots_d3_3 goalT 7 := Sd3_3_noCircuit

def dom_d2_2 : Nat := (14757395258967641292 * 18446744073709551616 + 14757395258967641292)
set_option maxRecDepth 100000 in
def roots_d2_2 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d2_2 : Lower dom_d2_2 roots_d2_2 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9838263505978427528 * 18446744073709551616 + 9838263505978427528), 58, 59)] (by decide +kernel) (by decide +kernel) low_d3_3

def dom_d63_48 : Nat := (281474976710656 * 18446744073709551616 + 281474976710656)
set_option maxRecDepth 100000 in
def roots_d63_48 : List Nat := [xs256.getD 6 0]

theorem low_d63_48 : Lower dom_d63_48 roots_d63_48 goalT 0 := fun _ _ _ _ => Nat.zero_le _

def dom_d31_16 : Nat := (281474976776192 * 18446744073709551616 + 281474976776192)
set_option maxRecDepth 100000 in
def roots_d31_16 : List Nat := [xs256.getD 5 0, xs256.getD 6 0]

theorem low_d31_16 : Lower dom_d31_16 roots_d31_16 goalT 1 := lower_base (by decide +kernel)

def dom_d15_0 : Nat := (281479271743489 * 18446744073709551616 + 281479271743489)
set_option maxRecDepth 100000 in
def roots_d15_0 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d15_0 : Lower dom_d15_0 roots_d15_0 goalT 2 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((281474976776192 * 18446744073709551616 + 281474976776192), 96, 112)] (by decide +kernel) (by decide +kernel) low_d31_16

def dom_d111_96 : Nat := (281479271677952 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d111_96 : List Nat := [xs256.getD 4 0]

theorem low_d111_96 : Lower dom_d111_96 roots_d111_96 goalT 0 := fun _ _ _ _ => Nat.zero_le _

def dom_d105_96 : Nat := (23925738092625920 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d105_96 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

theorem low_d105_96 : Lower dom_d105_96 roots_d105_96 goalT 2 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((19140590474100736 * 18446744073709551616 + 0), 100, 102), ((22518341734236160 * 18446744073709551616 + 0), 98, 102)] (by decide +kernel) (by decide +kernel) low_d111_96

def dom_d19_18 : Nat := (4919056694140731392 * 18446744073709551616 + 4919056694140731392)
set_option maxRecDepth 100000 in
def roots_d19_18 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d19_18 : Lower dom_d19_18 roots_d19_18 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4629700418014806016 * 18446744073709551616 + 4629700418014806016), 58, 62)] (by decide +kernel) (by decide +kernel) low_d23_22

def dom_d18_18 : Nat := (14757170082422194176 * 18446744073709551616 + 14757170082422194176)
set_option maxRecDepth 100000 in
def roots_d18_18 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d18_18 : Lower dom_d18_18 roots_d18_18 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9838113388281462784 * 18446744073709551616 + 9838113388281462784), 58, 59)] (by decide +kernel) (by decide +kernel) low_d19_18

def dom_d99_96 : Nat := (1229782937960972288 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d99_96 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

theorem low_d99_96 : Lower dom_d99_96 roots_d99_96 goalT 2 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1157442765139738624 * 18446744073709551616 + 0), 104, 108), ((1224997790342447104 * 18446744073709551616 + 0), 100, 108)] (by decide +kernel) (by decide +kernel) low_d111_96

def dom_d97_96 : Nat := (6148914689804861440 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d97_96 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

theorem low_d97_96 : Lower dom_d97_96 roots_d97_96 goalT 3 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4919131751843889152 * 18446744073709551616 + 0), 100, 102)] (by decide +kernel) (by decide +kernel) low_d99_96

def dom_d95_80 : Nat := (281474976776192 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d95_80 : List Nat := [xs256.getD 5 0]

theorem low_d95_80 : Lower dom_d95_80 roots_d95_80 goalT 0 := fun _ _ _ _ => Nat.zero_le _

def dom_d79_64 : Nat := (281479271743489 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d79_64 : List Nat := [xs256.getD 4 0, xs256.getD 5 0]

theorem low_d79_64 : Lower dom_d79_64 roots_d79_64 goalT 1 := lower_base (by decide +kernel)

def dom_d119_100 : Nat := (17660905521152 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d119_100 : List Nat := [xs256.getD 3 0]

theorem low_d119_100 : Lower dom_d119_100 roots_d119_100 goalT 0 := fun _ _ _ _ => Nat.zero_le _

def dom_d115_96 : Nat := (18764712116224 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d115_96 : List Nat := [xs256.getD 2 0, xs256.getD 3 0]

theorem low_d115_96 : Lower dom_d115_96 roots_d115_96 goalT 1 := lower_base (by decide +kernel)

def dom_d113_96 : Nat := (93823560581120 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d113_96 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

theorem low_d113_96 : Lower dom_d113_96 roots_d113_96 goalT 2 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((75058848464896 * 18446744073709551616 + 0), 100, 102)] (by decide +kernel) (by decide +kernel) low_d115_96

def dom_d63_56 : Nat := (72057594037927936 * 18446744073709551616 + 72057594037927936)
set_option maxRecDepth 100000 in
def roots_d63_56 : List Nat := [xs256.getD 6 0]

theorem low_d63_56 : Lower dom_d63_56 roots_d63_56 goalT 0 := fun _ _ _ _ => Nat.zero_le _

def dom_d57_56 : Nat := (6124895493223874560 * 18446744073709551616 + 6124895493223874560)
set_option maxRecDepth 100000 in
def roots_d57_56 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 6 0]

theorem low_d57_56 : Lower dom_d57_56 roots_d57_56 goalT 2 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4899916394579099648 * 18446744073709551616 + 4899916394579099648), 60, 62), ((5764607523034234880 * 18446744073709551616 + 5764607523034234880), 58, 62)] (by decide +kernel) (by decide +kernel) low_d63_56

def dom_d56_56 : Nat := (18374686479671623680 * 18446744073709551616 + 18374686479671623680)
set_option maxRecDepth 100000 in
def roots_d56_56 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 6 0]

theorem low_d56_56 : Lower dom_d56_56 roots_d56_56 goalT 3 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((12249790986447749120 * 18446744073709551616 + 12249790986447749120), 56, 57)] (by decide +kernel) (by decide +kernel) low_d57_56

def dom_127 : Nat := (18446744073709551615 * 18446744073709551616 + 18446744073709551615)
set_option maxRecDepth 100000 in
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def S127_pairsG : List (Nat × Nat) := [(14, 46), (15, 47), (24, 88), (25, 57), (25, 89), (26, 90), (27, 59), (27, 91), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (38, 46), (38, 102), (39, 47), (39, 103), (41, 57), (42, 46), (43, 47), (43, 59), (44, 46), (44, 108), (45, 47), (45, 61), (49, 57), (51, 59), (53, 61), (54, 62), (55, 63), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62), (70, 102), (71, 103), (72, 88), (73, 89), (74, 90), (75, 91), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (79, 95), (80, 88), (81, 89), (82, 90), (83, 91), (84, 92), (98, 102), (99, 103), (100, 102), (101, 103), (104, 108), (105, 109), (106, 110), (107, 111)]
set_option maxRecDepth 100000 in
def S127_r1sG : List Nat := [14, 15, 24, 25, 25, 26, 27, 27, 28, 29, 29, 30, 30, 31, 31, 38, 38, 39, 39, 41, 42, 43, 43, 44, 44, 45, 45, 49, 51, 53, 54, 55, 56, 58, 58, 60, 60, 70, 71, 72, 73, 74, 75, 76, 76, 77, 77, 78, 79, 80, 81, 82, 83, 84, 98, 99, 100, 101, 104, 105, 106, 107]
set_option maxRecDepth 100000 in
def S127_r2sG : List Nat := [46, 47, 88, 57, 89, 90, 59, 91, 92, 61, 93, 62, 94, 63, 95, 46, 102, 47, 103, 57, 46, 47, 59, 46, 108, 47, 61, 57, 59, 61, 62, 63, 57, 59, 62, 61, 62, 102, 103, 88, 89, 90, 91, 92, 108, 93, 109, 94, 95, 88, 89, 90, 91, 92, 102, 103, 102, 103, 108, 109, 110, 111]
def S127_mpG : Nat := 2 ^ 62 - 1
set_option maxRecDepth 100000 in
def S127_pool6G : List Nat := [111391645135452, 57390367008370, 117885652462683, 93919802644593, 32144482464372, 93893544144244, 96118238370161, 63944738953840, 105747365917301, 35422364318064, 27767489655408, 118005558048625, 88262944387440, 109299979940472, 54233008790386, 110193465186416, 117954015358567, 110016046185325, 56209702677819, 47538332135796, 110248931907700, 7792049551462, 33309238843482, 56450155246199, 117000518919770]
def S127_xsM : List Nat := roots_127.map (· &&& dom_127)
def S127_goalM : Nat := goalT &&& dom_127
def S127_NN : Nat → Nat
  | 5 => 8
  | 6 => 34
  | 7 => 119
  | 8 => 121
  | 9 => 18
  | 10 => 1
  | _ => 0
def S127_dictT : Nat → List Nat
  | 0 => [(12297829382473034410 * 18446744073709551616 + 12297829382473034410), (17361641481138401520 * 18446744073709551616 + 17361641481138401520), (18374686483949813760 * 18446744073709551616 + 0), (18432388630850633676 * 18446744073709551616 + 14757395258967641292), (18446462603027742720 * 18446744073709551616 + 18446462603027742720), (18446744069414584320 * 18446744073709551616 + 18374966855136706560), (17348130476094714048 * 18446744073709551616 + 13889313184910721216), (18374966855136706560 * 18446744073709551616 + 18374966855136706560), (18374966859414961920 * 18446744073709551616 + 0), (18446744069414584320 * 18446744073709551616 + 0), (14757395258967641292 * 18446744073709551616 + 14757395258967641292), (17361641477096079360 * 18446744073709551616 + 17294086451893370880), (18446462598732840960 * 18446744073709551616 + 18374686479671623680), (18432388626559008768 * 18446744073709551616 + 14699973484109365248), (18432388626559008768 * 18446744073709551616 + 14757395255531667456), (17361641477096079360 * 18446744073709551616 + 17361641477096079360), (18446744073692774400 * 18446744073709551616 + 18374686483949813760), (18446744073709551615 * 18446744073709551616 + 0), (18374966859414961920 * 18446744073709551616 + 18374966859414961920), (18446742978476179200 * 18446744073709551616 + 18446462598732840960), (4294967295 * 18446744073709551616 + 4294967295), (17361641481138401520 * 18446744073709551616 + 17294086455919964160), (18374686483949813760 * 18446744073709551616 + 18374686483949813760), (72057589759737855 * 18446744073709551616 + 72057589759737855), (18446462598732840960 * 18446744073709551616 + 18446462598732840960), (18446744069414584320 * 18446744073709551616 + 18446744069414584320), (281470681808895 * 18446744073709551616 + 281470681808895), (71777214294589695 * 18446744073709551616 + 71777214294589695), (18446744073709551615 * 18446744073709551616 + 18446462598732840960), (18446742978492890880 * 18446744073709551616 + 18446462603027742720), (18446744073709551615 * 18446744073709551616 + 18374966859414961920), (17348130472055537664 * 18446744073709551616 + 13889313181676863488), (4294967295 * 18446744073709551616 + 71777218572845055), (18374966855136706560 * 18446744073709551616 + 0), (71777214294589695 * 18446744073709551616 + 18374966859414961920), (71777214294589695 * 18446744073709551616 + 18446744073709551615), (71777214277877760 * 18446744073709551616 + 18446744069414584320), (17361641481122672640 * 18446744073709551616 + 17294086455919964160), (71777218572845055 * 18446744073709551616 + 71777218572845055), (18374686483949813760 * 18446744073709551616 + 18446744073709551615), (18432388629994982604 * 18446744073709551616 + 14757395258967641292), 18446744073709551615, (18446462603027742720 * 18446744073709551616 + 0), (18446744073709551615 * 18446744073709551616 + 18446462603027742720), (18446742974197923840 * 18446744073709551616 + 0), (280375465148160 * 18446744073709551616 + 280375465148160), (18446744073709486080 * 18446744073709551616 + 18446462603027742720), (18446463698244403455 * 18446744073709551616 + 18446463698244403455), (4278255360 * 18446744073709551616 + 18374966859414961920), (18374686483949813760 * 18446744073709551616 + 18446462603027742720), (18446742978492890880 * 18446744073709551616 + 0), (18446744069431296255 * 18446744073709551616 + 71777214294589695), (18374966859414896640 * 18446744073709551616 + 18374686483949813760), (18446742978492890880 * 18446744073709551616 + 18446742978492890880), (18374966855136706560 * 18446744073709551616 + 18374686479671623680), (71777214294589695 * 18446744073709551616 + 72057589759737855), (18446744073692839680 * 18446744073709551616 + 18374966859414961920), (18446463693966213375 * 18446744073709551616 + 18446463693966213375), (18446742974197923840 * 18446744073709551616 + 18446742974197923840), (18446463698244403455 * 18446744073709551616 + 71777214294589695), (18374686483949813760 * 18446744073709551616 + 18374966859414961920), (18446744069414584320 * 18446744073709551616 + 18446462598732840960), (18374966859414961920 * 18446744073709551616 + 18374686483949813760), (1095216660735 * 18446744073709551616 + 18446744073709551615)]
  | 1 => [(4294967295 * 18446744073709551616 + 281474976710655), (18446462598732840960 * 18446744073709551616 + 18446744073709551615), (71777218572845055 * 18446744073709551616 + 18446744073709551615), (4294967295 * 18446744073709551616 + 18446744073709551615), (18374966859414961920 * 18446744073709551616 + 18446744073709551615), (18446462603027742720 * 18446744073709551616 + 18374686483949813760), (18446744073709551615 * 18446744073709551616 + 71777214294589695), (18446462603027742720 * 18446744073709551616 + 18446744073709551615), (18446744073709551615 * 18446744073709551616 + 18374686483949813760)]
  | _ => []
def S127_wireAt (i : Nat) : Nat := (S127_dictT (i / 64)).getD (i % 64) 0
def S127_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4, 5], [0, 6, 7, 8, 4, 9], [0, 10, 11, 8, 12, 4], [0, 1, 8, 13, 4, 5], [0, 1, 8, 14, 4, 5], [0, 6, 8, 4, 5], [0, 11, 8, 3, 4, 5], [0, 15, 8, 3, 4, 5]]
  | _ => []
def S127_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 10, 1, 7, 16, 17], [0, 10, 15, 18, 4, 19, 17], [20, 0, 10, 21, 22, 17], [0, 10, 15, 8, 4, 5], [23, 0, 10, 1, 5, 17], [0, 10, 1, 2, 8, 4, 5], [0, 10, 1, 8, 24, 4, 5], [23, 0, 10, 21, 25, 17], [26, 0, 10, 1, 8, 5], [27, 0, 10, 15, 4, 28], [0, 1, 7, 8, 3, 4, 9], [0, 10, 1, 8, 4, 29, 5], [0, 6, 8, 4, 25, 30], [0, 10, 11, 18, 12, 4, 17], [0, 31, 8, 18, 4, 25, 17], [0, 10, 1, 8, 12, 4, 5], [0, 1, 8, 3, 4, 5, 25], [0, 6, 8, 18, 4, 9, 25], [0, 6, 2, 18, 4, 25, 17], [32, 0, 10, 1, 22, 17], [0, 10, 1, 33, 8, 4, 5], [0, 1, 8, 14, 4, 25, 30], [0, 10, 15, 8, 24, 4, 30], [0, 1, 2, 3, 4, 25, 30], [34, 0, 10, 1, 4, 25], [32, 0, 10, 1, 8, 4], [0, 1, 8, 3, 4, 5], [0, 10, 11, 22, 5, 17], [0, 6, 7, 8, 4, 25, 17], [0, 15, 8, 3, 4, 25, 30], [35, 0, 10, 1, 4, 5], [36, 0, 10, 15, 18, 4, 17], [0, 10, 11, 8, 4, 5], [0, 10, 15, 22, 5, 17]]
  | _ => []
def S127_stT_L7 : Nat → List (List Nat)
  | 0 => [[0, 10, 37, 18, 4, 9, 25, 17], [0, 10, 1, 7, 8, 4, 9], [0, 1, 2, 18, 3, 4, 25, 17], [38, 0, 10, 15, 18, 4, 17], [0, 1, 7, 8, 3, 4, 25, 17], [0, 10, 1, 39, 18, 4, 25, 17], [0, 10, 1, 22, 5, 25, 17], [26, 0, 10, 1, 18, 4, 5, 17], [0, 1, 33, 18, 40, 4, 25, 17], [0, 1, 33, 18, 3, 4, 25, 17], [41, 27, 0, 10, 15, 4, 25], [0, 1, 8, 18, 14, 4, 25, 17], [27, 0, 10, 1, 42, 25, 43], [0, 10, 1, 18, 4, 44, 25, 17], [0, 10, 1, 8, 4, 5, 25], [0, 10, 21, 22, 25, 17], [41, 26, 27, 0, 10, 1, 25], [41, 45, 0, 10, 1, 18, 25], [0, 10, 1, 18, 25, 16, 17], [0, 10, 15, 22, 25, 17, 30], [0, 10, 1, 8, 18, 25, 46], [32, 0, 10, 1, 18, 4, 17], [41, 0, 10, 1, 22, 7, 25], [41, 0, 10, 1, 18, 47, 25], [48, 0, 10, 1, 4, 25, 17], [41, 0, 10, 1, 49, 18, 25], [0, 15, 8, 18, 3, 4, 25, 17], [0, 10, 1, 18, 4, 50, 9, 25], [0, 10, 15, 8, 18, 24, 4, 17], [0, 10, 1, 4, 25, 51, 17], [35, 0, 10, 1, 8, 4, 25, 30], [0, 10, 1, 52, 18, 25, 17], [41, 0, 10, 1, 22, 53, 25], [0, 10, 1, 8, 4, 29, 25, 30], [0, 10, 1, 54, 18, 4, 25, 17], [0, 10, 15, 8, 4, 25, 30], [41, 27, 0, 10, 1, 47, 25], [55, 0, 10, 1, 18, 4, 25, 17], [26, 0, 10, 1, 25, 56, 17], [41, 0, 10, 15, 22, 18, 25], [0, 10, 1, 8, 24, 4, 25, 30], [20, 0, 10, 1, 8, 4, 30], [35, 0, 10, 1, 18, 4, 25, 17], [36, 0, 10, 1, 18, 4, 25, 17], [0, 10, 1, 22, 4, 5, 17], [0, 10, 1, 7, 18, 46, 17], [41, 0, 10, 15, 18, 24, 4, 17], [27, 0, 10, 15, 18, 24, 4, 17], [45, 27, 0, 10, 1, 25, 17], [41, 23, 0, 10, 1, 18, 25], [0, 1, 8, 3, 4, 25, 30], [0, 10, 1, 18, 4, 19, 25, 17], [41, 0, 10, 15, 18, 24, 4], [0, 10, 1, 7, 8, 18, 4, 9], [41, 20, 0, 10, 1, 22, 18], [0, 10, 1, 2, 8, 4, 25, 30], [0, 10, 1, 18, 4, 57, 25, 17], [0, 10, 11, 18, 4, 5, 17], [0, 10, 15, 18, 4, 5, 17], [0, 1, 8, 18, 3, 4, 9, 25], [0, 10, 1, 18, 4, 58, 9, 17], [0, 10, 1, 33, 8, 4, 25, 30], [26, 0, 10, 1, 18, 5, 17], [0, 10, 1, 33, 4, 25, 56, 17]]
  | 1 => [[27, 0, 10, 1, 18, 42, 25, 43], [27, 0, 10, 15, 22, 25, 17], [0, 10, 1, 18, 4, 59, 25, 17], [0, 10, 1, 18, 24, 4, 5, 17], [41, 0, 10, 1, 4, 25, 56], [41, 26, 0, 10, 15, 18, 25], [41, 0, 10, 1, 60, 4, 25], [26, 0, 10, 1, 8, 25, 30], [38, 0, 10, 1, 22, 25, 17], [41, 0, 10, 15, 7, 18, 4], [0, 10, 1, 7, 18, 4, 61, 17], [27, 0, 10, 1, 4, 25, 28], [35, 0, 10, 15, 18, 4, 25, 17], [27, 23, 0, 10, 1, 25, 17], [48, 0, 10, 1, 18, 4, 25, 17], [26, 0, 10, 15, 7, 18, 17], [41, 0, 10, 1, 18, 25, 46], [20, 45, 0, 10, 1, 18, 17], [0, 10, 15, 22, 7, 17], [27, 0, 10, 15, 24, 4, 17], [0, 10, 1, 7, 62, 4, 25, 17], [20, 27, 0, 10, 1, 22, 17], [0, 10, 15, 7, 8, 4, 17], [0, 10, 1, 8, 4, 9, 25, 56], [0, 10, 15, 18, 24, 4, 17, 30], [41, 20, 26, 0, 10, 1, 18], [63, 0, 10, 1, 18, 4, 25, 17], [0, 10, 1, 18, 12, 4, 5, 17], [35, 0, 1, 18, 3, 4, 25, 17], [20, 27, 0, 10, 1, 47, 17], [26, 27, 0, 10, 15, 25, 17], [26, 0, 10, 1, 8, 4, 25, 30], [35, 0, 10, 1, 4, 25, 30], [27, 0, 10, 15, 7, 4, 17], [0, 10, 15, 18, 4, 28], [64, 0, 10, 1, 18, 4, 25, 17], [0, 10, 1, 22, 5, 17], [27, 0, 10, 1, 25, 46, 17], [0, 10, 1, 18, 65, 4, 25, 17], [0, 10, 1, 7, 4, 9, 56, 17], [20, 0, 10, 21, 18, 4, 17], [41, 27, 0, 10, 1, 22, 25], [0, 6, 8, 18, 4, 25, 17], [41, 20, 27, 0, 10, 1, 4], [0, 10, 1, 22, 7, 9, 17], [66, 0, 10, 1, 18, 4, 25, 17], [0, 10, 1, 18, 65, 4, 25], [20, 26, 27, 0, 10, 1, 17], [0, 10, 1, 8, 4, 5], [23, 0, 10, 1, 25, 17, 30], [0, 10, 1, 18, 4, 25, 51, 17], [0, 10, 1, 7, 8, 4, 9, 17], [20, 0, 10, 1, 18, 47, 17], [27, 0, 10, 15, 47, 25, 17], [20, 0, 10, 1, 22, 17, 30]]
  | _ => []
def S127_stT_L8 : Nat → List (List Nat)
  | 0 => [[0, 10, 15, 22, 18, 25, 17], [0, 10, 1, 18, 9, 25, 46, 17], [41, 27, 0, 10, 1, 4, 25], [41, 0, 10, 1, 18, 24, 4, 25], [27, 0, 10, 1, 4, 47, 25, 17], [26, 27, 0, 10, 1, 18, 25, 17], [0, 10, 1, 18, 4, 58, 25, 17], [20, 27, 0, 10, 1, 4, 17], [23, 0, 10, 1, 18, 25, 17], [0, 10, 1, 18, 47, 25, 17], [41, 26, 0, 10, 1, 18, 4, 25, 17], [0, 10, 1, 22, 53, 25, 17], [0, 10, 1, 22, 8, 18, 4, 25, 17], [0, 10, 1, 7, 8, 18, 4, 25, 17], [0, 10, 1, 2, 8, 18, 4, 25, 17], [26, 0, 10, 1, 18, 4, 25, 17, 30], [0, 10, 1, 22, 25, 17, 30], [41, 20, 0, 10, 1, 18, 4], [27, 0, 10, 1, 8, 4, 25, 17], [0, 10, 1, 8, 18, 24, 4, 25, 17], [27, 0, 10, 1, 18, 4, 9, 25, 17], [0, 10, 1, 18, 4, 50, 25, 17], [26, 0, 10, 1, 7, 18, 25, 17], [0, 10, 1, 18, 42, 25, 43], [41, 27, 0, 10, 1, 18, 4, 25, 17], [27, 0, 10, 1, 18, 4, 25, 17, 43], [26, 27, 0, 10, 1, 25, 17], [0, 10, 1, 33, 8, 18, 4, 25, 17], [41, 0, 10, 1, 8, 18, 4, 25], [0, 10, 21, 18, 4, 25, 17], [20, 0, 10, 1, 8, 18, 4, 17], [67, 0, 10, 1, 18, 4, 25, 17], [27, 0, 10, 15, 18, 4, 25, 17], [0, 10, 1, 18, 4, 5, 25, 17], [0, 1, 8, 18, 3, 4, 25, 17], [0, 10, 1, 7, 8, 4, 25, 17], [41, 26, 0, 10, 1, 18, 25], [27, 0, 10, 1, 18, 42, 4, 25, 17], [41, 0, 10, 15, 18, 4, 25, 17], [20, 26, 0, 10, 1, 18, 17], [27, 0, 10, 1, 4, 9, 25, 17], [41, 0, 10, 1, 22, 18, 4, 25, 17], [41, 0, 10, 1, 7, 18, 4, 25, 17], [0, 10, 1, 7, 18, 4, 25, 17, 43], [0, 10, 1, 4, 9, 25, 56, 17], [0, 10, 1, 18, 4, 5, 17], [0, 10, 1, 7, 18, 4, 9, 17], [27, 0, 10, 1, 4, 25, 17, 43], [41, 0, 10, 1, 18, 68, 4, 25], [0, 10, 1, 4, 25, 56, 17], [0, 10, 1, 18, 24, 4, 25, 17, 30], [0, 10, 1, 18, 69, 25, 17], [0, 10, 1, 33, 18, 4, 9, 25, 17], [0, 10, 1, 22, 7, 18, 25, 17], [41, 0, 10, 1, 18, 4, 9, 25], [0, 10, 1, 18, 4, 9, 25, 46, 17], [26, 0, 10, 1, 8, 18, 25, 17], [20, 27, 0, 10, 1, 18, 4, 17], [26, 27, 0, 10, 1, 18, 4, 25, 17], [27, 0, 10, 1, 22, 25, 17], [0, 10, 1, 8, 4, 25, 30], [0, 10, 1, 18, 25, 46, 17], [35, 0, 10, 1, 18, 4, 25, 17], [41, 0, 10, 1, 18, 4, 53, 25]]
  | 1 => [[41, 20, 0, 10, 1, 18, 4, 17], [0, 10, 15, 7, 18, 4, 17], [20, 0, 10, 1, 18, 4, 17, 43], [27, 0, 10, 1, 42, 4, 25, 17], [20, 0, 10, 1, 18, 4, 53, 17], [0, 10, 15, 18, 24, 4, 17], [20, 0, 10, 1, 18, 4, 17, 30], [27, 0, 10, 1, 4, 25, 17, 70], [41, 0, 10, 1, 22, 18, 25], [41, 0, 10, 15, 18, 4, 25], [41, 0, 10, 1, 18, 4, 71, 25], [0, 10, 1, 8, 18, 4, 9, 25, 17], [20, 0, 10, 1, 22, 18, 17], [45, 0, 10, 1, 18, 25, 17], [41, 0, 10, 1, 18, 42, 4, 25], [0, 10, 1, 22, 7, 25, 17], [27, 0, 10, 1, 47, 25, 17], [26, 0, 10, 1, 18, 9, 25, 17], [26, 27, 0, 10, 1, 4, 25, 17], [38, 0, 10, 1, 18, 4, 25, 17], [41, 26, 0, 10, 1, 18, 25, 17], [0, 10, 1, 18, 4, 61, 25, 17], [0, 10, 1, 22, 8, 18, 25, 17], [0, 10, 15, 8, 18, 4, 25, 17], [26, 0, 10, 1, 18, 25, 17, 30], [41, 26, 0, 10, 1, 18, 4, 25], [27, 0, 10, 1, 18, 24, 4, 25, 17], [0, 10, 1, 8, 18, 42, 4, 25, 17], [26, 0, 10, 15, 18, 25, 17], [0, 10, 1, 18, 4, 9, 25, 56, 17], [41, 27, 0, 10, 1, 4, 25, 17], [41, 0, 10, 1, 18, 24, 4, 25, 17], [0, 10, 1, 8, 18, 4, 9, 25], [0, 10, 1, 18, 4, 53, 9, 25, 17], [67, 0, 10, 1, 18, 4, 9, 25, 17], [0, 10, 1, 22, 18, 25, 17, 72], [35, 0, 10, 1, 8, 18, 4, 25, 17], [41, 27, 0, 10, 1, 18, 4, 25], [0, 10, 1, 8, 18, 4, 25, 43], [41, 0, 10, 1, 18, 4, 53, 25, 17], [26, 0, 10, 1, 8, 18, 4, 25, 17], [27, 0, 10, 15, 4, 25, 17], [0, 10, 1, 22, 18, 9, 25, 17], [27, 0, 10, 1, 22, 4, 25, 17], [0, 10, 1, 33, 18, 4, 25, 17], [27, 0, 10, 1, 7, 4, 25, 17], [0, 10, 1, 8, 18, 4, 29, 25, 17], [27, 0, 10, 1, 24, 4, 25, 17], [41, 0, 10, 1, 22, 18, 25, 17], [0, 10, 1, 22, 18, 25, 17, 43], [0, 10, 1, 62, 18, 4, 25, 17], [0, 10, 1, 18, 4, 25, 28], [0, 10, 15, 18, 4, 25, 17, 30], [0, 10, 1, 33, 7, 18, 4, 25, 17], [0, 10, 1, 22, 4, 25, 17, 30], [41, 0, 10, 1, 22, 18, 4, 25], [41, 0, 10, 1, 7, 18, 4, 25]]
  | _ => []
def S127_stT_L9 : Nat → List (List Nat)
  | 0 => [[41, 0, 10, 1, 18, 4, 25, 17], [0, 10, 1, 18, 24, 4, 25, 17], [0, 10, 1, 22, 18, 4, 25, 17], [20, 0, 10, 1, 18, 4, 17], [41, 0, 10, 1, 18, 4, 25], [0, 10, 1, 18, 42, 4, 25, 17], [0, 10, 1, 18, 4, 25, 17, 43], [0, 10, 1, 22, 18, 25, 17], [0, 10, 1, 8, 18, 4, 25, 17], [0, 10, 1, 18, 4, 53, 25, 17], [27, 0, 10, 1, 4, 25, 17], [0, 10, 15, 18, 4, 25, 17], [0, 10, 1, 18, 4, 9, 25, 17], [0, 10, 1, 7, 18, 4, 25, 17], [26, 0, 10, 1, 18, 4, 25, 17], [27, 0, 10, 1, 18, 4, 25, 17], [26, 0, 10, 1, 18, 25, 17], [0, 10, 1, 18, 4, 25, 17, 30]]
  | _ => []
def S127_stT_L10 : Nat → List (List Nat)
  | 0 => [[0, 10, 1, 18, 4, 25, 17]]
  | _ => []
def S127_stT : Nat → Nat → List (List Nat)
  | 5 => S127_stT_L5
  | 6 => S127_stT_L6
  | 7 => S127_stT_L7
  | 8 => S127_stT_L8
  | 9 => S127_stT_L9
  | 10 => S127_stT_L10
  | _ => fun _ => []
def S127_SS (s j : Nat) : List Nat := ((S127_stT s (j / 64)).getD (j % 64) []).map S127_wireAt
def S127_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (S127_SS s j).map (fun w => (w, projBit S127_r1sG w, projBit S127_r2sG w))
theorem S127_SD_eq (s j : Nat) :
    S127_SD s j = (S127_SS s j).map (fun w => (w, projBit S127_r1sG w, projBit S127_r2sG w)) := rfl
def S127_htAt (s i : Nat) : Nat := hk 0 (S127_SS s i)
def S127_BM : Nat → Nat
  | 5 => 13
  | 6 => 52
  | 7 => 179
  | 8 => 182
  | 9 => 28
  | 10 => 2
  | _ => 1
def S127_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 1, 1, 1, 3, 3, 3, 4, 4, 5, 5, 7]
  | _ => []
def S127_btT_L6 : Nat → List Nat
  | 0 => [0, 2, 2, 2, 2, 2, 3, 5, 6, 6, 6, 6, 7, 9, 9, 12, 12, 14, 15, 16, 16, 16, 17, 17, 17, 19, 20, 21, 22, 22, 23, 23, 23, 24, 26, 27, 27, 28, 29, 29, 30, 30, 31, 31, 32, 33, 33, 34, 34, 34, 34, 34]
  | _ => []
def S127_btT_L7 : Nat → List Nat
  | 0 => [0, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 5, 5, 5, 6, 8, 8, 9, 9, 9, 10, 11, 11, 11, 11, 12, 13, 13, 13, 15, 16, 17, 18, 18, 21, 22, 24, 26, 27, 28, 28, 30, 30, 32, 33, 34, 34, 35, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 37, 37, 37, 39, 39, 40]
  | 1 => [40, 41, 43, 43, 44, 46, 47, 48, 48, 49, 50, 50, 51, 52, 53, 54, 54, 55, 56, 57, 58, 58, 58, 58, 58, 58, 58, 59, 59, 59, 59, 60, 60, 60, 60, 60, 62, 63, 63, 64, 66, 66, 66, 67, 68, 68, 71, 72, 74, 76, 77, 79, 81, 83, 83, 84, 84, 85, 86, 87, 87, 88, 88, 89]
  | 2 => [91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 92, 92, 92, 92, 93, 94, 94, 94, 94, 94, 94, 94, 94, 96, 97, 99, 100, 101, 101, 102, 102, 102, 104, 104, 104, 106, 106, 108, 110, 110, 111, 113, 113, 114, 116, 116, 117, 117, 117, 117, 119]
  | _ => []
def S127_btT_L8 : Nat → List Nat
  | 0 => [0, 1, 1, 2, 4, 4, 6, 7, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 11, 11, 12, 13, 14, 14, 15, 16, 18, 18, 20, 21, 22, 22, 22, 23, 24, 24, 24, 26, 26, 27, 27, 27, 27, 28, 28, 28, 29, 30, 30, 30, 31, 32, 33, 33, 34, 36, 36, 37, 37, 37, 38, 40, 41, 42]
  | 1 => [44, 44, 45, 46, 46, 47, 48, 48, 48, 48, 48, 49, 50, 53, 54, 54, 56, 57, 57, 59, 60, 60, 61, 62, 63, 64, 64, 64, 67, 69, 69, 69, 69, 69, 70, 71, 71, 71, 73, 74, 76, 76, 77, 77, 77, 77, 78, 81, 81, 81, 81, 82, 83, 83, 83, 83, 84, 84, 84, 85, 85, 85, 87, 88]
  | 2 => [88, 88, 89, 89, 89, 89, 90, 92, 92, 92, 93, 93, 93, 94, 94, 94, 96, 96, 97, 98, 98, 99, 100, 100, 101, 102, 103, 104, 104, 104, 105, 106, 107, 109, 110, 110, 110, 111, 111, 111, 114, 114, 114, 114, 114, 115, 115, 116, 117, 119, 119, 120, 121, 121]
  | _ => []
def S127_btT_L9 : Nat → List Nat
  | 0 => [0, 0, 0, 0, 0, 0, 2, 2, 2, 3, 5, 5, 5, 5, 5, 6, 9, 10, 10, 10, 11, 12, 13, 13, 15, 16, 16, 18]
  | _ => []
def S127_btT_L10 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def S127_btT : Nat → Nat → List Nat
  | 5 => S127_btT_L5
  | 6 => S127_btT_L6
  | 7 => S127_btT_L7
  | 8 => S127_btT_L8
  | 9 => S127_btT_L9
  | 10 => S127_btT_L10
  | _ => fun _ => []
def S127_btAt (s b : Nat) : Nat := (S127_btT s (b / 64)).getD (b % 64) 0
def S127_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (S127_htAt s) (S127_NN s) h1 4 (S127_btAt s (h1 % S127_BM s))
def S127_idx (s : Nat) (zs : List Nat) : Nat := S127_idxH s (hk 0 zs)
def S127_hdT : Nat → List (Nat × Nat)
  | 0 => [(1431857054468, 0), (1069322, 0), (881552306508800, 0), (4, 0), (1994246095619, 0), (2323582509417472, 0), (1444502259930112, 0), (1960138031876, 0), (1414219989762, 0), (2323583235032067, 0), (2323583218254848, 0), (2323582509417473, 0), (10, 0), (2323582978900992, 0), (1091342854, 0), (1994246095627, 0), (929345864451, 0), (951920987767808, 0), (1331464, 0), (19, 0), (1162641929, 0), (1632944644, 0), (1, 0), (1500068725504, 0), (1444485825280, 0), (1649738240, 0), (1221386863360, 0), (823558, 0), (1994245571330, 0), (1994246095616, 0), (1065225, 0), (1134711292672, 0), (0, 0), (3, 0), (8, 0), (1413951554305, 0), (1134711292674, 0), (1994245817088, 0), (1994246095618, 0), (860622197504, 0), (1943004287745, 0), (1994245571328, 0), (7, 0), (839926281, 0), (1942941369089, 0), (1359483401, 0), (819465, 0), (1414421037826, 0), (1102085, 0), (1364228, 0), (1175749122, 0), (6, 0), (1081608, 0), (1929817113344, 0), (1942941369088, 0), (1414421037824, 0), (1380612, 0), (1444485825281, 0), (860622197506, 0), (1994245571331, 0), (16, 0), (1090560512, 0), (2, 0), (1943004287746, 0)]
  | 1 => [(819461, 0), (1381270027, 0), (1116801893120, 0), (1994245817089, 0), (1125138944, 0), (1994245571329, 0), (1929884238593, 0), (1500068725506, 0), (1413538308, 0), (1679069696, 0), (1116733498112, 0), (670125327104, 0), (1381270018, 0), (1090609664, 0), (18, 0), (1943004287744, 0), (1102089, 0), (1221386863361, 0), (1125138955, 0), (1679069699, 0), (1116750308096, 0), (9, 0), (1398063617, 0), (1381270016, 0), (1398063620, 0), (860084019968, 0), (1942974956288, 0), (1994245817090, 0), (860622197505, 0), (1628738048, 0), (1134710317826, 0), (839926274, 0), (1942974956289, 0), (839926272, 0), (1929817113345, 0), (860084069120, 0), (1616151041, 0), (1679069697, 0), (1616151040, 0), (1381270017, 0), (1134711292673, 0), (1994246095617, 0), (17, 0), (819458, 0), (1964210422529, 0), (1414660391680, 0), (906060292, 0), (1090576896, 0), (12, 0), (1065216, 0), (1959415341824, 0), (11, 0), (1381270019, 0), (933098464000, 0), (1360132, 0), (1125138945, 0), (1964210684673, 0), (1125138946, 0), (670125327106, 0), (1632928259, 0), (1413951554304, 0), (859103593218, 0), (2032358482688, 0), (109871618, 0)]
  | 2 => [(1448133124, 0), (1398063616, 0), (1649738251, 0), (1065218, 0), (1654469722880, 0), (528649, 0), (1414677168899, 0), (838935042, 0), (1444485825282, 0), (1413884166912, 0), (1628733954, 0), (1116733530880, 0), (1649738241, 0), (15, 0), (1649738243, 0), (1108115970, 0), (838935041, 0), (910205442, 0), (1398063618, 0), (838902274, 0), (1376813570, 0), (1108115969, 0), (42017282, 0), (58810880, 0), (1081601, 0), (1376813569, 0), (1081600, 0), (90369, 0), (110133762, 0), (843874818, 0), (1662292483, 0), (1097988, 0), (1448133120, 0), (1108115968, 0), (838902272, 0), (57604, 0), (1108361728, 0), (1376514, 0), (1364224, 0), (1649738242, 0), (1102084, 0), (57611, 0), (42017280, 0), (1090576897, 0), (1679069698, 0), (1347841, 0), (1107337730, 0), (1662292480, 0), (42000899, 0), (110428675, 0), (1376797184, 0), (110428672, 0), (110428673, 0), (1380745728, 0), (1343755, 0), (819459, 0), (57600, 0), (1679086080, 0), (819456, 0), (1380991488, 0), (910205440, 0), (1645531648, 0), (1343745, 0), (838951426, 0)]
  | 3 => [(1343747, 0), (110395905, 0), (637592064, 0), (1662292481, 0), (109871616, 0), (58794497, 0), (1376513, 0), (75588098, 0), (1628738050, 0), (843874819, 0), (1443922432, 0), (1376512, 0), (5, 0), (1081611, 0), (42033664, 0), (58794496, 0), (90372, 0), (42000897, 0), (1175228928, 0), (109871619, 0), (1628738049, 0), (1410630144, 0), (41217, 0), (1443664387, 0), (41219, 0), (838951424, 0), (1443922435, 0), (1065217, 0), (75588096, 0), (73988, 0), (1443664385, 0), (1107386882, 0), (1447076352, 0), (90368, 0), (58810883, 0), (843874817, 0), (1398063619, 0), (637592066, 0), (1448133123, 0), (819467, 0), (1662292482, 0), (839926273, 0), (823552, 0), (910205443, 0), (1666515456, 0), (838902275, 0), (1376797185, 0), (42017283, 0), (1679086082, 0), (1129366020, 0), (1085705, 0), (843874816, 0), (58794498, 0), (110133760, 0), (1645531650, 0), (1376523, 0), (73984, 0), (1679086084, 0), (1343744, 0), (110395906, 0), (1347843, 0), (58810881, 0), (1397522944, 0), (1090560513, 0)]
  | 4 => [(1108361729, 0), (838935040, 0), (910205441, 0), (1645531652, 0), (838902273, 0), (42017281, 0), (73989, 0), (1097985, 0), (41216, 0), (1666515458, 0), (1645531651, 0), (1090560514, 0), (1097986, 0), (1414857220, 0), (838951427, 0), (838935043, 0), (75588099, 0), (1175228930, 0), (1410105856, 0), (73995, 0), (1376813568, 0), (540935, 0), (641819136, 0), (911507969, 0), (110395907, 0), (840208899, 0), (1090609666, 0), (838951425, 0), (75588097, 0), (1393852928, 0), (1397522946, 0), (110395904, 0), (1360129, 0), (1443922434, 0), (1085701, 0), (1108361730, 0), (1392550400, 0), (1380991490, 0), (1376551424, 0), (42000896, 0), (1410105858, 0), (41227, 0), (1081605, 0), (1108115971, 0), (1097987, 0), (1107354114, 0), (1347840, 0), (1679086081, 0), (1645531649, 0), (1679086083, 0), (1380745730, 0), (41221, 0), (57601, 0), (1343746, 0), (42033666, 0), (1443664384, 0), (57602, 0), (110428674, 0), (1410368002, 0), (90379, 0), (1376551426, 0), (1410368000, 0), (1175228929, 0), (1666515457, 0)]
  | 5 => [(637592067, 0), (1447854592, 0), (1393873411, 0), (1364225, 0), (110133761, 0), (839942659, 0), (58794499, 0), (840237571, 0), (1090609665, 0), (839684611, 0), (1443664386, 0), (1645543937, 0), (637592065, 0), (109871617, 0), (1410105857, 0), (1666515459, 0), (1443922433, 0), (1175749121, 0), (1090576898, 0), (42033665, 0), (110133763, 0), (1447854594, 0), (907313664, 0), (13, 0), (1410630146, 0), (1410368001, 0), (14, 0), (73985, 0), (73986, 0), (90371, 0), (42000898, 0), (1081602, 0), (1376797186, 0), (1065227, 0), (910254592, 0), (1097984, 0), (1380745731, 0), (57605, 0), (42033667, 0), (819457, 0), (1175228931, 0), (58810882, 0), (1448133122, 0), (1380991489, 0), (1380745729, 0), (1410630145, 0), (1097995, 0), (823553, 0), (1360128, 0), (907313665, 0), (1392599552, 0), (1360139, 0), (1377079811, 0), (1360130, 0), (1376515, 0), (823554, 0), (1364227, 0), (73987, 0), (41218, 0), (90370, 0), (1081603, 0), (1347842, 0), (823555, 0), (57603, 0)]
  | 6 => [(1360131, 0), (1376516, 0), (1364226, 0)]
  | _ => []
def S127_CM : Nat → Nat
  | 4 => 2
  | 5 => 15
  | 6 => 150
  | 7 => 788
  | 8 => 636
  | 9 => 24
  | _ => 1
def S127_cpT_L4 : Nat → List Nat
  | 0 => [82940940976129, 57722267893760]
  | _ => []
def S127_cpT_L5 : Nat → List Nat
  | 0 => [10311805566988, 10278888013831, 1071649062912, 4943540125703, 13082656964624, 14730565713937, 18539785093140, 4679680589830, 10707067797517, 17343215894529, 11545850478606, 17521208590351, 7016548990985, 53980037122, 353173962755, 1425347706884, 41374253056, 3776235765765, 16204784533522, 12135598456847, 13660734488583, 7399123124234, 17255406764051, 7306044178438, 5425594302472, 510855806976, 10714948304903, 12026732478471, 8833641349131]
  | _ => []
def S127_cpT_L6 : Nat → List Nat
  | 0 => [428259606594, 190043258928, 1689979715716, 595987005519, 1829818204211, 1042978373669, 92022833188, 266375594037, 417807532097, 815418245172, 1059991257200, 1409138753601, 1453805273210, 492384419878, 1662894407727, 928539541608, 981661188147, 992890126368, 1580135874588, 33178648607, 635574288467, 739915464796, 375539105853, 508199895078, 1253289754737, 1483050451035, 662616735831, 1188572692519, 482772779081, 511335858249, 582050512923, 800529121328, 852108771346, 335787917339, 475583545382, 922495287398, 607616761886, 779470962783, 1458371100796, 1205072297996, 695778934842, 858732888162, 1582996586517, 936089354277, 29814358044, 1642231038082, 5756682263, 849531568169, 1158966607875, 36616405024, 1007987982443, 1288417968149, 535887893, 45629833244, 401906860087, 1629944741909, 96541933606, 355561308217, 274954453047, 815984345107, 1814501326984, 59638546464, 507585101865, 95110496293]
  | 1 => [836866408544, 1806628421659, 1380122624121, 1788246098055, 356956307516, 836389896271, 168332230702, 370102304802, 1379044884600, 1432928780334, 20234305563, 145046700075, 262018498611, 300384649273, 1702032637993, 226826584076, 481079918664, 1351387971672, 1775437348915, 422614990899, 1191737950270, 1246528929824, 30852186142, 160872464429, 1654052814892, 168985886756, 254101094449, 291468410912, 1580475023445, 918662938686, 935031341162, 1157806620694, 1164240027678, 1607800193027, 484323033162, 1852909158538, 458782605363, 1221214863398, 122095468586, 1011438518306, 30398808093, 87611801635, 1254680494083, 1721054396455, 270575009846, 807392313400, 1631507972175, 1176492245105, 1684641808515, 282690715704, 1526416081022, 842240360545, 1343435964488, 1465317130291, 503702749259, 1459360235581, 189535944751, 474655096902, 999962050612, 252440412178, 709222531123, 478970511431, 715364892724, 1564243001417]
  | 2 => [250301710387, 1275133689883, 1621857337386, 1790498570292, 83228426274, 758644801564, 1504342376478, 1856430932107, 420126326807, 463189639237, 906177413172, 1458797936671, 1477602574461, 562563383330, 860933914723, 1577750167555, 343332093981, 805805359107, 1454890877051, 1637697060913, 1864624570440, 462197817412, 911846866985, 45321158685, 575382945810, 741322063904, 1309693968433, 1368871600207, 1736669659269, 102258573351, 198327009329, 1381928271894, 148905852972, 833830781015, 1820659810413, 114659819524, 657634230358, 1122238726220, 848583327768, 1526094168098, 252794830900, 286414340118, 964829904923, 1397943631914, 1578425516035, 290543435779, 196945510447, 397490978845, 764819406882, 1036193890414, 1803275468832, 1022357078124, 1055467241524, 1361694359607, 1525670739997, 1815836622985, 63010177057, 166206046246, 398420082751, 535128768589, 833604354080, 885819703320, 1223282262132, 1856861634618]
  | 3 => [7604469784, 102964920360, 881573691492, 806565445686, 1030899892333, 546444017708, 234679697450, 896563019877, 624307208274, 759498539101, 1217381990404, 244918714418, 413581377600, 858776272910, 1638223315073, 1708973949041, 703076827226, 774567624798, 394861412414, 1358108557431, 359774289977, 1528286937215, 1157083037796, 254010720294, 1782402384006, 19284557850, 592897179700, 1063100678185, 1265120051200, 306540118074, 555933564999, 666895712344, 1306095976502, 1309529210997, 560193601558, 738522431579, 972934938655, 1334471098486, 1555777454083, 443067269187, 600986288208, 784310861863, 1016395923510, 308613283872, 732115894304, 1039520694383, 1458369003554, 1444328570921, 1701610979331, 577802862621, 647744913493, 1142409920563, 1658265796652, 841561997363, 1248295911475, 1249523662923, 288102809629, 611641851985, 925474422887, 1454415413336, 161150402589, 361126953009, 724129742916, 1213620945011]
  | 4 => [826368852019, 1808509239319, 687603384362, 1201123295346, 702875959375, 816560209924, 1692824371227, 521222684748, 929972682857, 1499259600959, 1156046848034, 1874388582540, 10540351513, 643912695892, 1244811886613, 956368486465, 1810301321335, 995798941730, 967530381335, 1365837611050, 115232800809, 545075626012, 592787341346, 668371583044, 701344186457, 750556217351, 1294664663044, 1551323037723, 1609093480576, 1708560482332, 760385830944, 1115937701940, 1806934540326, 2327511062, 569254346830, 1848004182067, 1002260856835, 1419596333077, 1768106229806, 1587632275485, 353990148155, 785143234578, 1618949898317]
  | _ => []
def S127_cpT_L7_g0 : Nat → List Nat
  | 0 => [58013909224, 346550763786, 125922771192, 136404926496, 203130011820, 168448753706, 238622933164, 114015993905, 320730300703, 131046375718, 148680933641, 228671619417, 300864503884, 323525083315, 85711650867, 336357425228, 88975802527, 214353182807, 40694186016, 66498068531, 226292400162, 44208488481, 29724770496, 48112861281, 190677319767, 35847340093, 65251049626, 124330770550, 211401376050, 227200991527, 304820125747, 355188474117, 171480907911, 69637505124, 320682328106, 259479633971, 285927473377, 326257475783, 230178947343, 302347583669, 28304081055, 152520622332, 242440798451, 317567467682, 53765537843, 110211760192, 245704949857, 57029689503, 348531720553, 47664660701, 22930981039, 25186926776, 216245862616, 218184548582, 317221634417, 35081027609, 278190883127, 354701672759, 139534795048, 289914814566, 295802044467, 331665440819, 340203733065, 141615300796]
  | 1 => [152173412384, 211338723532, 268053708851, 197518360834, 104658108680, 130169766132, 25181028355, 257980170386, 262250758220, 335106670643, 188867805510, 194378662217, 305148788968, 276256325927, 340641710312, 204393807983, 254078353484, 139387601068, 326445367299, 319424561294, 90437910640, 91162083487, 291496132851, 68751196202, 294760284257, 103852998923, 290354298931, 63912280305, 144737042634, 160504283339, 269783793749, 34872688756, 67176431775, 308785905846, 127505793101, 221091725397, 82869092520, 313905971464, 234463101170, 177111433386, 180653523265, 237621280996, 7345930282, 78668824610, 237765656608, 139471487010, 232930345028, 87386423321, 147021693001, 147059114035, 200872165584, 24936775707, 69027627258, 110510473250, 232972091426, 247578689578, 253449142383, 290767176034, 291688349757, 311290954083, 235928682603, 315713912919, 51256492066, 142054916128]
  | 2 => [208449110157, 325478514790, 128637665331, 146838454431, 198916112714, 244987134025, 154429816883, 332561252408, 336623436128, 19189858477, 74346528853, 174486782107, 181111750708, 86855581738, 89574801676, 195728310580, 86591144201, 309808988430, 34787950792, 70280872136, 141104250926, 255548719368, 295878721686, 341514321976, 185260638211, 91492319325, 114387058739, 129564278988, 300488261717, 317233365307, 7392592025, 82673860650, 307072205165, 344263819267, 149311586610, 250887667763, 297630433365, 78301560883, 91447034127, 124291711151, 155068465194, 213953871875, 318152966494, 81565712435, 136441757721, 233939468339, 11681267773, 316277194894, 71915405445, 98871410963, 149005271345, 333392773277, 254904238173, 280371855563, 185158664352, 107086938146, 140045058099, 150912434263, 289788067923, 307102810444, 176200810688, 27081638076, 106413228081, 14168359033]
  | 3 => [38199689421, 189869064364, 72032583847, 66925297911, 206511800405, 127964217490, 243058999528, 315162886376, 40618492076, 163457138834, 188918333612, 278551920872, 12859736228, 25083052057, 79169716254, 181408628940, 48108077278, 311231316024, 15117713459, 343227432985, 46245609644, 180791804166, 18558943283, 58284900464, 69589598235, 155766358194, 192532709461, 81539956857, 100521541909, 128954466463, 28913631274, 93853909087, 43000725712, 169707110529, 170493411491, 220951216470, 76136972476, 115103563907, 95833292849, 252831793208, 261064163370, 165120376874, 271081144407, 275338756346, 277061501219, 288461422938, 295264387123, 298438950961, 178338398375, 278333030464, 223936654, 144108028118, 213831319719, 342287450173, 99651289139, 221569024034, 317631824232, 70575718434, 237036437646, 327736229922, 154952335402, 81472979189, 222164615441, 322648932401]
  | 4 => [201580544076, 353767129130, 286854611241, 74856464634, 90687275042, 304470425851, 307265208633, 179316588776, 11035672736, 280564859039, 96189743155, 153231556664, 2638348322, 305710039072, 12064456865, 35528048689, 35593126090, 273528127611, 290066268523, 172939346237, 239249326165, 135334985992, 287859015729, 246996074521, 325025595628, 49785798879, 82632179901, 107259298040, 248887640333, 118597812258, 126443782169, 177058218081, 220869361948, 64615940138, 92761423987, 157224468563, 264047427937, 338441797962, 79625781290, 128254345505, 203875352610, 299540349280, 307874169197, 118033612945, 255912902681, 92796420363, 249987137704, 56809226304, 354797486290, 176731652331, 185690816725, 292450926665, 150413050163, 343671373842, 65874428050, 53268512802, 101367349394, 166706675915, 23454875690, 40050688042, 109263651050, 271067840598, 171074584689, 7940407451]
  | 5 => [12621971619, 144511795318, 80446160964, 113251451144, 31056461866, 113640800540, 128477167905, 80442359967, 111245918490, 123613348127, 275290325151, 126408130739, 289321123874, 125450911786, 242410979604, 182833709078, 287215845681, 75704172730, 77393756193, 273368940606, 329717055646, 82399133791, 201231958134, 202948149377, 299454038092, 13725532211, 334946959436, 6190727219, 232795144285, 280324997453, 300133646387, 199213449337, 129204551765, 234706370681, 136953856022, 250160611401, 262212026419, 80547479784, 145082351734, 186906247493, 2132017298, 157584720183, 92797861990, 34393030840, 86174597352, 94040555562, 52114751571, 208516350286, 263101939819, 316242526259, 182269313212, 227587457368, 246354346057, 19407044782, 120560091381, 348647587865, 9952428174, 314788675774, 80259448948, 190490607877, 211579568310, 95667421390, 193317896275, 217753059401]
  | 6 => [214650323029, 262870597849, 201802514550, 280692719816, 351977996339, 45890404569, 336287170628, 338367938809, 121022578691, 331008311347, 243134628099, 272435314801, 301624000851, 150738567255, 256154992848, 284307619988, 238380056627, 33735311528, 168684880059, 291489775672, 49961238753, 70351323388, 16870539361, 107242651745, 50719162499, 76583206961, 83262046469, 262021644460, 86212083843, 187713126451, 22601072737, 65590788130, 4579262615, 110482948306, 278319988879, 312357486710, 72860237901, 295126237261, 156817227934, 270654570593, 101345263689, 151265083620, 248377245721, 304308879489, 355590733969, 131861250229, 232432336945, 145959223321, 278816817480, 334155874397, 83926909190, 93705863420, 123137425442, 13895532651, 49388453995, 107528126740, 195734208515, 152532484324, 157849747459, 204688261153, 222262133079, 198606782515, 237364248652, 329388916769]
  | 7 => [351195758643, 272857169996, 30442324163, 231281918221, 45724467416, 85384298759, 139744706858, 325428707492, 26625114145, 242744885596, 347715076197, 63624577066, 3933012099, 169725657152, 210276909344, 316072394794, 40530280658, 188559065289, 264885960924, 75917623369, 316440313898, 200851849441, 179301711933, 282462716263, 104624160810, 15511650466, 272711549025, 112336044057, 224305021114, 12853182627, 66372305142, 91252785179, 97462911137, 143384576264, 202651729962, 189935714389, 57601818666, 131187278030, 161183367437, 3319332920, 106437607476, 173757890866, 174733656252, 185952501881, 59802189937, 61916971246, 69567643690, 63943606514, 78035943599, 124972957769, 173621837900, 241151574324, 346947059754, 36701929593, 43446960213, 231400407151, 297624404270, 324785602857, 80066969785, 118330228965, 170762436635, 290089599151, 42329047161, 247319953548]
  | _ => []
def S127_cpT_L7_g1 : Nat → List Nat
  | 0 => [238911160405, 92043739294, 133834407970, 216230199439, 250966900989, 326710984756, 34156052679, 96961691736, 185000198195, 248438063359, 251723120783, 289523105885, 153433342008, 286283333807, 92854092048, 107616075888, 180242612430, 221834510421, 316226076765, 108380094541, 128665125154, 293500944529, 330906337650, 135011893304, 328993865873, 348339175473, 32604946629, 143854993597, 118985719935, 233246883998, 245773500620, 257682047151, 14617084070, 352623132939, 148242301118, 174038319395, 272044654947, 122880141, 43292360738, 224274808925, 264509849651, 324355031125, 256906231903, 349843095807, 292399153247, 140076908632, 304821829834, 8314618012, 177278353481, 287590580301, 296845705391, 226853650494, 262346571838, 263232553168, 81617682691, 178656116792, 231176208703, 334763393238, 283379106152, 337019994412, 59784101944, 157435428941, 210692800625, 78359756911]
  | 1 => [195937239082, 215595090258, 333348798516, 293896651116, 300405817564, 333876953263, 104300216476, 141274251439, 99714597019, 193440841953, 70761119944, 105792012339, 250252623914, 161162920049, 324022304884, 22011314210, 105202712661, 22099198133, 117855289507, 226333687881, 123987099925, 332761137263, 109330432204, 29630529727, 194797830196, 224103301196, 71710474274, 83456163882, 222139253046, 294141362447, 114006491421, 226150449311, 191806963715, 120576737497, 280837292390, 233100738727, 29763961025, 185158467907, 302210547754, 32558743732, 171766054973, 208532406306, 23567073463, 64480870451, 220588146897, 3777298582, 56240439525, 209087692812, 116358185146, 62475337967, 186192298278, 291338453256, 78001340477, 115074400542, 300527583524, 35678191709, 94223073553, 115846611119, 151883612419, 351977537898, 30399332394, 252830220614, 266191765650, 306125864985]
  | 2 => [184839307485, 308907933817, 62718935278, 296443052127, 103099924622, 302866038835, 81337778249, 277842428063, 172944523428, 317895999688, 332673187928, 56062312676, 56895930495, 80497475713, 185092735022, 258884960415, 353388921032, 63735333086, 75047043256, 296569012589, 197780963499, 8432713753, 156158591164, 90226950169, 167705051148, 312053530737, 281130565683, 107890212906, 127056674877, 268230328492, 9655615646, 66551087129, 164901945519, 303723249836, 60739485932, 102802915331, 326928367699, 51868467421, 239258173672, 270027063466, 328046149774, 331402248487, 211433881814, 291711811875, 308852687056, 163062087944, 286374953185, 327204733219, 123459928245, 242437783620, 278840148053, 59907702817, 208266461235, 348656107709, 245598257307, 332143788088, 239369322499, 56702402791, 68012998904, 125419978801, 213836496964, 60478193715, 65533247530, 138124525735]
  | 3 => [90197983394, 171120459936, 17795514417, 19615252655, 136211136630, 109794820332, 215316430860, 295909457982, 100566433841, 336888004681, 25427312812, 202167615561, 229990072362, 257968832699, 354936291700, 7341277338, 333024133437, 87810900234, 193918533817, 36066885835, 137038921821, 154527858828, 217207341231, 28532080691, 46528659675, 73495806139, 172515262645, 317079224354, 237874511928, 15391260841, 77826490436, 127275761715, 258105081977, 345804832853, 430243983, 54549545067, 63807095024, 154551451789, 218069336268, 242716967101, 353399996449, 35923165327, 90042466411, 218640482555, 305320820770, 322966126817, 100629938203, 8673362077, 229574181068, 283681816640, 11937513567, 289887748458, 64126648563, 97428701252, 67390799969, 141814005809, 104604172536, 30565925057, 36672176309, 191587680281, 309949170000, 294674890946, 69475107066, 255806210248]
  | 4 => [258141978839, 61940301858, 205239287859, 291299131592, 266262675631, 306499289122, 32184795163, 102066618618, 28698411198, 279249485858, 69186355256, 72658059467, 238554382683, 138483663076, 323116728679, 343798513783, 143758393374, 278473932963, 255996199176, 173504200731, 248461393954, 14736949251, 26465337376, 151691460873, 180019003711, 295330382020, 86348988532, 256551485482, 266719395870, 308636942629, 330788372694, 309414920371, 3613524117, 73021325516, 210389500239, 72001060932, 215219503318, 43973345336, 90912129086, 146636144827, 175108325461, 248436228138, 206608269510, 259416523009, 214411903282, 80884269314, 272060907748, 345521127785, 125363290254, 227552133236, 251987296343, 273109942628, 281805586740, 302369669181, 107798593679, 121266765999, 136524202280, 131282895036, 297737322674, 324708401177, 99844358227, 288117030958, 121353666719, 227470410002]
  | 5 => [233189015665, 261212078136, 60602908723, 203512414412, 225654210611, 11314003971, 87284842530, 114808127606, 219195834708, 304717037935, 356150214756, 323231809633, 97368015007, 280644878581, 204378865691, 256558301302, 333742735610, 40022769793, 296255881292, 164431593514, 308159316200, 343652237544, 102637502515, 119082254387, 355666362655, 23779147960, 111547449395, 278450864419, 141815054499, 158995120184, 169932423484, 25549537383, 80042524893, 131345023010, 205975191769, 129200292131, 146954911769, 341718335859, 86511452255, 210972442960, 124407775418, 134827409699, 174823309363, 68742414385, 193741193544, 19426115661, 130830827813, 282306347040, 226182496286, 321291419777, 33146470425, 144081289301, 150622372012, 356453515411, 89078104193, 137378988083, 320438468659, 55383949471, 164664049815, 270567735506, 353673478404, 235442143274, 65356300520, 153883050079]
  | 6 => [37868601548, 41672900620, 173361791044, 324742480063, 338271862988, 247996874939, 357008212019, 193651933427, 240836739285, 51428524129, 110151860311, 16179789858, 66050523322, 106380525703, 125392322742, 315142373726, 267948195982, 274438225932, 303063433383, 280066523291, 314951794730, 159763136546, 195754721292, 312362336465, 337179181090, 2006384689, 183804559411, 330382180509, 43382734880, 208981393701, 333646331999, 283431338345, 295863779457, 38816055369, 76798558348, 311744331810, 242545262792, 77916668159, 93294690504, 265127657639, 297556902164, 24739381432, 25397559369, 65069383924, 219539571029, 281390547031, 265584312607, 202227974217, 268379095219, 48469639219, 98921808072, 3960864884, 159207194711, 185907740844, 310593912883, 172157763890, 292335190354, 75043111079, 257794965617, 8400732222, 130974744722, 12552503425, 62968037427, 166467666066]
  | 7 => [199462813745, 250380157113, 324644503724, 79095136512, 189672784100, 344919113857, 153835536469, 283286110445, 21046952115, 49714626687, 60736340051, 316522430491, 12156928033, 164241998038, 351115149571, 356952178788, 193953529907, 341366538291, 57182060769, 229446451346, 299555684663, 17509974174, 135386693709, 234768826470, 18678415411, 134285295911, 175327805607, 270720762210, 334782726227, 89017811105, 210820726951, 240151756985, 123196014624, 294363725971, 240495362099, 260652728405, 139773345950, 152789254241, 318016520409, 166288556220, 211512590423, 22837330005, 181939798101, 240045326387, 211774406993, 227770630352, 23148494873, 169564438570, 171436998823, 197856657450, 93580492856, 97356415207, 107817140275, 47402450976, 89591054538, 144743464992, 179823640627, 72359805005, 223830802619, 253052584286, 331652071748, 5050662985, 38011011106, 111478112367]
  | _ => []
def S127_cpT_L7_g2 : Nat → List Nat
  | 0 => [48412033142, 344940544051, 344986353741, 268292391069, 1399521425, 14638973083, 108365218017, 197211259126, 271556542559, 303785312413, 239174746457, 307049463903, 43189534932, 60097560811, 130006188324, 159264735544, 260567924823, 268393513089, 56045273257, 195205464205, 240422682766, 258947219498, 22874357942, 198086164652, 115023020177, 148867580208, 344814977281, 10011345014, 68030103586, 56611307571, 119581376794, 241957470293, 332971442244, 21510750329, 112242983170, 341452325194, 105999237356, 33649393823, 192484671556, 230245400914, 11939676194, 77326188725, 9663742111, 13254721701, 312868864274, 47405334748, 200825504076, 205989871820, 4932960408, 139096096824, 236747423821, 48982589558, 296251228209, 296923955234, 303503835343, 33658568902, 214398795779, 229440159860, 105007939645, 190378541217, 102068650263, 155284537371, 183612211356, 354302951670]
  | 1 => [336918347861, 115572015191, 272094134500, 3087990930, 124347351163, 204018089987, 267649286332, 78745043119, 71950663908, 113238016167, 220673016127, 148730937511, 285394665639, 119188226177, 201480995149, 108387238168, 302836809821, 301283934337, 68847927299, 156816507152, 194826469478, 242156961967, 271118958595, 67066790078, 302464565324, 349739745329, 286344020002, 337957486668, 95216599197, 233085272115, 239433875617, 299030544477, 98480750687, 147588775982, 247133306883, 159299600697, 143826878491, 196998791372, 269544194164, 11850023071, 42383245363, 104715059268, 180118880329, 224576864600, 112382246946, 201299329249, 316704620732, 193764524117, 270429257821, 156443017289, 173535068433, 19829489706, 209027989777, 32994099203, 25056116787, 171461574919, 277257060394, 159654215768, 341145616435, 186795491652, 992411792, 19847577778, 22055551156, 277769093205]
  | 2 => [89202622731, 164499423396, 293845401668, 298903339196, 338196955295, 350452449342, 64433160376, 235388534990, 240852205610, 52933230737, 49495605415, 99103408179, 281297027220, 321904771427, 314697842888, 352537215267, 45917798618, 102473400354, 112125804827, 17026580650, 228016455852, 311811572071, 351313461282, 206368669757, 20994719786, 135977893922, 309840117794, 26714701876, 42200137779, 245373468818, 282957906051, 134270812245, 190458363953, 317942268109, 30388781250, 154021462109, 211673219118, 343987454004, 25212026977, 198825410719, 218541916163, 237890502881, 296885813469, 314294010108, 346667876599, 26239303731, 280733089856, 136530297119, 139019485218, 17675059283, 85474803976, 27486191805, 77939998754, 233777987646, 276096155690, 281330516111, 638386259, 70814662909, 176718348606, 212581351501, 270500430132, 340028555563, 43719786709, 44698108118]
  | 3 => [109045022815, 215343366352, 283174764595, 317561176255, 126437753071, 27774877730, 31044272324, 58446839971, 307163824162, 114672140383, 346437189857, 12610699426, 344663720279, 19799212209, 79444115650, 281479610441, 99199221895, 171011932211, 301756645567, 64972390529, 239272525866, 294458491048, 128593821789, 275688587442, 59403469034, 143119089904, 45559120087, 100439949588, 104551022753, 178612011248, 318116593728, 207570927909, 265860153508, 61587456051, 113220649045, 182520578051, 17194942498, 80099606724, 199896072334, 263396130901, 34838216787, 56484364518, 180325515423, 313737019453, 212811776306, 144024666252, 159689998650, 335593079127, 344576163923, 14687142055, 27424391219, 30539120781, 99977068711, 192483885132, 25843990714, 148008468729, 262847332394, 18309185587, 81747050756, 177649156189, 197527142628, 276805452133, 353789739149, 52534509619]
  | 4 => [335581937698, 170747298098, 40361263155, 198311411780, 6959136889, 158281236522, 121658015851, 184164810773, 64018120791, 139014373597, 38835650602, 107306942520, 185791873179, 291587358805, 46754758828, 303070707715, 82247680172, 132337696819, 124802891827, 200586362998, 40435908817, 65414103285, 121340756197, 182202597437, 146302370095, 239521890338, 180038795584, 259883270496, 184964612259, 55675715811, 196372005039, 264036090016, 311909941450, 32362463325, 58939867369, 208546955313, 171517083794, 36226990131, 39491141683, 89829605645, 187110588559, 256083886431, 72924332218, 12553682978, 26713850043, 117873115384, 124199567648, 236846841929, 319497240717, 229954551901, 41279291477, 100970922262, 106680025251, 121996247167, 326720880691, 356558503970, 214669393932, 263370965209, 141222936610, 180673577282, 296478572586, 31245205682, 146286248238, 180694286547]
  | 5 => [282632257659, 17628725419, 57201393818, 156966584629, 267945443560, 76188287230, 3348824137, 55336960210, 145799446829, 157630005280, 199918747960, 287154831390, 302478262512, 313091424416, 137273802782, 264375238751, 230387351801, 294279774259, 181688402033, 258015297740, 227661185205, 316883009733, 348360474783, 238307115064, 69472682040, 222059823255, 250965590160, 285124329680, 24805638307, 74687512610, 57604047006, 279009886301, 28941418545, 231516864563, 73050292311, 291907174456, 14885126156, 155074232628, 92704800801, 318587142196, 144526934315, 165378850903, 100450172974, 237483393075, 91898314786, 95065735281, 73732980787, 88910201036, 219019477326, 219128660278, 258762211457, 347092811803, 117277130953, 155413119190, 209577705499, 236462211159, 261208604706, 18084855980, 209654448325, 168483946811, 216348623187, 314780876897, 32641056959, 89755943030]
  | 6 => [239931424819, 66552135765, 200469250379, 91339096334, 285658382398, 8023113779, 76972621827, 19034210338, 180032635044, 211071860778, 286179590241, 305856315656, 35579822131, 39689650384, 357059395792, 14728495272, 272482959416, 94970577012, 184563073145, 220055994489, 346441449630, 19187433601, 157588848674, 310859923824, 97233600785, 303325118515, 354988065130, 196321476890, 39524499644, 50311069773, 132605935835, 50027954402, 340815314986, 344079466538, 336395960487, 329771057186, 14169538726, 41962373331, 104709554249, 107348426755, 160268615729, 258990735392, 307459653700, 119511449790, 283049132145, 301917274176, 307928236199, 24920981689, 265219735724, 320301498658, 352883245234, 300712657068, 169771794529, 298890821849, 108621332761, 90760872082, 94218551358, 156462350361, 201577791530, 355645259894, 129711472702, 254745575587, 38271582414, 117835301146]
  | 7 => [176202317892, 109560397875, 189854908743, 242064294047, 80528867585, 174170112051, 103425900686, 108264226850, 127861063705, 178096177411, 322544599240, 341734588600, 334199783475, 114298257450, 324631658843, 134688866353, 340112245053, 169482256502, 257579679895, 261816123404, 78103511240, 53266284595, 70320193787, 340868530225, 3407282324, 138105192745, 233510076762, 2262302867, 38900203668, 172727926835, 299725881429, 347946156249, 157038870838, 263959937176, 39217725647, 60960342253, 141080002803, 232279441537, 262133186572, 144344154209, 172129648807, 188686729265, 206098137091, 292685545670, 13041860766, 15464398925, 88292392985, 253451173922, 246624551261, 49931485408, 330314612819, 341230551248, 2445213730, 49438064692, 268403015781, 38079889442, 135036797153, 287035424819, 50812616736, 286788288619, 77943734306, 161658765361, 329236218163, 100597563395]
  | _ => []
def S127_cpT_L7_g3 : Nat → List Nat
  | 0 => [151671799885, 347817836578, 15594553377, 306635014295, 22349807638, 66817622256, 115822624802, 129323171843, 165942722827, 84362657865, 19649200304, 68912480417, 97638088978, 116626358323, 144839409964, 163162685695, 275855507520, 68870406393, 34889007305, 134231687450, 190135337203, 12614434850, 43087429644, 186605305907, 193399488609, 143194914858, 134883835934, 302903001454, 139362107424, 257823080588, 6590562457, 71610007603, 207490121948, 268512067746, 262703153267, 156859957281, 166052626483, 298196074826, 277563048004]
  | _ => []
def S127_cpT_L7 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => S127_cpT_L7_g0 (c % 8)
  | 1 => S127_cpT_L7_g1 (c % 8)
  | 2 => S127_cpT_L7_g2 (c % 8)
  | 3 => S127_cpT_L7_g3 (c % 8)
  | _ => []
def S127_cpT_L8_g0 : Nat → List Nat
  | 0 => [279576707275, 144918118709, 160519880755, 423721959589, 105774383406, 114397741090, 143106572636, 386106392801, 96566182152, 222576443576, 43256512890, 72994783482, 157446504797, 277300380029, 324479287651, 41379364898, 195715858600, 71183237368, 257171390515, 197700812966, 43725881377, 62740431056, 153405685867, 153364529525, 176686366723, 297272803592, 369226809730, 14448394618, 145229152307, 241746313565, 300823413045, 357638471864, 374642966903, 390039470266, 127612354678, 146911134047, 168217018636, 305525162333, 37904253277, 156063760592, 193480884236, 285336994177, 374708895786, 118833348640, 153210585356, 211288785269, 395413815480, 128798490932, 374527951226, 76119277675, 302796374389, 389619908858, 186078461985, 213178319197, 417032110435, 335887401334, 387808362744, 8541372570, 266910630074, 411055882347, 122146783254, 246783475763, 291007889633, 109235077388]
  | 1 => [244505313331, 111232352629, 240165126378, 21550792929, 432061481164, 109497024776, 253642277242, 289870774646, 150471966923, 291795370286, 441758187724, 181163786291, 198031573347, 16684875827, 184903729533, 350388682977, 108145410082, 68179263713, 268848726067, 23364501658, 442329923738, 61864869973, 149554659683, 276830159234, 323221323959, 390555894127, 85665906891, 111176908984, 63967920501, 29736828990, 188686139546, 76949356930, 245633908792, 360212136287, 94036885883, 185873269000, 308734525791, 5026021542, 35350053067, 278476619810, 441293996410, 140928221565, 91234107704, 94095343802, 98840281121, 165807718616, 410322600120, 435723501619, 15624634402, 155503099946, 236056674507, 270260895766, 277204697271, 137805889722, 160433897506, 232854651266, 377837977980, 59643592760, 177472864624, 360706670975, 410304839811, 71948107827, 222962843960, 261113315553]
  | 2 => [424485519743, 156864610687, 229724717358, 321618116981, 160938328171, 439292985507, 95924322496, 157345710131, 50061377915, 435403030744, 29515776309, 94112776569, 321651146918, 72999829690, 231560970456, 357557403834, 374509469728, 381475553472, 27704230236, 119791091928, 332138676607, 12146770297, 160086491491, 379664007545, 73369714936, 284382265719, 2282225777, 298161275256, 409550979231, 22683975866, 406835036376, 430592622941, 222776983802, 416282640768, 95709429792, 243286081848, 3824222270, 220965437688, 140511150264, 223390597306, 259834052659, 433814110583, 28139847811, 233783558528, 163965632546, 374501867736, 267815485791, 298452123948, 56103731365, 189887217964, 215207510280, 67934683487, 123793244315, 395796021473, 82040652159, 187139621048, 24308941182, 375523049523, 393728033018, 65976992008, 163454255480, 199310573880, 242250088823, 317261611363]
  | 3 => [344840405099, 391916486904, 31188648291, 280965283925, 187766931840, 261835981064, 345480167649, 48368124272, 378841071994, 78349402154, 350354931745, 223839977823, 249408651489, 50628919299, 57836044672, 124657139915, 212997243192, 91836383457, 143232139642, 232692187522, 213410512947, 218109444130, 364425248830, 263362380155, 233861218490, 29242687680, 287693603194, 404028195006, 259058434051, 312636473498, 370477170691, 194985656695, 300864897131, 10148905336, 202139697507, 248660492291, 330145267964, 362100621478, 221580361980, 394705043569, 27955560824, 121426477141, 214076686528, 422071697784, 67293282520, 169021735224, 374186901878, 17619616123, 313506791800, 331192795198, 437965750646, 170344841590, 433252139391, 11406409912, 348954755374, 62881792302, 133952831856, 324879056947, 366843593016, 33489003, 270448984106, 272270033273, 329898983537, 240634626051]
  | 4 => [243718095226, 419530539224, 308490600682, 111991062714, 440881184934, 86102769928, 154808221862, 345618907510, 271293022563, 364610846771, 167051460987, 279583129713, 286085283891, 119487070508, 331444912511, 25939345521, 282165182498, 290751578161, 325907382314, 197465342083, 233832841518, 236738838749, 97783906554, 153991381195, 95972360440, 374091612245, 382678007864, 19313197090, 27899592867, 170965729659, 361520824503, 325759271078, 425299673271, 157678764215, 317202497750, 254877696309, 125102391330, 364801294718, 434787254497, 74088251558, 200619851979, 432999235767, 332952830135, 108694405154, 116565868794, 132234412083, 423249969335, 204107219160, 99079487491, 210796740792, 267886067928, 302986166574, 338293162143, 372552106035, 376539643936, 265158872, 186196623744, 382322737464, 18940887420, 126990221691, 3213164728, 413057024380, 182503276595, 226477473957]
  | 5 => [394912596134, 40134181128, 184230805555, 285493100808, 304492118396, 437669527586, 175539224792, 210902188147, 318784668030, 141325303994, 179385860330, 22553297264, 215786717409, 411911389226, 311185047777, 18855231595, 431866511514, 6077153654, 145793548442, 97087258675, 172114378784, 395900485900, 41727951073, 438562783610, 114579800298, 187953774778, 105068691587, 185873203579, 182501965989, 323977150819, 75135058154, 336003334195, 24886640843, 348528967989, 19322634325, 144227237939, 64263946474, 346717421916, 383968542742, 102951616733, 272083059072, 393943581058, 189945741315, 335861907840, 373663334403, 68240998784, 84661174275, 213811396715, 378594721795, 30540169480, 294158073907, 316744597658, 363265392643, 23969333603, 214196420693, 264970567914, 29815144614, 175460450346, 61093183619, 243515064704, 50281381922, 186937507994, 289926086968, 435111723192]
  | 6 => [304553460021, 56397791610, 98038645085, 48047063062, 302741913948, 90045284664, 156940632332, 427593630077, 149889679473, 204505940127, 169835888747, 364622446970, 18121949368, 43522850867, 144675569848, 173488603139, 355670294830, 385897922714, 12220563642, 51887538544, 102674268202, 164741644666, 371523911888, 3722051893, 134524829747, 92818309384, 119477633057, 381671964684, 1910505820, 147400884408, 245950579000, 52022018397, 72739520733, 410287865905, 12422283642, 123418378273, 188234727640, 378041729131, 130570322005, 224276971723, 98516009328, 112965124364, 395802968229, 316207268189, 320646939002, 89039503445, 147435880611, 192485785763, 207642362205, 334747074744, 398224457841, 105931210814, 290070069452, 50869370965, 59455766577, 297791652148, 427379195955, 124373631349, 188633776509, 208159309875, 409443434760, 335016755425, 48943792353, 248955207866]
  | 7 => [422962987272, 205181747234, 280560206210, 317072801834, 20800471194, 85906686166, 153571033322, 415973179617, 141265076309, 146453627248, 423407059128, 436687798464, 358156927240, 211610894522, 434876252537, 201703424183, 420262772748, 341981724790, 383136890987, 1534984224, 80398123381, 144658268541, 276813578448, 346906689836, 399345975655, 5264834746, 385746599987, 219894841569, 280498143500, 325672632354, 357675893084, 307841073416, 133501092189, 236584698242, 252654256162, 96044318782, 435922206954, 57258409987, 403100795262, 54197289224, 295424884787, 118280749169, 199258734974, 438582050970, 225723285882, 191618023736, 303406317733, 22543794485, 278442868986, 245099462956, 259251830787, 20732248412, 426735042691, 19663552893, 103525515429, 272210067459, 374532800894, 150393389059, 233781723170, 269119717489, 313700384771, 370692260005, 289048166625, 31602180299]
  | _ => []
def S127_cpT_L8_g1 : Nat → List Nat
  | 0 => [334631469344, 294862782515, 341049868600, 41851945164, 399456796974, 426132767088, 409816596666, 41051488639, 378599833852, 29060431914, 259430809765, 427732566048, 435167625599, 86219751427, 293172346987, 312191287677, 182905274602, 326602719615, 142367522819, 271545532767, 375212933154, 375816913264, 115747848408, 210916540419, 282758807603, 338139545603, 404117717378, 49339302266, 149485846840, 153997803633, 200518598659, 290740240491, 348227305675, 401299079384, 122173129072, 166880608307, 167904149688, 229533745386, 293699125621, 90859438187, 276792606972, 292317429981, 121416843447, 186651246973, 208194502774, 18936103098, 182086533169, 185606144056, 242600509704, 108331991125, 368719036792, 13940621528, 147542179925, 133326635386, 227570024799, 318012588065, 191617171720, 33099022519, 255391367543, 274012962872, 102221414712, 200258420821, 10741809155, 223151128689]
  | 1 => [246764732523, 251040170091, 395773935837, 73553674399, 338855198904, 397148160264, 136338145629, 200116994397, 29746332027, 418058142075, 31049318583, 34991047038, 142675739005, 171119345667, 335561228474, 413551558920, 119837163902, 16606167043, 413655630203, 89351127418, 93430022493, 368976200028, 107770151261, 211415859575, 215726358712, 203370856750, 341732294881, 203775737963, 359871611192, 53800534250, 26361659454, 195599204403, 252643770618, 408008523960, 178147623176, 185599721697, 349462265907, 193321041971, 348766273891, 370793709947, 396349866192, 34040053782, 46529052704, 201302475125, 395103043935, 66731376643, 376450318387, 1421672821, 58071253372, 325526749338, 91507786075, 317280682170, 134361382954, 433779834883, 54531719542, 403034538174, 412161146965, 6893928499, 258383216904, 439132160368, 401222992219, 289174913401, 340082950518, 359704363388]
  | 2 => [48299311153, 174695776635, 272037052799, 402883280981, 61055435107, 294875365427, 157326967157, 264998289411, 426482401544, 79323922435, 140225740856, 181384380619, 42911072440, 246123463024, 380459417902, 64776765491, 7831945450, 253190865130, 319218778154, 89860276390, 211446202631, 226020426111, 301988708386, 86621618360, 130720268667, 251084210218, 424716861815, 373591376055, 111180644465, 117607432456, 330452828163, 41865642167, 409254166531, 435981779127, 327416873143, 352335429835, 398856224771, 115832258752, 296860909877, 21815558328, 295049363804, 418231877816, 92748579118, 141604159800, 309049098274, 211894272379, 377339642120, 397664976929, 168718303418, 327574749367, 184675008678, 188175941818, 278568173784, 300666257441, 110013644856, 227842916720, 170003267800, 125346709507, 211308380267, 172206325944, 355193913569, 209079435267, 421488754891, 243139346605]
  | 3 => [123369881786, 297377661192, 364661834077, 11304698120, 105272574220, 208509600123, 209670373628, 298253287803, 36787585216, 396588089503, 43419828275, 335065776451, 131211067395, 254728732981, 339669352634, 386190147635, 290387853537, 31140479351, 73054027962, 324338778163, 434066162038, 293656133944, 332320211319, 332612173873, 78428373300, 254704419084, 309652160625, 240071999713, 262854607197, 273760649402, 132439409015, 239174484131, 427128455393, 105902768392, 362579492915, 368352493946, 182255747336, 382592286782, 168148533456, 60516073706, 346544013696, 384900464674, 440778621153, 157954212219, 207464300853, 236675072268, 237979107712, 296766144546, 196413358131, 408822677690, 132410704255, 205652754780, 261471862992, 63140397324, 240772579413, 425893101602, 75086626867, 249680625976, 265069002755, 70578143605, 203155439648, 288344703351, 56391303371, 115133644968]
  | 4 => [136965718397, 152324800554, 353852784989, 365353501040, 79280537968, 112963158067, 283066564920, 332699009109, 254610112677, 324376985978, 386037055788, 175660335258, 228892148098, 209046143344, 251409072392, 232356249731, 281552224289, 377141199082, 320969244922, 286397563261, 319157698808, 284231270586, 15875965196, 21781086412, 60806791352, 110578893180, 204984877118, 302147239968, 26602635379, 307150324097, 378323992962, 23545577850, 425617457265, 13584433404, 250231587184, 296752382003, 389576589692, 326051102872, 31554535475, 228106502178, 94833541501, 102251495427, 220086206467, 245500084266, 309947400226, 43725226170, 172668813344, 136526233603, 320032931891, 417213645112, 129380909411, 186759971202, 273526161676, 310336553343, 21577990195, 65557561723, 162361114810, 172592726328, 374115402111, 106494493055, 377279938752, 70692896802, 310582902787, 375468392825]
  | 5 => [34361311440, 106975592499, 319384912240, 329379086561, 307187286202, 381814964607, 9988145283, 47569109373, 273873109375, 281768558975, 57524027424, 307136364709, 287108890845, 397966770283, 139495539074, 323684335619, 359180861599, 21582053755, 331263312064, 366521417953, 411890876599, 20768883070, 72852242435, 191864504570, 219877474655, 146043830536, 208048816311, 335903064448, 361805250723, 190052958456, 376016535930, 185691603244, 201332424896, 90141032632, 161074053422, 304093200648, 110378549473, 180630978592, 375066788189, 83445612926, 263160856741, 305219305853, 383322882231, 127058444538, 159064457250, 182604464170, 266148315517, 17037066615, 369309319519, 253000482982, 368996843902, 136769503416, 138668736597, 397145735554, 42367320442, 78810579169, 358710771875, 403760677027, 72282276108, 298193780787, 76742590714, 178490834978, 294470287467, 139674976556]
  | 6 => [234600857651, 276169059, 74931044600, 230595166259, 210298274026, 191695356090, 311018258483, 52648804555, 270417264682, 177745297759, 277449212154, 400446521377, 162627125560, 275637666040, 218005045280, 358713327841, 137056682362, 229201346715, 217384747260, 238323826874, 261233049603, 300624380017, 411258060851, 418637480170, 222273405279, 250494779499, 340164476931, 429581664290, 438168060072, 309311177080, 372069040496, 381249323242, 405341798625, 430693875877, 433136009278, 428571295992, 130480865631, 153321668829, 118651617592, 264181448811, 348628582598, 428964773891, 85860876643, 344528126003, 426686611841, 93081174394, 171368120572, 234445209632, 31969313070, 220078866483, 228018028707, 12913541233, 431199420795, 395295195510, 263294550392, 43781128375, 123895742630, 201842163797, 365032440058, 237993328691, 300589121539, 324066869290, 389160501310, 436816642431]
  | 7 => [203047633196, 243985809562, 26031227064, 388131062111, 123027718523, 205032522101, 210799100253, 220205940843, 102234194269, 59089682598, 62590615738, 226829795532, 102257590640, 163304308955, 221580492851, 418027798635, 387223912827, 163226910936, 197770936504, 229608587489, 8773828774, 166049677562, 272459563387, 117554020654, 428411781227, 164238131448, 327022739672, 414070407352, 161057014133, 260614193530, 272467296520, 382629118135, 209480450214, 387573284898, 4387438751, 15924985890, 160426623160, 287923044511, 300296503676, 269686472738, 331952619832, 80895541627, 167566115194, 348161704244, 162819014741, 171405410512, 85305196778, 280338432051, 114486673633, 415579439296, 225215512792, 361612902442, 6834487330, 133800984627, 211737379008, 413767893369, 160937541635, 402892062984, 422858064086, 209925833081, 130509439139, 383604031539, 53830484053, 57130680451]
  | _ => []
def S127_cpT_L8_g2 : Nat → List Nat
  | 0 => [412798681139, 244418609184, 254279876988, 114881069210, 387011444928, 16622026938, 261980946618, 385199899001, 33631109499, 433506943083, 166801899523, 167493632032, 244603158837, 394998579584, 183639998689, 206562525315, 428998918369, 328590033269, 50075009178, 170360504704, 223991103788, 229992956120, 287769952556, 20149043500, 182483943806, 29359669251, 195383918842, 416593150177, 34291056643, 193572372728, 79722446899, 241988075832, 65720680533, 105916596599, 147136053473, 148271464499, 195423109420, 6154486062, 14998503555, 291281305979, 293191352704, 242012389626, 316684435834, 417380630830, 200465776794, 239555969336, 198485279105, 234332160062, 240200843512, 98080915622, 391419920696, 39675167032, 56761253921, 154135822495, 211680296994, 336050258295, 38654837036, 3795583331, 211251167435, 103870103804, 267870011701, 2923823189, 352598229026, 168288059701]
  | 1 => [266058465628, 255684247804, 319463096572, 333128859699, 51842187516, 94850252885, 195580461368, 199855898936, 22369403101, 341110292587, 50424054115, 78133789058, 203446747485, 347610677624, 47469691072, 105514795050, 411389526392, 56611111128, 143768617336, 407825219618, 45658145145, 141229490283, 227116253436, 274552258938, 292074750327, 361641935046, 284376957112, 69306155194, 223894503733, 5766119531, 81239015537, 222082957660, 308247462267, 319042683256, 66279178490, 76281676044, 328882323720, 225384267907, 377009078323, 64467632376, 152591466808, 236324126945, 157430120797, 198585090234, 297134784619, 18031313121, 123923726495, 35488727342, 58833698867, 235978424405, 115945635925, 227287826810, 127415156902, 290941698256, 385931280570, 441374736446, 221294690336, 8076001398, 32306168076, 41171484936, 82117198126, 89066242202, 151333306551, 64698057089]
  | 2 => [266096410808, 348975858023, 103356104822, 366082523487, 408583340163, 410241663288, 174043627686, 211694977207, 325507219830, 255468306597, 89965854945, 280938283139, 361671163946, 340792770824, 435130990796, 69287608699, 243691094067, 92419719200, 107974820221, 118936764650, 351025430731, 103616020705, 396858163568, 191562252502, 162164768936, 199901249922, 338596004220, 408493162744, 411034976259, 402374852988, 404900151461, 19057410099, 20310589690, 134753943932, 265669509370, 424209088894, 322107015519, 148895956995, 177417617450, 197525045622, 263857963256, 437195505973, 121327452193, 238909194589, 329503015080, 435383959900, 378040811875, 385846411615, 25312100731, 223043256523, 287571312691, 310028009852, 322407104895, 63999312253, 283062829429, 346609090611, 359446479034, 108859883552, 109147324784, 213336129701, 384797507967, 127951896885, 242802229355, 155925741954]
  | 3 => [276232601983, 327724958051, 397103464664, 10065084791, 391729643554, 74081173859, 118400483482, 309732442146, 406845653158, 44615991679, 106486104443, 245607170316, 403606995128, 117534032056, 276390478207, 136991670456, 335421308970, 392234074219, 428166021233, 85388624250, 239087321139, 241947312349, 259538092320, 71046725815, 37718982769, 92235694263, 166071697573, 326143443029, 351086837976, 25827147883, 165028954266, 211688030472, 377786925239, 356116004867, 72185610424, 409733955886, 259253666141, 103101432187, 234820469114, 192845119867, 200670052459, 345403818205, 359419150370, 426202038357, 189851435050, 288485081272, 335005876275, 424975597610, 146881970440, 154905739468, 219088355514, 344798855477, 21869756600, 190886576479, 359418102062]
  | _ => []
def S127_cpT_L8 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => S127_cpT_L8_g0 (c % 8)
  | 1 => S127_cpT_L8_g1 (c % 8)
  | 2 => S127_cpT_L8_g2 (c % 8)
  | _ => []
def S127_cpT_L9 : Nat → List Nat
  | 0 => [2138727514145, 2832856514592, 3076792516670, 8707954049056, 9334867886112, 2393259180094, 7811779330051, 10365291462718, 8989684989984, 4051024019488, 5676351684611, 6134954393662, 1000293335072, 2892035457086, 4885898133536, 7792429236286, 675602563105, 8198214516768, 4575724634144, 9393181032510, 822304899105, 7379034767392, 1246916313110, 8227830104126, 11431795621950, 1579356717089, 3269496209441, 4328304082976, 6694942015520, 7472299507744, 564419690529, 10266444693566, 9044936622142, 2508639830019, 3552572538913, 10161439244350, 11357140549635, 891427815456, 5661674176544, 7905666138145, 4228985978912, 9647029551136, 2152182710334, 4836618928161, 10800310255648, 11073103134753, 11530642325566]
  | _ => []
def S127_cpT : Nat → Nat → List Nat
  | 4 => S127_cpT_L4
  | 5 => S127_cpT_L5
  | 6 => S127_cpT_L6
  | 7 => S127_cpT_L7
  | 8 => S127_cpT_L8
  | 9 => S127_cpT_L9
  | _ => fun _ => []
def S127_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 2]
  | _ => []
def S127_cbT_L5 : Nat → List Nat
  | 0 => [0, 1, 2, 7, 10, 12, 13, 16, 19, 21, 22, 23, 24, 25, 28, 29]
  | _ => []
def S127_cbT_L6 : Nat → List Nat
  | 0 => [0, 1, 3, 5, 6, 6, 9, 13, 15, 19, 22, 26, 27, 27, 28, 29, 33, 36, 36, 36, 36, 39, 40, 43, 43, 44, 46, 49, 52, 56, 58, 61, 63, 63, 66, 67, 68, 70, 74, 77, 78, 79, 83, 85, 86, 86, 87, 89, 93, 93, 95, 98, 99, 100, 101, 102, 104, 108, 111, 112, 113, 113, 115, 115]
  | 1 => [115, 118, 120, 122, 123, 125, 127, 128, 132, 136, 141, 144, 147, 149, 151, 152, 157, 160, 161, 163, 165, 166, 166, 168, 173, 174, 179, 180, 183, 184, 185, 192, 195, 195, 197, 198, 200, 203, 208, 208, 210, 211, 212, 214, 215, 217, 220, 221, 223, 225, 225, 225, 226, 231, 235, 235, 239, 241, 243, 244, 245, 245, 248, 252]
  | 2 => [252, 256, 258, 260, 263, 266, 267, 268, 271, 273, 274, 276, 279, 285, 286, 286, 288, 288, 289, 292, 295, 296, 299]
  | _ => []
def S127_cbT_L7_g0 : Nat → List Nat
  | 0 => [0, 2, 5, 7, 9, 14, 16, 18, 21, 21, 22, 25, 32, 33, 35, 38, 40, 44, 47, 48, 49, 49, 50, 55, 58, 63, 67, 68, 70, 74, 74, 77, 79, 81, 83, 84, 84, 87, 89, 89, 91, 95, 98, 100, 102, 102, 103, 106, 106, 109, 111, 115, 116, 124, 126, 130, 131, 132, 134, 137, 141, 144, 146, 146]
  | 1 => [147, 152, 153, 158, 162, 165, 171, 174, 174, 174, 176, 180, 182, 183, 183, 187, 188, 189, 190, 191, 192, 194, 195, 197, 200, 204, 208, 210, 212, 213, 214, 214, 216, 216, 219, 222, 224, 228, 230, 233, 236, 237, 238, 239, 240, 242, 246, 249, 252, 253, 253, 256, 258, 259, 262, 263, 264, 266, 266, 268, 270, 272, 275, 277]
  | 2 => [279, 279, 279, 279, 281, 284, 285, 286, 286, 289, 294, 299, 301, 303, 305, 308, 310, 311, 313, 314, 318, 319, 319, 322, 322, 324, 326, 327, 328, 331, 333, 333, 335, 335, 337, 337, 338, 341, 341, 342, 345, 347, 351, 352, 354, 355, 357, 359, 360, 362, 363, 366, 370, 372, 373, 374, 375, 376, 378, 381, 381, 384, 384, 386]
  | 3 => [388, 389, 392, 394, 397, 398, 400, 401, 401, 404, 406, 408, 412, 413, 414, 416, 416, 420, 421, 422, 424, 427, 427, 429, 431, 434, 437, 438, 441, 441, 442, 445, 445, 449, 450, 452, 456, 459, 460, 460, 464, 464, 466, 467, 467, 469, 469, 470, 470, 470, 472, 473, 475, 477, 478, 479, 481, 483, 484, 487, 488, 488, 492, 495]
  | 4 => [497, 501, 503, 506, 510, 510, 511, 511, 512, 513, 518, 524, 526, 526, 528, 531, 535, 538, 540, 544, 546, 548, 549, 554, 556, 557, 559, 559, 562, 563, 563, 564, 566, 570, 572, 572, 575, 576, 577, 579, 580, 582, 583, 584, 586, 589, 591, 593, 596, 596, 598, 599, 602, 606, 608, 609, 611, 612, 615, 618, 621, 623, 624, 625]
  | 5 => [627, 628, 631, 636, 640, 642, 643, 643, 644, 646, 648, 651, 657, 657, 659, 659, 660, 661, 663, 666, 667, 667, 670, 674, 675, 677, 679, 682, 682, 685, 688, 691, 693, 693, 694, 694, 696, 697, 701, 703, 703, 704, 706, 709, 712, 714, 718, 719, 721, 723, 727, 732, 733, 738, 745, 749, 750, 751, 751, 754, 756, 756, 758, 760]
  | 6 => [761, 762, 765, 766, 769, 772, 773, 774, 775, 776, 777, 778, 781, 783, 784, 786, 787, 789, 794, 799, 800, 803, 805, 810, 812, 813, 813, 816, 822, 822, 823, 823, 825, 826, 828, 830, 832, 834, 837, 843, 844, 846, 849, 851, 853, 854, 857, 859, 860, 861, 863, 867, 870, 871, 871, 872, 875, 877, 877, 880, 882, 885, 886, 887]
  | 7 => [889, 890, 893, 894, 896, 901, 902, 902, 902, 903, 905, 906, 907, 912, 915, 917, 917, 921, 924, 927, 929, 932, 932, 933, 934, 934, 934, 937, 942, 943, 945, 947, 951, 951, 953, 954, 955, 957, 961, 963, 966, 968, 968, 970, 972, 973, 976, 976, 978, 981, 984, 985, 989, 992, 992, 994, 996, 997, 999, 1001, 1002, 1004, 1006, 1007]
  | _ => []
def S127_cbT_L7_g1 : Nat → List Nat
  | 0 => [1010, 1013, 1017, 1017, 1019, 1019, 1021, 1022, 1023, 1024, 1027, 1028, 1034, 1036, 1036, 1042, 1043, 1046, 1048, 1051, 1051, 1053, 1057, 1060, 1061, 1063, 1063, 1064, 1065, 1066, 1067, 1069, 1072, 1075, 1079, 1082, 1084, 1084, 1085, 1088, 1089, 1091, 1095, 1096, 1096, 1099, 1101, 1103, 1105, 1106, 1107, 1108, 1111, 1114, 1116, 1116, 1120, 1123, 1124, 1127, 1132, 1133, 1135, 1137]
  | 1 => [1139, 1141, 1142, 1145, 1145, 1147, 1148, 1152, 1155, 1158, 1160, 1161, 1162, 1166, 1168, 1170, 1171, 1171, 1175, 1176, 1179, 1183, 1186, 1190, 1197, 1199, 1201, 1201, 1202, 1203, 1208, 1212, 1212, 1214, 1214, 1219, 1220, 1221, 1225, 1227, 1227, 1229, 1229, 1232, 1235, 1237, 1238, 1239, 1240, 1241, 1241, 1242, 1247, 1247, 1248, 1249, 1249, 1252, 1256, 1260, 1260, 1261, 1265, 1265]
  | 2 => [1270, 1273, 1275, 1279, 1281, 1282, 1282, 1284, 1286, 1288, 1290, 1294, 1296, 1297, 1298, 1299, 1300, 1304, 1306, 1306, 1308, 1309, 1313, 1316, 1317, 1318, 1320, 1322, 1323, 1329, 1330, 1333, 1336, 1338, 1341, 1345, 1345, 1345, 1346, 1348, 1349, 1350, 1358, 1360, 1362, 1364, 1367, 1368, 1372, 1374, 1376, 1378, 1380, 1381, 1382, 1382, 1384, 1386, 1388, 1390, 1396, 1401, 1401, 1403]
  | 3 => [1406, 1408, 1409, 1411, 1413, 1414, 1415, 1420, 1420, 1423, 1425, 1427, 1428, 1429, 1429, 1432, 1435, 1436, 1439, 1440, 1440, 1441, 1442, 1443, 1444, 1450, 1451, 1452, 1455, 1459, 1460, 1462, 1463, 1468, 1470, 1471, 1471, 1473, 1476, 1478, 1484, 1485, 1486, 1487, 1489, 1490, 1491, 1492, 1493, 1496, 1499, 1504, 1504, 1506, 1511, 1516, 1520, 1521, 1524, 1524, 1527, 1527, 1530, 1532]
  | 4 => [1535, 1538, 1540, 1545, 1546, 1548, 1548, 1553, 1553, 1554, 1557, 1561, 1562, 1562, 1562, 1564, 1566, 1570, 1571, 1574, 1575]
  | _ => []
def S127_cbT_L7 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => S127_cbT_L7_g0 (c % 8)
  | 1 => S127_cbT_L7_g1 (c % 8)
  | _ => []
def S127_cbT_L8_g0 : Nat → List Nat
  | 0 => [0, 0, 1, 3, 4, 8, 10, 15, 17, 19, 20, 23, 27, 28, 34, 38, 43, 46, 47, 47, 48, 49, 52, 55, 57, 59, 59, 60, 60, 60, 63, 63, 65, 65, 67, 69, 70, 70, 72, 75, 77, 78, 80, 81, 83, 85, 87, 90, 92, 93, 95, 97, 98, 98, 101, 104, 105, 106, 110, 112, 112, 117, 121, 125]
  | 1 => [129, 132, 132, 134, 136, 138, 141, 146, 149, 152, 154, 155, 156, 157, 160, 162, 164, 166, 166, 166, 170, 172, 174, 176, 176, 178, 179, 180, 182, 184, 187, 190, 194, 195, 196, 199, 201, 203, 205, 209, 212, 215, 216, 216, 217, 220, 223, 225, 230, 230, 232, 232, 234, 236, 239, 243, 245, 247, 251, 255, 258, 259, 261, 264]
  | 2 => [266, 267, 268, 268, 269, 271, 271, 275, 275, 278, 279, 280, 283, 287, 289, 291, 291, 291, 292, 295, 297, 298, 299, 303, 304, 311, 313, 314, 316, 318, 321, 326, 326, 329, 331, 331, 334, 335, 337, 339, 339, 342, 344, 346, 348, 350, 351, 352, 354, 356, 359, 362, 365, 369, 373, 375, 376, 376, 378, 379, 380, 382, 384, 385]
  | 3 => [387, 389, 392, 394, 396, 396, 402, 403, 406, 407, 407, 409, 412, 415, 418, 422, 424, 426, 427, 429, 432, 434, 435, 436, 436, 437, 441, 445, 446, 449, 449, 450, 452, 452, 455, 456, 459, 460, 461, 463, 465, 467, 473, 475, 479, 480, 481, 483, 485, 487, 489, 492, 493, 495, 497, 499, 501, 504, 505, 510, 511, 513, 513, 515]
  | 4 => [517, 518, 519, 521, 525, 528, 530, 531, 534, 537, 539, 543, 546, 548, 549, 551, 554, 554, 555, 557, 561, 563, 565, 568, 569, 572, 574, 579, 580, 582, 583, 584, 585, 586, 590, 592, 593, 595, 598, 599, 601, 603, 605, 606, 606, 610, 613, 614, 616, 617, 621, 621, 621, 623, 626, 627, 628, 630, 633, 636, 637, 640, 644, 646]
  | 5 => [646, 649, 650, 651, 651, 652, 652, 652, 652, 655, 656, 659, 663, 667, 668, 670, 671, 672, 674, 674, 677, 679, 680, 682, 683, 685, 686, 688, 690, 694, 696, 697, 697, 698, 699, 701, 703, 704, 707, 710, 712, 714, 716, 720, 721, 724, 725, 726, 728, 731, 731, 734, 737, 740, 742, 743, 745, 747, 752, 754, 757, 760, 763, 766]
  | 6 => [771, 772, 776, 776, 779, 781, 783, 786, 787, 787, 789, 790, 792, 796, 797, 799, 801, 805, 806, 807, 808, 808, 813, 814, 815, 818, 819, 820, 822, 827, 829, 830, 832, 835, 835, 836, 838, 842, 844, 844, 845, 846, 849, 849, 853, 857, 861, 863, 865, 866, 866, 868, 871, 875, 879, 881, 883, 883, 886, 890, 892, 895, 897, 900]
  | 7 => [901, 903, 905, 908, 909, 910, 911, 912, 914, 915, 916, 920, 923, 925, 927, 928, 931, 932, 934, 935, 938, 940, 941, 944, 947, 947, 949, 950, 951, 954, 955, 960, 962, 962, 964, 968, 968, 969, 972, 976, 976, 977, 977, 978, 980, 983, 985, 986, 987, 988, 992, 994, 995, 995, 999, 999, 1001, 1004, 1006, 1008, 1010, 1012, 1016, 1019]
  | _ => []
def S127_cbT_L8_g1 : Nat → List Nat
  | 0 => [1020, 1022, 1025, 1025, 1027, 1029, 1031, 1032, 1034, 1035, 1035, 1038, 1041, 1042, 1046, 1047, 1049, 1052, 1053, 1054, 1056, 1056, 1060, 1061, 1065, 1065, 1068, 1070, 1073, 1074, 1075, 1076, 1078, 1080, 1081, 1083, 1085, 1087, 1089, 1090, 1092, 1093, 1096, 1098, 1102, 1105, 1108, 1110, 1114, 1114, 1115, 1117, 1118, 1122, 1125, 1127, 1128, 1130, 1133, 1135, 1138, 1139, 1139, 1140]
  | 1 => [1140, 1142, 1144, 1145, 1146, 1151, 1152, 1154, 1157, 1158, 1161, 1162, 1165, 1167, 1169, 1173, 1173, 1175, 1176, 1176, 1181, 1183, 1188, 1189, 1194, 1194, 1198, 1198, 1200, 1205, 1207, 1209, 1211, 1213, 1215, 1219, 1219, 1219, 1219, 1221, 1222, 1225, 1229, 1231, 1235, 1239, 1239, 1240, 1244, 1245, 1248, 1249, 1250, 1252, 1253, 1255, 1260, 1260, 1264, 1268, 1271]
  | _ => []
def S127_cbT_L8 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => S127_cbT_L8_g0 (c % 8)
  | 1 => S127_cbT_L8_g1 (c % 8)
  | _ => []
def S127_cbT_L9 : Nat → List Nat
  | 0 => [0, 1, 5, 8, 8, 9, 10, 12, 12, 12, 16, 18, 20, 22, 23, 25, 26, 30, 32, 33, 34, 37, 40, 42, 47]
  | _ => []
def S127_cbT : Nat → Nat → List Nat
  | 4 => S127_cbT_L4
  | 5 => S127_cbT_L5
  | 6 => S127_cbT_L6
  | 7 => S127_cbT_L7
  | 8 => S127_cbT_L8
  | 9 => S127_cbT_L9
  | _ => fun _ => []
def S127_cbAt (s b : Nat) : Nat := (S127_cbT s (b / 64)).getD (b % 64) 0
def S127_cpAt (s i : Nat) : Nat := (S127_cpT s (i / 64)).getD (i % 64) 0
def S127_cvAt (k : Nat) : Nat :=
  let e := (S127_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def S127_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d1_0 roots_d1_0 9 s ws hint
  | 1 => checkCutEntry dom_d1_1 roots_d1_1 9 s ws hint
  | 2 => checkCutEntry dom_d2_0 roots_d2_0 9 s ws hint
  | 3 => checkCutEntry dom_d4_4 roots_d4_4 9 s ws hint
  | 4 => checkCutEntry dom_d32_32 roots_d32_32 8 s ws hint
  | 5 => checkCutEntry dom_d36_36 roots_d36_36 7 s ws hint
  | 6 => checkCutEntry dom_d49_32 roots_d49_32 5 s ws hint
  | 7 => checkCutEntry dom_d22_16 roots_d22_16 5 s ws hint
  | 8 => checkCutEntry dom_d8_8 roots_d8_8 7 s ws hint
  | 9 => checkCutEntry dom_d65_64 roots_d65_64 6 s ws hint
  | 10 => checkCutEntry dom_d40_40 roots_d40_40 5 s ws hint
  | 11 => checkCutEntry dom_d2_2 roots_d2_2 8 s ws hint
  | 12 => checkCutEntry dom_d15_0 roots_d15_0 2 s ws hint
  | 13 => checkCutEntry dom_d105_96 roots_d105_96 2 s ws hint
  | 14 => checkCutEntry dom_d18_18 roots_d18_18 6 s ws hint
  | 15 => checkCutEntry dom_d97_96 roots_d97_96 3 s ws hint
  | 16 => checkCutEntry dom_d79_64 roots_d79_64 1 s ws hint
  | 17 => checkCutEntry dom_d113_96 roots_d113_96 2 s ws hint
  | 18 => checkCutEntry dom_d31_16 roots_d31_16 1 s ws hint
  | 19 => checkCutEntry dom_d56_56 roots_d56_56 3 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d1_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d2_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d32_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d36_36 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d49_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d22_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d8_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d65_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d40_40 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d2_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d15_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d105_96 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d18_18 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d97_96 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d79_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d113_96 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d31_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d56_56 _ hc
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
theorem S127_z4 : ∀ i, 0 ≤ i → i < 0 → S127_Z 4 i = true := by omega
theorem S127_z5_0 : span (S127_Z 5) 4 0 = true := by decide +kernel
theorem S127_z5_1 : span (S127_Z 5) 4 4 = true := by decide +kernel
theorem S127_z5 : ∀ i, 0 ≤ i → i < 8 → S127_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok S127_z5_0 i (by omega) (by omega) else span_ok S127_z5_1 i (by omega) (by omega))
theorem S127_z6_0 : span (S127_Z 6) 4 0 = true := by decide +kernel
theorem S127_z6_1 : span (S127_Z 6) 4 4 = true := by decide +kernel
theorem S127_z6_2 : span (S127_Z 6) 4 8 = true := by decide +kernel
theorem S127_z6_3 : span (S127_Z 6) 4 12 = true := by decide +kernel
theorem S127_z6_4 : span (S127_Z 6) 4 16 = true := by decide +kernel
theorem S127_z6_5 : span (S127_Z 6) 4 20 = true := by decide +kernel
theorem S127_z6_6 : span (S127_Z 6) 4 24 = true := by decide +kernel
theorem S127_z6_7 : span (S127_Z 6) 4 28 = true := by decide +kernel
theorem S127_z6_8 : span (S127_Z 6) 2 32 = true := by decide +kernel
theorem S127_z6 : ∀ i, 0 ≤ i → i < 34 → S127_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 16 then (if h1 : i < 8 then (if h2 : i < 4 then span_ok S127_z6_0 i (by omega) (by omega) else span_ok S127_z6_1 i (by omega) (by omega)) else (if h2 : i < 12 then span_ok S127_z6_2 i (by omega) (by omega) else span_ok S127_z6_3 i (by omega) (by omega))) else (if h1 : i < 24 then (if h2 : i < 20 then span_ok S127_z6_4 i (by omega) (by omega) else span_ok S127_z6_5 i (by omega) (by omega)) else (if h2 : i < 28 then span_ok S127_z6_6 i (by omega) (by omega) else (if h3 : i < 32 then span_ok S127_z6_7 i (by omega) (by omega) else span_ok S127_z6_8 i (by omega) (by omega)))))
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
theorem S127_z7_18 : span (S127_Z 7) 4 72 = true := by decide +kernel
theorem S127_z7_19 : span (S127_Z 7) 4 76 = true := by decide +kernel
theorem S127_z7_20 : span (S127_Z 7) 4 80 = true := by decide +kernel
theorem S127_z7_21 : span (S127_Z 7) 4 84 = true := by decide +kernel
theorem S127_z7_22 : span (S127_Z 7) 4 88 = true := by decide +kernel
theorem S127_z7_23 : span (S127_Z 7) 4 92 = true := by decide +kernel
theorem S127_z7_24 : span (S127_Z 7) 4 96 = true := by decide +kernel
theorem S127_z7_25 : span (S127_Z 7) 4 100 = true := by decide +kernel
theorem S127_z7_26 : span (S127_Z 7) 4 104 = true := by decide +kernel
theorem S127_z7_27 : span (S127_Z 7) 4 108 = true := by decide +kernel
theorem S127_z7_28 : span (S127_Z 7) 4 112 = true := by decide +kernel
theorem S127_z7_29 : span (S127_Z 7) 3 116 = true := by decide +kernel
theorem S127_z7 : ∀ i, 0 ≤ i → i < 119 → S127_Z 7 i = true := fun i _ hi =>
  (if h0 : i < 60 then (if h1 : i < 28 then (if h2 : i < 12 then (if h3 : i < 4 then span_ok S127_z7_0 i (by omega) (by omega) else (if h4 : i < 8 then span_ok S127_z7_1 i (by omega) (by omega) else span_ok S127_z7_2 i (by omega) (by omega))) else (if h3 : i < 20 then (if h4 : i < 16 then span_ok S127_z7_3 i (by omega) (by omega) else span_ok S127_z7_4 i (by omega) (by omega)) else (if h4 : i < 24 then span_ok S127_z7_5 i (by omega) (by omega) else span_ok S127_z7_6 i (by omega) (by omega)))) else (if h2 : i < 44 then (if h3 : i < 36 then (if h4 : i < 32 then span_ok S127_z7_7 i (by omega) (by omega) else span_ok S127_z7_8 i (by omega) (by omega)) else (if h4 : i < 40 then span_ok S127_z7_9 i (by omega) (by omega) else span_ok S127_z7_10 i (by omega) (by omega))) else (if h3 : i < 52 then (if h4 : i < 48 then span_ok S127_z7_11 i (by omega) (by omega) else span_ok S127_z7_12 i (by omega) (by omega)) else (if h4 : i < 56 then span_ok S127_z7_13 i (by omega) (by omega) else span_ok S127_z7_14 i (by omega) (by omega))))) else (if h1 : i < 88 then (if h2 : i < 72 then (if h3 : i < 64 then span_ok S127_z7_15 i (by omega) (by omega) else (if h4 : i < 68 then span_ok S127_z7_16 i (by omega) (by omega) else span_ok S127_z7_17 i (by omega) (by omega))) else (if h3 : i < 80 then (if h4 : i < 76 then span_ok S127_z7_18 i (by omega) (by omega) else span_ok S127_z7_19 i (by omega) (by omega)) else (if h4 : i < 84 then span_ok S127_z7_20 i (by omega) (by omega) else span_ok S127_z7_21 i (by omega) (by omega)))) else (if h2 : i < 104 then (if h3 : i < 96 then (if h4 : i < 92 then span_ok S127_z7_22 i (by omega) (by omega) else span_ok S127_z7_23 i (by omega) (by omega)) else (if h4 : i < 100 then span_ok S127_z7_24 i (by omega) (by omega) else span_ok S127_z7_25 i (by omega) (by omega))) else (if h3 : i < 112 then (if h4 : i < 108 then span_ok S127_z7_26 i (by omega) (by omega) else span_ok S127_z7_27 i (by omega) (by omega)) else (if h4 : i < 116 then span_ok S127_z7_28 i (by omega) (by omega) else span_ok S127_z7_29 i (by omega) (by omega))))))
theorem S127_z8_0 : span (S127_Z 8) 4 0 = true := by decide +kernel
theorem S127_z8_1 : span (S127_Z 8) 4 4 = true := by decide +kernel
theorem S127_z8_2 : span (S127_Z 8) 4 8 = true := by decide +kernel
theorem S127_z8_3 : span (S127_Z 8) 4 12 = true := by decide +kernel
theorem S127_z8_4 : span (S127_Z 8) 4 16 = true := by decide +kernel
theorem S127_z8_5 : span (S127_Z 8) 4 20 = true := by decide +kernel
theorem S127_z8_6 : span (S127_Z 8) 4 24 = true := by decide +kernel
theorem S127_z8_7 : span (S127_Z 8) 4 28 = true := by decide +kernel
theorem S127_z8_8 : span (S127_Z 8) 4 32 = true := by decide +kernel
theorem S127_z8_9 : span (S127_Z 8) 4 36 = true := by decide +kernel
theorem S127_z8_10 : span (S127_Z 8) 4 40 = true := by decide +kernel
theorem S127_z8_11 : span (S127_Z 8) 4 44 = true := by decide +kernel
theorem S127_z8_12 : span (S127_Z 8) 4 48 = true := by decide +kernel
theorem S127_z8_13 : span (S127_Z 8) 4 52 = true := by decide +kernel
theorem S127_z8_14 : span (S127_Z 8) 4 56 = true := by decide +kernel
theorem S127_z8_15 : span (S127_Z 8) 4 60 = true := by decide +kernel
theorem S127_z8_16 : span (S127_Z 8) 4 64 = true := by decide +kernel
theorem S127_z8_17 : span (S127_Z 8) 4 68 = true := by decide +kernel
theorem S127_z8_18 : span (S127_Z 8) 4 72 = true := by decide +kernel
theorem S127_z8_19 : span (S127_Z 8) 4 76 = true := by decide +kernel
theorem S127_z8_20 : span (S127_Z 8) 4 80 = true := by decide +kernel
theorem S127_z8_21 : span (S127_Z 8) 4 84 = true := by decide +kernel
theorem S127_z8_22 : span (S127_Z 8) 4 88 = true := by decide +kernel
theorem S127_z8_23 : span (S127_Z 8) 4 92 = true := by decide +kernel
theorem S127_z8_24 : span (S127_Z 8) 4 96 = true := by decide +kernel
theorem S127_z8_25 : span (S127_Z 8) 4 100 = true := by decide +kernel
theorem S127_z8_26 : span (S127_Z 8) 4 104 = true := by decide +kernel
theorem S127_z8_27 : span (S127_Z 8) 4 108 = true := by decide +kernel
theorem S127_z8_28 : span (S127_Z 8) 4 112 = true := by decide +kernel
theorem S127_z8_29 : span (S127_Z 8) 4 116 = true := by decide +kernel
theorem S127_z8_30 : span (S127_Z 8) 1 120 = true := by decide +kernel
theorem S127_z8 : ∀ i, 0 ≤ i → i < 121 → S127_Z 8 i = true := fun i _ hi =>
  (if h0 : i < 60 then (if h1 : i < 28 then (if h2 : i < 12 then (if h3 : i < 4 then span_ok S127_z8_0 i (by omega) (by omega) else (if h4 : i < 8 then span_ok S127_z8_1 i (by omega) (by omega) else span_ok S127_z8_2 i (by omega) (by omega))) else (if h3 : i < 20 then (if h4 : i < 16 then span_ok S127_z8_3 i (by omega) (by omega) else span_ok S127_z8_4 i (by omega) (by omega)) else (if h4 : i < 24 then span_ok S127_z8_5 i (by omega) (by omega) else span_ok S127_z8_6 i (by omega) (by omega)))) else (if h2 : i < 44 then (if h3 : i < 36 then (if h4 : i < 32 then span_ok S127_z8_7 i (by omega) (by omega) else span_ok S127_z8_8 i (by omega) (by omega)) else (if h4 : i < 40 then span_ok S127_z8_9 i (by omega) (by omega) else span_ok S127_z8_10 i (by omega) (by omega))) else (if h3 : i < 52 then (if h4 : i < 48 then span_ok S127_z8_11 i (by omega) (by omega) else span_ok S127_z8_12 i (by omega) (by omega)) else (if h4 : i < 56 then span_ok S127_z8_13 i (by omega) (by omega) else span_ok S127_z8_14 i (by omega) (by omega))))) else (if h1 : i < 92 then (if h2 : i < 76 then (if h3 : i < 68 then (if h4 : i < 64 then span_ok S127_z8_15 i (by omega) (by omega) else span_ok S127_z8_16 i (by omega) (by omega)) else (if h4 : i < 72 then span_ok S127_z8_17 i (by omega) (by omega) else span_ok S127_z8_18 i (by omega) (by omega))) else (if h3 : i < 84 then (if h4 : i < 80 then span_ok S127_z8_19 i (by omega) (by omega) else span_ok S127_z8_20 i (by omega) (by omega)) else (if h4 : i < 88 then span_ok S127_z8_21 i (by omega) (by omega) else span_ok S127_z8_22 i (by omega) (by omega)))) else (if h2 : i < 108 then (if h3 : i < 100 then (if h4 : i < 96 then span_ok S127_z8_23 i (by omega) (by omega) else span_ok S127_z8_24 i (by omega) (by omega)) else (if h4 : i < 104 then span_ok S127_z8_25 i (by omega) (by omega) else span_ok S127_z8_26 i (by omega) (by omega))) else (if h3 : i < 116 then (if h4 : i < 112 then span_ok S127_z8_27 i (by omega) (by omega) else span_ok S127_z8_28 i (by omega) (by omega)) else (if h4 : i < 120 then span_ok S127_z8_29 i (by omega) (by omega) else span_ok S127_z8_30 i (by omega) (by omega))))))
theorem S127_z9_0 : span (S127_Z 9) 4 0 = true := by decide +kernel
theorem S127_z9_1 : span (S127_Z 9) 4 4 = true := by decide +kernel
theorem S127_z9_2 : span (S127_Z 9) 4 8 = true := by decide +kernel
theorem S127_z9_3 : span (S127_Z 9) 4 12 = true := by decide +kernel
theorem S127_z9_4 : span (S127_Z 9) 2 16 = true := by decide +kernel
theorem S127_z9 : ∀ i, 0 ≤ i → i < 18 → S127_Z 9 i = true := fun i _ hi =>
  (if h0 : i < 8 then (if h1 : i < 4 then span_ok S127_z9_0 i (by omega) (by omega) else span_ok S127_z9_1 i (by omega) (by omega)) else (if h1 : i < 12 then span_ok S127_z9_2 i (by omega) (by omega) else (if h2 : i < 16 then span_ok S127_z9_3 i (by omega) (by omega) else span_ok S127_z9_4 i (by omega) (by omega))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S127_z10 : ∀ i, 0 ≤ i → i < 1 → S127_Z 10 i = true :=
  span_ok (by decide +kernel : span (S127_Z 10) 1 0 = true)
theorem S127_checked (s : Nat) (hs : s ≤ 10) : ∀ i < S127_NN s, S127_Z s i = true := by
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
  · exact fun i hi => S127_z10 i (Nat.zero_le i) hi
def S127_RootG (s : Nat) : Bool :=
  scr dom_127 S127_goalM s S127_pool6G S127_xsM || S127_cutHit s (S127_ori S127_xsM) || found S127_SS S127_NN S127_idx s (S127_ori S127_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S127_rootChecked : span S127_RootG 5 6 = true := by decide +kernel
theorem S127_proper_failG : ∀ zs ∈ S127_xsM.sublists, zs ≠ S127_xsM → unorientedCov S127_pairsG zs = false := by decide +kernel
theorem S127_noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_127 S127_goalM s S127_xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok S127_rootChecked s hmin (by omega)
  unfold S127_RootG at hr
  rw [scr_no S127_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S127_cutHit_sound hcut (S127_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S127_SD_eq (by decide +kernel) S127_ori_ok S127_cutHitH_sound S127_checked s hs _ hf.1 (Run.perm hf.2 (S127_ori_ok h))
theorem S127_noCircuit : Lower dom_127 roots_127 goalT 11 :=
  noCircuit_gen (cap := 10) (pairs := S127_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) S127_proper_failG S127_noRunFull
theorem low_127 : Lower dom_127 roots_127 goalT 11 := S127_noCircuit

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

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 fn t → 11 ≤ t :=
  lower_to_circuitN fn goalT 11 hTN (by unfold IsConst; decide +kernel) low_127

def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_110841__k11_aux

theorem PEqualNP.Outside.V_meta_110841__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282057693110685296705322872112939008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282057693110685296705322872112939008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_110841__k11_aux.upper, PEqualNP.Outside.V_meta_110841__k11_aux.lower⟩
