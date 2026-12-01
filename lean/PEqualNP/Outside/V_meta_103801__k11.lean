import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_103801__k11_aux

def tabT : ℕ := 0xffeaff00e0e00000 * 2 ^ 64 + 0xc000000000000000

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
theorem Sd15_15_noCircuit : Lower dom_d15_15 roots_d15_15 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd15_15_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd15_15_proper_failG Sd15_15_noRunFull
theorem low_d15_15 : Lower dom_d15_15 roots_d15_15 goalT 4 := Sd15_15_noCircuit

def dom_d7_7 : Nat := (9259542123273814144 * 18446744073709551616 + 9259542123273814144)
set_option maxRecDepth 100000 in
def roots_d7_7 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_7 : Lower dom_d7_7 roots_d7_7 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9223512776490647552 * 18446744073709551616 + 9223512776490647552), 55, 63)] (by decide +kernel) (by decide +kernel) low_d15_15

def dom_d11_11 : Nat := (9799982325021313024 * 18446744073709551616 + 9799982325021313024)
set_option maxRecDepth 100000 in
def roots_d11_11 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d11_11 : Lower dom_d11_11 roots_d11_11 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9223512776490647552 * 18446744073709551616 + 9223512776490647552), 59, 63)] (by decide +kernel) (by decide +kernel) low_d15_15

def dom_d39_39 : Nat := (9259542121117908992 * 18446744073709551616 + 9259542121117908992)
set_option maxRecDepth 100000 in
def roots_d39_39 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def isoMv_d39_39 : List (Nat × Nat) := [((280375465148160 * 18446744073709551616 + 280375465148160), 8), ((4278255360 * 18446744073709551616 + 4278255360), 24)]
theorem lowT_d39_39 : Lower dom_d15_15 roots_d15_15 (applyMoves isoMv_d39_39 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_15
theorem low_d39_39 : Lower dom_d39_39 roots_d39_39 goalT 4 :=
  lower_iso isoMv_d39_39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d39_39

def dom_d35_35 : Nat := (9838263503687778304 * 18446744073709551616 + 9838263503687778304)
set_option maxRecDepth 100000 in
def roots_d35_35 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d35_35 : Lower dom_d35_35 roots_d35_35 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9259542121117908992 * 18446744073709551616 + 9259542121117908992), 59, 63)] (by decide +kernel) (by decide +kernel) low_d39_39

def dom_d27_27 : Nat := (9799832791439900672 * 18446744073709551616 + 9799832791439900672)
set_option maxRecDepth 100000 in
def roots_d27_27 : List Nat := [xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d27_27 : List (Nat × Nat) := [((264913582878960 * 18446744073709551616 + 264913582878960), 12), ((67555025218437360 * 18446744073709551616 + 67555025218437360), 4)]
theorem lowT_d27_27 : Lower dom_d15_15 roots_d15_15 (applyMoves isoMv_d27_27 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_15
theorem low_d27_27 : Lower dom_d27_27 roots_d27_27 goalT 4 :=
  lower_iso isoMv_d27_27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d27_27

def dom_d19_19 : Nat := (9838113388281462784 * 18446744073709551616 + 9838113388281462784)
set_option maxRecDepth 100000 in
def roots_d19_19 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d19_19 : Lower dom_d19_19 roots_d19_19 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9799832791439900672 * 18446744073709551616 + 9799832791439900672), 55, 63)] (by decide +kernel) (by decide +kernel) low_d27_27

def dom_d67_67 : Nat := (9838263505978427528 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d67_67 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd67_67_pairsG : List (Nat × Nat) := [(71, 87), (75, 107), (79, 95), (79, 111), (83, 87), (83, 115), (91, 95), (91, 123), (99, 107), (99, 115), (103, 111), (103, 119)]
set_option maxRecDepth 100000 in
def Sd67_67_r1sG : List Nat := [71, 75, 79, 79, 83, 83, 91, 91, 99, 99, 103, 103]
set_option maxRecDepth 100000 in
def Sd67_67_r2sG : List Nat := [87, 107, 95, 111, 87, 115, 95, 123, 107, 115, 111, 119]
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

def dom_d3_3 : Nat := (9838263505978427528 * 18446744073709551616 + 9838263505978427528)
set_option maxRecDepth 100000 in
def roots_d3_3 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd3_3_pairsG : List (Nat × Nat) := [(23, 87), (31, 63), (31, 95), (43, 107), (47, 63), (47, 111), (51, 115), (55, 63), (55, 119), (59, 63), (59, 123), (71, 87), (75, 107), (79, 95), (79, 111), (83, 87), (83, 115), (91, 95), (91, 123), (99, 107), (99, 115), (103, 111), (103, 119)]
set_option maxRecDepth 100000 in
def Sd3_3_r1sG : List Nat := [23, 31, 31, 43, 47, 47, 51, 55, 55, 59, 59, 71, 75, 79, 79, 83, 83, 91, 91, 99, 99, 103, 103]
set_option maxRecDepth 100000 in
def Sd3_3_r2sG : List Nat := [87, 63, 95, 107, 63, 111, 115, 63, 119, 63, 123, 87, 107, 95, 111, 87, 115, 95, 123, 107, 115, 111, 119]
def Sd3_3_mpG : Nat := 2 ^ 23 - 1
set_option maxRecDepth 100000 in
def Sd3_3_pool6G : List Nat := []
def Sd3_3_xsM : List Nat := roots_d3_3.map (· &&& dom_d3_3)
def Sd3_3_goalM : Nat := goalT &&& dom_d3_3
def Sd3_3_NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def Sd3_3_dictT : Nat → List Nat
  | 0 => [9838263505978427528, (9259542123273814144 * 18446744073709551616 + 9259542123273814144), (9799982325021313024 * 18446744073709551616 + 9799982325021313024), (9838113388281462784 * 18446744073709551616 + 9838113388281462784), (9838263503687778304 * 18446744073709551616 + 9838263503687778304), (9838263505978427528 * 18446744073709551616 + 0)]
  | _ => []
def Sd3_3_wireAt (i : Nat) : Nat := (Sd3_3_dictT (i / 64)).getD (i % 64) 0
def Sd3_3_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4]]
  | _ => []
def Sd3_3_stT_L6 : Nat → List (List Nat)
  | 0 => [[1, 2, 3, 4, 5]]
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
  | 5 => 2
  | 6 => 2
  | _ => 1
def Sd3_3_btT_L5 : Nat → List Nat
  | 0 => [0, 0]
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
  | 0 => [(0, 0), (2, 0), (1, 0), (4, 0), (3, 0)]
  | _ => []
def Sd3_3_CM : Nat → Nat
  | 4 => 1
  | 5 => 10
  | _ => 1
def Sd3_3_cpT_L4 : Nat → List Nat
  | 0 => [91370831675392]
  | _ => []
def Sd3_3_cpT_L5 : Nat → List Nat
  | 0 => [5066758553603, 6023206862850, 4334795620352, 5258223091714, 13798443450372, 5652970471425, 9661139124224, 12891346698240, 2148839063553, 4847479160834, 7402174808065, 4459137794048, 14901890449408, 148476395520, 6744947425284, 9137083121664, 10413884440580, 14081553727488, 11811229925377]
  | _ => []
def Sd3_3_cpT : Nat → Nat → List Nat
  | 4 => Sd3_3_cpT_L4
  | 5 => Sd3_3_cpT_L5
  | _ => fun _ => []
def Sd3_3_cbT_L4 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd3_3_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 2, 4, 5, 8, 11, 13, 17, 18, 19]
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
  | 0 => checkCutEntry dom_d7_7 roots_d7_7 5 s ws hint
  | 1 => checkCutEntry dom_d11_11 roots_d11_11 5 s ws hint
  | 2 => checkCutEntry dom_d35_35 roots_d35_35 5 s ws hint
  | 3 => checkCutEntry dom_d19_19 roots_d19_19 5 s ws hint
  | 4 => checkCutEntry dom_d67_67 roots_d67_67 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d35_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d67_67 _ hc
  · contradiction
theorem Sd3_3_cutHit_sound {u ys} (h : Sd3_3_cutHit u ys = true) : ¬ RunD dom_d3_3 Sd3_3_goalM u ys := Sd3_3_cutHitH_sound h
def Sd3_3_symsG : List (List (Nat × Nat)) := [[((67555025218437360 * 18446744073709551616 + 67555025218437360), 4), ((4294901760 * 18446744073709551616 + 4294901760), 16)]]
theorem Sd3_3_symsG_ok : Sd3_3_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d3_3 == dom_d3_3) && (applyMoves ms Sd3_3_goalM == Sd3_3_goalM)) = true := by decide +kernel
def Sd3_3_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd3_3_xsG : List Nat := []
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd3_3_z5 : ∀ i, 0 ≤ i → i < 1 → Sd3_3_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd3_3_Z 5) 1 0 = true)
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

def dom_d5_5 : Nat := (11574427654092267680 * 18446744073709551616 + 11574427654092267680)
set_option maxRecDepth 100000 in
def roots_d5_5 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d5_5 : Lower dom_d5_5 roots_d5_5 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9259542123273814144 * 18446744073709551616 + 9259542123273814144), 61, 63)] (by decide +kernel) (by decide +kernel) low_d7_7

def dom_d13_13 : Nat := (11529390970613309440 * 18446744073709551616 + 11529390970613309440)
set_option maxRecDepth 100000 in
def roots_d13_13 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d13_13 : Lower dom_d13_13 roots_d13_13 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9223512776490647552 * 18446744073709551616 + 9223512776490647552), 61, 63)] (by decide +kernel) (by decide +kernel) low_d15_15

def dom_d37_37 : Nat := (11574427651397386240 * 18446744073709551616 + 11574427651397386240)
set_option maxRecDepth 100000 in
def roots_d37_37 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d37_37 : Lower dom_d37_37 roots_d37_37 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9259542121117908992 * 18446744073709551616 + 9259542121117908992), 61, 63)] (by decide +kernel) (by decide +kernel) low_d39_39

def dom_d17_17 : Nat := (12297641735351828480 * 18446744073709551616 + 12297641735351828480)
set_option maxRecDepth 100000 in
def roots_d17_17 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d17_17 : Lower dom_d17_17 roots_d17_17 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9838113388281462784 * 18446744073709551616 + 9838113388281462784), 61, 63)] (by decide +kernel) (by decide +kernel) low_d19_19

def dom_d67_65 : Nat := (2459565876494606882 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d67_65 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd67_65_pairsG : List (Nat × Nat) := [(69, 85), (73, 105), (77, 93), (77, 109), (81, 85), (81, 113), (89, 93), (89, 121), (97, 105), (97, 113), (101, 109), (101, 117)]
set_option maxRecDepth 100000 in
def Sd67_65_r1sG : List Nat := [69, 73, 77, 77, 81, 81, 89, 89, 97, 97, 101, 101]
set_option maxRecDepth 100000 in
def Sd67_65_r2sG : List Nat := [85, 105, 93, 109, 85, 113, 93, 121, 105, 113, 109, 117]
def Sd67_65_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd67_65_pool6G : List Nat := []
def Sd67_65_xsM : List Nat := roots_d67_65.map (· &&& dom_d67_65)
def Sd67_65_goalM : Nat := goalT &&& dom_d67_65
def Sd67_65_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd67_65_dictT : Nat → List Nat
  | 0 => [(2314885530818453536 * 18446744073709551616 + 0), (2449995581255328256 * 18446744073709551616 + 0), (2459528347070365696 * 18446744073709551616 + 0), (2459565875921944576 * 18446744073709551616 + 0)]
  | _ => []
def Sd67_65_wireAt (i : Nat) : Nat := (Sd67_65_dictT (i / 64)).getD (i % 64) 0
def Sd67_65_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd67_65_stT : Nat → Nat → List (List Nat)
  | 3 => Sd67_65_stT_L3
  | _ => fun _ => []
def Sd67_65_SS (s j : Nat) : List Nat := ((Sd67_65_stT s (j / 64)).getD (j % 64) []).map Sd67_65_wireAt
def Sd67_65_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd67_65_SS s j).map (fun w => (w, projBit Sd67_65_r1sG w, projBit Sd67_65_r2sG w))
theorem Sd67_65_SD_eq (s j : Nat) :
    Sd67_65_SD s j = (Sd67_65_SS s j).map (fun w => (w, projBit Sd67_65_r1sG w, projBit Sd67_65_r2sG w)) := rfl
def Sd67_65_htAt (s i : Nat) : Nat := hk 0 (Sd67_65_SS s i)
def Sd67_65_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd67_65_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd67_65_btT : Nat → Nat → List Nat
  | 3 => Sd67_65_btT_L3
  | _ => fun _ => []
def Sd67_65_btAt (s b : Nat) : Nat := (Sd67_65_btT s (b / 64)).getD (b % 64) 0
def Sd67_65_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd67_65_htAt s) (Sd67_65_NN s) h1 4 (Sd67_65_btAt s (h1 % Sd67_65_BM s))
def Sd67_65_idx (s : Nat) (zs : List Nat) : Nat := Sd67_65_idxH s (hk 0 zs)
def Sd67_65_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd67_65_CM : Nat → Nat
  | _ => 1
def Sd67_65_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd67_65_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd67_65_cbAt (s b : Nat) : Nat := (Sd67_65_cbT s (b / 64)).getD (b % 64) 0
def Sd67_65_cpAt (s i : Nat) : Nat := (Sd67_65_cpT s (i / 64)).getD (i % 64) 0
def Sd67_65_cvAt (k : Nat) : Nat :=
  let e := (Sd67_65_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd67_65_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd67_65_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd67_65_cpAt s) (fun k => Sd67_65_checkCutByIdx s ws (Sd67_65_cvAt k)) (h1 / Sd67_65_CM s) 12
    (Sd67_65_cbAt s (h1 % Sd67_65_CM s)) (Sd67_65_cbAt s (h1 % Sd67_65_CM s + 1))
def Sd67_65_cutHit (s : Nat) (ws : List Nat) : Bool := Sd67_65_cutHitH s (hk 0 ws) ws
theorem Sd67_65_cutHitH_sound {u ys} (h : Sd67_65_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d67_65 Sd67_65_goalM u ys := by
  unfold Sd67_65_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd67_65_checkCutByIdx u ys (Sd67_65_cvAt k) = true := hk1
  unfold Sd67_65_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd67_65_cutHit_sound {u ys} (h : Sd67_65_cutHit u ys = true) : ¬ RunD dom_d67_65 Sd67_65_goalM u ys := Sd67_65_cutHitH_sound h
def Sd67_65_symsG : List (List (Nat × Nat)) := [[((67555025218437360 * 18446744073709551616 + 67555025218437360), 4), ((4294901760 * 18446744073709551616 + 4294901760), 16)]]
theorem Sd67_65_symsG_ok : Sd67_65_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d67_65 == dom_d67_65) && (applyMoves ms Sd67_65_goalM == Sd67_65_goalM)) = true := by decide +kernel
def Sd67_65_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd67_65_xsG : List Nat := []
def Sd67_65_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd67_65_symsG cz (hk 0 cz)
def Sd67_65_oriC (zs : List Nat) : List Nat := capply dom_d67_65 Sd67_65_goalM (csel (ckeys Sd67_65_xsG Sd67_65_goalM zs) Sd67_65_netG) zs
def Sd67_65_ori (zs : List Nat) : List Nat := Sd67_65_oriP (Sd67_65_oriC zs)
theorem Sd67_65_ori_ok {u ys} (h : RunD dom_d67_65 Sd67_65_goalM u ys) : RunD dom_d67_65 Sd67_65_goalM u (Sd67_65_ori ys) :=
  pickMin_runD 0 (Sd67_65_oriC ys) (capply_runD (csel (ckeys Sd67_65_xsG Sd67_65_goalM ys) Sd67_65_netG) ys h) Sd67_65_symsG (Sd67_65_oriC ys) (hk 0 (Sd67_65_oriC ys)) Sd67_65_symsG_ok (capply_runD (csel (ckeys Sd67_65_xsG Sd67_65_goalM ys) Sd67_65_netG) ys h)
def Sd67_65_Z (s : Nat) := bar dom_d67_65 Sd67_65_goalM Sd67_65_pairsG Sd67_65_r1sG Sd67_65_r2sG Sd67_65_mpG Sd67_65_SD Sd67_65_SS Sd67_65_NN Sd67_65_htAt Sd67_65_idxH Sd67_65_ori 0 Sd67_65_pool6G Sd67_65_cutHitH s
theorem Sd67_65_z0 : ∀ i, 0 ≤ i → i < 0 → Sd67_65_Z 0 i = true := by omega
theorem Sd67_65_z1 : ∀ i, 0 ≤ i → i < 0 → Sd67_65_Z 1 i = true := by omega
theorem Sd67_65_z2 : ∀ i, 0 ≤ i → i < 0 → Sd67_65_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd67_65_z3 : ∀ i, 0 ≤ i → i < 1 → Sd67_65_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd67_65_Z 3) 1 0 = true)
theorem Sd67_65_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd67_65_NN s, Sd67_65_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd67_65_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd67_65_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd67_65_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd67_65_z3 i (Nat.zero_le i) hi
def Sd67_65_RootG (s : Nat) : Bool :=
  scr dom_d67_65 Sd67_65_goalM s Sd67_65_pool6G Sd67_65_xsM || Sd67_65_cutHit s (Sd67_65_ori Sd67_65_xsM) || found Sd67_65_SS Sd67_65_NN Sd67_65_idx s (Sd67_65_ori Sd67_65_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd67_65_rootChecked : span Sd67_65_RootG 1 3 = true := by decide +kernel
theorem Sd67_65_proper_failG : ∀ zs ∈ Sd67_65_xsM.sublists, zs ≠ Sd67_65_xsM → unorientedCov Sd67_65_pairsG zs = false := by decide +kernel
theorem Sd67_65_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d67_65 Sd67_65_goalM s Sd67_65_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd67_65_rootChecked s hmin (by omega)
  unfold Sd67_65_RootG at hr
  rw [scr_no Sd67_65_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd67_65_cutHit_sound hcut (Sd67_65_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd67_65_SD_eq (by decide +kernel) Sd67_65_ori_ok Sd67_65_cutHitH_sound Sd67_65_checked s hs _ hf.1 (Run.perm hf.2 (Sd67_65_ori_ok h))
theorem Sd67_65_noCircuit : Lower dom_d67_65 roots_d67_65 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd67_65_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd67_65_proper_failG Sd67_65_noRunFull
theorem low_d67_65 : Lower dom_d67_65 roots_d67_65 goalT 4 := Sd67_65_noCircuit

def dom_d3_1 : Nat := (2459565876494606882 * 18446744073709551616 + 2459565876494606882)
set_option maxRecDepth 100000 in
def roots_d3_1 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d3_1 : Lower dom_d3_1 roots_d3_1 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2459565876494606882 * 18446744073709551616 + 0), 21, 85)] (by decide +kernel) (by decide +kernel) low_d67_65

def dom_d25_25 : Nat := (12249790989299875840 * 18446744073709551616 + 12249790989299875840)
set_option maxRecDepth 100000 in
def roots_d25_25 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d25_25 : Lower dom_d25_25 roots_d25_25 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9799832791439900672 * 18446744073709551616 + 9799832791439900672), 61, 63)] (by decide +kernel) (by decide +kernel) low_d27_27

def dom_d1_1 : Nat := (12297829382473034410 * 18446744073709551616 + 12297829382473034410)
set_option maxRecDepth 100000 in
def roots_d1_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd1_1_pairsG : List (Nat × Nat) := [(21, 85), (23, 87), (29, 93), (31, 63), (31, 95), (41, 105), (43, 107), (45, 109), (47, 63), (47, 111), (49, 113), (51, 115), (53, 117), (55, 63), (55, 119), (57, 121), (59, 63), (59, 123), (61, 63), (61, 125), (69, 85), (71, 87), (73, 105), (75, 107), (77, 93), (77, 109), (79, 95), (79, 111), (81, 85), (81, 113), (83, 87), (83, 115), (89, 93), (89, 121), (91, 95), (91, 123), (97, 105), (97, 113), (99, 107), (99, 115), (101, 109), (101, 117), (103, 111), (103, 119)]
set_option maxRecDepth 100000 in
def Sd1_1_r1sG : List Nat := [21, 23, 29, 31, 31, 41, 43, 45, 47, 47, 49, 51, 53, 55, 55, 57, 59, 59, 61, 61, 69, 71, 73, 75, 77, 77, 79, 79, 81, 81, 83, 83, 89, 89, 91, 91, 97, 97, 99, 99, 101, 101, 103, 103]
set_option maxRecDepth 100000 in
def Sd1_1_r2sG : List Nat := [85, 87, 93, 63, 95, 105, 107, 109, 63, 111, 113, 115, 117, 63, 119, 121, 63, 123, 63, 125, 85, 87, 105, 107, 93, 109, 95, 111, 85, 113, 87, 115, 93, 121, 95, 123, 105, 113, 107, 115, 109, 117, 111, 119]
def Sd1_1_mpG : Nat := 2 ^ 44 - 1
set_option maxRecDepth 100000 in
def Sd1_1_pool6G : List Nat := []
def Sd1_1_xsM : List Nat := roots_d1_1.map (· &&& dom_d1_1)
def Sd1_1_goalM : Nat := goalT &&& dom_d1_1
def Sd1_1_NN : Nat → Nat
  | 3 => 5
  | 4 => 16
  | 5 => 26
  | 6 => 45
  | 7 => 11
  | 8 => 1
  | _ => 0
def Sd1_1_dictT : Nat → List Nat
  | 0 => [(11574427654092267680 * 18446744073709551616 + 11574427654092267680), (12249977903424471040 * 18446744073709551616 + 12249977903424471040), (12297641735351828480 * 18446744073709551616 + 9799832789158199296), (12297829379609722880 * 18446744073709551616 + 0), (11574427654092267680 * 18446744073709551616 + 9223512774343131136), (12297641735351828480 * 18446744073709551616 + 12297641735351828480), (9838263503687778304 * 18446744073709551616 + 9838263503687778304), (12249977906276641280 * 18446744073709551616 + 12249977906276641280), (12297641735351828480 * 18446744073709551616 + 0), (12297829382304563200 * 18446744073709551616 + 11574251045037015040), (9838263505978427528 * 18446744073709551616 + 9838263505978427528), (11574251045037015040 * 18446744073709551616 + 0), (12297829379609722880 * 18446744073709551616 + 9259400833873739776), (11574251045037015040 * 18446744073709551616 + 11574251045037015040), (12297829382473034410 * 18446744073709551616 + 0), (12297829379609722880 * 18446744073709551616 + 12297829379609722880), (12297829382473034410 * 18446744073709551616 + 9259400836029612032), (12297641732488560640 * 18446744073709551616 + 0), (12297641735351828480 * 18446744073709551616 + 12249790986447749120), (12297829379609722880 * 18446744073709551616 + 11574251042342174720), (12297641732488560640 * 18446744073709551616 + 12297641732488560640), (12297828652328550400 * 18446744073709551616 + 12249977903424471040), (11574427654092267680 * 18446744073709551616 + 11529390967928913920), (12249977903424471040 * 18446744073709551616 + 0), (12297829382473034410 * 18446744073709551616 + 9799982322739576832), (9838113385990848512 * 18446744073709551616 + 9838113385990848512), (9838113388281462784 * 18446744073709551616 + 9838113388281462784), (12249977906276641280 * 18446744073709551616 + 9223372039002259456), (9799982322739576832 * 18446744073709551616 + 9799982322739576832), (9838263505978427528 * 18446744073709551616 + 9259400836029612032), (9799982325021313024 * 18446744073709551616 + 9799982325021313024), (9259542123273814144 * 18446744073709551616 + 9259542123273814144), (9799832789158199296 * 18446744073709551616 + 9799832789158199296), (12297829382473034410 * 18446744073709551616 + 12249977903424471040), (2694881440 * 18446744073709551616 + 11574427654092267680), 9838263505978427528, (9259400836029612032 * 18446744073709551616 + 9259400836029612032), (12297829382473034410 * 18446744073709551616 + 11574251045037015040), (2863311530 * 18446744073709551616 + 2863311530), 12297829382473034410, (12249977906276641280 * 18446744073709551616 + 0), (723401728380766730 * 18446744073709551616 + 12297829382473034410), (187647121205930 * 18446744073709551616 + 12297829382473034410), (723578337436019370 * 18446744073709551616 + 723578337436019370), (723401728380766730 * 18446744073709551616 + 723401728380766730), (47851476196393130 * 18446744073709551616 + 47851476196393130), (187649984473770 * 18446744073709551616 + 187649984473770), (11574251042342174720 * 18446744073709551616 + 11574251042342174720), (187647121205930 * 18446744073709551616 + 187647121205930), (47851479048563370 * 18446744073709551616 + 47851479048563370), (11574427654092267680 * 18446744073709551616 + 0)]
  | _ => []
def Sd1_1_wireAt (i : Nat) : Nat := (Sd1_1_dictT (i / 64)).getD (i % 64) 0
def Sd1_1_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3], [4, 1, 5, 3], [6, 7, 8, 9], [10, 1, 8, 9], [11, 7, 5, 12]]
  | _ => []
def Sd1_1_stT_L4 : Nat → List (List Nat)
  | 0 => [[13, 7, 5, 12, 14], [10, 1, 5, 9, 14], [13, 7, 8, 15, 16], [10, 13, 1, 17, 14], [10, 0, 1, 18, 3], [10, 11, 7, 5, 19], [10, 0, 20, 21, 14], [10, 22, 1, 5, 3], [0, 23, 5, 15, 24], [25, 13, 1, 20, 14], [26, 0, 1, 8, 3], [10, 13, 1, 8, 3], [13, 27, 5, 15, 14], [28, 13, 1, 20, 14], [10, 7, 8, 15, 9], [26, 0, 21, 15, 14]]
  | _ => []
def Sd1_1_stT_L5 : Nat → List (List Nat)
  | 0 => [[10, 22, 1, 5, 15, 14], [10, 0, 7, 20, 8, 3], [29, 13, 7, 5, 15, 14], [10, 13, 7, 8, 3, 15], [10, 13, 7, 20, 3, 14], [28, 0, 1, 20, 5, 14], [30, 0, 23, 5, 15, 14], [31, 13, 7, 8, 15, 14], [28, 13, 1, 5, 15, 14], [10, 0, 1, 18, 15, 14], [28, 0, 1, 5, 3, 14], [32, 0, 1, 5, 15, 14], [10, 0, 23, 5, 15, 33], [26, 0, 1, 8, 15, 14], [10, 13, 1, 20, 14], [10, 0, 5, 21, 15, 14], [6, 13, 7, 8, 15, 14], [34, 10, 7, 5, 15, 14], [25, 0, 1, 20, 5, 14], [26, 0, 7, 8, 3, 15], [35, 13, 7, 5, 15, 14], [36, 11, 7, 5, 15, 14], [10, 13, 7, 8, 15, 37], [10, 13, 1, 8, 15, 14], [0, 1, 5, 15, 14, 24], [10, 13, 7, 17, 15, 14]]
  | _ => []
def Sd1_1_stT_L6 : Nat → List (List Nat)
  | 0 => [[38, 30, 0, 7, 5, 14], [10, 0, 23, 1, 5, 15, 14], [39, 10, 13, 7, 5, 15], [10, 13, 7, 5, 3, 15, 14], [10, 0, 1, 40, 5, 15, 14], [41, 10, 0, 7, 5, 15, 14], [25, 0, 7, 20, 5, 15, 14], [28, 0, 7, 5, 15, 14], [42, 10, 0, 7, 5, 15, 14], [10, 0, 7, 20, 5, 3, 14], [43, 10, 13, 7, 5, 15, 14], [10, 13, 7, 20, 15, 14], [6, 0, 7, 5, 3, 14], [10, 11, 0, 7, 5, 15, 14], [36, 13, 0, 7, 5, 15, 14], [30, 0, 1, 5, 15, 14], [39, 44, 10, 7, 5, 15], [10, 13, 0, 7, 8, 15, 14], [6, 0, 40, 7, 5, 15, 14], [10, 0, 7, 17, 5, 15, 14], [10, 13, 7, 5, 15, 14, 37], [10, 13, 1, 5, 15, 14], [35, 0, 7, 5, 15, 14], [38, 26, 0, 7, 5, 14], [45, 6, 0, 5, 15, 14], [46, 10, 0, 7, 5, 15, 14], [10, 47, 13, 7, 5, 15, 14], [39, 6, 0, 7, 5, 15], [10, 0, 7, 8, 5, 3, 15], [39, 31, 0, 7, 5, 15], [43, 10, 0, 7, 5, 15, 14], [35, 39, 0, 7, 5, 15], [25, 0, 7, 5, 15, 14], [30, 0, 40, 5, 15, 14], [38, 48, 10, 0, 7, 14], [6, 0, 7, 8, 5, 15, 14], [38, 45, 10, 0, 5, 14], [10, 0, 1, 5, 3, 14], [30, 0, 7, 5, 3, 15, 14], [38, 10, 13, 7, 5, 14], [39, 10, 0, 1, 5, 15, 14], [28, 0, 1, 5, 15, 14], [26, 0, 1, 5, 15, 14], [39, 48, 10, 0, 7, 15], [49, 10, 0, 5, 15, 14]]
  | _ => []
def Sd1_1_stT_L7 : Nat → List (List Nat)
  | 0 => [[10, 13, 7, 5, 15, 14], [31, 0, 7, 5, 15, 14], [45, 10, 0, 5, 15, 14], [10, 50, 0, 7, 5, 15, 14], [10, 13, 0, 7, 5, 15, 14], [39, 10, 0, 7, 5, 15], [10, 0, 7, 5, 3, 15, 14], [39, 10, 0, 7, 5, 15, 14], [10, 0, 7, 20, 5, 15, 14], [6, 0, 7, 5, 15, 14], [38, 10, 0, 7, 5, 14]]
  | _ => []
def Sd1_1_stT_L8 : Nat → List (List Nat)
  | 0 => [[10, 0, 7, 5, 15, 14]]
  | _ => []
def Sd1_1_stT : Nat → Nat → List (List Nat)
  | 3 => Sd1_1_stT_L3
  | 4 => Sd1_1_stT_L4
  | 5 => Sd1_1_stT_L5
  | 6 => Sd1_1_stT_L6
  | 7 => Sd1_1_stT_L7
  | 8 => Sd1_1_stT_L8
  | _ => fun _ => []
def Sd1_1_SS (s j : Nat) : List Nat := ((Sd1_1_stT s (j / 64)).getD (j % 64) []).map Sd1_1_wireAt
def Sd1_1_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd1_1_SS s j).map (fun w => (w, projBit Sd1_1_r1sG w, projBit Sd1_1_r2sG w))
theorem Sd1_1_SD_eq (s j : Nat) :
    Sd1_1_SD s j = (Sd1_1_SS s j).map (fun w => (w, projBit Sd1_1_r1sG w, projBit Sd1_1_r2sG w)) := rfl
def Sd1_1_htAt (s i : Nat) : Nat := hk 0 (Sd1_1_SS s i)
def Sd1_1_BM : Nat → Nat
  | 3 => 8
  | 4 => 25
  | 5 => 40
  | 6 => 68
  | 7 => 17
  | 8 => 2
  | _ => 1
def Sd1_1_btT_L3 : Nat → List Nat
  | 0 => [0, 1, 1, 2, 3, 3, 3, 3]
  | _ => []
def Sd1_1_btT_L4 : Nat → List Nat
  | 0 => [0, 0, 1, 1, 2, 2, 3, 4, 5, 5, 5, 5, 6, 7, 8, 8, 9, 10, 10, 10, 11, 12, 13, 14, 15]
  | _ => []
def Sd1_1_btT_L5 : Nat → List Nat
  | 0 => [0, 2, 2, 4, 4, 4, 4, 5, 7, 8, 10, 12, 12, 12, 12, 12, 13, 14, 14, 15, 16, 17, 17, 17, 17, 17, 19, 21, 21, 22, 22, 23, 23, 24, 25, 25, 25, 25, 25, 26]
  | _ => []
def Sd1_1_btT_L6 : Nat → List Nat
  | 0 => [0, 1, 1, 3, 3, 4, 4, 6, 6, 6, 6, 6, 7, 9, 9, 11, 11, 12, 15, 15, 15, 15, 15, 15, 15, 15, 15, 16, 17, 17, 18, 20, 20, 21, 21, 21, 21, 22, 23, 24, 24, 24, 24, 24, 25, 26, 26, 27, 27, 27, 28, 29, 29, 29, 31, 31, 32, 32, 32, 33, 35, 36, 38, 40]
  | 1 => [41, 43, 43, 43]
  | _ => []
def Sd1_1_btT_L7 : Nat → List Nat
  | 0 => [0, 0, 3, 3, 4, 4, 4, 4, 6, 6, 7, 7, 9, 9, 9, 10, 11]
  | _ => []
def Sd1_1_btT_L8 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd1_1_btT : Nat → Nat → List Nat
  | 3 => Sd1_1_btT_L3
  | 4 => Sd1_1_btT_L4
  | 5 => Sd1_1_btT_L5
  | 6 => Sd1_1_btT_L6
  | 7 => Sd1_1_btT_L7
  | 8 => Sd1_1_btT_L8
  | _ => fun _ => []
def Sd1_1_btAt (s b : Nat) : Nat := (Sd1_1_btT s (b / 64)).getD (b % 64) 0
def Sd1_1_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd1_1_htAt s) (Sd1_1_NN s) h1 4 (Sd1_1_btAt s (h1 % Sd1_1_BM s))
def Sd1_1_idx (s : Nat) (zs : List Nat) : Nat := Sd1_1_idxH s (hk 0 zs)
def Sd1_1_hdT : Nat → List (Nat × Nat)
  | 0 => [(524546, 0), (2, 0), (822608385, 0), (524544, 0), (10, 0), (524547, 0), (1342996996, 0), (524545, 0), (859816067840, 0), (803073, 0), (4, 0), (524555, 0), (8, 0), (9, 0), (0, 0), (1342980609, 0), (3, 0), (1162625536, 0), (5, 0), (819460, 0), (1107821056, 0), (6, 0), (524551, 0), (262403, 0), (1, 0), (262402, 0), (7, 0), (822346241, 0), (803072, 0), (1097984, 0), (822608384, 0), (839385600, 0), (524548, 0), (1048832, 0), (11, 0), (1124876800, 0), (262404, 0), (73984, 0), (1065216, 0), (8448, 0), (57600, 0), (262401, 0), (786692, 0), (786689, 0), (1081600, 0), (41216, 0), (819456, 0), (24832, 0)]
  | _ => []
def Sd1_1_CM : Nat → Nat
  | 3 => 2
  | 4 => 12
  | 5 => 58
  | 6 => 99
  | 7 => 11
  | _ => 1
def Sd1_1_cpT_L3 : Nat → List Nat
  | 0 => [11528867741696, 102152112963585]
  | _ => []
def Sd1_1_cpT_L4 : Nat → List Nat
  | 0 => [3498612883457, 5755352645638, 1714950897667, 7975073546249, 11738571866118, 12143620522000, 16099384426505, 16535917297680, 3913044983809, 8658506809354, 811534188546, 7693573160968, 11620404363279, 12289635713041, 9547980406795, 10543175368716, 10877924999181, 1929483059204, 3832295456773, 6456866963463, 11476061126670, 13190004932626, 14582169010182]
  | _ => []
def Sd1_1_cpT_L5 : Nat → List Nat
  | 0 => [893518872588, 1085914087436, 1189442420746, 611515760665, 1077374615565, 1621526577166, 2462498881548, 745009446916, 2118819512341, 1569043906576, 2859388108824, 27880128532, 503339745296, 714734436357, 1193549299726, 1941442002960, 1480000667667, 187477524483, 457153183768, 2215570440204, 3649367506960, 467412189198, 1693271392272, 302459387904, 304055713804, 1044588003344, 1555715588117, 595037061127, 1164021006337, 2831242625058, 146688966672, 2539469144090, 163996172291, 980261076993, 3292205940748, 119695802384, 1018859159564, 2000089841685, 2502003851274, 838145474586, 1717827534876, 2501668175877, 3127327129609, 520961064967, 1944831197215, 2921650782222, 2955689066505, 3030808002579, 4632984748044, 1416952938497, 1417494659088, 2017904623648, 768811270160, 2863976611841, 914928435201, 198652592146, 398760345623, 1807863578636, 412437118990, 685519601690, 78194016261, 2774499065866, 337750851587, 2386075254784]
  | 1 => [1773122748416, 2313666232355, 2337718861840, 481512325136, 1312951566360, 2328555945985, 611066511361, 1689035472912, 1168455106587, 2430720671770, 2598304808979, 3386606092302, 713231237146, 1413388566531, 2383605661732, 4029022227, 629757378574, 3672069963813, 286277107728, 1819916959774, 3916393283598, 909071417360, 1269907521564, 1462343893018, 3608406130704, 770920742921, 1019794554894, 1210615791630, 752260808708, 811557388300, 1306705985548, 2074482573328, 1297925079069, 2138020380706, 3245143687174, 2060562399265, 2208856080385, 1653128298510, 1709036404752, 2579414384654, 3212567248903, 3326501847061, 1406935433239, 317808115734, 812956712971, 1823338659852, 1378476228622, 50562203669, 641703804929, 1417852223504]
  | _ => []
def Sd1_1_cpT_L6 : Nat → List Nat
  | 0 => [618432364547, 705025081360, 527444082728, 1987948904474, 124659040280, 1622165618716, 135788036124, 301579829249, 419194142729, 775725580333, 880072720396, 944312025098, 1077982134296, 1370106429483, 1638787317776, 1104387440664, 1214042472449, 52458291201, 976673964065, 1562322993181, 2037452832784, 159468224513, 863096274988, 763798945810, 292973445145, 294564790288, 756368015381, 996000923649, 1530594263049, 326772391952, 452886855692, 1058664218625, 1166939652097, 1219910631468, 302182760490, 2383097495576, 311999528988, 355825549356, 1983622610947, 675483090960, 1839909568513, 2342972882990, 270210301976, 5964890121, 302417903659, 286210261008, 127364235290, 1223089389591, 1249938702360, 1474175500312, 809563783169, 1831102185493, 1810659082252, 2416436445210, 1016063131676, 2138090569729, 50080186378, 186311508005, 518535970832, 1103216050204, 2528648757272, 368404791297, 428088754188, 823933599745]
  | 1 => [1741389824012, 2017974026256, 149398159376, 1985460830232, 8995733505, 113571594266, 1568661569560, 1896010809345, 38467403814, 355643228186, 597455405070, 390728646670, 1485136461834, 2580861616133, 556798115858, 720793305102, 1006696071201, 1750143139849, 793441927168, 745624436752, 769963393037, 781136101377, 2073687293968, 229268717584, 1887974588419, 2658602123301, 214901456937, 308021821459, 209202184202, 2685604003852, 26067206160, 945453596697, 320602308624, 500244742170, 1610824744986, 987292958725, 1176227938332, 1192065761281, 1520636854284, 1208435539996, 1673986310147, 682454614025, 1902047789072, 433015947288, 666246971408, 358334726145, 543953256469, 1662183014409, 374819979288, 1572673683463, 407027580944, 1105450827815, 97711489033, 171618467856, 830504697866, 2639937994780, 203826069520, 1959079706665, 1525263499288, 927879331850, 1079151886354, 1329422663694, 1666117730318, 1994411016229]
  | 2 => [611212132366, 266779688988, 516958388256, 620848349202, 560729489409, 1138972295215, 634116046864, 915937099800, 292780703760, 675498688536, 1705970106384, 41292726311, 324988305424, 473670352903, 153005588506, 1242128842773, 2235270299649, 1009795203075, 788374487054, 1121177632793, 891391180841, 875183538177, 1394633932826, 268736200714, 1127481737240, 2427143389200, 62831984650, 332587335701, 1073430593552, 177754800168, 441259720743, 1809682006017, 101583487009, 402187419672, 298048552976, 306648055849, 545420410883, 293454479372, 330256154640, 1653552185358, 112375824387, 1851521368080, 1439916621869, 241445109778, 674461974541, 2336947765264, 385710227463, 2339284647937, 630176612353, 2249163407367, 787064291344, 2232955764746, 2615392534544, 700819570716, 208383246372, 472020746281, 1263805595658, 240590848042, 1000730722323, 1664420282375, 1101248135205, 867571204142, 1121232355353, 1014152757264]
  | 3 => [1031106920471, 1126079528976, 187531460645, 1570510471190]
  | _ => []
def Sd1_1_cpT_L7 : Nat → List Nat
  | 0 => [5377098842126, 371634929688, 4746996744208, 2300227026958, 714323525646, 10078282907662, 19866122977296, 9421175783438, 927445221377, 1893248729102, 2264427790346, 22364995190798, 13600548847630, 21071577808897, 737243168769, 14451878592536, 19578268680206, 6575810281488, 21504163119118, 25134549499928]
  | _ => []
def Sd1_1_cpT : Nat → Nat → List Nat
  | 3 => Sd1_1_cpT_L3
  | 4 => Sd1_1_cpT_L4
  | 5 => Sd1_1_cpT_L5
  | 6 => Sd1_1_cpT_L6
  | 7 => Sd1_1_cpT_L7
  | _ => fun _ => []
def Sd1_1_cbT_L3 : Nat → List Nat
  | 0 => [0, 2, 2]
  | _ => []
def Sd1_1_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 2, 8, 10, 14, 15, 16, 17, 18, 18, 20, 23]
  | _ => []
def Sd1_1_cbT_L5 : Nat → List Nat
  | 0 => [0, 1, 3, 6, 7, 9, 11, 11, 16, 17, 20, 21, 23, 24, 26, 27, 28, 30, 32, 33, 35, 39, 40, 43, 43, 46, 49, 49, 51, 52, 54, 54, 55, 58, 60, 62, 62, 64, 67, 70, 72, 76, 78, 79, 82, 85, 86, 89, 92, 95, 96, 96, 99, 101, 106, 107, 110, 111, 114]
  | _ => []
def Sd1_1_cbT_L6 : Nat → List Nat
  | 0 => [0, 2, 4, 6, 6, 15, 17, 21, 23, 23, 24, 29, 33, 34, 36, 39, 42, 42, 43, 45, 46, 50, 50, 51, 51, 52, 54, 56, 56, 61, 66, 68, 69, 72, 75, 78, 79, 82, 83, 87, 90, 92, 94, 96, 96, 97, 98, 99, 100, 103, 105, 107, 109, 110, 112, 114, 116, 116, 120, 122, 123, 128, 129, 132]
  | 1 => [132, 134, 136, 139, 141, 142, 145, 146, 148, 149, 151, 154, 157, 160, 160, 162, 165, 168, 170, 171, 172, 174, 176, 178, 180, 181, 182, 185, 186, 186, 188, 189, 191, 191, 194, 196]
  | _ => []
def Sd1_1_cbT_L7 : Nat → List Nat
  | 0 => [0, 1, 3, 4, 7, 7, 8, 12, 14, 17, 19, 20]
  | _ => []
def Sd1_1_cbT : Nat → Nat → List Nat
  | 3 => Sd1_1_cbT_L3
  | 4 => Sd1_1_cbT_L4
  | 5 => Sd1_1_cbT_L5
  | 6 => Sd1_1_cbT_L6
  | 7 => Sd1_1_cbT_L7
  | _ => fun _ => []
def Sd1_1_cbAt (s b : Nat) : Nat := (Sd1_1_cbT s (b / 64)).getD (b % 64) 0
def Sd1_1_cpAt (s i : Nat) : Nat := (Sd1_1_cpT s (i / 64)).getD (i % 64) 0
def Sd1_1_cvAt (k : Nat) : Nat :=
  let e := (Sd1_1_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd1_1_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d3_3 roots_d3_3 7 s ws hint
  | 1 => checkCutEntry dom_d5_5 roots_d5_5 6 s ws hint
  | 2 => checkCutEntry dom_d13_13 roots_d13_13 5 s ws hint
  | 3 => checkCutEntry dom_d37_37 roots_d37_37 5 s ws hint
  | 4 => checkCutEntry dom_d17_17 roots_d17_17 6 s ws hint
  | 5 => checkCutEntry dom_d7_7 roots_d7_7 5 s ws hint
  | 6 => checkCutEntry dom_d3_1 roots_d3_1 5 s ws hint
  | 7 => checkCutEntry dom_d25_25 roots_d25_25 5 s ws hint
  | 8 => checkCutEntry dom_d67_65 roots_d67_65 4 s ws hint
  | 9 => checkCutEntry dom_d19_19 roots_d19_19 5 s ws hint
  | 10 => checkCutEntry dom_d11_11 roots_d11_11 5 s ws hint
  | 11 => checkCutEntry dom_d35_35 roots_d35_35 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d3_3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_5 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d13_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d37_37 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d17_17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d3_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d25_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d67_65 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d35_35 _ hc
  · contradiction
theorem Sd1_1_cutHit_sound {u ys} (h : Sd1_1_cutHit u ys = true) : ¬ RunD dom_d1_1 Sd1_1_goalM u ys := Sd1_1_cutHitH_sound h
def Sd1_1_symsG : List (List (Nat × Nat)) := [[((67555025218437360 * 18446744073709551616 + 67555025218437360), 4), ((4294901760 * 18446744073709551616 + 4294901760), 16)]]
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
theorem Sd1_1_z3_0 : span (Sd1_1_Z 3) 4 0 = true := by decide +kernel
theorem Sd1_1_z3_1 : span (Sd1_1_Z 3) 1 4 = true := by decide +kernel
theorem Sd1_1_z3 : ∀ i, 0 ≤ i → i < 5 → Sd1_1_Z 3 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd1_1_z3_0 i (by omega) (by omega) else span_ok Sd1_1_z3_1 i (by omega) (by omega))
theorem Sd1_1_z4_0 : span (Sd1_1_Z 4) 4 0 = true := by decide +kernel
theorem Sd1_1_z4_1 : span (Sd1_1_Z 4) 4 4 = true := by decide +kernel
theorem Sd1_1_z4_2 : span (Sd1_1_Z 4) 4 8 = true := by decide +kernel
theorem Sd1_1_z4_3 : span (Sd1_1_Z 4) 4 12 = true := by decide +kernel
theorem Sd1_1_z4 : ∀ i, 0 ≤ i → i < 16 → Sd1_1_Z 4 i = true := fun i _ hi =>
  (if h0 : i < 8 then (if h1 : i < 4 then span_ok Sd1_1_z4_0 i (by omega) (by omega) else span_ok Sd1_1_z4_1 i (by omega) (by omega)) else (if h1 : i < 12 then span_ok Sd1_1_z4_2 i (by omega) (by omega) else span_ok Sd1_1_z4_3 i (by omega) (by omega)))
theorem Sd1_1_z5_0 : span (Sd1_1_Z 5) 4 0 = true := by decide +kernel
theorem Sd1_1_z5_1 : span (Sd1_1_Z 5) 4 4 = true := by decide +kernel
theorem Sd1_1_z5_2 : span (Sd1_1_Z 5) 4 8 = true := by decide +kernel
theorem Sd1_1_z5_3 : span (Sd1_1_Z 5) 4 12 = true := by decide +kernel
theorem Sd1_1_z5_4 : span (Sd1_1_Z 5) 4 16 = true := by decide +kernel
theorem Sd1_1_z5_5 : span (Sd1_1_Z 5) 4 20 = true := by decide +kernel
theorem Sd1_1_z5_6 : span (Sd1_1_Z 5) 2 24 = true := by decide +kernel
theorem Sd1_1_z5 : ∀ i, 0 ≤ i → i < 26 → Sd1_1_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 12 then (if h1 : i < 4 then span_ok Sd1_1_z5_0 i (by omega) (by omega) else (if h2 : i < 8 then span_ok Sd1_1_z5_1 i (by omega) (by omega) else span_ok Sd1_1_z5_2 i (by omega) (by omega))) else (if h1 : i < 20 then (if h2 : i < 16 then span_ok Sd1_1_z5_3 i (by omega) (by omega) else span_ok Sd1_1_z5_4 i (by omega) (by omega)) else (if h2 : i < 24 then span_ok Sd1_1_z5_5 i (by omega) (by omega) else span_ok Sd1_1_z5_6 i (by omega) (by omega))))
theorem Sd1_1_z6_0 : span (Sd1_1_Z 6) 4 0 = true := by decide +kernel
theorem Sd1_1_z6_1 : span (Sd1_1_Z 6) 4 4 = true := by decide +kernel
theorem Sd1_1_z6_2 : span (Sd1_1_Z 6) 4 8 = true := by decide +kernel
theorem Sd1_1_z6_3 : span (Sd1_1_Z 6) 4 12 = true := by decide +kernel
theorem Sd1_1_z6_4 : span (Sd1_1_Z 6) 4 16 = true := by decide +kernel
theorem Sd1_1_z6_5 : span (Sd1_1_Z 6) 4 20 = true := by decide +kernel
theorem Sd1_1_z6_6 : span (Sd1_1_Z 6) 4 24 = true := by decide +kernel
theorem Sd1_1_z6_7 : span (Sd1_1_Z 6) 4 28 = true := by decide +kernel
theorem Sd1_1_z6_8 : span (Sd1_1_Z 6) 4 32 = true := by decide +kernel
theorem Sd1_1_z6_9 : span (Sd1_1_Z 6) 4 36 = true := by decide +kernel
theorem Sd1_1_z6_10 : span (Sd1_1_Z 6) 4 40 = true := by decide +kernel
theorem Sd1_1_z6_11 : span (Sd1_1_Z 6) 1 44 = true := by decide +kernel
theorem Sd1_1_z6 : ∀ i, 0 ≤ i → i < 45 → Sd1_1_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 24 then (if h1 : i < 12 then (if h2 : i < 4 then span_ok Sd1_1_z6_0 i (by omega) (by omega) else (if h3 : i < 8 then span_ok Sd1_1_z6_1 i (by omega) (by omega) else span_ok Sd1_1_z6_2 i (by omega) (by omega))) else (if h2 : i < 16 then span_ok Sd1_1_z6_3 i (by omega) (by omega) else (if h3 : i < 20 then span_ok Sd1_1_z6_4 i (by omega) (by omega) else span_ok Sd1_1_z6_5 i (by omega) (by omega)))) else (if h1 : i < 36 then (if h2 : i < 28 then span_ok Sd1_1_z6_6 i (by omega) (by omega) else (if h3 : i < 32 then span_ok Sd1_1_z6_7 i (by omega) (by omega) else span_ok Sd1_1_z6_8 i (by omega) (by omega))) else (if h2 : i < 40 then span_ok Sd1_1_z6_9 i (by omega) (by omega) else (if h3 : i < 44 then span_ok Sd1_1_z6_10 i (by omega) (by omega) else span_ok Sd1_1_z6_11 i (by omega) (by omega)))))
theorem Sd1_1_z7_0 : span (Sd1_1_Z 7) 4 0 = true := by decide +kernel
theorem Sd1_1_z7_1 : span (Sd1_1_Z 7) 4 4 = true := by decide +kernel
theorem Sd1_1_z7_2 : span (Sd1_1_Z 7) 3 8 = true := by decide +kernel
theorem Sd1_1_z7 : ∀ i, 0 ≤ i → i < 11 → Sd1_1_Z 7 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd1_1_z7_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok Sd1_1_z7_1 i (by omega) (by omega) else span_ok Sd1_1_z7_2 i (by omega) (by omega)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd1_1_z8 : ∀ i, 0 ≤ i → i < 1 → Sd1_1_Z 8 i = true :=
  span_ok (by decide +kernel : span (Sd1_1_Z 8) 1 0 = true)
theorem Sd1_1_checked (s : Nat) (hs : s ≤ 8) : ∀ i < Sd1_1_NN s, Sd1_1_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd1_1_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_1_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_1_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_1_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_1_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_1_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_1_z6 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_1_z7 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_1_z8 i (Nat.zero_le i) hi
def Sd1_1_RootG (s : Nat) : Bool :=
  scr dom_d1_1 Sd1_1_goalM s Sd1_1_pool6G Sd1_1_xsM || Sd1_1_cutHit s (Sd1_1_ori Sd1_1_xsM) || found Sd1_1_SS Sd1_1_NN Sd1_1_idx s (Sd1_1_ori Sd1_1_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd1_1_rootChecked : span Sd1_1_RootG 4 5 = true := by decide +kernel
theorem Sd1_1_proper_failG : ∀ zs ∈ Sd1_1_xsM.sublists, zs ≠ Sd1_1_xsM → unorientedCov Sd1_1_pairsG zs = false := by decide +kernel
theorem Sd1_1_noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_d1_1 Sd1_1_goalM s Sd1_1_xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok Sd1_1_rootChecked s hmin (by omega)
  unfold Sd1_1_RootG at hr
  rw [scr_no Sd1_1_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd1_1_cutHit_sound hcut (Sd1_1_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd1_1_SD_eq (by decide +kernel) Sd1_1_ori_ok Sd1_1_cutHitH_sound Sd1_1_checked s hs _ hf.1 (Run.perm hf.2 (Sd1_1_ori_ok h))
theorem Sd1_1_noCircuit : Lower dom_d1_1 roots_d1_1 goalT 9 :=
  noCircuit_gen (cap := 8) (pairs := Sd1_1_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd1_1_proper_failG Sd1_1_noRunFull
theorem low_d1_1 : Lower dom_d1_1 roots_d1_1 goalT 9 := Sd1_1_noCircuit

def dom_d27_26 : Nat := (4899916395719950336 * 18446744073709551616 + 4899916395719950336)
set_option maxRecDepth 100000 in
def roots_d27_26 : List Nat := [xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd27_26_pairsG : List (Nat × Nat) := [(30, 62), (30, 94), (58, 62), (58, 122), (90, 94), (90, 122)]
set_option maxRecDepth 100000 in
def Sd27_26_r1sG : List Nat := [30, 30, 58, 58, 90, 90]
set_option maxRecDepth 100000 in
def Sd27_26_r2sG : List Nat := [62, 94, 62, 122, 94, 122]
def Sd27_26_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd27_26_pool6G : List Nat := []
def Sd27_26_xsM : List Nat := roots_d27_26.map (· &&& dom_d27_26)
def Sd27_26_goalM : Nat := goalT &&& dom_d27_26
def Sd27_26_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd27_26_dictT : Nat → List Nat
  | 0 => [(4611686019501129728 * 18446744073709551616 + 4611686019501129728), (4899916394579099648 * 18446744073709551616 + 4899916394579099648), (4899916395719950336 * 18446744073709551616 + 0)]
  | _ => []
def Sd27_26_wireAt (i : Nat) : Nat := (Sd27_26_dictT (i / 64)).getD (i % 64) 0
def Sd27_26_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd27_26_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd27_26_stT : Nat → Nat → List (List Nat)
  | 2 => Sd27_26_stT_L2
  | 3 => Sd27_26_stT_L3
  | _ => fun _ => []
def Sd27_26_SS (s j : Nat) : List Nat := ((Sd27_26_stT s (j / 64)).getD (j % 64) []).map Sd27_26_wireAt
def Sd27_26_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd27_26_SS s j).map (fun w => (w, projBit Sd27_26_r1sG w, projBit Sd27_26_r2sG w))
theorem Sd27_26_SD_eq (s j : Nat) :
    Sd27_26_SD s j = (Sd27_26_SS s j).map (fun w => (w, projBit Sd27_26_r1sG w, projBit Sd27_26_r2sG w)) := rfl
def Sd27_26_htAt (s i : Nat) : Nat := hk 0 (Sd27_26_SS s i)
def Sd27_26_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd27_26_btT_L2 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd27_26_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd27_26_btT : Nat → Nat → List Nat
  | 2 => Sd27_26_btT_L2
  | 3 => Sd27_26_btT_L3
  | _ => fun _ => []
def Sd27_26_btAt (s b : Nat) : Nat := (Sd27_26_btT s (b / 64)).getD (b % 64) 0
def Sd27_26_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd27_26_htAt s) (Sd27_26_NN s) h1 4 (Sd27_26_btAt s (h1 % Sd27_26_BM s))
def Sd27_26_idx (s : Nat) (zs : List Nat) : Nat := Sd27_26_idxH s (hk 0 zs)
def Sd27_26_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd27_26_CM : Nat → Nat
  | _ => 1
def Sd27_26_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd27_26_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd27_26_cbAt (s b : Nat) : Nat := (Sd27_26_cbT s (b / 64)).getD (b % 64) 0
def Sd27_26_cpAt (s i : Nat) : Nat := (Sd27_26_cpT s (i / 64)).getD (i % 64) 0
def Sd27_26_cvAt (k : Nat) : Nat :=
  let e := (Sd27_26_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd27_26_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd27_26_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd27_26_cpAt s) (fun k => Sd27_26_checkCutByIdx s ws (Sd27_26_cvAt k)) (h1 / Sd27_26_CM s) 12
    (Sd27_26_cbAt s (h1 % Sd27_26_CM s)) (Sd27_26_cbAt s (h1 % Sd27_26_CM s + 1))
def Sd27_26_cutHit (s : Nat) (ws : List Nat) : Bool := Sd27_26_cutHitH s (hk 0 ws) ws
theorem Sd27_26_cutHitH_sound {u ys} (h : Sd27_26_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d27_26 Sd27_26_goalM u ys := by
  unfold Sd27_26_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd27_26_checkCutByIdx u ys (Sd27_26_cvAt k) = true := hk1
  unfold Sd27_26_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd27_26_cutHit_sound {u ys} (h : Sd27_26_cutHit u ys = true) : ¬ RunD dom_d27_26 Sd27_26_goalM u ys := Sd27_26_cutHitH_sound h
def Sd27_26_symsG : List (List (Nat × Nat)) := []
theorem Sd27_26_symsG_ok : Sd27_26_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d27_26 == dom_d27_26) && (applyMoves ms Sd27_26_goalM == Sd27_26_goalM)) = true := by decide +kernel
def Sd27_26_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (4042322160 * 18446744073709551616 + 4042322160), 28), (1, 2, 18446744069414584320, 32), (0, 1, (4042322160 * 18446744073709551616 + 4042322160), 28)]
set_option maxRecDepth 100000 in
def Sd27_26_xsG : List Nat := [(4611686019501129728 * 18446744073709551616 + 4611686019501129728), (4899916394579099648 * 18446744073709551616 + 4899916394579099648), (4899916395719950336 * 18446744073709551616 + 0)]
def Sd27_26_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd27_26_symsG cz (hk 0 cz)
def Sd27_26_oriC (zs : List Nat) : List Nat := capply dom_d27_26 Sd27_26_goalM (csel (ckeys Sd27_26_xsG Sd27_26_goalM zs) Sd27_26_netG) zs
def Sd27_26_ori (zs : List Nat) : List Nat := Sd27_26_oriP (Sd27_26_oriC zs)
theorem Sd27_26_ori_ok {u ys} (h : RunD dom_d27_26 Sd27_26_goalM u ys) : RunD dom_d27_26 Sd27_26_goalM u (Sd27_26_ori ys) :=
  pickMin_runD 0 (Sd27_26_oriC ys) (capply_runD (csel (ckeys Sd27_26_xsG Sd27_26_goalM ys) Sd27_26_netG) ys h) Sd27_26_symsG (Sd27_26_oriC ys) (hk 0 (Sd27_26_oriC ys)) Sd27_26_symsG_ok (capply_runD (csel (ckeys Sd27_26_xsG Sd27_26_goalM ys) Sd27_26_netG) ys h)
def Sd27_26_Z (s : Nat) := bar dom_d27_26 Sd27_26_goalM Sd27_26_pairsG Sd27_26_r1sG Sd27_26_r2sG Sd27_26_mpG Sd27_26_SD Sd27_26_SS Sd27_26_NN Sd27_26_htAt Sd27_26_idxH Sd27_26_ori 0 Sd27_26_pool6G Sd27_26_cutHitH s
theorem Sd27_26_z0 : ∀ i, 0 ≤ i → i < 0 → Sd27_26_Z 0 i = true := by omega
theorem Sd27_26_z1 : ∀ i, 0 ≤ i → i < 0 → Sd27_26_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd27_26_z2 : ∀ i, 0 ≤ i → i < 1 → Sd27_26_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd27_26_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd27_26_z3 : ∀ i, 0 ≤ i → i < 1 → Sd27_26_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd27_26_Z 3) 1 0 = true)
theorem Sd27_26_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd27_26_NN s, Sd27_26_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd27_26_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd27_26_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd27_26_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd27_26_z3 i (Nat.zero_le i) hi
def Sd27_26_RootG (s : Nat) : Bool :=
  scr dom_d27_26 Sd27_26_goalM s Sd27_26_pool6G Sd27_26_xsM || Sd27_26_cutHit s (Sd27_26_ori Sd27_26_xsM) || found Sd27_26_SS Sd27_26_NN Sd27_26_idx s (Sd27_26_ori Sd27_26_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd27_26_rootChecked : span Sd27_26_RootG 2 2 = true := by decide +kernel
theorem Sd27_26_proper_failG : ∀ zs ∈ Sd27_26_xsM.sublists, zs ≠ Sd27_26_xsM → unorientedCov Sd27_26_pairsG zs = false := by decide +kernel
theorem Sd27_26_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d27_26 Sd27_26_goalM s Sd27_26_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd27_26_rootChecked s hmin (by omega)
  unfold Sd27_26_RootG at hr
  rw [scr_no Sd27_26_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd27_26_cutHit_sound hcut (Sd27_26_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd27_26_SD_eq (by decide +kernel) Sd27_26_ori_ok Sd27_26_cutHitH_sound Sd27_26_checked s hs _ hf.1 (Run.perm hf.2 (Sd27_26_ori_ok h))
theorem Sd27_26_noCircuit : Lower dom_d27_26 roots_d27_26 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd27_26_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd27_26_proper_failG Sd27_26_noRunFull
theorem low_d27_26 : Lower dom_d27_26 roots_d27_26 goalT 4 := Sd27_26_noCircuit

def dom_d19_18 : Nat := (4919056694140731392 * 18446744073709551616 + 4919056694140731392)
set_option maxRecDepth 100000 in
def roots_d19_18 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d19_18 : Lower dom_d19_18 roots_d19_18 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4899916395719950336 * 18446744073709551616 + 4899916395719950336), 54, 62)] (by decide +kernel) (by decide +kernel) low_d27_26

def dom_d51_50 : Nat := (4919056692995424256 * 18446744073709551616 + 4919056692995424256)
set_option maxRecDepth 100000 in
def roots_d51_50 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def isoMv_d51_50 : List (Nat × Nat) := [((4278255360 * 18446744073709551616 + 4278255360), 24), ((280375465148160 * 18446744073709551616 + 280375465148160), 8)]
theorem lowT_d51_50 : Lower dom_d27_26 roots_d27_26 (applyMoves isoMv_d51_50 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d27_26
theorem low_d51_50 : Lower dom_d51_50 roots_d51_50 goalT 4 :=
  lower_iso isoMv_d51_50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d51_50

def dom_d50_50 : Nat := (14757170078986272768 * 18446744073709551616 + 14757170078986272768)
set_option maxRecDepth 100000 in
def roots_d50_50 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

theorem low_d50_50 : Lower dom_d50_50 roots_d50_50 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9838113385990848512 * 18446744073709551616 + 9838113385990848512), 114, 115)] (by decide +kernel) (by decide +kernel) low_d51_50

def dom_d18_18 : Nat := (14757170082422194176 * 18446744073709551616 + 14757170082422194176)
set_option maxRecDepth 100000 in
def roots_d18_18 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd18_18_pairsG : List (Nat × Nat) := [(22, 86), (23, 87), (30, 62), (30, 94), (31, 63), (31, 95), (51, 115), (54, 62), (54, 118), (55, 63), (55, 119), (58, 62), (58, 122), (59, 63), (59, 123), (82, 86), (83, 87), (83, 115), (90, 94), (90, 122), (91, 95), (91, 123), (114, 115), (114, 118), (114, 122)]
set_option maxRecDepth 100000 in
def Sd18_18_r1sG : List Nat := [22, 23, 30, 30, 31, 31, 51, 54, 54, 55, 55, 58, 58, 59, 59, 82, 83, 83, 90, 90, 91, 91, 114, 114, 114]
set_option maxRecDepth 100000 in
def Sd18_18_r2sG : List Nat := [86, 87, 62, 94, 63, 95, 115, 62, 118, 63, 119, 62, 122, 63, 123, 86, 87, 115, 94, 122, 95, 123, 115, 118, 122]
def Sd18_18_mpG : Nat := 2 ^ 25 - 1
set_option maxRecDepth 100000 in
def Sd18_18_pool6G : List Nat := []
def Sd18_18_xsM : List Nat := roots_d18_18.map (· &&& dom_d18_18)
def Sd18_18_goalM : Nat := goalT &&& dom_d18_18
def Sd18_18_NN : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 7
  | 6 => 1
  | _ => 0
def Sd18_18_dictT : Nat → List Nat
  | 0 => [(9838113388281462784 * 18446744073709551616 + 9838113388281462784), (13889101254044418048 * 18446744073709551616 + 0), (14699749187159851008 * 18446744073709551616 + 14699749187159851008), (14757170078986272768 * 18446744073709551616 + 13889101250810609664), (14757170078986272768 * 18446744073709551616 + 14757170078986272768), (14757170082422194176 * 18446744073709551616 + 13889101254044418048), (13889101254044418048 * 18446744073709551616 + 13889101254044418048), (14449799407782592512 * 18446744073709551616 + 14449799407782592512), (14757170082422194176 * 18446744073709551616 + 0), (14699749187159851008 * 18446744073709551616 + 13835058058503389184), (13835058058503389184 * 18446744073709551616 + 13835058058503389184), 14757170082422194176, (868068828377776128 * 18446744073709551616 + 868068828377776128)]
  | _ => []
def Sd18_18_wireAt (i : Nat) : Nat := (Sd18_18_dictT (i / 64)).getD (i % 64) 0
def Sd18_18_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd18_18_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 4, 5], [6, 7, 2, 4, 8], [0, 6, 2, 3, 8], [0, 6, 9, 4, 8]]
  | _ => []
def Sd18_18_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 10, 6, 2, 4, 8], [0, 6, 2, 4, 8, 5], [11, 0, 6, 2, 4, 8], [11, 0, 6, 2, 4], [0, 1, 6, 2, 4, 8], [12, 0, 6, 2, 4, 8], [12, 0, 2, 4, 8]]
  | _ => []
def Sd18_18_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 6, 2, 4, 8]]
  | _ => []
def Sd18_18_stT : Nat → Nat → List (List Nat)
  | 3 => Sd18_18_stT_L3
  | 4 => Sd18_18_stT_L4
  | 5 => Sd18_18_stT_L5
  | 6 => Sd18_18_stT_L6
  | _ => fun _ => []
def Sd18_18_SS (s j : Nat) : List Nat := ((Sd18_18_stT s (j / 64)).getD (j % 64) []).map Sd18_18_wireAt
def Sd18_18_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd18_18_SS s j).map (fun w => (w, projBit Sd18_18_r1sG w, projBit Sd18_18_r2sG w))
theorem Sd18_18_SD_eq (s j : Nat) :
    Sd18_18_SD s j = (Sd18_18_SS s j).map (fun w => (w, projBit Sd18_18_r1sG w, projBit Sd18_18_r2sG w)) := rfl
def Sd18_18_htAt (s i : Nat) : Nat := hk 0 (Sd18_18_SS s i)
def Sd18_18_BM : Nat → Nat
  | 3 => 2
  | 4 => 7
  | 5 => 11
  | 6 => 2
  | _ => 1
def Sd18_18_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd18_18_btT_L4 : Nat → List Nat
  | 0 => [0, 0, 1, 2, 3, 4, 4]
  | _ => []
def Sd18_18_btT_L5 : Nat → List Nat
  | 0 => [0, 1, 2, 2, 3, 3, 5, 6, 7, 7, 7]
  | _ => []
def Sd18_18_btT_L6 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd18_18_btT : Nat → Nat → List Nat
  | 3 => Sd18_18_btT_L3
  | 4 => Sd18_18_btT_L4
  | 5 => Sd18_18_btT_L5
  | 6 => Sd18_18_btT_L6
  | _ => fun _ => []
def Sd18_18_btAt (s b : Nat) : Nat := (Sd18_18_btT s (b / 64)).getD (b % 64) 0
def Sd18_18_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd18_18_htAt s) (Sd18_18_NN s) h1 4 (Sd18_18_btAt s (h1 % Sd18_18_BM s))
def Sd18_18_idx (s : Nat) (zs : List Nat) : Nat := Sd18_18_idxH s (hk 0 zs)
def Sd18_18_hdT : Nat → List (Nat × Nat)
  | 0 => [(1, 0), (0, 0), (2, 0), (262401, 0), (3, 0)]
  | _ => []
def Sd18_18_CM : Nat → Nat
  | 4 => 5
  | 5 => 15
  | _ => 1
def Sd18_18_cpT_L4 : Nat → List Nat
  | 0 => [38680423956483, 49218403762176, 29054195138562, 42450326192130, 2930776276992, 20221006905345, 30963632046081, 39033635602433, 44846782414852]
  | _ => []
def Sd18_18_cpT_L5 : Nat → List Nat
  | 0 => [1076118880260, 2204746907648, 4005146984449, 9644595347456, 13242052902916, 404358299649, 5145578504193, 16371561922562, 10779472822273, 8106880008194, 11355759312898, 2660730929153, 6912544014337, 3764508753922, 7401951133697, 6083040772100, 6496987709444, 7388222652417, 18713372655617, 147698745346, 3538810568705, 6740335591425, 8627499565060, 7234187231233, 11800682496004, 6669085048834, 8523100127233, 15298377940994, 18547257245700]
  | _ => []
def Sd18_18_cpT : Nat → Nat → List Nat
  | 4 => Sd18_18_cpT_L4
  | 5 => Sd18_18_cpT_L5
  | _ => fun _ => []
def Sd18_18_cbT_L4 : Nat → List Nat
  | 0 => [0, 2, 4, 6, 8, 9]
  | _ => []
def Sd18_18_cbT_L5 : Nat → List Nat
  | 0 => [0, 5, 6, 8, 8, 8, 9, 11, 13, 15, 18, 19, 19, 23, 25, 29]
  | _ => []
def Sd18_18_cbT : Nat → Nat → List Nat
  | 4 => Sd18_18_cbT_L4
  | 5 => Sd18_18_cbT_L5
  | _ => fun _ => []
def Sd18_18_cbAt (s b : Nat) : Nat := (Sd18_18_cbT s (b / 64)).getD (b % 64) 0
def Sd18_18_cpAt (s i : Nat) : Nat := (Sd18_18_cpT s (i / 64)).getD (i % 64) 0
def Sd18_18_cvAt (k : Nat) : Nat :=
  let e := (Sd18_18_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd18_18_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d19_18 roots_d19_18 5 s ws hint
  | 1 => checkCutEntry dom_d19_19 roots_d19_19 5 s ws hint
  | 2 => checkCutEntry dom_d27_26 roots_d27_26 4 s ws hint
  | 3 => checkCutEntry dom_d50_50 roots_d50_50 5 s ws hint
  | _ => false
def Sd18_18_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd18_18_cpAt s) (fun k => Sd18_18_checkCutByIdx s ws (Sd18_18_cvAt k)) (h1 / Sd18_18_CM s) 12
    (Sd18_18_cbAt s (h1 % Sd18_18_CM s)) (Sd18_18_cbAt s (h1 % Sd18_18_CM s + 1))
def Sd18_18_cutHit (s : Nat) (ws : List Nat) : Bool := Sd18_18_cutHitH s (hk 0 ws) ws
theorem Sd18_18_cutHitH_sound {u ys} (h : Sd18_18_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d18_18 Sd18_18_goalM u ys := by
  unfold Sd18_18_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd18_18_checkCutByIdx u ys (Sd18_18_cvAt k) = true := hk1
  unfold Sd18_18_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_18 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d27_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d50_50 _ hc
  · contradiction
theorem Sd18_18_cutHit_sound {u ys} (h : Sd18_18_cutHit u ys = true) : ¬ RunD dom_d18_18 Sd18_18_goalM u ys := Sd18_18_cutHitH_sound h
def Sd18_18_symsG : List (List (Nat × Nat)) := []
theorem Sd18_18_symsG_ok : Sd18_18_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d18_18 == dom_d18_18) && (applyMoves ms Sd18_18_goalM == Sd18_18_goalM)) = true := by decide +kernel
def Sd18_18_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd18_18_xsG : List Nat := []
def Sd18_18_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd18_18_symsG cz (hk 0 cz)
def Sd18_18_oriC (zs : List Nat) : List Nat := capply dom_d18_18 Sd18_18_goalM (csel (ckeys Sd18_18_xsG Sd18_18_goalM zs) Sd18_18_netG) zs
def Sd18_18_ori (zs : List Nat) : List Nat := Sd18_18_oriP (Sd18_18_oriC zs)
theorem Sd18_18_ori_ok {u ys} (h : RunD dom_d18_18 Sd18_18_goalM u ys) : RunD dom_d18_18 Sd18_18_goalM u (Sd18_18_ori ys) :=
  pickMin_runD 0 (Sd18_18_oriC ys) (capply_runD (csel (ckeys Sd18_18_xsG Sd18_18_goalM ys) Sd18_18_netG) ys h) Sd18_18_symsG (Sd18_18_oriC ys) (hk 0 (Sd18_18_oriC ys)) Sd18_18_symsG_ok (capply_runD (csel (ckeys Sd18_18_xsG Sd18_18_goalM ys) Sd18_18_netG) ys h)
def Sd18_18_Z (s : Nat) := bar dom_d18_18 Sd18_18_goalM Sd18_18_pairsG Sd18_18_r1sG Sd18_18_r2sG Sd18_18_mpG Sd18_18_SD Sd18_18_SS Sd18_18_NN Sd18_18_htAt Sd18_18_idxH Sd18_18_ori 0 Sd18_18_pool6G Sd18_18_cutHitH s
theorem Sd18_18_z0 : ∀ i, 0 ≤ i → i < 0 → Sd18_18_Z 0 i = true := by omega
theorem Sd18_18_z1 : ∀ i, 0 ≤ i → i < 0 → Sd18_18_Z 1 i = true := by omega
theorem Sd18_18_z2 : ∀ i, 0 ≤ i → i < 0 → Sd18_18_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd18_18_z3 : ∀ i, 0 ≤ i → i < 1 → Sd18_18_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd18_18_Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd18_18_z4 : ∀ i, 0 ≤ i → i < 4 → Sd18_18_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd18_18_Z 4) 4 0 = true)
theorem Sd18_18_z5_0 : span (Sd18_18_Z 5) 4 0 = true := by decide +kernel
theorem Sd18_18_z5_1 : span (Sd18_18_Z 5) 3 4 = true := by decide +kernel
theorem Sd18_18_z5 : ∀ i, 0 ≤ i → i < 7 → Sd18_18_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd18_18_z5_0 i (by omega) (by omega) else span_ok Sd18_18_z5_1 i (by omega) (by omega))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd18_18_z6 : ∀ i, 0 ≤ i → i < 1 → Sd18_18_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd18_18_Z 6) 1 0 = true)
theorem Sd18_18_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd18_18_NN s, Sd18_18_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd18_18_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd18_18_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd18_18_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd18_18_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd18_18_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd18_18_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd18_18_z6 i (Nat.zero_le i) hi
def Sd18_18_RootG (s : Nat) : Bool :=
  scr dom_d18_18 Sd18_18_goalM s Sd18_18_pool6G Sd18_18_xsM || Sd18_18_cutHit s (Sd18_18_ori Sd18_18_xsM) || found Sd18_18_SS Sd18_18_NN Sd18_18_idx s (Sd18_18_ori Sd18_18_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd18_18_rootChecked : span Sd18_18_RootG 3 4 = true := by decide +kernel
theorem Sd18_18_proper_failG : ∀ zs ∈ Sd18_18_xsM.sublists, zs ≠ Sd18_18_xsM → unorientedCov Sd18_18_pairsG zs = false := by decide +kernel
theorem Sd18_18_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d18_18 Sd18_18_goalM s Sd18_18_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd18_18_rootChecked s hmin (by omega)
  unfold Sd18_18_RootG at hr
  rw [scr_no Sd18_18_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd18_18_cutHit_sound hcut (Sd18_18_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd18_18_SD_eq (by decide +kernel) Sd18_18_ori_ok Sd18_18_cutHitH_sound Sd18_18_checked s hs _ hf.1 (Run.perm hf.2 (Sd18_18_ori_ok h))
theorem Sd18_18_noCircuit : Lower dom_d18_18 roots_d18_18 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd18_18_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd18_18_proper_failG Sd18_18_noRunFull
theorem low_d18_18 : Lower dom_d18_18 roots_d18_18 goalT 7 := Sd18_18_noCircuit

def dom_d17_16 : Nat := (6148820867675914240 * 18446744073709551616 + 6148820867675914240)
set_option maxRecDepth 100000 in
def roots_d17_16 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d17_16 : Lower dom_d17_16 roots_d17_16 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4919056694140731392 * 18446744073709551616 + 4919056694140731392), 60, 62)] (by decide +kernel) (by decide +kernel) low_d19_18

def dom_d24_24 : Nat := (18374686483949813760 * 18446744073709551616 + 18374686483949813760)
set_option maxRecDepth 100000 in
def roots_d24_24 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d24_24 : List (Nat × Nat) := [((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), ((4042322160 * 18446744073709551616 + 4042322160), 28)]
theorem lowT_d24_24 : Lower dom_d18_18 roots_d18_18 (applyMoves isoMv_d24_24 goalT) 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d18_18
theorem low_d24_24 : Lower dom_d24_24 roots_d24_24 goalT 7 :=
  lower_iso isoMv_d24_24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d24_24

def dom_d29_28 : Nat := (5764607524376412160 * 18446744073709551616 + 5764607524376412160)
set_option maxRecDepth 100000 in
def roots_d29_28 : List Nat := [xs256.getD 1 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d29_28 : List (Nat × Nat) := [((868082074056920076 * 18446744073709551616 + 868082074056920076), 2)]
theorem lowT_d29_28 : Lower dom_d27_26 roots_d27_26 (applyMoves isoMv_d29_28 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d27_26
theorem low_d29_28 : Lower dom_d29_28 roots_d29_28 goalT 4 :=
  lower_iso isoMv_d29_28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d29_28

def dom_d21_20 : Nat := (5787125522518507520 * 18446744073709551616 + 5787125522518507520)
set_option maxRecDepth 100000 in
def roots_d21_20 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d21_20 : Lower dom_d21_20 roots_d21_20 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((5764607524376412160 * 18446744073709551616 + 5764607524376412160), 54, 62)] (by decide +kernel) (by decide +kernel) low_d29_28

def dom_d20_20 : Nat := (17361376567555522560 * 18446744073709551616 + 17361376567555522560)
set_option maxRecDepth 100000 in
def roots_d20_20 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d20_20 : Lower dom_d20_20 roots_d20_20 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((11574251045037015040 * 18446744073709551616 + 11574251045037015040), 84, 85)] (by decide +kernel) (by decide +kernel) low_d21_20

def dom_d53_52 : Nat := (5787125521171087360 * 18446744073709551616 + 5787125521171087360)
set_option maxRecDepth 100000 in
def roots_d53_52 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 6 0]

def isoMv_d53_52 : List (Nat × Nat) := [((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((4278255360 * 18446744073709551616 + 4278255360), 24), ((280375465148160 * 18446744073709551616 + 280375465148160), 8)]
theorem lowT_d53_52 : Lower dom_d27_26 roots_d27_26 (applyMoves isoMv_d53_52 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d27_26
theorem low_d53_52 : Lower dom_d53_52 roots_d53_52 goalT 4 :=
  lower_iso isoMv_d53_52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d53_52

def dom_d52_52 : Nat := (17361376563513262080 * 18446744073709551616 + 17361376563513262080)
set_option maxRecDepth 100000 in
def roots_d52_52 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 6 0]

theorem low_d52_52 : Lower dom_d52_52 roots_d52_52 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((11574251042342174720 * 18446744073709551616 + 11574251042342174720), 116, 117)] (by decide +kernel) (by decide +kernel) low_d53_52

def dom_d49_48 : Nat := (6148820866244280320 * 18446744073709551616 + 6148820866244280320)
set_option maxRecDepth 100000 in
def roots_d49_48 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

theorem low_d49_48 : Lower dom_d49_48 roots_d49_48 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4919056692995424256 * 18446744073709551616 + 4919056692995424256), 60, 62)] (by decide +kernel) (by decide +kernel) low_d51_50

def dom_d82_80 : Nat := (3689292520605548544 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d82_80 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def isoMv_d82_80 : List (Nat × Nat) := [((187647121205930 * 18446744073709551616 + 187647121205930), 15)]
theorem lowT_d82_80 : Lower dom_d67_65 roots_d67_65 (applyMoves isoMv_d82_80 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d67_65
theorem low_d82_80 : Lower dom_d82_80 roots_d82_80 goalT 4 :=
  lower_iso isoMv_d82_80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d82_80

def dom_d80_80 : Nat := (18446462603027742720 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d80_80 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

theorem low_d80_80 : Lower dom_d80_80 roots_d80_80 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((14757170082422194176 * 18446744073709551616 + 0), 84, 86)] (by decide +kernel) (by decide +kernel) low_d82_80

def dom_d88_80 : Nat := (71776119077928960 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d88_80 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def isoMv_d88_80 : List (Nat × Nat) := [((187647121205930 * 18446744073709551616 + 187647121205930), 15), ((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), ((4042322160 * 18446744073709551616 + 4042322160), 28)]
theorem lowT_d88_80 : Lower dom_d67_65 roots_d67_65 (applyMoves isoMv_d88_80 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d67_65
theorem low_d88_80 : Lower dom_d88_80 roots_d88_80 goalT 4 :=
  lower_iso isoMv_d88_80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d88_80

def dom_d24_16 : Nat := (71776119077928960 * 18446744073709551616 + 71776119077928960)
set_option maxRecDepth 100000 in
def roots_d24_16 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d24_16 : Lower dom_d24_16 roots_d24_16 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((71776119077928960 * 18446744073709551616 + 0), 21, 85)] (by decide +kernel) (by decide +kernel) low_d88_80

def dom_d18_16 : Nat := (3689292520605548544 * 18446744073709551616 + 3689292520605548544)
set_option maxRecDepth 100000 in
def roots_d18_16 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d18_16 : Lower dom_d18_16 roots_d18_16 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((3689292520605548544 * 18446744073709551616 + 0), 21, 85)] (by decide +kernel) (by decide +kernel) low_d82_80

def dom_d16_16 : Nat := (18446462603027742720 * 18446744073709551616 + 18446462603027742720)
set_option maxRecDepth 100000 in
def roots_d16_16 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd16_16_pairsG : List (Nat × Nat) := [(21, 85), (22, 86), (23, 87), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (49, 113), (51, 115), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 120), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (60, 62), (60, 124), (61, 63), (61, 125), (81, 85), (81, 113), (82, 86), (83, 87), (83, 115), (84, 85), (84, 86), (88, 120), (89, 93), (89, 121), (90, 94), (90, 122), (91, 95), (91, 123), (92, 93), (92, 94), (92, 124), (112, 113), (112, 120), (114, 115), (114, 118), (114, 122), (116, 117), (116, 118), (116, 124)]
set_option maxRecDepth 100000 in
def Sd16_16_r1sG : List Nat := [21, 22, 23, 29, 30, 30, 31, 31, 49, 51, 53, 54, 54, 55, 55, 56, 57, 58, 58, 59, 59, 60, 60, 61, 61, 81, 81, 82, 83, 83, 84, 84, 88, 89, 89, 90, 90, 91, 91, 92, 92, 92, 112, 112, 114, 114, 114, 116, 116, 116]
set_option maxRecDepth 100000 in
def Sd16_16_r2sG : List Nat := [85, 86, 87, 93, 62, 94, 63, 95, 113, 115, 117, 62, 118, 63, 119, 120, 121, 62, 122, 63, 123, 62, 124, 63, 125, 85, 113, 86, 87, 115, 85, 86, 120, 93, 121, 94, 122, 95, 123, 93, 94, 124, 113, 120, 115, 118, 122, 117, 118, 124]
def Sd16_16_mpG : Nat := 2 ^ 50 - 1
set_option maxRecDepth 100000 in
def Sd16_16_pool6G : List Nat := []
def Sd16_16_xsM : List Nat := roots_d16_16.map (· &&& dom_d16_16)
def Sd16_16_goalM : Nat := goalT &&& dom_d16_16
def Sd16_16_NN : Nat → Nat
  | 6 => 9
  | 7 => 7
  | 8 => 1
  | _ => 0
def Sd16_16_dictT : Nat → List Nat
  | 0 => [18446462603027742720, (12297641735351828480 * 18446744073709551616 + 12297641735351828480), (13889101254044418048 * 18446744073709551616 + 13889101254044418048), (17361376567555522560 * 18446744073709551616 + 17361376567555522560), (18374686483949813760 * 18446744073709551616 + 18374686483949813760), (18446462598732840960 * 18446744073709551616 + 18446462598732840960), (6148820867675914240 * 18446744073709551616 + 6148820867675914240), (14757170082422194176 * 18446744073709551616 + 14757170082422194176), (17361376567555522560 * 18446744073709551616 + 0), (18446462603027742720 * 18446744073709551616 + 0), (1085086035472220160 * 18446744073709551616 + 18446462603027742720), (12297641735351828480 * 18446744073709551616 + 18446462603027742720), (12297641735351828480 * 18446744073709551616 + 0), (18374686479671623680 * 18446744073709551616 + 18374686479671623680), (18422537228575703040 * 18446744073709551616 + 18422537228575703040), (1085086035472220160 * 18446744073709551616 + 1085086035472220160), (71776123356119040 * 18446744073709551616 + 71776123356119040), (18446462598732840960 * 18446744073709551616 + 0)]
  | _ => []
def Sd16_16_wireAt (i : Nat) : Nat := (Sd16_16_dictT (i / 64)).getD (i % 64) 0
def Sd16_16_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4, 5], [0, 6, 7, 3, 4, 5], [1, 2, 8, 4, 5, 9], [10, 1, 7, 3, 4, 5, 9], [0, 11, 7, 3, 4, 5], [0, 12, 7, 3, 4, 5], [7, 3, 13, 14, 5, 9], [0, 15, 1, 7, 4, 5], [16, 1, 7, 3, 5, 9]]
  | _ => []
def Sd16_16_stT_L7 : Nat → List (List Nat)
  | 0 => [[1, 7, 3, 4, 17, 5, 9], [6, 7, 3, 4, 5, 9], [12, 7, 3, 4, 5, 9], [0, 1, 7, 3, 4, 5], [15, 1, 7, 4, 5, 9], [0, 1, 7, 3, 4, 5, 9], [1, 7, 3, 13, 5, 9]]
  | _ => []
def Sd16_16_stT_L8 : Nat → List (List Nat)
  | 0 => [[1, 7, 3, 4, 5, 9]]
  | _ => []
def Sd16_16_stT : Nat → Nat → List (List Nat)
  | 6 => Sd16_16_stT_L6
  | 7 => Sd16_16_stT_L7
  | 8 => Sd16_16_stT_L8
  | _ => fun _ => []
def Sd16_16_SS (s j : Nat) : List Nat := ((Sd16_16_stT s (j / 64)).getD (j % 64) []).map Sd16_16_wireAt
def Sd16_16_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd16_16_SS s j).map (fun w => (w, projBit Sd16_16_r1sG w, projBit Sd16_16_r2sG w))
theorem Sd16_16_SD_eq (s j : Nat) :
    Sd16_16_SD s j = (Sd16_16_SS s j).map (fun w => (w, projBit Sd16_16_r1sG w, projBit Sd16_16_r2sG w)) := rfl
def Sd16_16_htAt (s i : Nat) : Nat := hk 0 (Sd16_16_SS s i)
def Sd16_16_BM : Nat → Nat
  | 6 => 14
  | 7 => 11
  | 8 => 2
  | _ => 1
def Sd16_16_btT_L6 : Nat → List Nat
  | 0 => [0, 1, 2, 3, 4, 4, 4, 6, 7, 7, 8, 8, 8, 8]
  | _ => []
def Sd16_16_btT_L7 : Nat → List Nat
  | 0 => [0, 2, 2, 3, 4, 4, 5, 6, 7, 7, 7]
  | _ => []
def Sd16_16_btT_L8 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd16_16_btT : Nat → Nat → List Nat
  | 6 => Sd16_16_btT_L6
  | 7 => Sd16_16_btT_L7
  | 8 => Sd16_16_btT_L8
  | _ => fun _ => []
def Sd16_16_btAt (s b : Nat) : Nat := (Sd16_16_btT s (b / 64)).getD (b % 64) 0
def Sd16_16_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd16_16_htAt s) (Sd16_16_NN s) h1 4 (Sd16_16_btAt s (h1 % Sd16_16_BM s))
def Sd16_16_idx (s : Nat) (zs : List Nat) : Nat := Sd16_16_idxH s (hk 0 zs)
def Sd16_16_hdT : Nat → List (Nat × Nat)
  | 0 => [(5, 0), (0, 0), (1048832, 0), (819456, 0), (11, 0), (266496, 0), (12, 0), (262401, 0), (7, 0), (266501, 0), (1347191296, 0), (88154624, 0), (266500, 0), (819460, 0), (540930, 0), (6, 0), (1048834, 0), (1065216, 0), (819457, 0), (262403, 0), (786693, 0), (73986, 0), (819459, 0), (3, 0), (4, 0), (8448, 0), (9, 0), (1, 0), (73984, 0), (24832, 0), (10, 0), (1081602, 0), (1097984, 0), (2, 0), (8, 0), (1048836, 0), (57600, 0)]
  | _ => []
def Sd16_16_CM : Nat → Nat
  | 5 => 10
  | 6 => 51
  | 7 => 12
  | _ => 1
def Sd16_16_cpT_L5 : Nat → List Nat
  | 0 => [1114009239556, 3050833903623, 830505746435, 126469537792, 371673858050, 2443770462208, 13719617404939, 17933741064205, 2321377001477, 16988037906444, 4223585943561, 22504768077825, 3373270761478, 5384321433609, 10563494019082, 262094127105, 2817038352390, 4161063157768, 20435470843908]
  | _ => []
def Sd16_16_cpT_L6 : Nat → List Nat
  | 0 => [1780863533088, 643666214936, 1098300653596, 4894839275554, 1170226479111, 2278542016519, 2679915544579, 1043628490779, 1856019431457, 359715045396, 449682079744, 1596707700744, 2478916370459, 2925483589647, 178814058512, 1686674735104, 3423798362114, 2393371181069, 3513765396483, 3573558607872, 3664758571010, 2683151974434, 3196216279043, 3754725605379, 915447939087, 1491702382611, 848335208475, 1005414973440, 1293586595840, 2434917269539, 3389907271680, 505560825869, 559556657168, 186862075922, 2239539773467, 2605775650840, 3713459617807, 3920761454612, 4438866853888, 4972674351106, 568838520846, 668801761280, 2683514650642, 502024634391, 257588920340, 2277595414562, 2752008093700, 347555954688, 1523483803648, 2957751418882, 1685648244767, 4053793505309, 2253224411143, 2429191258114, 248219566099, 432591536150, 2519158292483, 308394524693, 474809499661, 22990946304, 804529831961, 1259983601664, 967300481026, 1993114714140]
  | 1 => [4053215084567, 4636441640962, 1596056338446, 1813434073111, 600979931155, 1124109320221, 2040005918747, 1652003307550, 1670412238848, 1777516347410, 3418834534427, 678378799130, 1490565922823, 2098193170456, 308094697472, 809432580113, 222832558094, 647995195417, 4318020960258, 2690121007127, 4020356775963, 4407987994627, 905562554384, 1592505860098, 3376735518744, 3584037355544, 4412699574273, 3488153614, 4177646452750, 4496473653249, 178842042385, 1775744516125, 3208542552065, 4066965192740, 1940871315460, 127471845391, 805610848256]
  | _ => []
def Sd16_16_cpT_L7 : Nat → List Nat
  | 0 => [2758809616407, 7558440812545, 8189556490241, 10563221127169, 13339586461697, 2753979809819, 5336395612184, 1756147286017, 6102877995035, 5312060129281, 11651233415168, 20930255781911, 5995278303259, 14174072078369, 2160081895451, 9805208289281, 9539140190209, 17554906808321, 14692874256385, 18753973387265, 4777464758296, 15626527768600]
  | _ => []
def Sd16_16_cpT : Nat → Nat → List Nat
  | 5 => Sd16_16_cpT_L5
  | 6 => Sd16_16_cpT_L6
  | 7 => Sd16_16_cpT_L7
  | _ => fun _ => []
def Sd16_16_cbT_L5 : Nat → List Nat
  | 0 => [0, 0, 2, 3, 7, 8, 8, 10, 12, 15, 19]
  | _ => []
def Sd16_16_cbT_L6 : Nat → List Nat
  | 0 => [0, 1, 4, 6, 7, 9, 10, 14, 16, 17, 19, 21, 24, 26, 29, 31, 31, 33, 35, 36, 40, 42, 43, 44, 47, 48, 50, 51, 52, 54, 57, 59, 60, 62, 62, 66, 68, 68, 71, 74, 75, 78, 80, 81, 83, 86, 91, 94, 98, 98, 99, 101]
  | _ => []
def Sd16_16_cbT_L7 : Nat → List Nat
  | 0 => [0, 5, 7, 9, 12, 14, 14, 16, 17, 18, 20, 22, 22]
  | _ => []
def Sd16_16_cbT : Nat → Nat → List Nat
  | 5 => Sd16_16_cbT_L5
  | 6 => Sd16_16_cbT_L6
  | 7 => Sd16_16_cbT_L7
  | _ => fun _ => []
def Sd16_16_cbAt (s b : Nat) : Nat := (Sd16_16_cbT s (b / 64)).getD (b % 64) 0
def Sd16_16_cpAt (s i : Nat) : Nat := (Sd16_16_cpT s (i / 64)).getD (i % 64) 0
def Sd16_16_cvAt (k : Nat) : Nat :=
  let e := (Sd16_16_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd16_16_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d18_18 roots_d18_18 7 s ws hint
  | 1 => checkCutEntry dom_d17_16 roots_d17_16 6 s ws hint
  | 2 => checkCutEntry dom_d24_24 roots_d24_24 7 s ws hint
  | 3 => checkCutEntry dom_d17_17 roots_d17_17 6 s ws hint
  | 4 => checkCutEntry dom_d20_20 roots_d20_20 6 s ws hint
  | 5 => checkCutEntry dom_d52_52 roots_d52_52 5 s ws hint
  | 6 => checkCutEntry dom_d21_20 roots_d21_20 5 s ws hint
  | 7 => checkCutEntry dom_d49_48 roots_d49_48 5 s ws hint
  | 8 => checkCutEntry dom_d80_80 roots_d80_80 5 s ws hint
  | 9 => checkCutEntry dom_d24_16 roots_d24_16 5 s ws hint
  | 10 => checkCutEntry dom_d18_16 roots_d18_16 5 s ws hint
  | 11 => checkCutEntry dom_d82_80 roots_d82_80 4 s ws hint
  | 12 => checkCutEntry dom_d88_80 roots_d88_80 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d18_18 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d17_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d24_24 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d17_17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d20_20 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d52_52 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d21_20 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d49_48 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d80_80 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d24_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d18_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d82_80 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d88_80 _ hc
  · contradiction
theorem Sd16_16_cutHit_sound {u ys} (h : Sd16_16_cutHit u ys = true) : ¬ RunD dom_d16_16 Sd16_16_goalM u ys := Sd16_16_cutHitH_sound h
def Sd16_16_symsG : List (List (Nat × Nat)) := [[((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), ((4042322160 * 18446744073709551616 + 4042322160), 28)]]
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
theorem Sd16_16_z6_0 : span (Sd16_16_Z 6) 4 0 = true := by decide +kernel
theorem Sd16_16_z6_1 : span (Sd16_16_Z 6) 4 4 = true := by decide +kernel
theorem Sd16_16_z6_2 : span (Sd16_16_Z 6) 1 8 = true := by decide +kernel
theorem Sd16_16_z6 : ∀ i, 0 ≤ i → i < 9 → Sd16_16_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd16_16_z6_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok Sd16_16_z6_1 i (by omega) (by omega) else span_ok Sd16_16_z6_2 i (by omega) (by omega)))
theorem Sd16_16_z7_0 : span (Sd16_16_Z 7) 4 0 = true := by decide +kernel
theorem Sd16_16_z7_1 : span (Sd16_16_Z 7) 3 4 = true := by decide +kernel
theorem Sd16_16_z7 : ∀ i, 0 ≤ i → i < 7 → Sd16_16_Z 7 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd16_16_z7_0 i (by omega) (by omega) else span_ok Sd16_16_z7_1 i (by omega) (by omega))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd16_16_z8 : ∀ i, 0 ≤ i → i < 1 → Sd16_16_Z 8 i = true :=
  span_ok (by decide +kernel : span (Sd16_16_Z 8) 1 0 = true)
theorem Sd16_16_checked (s : Nat) (hs : s ≤ 8) : ∀ i < Sd16_16_NN s, Sd16_16_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd16_16_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd16_16_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd16_16_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd16_16_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd16_16_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd16_16_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd16_16_z6 i (Nat.zero_le i) hi
  · exact fun i hi => Sd16_16_z7 i (Nat.zero_le i) hi
  · exact fun i hi => Sd16_16_z8 i (Nat.zero_le i) hi
def Sd16_16_RootG (s : Nat) : Bool :=
  scr dom_d16_16 Sd16_16_goalM s Sd16_16_pool6G Sd16_16_xsM || Sd16_16_cutHit s (Sd16_16_ori Sd16_16_xsM) || found Sd16_16_SS Sd16_16_NN Sd16_16_idx s (Sd16_16_ori Sd16_16_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd16_16_rootChecked : span Sd16_16_RootG 4 5 = true := by decide +kernel
theorem Sd16_16_proper_failG : ∀ zs ∈ Sd16_16_xsM.sublists, zs ≠ Sd16_16_xsM → unorientedCov Sd16_16_pairsG zs = false := by decide +kernel
theorem Sd16_16_noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_d16_16 Sd16_16_goalM s Sd16_16_xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok Sd16_16_rootChecked s hmin (by omega)
  unfold Sd16_16_RootG at hr
  rw [scr_no Sd16_16_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd16_16_cutHit_sound hcut (Sd16_16_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd16_16_SD_eq (by decide +kernel) Sd16_16_ori_ok Sd16_16_cutHitH_sound Sd16_16_checked s hs _ hf.1 (Run.perm hf.2 (Sd16_16_ori_ok h))
theorem Sd16_16_noCircuit : Lower dom_d16_16 roots_d16_16 goalT 9 :=
  noCircuit_gen (cap := 8) (pairs := Sd16_16_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd16_16_proper_failG Sd16_16_noRunFull
theorem low_d16_16 : Lower dom_d16_16 roots_d16_16 goalT 9 := Sd16_16_noCircuit

def dom_d15_14 : Nat := (4611756388245323776 * 18446744073709551616 + 4611756388245323776)
set_option maxRecDepth 100000 in
def roots_d15_14 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d15_14 : List (Nat × Nat) := [((67555025218437360 * 18446744073709551616 + 67555025218437360), 4), ((264913582878960 * 18446744073709551616 + 264913582878960), 12)]
theorem lowT_d15_14 : Lower dom_d27_26 roots_d27_26 (applyMoves isoMv_d15_14 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d27_26
theorem low_d15_14 : Lower dom_d15_14 roots_d15_14 goalT 4 :=
  lower_iso isoMv_d15_14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d15_14

def dom_d11_10 : Nat := (4899991162510656512 * 18446744073709551616 + 4899991162510656512)
set_option maxRecDepth 100000 in
def roots_d11_10 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d11_10 : Lower dom_d11_10 roots_d11_10 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4611756388245323776 * 18446744073709551616 + 4611756388245323776), 58, 62)] (by decide +kernel) (by decide +kernel) low_d15_14

def dom_d34_34 : Nat := (14757395255531667456 * 18446744073709551616 + 14757395255531667456)
set_option maxRecDepth 100000 in
def roots_d34_34 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def isoMv_d34_34 : List (Nat × Nat) := [((67555025218437360 * 18446744073709551616 + 67555025218437360), 4), ((4294901760 * 18446744073709551616 + 4294901760), 16)]
theorem lowT_d34_34 : Lower dom_d18_18 roots_d18_18 (applyMoves isoMv_d34_34 goalT) 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d18_18
theorem low_d34_34 : Lower dom_d34_34 roots_d34_34 goalT 7 :=
  lower_iso isoMv_d34_34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d34_34

def dom_d66_66 : Nat := (14757395258967641292 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d66_66 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d66_66 : Lower dom_d66_66 roots_d66_66 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9838263505978427528 * 18446744073709551616 + 0), 114, 115)] (by decide +kernel) (by decide +kernel) low_d67_67

def dom_d2_2 : Nat := (14757395258967641292 * 18446744073709551616 + 14757395258967641292)
set_option maxRecDepth 100000 in
def roots_d2_2 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd2_2_pairsG : List (Nat × Nat) := [(22, 86), (23, 87), (30, 62), (30, 94), (31, 63), (31, 95), (42, 106), (43, 107), (46, 62), (46, 110), (47, 63), (47, 111), (51, 115), (54, 62), (54, 118), (55, 63), (55, 119), (58, 62), (58, 122), (59, 63), (59, 123), (70, 86), (71, 87), (74, 106), (75, 107), (78, 94), (78, 110), (79, 95), (79, 111), (82, 86), (83, 87), (83, 115), (90, 94), (90, 122), (91, 95), (91, 123), (98, 106), (99, 107), (99, 115), (102, 110), (102, 118), (103, 111), (103, 119), (114, 115), (114, 118), (114, 122)]
set_option maxRecDepth 100000 in
def Sd2_2_r1sG : List Nat := [22, 23, 30, 30, 31, 31, 42, 43, 46, 46, 47, 47, 51, 54, 54, 55, 55, 58, 58, 59, 59, 70, 71, 74, 75, 78, 78, 79, 79, 82, 83, 83, 90, 90, 91, 91, 98, 99, 99, 102, 102, 103, 103, 114, 114, 114]
set_option maxRecDepth 100000 in
def Sd2_2_r2sG : List Nat := [86, 87, 62, 94, 63, 95, 106, 107, 62, 110, 63, 111, 115, 62, 118, 63, 119, 62, 122, 63, 123, 86, 87, 106, 107, 94, 110, 95, 111, 86, 87, 115, 94, 122, 95, 123, 106, 107, 115, 110, 118, 111, 119, 115, 118, 122]
def Sd2_2_mpG : Nat := 2 ^ 46 - 1
set_option maxRecDepth 100000 in
def Sd2_2_pool6G : List Nat := []
def Sd2_2_xsM : List Nat := roots_d2_2.map (· &&& dom_d2_2)
def Sd2_2_goalM : Nat := goalT &&& dom_d2_2
def Sd2_2_NN : Nat → Nat
  | 6 => 3
  | 7 => 5
  | 8 => 1
  | _ => 0
def Sd2_2_dictT : Nat → List Nat
  | 0 => [14757395258967641292, (57421771435671756 * 18446744073709551616 + 57421771435671756), (9838263505978427528 * 18446744073709551616 + 9838263505978427528), (13889313184910721216 * 18446744073709551616 + 13889313184910721216), (14757170082422194176 * 18446744073709551616 + 14757170082422194176), (14757395255531667456 * 18446744073709551616 + 14757395255531667456), (868082074056920076 * 18446744073709551616 + 14757395258967641292), (14699973487531969536 * 18446744073709551616 + 14699973487531969536), (14757395258967641292 * 18446744073709551616 + 0), (9838263505978427528 * 18446744073709551616 + 0), (14699973487531969536 * 18446744073709551616 + 0), (868082074056920076 * 18446744073709551616 + 868082074056920076)]
  | _ => []
def Sd2_2_wireAt (i : Nat) : Nat := (Sd2_2_dictT (i / 64)).getD (i % 64) 0
def Sd2_2_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4, 5], [6, 2, 3, 7, 4, 5, 8], [0, 9, 3, 7, 4, 5]]
  | _ => []
def Sd2_2_stT_L7 : Nat → List (List Nat)
  | 0 => [[0, 2, 3, 7, 4, 5], [2, 3, 10, 7, 4, 5, 8], [11, 2, 7, 4, 5, 8], [9, 3, 7, 4, 5, 8], [0, 2, 3, 7, 4, 5, 8]]
  | _ => []
def Sd2_2_stT_L8 : Nat → List (List Nat)
  | 0 => [[2, 3, 7, 4, 5, 8]]
  | _ => []
def Sd2_2_stT : Nat → Nat → List (List Nat)
  | 6 => Sd2_2_stT_L6
  | 7 => Sd2_2_stT_L7
  | 8 => Sd2_2_stT_L8
  | _ => fun _ => []
def Sd2_2_SS (s j : Nat) : List Nat := ((Sd2_2_stT s (j / 64)).getD (j % 64) []).map Sd2_2_wireAt
def Sd2_2_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd2_2_SS s j).map (fun w => (w, projBit Sd2_2_r1sG w, projBit Sd2_2_r2sG w))
theorem Sd2_2_SD_eq (s j : Nat) :
    Sd2_2_SD s j = (Sd2_2_SS s j).map (fun w => (w, projBit Sd2_2_r1sG w, projBit Sd2_2_r2sG w)) := rfl
def Sd2_2_htAt (s i : Nat) : Nat := hk 0 (Sd2_2_SS s i)
def Sd2_2_BM : Nat → Nat
  | 6 => 5
  | 7 => 8
  | 8 => 2
  | _ => 1
def Sd2_2_btT_L6 : Nat → List Nat
  | 0 => [0, 1, 1, 2, 2]
  | _ => []
def Sd2_2_btT_L7 : Nat → List Nat
  | 0 => [0, 2, 3, 3, 3, 3, 4, 5]
  | _ => []
def Sd2_2_btT_L8 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd2_2_btT : Nat → Nat → List Nat
  | 6 => Sd2_2_btT_L6
  | 7 => Sd2_2_btT_L7
  | 8 => Sd2_2_btT_L8
  | _ => fun _ => []
def Sd2_2_btAt (s b : Nat) : Nat := (Sd2_2_btT s (b / 64)).getD (b % 64) 0
def Sd2_2_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd2_2_htAt s) (Sd2_2_NN s) h1 4 (Sd2_2_btAt s (h1 % Sd2_2_BM s))
def Sd2_2_idx (s : Nat) (zs : List Nat) : Nat := Sd2_2_idxH s (hk 0 zs)
def Sd2_2_hdT : Nat → List (Nat × Nat)
  | 0 => [(2, 0), (0, 0), (4, 0), (3, 0), (1081604, 0), (1048833, 0), (24832, 0), (1065216, 0), (73985, 0), (73984, 0), (24836, 0), (73988, 0), (1048832, 0), (1048836, 0), (24833, 0), (5, 0), (8448, 0), (41217, 0), (1065220, 0), (1081601, 0), (1065217, 0), (1, 0)]
  | _ => []
def Sd2_2_CM : Nat → Nat
  | 5 => 2
  | 6 => 40
  | 7 => 14
  | _ => 1
def Sd2_2_cpT_L5 : Nat → List Nat
  | 0 => [32563116179456, 60670854037505, 110634405593089]
  | _ => []
def Sd2_2_cpT_L6 : Nat → List Nat
  | 0 => [4154819215377, 6575482994696, 3388070625280, 2015961546761, 1499146289157, 2303284871168, 3693803274249, 4220284567552, 1175101636620, 4554092314635, 2766197948419, 2847090737157, 3426175614985, 3972108582924, 2184974565392, 2476486033420, 6681087049737, 110525022211, 3033542688769, 262925975558, 784772562944, 2683589754889, 3205436342287, 2162340593667, 5201754783744, 6899778650117, 2534439845907, 262014828549, 830508040192, 4933686329349, 548822056968, 2919552843781, 5944943050765, 1970496536577, 2385668866049, 4460976799744, 4620477595651, 707258744841, 3216011362324, 4493511950350, 2706136301571, 1595175272462, 1756553805827, 1965567901696, 3546767294482, 4664556716050, 654426112009, 3610264076291, 4385423294483, 2867134466, 2215926890498, 2303835701265, 2333974200322, 4724499480584, 4013990084614, 1855081611264, 4590933639172, 916517748747, 2453310013454, 1096708128771, 1238671753229, 3434600923139, 42415489027, 634279952384]
  | 1 => [1543772635141, 4143990439937, 1832628977677, 2461712318482, 5567753224195, 493530054663, 1015376642048, 2130695028747, 4330770792448, 155147632644, 889493979146, 1447877541889, 2026735271951, 4363070013445]
  | _ => []
def Sd2_2_cpT_L7 : Nat → List Nat
  | 0 => [996894769173, 1203929415701, 11468543229952, 1495810506754, 5635470000149, 19759257026561, 394562240512, 2675495403523, 8667264843777, 15340585418755, 768836370453, 39740047381, 1909542223873, 5607997833216, 12361052323841, 145423138817, 16842361470977, 9847901388802, 2174067277826, 5328264232981, 418551955457, 9930259955713, 12576003063829, 5186322694165, 6249722675201, 13549274333185]
  | _ => []
def Sd2_2_cpT : Nat → Nat → List Nat
  | 5 => Sd2_2_cpT_L5
  | 6 => Sd2_2_cpT_L6
  | 7 => Sd2_2_cpT_L7
  | _ => fun _ => []
def Sd2_2_cbT_L5 : Nat → List Nat
  | 0 => [0, 0, 3]
  | _ => []
def Sd2_2_cbT_L6 : Nat → List Nat
  | 0 => [0, 2, 3, 4, 6, 8, 10, 14, 16, 17, 19, 23, 23, 26, 27, 28, 28, 29, 30, 33, 35, 37, 37, 40, 41, 44, 46, 49, 54, 54, 55, 55, 57, 59, 62, 66, 69, 71, 73, 77, 78]
  | _ => []
def Sd2_2_cbT_L7 : Nat → List Nat
  | 0 => [0, 2, 3, 3, 4, 6, 9, 10, 11, 15, 17, 18, 20, 23, 26]
  | _ => []
def Sd2_2_cbT : Nat → Nat → List Nat
  | 5 => Sd2_2_cbT_L5
  | 6 => Sd2_2_cbT_L6
  | 7 => Sd2_2_cbT_L7
  | _ => fun _ => []
def Sd2_2_cbAt (s b : Nat) : Nat := (Sd2_2_cbT s (b / 64)).getD (b % 64) 0
def Sd2_2_cpAt (s i : Nat) : Nat := (Sd2_2_cpT s (i / 64)).getD (i % 64) 0
def Sd2_2_cvAt (k : Nat) : Nat :=
  let e := (Sd2_2_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd2_2_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d3_3 roots_d3_3 7 s ws hint
  | 1 => checkCutEntry dom_d18_18 roots_d18_18 7 s ws hint
  | 2 => checkCutEntry dom_d11_10 roots_d11_10 5 s ws hint
  | 3 => checkCutEntry dom_d15_14 roots_d15_14 4 s ws hint
  | 4 => checkCutEntry dom_d34_34 roots_d34_34 7 s ws hint
  | 5 => checkCutEntry dom_d66_66 roots_d66_66 5 s ws hint
  | _ => false
def Sd2_2_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd2_2_cpAt s) (fun k => Sd2_2_checkCutByIdx s ws (Sd2_2_cvAt k)) (h1 / Sd2_2_CM s) 12
    (Sd2_2_cbAt s (h1 % Sd2_2_CM s)) (Sd2_2_cbAt s (h1 % Sd2_2_CM s + 1))
def Sd2_2_cutHit (s : Nat) (ws : List Nat) : Bool := Sd2_2_cutHitH s (hk 0 ws) ws
theorem Sd2_2_cutHitH_sound {u ys} (h : Sd2_2_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d2_2 Sd2_2_goalM u ys := by
  unfold Sd2_2_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd2_2_checkCutByIdx u ys (Sd2_2_cvAt k) = true := hk1
  unfold Sd2_2_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d3_3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d18_18 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_10 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d15_14 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d34_34 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d66_66 _ hc
  · contradiction
theorem Sd2_2_cutHit_sound {u ys} (h : Sd2_2_cutHit u ys = true) : ¬ RunD dom_d2_2 Sd2_2_goalM u ys := Sd2_2_cutHitH_sound h
def Sd2_2_symsG : List (List (Nat × Nat)) := [[((67555025218437360 * 18446744073709551616 + 67555025218437360), 4), ((4294901760 * 18446744073709551616 + 4294901760), 16)]]
theorem Sd2_2_symsG_ok : Sd2_2_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d2_2 == dom_d2_2) && (applyMoves ms Sd2_2_goalM == Sd2_2_goalM)) = true := by decide +kernel
def Sd2_2_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd2_2_xsG : List Nat := []
def Sd2_2_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd2_2_symsG cz (hk 0 cz)
def Sd2_2_oriC (zs : List Nat) : List Nat := capply dom_d2_2 Sd2_2_goalM (csel (ckeys Sd2_2_xsG Sd2_2_goalM zs) Sd2_2_netG) zs
def Sd2_2_ori (zs : List Nat) : List Nat := Sd2_2_oriP (Sd2_2_oriC zs)
theorem Sd2_2_ori_ok {u ys} (h : RunD dom_d2_2 Sd2_2_goalM u ys) : RunD dom_d2_2 Sd2_2_goalM u (Sd2_2_ori ys) :=
  pickMin_runD 0 (Sd2_2_oriC ys) (capply_runD (csel (ckeys Sd2_2_xsG Sd2_2_goalM ys) Sd2_2_netG) ys h) Sd2_2_symsG (Sd2_2_oriC ys) (hk 0 (Sd2_2_oriC ys)) Sd2_2_symsG_ok (capply_runD (csel (ckeys Sd2_2_xsG Sd2_2_goalM ys) Sd2_2_netG) ys h)
def Sd2_2_Z (s : Nat) := bar dom_d2_2 Sd2_2_goalM Sd2_2_pairsG Sd2_2_r1sG Sd2_2_r2sG Sd2_2_mpG Sd2_2_SD Sd2_2_SS Sd2_2_NN Sd2_2_htAt Sd2_2_idxH Sd2_2_ori 0 Sd2_2_pool6G Sd2_2_cutHitH s
theorem Sd2_2_z0 : ∀ i, 0 ≤ i → i < 0 → Sd2_2_Z 0 i = true := by omega
theorem Sd2_2_z1 : ∀ i, 0 ≤ i → i < 0 → Sd2_2_Z 1 i = true := by omega
theorem Sd2_2_z2 : ∀ i, 0 ≤ i → i < 0 → Sd2_2_Z 2 i = true := by omega
theorem Sd2_2_z3 : ∀ i, 0 ≤ i → i < 0 → Sd2_2_Z 3 i = true := by omega
theorem Sd2_2_z4 : ∀ i, 0 ≤ i → i < 0 → Sd2_2_Z 4 i = true := by omega
theorem Sd2_2_z5 : ∀ i, 0 ≤ i → i < 0 → Sd2_2_Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd2_2_z6 : ∀ i, 0 ≤ i → i < 3 → Sd2_2_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd2_2_Z 6) 3 0 = true)
theorem Sd2_2_z7_0 : span (Sd2_2_Z 7) 4 0 = true := by decide +kernel
theorem Sd2_2_z7_1 : span (Sd2_2_Z 7) 1 4 = true := by decide +kernel
theorem Sd2_2_z7 : ∀ i, 0 ≤ i → i < 5 → Sd2_2_Z 7 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd2_2_z7_0 i (by omega) (by omega) else span_ok Sd2_2_z7_1 i (by omega) (by omega))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd2_2_z8 : ∀ i, 0 ≤ i → i < 1 → Sd2_2_Z 8 i = true :=
  span_ok (by decide +kernel : span (Sd2_2_Z 8) 1 0 = true)
theorem Sd2_2_checked (s : Nat) (hs : s ≤ 8) : ∀ i < Sd2_2_NN s, Sd2_2_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd2_2_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd2_2_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd2_2_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd2_2_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd2_2_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd2_2_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd2_2_z6 i (Nat.zero_le i) hi
  · exact fun i hi => Sd2_2_z7 i (Nat.zero_le i) hi
  · exact fun i hi => Sd2_2_z8 i (Nat.zero_le i) hi
def Sd2_2_RootG (s : Nat) : Bool :=
  scr dom_d2_2 Sd2_2_goalM s Sd2_2_pool6G Sd2_2_xsM || Sd2_2_cutHit s (Sd2_2_ori Sd2_2_xsM) || found Sd2_2_SS Sd2_2_NN Sd2_2_idx s (Sd2_2_ori Sd2_2_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd2_2_rootChecked : span Sd2_2_RootG 4 5 = true := by decide +kernel
theorem Sd2_2_proper_failG : ∀ zs ∈ Sd2_2_xsM.sublists, zs ≠ Sd2_2_xsM → unorientedCov Sd2_2_pairsG zs = false := by decide +kernel
theorem Sd2_2_noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_d2_2 Sd2_2_goalM s Sd2_2_xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok Sd2_2_rootChecked s hmin (by omega)
  unfold Sd2_2_RootG at hr
  rw [scr_no Sd2_2_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd2_2_cutHit_sound hcut (Sd2_2_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd2_2_SD_eq (by decide +kernel) Sd2_2_ori_ok Sd2_2_cutHitH_sound Sd2_2_checked s hs _ hf.1 (Run.perm hf.2 (Sd2_2_ori_ok h))
theorem Sd2_2_noCircuit : Lower dom_d2_2 roots_d2_2 goalT 9 :=
  noCircuit_gen (cap := 8) (pairs := Sd2_2_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd2_2_proper_failG Sd2_2_noRunFull
theorem low_d2_2 : Lower dom_d2_2 roots_d2_2 goalT 9 := Sd2_2_noCircuit

def dom_d12_12 : Nat := (17294086455919964160 * 18446744073709551616 + 17294086455919964160)
set_option maxRecDepth 100000 in
def roots_d12_12 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d12_12 : List (Nat × Nat) := [((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), ((225176545447116 * 18446744073709551616 + 225176545447116), 14), ((3435973836 * 18446744073709551616 + 3435973836), 30), ((868082074056920076 * 18446744073709551616 + 868082074056920076), 2)]
theorem lowT_d12_12 : Lower dom_d18_18 roots_d18_18 (applyMoves isoMv_d12_12 goalT) 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d18_18
theorem low_d12_12 : Lower dom_d12_12 roots_d12_12 goalT 7 :=
  lower_iso isoMv_d12_12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d12_12

def dom_d4_4 : Nat := (17361641481138401520 * 18446744073709551616 + 17361641481138401520)
set_option maxRecDepth 100000 in
def roots_d4_4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d4_4 : Lower dom_d4_4 roots_d4_4 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((17294086455919964160 * 18446744073709551616 + 17294086455919964160), 54, 62)] (by decide +kernel) (by decide +kernel) low_d12_12

def dom_d36_36 : Nat := (17361641477096079360 * 18446744073709551616 + 17361641477096079360)
set_option maxRecDepth 100000 in
def roots_d36_36 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def isoMv_d36_36 : List (Nat × Nat) := [((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), ((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((4294901760 * 18446744073709551616 + 4294901760), 16)]
theorem lowT_d36_36 : Lower dom_d18_18 roots_d18_18 (applyMoves isoMv_d36_36 goalT) 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d18_18
theorem low_d36_36 : Lower dom_d36_36 roots_d36_36 goalT 7 :=
  lower_iso isoMv_d36_36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d36_36

def dom_d7_6 : Nat := (4629771061636907072 * 18446744073709551616 + 4629771061636907072)
set_option maxRecDepth 100000 in
def roots_d7_6 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_6 : Lower dom_d7_6 roots_d7_6 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4611756388245323776 * 18446744073709551616 + 4611756388245323776), 54, 62)] (by decide +kernel) (by decide +kernel) low_d15_14

def dom_d3_2 : Nat := (4919131752989213764 * 18446744073709551616 + 4919131752989213764)
set_option maxRecDepth 100000 in
def roots_d3_2 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d3_2 : Lower dom_d3_2 roots_d3_2 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4629771061636907072 * 18446744073709551616 + 4629771061636907072), 58, 62)] (by decide +kernel) (by decide +kernel) low_d7_6

def dom_d1_0 : Nat := (6148914691236517205 * 18446744073709551616 + 6148914691236517205)
set_option maxRecDepth 100000 in
def roots_d1_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d1_0 : Lower dom_d1_0 roots_d1_0 goalT 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4919131752989213764 * 18446744073709551616 + 4919131752989213764), 60, 62)] (by decide +kernel) (by decide +kernel) low_d3_2

def dom_d66_64 : Nat := (3689348814741910323 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d66_64 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d66_64 : Lower dom_d66_64 roots_d66_64 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2459565876494606882 * 18446744073709551616 + 0), 84, 85)] (by decide +kernel) (by decide +kernel) low_d67_65

def dom_d72_64 : Nat := (71777214294589695 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d72_64 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d72_64 : Lower dom_d72_64 roots_d72_64 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((71776119077928960 * 18446744073709551616 + 0), 69, 85)] (by decide +kernel) (by decide +kernel) low_d88_80

def dom_d64_64 : Nat := (18446744073709551615 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d64_64 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd64_64_pairsG : List (Nat × Nat) := [(69, 85), (70, 86), (71, 87), (72, 104), (73, 105), (74, 106), (75, 107), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (81, 85), (81, 113), (82, 86), (83, 87), (83, 115), (84, 85), (84, 86), (88, 120), (89, 93), (89, 121), (90, 94), (90, 122), (91, 95), (91, 123), (92, 93), (92, 94), (92, 124), (96, 104), (97, 105), (97, 113), (98, 106), (99, 107), (99, 115), (100, 108), (101, 109), (101, 117), (102, 110), (102, 118), (103, 111), (103, 119), (112, 113), (112, 120), (114, 115), (114, 118), (114, 122), (116, 117), (116, 118), (116, 124)]
set_option maxRecDepth 100000 in
def Sd64_64_r1sG : List Nat := [69, 70, 71, 72, 73, 74, 75, 76, 77, 77, 78, 78, 79, 79, 81, 81, 82, 83, 83, 84, 84, 88, 89, 89, 90, 90, 91, 91, 92, 92, 92, 96, 97, 97, 98, 99, 99, 100, 101, 101, 102, 102, 103, 103, 112, 112, 114, 114, 114, 116, 116, 116]
set_option maxRecDepth 100000 in
def Sd64_64_r2sG : List Nat := [85, 86, 87, 104, 105, 106, 107, 108, 93, 109, 94, 110, 95, 111, 85, 113, 86, 87, 115, 85, 86, 120, 93, 121, 94, 122, 95, 123, 93, 94, 124, 104, 105, 113, 106, 107, 115, 108, 109, 117, 110, 118, 111, 119, 113, 120, 115, 118, 122, 117, 118, 124]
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
  | 5 => 4
  | _ => 1
def Sd64_64_cpT_L5 : Nat → List Nat
  | 0 => [6194834898944, 23546846380032, 21851987378177, 39394351906817, 16873433595906, 52194140749827, 11148766478337]
  | _ => []
def Sd64_64_cpT : Nat → Nat → List Nat
  | 5 => Sd64_64_cpT_L5
  | _ => fun _ => []
def Sd64_64_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 4, 6, 7]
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
  | 0 => checkCutEntry dom_d66_64 roots_d66_64 5 s ws hint
  | 1 => checkCutEntry dom_d66_66 roots_d66_66 5 s ws hint
  | 2 => checkCutEntry dom_d80_80 roots_d80_80 5 s ws hint
  | 3 => checkCutEntry dom_d72_64 roots_d72_64 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d66_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d66_66 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d80_80 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d72_64 _ hc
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

def dom_d8_0 : Nat := (71777214294589695 * 18446744073709551616 + 71777214294589695)
set_option maxRecDepth 100000 in
def roots_d8_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d8_0 : Lower dom_d8_0 roots_d8_0 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((71776119077928960 * 18446744073709551616 + 71776119077928960), 69, 85)] (by decide +kernel) (by decide +kernel) low_d24_16

def dom_d9_8 : Nat := (6124988953138320640 * 18446744073709551616 + 6124988953138320640)
set_option maxRecDepth 100000 in
def roots_d9_8 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d9_8 : Lower dom_d9_8 roots_d9_8 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4899991162510656512 * 18446744073709551616 + 4899991162510656512), 60, 62)] (by decide +kernel) (by decide +kernel) low_d11_10

def dom_d39_38 : Nat := (4629771060558954496 * 18446744073709551616 + 4629771060558954496)
set_option maxRecDepth 100000 in
def roots_d39_38 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def isoMv_d39_38 : List (Nat × Nat) := [((67555025218437360 * 18446744073709551616 + 67555025218437360), 4), ((4294901760 * 18446744073709551616 + 4294901760), 16)]
theorem lowT_d39_38 : Lower dom_d27_26 roots_d27_26 (applyMoves isoMv_d39_38 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d27_26
theorem low_d39_38 : Lower dom_d39_38 roots_d39_38 goalT 4 :=
  lower_iso isoMv_d39_38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d39_38

def dom_d35_34 : Nat := (4919131751843889152 * 18446744073709551616 + 4919131751843889152)
set_option maxRecDepth 100000 in
def roots_d35_34 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d35_34 : Lower dom_d35_34 roots_d35_34 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4629771060558954496 * 18446744073709551616 + 4629771060558954496), 58, 62)] (by decide +kernel) (by decide +kernel) low_d39_38

def dom_d33_32 : Nat := (6148914689804861440 * 18446744073709551616 + 6148914689804861440)
set_option maxRecDepth 100000 in
def roots_d33_32 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d33_32 : Lower dom_d33_32 roots_d33_32 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4919131751843889152 * 18446744073709551616 + 4919131751843889152), 60, 62)] (by decide +kernel) (by decide +kernel) low_d35_34

def dom_d2_0 : Nat := (3689348814741910323 * 18446744073709551616 + 3689348814741910323)
set_option maxRecDepth 100000 in
def roots_d2_0 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d2_0 : Lower dom_d2_0 roots_d2_0 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 84, 85)] (by decide +kernel) (by decide +kernel) low_d3_1

def dom_127 : Nat := (18446744073709551615 * 18446744073709551616 + 18446744073709551615)
set_option maxRecDepth 100000 in
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def S127_pairsG : List (Nat × Nat) := [(21, 85), (22, 86), (23, 87), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (40, 104), (41, 105), (42, 106), (43, 107), (46, 62), (47, 63), (54, 62), (55, 63), (58, 62), (59, 63), (60, 62), (61, 63), (69, 85), (70, 86), (71, 87), (72, 104), (73, 105), (74, 106), (75, 107), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (81, 85), (81, 113), (82, 86), (83, 87), (84, 85), (84, 86), (89, 93), (90, 94), (91, 95), (92, 93), (92, 94), (96, 104), (97, 105), (97, 113), (98, 106), (99, 107), (99, 115), (100, 108), (101, 109), (101, 117), (102, 110), (103, 111), (112, 113), (112, 120), (114, 115), (114, 118), (116, 117), (116, 118)]
set_option maxRecDepth 100000 in
def S127_r1sG : List Nat := [21, 22, 23, 29, 30, 30, 31, 31, 40, 41, 42, 43, 46, 47, 54, 55, 58, 59, 60, 61, 69, 70, 71, 72, 73, 74, 75, 76, 77, 77, 78, 78, 79, 79, 81, 81, 82, 83, 84, 84, 89, 90, 91, 92, 92, 96, 97, 97, 98, 99, 99, 100, 101, 101, 102, 103, 112, 112, 114, 114, 116, 116]
set_option maxRecDepth 100000 in
def S127_r2sG : List Nat := [85, 86, 87, 93, 62, 94, 63, 95, 104, 105, 106, 107, 62, 63, 62, 63, 62, 63, 62, 63, 85, 86, 87, 104, 105, 106, 107, 108, 93, 109, 94, 110, 95, 111, 85, 113, 86, 87, 85, 86, 93, 94, 95, 93, 94, 104, 105, 113, 106, 107, 115, 108, 109, 117, 110, 111, 113, 120, 115, 118, 117, 118]
def S127_mpG : Nat := 2 ^ 62 - 1
set_option maxRecDepth 100000 in
def S127_pool6G : List Nat := [123409249238136, 127776140123734, 123399632279161, 86158073478774, 59576522470262, 91676602624883, 47636814708595, 45269985809769, 98299844915543, 56574339601777, 33407001968214, 91694554376817, 86956703432566, 72745395909480, 25641902423638, 62905708869182]
def S127_xsM : List Nat := roots_127.map (· &&& dom_127)
def S127_goalM : Nat := goalT &&& dom_127
def S127_NN : Nat → Nat
  | 4 => 1
  | 5 => 5
  | 6 => 8
  | 7 => 33
  | 8 => 47
  | 9 => 12
  | 10 => 1
  | _ => 0
def S127_dictT : Nat → List Nat
  | 0 => [(16203951463051821056 * 18446744073709551616 + 0), (16927342153366634496 * 18446744073709551616 + 13889101254044418048), (18374966859414961920 * 18446744073709551616 + 18374966859414961920), (18446744069414584320 * 18446744073709551616 + 18446744069414584320), (18446744073709551615 * 18446744073709551616 + 0), (16927342153366634496 * 18446744073709551616 + 0), (17361641481138401520 * 18446744073709551616 + 17361641481138401520), (16203951463051821056 * 18446744073709551616 + 13889101254044418048), 18446744073709551615, (1519401920342917119 * 18446744073709551616 + 4557642819665133567), (17361641481138401520 * 18446744073709551616 + 0), (12297829382473034410 * 18446744073709551616 + 12297829382473034410), (14757395258967641292 * 18446744073709551616 + 14757395258967641292), (18374966855136706560 * 18446744073709551616 + 18374966855136706560), (18446462603027742720 * 18446744073709551616 + 18374686479671623680), (18446744069414584320 * 18446744073709551616 + 0), (18374966855136706560 * 18446744073709551616 + 0), (13889313184910721216 * 18446744073709551616 + 13835269161514696704), (17361641481138401520 * 18446744073709551616 + 17294086451893370880), (18446462603027742720 * 18446744073709551616 + 18446462603027742720), (16927600444109941482 * 18446744073709551616 + 13889313184910721216), (1085102592571150095 * 18446744073709551616 + 1085102592571150095), (12297829382473034410 * 18446744073709551616 + 0), (4294967295 * 18446744073709551616 + 18446744073709551615), (18422818334185269930 * 18446744073709551616 + 18374966855136706560), (47851479048563370 * 18446744073709551616 + 47851479048563370), (71777218572845055 * 18446744073709551616 + 71777218572845055), (71777214277877760 * 18446744073709551616 + 18446744069414584320), (1085102592571150095 * 18446744073709551616 + 18446744073709551615), (4557430888798830399 * 18446744073709551616 + 4557430888798830399), (71777214294589695 * 18446744073709551616 + 71777214294589695), (13889313184910721216 * 18446744073709551616 + 13889313184910721216), (4294967295 * 18446744073709551616 + 4294967295), (18446744073709551615 * 18446744073709551616 + 18374966855136706560), (18446744069414584320 * 18446744073709551616 + 18374966855136706560), (14757395258967641292 * 18446744073709551616 + 14699973484109365248), (13889313184910721216 * 18446744073709551616 + 0), (18374966859414961920 * 18446744073709551616 + 0), (71777214294589695 * 18446744073709551616 + 18446744073709551615), (6148914691236517205 * 18446744073709551616 + 18446744073709551615)]
  | _ => []
def S127_wireAt (i : Nat) : Nat := (S127_dictT (i / 64)).getD (i % 64) 0
def S127_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4]]
  | _ => []
def S127_stT_L5 : Nat → List (List Nat)
  | 0 => [[5, 1, 6, 2, 3, 4], [7, 1, 2, 3, 4], [8, 1, 6, 2, 3], [9, 6, 2, 3, 4], [1, 10, 2, 3, 4]]
  | _ => []
def S127_stT_L6 : Nat → List (List Nat)
  | 0 => [[11, 12, 6, 13, 14, 15], [11, 12, 6, 16, 14, 3], [1, 6, 2, 3, 4], [11, 17, 18, 13, 19, 3, 4], [20, 10, 2, 19, 3, 4], [8, 20, 6, 2, 19, 3], [11, 12, 18, 13, 19, 15], [11, 12, 18, 16, 19, 3]]
  | _ => []
def S127_stT_L7 : Nat → List (List Nat)
  | 0 => [[8, 21, 22, 12, 2, 19, 3], [23, 11, 12, 6, 13, 19, 4], [12, 6, 13, 24, 19, 3, 4], [23, 22, 12, 6, 2, 19, 3, 4], [8, 22, 12, 6, 13, 19, 3], [11, 12, 18, 13, 19, 3, 4], [25, 26, 12, 6, 19, 3, 4], [27, 11, 12, 6, 2, 19, 3, 4], [23, 11, 12, 6, 13, 19, 15, 4], [28, 22, 12, 6, 2, 19, 3, 4], [29, 11, 10, 2, 19, 3, 4], [20, 6, 2, 19, 3, 4], [26, 11, 12, 6, 19, 15, 4], [8, 29, 11, 6, 2, 19, 3], [8, 30, 22, 12, 6, 19, 3], [8, 11, 31, 10, 2, 19, 3], [22, 31, 10, 2, 19, 3, 4], [8, 32, 22, 12, 6, 2, 19], [8, 26, 11, 12, 6, 19, 3], [26, 22, 12, 6, 19, 3, 4], [11, 12, 6, 13, 19, 15, 33], [8, 22, 31, 6, 2, 19, 3], [11, 12, 6, 13, 19, 15, 34, 4], [11, 35, 6, 13, 19, 3, 4], [12, 6, 2, 24, 19, 3, 4], [11, 12, 6, 16, 19, 3, 33], [28, 11, 31, 2, 19, 3, 4], [11, 12, 6, 13, 14, 3, 4], [8, 32, 30, 11, 12, 6, 19], [32, 30, 22, 12, 6, 19, 4], [8, 11, 12, 6, 13, 19, 15], [22, 12, 6, 13, 19, 15, 4], [28, 11, 31, 10, 2, 19, 3, 4]]
  | _ => []
def S127_stT_L8 : Nat → List (List Nat)
  | 0 => [[11, 36, 31, 6, 2, 19, 3, 4], [8, 21, 11, 12, 2, 19, 3], [32, 22, 12, 6, 2, 19, 4], [22, 12, 6, 37, 2, 19, 3, 4], [11, 12, 6, 13, 2, 19, 15, 4], [38, 11, 12, 6, 2, 19, 3, 4], [39, 12, 6, 2, 19, 3, 4], [8, 32, 11, 12, 6, 2, 19], [8, 11, 12, 6, 37, 2, 19, 3], [26, 11, 12, 6, 2, 19, 3, 4], [11, 12, 6, 37, 2, 19, 15, 3, 4], [8, 30, 11, 12, 6, 19, 3], [26, 11, 12, 6, 13, 19, 3, 4], [30, 11, 12, 6, 19, 15, 3, 4], [30, 22, 12, 6, 19, 3, 4], [11, 12, 6, 13, 19, 3, 4, 33], [8, 11, 12, 6, 13, 19, 3, 4], [11, 31, 10, 2, 19, 3, 4], [11, 12, 6, 13, 19, 15, 4], [32, 11, 12, 6, 37, 2, 19, 4], [8, 11, 31, 6, 2, 19, 3], [32, 30, 11, 12, 6, 19, 4], [26, 11, 12, 6, 19, 3, 4], [22, 31, 6, 2, 19, 3, 4], [8, 21, 11, 12, 2, 19, 3, 4], [8, 11, 12, 6, 13, 2, 19, 3], [22, 12, 6, 13, 2, 19, 3, 4], [23, 11, 12, 6, 2, 19, 3, 4], [8, 32, 11, 12, 6, 2, 19, 4], [29, 11, 6, 2, 19, 3, 4], [23, 11, 12, 6, 2, 19, 15, 3, 4], [11, 12, 6, 16, 2, 19, 3, 4], [11, 12, 6, 16, 13, 19, 3, 4], [22, 12, 10, 6, 2, 19, 3, 4], [8, 30, 11, 12, 6, 19, 3, 4], [11, 12, 6, 16, 2, 19, 15, 3, 4], [22, 12, 6, 13, 19, 3, 4], [8, 11, 31, 6, 2, 19, 3, 4], [8, 11, 12, 10, 6, 2, 19, 3], [28, 11, 12, 10, 6, 2, 19, 3, 4], [8, 11, 12, 6, 13, 19, 3], [22, 12, 6, 2, 19, 15, 3, 4], [28, 11, 12, 6, 2, 19, 3, 4], [11, 12, 6, 13, 37, 19, 3, 4], [8, 11, 12, 6, 2, 19, 15, 3], [21, 22, 12, 2, 19, 3, 4], [8, 22, 12, 6, 2, 19, 3]]
  | _ => []
def S127_stT_L9 : Nat → List (List Nat)
  | 0 => [[8, 11, 12, 6, 2, 19, 3, 4], [11, 12, 10, 6, 2, 19, 3, 4], [11, 12, 6, 2, 19, 15, 3, 4], [32, 11, 12, 6, 2, 19, 4], [11, 31, 6, 2, 19, 3, 4], [30, 11, 12, 6, 19, 3, 4], [21, 11, 12, 2, 19, 3, 4], [11, 12, 6, 13, 19, 3, 4], [11, 12, 6, 37, 2, 19, 3, 4], [22, 12, 6, 2, 19, 3, 4], [8, 11, 12, 6, 2, 19, 3], [11, 12, 6, 13, 2, 19, 3, 4]]
  | _ => []
def S127_stT_L10 : Nat → List (List Nat)
  | 0 => [[11, 12, 6, 2, 19, 3, 4]]
  | _ => []
def S127_stT : Nat → Nat → List (List Nat)
  | 4 => S127_stT_L4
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
  | 4 => 2
  | 5 => 8
  | 6 => 13
  | 7 => 50
  | 8 => 71
  | 9 => 19
  | 10 => 2
  | _ => 1
def S127_btT_L4 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def S127_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 0, 2, 2, 2, 3, 4]
  | _ => []
def S127_btT_L6 : Nat → List Nat
  | 0 => [0, 0, 1, 4, 4, 5, 5, 5, 6, 6, 7, 8, 8]
  | _ => []
def S127_btT_L7 : Nat → List Nat
  | 0 => [0, 0, 0, 2, 2, 3, 5, 5, 8, 9, 9, 9, 10, 10, 11, 12, 12, 12, 13, 13, 14, 15, 15, 15, 15, 16, 17, 18, 18, 19, 21, 21, 22, 22, 22, 22, 24, 24, 24, 24, 27, 28, 29, 30, 31, 32, 33, 33, 33, 33]
  | _ => []
def S127_btT_L8 : Nat → List Nat
  | 0 => [0, 0, 0, 0, 1, 2, 4, 5, 5, 6, 6, 9, 9, 9, 11, 11, 13, 13, 13, 14, 15, 15, 15, 15, 17, 18, 20, 20, 20, 20, 21, 22, 22, 23, 24, 24, 26, 26, 26, 26, 27, 28, 29, 29, 29, 29, 29, 29, 30, 32, 32, 33, 33, 33, 33, 33, 35, 36, 36, 37, 37, 39, 39, 39]
  | 1 => [41, 43, 43, 43, 43, 43, 45]
  | _ => []
def S127_btT_L9 : Nat → List Nat
  | 0 => [0, 1, 1, 1, 1, 1, 1, 2, 5, 5, 6, 6, 6, 6, 7, 7, 8, 11, 11]
  | _ => []
def S127_btT_L10 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def S127_btT : Nat → Nat → List Nat
  | 4 => S127_btT_L4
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
  | 0 => [(928070501125, 0), (15, 0), (653192594180, 0), (1444591330132993, 0), (357564933, 0), (945267409667, 0), (1479703580951553, 0), (2306059579458562, 0), (14, 0), (1360040453, 0), (1360135, 0), (2306059579458560, 0), (1483207656193, 0), (1701919621893, 0), (1393594885, 0), (1108382213, 0), (1409304232705, 0), (1977133073155, 0), (9, 0), (374604291, 0), (374604290, 0), (10, 0), (1310978, 0), (1085701, 0), (1942773334787, 0), (8, 0), (1444234396417, 0), (2032644915969, 0), (1048837, 0), (2032074490625, 0), (1097988, 0), (1699774976, 0), (540935, 0), (1359217152, 0), (1048836, 0), (1775164769025, 0), (1444557144833, 0), (626000389, 0), (1483207639810, 0), (0, 0), (1942773351169, 0), (1108607490, 0), (1410368000, 0), (357564932, 0), (1959953220353, 0), (1081600, 0), (1444217619202, 0), (1483207639808, 0), (1108607491, 0), (1977133073152, 0), (1942773334784, 0), (1925593465600, 0), (894435844, 0), (1108673024, 0), (1483174101761, 0), (262400, 0), (5, 0), (3, 0), (1112572421, 0), (1360137, 0), (1410368002, 0), (57604, 0), (1443103232, 0), (1448133121, 0)]
  | 1 => [(1393607169, 0), (2, 0), (1124164097, 0), (1443922434, 0), (110150145, 0), (1443938817, 0), (1125384705, 0), (554959361, 0), (13, 0), (4, 0), (110379522, 0), (58794497, 0), (24832, 0), (262406, 0), (90371, 0), (73989, 0), (1376272897, 0), (268526080, 0), (110133763, 0), (24837, 0), (1410384385, 0), (1065220, 0), (1376813571, 0), (269763072, 0), (109593089, 0), (1, 0), (1342267906, 0), (41221, 0), (1376512, 0), (1410368003, 0), (1065221, 0), (1310979, 0), (90368, 0), (1327362, 0), (110395904, 0), (73988, 0), (1342202370, 0), (553738753, 0), (1081602, 0), (1342218754, 0), (110133760, 0), (75588097, 0), (1342218753, 0), (1393820161, 0), (42033665, 0), (25256448, 0), (1107386880, 0), (1081603, 0), (1377042945, 0), (1410597378, 0), (1097985, 0), (1107386882, 0), (1443381761, 0), (1327360, 0), (1410597377, 0), (73984, 0), (1343744, 0), (7, 0), (109314560, 0), (1310977, 0), (1448116739, 0), (110395905, 0), (110428673, 0), (41216, 0)]
  | 2 => [(1081605, 0), (1081606, 0), (58810881, 0), (540929, 0), (1377042946, 0), (12, 0), (1327363, 0), (110412289, 0), (1125433857, 0), (1342251521, 0), (75588096, 0), (24836, 0), (1443922432, 0), (6, 0), (110363137, 0), (1376813570, 0), (1360265730, 0), (1342235137, 0), (42033664, 0), (1448116738, 0), (42033666, 0), (1342267905, 0), (1342251522, 0), (110363138, 0), (1376515, 0), (11, 0), (25256450, 0), (1108640256, 0), (110133762, 0), (1376813568, 0), (24834, 0), (1108345349, 0), (1107386883, 0), (110395906, 0), (1448116736, 0), (42017280, 0), (1443922435, 0), (110428674, 0), (110428672, 0), (110379520, 0), (42017282, 0), (1108640258, 0), (24835, 0), (1108673026, 0), (1376513, 0), (75588098, 0), (1376514, 0), (41219, 0), (73986, 0), (1343745, 0), (1343746, 0), (41218, 0), (90369, 0), (90370, 0), (57601, 0), (73985, 0), (1360129, 0), (41217, 0), (73987, 0), (1343747, 0)]
  | _ => []
def S127_CM : Nat → Nat
  | 4 => 4
  | 5 => 18
  | 6 => 68
  | 7 => 414
  | 8 => 401
  | 9 => 26
  | _ => 1
def S127_cpT_L4 : Nat → List Nat
  | 0 => [44394217930752, 44543780913154, 39738200621056, 61966999420928, 2772127580160, 8354523381761, 69033200779266]
  | _ => []
def S127_cpT_L5 : Nat → List Nat
  | 0 => [7072265797640, 5365548515339, 8697943752704, 2591450857474, 8306900271112, 3442990120968, 3848994160640, 7910987857932, 13037228392456, 612153032707, 4901652332554, 5247523946496, 12810952966149, 13477010866178, 1296074211333, 4421045649418, 12086165700621, 14425035505678, 821996683268, 14173273260034, 14271862865928, 12788317224963, 7245873676293, 10056497823744, 2389672132614, 3430901874695, 9675290378244, 3022624325637, 4022786260992, 4060628844553, 6011963834370, 7192207622148, 1396703559685, 5614917844994]
  | _ => []
def S127_cpT_L6 : Nat → List Nat
  | 0 => [3275614322716, 696004706325, 973928136735, 1649431085066, 3532590153783, 176727457811, 2049076101166, 809874948123, 1481297756170, 3430570524707, 312170971161, 589543505930, 1068533940234, 1975924752423, 863019794461, 1490932662280, 1614961639463, 379388493847, 855928930318, 2872542035980, 3556359471133, 3391194529836, 957272424458, 1479795343388, 3345207721988, 3501715095598, 789139095562, 1464696242211, 3691838242856, 2381450379290, 1251782295579, 2767755608083, 3069893345288, 1303906811940, 1339739668492, 1870611415050, 1918289117228, 2349601849354, 3997325787162, 1608517156874, 2934644670472, 1608514535462, 3017304637477, 3220067450896, 241360764948, 983148331031, 1725963960360, 3084012224555, 249851674645, 3899613773882, 920716181508, 1161106161674, 1935366619181, 4057649250363, 430292205593, 916358496266, 2120626864175, 822508716060, 27109883919, 3199357026358, 2543241920563, 2639302950924, 780273582105, 3650924314668]
  | 1 => [725236973594, 3110439026702, 3989442134059, 1598513152010, 2375108591665, 3198146379795, 3416891326468, 3290811465757, 1826146091051, 3884341723179, 491338399770, 465839325196, 1693949558805, 2148211294234, 1018543210523, 412761849865, 2475349835799, 101436096528, 906354491422, 1385344925730, 2484984741928, 530242011144, 149875458066, 270320074774, 3700819689500, 2537558442035, 2571151605812, 369189650453, 3015921303577, 1256027914275, 1322616029194, 2356958724144, 2928922591285, 3652378820665, 1487921152010, 1764226236457, 1783191175210, 2369425113137, 2422077718573, 2502327992370, 1154482700298, 2461920133149, 353924874263, 1744752672797, 4063945424940, 346200997904, 2966117941302, 3687321370653, 2012119236637, 308082638871, 1209651036194, 3633453531192, 630457368586, 1109447802890, 1553829593125, 1159390298145, 462324039690, 941314473994, 1697935261731, 3432108392488, 308136640536, 1020501622816, 1649836621843, 3787090362372]
  | 2 => [140003311633, 965331255325, 977091756044, 2496644513842, 1281702101002, 2735399632924, 3980400394269]
  | _ => []
def S127_cpT_L7_g0 : Nat → List Nat
  | 0 => [57388957787, 87903633509, 663388880997, 119494606949, 448034308226, 535174316143, 48933306452, 194014085175, 305886265369, 675144794181, 87863132233, 93608673353, 588934742055, 31120621596, 237333577872, 455382794361, 610472165511, 141028491309, 249841582182, 381690773574, 180045938754, 396825526342, 572164145212, 35625107534, 89395429409, 127022858250, 479366938708, 272790519850, 382574526537, 164981112960, 101357191252, 195332014218, 190611521607, 195286138940, 196704600153, 357610487961, 658198626334, 41178693673, 102963675247, 667436646468, 138438049831, 441238880351, 528820666459, 625924177943, 223781978212, 515292856341, 257461256248, 299316346946, 408276434985, 427116200007, 619119771682, 258817917001, 153114574858, 130984771690, 524257722522, 571372667017, 342994976800, 225050492956, 240515285102, 258573140038, 288639090722, 431460515948, 106876960807, 459596628063]
  | 1 => [568783667242, 65012039759, 100296753200, 29071704129, 490494558299, 666763722833, 75544657999, 80178970721, 464832430182, 67747315751, 176560406593, 165694472262, 268897681470, 196403396747, 208892526725, 527686565944, 296025849955, 104273870909, 244647854090, 427561844847, 487258521727, 675201351809, 205996687420, 386942238775, 91699937310, 408041750632, 505145262242, 258176319558, 627976044572, 367609446425, 121276006428, 184864604181, 333956644909, 520939700272, 647684882555, 678083362900, 77405945937, 387423010889, 406529704007, 463992324175, 467319128135, 510926389296, 549554225232, 29682499641, 87243096148, 119188815956, 310872375338, 302753054788, 224323633213, 191366561833, 294875496482, 370896994326, 472886804514, 251226423369, 601981845514, 635575730313, 98309570601, 198055297058, 579117711427, 349821730844, 588566167666, 47685435475, 273802854468, 370906366015]
  | 2 => [26341539872, 338540560429, 415432835168, 36023697441, 106613440624, 97936343070, 417213382717, 397523550236, 449878491231, 461112148127, 101817974854, 234064838690, 321287028824, 122346864713, 647023951897, 128110755850, 442976698448, 392715239565, 601144492053, 171366678649, 601920176224, 34017116237, 534540583011, 582070108329, 26786725962, 64065175644, 253384851489, 586879991850, 48040837161, 157290987554, 655265431613, 8475508777, 184895144006, 595401769079, 199955382282, 590573207631, 260675469351, 418323234915, 394764091457, 456998912062, 348516581491, 437645213772, 570492846201, 619036409929, 79751872607, 204325126200, 244605124647, 481079066753, 566364405824, 229471879236, 249844072579, 348770992197, 432063119435, 444427534364, 602306707545, 621798752360, 84372815972, 54671376471, 133846270017, 181457191046, 520094285894, 545080868960, 136914993274, 162891104351]
  | 3 => [528700670073, 558825603151, 577772847246, 181103099982, 592463921180, 659841351854, 25028395049, 314811285546, 384848560282, 499813122145, 505836535875, 68649091164, 85346877468, 132237688952, 305123033141, 637730685047, 477664051234, 488134672516, 190323163166, 242486476910, 265259384871, 501733326901, 97237794889, 281425936485, 364720816257, 385822621775, 378028621880, 41501524038, 469015986246, 545637138526, 596409254001, 605375627434, 145379688478, 308321386528, 663232774284, 341977268290, 356933632025, 527863316501, 647162429461, 152886378567, 303658238046, 228951851041, 520325431461, 152385421422, 404909850780, 616700837972, 628518355000, 385375076507, 113242210418, 351569182842, 228355342381, 312112644164, 409216155711, 550688522313, 333095108638, 103359774781, 112166502479, 328946090018, 552168194066, 275489816645, 626277679237, 303208005697, 335249801304, 377587892346]
  | 4 => [667816689804, 154638942218, 459004772466, 626123341920, 335555395710, 567096246385, 206302347363, 438956982367, 113778819187, 151616094238, 475052179565, 608752107599, 209722802201, 189409722505, 504926306329, 644312072262, 249285181585, 291439640696, 383021219968, 563170115752, 489885466729, 87938301980, 97745698889, 188631679112, 133144772729, 345413976132, 507739439146, 516042915896, 589951598732, 470372909131, 549760925826, 18231066656, 621741735959, 32719962188, 52861272149, 573881253909, 633641238553, 365069336699, 432323362934, 165615697968, 574313201743, 615564640399, 9968812089, 315341930529, 357467422819, 397971226691, 57492897826, 155074166823, 411724349590, 466091442336, 239337275473, 23187095622, 277000552543, 625923653711, 38885326929, 518249971868, 24449056802, 53248262230, 361420423241, 552996503705, 574748229666, 660841431111, 143827009664, 262600982607]
  | 5 => [594535514142, 373500543060, 595356483679, 94696243307, 100567220294, 412430368841, 308015595576, 673386987628, 669856694350, 346102169656, 416142458912, 563488227376, 607541985342, 663051108385, 401042964546, 73928278086, 128314835058, 152396103740, 313488244881, 586782670858, 160013811745, 254235705424, 188272869401, 230352158793, 246151446584, 457487024184, 512147783714, 591222603892, 205694959730, 597159116841, 115136200782, 24464523337, 609025327168, 165846450261, 391431913541, 632885018704, 504361910342, 419433480349, 573802151992, 113820237884, 201840066700, 386774859806, 582963167257, 373865185406, 593510989904, 333298008185, 399730868325, 553135767698, 185363398740, 220281110569, 320516718742, 501032026191, 310430531686, 329169567828, 583385153609, 49834295335, 263712407608, 407235854392, 296242905129, 227719512201, 307107528853, 620992463021, 13984727104, 491664703561]
  | 6 => [35448422441, 273314283647, 179473481821, 444968796316, 620381536316, 164770283590, 528195256425, 60434743363, 371845628015, 65054638145, 631079108678, 451501293686, 618852384880, 192590905445, 634055688237, 122340048930, 270438957203, 358348619809, 605976526973, 55033659481, 197250711580, 422815793251, 566888431658, 85619900458, 421756076190, 340338671728, 595641892885, 38239404112, 404417806446, 410781417482, 627561005077, 132413784153, 151896784974, 585253650531, 147617022007, 532440809514, 504607539260, 671278825582, 269642825738, 318150737989, 502890692650, 32408141899, 103117094985, 230991659049, 342794698823, 411810332756, 55453810772, 124596322349, 352941965345, 642016477212, 57409536073, 118978445414, 616881127503, 355704307816, 371310592149, 583242743892, 114925109328, 197506760760, 515546087588, 112238067782, 144183787590, 656740057121, 111246704731, 352652558420]
  | 7 => [386553217052, 634580107319, 201574383650, 274097832015, 70600228937, 89107071078, 298564452409, 537039929410, 540444983326, 157005709428, 583556792376, 676968857639, 390696992841, 415744458794, 534971088965, 611559407661, 99111338026, 317398122598, 123969536117, 367501901863, 402048417860, 331136630880, 422825558073, 504508776543, 479400362012, 513964572835, 416099074121, 598183510158, 95222366316, 196361650297, 551276773456, 257655963725, 309630926980, 354138128479, 167797981314, 66797240413, 267548753945, 554039115844, 591151169570, 651142627391, 397094944832, 476282552389, 179501531205, 328227291215, 330235838599, 543599951950, 153318916206, 93381001311, 124225585182, 644286316669, 363327389777, 219424227362, 182081617948, 277534539867, 378648461424, 603522793545, 79308849194, 55341416482, 89636864103, 112691773507, 15825895489, 90230489193, 499345653921, 531312279647]
  | _ => []
def S127_cpT_L7_g1 : Nat → List Nat
  | 0 => [123232452636, 220082339947, 482557362255, 615694729388, 330118004764, 461689913413, 512804388921, 78581071966, 171020779651, 237228195983, 293466472476, 19634782275, 43468193822, 469946925112, 215318134818, 244116947009, 436976418904, 644036624455, 262473842730, 536351932534, 599940530283, 19080020034, 328767242308, 13912309823, 673712177208, 23143186501, 277067530318, 322589491328, 97886142527, 577981579345, 126008754210, 575349719106, 455611187256, 641695809606, 653513326620, 16183656508, 372765949986, 574770053238, 638358650987, 98597208173, 156755624040, 544256360473, 372556890168, 403001376837, 561662197861, 80037740640, 82696142947, 209582424133, 503610343456, 383281397820, 594124734494, 667044806723, 118914416701, 541145890889, 571617247253, 204253364285, 323552477312, 571786920074, 502861135953, 520918990919, 140342067326, 160680312960, 233578102868, 275542245504]
  | 1 => [298904977556, 50677743673, 176611065890, 256836829276, 362642604127, 460808650794, 474637860970, 626157355119, 654254145616, 75301716061, 206107771010, 142036959359, 147782500386, 516857004112, 22516727876, 428040323143, 537336742054, 547213475985, 471238377497, 140699435092, 163506159720, 368545628295, 398595194902, 129454702711, 570185875570, 51470598215, 481131167769, 147459211354, 603239350428, 615791657086, 233181282388, 383621857308, 447210455074, 117463974004, 455401996330, 159869566997, 11677859902, 485931352157, 112320970865, 175909568644, 349016293410, 365081854008, 420366975133, 576971014185, 40922972242, 138026483836, 202773561484, 155752267832, 219340865609, 150187016307, 328377499682, 136301248581, 166371524668, 649492037731, 206321549437, 255618121751, 319206719506, 14654636080, 57389809730, 101613305874, 211177242717, 460401147938, 598648422479, 183085760647]
  | 2 => [498336071701, 612167581724, 628853244003, 73314533436, 250271301662, 398495514694, 564678492240, 548484546588, 640545390683, 333010567196, 407787536495, 87399137310, 356265885848, 600886411319, 202261069854, 538840924266, 349031759945, 552876179513, 24306122824, 177391075369, 558677819448, 596700037188, 286128078912, 287115968641, 364163825735, 561401233464, 68534665285, 139589910653, 436117110912, 76822937684, 218523697280, 226766684231, 271146418204, 13973258285, 90224984168, 407108190312, 504211701922, 166136381513, 195141107768, 496904699993, 679697907845, 56251580506, 176736763983, 570431701062, 576149454869, 235032805432, 653736804436, 147918749706, 456681128020, 620810141737, 159900106836, 677137285177, 216220565646, 230891257884, 210358370374, 307770228876, 356434313349, 137384951874, 156767813711, 176354164869, 527813312585, 678320472167, 89364234281, 498666963020]
  | 3 => [605035823253, 134134759499, 667763408935, 679555301415, 60826517572, 585523265681, 128604045430, 192192643179, 204468453424, 248198791241, 615382384811, 645376507945, 168560033894, 156511764609, 347692728415, 33357884, 60351840312, 441818873912, 642681667602, 670914838605, 504832327761, 518490816595, 466323570721, 627066667042, 648168472654, 145942839391, 348794454061, 663317250210, 69795643479, 313910755408, 82573918306, 505483624476, 213834793101, 55013474392, 271310913564, 435776389130, 177166024757, 425226469432, 322907734034, 350918672497, 529602510889, 622167392277, 62800396344, 280383651957, 480609501268, 436805304390, 65534033942, 80448782406, 338488655906, 551112147111, 575623266384, 677219795028, 526137884728, 137077194875, 234489053324, 283153137805, 605863477349, 77518143568, 208412278817, 222501732380, 456430649454, 303951052830, 653003391056, 324437868608]
  | 4 => [106844454981, 655765733444, 131187277919, 174917615689, 572095332374, 438317744156, 366721433633, 176452665401, 248706695241, 37685493839, 213533720647, 228972298261, 553986949264, 556152258588, 347327561879, 569400492050, 629126791236, 151728554012, 287947096159, 249699434642, 619317035092, 93800628330, 254530355342, 23820435527, 191957106793, 643345612949, 362495213664, 394276372588, 160479641711, 242162860060, 134332481609, 166913835126, 230502432875, 480701775952, 295154417753, 484419895329, 183172137002, 403364773929, 408561451129, 190968037386, 7189626941, 91792212016, 425777234078, 285532946503, 531964887101, 82011881493, 199335739470, 310986276980, 534956540027, 149220556834, 383149473888, 54626549816, 314989543524, 362913071175, 33563279429, 100981473390, 75572183124, 610136227906]
  | _ => []
def S127_cpT_L7 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => S127_cpT_L7_g0 (c % 8)
  | 1 => S127_cpT_L7_g1 (c % 8)
  | _ => []
def S127_cpT_L8_g0 : Nat → List Nat
  | 0 => [128303235253, 192389972082, 588091818164, 658405261340, 571309031526, 640378601545, 19111215199, 145655726176, 266910826674, 688444145816, 478793367732, 468554219692, 221953458231, 231233683501, 152139333705, 324304240696, 406324510905, 317945806893, 44338512049, 420296589368, 596831174701, 670834098303, 57921503334, 374818406496, 593270538337, 675853435057, 132347723953, 156764143673, 126442668146, 173897351241, 286311252153, 593322377400, 301260603448, 408564138107, 683822809202, 330203791488, 355104587954, 590663450782, 318605951033, 681331589304, 75288674488, 118950396084, 189992861871, 88982487105, 424851275954, 270172881048, 536788926581, 181579939936, 250588102732, 473157075020, 447523848265, 474511376441, 337300226124, 73796747309, 141219791028, 264949465269, 439651008568, 570503725129, 66400420017, 127988531341, 147630063689, 193648918700, 612378214496, 202397647032]
  | 1 => [27891400799, 192586645625, 243622412361, 623780561073, 699090337888, 217376751795, 263395606700, 395570839648, 459348246585, 546863120562, 151417716809, 245204385837, 593473503404, 45269909559, 162147074126, 564812513336, 141262258221, 154097156268, 615384285368, 309885796472, 322211676280, 542188306489, 148183318649, 520018984982, 638180655177, 372146307117, 138130489526, 397257408696, 605345087602, 461982400693, 480159268920, 50122195036, 578954264615, 183580164169, 225799897161, 340992721074, 443418411180, 576151617592, 183714054217, 549905957040, 185162137717, 656072310965, 281910313062, 262976831561, 27945337012, 203270455351, 625829216438, 690005999705, 299262804013, 470659694775, 695575904438, 64170819698, 627757351086, 569860751417, 165757648969, 536831328313, 647884505207, 353754480732, 506099073119, 522406789216, 575063785644, 586277454006, 556738674727, 287682003036]
  | 2 => [595506036792, 170927259726, 374394126428, 327315947593, 476744908856, 273858822183, 301264732318, 679729102967, 482302492799, 317616881844, 349064462397, 28170649723, 32882098352, 54498295887, 79399092405, 212213104754, 318617223244, 663054844085, 405626093748, 32990298157, 149145780405, 226972008624, 517294850093, 680407335008, 171818352739, 381654925385, 617882124361, 626952044574, 389828902937, 437765341286, 271157625013, 36453613679, 79420784685, 265163243661, 403820576942, 339678789812, 400718495817, 457252601973, 606804770990, 34180300896, 58346438729, 339533103291, 269631160495, 414703550543, 52344717388, 197710577756, 492595380407, 615589478502, 621593231479, 121551913140, 653702004916, 149312372853, 247861608521, 259804037222, 694628974648, 48437788799, 63837503590, 370638979244, 414134829152, 487309770851, 565279326230, 573623173209, 232420999279, 336071753909]
  | 3 => [2377187404, 207089107065, 632599937080, 675971399860, 476475621394, 635026014230, 666551451669, 171206508724, 98775203916, 338358632622, 341871755360, 456858533987, 602160365754, 135429423286, 364167299168, 458440507488, 525395230907, 687153021105, 378918404174, 199761789025, 355711123548, 460565315680, 30040916041, 3795255393, 380966994039, 548813930607, 634943897758, 446214045724, 471114842134, 608885145697, 682934927481, 227171172531, 109437583416, 149453602861, 191298928763, 483032432713, 540861530134, 629890875519, 189511958601, 175064285280, 375231611011, 472289968242, 579024781385, 177971331128, 439036018787, 552779120818, 563534102562, 112113025080, 467958628535, 471223959666, 47163637862, 463240822915, 542036656242, 73201221755, 192308641903, 208105373752, 233006170214, 235275812909, 559233171570, 157143531703, 318407901307, 302752858214, 432738205810, 488771682361]
  | 4 => [91317797044, 229433081929, 662873374742, 49395335225, 325425430601, 473532858552, 531989987417, 598406332492, 89438617692, 119090053304, 412247720113, 328763244589, 27758231613, 80299229298, 411185447033, 610940551354, 85377089657, 481994408113, 554259382452, 424764702822, 513267662971, 598379200585, 397293518979, 490578378937, 39471087708, 91795030071, 372695957681, 227459792952, 252360589470, 493285867634, 187787378733, 578587590841, 135869104220, 179166642307, 322107277470, 35755262130, 107485069334, 135524778029, 275158990962, 589249904719, 614150701237, 268720996469, 344779849801, 561222910073, 199328661577, 334334787764, 662017212593, 218894303334, 229845172402, 683897389237, 672037798062, 566323052589, 99653648569, 146531483704, 653035175981, 83502891100, 120385110034, 444119122078, 514473263177, 216237080756, 286487085148, 516055236663, 610465611849, 116091912303]
  | 5 => [461443760308, 189495705657, 512640286905, 612047585325, 75482529909, 207141797964, 278690594998, 287869960306, 249689735246, 158852055137, 471651385471, 294513410233, 404244922433, 506280804469, 568931909728, 450957213721, 536301142072, 568049401983, 66181988532, 86489235512, 592992927861, 624466395256, 236239585325, 496650747977, 695343710264, 656303521972, 473040158901, 592643096649, 56049664057, 106679762978, 277073625269, 611219800247, 282548371583, 629820031049, 108431933598, 527672279212, 631402004556, 178178621598, 250520928437, 264553693240, 289454489774, 301430669431, 605033529531, 615681491116, 9638576300, 621433782413, 197827362996, 260894228664, 359201177774, 431014019186, 476351627309, 198801883318, 174356693020, 254453743689, 381873750046, 383840157816, 124872097903, 99508486223, 294367658080, 611997515849, 615077576823, 406174498889, 136747548844, 163522543797]
  | 6 => [518669533257, 481213022382, 685526089908, 470831792312, 616999682150, 416309379189, 531331088567, 549734187180, 164926980213, 244235698268, 43939856560, 585209151664, 634352173101, 64829849657, 645974327476, 420544687, 331607310508, 473851428920, 600855150771, 641405485151, 696733991003, 45916553347, 319320293449, 441818874038, 211519471793, 249715621987, 593973018697, 354377203730, 30631395401, 541999366240, 556957433953, 613813715131, 32213368952, 122820493414, 307304464441, 301430407224, 323721167030, 403296813167, 574309924981, 666913931294, 568927846582, 668789374998, 332949749946, 420408721464, 497384751232, 668495904860, 684153831480, 485786910777, 317392552015, 348760899680, 360934015049, 368079667245, 12808880201, 172655640672, 256425787575, 289350877241, 614704808009, 626647236710, 676415996031, 173666074806, 325758877769, 430680703078, 432130425013, 589543112827]
  | 7 => [41810526389, 306867404818, 326172475575, 125151346802, 387949199538, 495672098855, 599264198767, 656250372279, 649091416094, 216874025143, 318112137261, 637068050606, 255442092163, 329328033870, 414510153773, 660135936055, 351434440818, 308037419125, 358005014707, 432841097281, 112899063927, 506195280055, 108134662240, 380288434233, 487462338732, 65109098673, 151765516310, 646001655966, 17929666687, 129009123373, 476280782921, 516296802349, 683688526008, 104641790079, 258069889141, 206992572507, 345855426582, 354467905653, 195126296756, 614092964024, 559151841391, 45262635122, 690534219952, 370788860089, 3030122672, 167801782302, 304303833208, 476867199033, 107746754662, 370785976393, 68966875253, 162844967001, 350458871927, 116366901367, 365130285112, 437170995319, 599614095415, 689587748960, 142689042528, 695606444077, 313281675320, 338108219470, 516265869368, 617950740600]
  | _ => []
def S127_cpT_L8_g1 : Nat → List Nat
  | 0 => [264678473900, 467662667948, 7399997563, 352533413990, 459745132696, 543194742840, 568095539302, 570365181997, 95409209467, 406375628855, 288279625842, 534204252344, 502367977517, 637842227302, 46813020338, 294801375413, 424876638281, 585737502822, 660514799689, 285505683484, 689728913469, 417382334520, 488891285685, 170181918834, 683095556270, 513374683192, 415388598386, 487129022638, 386942763065, 163926442112, 483152494648, 508053291105, 575881150587, 68606296243, 482935111791, 228237377713, 260487446647, 577799979105, 654713159794, 669658185784, 29461905531, 148551368760, 522876747821, 85958787199, 335822913723, 586842046587, 600472551497, 20126826610, 261741740077, 407882760364, 521722396748, 104235335801, 110139670705, 587930861742, 610248360050, 605091922078, 175382003785, 355346350257, 259298951352, 581315788896, 547174219833, 699811823713, 258236678265, 532729102392]
  | 1 => [329045639352, 348733374578, 374270066809, 150435856564, 659123536056, 338387468468, 204465766502, 462834499701, 146641649698, 184877514872, 219747188920, 238445068468, 418487992439, 531348258912, 28598337632, 550206111921, 627746275424, 4637327459, 281096159308, 307826130999, 360347009097, 412560392226, 441620103288, 3687973041, 53453324344, 115772227704, 164195074222, 395722948665, 46379892809, 509068443832, 491715297391, 642886271072, 231630635135, 571328954413, 103976599733, 144423518305, 224051331193, 342245245024, 128819134498, 368087793849, 550074908745, 455864156199, 172497764532, 317463658681, 37056872493, 218114752643, 247522525263, 693407383730, 152215486583, 258498756788, 611965927489, 5903286450, 80680583241, 640713818296, 626649006137, 203660460105, 320128745571, 353332035704, 558816297052, 402285461683, 168890728629, 440044159096, 542394941568, 642185822382]
  | 2 => [102247956599, 677440651360, 596375371955, 174690730080, 289677508707, 489663692902, 660238762161, 431829745720, 248541020344, 291259482208, 448455704673, 211737378894, 539383431320, 16604463126, 271337390136, 60117418062, 143618211897, 238501822578, 398228324441, 458641506490, 638930518071, 501515747508, 209308352568, 318190059612, 271854993507, 396002197635, 692602077257, 53340143796, 94455070843, 491994546290, 383418040500, 588962988087, 365720764489, 86213066807, 211295141945, 405181694124, 628624720052, 684955336749, 125810507832, 257919942838, 685361004599, 182205415469, 19702153395, 263360610424, 149266104376, 89448841395, 46565490761, 118165405881, 198416728137, 47178711105, 233362948276, 253670195256, 399859974199, 531880476728, 638986944633, 650214506619, 495852322861, 555728633895, 696023384120, 162823274518, 52978712615, 223230623801, 548163616920, 167965491327]
  | 3 => [280230690872, 511348965561, 590449148087, 639000903807, 404008665266, 211460686003, 352231358640, 678343934009, 90025361465, 316113485955, 678458359991, 72415445175, 194945679518, 201559834700, 412105834610, 421978046640, 417701888181, 421361156216, 431734652984, 444650618941, 503792926851, 296489386023, 686523809906, 563349946464, 635981135929, 61854974134, 77626540128, 516528144566, 251038859320, 164338663520, 451833167967, 266689445967, 461548617824, 515206742092, 70922076262, 460953223223, 266351476833, 298546823343, 330703503541, 525283295410, 567286431920, 685272793144, 375309205627, 612511056055, 82508709966, 117732147257, 307012567159, 374246932601, 213724495983, 431460253881, 445055893627, 626481561777, 47394062391, 398743568511, 559130476675, 248746213478, 655122825330, 155088650360, 300887769229, 335757443195, 137200533618, 442836123750, 517274927225, 305859133621]
  | 4 => [136138260501, 441032769667, 109892599989, 206947221618, 416896581731, 537025118322, 686239449219, 1656422531, 82061492281, 105121120376, 97648771186, 548442865836, 188703965281, 201519136888, 30646337716, 587589681208, 238653735004, 290977677443, 382793875553, 687622783078, 386970026098, 484573511759, 594869026894, 156554952889, 498899746892, 507482472630, 121913540630, 226301640889, 471478763637, 104380694642, 518345064628, 552300642396]
  | _ => []
def S127_cpT_L8 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => S127_cpT_L8_g0 (c % 8)
  | 1 => S127_cpT_L8_g1 (c % 8)
  | _ => []
def S127_cpT_L9 : Nat → List Nat
  | 0 => [1800383627353, 923347714087, 2669571211329, 3279297773657, 5663034835009, 9020309504073, 10552426758209, 7193011617881, 1974210003017, 8349172301889, 2315667570761, 2614944464935, 6811416723495, 7594920116289, 9969517199449, 6179946496039, 5239709237337, 6117303058521, 7297537998905, 783273295961, 2590545543241, 7567582625831, 2840116133953, 3739406762023, 8245046345817, 10357188591705, 759050666041, 3017996501048, 6897507237927, 7210873192504, 5507293184089, 9421448675417, 822856450087, 4510059790375, 5226160783399, 763357626457, 8038111379495, 8616801075239, 10221325975609, 10643669844033, 623633104953, 3903679365159, 1457867718745, 4223745785895, 2209162264641, 8904950349863, 9379790061657, 10483514343480, 443010711641, 1986630189121, 8670628610113]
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
  | 0 => [0, 2, 4, 6, 7]
  | _ => []
def S127_cbT_L5 : Nat → List Nat
  | 0 => [0, 1, 1, 3, 4, 5, 9, 9, 14, 18, 21, 22, 23, 24, 27, 27, 28, 32, 34]
  | _ => []
def S127_cbT_L6 : Nat → List Nat
  | 0 => [0, 1, 2, 4, 5, 7, 10, 14, 17, 21, 22, 24, 24, 26, 27, 29, 30, 33, 33, 38, 39, 41, 43, 44, 47, 48, 48, 50, 54, 57, 58, 60, 62, 64, 67, 71, 72, 74, 75, 78, 79, 80, 81, 84, 85, 86, 89, 91, 93, 98, 104, 104, 106, 109, 112, 113, 116, 118, 119, 120, 124, 125, 126, 128]
  | 1 => [129, 132, 132, 134, 135]
  | _ => []
def S127_cbT_L7 : Nat → List Nat
  | 0 => [0, 2, 3, 4, 6, 10, 13, 16, 17, 20, 23, 23, 24, 26, 27, 29, 30, 32, 32, 32, 34, 37, 38, 40, 44, 44, 46, 51, 52, 53, 54, 55, 56, 57, 57, 62, 65, 66, 66, 67, 70, 73, 75, 77, 80, 81, 86, 86, 88, 91, 93, 94, 100, 101, 107, 107, 111, 112, 113, 115, 115, 117, 120, 120]
  | 1 => [123, 125, 125, 128, 128, 131, 132, 132, 133, 135, 138, 141, 143, 145, 147, 149, 152, 156, 159, 162, 164, 166, 168, 172, 172, 177, 182, 184, 185, 188, 190, 195, 198, 203, 208, 209, 210, 211, 214, 218, 219, 223, 224, 227, 227, 227, 228, 231, 233, 235, 237, 239, 240, 242, 246, 247, 248, 248, 251, 253, 257, 257, 260, 262]
  | 2 => [263, 264, 265, 268, 269, 271, 271, 272, 275, 276, 277, 280, 285, 287, 289, 289, 292, 293, 295, 297, 297, 298, 302, 305, 306, 307, 310, 312, 318, 321, 323, 326, 328, 329, 333, 334, 335, 337, 340, 341, 342, 348, 350, 351, 353, 356, 357, 357, 359, 363, 365, 368, 372, 375, 378, 379, 381, 382, 384, 386, 389, 391, 393, 395]
  | 3 => [397, 399, 400, 401, 402, 403, 405, 407, 409, 411, 415, 418, 420, 422, 424, 425, 429, 430, 434, 435, 435, 437, 440, 443, 445, 446, 448, 450, 450, 451, 452, 457, 460, 464, 465, 465, 466, 466, 466, 467, 467, 468, 469, 472, 472, 474, 476, 479, 480, 482, 483, 488, 488, 490, 494, 495, 498, 498, 499, 500, 503, 504, 505, 508]
  | 4 => [512, 516, 519, 523, 526, 530, 531, 531, 533, 534, 534, 535, 536, 537, 537, 540, 542, 543, 544, 547, 551, 554, 556, 557, 561, 564, 564, 564, 567, 570, 570, 572, 574, 577, 577, 582, 585, 587, 590, 594, 595, 599, 601, 603, 603, 603, 603, 606, 609, 611, 612, 612, 614, 620, 623, 625, 627, 629, 630, 633, 639, 643, 647, 649]
  | 5 => [651, 654, 656, 656, 656, 658, 662, 666, 669, 673, 677, 681, 685, 685, 687, 687, 690, 692, 692, 694, 697, 700, 702, 705, 705, 708, 710, 712, 716, 717, 719, 720, 721, 724, 726, 729, 732, 733, 734, 736, 737, 737, 740, 742, 742, 746, 748, 749, 749, 750, 753, 756, 757, 761, 761, 765, 767, 767, 768, 769, 770, 773, 774, 775]
  | 6 => [777, 782, 785, 785, 787, 789, 791, 791, 791, 793, 794, 796, 796, 798, 801, 802, 804, 807, 808, 810, 810, 811, 813, 817, 819, 819, 819, 822, 824, 826, 826]
  | _ => []
def S127_cbT_L8 : Nat → List Nat
  | 0 => [0, 1, 2, 4, 5, 6, 10, 11, 12, 14, 17, 18, 21, 22, 26, 28, 28, 28, 30, 32, 35, 38, 40, 43, 45, 47, 50, 52, 53, 58, 58, 63, 64, 69, 74, 77, 78, 80, 83, 86, 88, 89, 90, 93, 95, 97, 102, 104, 106, 107, 108, 109, 110, 112, 113, 113, 115, 117, 118, 121, 126, 127, 128, 129]
  | 1 => [131, 133, 136, 137, 137, 139, 140, 146, 147, 147, 149, 151, 152, 153, 153, 153, 155, 155, 156, 158, 159, 161, 161, 163, 167, 170, 172, 175, 177, 179, 183, 183, 188, 190, 192, 196, 199, 200, 203, 205, 207, 210, 211, 214, 215, 219, 223, 224, 227, 230, 231, 235, 239, 242, 245, 250, 251, 253, 256, 259, 259, 264, 264, 265]
  | 2 => [267, 268, 272, 275, 278, 278, 280, 283, 286, 288, 289, 291, 292, 297, 300, 303, 306, 307, 308, 309, 311, 315, 317, 319, 321, 324, 328, 329, 329, 331, 333, 335, 338, 342, 345, 346, 348, 349, 351, 352, 354, 355, 357, 357, 363, 364, 366, 371, 372, 372, 376, 377, 379, 381, 382, 385, 385, 387, 389, 389, 390, 392, 394, 397]
  | 3 => [399, 400, 405, 407, 408, 411, 412, 416, 416, 419, 420, 422, 424, 426, 431, 432, 432, 433, 433, 436, 443, 443, 448, 451, 456, 457, 457, 460, 460, 461, 464, 465, 466, 468, 469, 470, 473, 476, 480, 481, 483, 485, 485, 486, 488, 489, 491, 491, 492, 496, 498, 501, 502, 506, 507, 508, 508, 510, 512, 512, 513, 514, 515, 516]
  | 4 => [520, 522, 524, 526, 528, 528, 531, 533, 535, 537, 538, 540, 541, 545, 547, 548, 552, 553, 555, 559, 563, 564, 567, 568, 570, 572, 574, 576, 579, 581, 582, 584, 589, 590, 590, 592, 593, 595, 599, 604, 606, 607, 608, 610, 614, 617, 617, 618, 620, 620, 623, 624, 626, 627, 630, 631, 635, 636, 638, 640, 642, 643, 644, 647]
  | 5 => [648, 651, 652, 653, 655, 657, 658, 661, 662, 664, 664, 664, 667, 667, 670, 672, 673, 678, 681, 682, 683, 684, 685, 686, 689, 689, 694, 696, 699, 700, 703, 708, 709, 712, 715, 717, 720, 723, 723, 725, 727, 729, 732, 733, 735, 738, 740, 741, 746, 746, 748, 751, 752, 756, 759, 760, 761, 764, 764, 767, 768, 770, 773, 775]
  | 6 => [776, 778, 779, 780, 782, 782, 782, 784, 788, 788, 790, 791, 792, 793, 794, 797, 798, 800]
  | _ => []
def S127_cbT_L9 : Nat → List Nat
  | 0 => [0, 1, 3, 7, 8, 10, 12, 14, 15, 16, 16, 18, 19, 22, 22, 22, 26, 30, 31, 32, 35, 36, 40, 42, 44, 48, 51]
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
  | 0 => checkCutEntry dom_d1_1 roots_d1_1 9 s ws hint
  | 1 => checkCutEntry dom_d16_16 roots_d16_16 9 s ws hint
  | 2 => checkCutEntry dom_d2_2 roots_d2_2 9 s ws hint
  | 3 => checkCutEntry dom_d4_4 roots_d4_4 8 s ws hint
  | 4 => checkCutEntry dom_d12_12 roots_d12_12 7 s ws hint
  | 5 => checkCutEntry dom_d36_36 roots_d36_36 7 s ws hint
  | 6 => checkCutEntry dom_d1_0 roots_d1_0 7 s ws hint
  | 7 => checkCutEntry dom_d64_64 roots_d64_64 7 s ws hint
  | 8 => checkCutEntry dom_d7_6 roots_d7_6 5 s ws hint
  | 9 => checkCutEntry dom_d8_0 roots_d8_0 6 s ws hint
  | 10 => checkCutEntry dom_d72_64 roots_d72_64 5 s ws hint
  | 11 => checkCutEntry dom_d9_8 roots_d9_8 6 s ws hint
  | 12 => checkCutEntry dom_d33_32 roots_d33_32 6 s ws hint
  | 13 => checkCutEntry dom_d2_0 roots_d2_0 6 s ws hint
  | 14 => checkCutEntry dom_d88_80 roots_d88_80 4 s ws hint
  | 15 => checkCutEntry dom_d19_19 roots_d19_19 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d1_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d16_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d2_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d12_12 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d36_36 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d1_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d64_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_6 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d8_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d72_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d9_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d33_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d2_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d88_80 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_19 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S127_z4 : ∀ i, 0 ≤ i → i < 1 → S127_Z 4 i = true :=
  span_ok (by decide +kernel : span (S127_Z 4) 1 0 = true)
theorem S127_z5_0 : span (S127_Z 5) 4 0 = true := by decide +kernel
theorem S127_z5_1 : span (S127_Z 5) 1 4 = true := by decide +kernel
theorem S127_z5 : ∀ i, 0 ≤ i → i < 5 → S127_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok S127_z5_0 i (by omega) (by omega) else span_ok S127_z5_1 i (by omega) (by omega))
theorem S127_z6_0 : span (S127_Z 6) 4 0 = true := by decide +kernel
theorem S127_z6_1 : span (S127_Z 6) 4 4 = true := by decide +kernel
theorem S127_z6 : ∀ i, 0 ≤ i → i < 8 → S127_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok S127_z6_0 i (by omega) (by omega) else span_ok S127_z6_1 i (by omega) (by omega))
theorem S127_z7_0 : span (S127_Z 7) 4 0 = true := by decide +kernel
theorem S127_z7_1 : span (S127_Z 7) 4 4 = true := by decide +kernel
theorem S127_z7_2 : span (S127_Z 7) 4 8 = true := by decide +kernel
theorem S127_z7_3 : span (S127_Z 7) 4 12 = true := by decide +kernel
theorem S127_z7_4 : span (S127_Z 7) 4 16 = true := by decide +kernel
theorem S127_z7_5 : span (S127_Z 7) 4 20 = true := by decide +kernel
theorem S127_z7_6 : span (S127_Z 7) 4 24 = true := by decide +kernel
theorem S127_z7_7 : span (S127_Z 7) 4 28 = true := by decide +kernel
theorem S127_z7_8 : span (S127_Z 7) 1 32 = true := by decide +kernel
theorem S127_z7 : ∀ i, 0 ≤ i → i < 33 → S127_Z 7 i = true := fun i _ hi =>
  (if h0 : i < 16 then (if h1 : i < 8 then (if h2 : i < 4 then span_ok S127_z7_0 i (by omega) (by omega) else span_ok S127_z7_1 i (by omega) (by omega)) else (if h2 : i < 12 then span_ok S127_z7_2 i (by omega) (by omega) else span_ok S127_z7_3 i (by omega) (by omega))) else (if h1 : i < 24 then (if h2 : i < 20 then span_ok S127_z7_4 i (by omega) (by omega) else span_ok S127_z7_5 i (by omega) (by omega)) else (if h2 : i < 28 then span_ok S127_z7_6 i (by omega) (by omega) else (if h3 : i < 32 then span_ok S127_z7_7 i (by omega) (by omega) else span_ok S127_z7_8 i (by omega) (by omega)))))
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
theorem S127_z8_11 : span (S127_Z 8) 3 44 = true := by decide +kernel
theorem S127_z8 : ∀ i, 0 ≤ i → i < 47 → S127_Z 8 i = true := fun i _ hi =>
  (if h0 : i < 24 then (if h1 : i < 12 then (if h2 : i < 4 then span_ok S127_z8_0 i (by omega) (by omega) else (if h3 : i < 8 then span_ok S127_z8_1 i (by omega) (by omega) else span_ok S127_z8_2 i (by omega) (by omega))) else (if h2 : i < 16 then span_ok S127_z8_3 i (by omega) (by omega) else (if h3 : i < 20 then span_ok S127_z8_4 i (by omega) (by omega) else span_ok S127_z8_5 i (by omega) (by omega)))) else (if h1 : i < 36 then (if h2 : i < 28 then span_ok S127_z8_6 i (by omega) (by omega) else (if h3 : i < 32 then span_ok S127_z8_7 i (by omega) (by omega) else span_ok S127_z8_8 i (by omega) (by omega))) else (if h2 : i < 40 then span_ok S127_z8_9 i (by omega) (by omega) else (if h3 : i < 44 then span_ok S127_z8_10 i (by omega) (by omega) else span_ok S127_z8_11 i (by omega) (by omega)))))
theorem S127_z9_0 : span (S127_Z 9) 4 0 = true := by decide +kernel
theorem S127_z9_1 : span (S127_Z 9) 4 4 = true := by decide +kernel
theorem S127_z9_2 : span (S127_Z 9) 4 8 = true := by decide +kernel
theorem S127_z9 : ∀ i, 0 ≤ i → i < 12 → S127_Z 9 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok S127_z9_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok S127_z9_1 i (by omega) (by omega) else span_ok S127_z9_2 i (by omega) (by omega)))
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
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_103801__k11_aux

theorem PEqualNP.Outside.V_meta_103801__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340173308474095070028915073446370607104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340173308474095070028915073446370607104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_103801__k11_aux.upper, PEqualNP.Outside.V_meta_103801__k11_aux.lower⟩
