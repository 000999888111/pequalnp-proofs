import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100443__k11_aux

def tabT : ℕ := 0xffffffffffffffff * 2 ^ 64 + 0xfffefffaffecf000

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

def dom_d83_0 : Nat := 18764712120593
set_option maxRecDepth 100000 in
def roots_d83_0 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def Sd83_0_pairsG : List (Nat × Nat) := [(4, 12), (4, 36), (8, 12), (8, 40), (32, 36), (32, 40)]
set_option maxRecDepth 100000 in
def Sd83_0_r1sG : List Nat := [4, 4, 8, 8, 32, 32]
set_option maxRecDepth 100000 in
def Sd83_0_r2sG : List Nat := [12, 36, 12, 40, 36, 40]
def Sd83_0_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd83_0_pool6G : List Nat := []
def Sd83_0_xsM : List Nat := roots_d83_0.map (· &&& dom_d83_0)
def Sd83_0_goalM : Nat := goalT &&& dom_d83_0
def Sd83_0_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd83_0_dictT : Nat → List Nat
  | 0 => [17660905525264, 18691697676544, 18764712116224]
  | _ => []
def Sd83_0_wireAt (i : Nat) : Nat := (Sd83_0_dictT (i / 64)).getD (i % 64) 0
def Sd83_0_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd83_0_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd83_0_stT : Nat → Nat → List (List Nat)
  | 2 => Sd83_0_stT_L2
  | 3 => Sd83_0_stT_L3
  | _ => fun _ => []
def Sd83_0_SS (s j : Nat) : List Nat := ((Sd83_0_stT s (j / 64)).getD (j % 64) []).map Sd83_0_wireAt
def Sd83_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd83_0_SS s j).map (fun w => (w, projBit Sd83_0_r1sG w, projBit Sd83_0_r2sG w))
theorem Sd83_0_SD_eq (s j : Nat) :
    Sd83_0_SD s j = (Sd83_0_SS s j).map (fun w => (w, projBit Sd83_0_r1sG w, projBit Sd83_0_r2sG w)) := rfl
def Sd83_0_htAt (s i : Nat) : Nat := hk 0 (Sd83_0_SS s i)
def Sd83_0_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd83_0_btT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd83_0_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd83_0_btT : Nat → Nat → List Nat
  | 2 => Sd83_0_btT_L2
  | 3 => Sd83_0_btT_L3
  | _ => fun _ => []
def Sd83_0_btAt (s b : Nat) : Nat := (Sd83_0_btT s (b / 64)).getD (b % 64) 0
def Sd83_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd83_0_htAt s) (Sd83_0_NN s) h1 4 (Sd83_0_btAt s (h1 % Sd83_0_BM s))
def Sd83_0_idx (s : Nat) (zs : List Nat) : Nat := Sd83_0_idxH s (hk 0 zs)
def Sd83_0_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd83_0_CM : Nat → Nat
  | _ => 1
def Sd83_0_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd83_0_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd83_0_cbAt (s b : Nat) : Nat := (Sd83_0_cbT s (b / 64)).getD (b % 64) 0
def Sd83_0_cpAt (s i : Nat) : Nat := (Sd83_0_cpT s (i / 64)).getD (i % 64) 0
def Sd83_0_cvAt (k : Nat) : Nat :=
  let e := (Sd83_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd83_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd83_0_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd83_0_cpAt s) (fun k => Sd83_0_checkCutByIdx s ws (Sd83_0_cvAt k)) (h1 / Sd83_0_CM s) 12
    (Sd83_0_cbAt s (h1 % Sd83_0_CM s)) (Sd83_0_cbAt s (h1 % Sd83_0_CM s + 1))
def Sd83_0_cutHit (s : Nat) (ws : List Nat) : Bool := Sd83_0_cutHitH s (hk 0 ws) ws
theorem Sd83_0_cutHitH_sound {u ys} (h : Sd83_0_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d83_0 Sd83_0_goalM u ys := by
  unfold Sd83_0_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd83_0_checkCutByIdx u ys (Sd83_0_cvAt k) = true := hk1
  unfold Sd83_0_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd83_0_cutHit_sound {u ys} (h : Sd83_0_cutHit u ys = true) : ¬ RunD dom_d83_0 Sd83_0_goalM u ys := Sd83_0_cutHitH_sound h
def Sd83_0_symsG : List (List (Nat × Nat)) := []
theorem Sd83_0_symsG_ok : Sd83_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d83_0 == dom_d83_0) && (applyMoves ms Sd83_0_goalM == Sd83_0_goalM)) = true := by decide +kernel
def Sd83_0_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (67555025218437360 * 18446744073709551616 + 67555025218437360), 4), (1, 2, (4278255360 * 18446744073709551616 + 4278255360), 24), (0, 1, (67555025218437360 * 18446744073709551616 + 67555025218437360), 4)]
set_option maxRecDepth 100000 in
def Sd83_0_xsG : List Nat := [17660905525264, 18691697676544, 18764712116224]
def Sd83_0_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd83_0_symsG cz (hk 0 cz)
def Sd83_0_oriC (zs : List Nat) : List Nat := capply dom_d83_0 Sd83_0_goalM (csel (ckeys Sd83_0_xsG Sd83_0_goalM zs) Sd83_0_netG) zs
def Sd83_0_ori (zs : List Nat) : List Nat := Sd83_0_oriP (Sd83_0_oriC zs)
theorem Sd83_0_ori_ok {u ys} (h : RunD dom_d83_0 Sd83_0_goalM u ys) : RunD dom_d83_0 Sd83_0_goalM u (Sd83_0_ori ys) :=
  pickMin_runD 0 (Sd83_0_oriC ys) (capply_runD (csel (ckeys Sd83_0_xsG Sd83_0_goalM ys) Sd83_0_netG) ys h) Sd83_0_symsG (Sd83_0_oriC ys) (hk 0 (Sd83_0_oriC ys)) Sd83_0_symsG_ok (capply_runD (csel (ckeys Sd83_0_xsG Sd83_0_goalM ys) Sd83_0_netG) ys h)
def Sd83_0_Z (s : Nat) := bar dom_d83_0 Sd83_0_goalM Sd83_0_pairsG Sd83_0_r1sG Sd83_0_r2sG Sd83_0_mpG Sd83_0_SD Sd83_0_SS Sd83_0_NN Sd83_0_htAt Sd83_0_idxH Sd83_0_ori 0 Sd83_0_pool6G Sd83_0_cutHitH s
theorem Sd83_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd83_0_Z 0 i = true := by omega
theorem Sd83_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd83_0_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd83_0_z2 : ∀ i, 0 ≤ i → i < 1 → Sd83_0_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd83_0_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd83_0_z3 : ∀ i, 0 ≤ i → i < 1 → Sd83_0_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd83_0_Z 3) 1 0 = true)
theorem Sd83_0_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd83_0_NN s, Sd83_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd83_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd83_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd83_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd83_0_z3 i (Nat.zero_le i) hi
def Sd83_0_RootG (s : Nat) : Bool :=
  scr dom_d83_0 Sd83_0_goalM s Sd83_0_pool6G Sd83_0_xsM || Sd83_0_cutHit s (Sd83_0_ori Sd83_0_xsM) || found Sd83_0_SS Sd83_0_NN Sd83_0_idx s (Sd83_0_ori Sd83_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd83_0_rootChecked : span Sd83_0_RootG 2 2 = true := by decide +kernel
theorem Sd83_0_proper_failG : ∀ zs ∈ Sd83_0_xsM.sublists, zs ≠ Sd83_0_xsM → unorientedCov Sd83_0_pairsG zs = false := by decide +kernel
theorem Sd83_0_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d83_0 Sd83_0_goalM s Sd83_0_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd83_0_rootChecked s hmin (by omega)
  unfold Sd83_0_RootG at hr
  rw [scr_no Sd83_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd83_0_cutHit_sound hcut (Sd83_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd83_0_SD_eq (by decide +kernel) Sd83_0_ori_ok Sd83_0_cutHitH_sound Sd83_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd83_0_ori_ok h))
theorem Sd83_0_noCircuit : Lower dom_d83_0 roots_d83_0 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d83_0 goalT := by
    have h0 : isConstB dom_d83_0 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd83_0_xsM ∧ ws.Perm zs := by
    refine ⟨Sd83_0_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd83_0_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd83_0_xsM
  · subst heq; exact Sd83_0_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd83_0_pairsG (by decide +kernel) hrun'
    have hbad := Sd83_0_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d83_0 : Lower dom_d83_0 roots_d83_0 goalT 4 := Sd83_0_noCircuit

def dom_d82_0 : Nat := 56294136361779
set_option maxRecDepth 100000 in
def roots_d82_0 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

theorem low_d82_0 : Lower dom_d82_0 roots_d82_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(37529424241186, 32, 33)] (by decide +kernel) (by decide +kernel) low_d83_0

def dom_d67_0 : Nat := 1229782938247303441
set_option maxRecDepth 100000 in
def roots_d67_0 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d67_0 : Lower dom_d67_0 roots_d67_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(1229764173535182848, 8, 24)] (by decide +kernel) (by decide +kernel) low_d83_0

def dom_d90_16 : Nat := 14355223815585792
set_option maxRecDepth 100000 in
def roots_d90_16 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 5 0]

def Sd90_16_pairsG : List (Nat × Nat) := [(17, 21), (17, 49), (20, 21), (20, 52), (48, 49), (48, 52)]
set_option maxRecDepth 100000 in
def Sd90_16_r1sG : List Nat := [17, 17, 20, 20, 48, 48]
set_option maxRecDepth 100000 in
def Sd90_16_r2sG : List Nat := [21, 49, 21, 52, 49, 52]
def Sd90_16_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd90_16_pool6G : List Nat := []
def Sd90_16_xsM : List Nat := roots_d90_16.map (· &&& dom_d90_16)
def Sd90_16_goalM : Nat := goalT &&& dom_d90_16
def Sd90_16_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd90_16_dictT : Nat → List Nat
  | 0 => [9570149210390528, 13510798885257216, 14355223812243456]
  | _ => []
def Sd90_16_wireAt (i : Nat) : Nat := (Sd90_16_dictT (i / 64)).getD (i % 64) 0
def Sd90_16_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd90_16_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd90_16_stT : Nat → Nat → List (List Nat)
  | 2 => Sd90_16_stT_L2
  | 3 => Sd90_16_stT_L3
  | _ => fun _ => []
def Sd90_16_SS (s j : Nat) : List Nat := ((Sd90_16_stT s (j / 64)).getD (j % 64) []).map Sd90_16_wireAt
def Sd90_16_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd90_16_SS s j).map (fun w => (w, projBit Sd90_16_r1sG w, projBit Sd90_16_r2sG w))
theorem Sd90_16_SD_eq (s j : Nat) :
    Sd90_16_SD s j = (Sd90_16_SS s j).map (fun w => (w, projBit Sd90_16_r1sG w, projBit Sd90_16_r2sG w)) := rfl
def Sd90_16_htAt (s i : Nat) : Nat := hk 0 (Sd90_16_SS s i)
def Sd90_16_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd90_16_btT_L2 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd90_16_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd90_16_btT : Nat → Nat → List Nat
  | 2 => Sd90_16_btT_L2
  | 3 => Sd90_16_btT_L3
  | _ => fun _ => []
def Sd90_16_btAt (s b : Nat) : Nat := (Sd90_16_btT s (b / 64)).getD (b % 64) 0
def Sd90_16_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd90_16_htAt s) (Sd90_16_NN s) h1 4 (Sd90_16_btAt s (h1 % Sd90_16_BM s))
def Sd90_16_idx (s : Nat) (zs : List Nat) : Nat := Sd90_16_idxH s (hk 0 zs)
def Sd90_16_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd90_16_CM : Nat → Nat
  | _ => 1
def Sd90_16_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd90_16_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd90_16_cbAt (s b : Nat) : Nat := (Sd90_16_cbT s (b / 64)).getD (b % 64) 0
def Sd90_16_cpAt (s i : Nat) : Nat := (Sd90_16_cpT s (i / 64)).getD (i % 64) 0
def Sd90_16_cvAt (k : Nat) : Nat :=
  let e := (Sd90_16_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd90_16_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd90_16_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd90_16_cpAt s) (fun k => Sd90_16_checkCutByIdx s ws (Sd90_16_cvAt k)) (h1 / Sd90_16_CM s) 12
    (Sd90_16_cbAt s (h1 % Sd90_16_CM s)) (Sd90_16_cbAt s (h1 % Sd90_16_CM s + 1))
def Sd90_16_cutHit (s : Nat) (ws : List Nat) : Bool := Sd90_16_cutHitH s (hk 0 ws) ws
theorem Sd90_16_cutHitH_sound {u ys} (h : Sd90_16_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d90_16 Sd90_16_goalM u ys := by
  unfold Sd90_16_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd90_16_checkCutByIdx u ys (Sd90_16_cvAt k) = true := hk1
  unfold Sd90_16_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd90_16_cutHit_sound {u ys} (h : Sd90_16_cutHit u ys = true) : ¬ RunD dom_d90_16 Sd90_16_goalM u ys := Sd90_16_cutHitH_sound h
def Sd90_16_symsG : List (List (Nat × Nat)) := []
theorem Sd90_16_symsG_ok : Sd90_16_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d90_16 == dom_d90_16) && (applyMoves ms Sd90_16_goalM == Sd90_16_goalM)) = true := by decide +kernel
def Sd90_16_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (723401728380766730 * 18446744073709551616 + 723401728380766730), 3), (1, 2, (4042322160 * 18446744073709551616 + 4042322160), 28), (0, 1, (723401728380766730 * 18446744073709551616 + 723401728380766730), 3)]
set_option maxRecDepth 100000 in
def Sd90_16_xsG : List Nat := [9570149210390528, 13510798885257216, 14355223812243456]
def Sd90_16_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd90_16_symsG cz (hk 0 cz)
def Sd90_16_oriC (zs : List Nat) : List Nat := capply dom_d90_16 Sd90_16_goalM (csel (ckeys Sd90_16_xsG Sd90_16_goalM zs) Sd90_16_netG) zs
def Sd90_16_ori (zs : List Nat) : List Nat := Sd90_16_oriP (Sd90_16_oriC zs)
theorem Sd90_16_ori_ok {u ys} (h : RunD dom_d90_16 Sd90_16_goalM u ys) : RunD dom_d90_16 Sd90_16_goalM u (Sd90_16_ori ys) :=
  pickMin_runD 0 (Sd90_16_oriC ys) (capply_runD (csel (ckeys Sd90_16_xsG Sd90_16_goalM ys) Sd90_16_netG) ys h) Sd90_16_symsG (Sd90_16_oriC ys) (hk 0 (Sd90_16_oriC ys)) Sd90_16_symsG_ok (capply_runD (csel (ckeys Sd90_16_xsG Sd90_16_goalM ys) Sd90_16_netG) ys h)
def Sd90_16_Z (s : Nat) := bar dom_d90_16 Sd90_16_goalM Sd90_16_pairsG Sd90_16_r1sG Sd90_16_r2sG Sd90_16_mpG Sd90_16_SD Sd90_16_SS Sd90_16_NN Sd90_16_htAt Sd90_16_idxH Sd90_16_ori 0 Sd90_16_pool6G Sd90_16_cutHitH s
theorem Sd90_16_z0 : ∀ i, 0 ≤ i → i < 0 → Sd90_16_Z 0 i = true := by omega
theorem Sd90_16_z1 : ∀ i, 0 ≤ i → i < 0 → Sd90_16_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd90_16_z2 : ∀ i, 0 ≤ i → i < 1 → Sd90_16_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd90_16_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd90_16_z3 : ∀ i, 0 ≤ i → i < 1 → Sd90_16_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd90_16_Z 3) 1 0 = true)
theorem Sd90_16_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd90_16_NN s, Sd90_16_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd90_16_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd90_16_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd90_16_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd90_16_z3 i (Nat.zero_le i) hi
def Sd90_16_RootG (s : Nat) : Bool :=
  scr dom_d90_16 Sd90_16_goalM s Sd90_16_pool6G Sd90_16_xsM || Sd90_16_cutHit s (Sd90_16_ori Sd90_16_xsM) || found Sd90_16_SS Sd90_16_NN Sd90_16_idx s (Sd90_16_ori Sd90_16_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd90_16_rootChecked : span Sd90_16_RootG 2 2 = true := by decide +kernel
theorem Sd90_16_proper_failG : ∀ zs ∈ Sd90_16_xsM.sublists, zs ≠ Sd90_16_xsM → unorientedCov Sd90_16_pairsG zs = false := by decide +kernel
theorem Sd90_16_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d90_16 Sd90_16_goalM s Sd90_16_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd90_16_rootChecked s hmin (by omega)
  unfold Sd90_16_RootG at hr
  rw [scr_no Sd90_16_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd90_16_cutHit_sound hcut (Sd90_16_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd90_16_SD_eq (by decide +kernel) Sd90_16_ori_ok Sd90_16_cutHitH_sound Sd90_16_checked s hs _ hf.1 (Run.perm hf.2 (Sd90_16_ori_ok h))
theorem Sd90_16_noCircuit : Lower dom_d90_16 roots_d90_16 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d90_16 goalT := by
    have h0 : isConstB dom_d90_16 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd90_16_xsM ∧ ws.Perm zs := by
    refine ⟨Sd90_16_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd90_16_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd90_16_xsM
  · subst heq; exact Sd90_16_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd90_16_pairsG (by decide +kernel) hrun'
    have hbad := Sd90_16_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d90_16 : Lower dom_d90_16 roots_d90_16 goalT 4 := Sd90_16_noCircuit

def dom_d82_16 : Nat := 3689292520605548544
set_option maxRecDepth 100000 in
def roots_d82_16 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

theorem low_d82_16 : Lower dom_d82_16 roots_d82_16 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(3674937296789962752, 16, 24)] (by decide +kernel) (by decide +kernel) low_d90_16

def dom_d99_1 : Nat := 572662306
set_option maxRecDepth 100000 in
def roots_d99_1 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def Sd99_1_pairsG : List (Nat × Nat) := [(5, 13), (5, 21), (9, 13), (9, 25), (17, 21), (17, 25)]
set_option maxRecDepth 100000 in
def Sd99_1_r1sG : List Nat := [5, 5, 9, 9, 17, 17]
set_option maxRecDepth 100000 in
def Sd99_1_r2sG : List Nat := [13, 21, 13, 25, 21, 25]
def Sd99_1_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd99_1_pool6G : List Nat := []
def Sd99_1_xsM : List Nat := roots_d99_1.map (· &&& dom_d99_1)
def Sd99_1_goalM : Nat := goalT &&& dom_d99_1
def Sd99_1_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd99_1_dictT : Nat → List Nat
  | 0 => [538976288, 570434048, 572653568]
  | _ => []
def Sd99_1_wireAt (i : Nat) : Nat := (Sd99_1_dictT (i / 64)).getD (i % 64) 0
def Sd99_1_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd99_1_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd99_1_stT : Nat → Nat → List (List Nat)
  | 2 => Sd99_1_stT_L2
  | 3 => Sd99_1_stT_L3
  | _ => fun _ => []
def Sd99_1_SS (s j : Nat) : List Nat := ((Sd99_1_stT s (j / 64)).getD (j % 64) []).map Sd99_1_wireAt
def Sd99_1_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd99_1_SS s j).map (fun w => (w, projBit Sd99_1_r1sG w, projBit Sd99_1_r2sG w))
theorem Sd99_1_SD_eq (s j : Nat) :
    Sd99_1_SD s j = (Sd99_1_SS s j).map (fun w => (w, projBit Sd99_1_r1sG w, projBit Sd99_1_r2sG w)) := rfl
def Sd99_1_htAt (s i : Nat) : Nat := hk 0 (Sd99_1_SS s i)
def Sd99_1_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd99_1_btT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd99_1_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd99_1_btT : Nat → Nat → List Nat
  | 2 => Sd99_1_btT_L2
  | 3 => Sd99_1_btT_L3
  | _ => fun _ => []
def Sd99_1_btAt (s b : Nat) : Nat := (Sd99_1_btT s (b / 64)).getD (b % 64) 0
def Sd99_1_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd99_1_htAt s) (Sd99_1_NN s) h1 4 (Sd99_1_btAt s (h1 % Sd99_1_BM s))
def Sd99_1_idx (s : Nat) (zs : List Nat) : Nat := Sd99_1_idxH s (hk 0 zs)
def Sd99_1_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd99_1_CM : Nat → Nat
  | _ => 1
def Sd99_1_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd99_1_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd99_1_cbAt (s b : Nat) : Nat := (Sd99_1_cbT s (b / 64)).getD (b % 64) 0
def Sd99_1_cpAt (s i : Nat) : Nat := (Sd99_1_cpT s (i / 64)).getD (i % 64) 0
def Sd99_1_cvAt (k : Nat) : Nat :=
  let e := (Sd99_1_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd99_1_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd99_1_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd99_1_cpAt s) (fun k => Sd99_1_checkCutByIdx s ws (Sd99_1_cvAt k)) (h1 / Sd99_1_CM s) 12
    (Sd99_1_cbAt s (h1 % Sd99_1_CM s)) (Sd99_1_cbAt s (h1 % Sd99_1_CM s + 1))
def Sd99_1_cutHit (s : Nat) (ws : List Nat) : Bool := Sd99_1_cutHitH s (hk 0 ws) ws
theorem Sd99_1_cutHitH_sound {u ys} (h : Sd99_1_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d99_1 Sd99_1_goalM u ys := by
  unfold Sd99_1_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd99_1_checkCutByIdx u ys (Sd99_1_cvAt k) = true := hk1
  unfold Sd99_1_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd99_1_cutHit_sound {u ys} (h : Sd99_1_cutHit u ys = true) : ¬ RunD dom_d99_1 Sd99_1_goalM u ys := Sd99_1_cutHitH_sound h
def Sd99_1_symsG : List (List (Nat × Nat)) := []
theorem Sd99_1_symsG_ok : Sd99_1_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d99_1 == dom_d99_1) && (applyMoves ms Sd99_1_goalM == Sd99_1_goalM)) = true := by decide +kernel
def Sd99_1_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (67555025218437360 * 18446744073709551616 + 67555025218437360), 4), (1, 2, (280375465148160 * 18446744073709551616 + 280375465148160), 8), (0, 1, (67555025218437360 * 18446744073709551616 + 67555025218437360), 4)]
set_option maxRecDepth 100000 in
def Sd99_1_xsG : List Nat := [538976288, 570434048, 572653568]
def Sd99_1_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd99_1_symsG cz (hk 0 cz)
def Sd99_1_oriC (zs : List Nat) : List Nat := capply dom_d99_1 Sd99_1_goalM (csel (ckeys Sd99_1_xsG Sd99_1_goalM zs) Sd99_1_netG) zs
def Sd99_1_ori (zs : List Nat) : List Nat := Sd99_1_oriP (Sd99_1_oriC zs)
theorem Sd99_1_ori_ok {u ys} (h : RunD dom_d99_1 Sd99_1_goalM u ys) : RunD dom_d99_1 Sd99_1_goalM u (Sd99_1_ori ys) :=
  pickMin_runD 0 (Sd99_1_oriC ys) (capply_runD (csel (ckeys Sd99_1_xsG Sd99_1_goalM ys) Sd99_1_netG) ys h) Sd99_1_symsG (Sd99_1_oriC ys) (hk 0 (Sd99_1_oriC ys)) Sd99_1_symsG_ok (capply_runD (csel (ckeys Sd99_1_xsG Sd99_1_goalM ys) Sd99_1_netG) ys h)
def Sd99_1_Z (s : Nat) := bar dom_d99_1 Sd99_1_goalM Sd99_1_pairsG Sd99_1_r1sG Sd99_1_r2sG Sd99_1_mpG Sd99_1_SD Sd99_1_SS Sd99_1_NN Sd99_1_htAt Sd99_1_idxH Sd99_1_ori 0 Sd99_1_pool6G Sd99_1_cutHitH s
theorem Sd99_1_z0 : ∀ i, 0 ≤ i → i < 0 → Sd99_1_Z 0 i = true := by omega
theorem Sd99_1_z1 : ∀ i, 0 ≤ i → i < 0 → Sd99_1_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd99_1_z2 : ∀ i, 0 ≤ i → i < 1 → Sd99_1_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd99_1_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd99_1_z3 : ∀ i, 0 ≤ i → i < 1 → Sd99_1_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd99_1_Z 3) 1 0 = true)
theorem Sd99_1_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd99_1_NN s, Sd99_1_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd99_1_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd99_1_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd99_1_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd99_1_z3 i (Nat.zero_le i) hi
def Sd99_1_RootG (s : Nat) : Bool :=
  scr dom_d99_1 Sd99_1_goalM s Sd99_1_pool6G Sd99_1_xsM || Sd99_1_cutHit s (Sd99_1_ori Sd99_1_xsM) || found Sd99_1_SS Sd99_1_NN Sd99_1_idx s (Sd99_1_ori Sd99_1_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd99_1_rootChecked : span Sd99_1_RootG 2 2 = true := by decide +kernel
theorem Sd99_1_proper_failG : ∀ zs ∈ Sd99_1_xsM.sublists, zs ≠ Sd99_1_xsM → unorientedCov Sd99_1_pairsG zs = false := by decide +kernel
theorem Sd99_1_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d99_1 Sd99_1_goalM s Sd99_1_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd99_1_rootChecked s hmin (by omega)
  unfold Sd99_1_RootG at hr
  rw [scr_no Sd99_1_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd99_1_cutHit_sound hcut (Sd99_1_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd99_1_SD_eq (by decide +kernel) Sd99_1_ori_ok Sd99_1_cutHitH_sound Sd99_1_checked s hs _ hf.1 (Run.perm hf.2 (Sd99_1_ori_ok h))
theorem Sd99_1_noCircuit : Lower dom_d99_1 roots_d99_1 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d99_1 goalT := by
    have h0 : isConstB dom_d99_1 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd99_1_xsM ∧ ws.Perm zs := by
    refine ⟨Sd99_1_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd99_1_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd99_1_xsM
  · subst heq; exact Sd99_1_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd99_1_pairsG (by decide +kernel) hrun'
    have hbad := Sd99_1_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d99_1 : Lower dom_d99_1 roots_d99_1 goalT 4 := Sd99_1_noCircuit

def dom_d67_1 : Nat := 2459565876494606882
set_option maxRecDepth 100000 in
def roots_d67_1 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d67_1 : Lower dom_d67_1 roots_d67_1 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(2459565875921944576, 1, 33)] (by decide +kernel) (by decide +kernel) low_d99_1

def dom_d98_0 : Nat := 858993459
set_option maxRecDepth 100000 in
def roots_d98_0 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

theorem low_d98_0 : Lower dom_d98_0 roots_d98_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(572662306, 20, 21)] (by decide +kernel) (by decide +kernel) low_d99_1

def dom_d70_0 : Nat := 217020518514230019
set_option maxRecDepth 100000 in
def roots_d70_0 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd70_0_pairsG : List (Nat × Nat) := [(1, 33), (8, 24), (8, 40), (9, 25), (9, 41), (16, 24), (17, 25), (17, 49), (32, 33), (32, 40), (48, 49), (48, 56)]
set_option maxRecDepth 100000 in
def Sd70_0_r1sG : List Nat := [1, 8, 8, 9, 9, 16, 17, 17, 32, 32, 48, 48]
set_option maxRecDepth 100000 in
def Sd70_0_r2sG : List Nat := [33, 24, 40, 25, 41, 24, 25, 49, 33, 40, 49, 56]
def Sd70_0_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd70_0_pool6G : List Nat := []
def Sd70_0_xsM : List Nat := roots_d70_0.map (· &&& dom_d70_0)
def Sd70_0_goalM : Nat := goalT &&& dom_d70_0
def Sd70_0_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd70_0_dictT : Nat → List Nat
  | 0 => [144680345676153346, 216176080698999552, 217017207094444032, 217020518463700992]
  | _ => []
def Sd70_0_wireAt (i : Nat) : Nat := (Sd70_0_dictT (i / 64)).getD (i % 64) 0
def Sd70_0_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd70_0_stT : Nat → Nat → List (List Nat)
  | 3 => Sd70_0_stT_L3
  | _ => fun _ => []
def Sd70_0_SS (s j : Nat) : List Nat := ((Sd70_0_stT s (j / 64)).getD (j % 64) []).map Sd70_0_wireAt
def Sd70_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd70_0_SS s j).map (fun w => (w, projBit Sd70_0_r1sG w, projBit Sd70_0_r2sG w))
theorem Sd70_0_SD_eq (s j : Nat) :
    Sd70_0_SD s j = (Sd70_0_SS s j).map (fun w => (w, projBit Sd70_0_r1sG w, projBit Sd70_0_r2sG w)) := rfl
def Sd70_0_htAt (s i : Nat) : Nat := hk 0 (Sd70_0_SS s i)
def Sd70_0_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd70_0_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd70_0_btT : Nat → Nat → List Nat
  | 3 => Sd70_0_btT_L3
  | _ => fun _ => []
def Sd70_0_btAt (s b : Nat) : Nat := (Sd70_0_btT s (b / 64)).getD (b % 64) 0
def Sd70_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd70_0_htAt s) (Sd70_0_NN s) h1 4 (Sd70_0_btAt s (h1 % Sd70_0_BM s))
def Sd70_0_idx (s : Nat) (zs : List Nat) : Nat := Sd70_0_idxH s (hk 0 zs)
def Sd70_0_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd70_0_CM : Nat → Nat
  | _ => 1
def Sd70_0_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd70_0_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd70_0_cbAt (s b : Nat) : Nat := (Sd70_0_cbT s (b / 64)).getD (b % 64) 0
def Sd70_0_cpAt (s i : Nat) : Nat := (Sd70_0_cpT s (i / 64)).getD (i % 64) 0
def Sd70_0_cvAt (k : Nat) : Nat :=
  let e := (Sd70_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd70_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd70_0_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd70_0_cpAt s) (fun k => Sd70_0_checkCutByIdx s ws (Sd70_0_cvAt k)) (h1 / Sd70_0_CM s) 12
    (Sd70_0_cbAt s (h1 % Sd70_0_CM s)) (Sd70_0_cbAt s (h1 % Sd70_0_CM s + 1))
def Sd70_0_cutHit (s : Nat) (ws : List Nat) : Bool := Sd70_0_cutHitH s (hk 0 ws) ws
theorem Sd70_0_cutHitH_sound {u ys} (h : Sd70_0_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d70_0 Sd70_0_goalM u ys := by
  unfold Sd70_0_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd70_0_checkCutByIdx u ys (Sd70_0_cvAt k) = true := hk1
  unfold Sd70_0_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd70_0_cutHit_sound {u ys} (h : Sd70_0_cutHit u ys = true) : ¬ RunD dom_d70_0 Sd70_0_goalM u ys := Sd70_0_cutHitH_sound h
def Sd70_0_symsG : List (List (Nat × Nat)) := [[((187647121205930 * 18446744073709551616 + 187647121205930), 15), ((4278255360 * 18446744073709551616 + 4278255360), 24)]]
theorem Sd70_0_symsG_ok : Sd70_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d70_0 == dom_d70_0) && (applyMoves ms Sd70_0_goalM == Sd70_0_goalM)) = true := by decide +kernel
def Sd70_0_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd70_0_xsG : List Nat := []
def Sd70_0_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd70_0_symsG cz (hk 0 cz)
def Sd70_0_oriC (zs : List Nat) : List Nat := capply dom_d70_0 Sd70_0_goalM (csel (ckeys Sd70_0_xsG Sd70_0_goalM zs) Sd70_0_netG) zs
def Sd70_0_ori (zs : List Nat) : List Nat := Sd70_0_oriP (Sd70_0_oriC zs)
theorem Sd70_0_ori_ok {u ys} (h : RunD dom_d70_0 Sd70_0_goalM u ys) : RunD dom_d70_0 Sd70_0_goalM u (Sd70_0_ori ys) :=
  pickMin_runD 0 (Sd70_0_oriC ys) (capply_runD (csel (ckeys Sd70_0_xsG Sd70_0_goalM ys) Sd70_0_netG) ys h) Sd70_0_symsG (Sd70_0_oriC ys) (hk 0 (Sd70_0_oriC ys)) Sd70_0_symsG_ok (capply_runD (csel (ckeys Sd70_0_xsG Sd70_0_goalM ys) Sd70_0_netG) ys h)
def Sd70_0_Z (s : Nat) := bar dom_d70_0 Sd70_0_goalM Sd70_0_pairsG Sd70_0_r1sG Sd70_0_r2sG Sd70_0_mpG Sd70_0_SD Sd70_0_SS Sd70_0_NN Sd70_0_htAt Sd70_0_idxH Sd70_0_ori 0 Sd70_0_pool6G Sd70_0_cutHitH s
theorem Sd70_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd70_0_Z 0 i = true := by omega
theorem Sd70_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd70_0_Z 1 i = true := by omega
theorem Sd70_0_z2 : ∀ i, 0 ≤ i → i < 0 → Sd70_0_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd70_0_z3 : ∀ i, 0 ≤ i → i < 1 → Sd70_0_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd70_0_Z 3) 1 0 = true)
theorem Sd70_0_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd70_0_NN s, Sd70_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd70_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd70_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd70_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd70_0_z3 i (Nat.zero_le i) hi
def Sd70_0_RootG (s : Nat) : Bool :=
  scr dom_d70_0 Sd70_0_goalM s Sd70_0_pool6G Sd70_0_xsM || Sd70_0_cutHit s (Sd70_0_ori Sd70_0_xsM) || found Sd70_0_SS Sd70_0_NN Sd70_0_idx s (Sd70_0_ori Sd70_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd70_0_rootChecked : span Sd70_0_RootG 1 3 = true := by decide +kernel
theorem Sd70_0_proper_failG : ∀ zs ∈ Sd70_0_xsM.sublists, zs ≠ Sd70_0_xsM → unorientedCov Sd70_0_pairsG zs = false := by decide +kernel
theorem Sd70_0_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d70_0 Sd70_0_goalM s Sd70_0_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd70_0_rootChecked s hmin (by omega)
  unfold Sd70_0_RootG at hr
  rw [scr_no Sd70_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd70_0_cutHit_sound hcut (Sd70_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd70_0_SD_eq (by decide +kernel) Sd70_0_ori_ok Sd70_0_cutHitH_sound Sd70_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd70_0_ori_ok h))
theorem Sd70_0_noCircuit : Lower dom_d70_0 roots_d70_0 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d70_0 goalT := by
    have h0 : isConstB dom_d70_0 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd70_0_xsM ∧ ws.Perm zs := by
    refine ⟨Sd70_0_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd70_0_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd70_0_xsM
  · subst heq; exact Sd70_0_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd70_0_pairsG (by decide +kernel) hrun'
    have hbad := Sd70_0_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d70_0 : Lower dom_d70_0 roots_d70_0 goalT 4 := Sd70_0_noCircuit

def dom_d74_0 : Nat := 14355442858917939
set_option maxRecDepth 100000 in
def roots_d74_0 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d74_0 : Lower dom_d74_0 roots_d74_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(14355223815585792, 5, 21)] (by decide +kernel) (by decide +kernel) low_d90_16

def dom_d66_0 : Nat := 3689348814741910323
set_option maxRecDepth 100000 in
def roots_d66_0 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd66_0_pairsG : List (Nat × Nat) := [(1, 33), (4, 12), (4, 36), (5, 13), (5, 21), (5, 37), (8, 12), (8, 24), (8, 40), (9, 13), (9, 25), (9, 41), (16, 24), (17, 21), (17, 25), (17, 49), (20, 21), (20, 28), (20, 52), (32, 33), (32, 36), (32, 40), (48, 49), (48, 52), (48, 56)]
set_option maxRecDepth 100000 in
def Sd66_0_r1sG : List Nat := [1, 4, 4, 5, 5, 5, 8, 8, 8, 9, 9, 9, 16, 17, 17, 17, 20, 20, 20, 32, 32, 32, 48, 48, 48]
set_option maxRecDepth 100000 in
def Sd66_0_r2sG : List Nat := [33, 12, 36, 13, 21, 37, 12, 24, 40, 13, 25, 41, 24, 21, 25, 49, 21, 28, 52, 33, 36, 40, 49, 52, 56]
def Sd66_0_mpG : Nat := 2 ^ 25 - 1
set_option maxRecDepth 100000 in
def Sd66_0_pool6G : List Nat := []
def Sd66_0_xsM : List Nat := roots_d66_0.map (· &&& dom_d66_0)
def Sd66_0_goalM : Nat := goalT &&& dom_d66_0
def Sd66_0_NN : Nat → Nat
  | 4 => 1
  | 5 => 13
  | 6 => 8
  | 7 => 1
  | _ => 0
def Sd66_0_dictT : Nat → List Nat
  | 0 => [2459565876494606882, 3688504376926679856, 3689292520605548544, 3689348814691381296, 3689348814738567936, 858993459, 14355442858917939, 3472328296227680304, 844437815230467, 3674993371882992384, 3689348813882916864, 3342387, 217020518514230019, 1229782938247303441, 3689348814741713712, 2459565876460920864, 3684563667122271010, 56294136361779, 3689348814741897216]
  | _ => []
def Sd66_0_wireAt (i : Nat) : Nat := (Sd66_0_dictT (i / 64)).getD (i % 64) 0
def Sd66_0_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4]]
  | _ => []
def Sd66_0_stT_L5 : Nat → List (List Nat)
  | 0 => [[5, 6, 0, 7, 2], [8, 0, 7, 9, 2, 10], [11, 0, 7, 9, 2, 10], [12, 13, 9, 2, 10], [0, 7, 9, 2, 10, 14], [15, 7, 9, 2, 10, 3], [12, 7, 9, 16, 2, 10], [12, 0, 9, 2, 10], [5, 17, 0, 7, 9], [6, 12, 0, 2, 10], [0, 7, 1, 2, 10, 4], [12, 0, 9, 10, 18], [0, 9, 1, 2, 10, 3]]
  | _ => []
def Sd66_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 7, 9, 1, 2, 10], [0, 7, 9, 2, 10], [17, 0, 7, 9, 10], [12, 0, 7, 9, 2, 10], [7, 9, 16, 2, 10], [6, 0, 7, 2, 10], [0, 7, 9, 2, 10, 4], [12, 0, 9, 2, 10]]
  | _ => []
def Sd66_0_stT_L7 : Nat → List (List Nat)
  | 0 => [[0, 7, 9, 2, 10]]
  | _ => []
def Sd66_0_stT : Nat → Nat → List (List Nat)
  | 4 => Sd66_0_stT_L4
  | 5 => Sd66_0_stT_L5
  | 6 => Sd66_0_stT_L6
  | 7 => Sd66_0_stT_L7
  | _ => fun _ => []
def Sd66_0_SS (s j : Nat) : List Nat := ((Sd66_0_stT s (j / 64)).getD (j % 64) []).map Sd66_0_wireAt
def Sd66_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd66_0_SS s j).map (fun w => (w, projBit Sd66_0_r1sG w, projBit Sd66_0_r2sG w))
theorem Sd66_0_SD_eq (s j : Nat) :
    Sd66_0_SD s j = (Sd66_0_SS s j).map (fun w => (w, projBit Sd66_0_r1sG w, projBit Sd66_0_r2sG w)) := rfl
def Sd66_0_htAt (s i : Nat) : Nat := hk 0 (Sd66_0_SS s i)
def Sd66_0_BM : Nat → Nat
  | 4 => 2
  | 5 => 20
  | 6 => 13
  | 7 => 2
  | _ => 1
def Sd66_0_btT_L4 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd66_0_btT_L5 : Nat → List Nat
  | 0 => [0, 3, 4, 4, 5, 6, 6, 6, 6, 6, 6, 6, 8, 8, 8, 10, 10, 10, 11, 13]
  | _ => []
def Sd66_0_btT_L6 : Nat → List Nat
  | 0 => [0, 0, 1, 2, 2, 2, 3, 4, 4, 4, 4, 5, 7]
  | _ => []
def Sd66_0_btT_L7 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd66_0_btT : Nat → Nat → List Nat
  | 4 => Sd66_0_btT_L4
  | 5 => Sd66_0_btT_L5
  | 6 => Sd66_0_btT_L6
  | 7 => Sd66_0_btT_L7
  | _ => fun _ => []
def Sd66_0_btAt (s b : Nat) : Nat := (Sd66_0_btT s (b / 64)).getD (b % 64) 0
def Sd66_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd66_0_htAt s) (Sd66_0_NN s) h1 4 (Sd66_0_btAt s (h1 % Sd66_0_BM s))
def Sd66_0_idx (s : Nat) (zs : List Nat) : Nat := Sd66_0_idxH s (hk 0 zs)
def Sd66_0_hdT : Nat → List (Nat × Nat)
  | 0 => [(4, 0), (0, 0), (3, 0), (5, 0), (8, 0), (6, 0), (16644, 0), (528640, 0), (2, 0), (1, 0), (823553, 0), (528644, 0), (9, 0), (823555, 0), (823558, 0), (545026, 0), (528642, 0), (577794, 0), (7, 0)]
  | _ => []
def Sd66_0_CM : Nat → Nat
  | 3 => 2
  | 4 => 6
  | 5 => 37
  | 6 => 7
  | _ => 1
def Sd66_0_cpT_L3 : Nat → List Nat
  | 0 => [865181696000, 39676243935232]
  | _ => []
def Sd66_0_cpT_L4 : Nat → List Nat
  | 0 => [13862516752389, 18547390808065, 20556559482887, 25999607005184, 30059355832320, 14787976757254, 1710652456961, 3341506772994, 9735070351364, 36474879737859, 7906499428355]
  | _ => []
def Sd66_0_cpT_L5 : Nat → List Nat
  | 0 => [1443120939008, 3897171574788, 5854296014849, 1146632208394, 1453654802437, 2762974560264, 6147909615633, 3393801617423, 6585996279809, 1591376084995, 4519575224328, 2028881248269, 3582352097281, 45812809736, 1695582322689, 388747296771, 1653406957578, 4189986816001, 5363121782784, 188588752905, 1122105753611, 2130701910020, 2272381698062, 725670232064, 45809672, 2028321898508, 3333496111106, 1998292713473, 3124141555713, 468852539400, 499276382210, 1281406402568, 210500845578, 3015793049608, 4384367837187, 7342820556818, 1779465912325, 1413295046665, 750904279049, 5787096776709, 6236707684352, 6303476350980, 1149645225996, 1497236111361, 3432229109776, 41065840647, 1390227095561, 5205298774021, 1582948483074, 5868804112384, 5933583564800, 828118007813, 1231352561664, 1296132014080, 4383275286541, 535398187008, 1073183064064, 4983202643976, 1571738353664, 1613107953673, 4129824833545, 4423367131136, 796294578176, 2832841900032]
  | 1 => [3380118421511, 1061432655881, 1466471219209, 3007684935681, 5375746310146, 803216228356, 1463170170885, 4686252146690]
  | _ => []
def Sd66_0_cpT_L6 : Nat → List Nat
  | 0 => [8526428045321, 7470273986562, 22147073245185, 30944136069128, 16513319763969, 4208985899008, 8962363752456, 3969065615362, 28347929460736, 34811694612481, 10562404417537, 31020821905408]
  | _ => []
def Sd66_0_cpT : Nat → Nat → List Nat
  | 3 => Sd66_0_cpT_L3
  | 4 => Sd66_0_cpT_L4
  | 5 => Sd66_0_cpT_L5
  | 6 => Sd66_0_cpT_L6
  | _ => fun _ => []
def Sd66_0_cbT_L3 : Nat → List Nat
  | 0 => [0, 2, 2]
  | _ => []
def Sd66_0_cbT_L4 : Nat → List Nat
  | 0 => [0, 4, 5, 6, 7, 10, 11]
  | _ => []
def Sd66_0_cbT_L5 : Nat → List Nat
  | 0 => [0, 3, 3, 3, 7, 9, 11, 13, 13, 15, 19, 23, 24, 27, 27, 29, 31, 32, 36, 37, 38, 40, 42, 45, 48, 50, 51, 53, 54, 55, 55, 58, 62, 64, 65, 69, 71, 72]
  | _ => []
def Sd66_0_cbT_L6 : Nat → List Nat
  | 0 => [0, 1, 4, 5, 7, 7, 10, 12]
  | _ => []
def Sd66_0_cbT : Nat → Nat → List Nat
  | 3 => Sd66_0_cbT_L3
  | 4 => Sd66_0_cbT_L4
  | 5 => Sd66_0_cbT_L5
  | 6 => Sd66_0_cbT_L6
  | _ => fun _ => []
def Sd66_0_cbAt (s b : Nat) : Nat := (Sd66_0_cbT s (b / 64)).getD (b % 64) 0
def Sd66_0_cpAt (s i : Nat) : Nat := (Sd66_0_cpT s (i / 64)).getD (i % 64) 0
def Sd66_0_cvAt (k : Nat) : Nat :=
  let e := (Sd66_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd66_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d82_0 roots_d82_0 5 s ws hint
  | 1 => checkCutEntry dom_d67_0 roots_d67_0 5 s ws hint
  | 2 => checkCutEntry dom_d82_16 roots_d82_16 5 s ws hint
  | 3 => checkCutEntry dom_d67_1 roots_d67_1 5 s ws hint
  | 4 => checkCutEntry dom_d98_0 roots_d98_0 5 s ws hint
  | 5 => checkCutEntry dom_d70_0 roots_d70_0 4 s ws hint
  | 6 => checkCutEntry dom_d74_0 roots_d74_0 5 s ws hint
  | 7 => checkCutEntry dom_d83_0 roots_d83_0 4 s ws hint
  | 8 => checkCutEntry dom_d99_1 roots_d99_1 4 s ws hint
  | 9 => checkCutEntry dom_d90_16 roots_d90_16 4 s ws hint
  | _ => false
def Sd66_0_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd66_0_cpAt s) (fun k => Sd66_0_checkCutByIdx s ws (Sd66_0_cvAt k)) (h1 / Sd66_0_CM s) 12
    (Sd66_0_cbAt s (h1 % Sd66_0_CM s)) (Sd66_0_cbAt s (h1 % Sd66_0_CM s + 1))
def Sd66_0_cutHit (s : Nat) (ws : List Nat) : Bool := Sd66_0_cutHitH s (hk 0 ws) ws
theorem Sd66_0_cutHitH_sound {u ys} (h : Sd66_0_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d66_0 Sd66_0_goalM u ys := by
  unfold Sd66_0_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd66_0_checkCutByIdx u ys (Sd66_0_cvAt k) = true := hk1
  unfold Sd66_0_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d82_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d67_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d82_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d67_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d98_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d70_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d74_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d83_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d99_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d90_16 _ hc
  · contradiction
theorem Sd66_0_cutHit_sound {u ys} (h : Sd66_0_cutHit u ys = true) : ¬ RunD dom_d66_0 Sd66_0_goalM u ys := Sd66_0_cutHitH_sound h
def Sd66_0_symsG : List (List (Nat × Nat)) := [[((187647121205930 * 18446744073709551616 + 187647121205930), 15), ((4278255360 * 18446744073709551616 + 4278255360), 24)]]
theorem Sd66_0_symsG_ok : Sd66_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d66_0 == dom_d66_0) && (applyMoves ms Sd66_0_goalM == Sd66_0_goalM)) = true := by decide +kernel
def Sd66_0_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd66_0_xsG : List Nat := []
def Sd66_0_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd66_0_symsG cz (hk 0 cz)
def Sd66_0_oriC (zs : List Nat) : List Nat := capply dom_d66_0 Sd66_0_goalM (csel (ckeys Sd66_0_xsG Sd66_0_goalM zs) Sd66_0_netG) zs
def Sd66_0_ori (zs : List Nat) : List Nat := Sd66_0_oriP (Sd66_0_oriC zs)
theorem Sd66_0_ori_ok {u ys} (h : RunD dom_d66_0 Sd66_0_goalM u ys) : RunD dom_d66_0 Sd66_0_goalM u (Sd66_0_ori ys) :=
  pickMin_runD 0 (Sd66_0_oriC ys) (capply_runD (csel (ckeys Sd66_0_xsG Sd66_0_goalM ys) Sd66_0_netG) ys h) Sd66_0_symsG (Sd66_0_oriC ys) (hk 0 (Sd66_0_oriC ys)) Sd66_0_symsG_ok (capply_runD (csel (ckeys Sd66_0_xsG Sd66_0_goalM ys) Sd66_0_netG) ys h)
def Sd66_0_Z (s : Nat) := bar dom_d66_0 Sd66_0_goalM Sd66_0_pairsG Sd66_0_r1sG Sd66_0_r2sG Sd66_0_mpG Sd66_0_SD Sd66_0_SS Sd66_0_NN Sd66_0_htAt Sd66_0_idxH Sd66_0_ori 0 Sd66_0_pool6G Sd66_0_cutHitH s
theorem Sd66_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd66_0_Z 0 i = true := by omega
theorem Sd66_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd66_0_Z 1 i = true := by omega
theorem Sd66_0_z2 : ∀ i, 0 ≤ i → i < 0 → Sd66_0_Z 2 i = true := by omega
theorem Sd66_0_z3 : ∀ i, 0 ≤ i → i < 0 → Sd66_0_Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd66_0_z4 : ∀ i, 0 ≤ i → i < 1 → Sd66_0_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd66_0_Z 4) 1 0 = true)
theorem Sd66_0_z5_0 : span (Sd66_0_Z 5) 4 0 = true := by decide +kernel
theorem Sd66_0_z5_1 : span (Sd66_0_Z 5) 4 4 = true := by decide +kernel
theorem Sd66_0_z5_2 : span (Sd66_0_Z 5) 4 8 = true := by decide +kernel
theorem Sd66_0_z5_3 : span (Sd66_0_Z 5) 1 12 = true := by decide +kernel
theorem Sd66_0_z5 : ∀ i, 0 ≤ i → i < 13 → Sd66_0_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 8 then (if h1 : i < 4 then span_ok Sd66_0_z5_0 i (by omega) (by omega) else span_ok Sd66_0_z5_1 i (by omega) (by omega)) else (if h1 : i < 12 then span_ok Sd66_0_z5_2 i (by omega) (by omega) else span_ok Sd66_0_z5_3 i (by omega) (by omega)))
theorem Sd66_0_z6_0 : span (Sd66_0_Z 6) 4 0 = true := by decide +kernel
theorem Sd66_0_z6_1 : span (Sd66_0_Z 6) 4 4 = true := by decide +kernel
theorem Sd66_0_z6 : ∀ i, 0 ≤ i → i < 8 → Sd66_0_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd66_0_z6_0 i (by omega) (by omega) else span_ok Sd66_0_z6_1 i (by omega) (by omega))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd66_0_z7 : ∀ i, 0 ≤ i → i < 1 → Sd66_0_Z 7 i = true :=
  span_ok (by decide +kernel : span (Sd66_0_Z 7) 1 0 = true)
theorem Sd66_0_checked (s : Nat) (hs : s ≤ 7) : ∀ i < Sd66_0_NN s, Sd66_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd66_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd66_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd66_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd66_0_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd66_0_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd66_0_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd66_0_z6 i (Nat.zero_le i) hi
  · exact fun i hi => Sd66_0_z7 i (Nat.zero_le i) hi
def Sd66_0_RootG (s : Nat) : Bool :=
  scr dom_d66_0 Sd66_0_goalM s Sd66_0_pool6G Sd66_0_xsM || Sd66_0_cutHit s (Sd66_0_ori Sd66_0_xsM) || found Sd66_0_SS Sd66_0_NN Sd66_0_idx s (Sd66_0_ori Sd66_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd66_0_rootChecked : span Sd66_0_RootG 4 4 = true := by decide +kernel
theorem Sd66_0_proper_failG : ∀ zs ∈ Sd66_0_xsM.sublists, zs ≠ Sd66_0_xsM → unorientedCov Sd66_0_pairsG zs = false := by decide +kernel
theorem Sd66_0_noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_d66_0 Sd66_0_goalM s Sd66_0_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd66_0_rootChecked s hmin (by omega)
  unfold Sd66_0_RootG at hr
  rw [scr_no Sd66_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd66_0_cutHit_sound hcut (Sd66_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd66_0_SD_eq (by decide +kernel) Sd66_0_ori_ok Sd66_0_cutHitH_sound Sd66_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd66_0_ori_ok h))
theorem Sd66_0_noCircuit : Lower dom_d66_0 roots_d66_0 goalT 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d66_0 goalT := by
    have h0 : isConstB dom_d66_0 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd66_0_xsM ∧ ws.Perm zs := by
    refine ⟨Sd66_0_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd66_0_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd66_0_xsM
  · subst heq; exact Sd66_0_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd66_0_pairsG (by decide +kernel) hrun'
    have hbad := Sd66_0_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d66_0 : Lower dom_d66_0 roots_d66_0 goalT 8 := Sd66_0_noCircuit

def dom_d83_2 : Nat := 75058848482372
set_option maxRecDepth 100000 in
def roots_d83_2 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def Sd83_2_pairsG : List (Nat × Nat) := [(6, 14), (6, 38), (10, 14), (10, 42), (34, 38), (34, 42)]
set_option maxRecDepth 100000 in
def Sd83_2_r1sG : List Nat := [6, 6, 10, 10, 34, 34]
set_option maxRecDepth 100000 in
def Sd83_2_r2sG : List Nat := [14, 38, 14, 42, 38, 42]
def Sd83_2_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd83_2_pool6G : List Nat := []
def Sd83_2_xsM : List Nat := roots_d83_2.map (· &&& dom_d83_2)
def Sd83_2_goalM : Nat := goalT &&& dom_d83_2
def Sd83_2_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd83_2_dictT : Nat → List Nat
  | 0 => [70643622101056, 74766790706176, 75058848464896]
  | _ => []
def Sd83_2_wireAt (i : Nat) : Nat := (Sd83_2_dictT (i / 64)).getD (i % 64) 0
def Sd83_2_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd83_2_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd83_2_stT : Nat → Nat → List (List Nat)
  | 2 => Sd83_2_stT_L2
  | 3 => Sd83_2_stT_L3
  | _ => fun _ => []
def Sd83_2_SS (s j : Nat) : List Nat := ((Sd83_2_stT s (j / 64)).getD (j % 64) []).map Sd83_2_wireAt
def Sd83_2_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd83_2_SS s j).map (fun w => (w, projBit Sd83_2_r1sG w, projBit Sd83_2_r2sG w))
theorem Sd83_2_SD_eq (s j : Nat) :
    Sd83_2_SD s j = (Sd83_2_SS s j).map (fun w => (w, projBit Sd83_2_r1sG w, projBit Sd83_2_r2sG w)) := rfl
def Sd83_2_htAt (s i : Nat) : Nat := hk 0 (Sd83_2_SS s i)
def Sd83_2_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd83_2_btT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd83_2_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd83_2_btT : Nat → Nat → List Nat
  | 2 => Sd83_2_btT_L2
  | 3 => Sd83_2_btT_L3
  | _ => fun _ => []
def Sd83_2_btAt (s b : Nat) : Nat := (Sd83_2_btT s (b / 64)).getD (b % 64) 0
def Sd83_2_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd83_2_htAt s) (Sd83_2_NN s) h1 4 (Sd83_2_btAt s (h1 % Sd83_2_BM s))
def Sd83_2_idx (s : Nat) (zs : List Nat) : Nat := Sd83_2_idxH s (hk 0 zs)
def Sd83_2_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd83_2_CM : Nat → Nat
  | _ => 1
def Sd83_2_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd83_2_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd83_2_cbAt (s b : Nat) : Nat := (Sd83_2_cbT s (b / 64)).getD (b % 64) 0
def Sd83_2_cpAt (s i : Nat) : Nat := (Sd83_2_cpT s (i / 64)).getD (i % 64) 0
def Sd83_2_cvAt (k : Nat) : Nat :=
  let e := (Sd83_2_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd83_2_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd83_2_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd83_2_cpAt s) (fun k => Sd83_2_checkCutByIdx s ws (Sd83_2_cvAt k)) (h1 / Sd83_2_CM s) 12
    (Sd83_2_cbAt s (h1 % Sd83_2_CM s)) (Sd83_2_cbAt s (h1 % Sd83_2_CM s + 1))
def Sd83_2_cutHit (s : Nat) (ws : List Nat) : Bool := Sd83_2_cutHitH s (hk 0 ws) ws
theorem Sd83_2_cutHitH_sound {u ys} (h : Sd83_2_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d83_2 Sd83_2_goalM u ys := by
  unfold Sd83_2_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd83_2_checkCutByIdx u ys (Sd83_2_cvAt k) = true := hk1
  unfold Sd83_2_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd83_2_cutHit_sound {u ys} (h : Sd83_2_cutHit u ys = true) : ¬ RunD dom_d83_2 Sd83_2_goalM u ys := Sd83_2_cutHitH_sound h
def Sd83_2_symsG : List (List (Nat × Nat)) := []
theorem Sd83_2_symsG_ok : Sd83_2_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d83_2 == dom_d83_2) && (applyMoves ms Sd83_2_goalM == Sd83_2_goalM)) = true := by decide +kernel
def Sd83_2_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (67555025218437360 * 18446744073709551616 + 67555025218437360), 4), (1, 2, (4278255360 * 18446744073709551616 + 4278255360), 24), (0, 1, (67555025218437360 * 18446744073709551616 + 67555025218437360), 4)]
set_option maxRecDepth 100000 in
def Sd83_2_xsG : List Nat := [70643622101056, 74766790706176, 75058848464896]
def Sd83_2_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd83_2_symsG cz (hk 0 cz)
def Sd83_2_oriC (zs : List Nat) : List Nat := capply dom_d83_2 Sd83_2_goalM (csel (ckeys Sd83_2_xsG Sd83_2_goalM zs) Sd83_2_netG) zs
def Sd83_2_ori (zs : List Nat) : List Nat := Sd83_2_oriP (Sd83_2_oriC zs)
theorem Sd83_2_ori_ok {u ys} (h : RunD dom_d83_2 Sd83_2_goalM u ys) : RunD dom_d83_2 Sd83_2_goalM u (Sd83_2_ori ys) :=
  pickMin_runD 0 (Sd83_2_oriC ys) (capply_runD (csel (ckeys Sd83_2_xsG Sd83_2_goalM ys) Sd83_2_netG) ys h) Sd83_2_symsG (Sd83_2_oriC ys) (hk 0 (Sd83_2_oriC ys)) Sd83_2_symsG_ok (capply_runD (csel (ckeys Sd83_2_xsG Sd83_2_goalM ys) Sd83_2_netG) ys h)
def Sd83_2_Z (s : Nat) := bar dom_d83_2 Sd83_2_goalM Sd83_2_pairsG Sd83_2_r1sG Sd83_2_r2sG Sd83_2_mpG Sd83_2_SD Sd83_2_SS Sd83_2_NN Sd83_2_htAt Sd83_2_idxH Sd83_2_ori 0 Sd83_2_pool6G Sd83_2_cutHitH s
theorem Sd83_2_z0 : ∀ i, 0 ≤ i → i < 0 → Sd83_2_Z 0 i = true := by omega
theorem Sd83_2_z1 : ∀ i, 0 ≤ i → i < 0 → Sd83_2_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd83_2_z2 : ∀ i, 0 ≤ i → i < 1 → Sd83_2_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd83_2_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd83_2_z3 : ∀ i, 0 ≤ i → i < 1 → Sd83_2_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd83_2_Z 3) 1 0 = true)
theorem Sd83_2_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd83_2_NN s, Sd83_2_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd83_2_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd83_2_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd83_2_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd83_2_z3 i (Nat.zero_le i) hi
def Sd83_2_RootG (s : Nat) : Bool :=
  scr dom_d83_2 Sd83_2_goalM s Sd83_2_pool6G Sd83_2_xsM || Sd83_2_cutHit s (Sd83_2_ori Sd83_2_xsM) || found Sd83_2_SS Sd83_2_NN Sd83_2_idx s (Sd83_2_ori Sd83_2_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd83_2_rootChecked : span Sd83_2_RootG 2 2 = true := by decide +kernel
theorem Sd83_2_proper_failG : ∀ zs ∈ Sd83_2_xsM.sublists, zs ≠ Sd83_2_xsM → unorientedCov Sd83_2_pairsG zs = false := by decide +kernel
theorem Sd83_2_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d83_2 Sd83_2_goalM s Sd83_2_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd83_2_rootChecked s hmin (by omega)
  unfold Sd83_2_RootG at hr
  rw [scr_no Sd83_2_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd83_2_cutHit_sound hcut (Sd83_2_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd83_2_SD_eq (by decide +kernel) Sd83_2_ori_ok Sd83_2_cutHitH_sound Sd83_2_checked s hs _ hf.1 (Run.perm hf.2 (Sd83_2_ori_ok h))
theorem Sd83_2_noCircuit : Lower dom_d83_2 roots_d83_2 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d83_2 goalT := by
    have h0 : isConstB dom_d83_2 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd83_2_xsM ∧ ws.Perm zs := by
    refine ⟨Sd83_2_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd83_2_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd83_2_xsM
  · subst heq; exact Sd83_2_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd83_2_pairsG (by decide +kernel) hrun'
    have hbad := Sd83_2_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d83_2 : Lower dom_d83_2 roots_d83_2 goalT 4 := Sd83_2_noCircuit

def dom_d67_2 : Nat := 4919131752989213764
set_option maxRecDepth 100000 in
def roots_d67_2 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d67_2 : Lower dom_d67_2 roots_d67_2 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(4919056694140731392, 2, 18)] (by decide +kernel) (by decide +kernel) low_d83_2

def dom_d97_0 : Nat := 1431655765
set_option maxRecDepth 100000 in
def roots_d97_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def Sd97_0_pairsG : List (Nat × Nat) := [(2, 18), (4, 12), (6, 14), (6, 22), (8, 12), (8, 24), (10, 14), (10, 26), (16, 18), (16, 24), (20, 22), (20, 28)]
set_option maxRecDepth 100000 in
def Sd97_0_r1sG : List Nat := [2, 4, 6, 6, 8, 8, 10, 10, 16, 16, 20, 20]
set_option maxRecDepth 100000 in
def Sd97_0_r2sG : List Nat := [18, 12, 14, 22, 12, 24, 14, 26, 18, 24, 22, 28]
def Sd97_0_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd97_0_pool6G : List Nat := []
def Sd97_0_xsM : List Nat := roots_d97_0.map (· &&& dom_d97_0)
def Sd97_0_goalM : Nat := goalT &&& dom_d97_0
def Sd97_0_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd97_0_dictT : Nat → List Nat
  | 0 => [1145324612, 1347440720, 1426085120, 1431633920]
  | _ => []
def Sd97_0_wireAt (i : Nat) : Nat := (Sd97_0_dictT (i / 64)).getD (i % 64) 0
def Sd97_0_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd97_0_stT : Nat → Nat → List (List Nat)
  | 3 => Sd97_0_stT_L3
  | _ => fun _ => []
def Sd97_0_SS (s j : Nat) : List Nat := ((Sd97_0_stT s (j / 64)).getD (j % 64) []).map Sd97_0_wireAt
def Sd97_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd97_0_SS s j).map (fun w => (w, projBit Sd97_0_r1sG w, projBit Sd97_0_r2sG w))
theorem Sd97_0_SD_eq (s j : Nat) :
    Sd97_0_SD s j = (Sd97_0_SS s j).map (fun w => (w, projBit Sd97_0_r1sG w, projBit Sd97_0_r2sG w)) := rfl
def Sd97_0_htAt (s i : Nat) : Nat := hk 0 (Sd97_0_SS s i)
def Sd97_0_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd97_0_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd97_0_btT : Nat → Nat → List Nat
  | 3 => Sd97_0_btT_L3
  | _ => fun _ => []
def Sd97_0_btAt (s b : Nat) : Nat := (Sd97_0_btT s (b / 64)).getD (b % 64) 0
def Sd97_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd97_0_htAt s) (Sd97_0_NN s) h1 4 (Sd97_0_btAt s (h1 % Sd97_0_BM s))
def Sd97_0_idx (s : Nat) (zs : List Nat) : Nat := Sd97_0_idxH s (hk 0 zs)
def Sd97_0_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd97_0_CM : Nat → Nat
  | _ => 1
def Sd97_0_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd97_0_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd97_0_cbAt (s b : Nat) : Nat := (Sd97_0_cbT s (b / 64)).getD (b % 64) 0
def Sd97_0_cpAt (s i : Nat) : Nat := (Sd97_0_cpT s (i / 64)).getD (i % 64) 0
def Sd97_0_cvAt (k : Nat) : Nat :=
  let e := (Sd97_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd97_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd97_0_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd97_0_cpAt s) (fun k => Sd97_0_checkCutByIdx s ws (Sd97_0_cvAt k)) (h1 / Sd97_0_CM s) 12
    (Sd97_0_cbAt s (h1 % Sd97_0_CM s)) (Sd97_0_cbAt s (h1 % Sd97_0_CM s + 1))
def Sd97_0_cutHit (s : Nat) (ws : List Nat) : Bool := Sd97_0_cutHitH s (hk 0 ws) ws
theorem Sd97_0_cutHitH_sound {u ys} (h : Sd97_0_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d97_0 Sd97_0_goalM u ys := by
  unfold Sd97_0_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd97_0_checkCutByIdx u ys (Sd97_0_cvAt k) = true := hk1
  unfold Sd97_0_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd97_0_cutHit_sound {u ys} (h : Sd97_0_cutHit u ys = true) : ¬ RunD dom_d97_0 Sd97_0_goalM u ys := Sd97_0_cutHitH_sound h
def Sd97_0_symsG : List (List (Nat × Nat)) := [[((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((280375465148160 * 18446744073709551616 + 280375465148160), 8)]]
theorem Sd97_0_symsG_ok : Sd97_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d97_0 == dom_d97_0) && (applyMoves ms Sd97_0_goalM == Sd97_0_goalM)) = true := by decide +kernel
def Sd97_0_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd97_0_xsG : List Nat := []
def Sd97_0_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd97_0_symsG cz (hk 0 cz)
def Sd97_0_oriC (zs : List Nat) : List Nat := capply dom_d97_0 Sd97_0_goalM (csel (ckeys Sd97_0_xsG Sd97_0_goalM zs) Sd97_0_netG) zs
def Sd97_0_ori (zs : List Nat) : List Nat := Sd97_0_oriP (Sd97_0_oriC zs)
theorem Sd97_0_ori_ok {u ys} (h : RunD dom_d97_0 Sd97_0_goalM u ys) : RunD dom_d97_0 Sd97_0_goalM u (Sd97_0_ori ys) :=
  pickMin_runD 0 (Sd97_0_oriC ys) (capply_runD (csel (ckeys Sd97_0_xsG Sd97_0_goalM ys) Sd97_0_netG) ys h) Sd97_0_symsG (Sd97_0_oriC ys) (hk 0 (Sd97_0_oriC ys)) Sd97_0_symsG_ok (capply_runD (csel (ckeys Sd97_0_xsG Sd97_0_goalM ys) Sd97_0_netG) ys h)
def Sd97_0_Z (s : Nat) := bar dom_d97_0 Sd97_0_goalM Sd97_0_pairsG Sd97_0_r1sG Sd97_0_r2sG Sd97_0_mpG Sd97_0_SD Sd97_0_SS Sd97_0_NN Sd97_0_htAt Sd97_0_idxH Sd97_0_ori 0 Sd97_0_pool6G Sd97_0_cutHitH s
theorem Sd97_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd97_0_Z 0 i = true := by omega
theorem Sd97_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd97_0_Z 1 i = true := by omega
theorem Sd97_0_z2 : ∀ i, 0 ≤ i → i < 0 → Sd97_0_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd97_0_z3 : ∀ i, 0 ≤ i → i < 1 → Sd97_0_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd97_0_Z 3) 1 0 = true)
theorem Sd97_0_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd97_0_NN s, Sd97_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd97_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd97_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd97_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd97_0_z3 i (Nat.zero_le i) hi
def Sd97_0_RootG (s : Nat) : Bool :=
  scr dom_d97_0 Sd97_0_goalM s Sd97_0_pool6G Sd97_0_xsM || Sd97_0_cutHit s (Sd97_0_ori Sd97_0_xsM) || found Sd97_0_SS Sd97_0_NN Sd97_0_idx s (Sd97_0_ori Sd97_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd97_0_rootChecked : span Sd97_0_RootG 1 3 = true := by decide +kernel
theorem Sd97_0_proper_failG : ∀ zs ∈ Sd97_0_xsM.sublists, zs ≠ Sd97_0_xsM → unorientedCov Sd97_0_pairsG zs = false := by decide +kernel
theorem Sd97_0_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d97_0 Sd97_0_goalM s Sd97_0_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd97_0_rootChecked s hmin (by omega)
  unfold Sd97_0_RootG at hr
  rw [scr_no Sd97_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd97_0_cutHit_sound hcut (Sd97_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd97_0_SD_eq (by decide +kernel) Sd97_0_ori_ok Sd97_0_cutHitH_sound Sd97_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd97_0_ori_ok h))
theorem Sd97_0_noCircuit : Lower dom_d97_0 roots_d97_0 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d97_0 goalT := by
    have h0 : isConstB dom_d97_0 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd97_0_xsM ∧ ws.Perm zs := by
    refine ⟨Sd97_0_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd97_0_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd97_0_xsM
  · subst heq; exact Sd97_0_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd97_0_pairsG (by decide +kernel) hrun'
    have hbad := Sd97_0_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d97_0 : Lower dom_d97_0 roots_d97_0 goalT 4 := Sd97_0_noCircuit

def dom_d69_0 : Nat := 361700864190383365
set_option maxRecDepth 100000 in
def roots_d69_0 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd69_0_pairsG : List (Nat × Nat) := [(2, 18), (8, 24), (8, 40), (10, 26), (10, 42), (16, 18), (16, 24), (32, 40), (34, 42), (34, 50), (48, 50), (48, 56)]
set_option maxRecDepth 100000 in
def Sd69_0_r1sG : List Nat := [2, 8, 8, 10, 10, 16, 16, 32, 34, 34, 48, 48]
set_option maxRecDepth 100000 in
def Sd69_0_r2sG : List Nat := [18, 24, 40, 26, 42, 18, 24, 40, 42, 50, 50, 56]
def Sd69_0_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd69_0_pool6G : List Nat := []
def Sd69_0_xsM : List Nat := roots_d69_0.map (· &&& dom_d69_0)
def Sd69_0_goalM : Nat := goalT &&& dom_d69_0
def Sd69_0_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd69_0_dictT : Nat → List Nat
  | 0 => [289360691352306692, 360293467831665920, 361695345157406720, 361700864106168320]
  | _ => []
def Sd69_0_wireAt (i : Nat) : Nat := (Sd69_0_dictT (i / 64)).getD (i % 64) 0
def Sd69_0_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd69_0_stT : Nat → Nat → List (List Nat)
  | 3 => Sd69_0_stT_L3
  | _ => fun _ => []
def Sd69_0_SS (s j : Nat) : List Nat := ((Sd69_0_stT s (j / 64)).getD (j % 64) []).map Sd69_0_wireAt
def Sd69_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd69_0_SS s j).map (fun w => (w, projBit Sd69_0_r1sG w, projBit Sd69_0_r2sG w))
theorem Sd69_0_SD_eq (s j : Nat) :
    Sd69_0_SD s j = (Sd69_0_SS s j).map (fun w => (w, projBit Sd69_0_r1sG w, projBit Sd69_0_r2sG w)) := rfl
def Sd69_0_htAt (s i : Nat) : Nat := hk 0 (Sd69_0_SS s i)
def Sd69_0_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd69_0_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd69_0_btT : Nat → Nat → List Nat
  | 3 => Sd69_0_btT_L3
  | _ => fun _ => []
def Sd69_0_btAt (s b : Nat) : Nat := (Sd69_0_btT s (b / 64)).getD (b % 64) 0
def Sd69_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd69_0_htAt s) (Sd69_0_NN s) h1 4 (Sd69_0_btAt s (h1 % Sd69_0_BM s))
def Sd69_0_idx (s : Nat) (zs : List Nat) : Nat := Sd69_0_idxH s (hk 0 zs)
def Sd69_0_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd69_0_CM : Nat → Nat
  | _ => 1
def Sd69_0_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd69_0_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd69_0_cbAt (s b : Nat) : Nat := (Sd69_0_cbT s (b / 64)).getD (b % 64) 0
def Sd69_0_cpAt (s i : Nat) : Nat := (Sd69_0_cpT s (i / 64)).getD (i % 64) 0
def Sd69_0_cvAt (k : Nat) : Nat :=
  let e := (Sd69_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd69_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd69_0_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd69_0_cpAt s) (fun k => Sd69_0_checkCutByIdx s ws (Sd69_0_cvAt k)) (h1 / Sd69_0_CM s) 12
    (Sd69_0_cbAt s (h1 % Sd69_0_CM s)) (Sd69_0_cbAt s (h1 % Sd69_0_CM s + 1))
def Sd69_0_cutHit (s : Nat) (ws : List Nat) : Bool := Sd69_0_cutHitH s (hk 0 ws) ws
theorem Sd69_0_cutHitH_sound {u ys} (h : Sd69_0_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d69_0 Sd69_0_goalM u ys := by
  unfold Sd69_0_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd69_0_checkCutByIdx u ys (Sd69_0_cvAt k) = true := hk1
  unfold Sd69_0_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd69_0_cutHit_sound {u ys} (h : Sd69_0_cutHit u ys = true) : ¬ RunD dom_d69_0 Sd69_0_goalM u ys := Sd69_0_cutHitH_sound h
def Sd69_0_symsG : List (List (Nat × Nat)) := [[((3435973836 * 18446744073709551616 + 3435973836), 30), ((280375465148160 * 18446744073709551616 + 280375465148160), 8)]]
theorem Sd69_0_symsG_ok : Sd69_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d69_0 == dom_d69_0) && (applyMoves ms Sd69_0_goalM == Sd69_0_goalM)) = true := by decide +kernel
def Sd69_0_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd69_0_xsG : List Nat := []
def Sd69_0_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd69_0_symsG cz (hk 0 cz)
def Sd69_0_oriC (zs : List Nat) : List Nat := capply dom_d69_0 Sd69_0_goalM (csel (ckeys Sd69_0_xsG Sd69_0_goalM zs) Sd69_0_netG) zs
def Sd69_0_ori (zs : List Nat) : List Nat := Sd69_0_oriP (Sd69_0_oriC zs)
theorem Sd69_0_ori_ok {u ys} (h : RunD dom_d69_0 Sd69_0_goalM u ys) : RunD dom_d69_0 Sd69_0_goalM u (Sd69_0_ori ys) :=
  pickMin_runD 0 (Sd69_0_oriC ys) (capply_runD (csel (ckeys Sd69_0_xsG Sd69_0_goalM ys) Sd69_0_netG) ys h) Sd69_0_symsG (Sd69_0_oriC ys) (hk 0 (Sd69_0_oriC ys)) Sd69_0_symsG_ok (capply_runD (csel (ckeys Sd69_0_xsG Sd69_0_goalM ys) Sd69_0_netG) ys h)
def Sd69_0_Z (s : Nat) := bar dom_d69_0 Sd69_0_goalM Sd69_0_pairsG Sd69_0_r1sG Sd69_0_r2sG Sd69_0_mpG Sd69_0_SD Sd69_0_SS Sd69_0_NN Sd69_0_htAt Sd69_0_idxH Sd69_0_ori 0 Sd69_0_pool6G Sd69_0_cutHitH s
theorem Sd69_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd69_0_Z 0 i = true := by omega
theorem Sd69_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd69_0_Z 1 i = true := by omega
theorem Sd69_0_z2 : ∀ i, 0 ≤ i → i < 0 → Sd69_0_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd69_0_z3 : ∀ i, 0 ≤ i → i < 1 → Sd69_0_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd69_0_Z 3) 1 0 = true)
theorem Sd69_0_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd69_0_NN s, Sd69_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd69_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd69_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd69_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd69_0_z3 i (Nat.zero_le i) hi
def Sd69_0_RootG (s : Nat) : Bool :=
  scr dom_d69_0 Sd69_0_goalM s Sd69_0_pool6G Sd69_0_xsM || Sd69_0_cutHit s (Sd69_0_ori Sd69_0_xsM) || found Sd69_0_SS Sd69_0_NN Sd69_0_idx s (Sd69_0_ori Sd69_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd69_0_rootChecked : span Sd69_0_RootG 1 3 = true := by decide +kernel
theorem Sd69_0_proper_failG : ∀ zs ∈ Sd69_0_xsM.sublists, zs ≠ Sd69_0_xsM → unorientedCov Sd69_0_pairsG zs = false := by decide +kernel
theorem Sd69_0_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d69_0 Sd69_0_goalM s Sd69_0_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd69_0_rootChecked s hmin (by omega)
  unfold Sd69_0_RootG at hr
  rw [scr_no Sd69_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd69_0_cutHit_sound hcut (Sd69_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd69_0_SD_eq (by decide +kernel) Sd69_0_ori_ok Sd69_0_cutHitH_sound Sd69_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd69_0_ori_ok h))
theorem Sd69_0_noCircuit : Lower dom_d69_0 roots_d69_0 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d69_0 goalT := by
    have h0 : isConstB dom_d69_0 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd69_0_xsM ∧ ws.Perm zs := by
    refine ⟨Sd69_0_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd69_0_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd69_0_xsM
  · subst heq; exact Sd69_0_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd69_0_pairsG (by decide +kernel) hrun'
    have hbad := Sd69_0_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d69_0 : Lower dom_d69_0 roots_d69_0 goalT 4 := Sd69_0_noCircuit

def dom_d65_0 : Nat := 6148914691236517205
set_option maxRecDepth 100000 in
def roots_d65_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd65_0_pairsG : List (Nat × Nat) := [(2, 18), (4, 12), (4, 36), (6, 14), (6, 22), (6, 38), (8, 12), (8, 24), (8, 40), (10, 14), (10, 26), (10, 42), (16, 18), (16, 24), (20, 22), (20, 28), (20, 52), (32, 36), (32, 40), (34, 38), (34, 42), (34, 50), (48, 50), (48, 52), (48, 56)]
set_option maxRecDepth 100000 in
def Sd65_0_r1sG : List Nat := [2, 4, 4, 6, 6, 6, 8, 8, 8, 10, 10, 10, 16, 16, 20, 20, 20, 32, 32, 34, 34, 34, 48, 48, 48]
set_option maxRecDepth 100000 in
def Sd65_0_r2sG : List Nat := [18, 12, 36, 14, 22, 38, 12, 24, 40, 14, 26, 42, 18, 24, 22, 28, 52, 36, 40, 38, 42, 50, 50, 52, 56]
def Sd65_0_mpG : Nat := 2 ^ 25 - 1
set_option maxRecDepth 100000 in
def Sd65_0_pool6G : List Nat := []
def Sd65_0_xsM : List Nat := roots_d65_0.map (· &&& dom_d65_0)
def Sd65_0_goalM : Nat := goalT &&& dom_d65_0
def Sd65_0_NN : Nat → Nat
  | 5 => 5
  | 6 => 1
  | _ => 0
def Sd65_0_dictT : Nat → List Nat
  | 0 => [4919131752989213764, 5787213827046133840, 6124988953138320640, 6148820867675914240, 6148914689804861440, 6148914691152302160, 23925738098196565, 6148914691230946560, 1431655765]
  | _ => []
def Sd65_0_wireAt (i : Nat) : Nat := (Sd65_0_dictT (i / 64)).getD (i % 64) 0
def Sd65_0_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4, 5], [6, 0, 1, 3, 4], [6, 0, 1, 2, 3, 4], [0, 1, 2, 3, 4, 7], [8, 0, 1, 2, 3]]
  | _ => []
def Sd65_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4]]
  | _ => []
def Sd65_0_stT : Nat → Nat → List (List Nat)
  | 5 => Sd65_0_stT_L5
  | 6 => Sd65_0_stT_L6
  | _ => fun _ => []
def Sd65_0_SS (s j : Nat) : List Nat := ((Sd65_0_stT s (j / 64)).getD (j % 64) []).map Sd65_0_wireAt
def Sd65_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd65_0_SS s j).map (fun w => (w, projBit Sd65_0_r1sG w, projBit Sd65_0_r2sG w))
theorem Sd65_0_SD_eq (s j : Nat) :
    Sd65_0_SD s j = (Sd65_0_SS s j).map (fun w => (w, projBit Sd65_0_r1sG w, projBit Sd65_0_r2sG w)) := rfl
def Sd65_0_htAt (s i : Nat) : Nat := hk 0 (Sd65_0_SS s i)
def Sd65_0_BM : Nat → Nat
  | 5 => 8
  | 6 => 2
  | _ => 1
def Sd65_0_btT_L5 : Nat → List Nat
  | 0 => [0, 1, 2, 2, 2, 2, 3, 3]
  | _ => []
def Sd65_0_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd65_0_btT : Nat → Nat → List Nat
  | 5 => Sd65_0_btT_L5
  | 6 => Sd65_0_btT_L6
  | _ => fun _ => []
def Sd65_0_btAt (s b : Nat) : Nat := (Sd65_0_btT s (b / 64)).getD (b % 64) 0
def Sd65_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd65_0_htAt s) (Sd65_0_NN s) h1 4 (Sd65_0_btAt s (h1 % Sd65_0_BM s))
def Sd65_0_idx (s : Nat) (zs : List Nat) : Nat := Sd65_0_idxH s (hk 0 zs)
def Sd65_0_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (3, 0), (2, 0), (4, 0), (1, 0)]
  | _ => []
def Sd65_0_CM : Nat → Nat
  | 4 => 3
  | 5 => 11
  | _ => 1
def Sd65_0_cpT_L4 : Nat → List Nat
  | 0 => [4617218686976, 23929545162752, 88530773671938, 4877752926209, 26452431929346]
  | _ => []
def Sd65_0_cpT_L5 : Nat → List Nat
  | 0 => [13376852262915, 15596431343616, 16482448965634, 1866801610753, 20036007034880, 24902067552258, 6284735283200, 7449231884288, 4132526882816, 20904231567363, 2621040492547, 15841195524096, 24411301937152, 12929299185667, 16200226570243, 8134846775296, 23331384721409, 1259241406464, 2839336386564, 25331517358080]
  | _ => []
def Sd65_0_cpT : Nat → Nat → List Nat
  | 4 => Sd65_0_cpT_L4
  | 5 => Sd65_0_cpT_L5
  | _ => fun _ => []
def Sd65_0_cbT_L4 : Nat → List Nat
  | 0 => [0, 2, 3, 5]
  | _ => []
def Sd65_0_cbT_L5 : Nat → List Nat
  | 0 => [0, 3, 6, 8, 10, 12, 13, 14, 15, 17, 18, 20]
  | _ => []
def Sd65_0_cbT : Nat → Nat → List Nat
  | 4 => Sd65_0_cbT_L4
  | 5 => Sd65_0_cbT_L5
  | _ => fun _ => []
def Sd65_0_cbAt (s b : Nat) : Nat := (Sd65_0_cbT s (b / 64)).getD (b % 64) 0
def Sd65_0_cpAt (s i : Nat) : Nat := (Sd65_0_cpT s (i / 64)).getD (i % 64) 0
def Sd65_0_cvAt (k : Nat) : Nat :=
  let e := (Sd65_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd65_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d67_0 roots_d67_0 5 s ws hint
  | 1 => checkCutEntry dom_d67_2 roots_d67_2 5 s ws hint
  | 2 => checkCutEntry dom_d97_0 roots_d97_0 4 s ws hint
  | 3 => checkCutEntry dom_d69_0 roots_d69_0 4 s ws hint
  | 4 => checkCutEntry dom_d83_0 roots_d83_0 4 s ws hint
  | _ => false
def Sd65_0_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd65_0_cpAt s) (fun k => Sd65_0_checkCutByIdx s ws (Sd65_0_cvAt k)) (h1 / Sd65_0_CM s) 12
    (Sd65_0_cbAt s (h1 % Sd65_0_CM s)) (Sd65_0_cbAt s (h1 % Sd65_0_CM s + 1))
def Sd65_0_cutHit (s : Nat) (ws : List Nat) : Bool := Sd65_0_cutHitH s (hk 0 ws) ws
theorem Sd65_0_cutHitH_sound {u ys} (h : Sd65_0_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d65_0 Sd65_0_goalM u ys := by
  unfold Sd65_0_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd65_0_checkCutByIdx u ys (Sd65_0_cvAt k) = true := hk1
  unfold Sd65_0_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d67_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d67_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d97_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d69_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d83_0 _ hc
  · contradiction
theorem Sd65_0_cutHit_sound {u ys} (h : Sd65_0_cutHit u ys = true) : ¬ RunD dom_d65_0 Sd65_0_goalM u ys := Sd65_0_cutHitH_sound h
def Sd65_0_symsG : List (List (Nat × Nat)) := []
theorem Sd65_0_symsG_ok : Sd65_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d65_0 == dom_d65_0) && (applyMoves ms Sd65_0_goalM == Sd65_0_goalM)) = true := by decide +kernel
def Sd65_0_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (4042322160 * 18446744073709551616 + 4042322160), 28)]
set_option maxRecDepth 100000 in
def Sd65_0_xsG : List Nat := [5787213827046133840, 6148914689804861440]
def Sd65_0_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd65_0_symsG cz (hk 0 cz)
def Sd65_0_oriC (zs : List Nat) : List Nat := capply dom_d65_0 Sd65_0_goalM (csel (ckeys Sd65_0_xsG Sd65_0_goalM zs) Sd65_0_netG) zs
def Sd65_0_ori (zs : List Nat) : List Nat := Sd65_0_oriP (Sd65_0_oriC zs)
theorem Sd65_0_ori_ok {u ys} (h : RunD dom_d65_0 Sd65_0_goalM u ys) : RunD dom_d65_0 Sd65_0_goalM u (Sd65_0_ori ys) :=
  pickMin_runD 0 (Sd65_0_oriC ys) (capply_runD (csel (ckeys Sd65_0_xsG Sd65_0_goalM ys) Sd65_0_netG) ys h) Sd65_0_symsG (Sd65_0_oriC ys) (hk 0 (Sd65_0_oriC ys)) Sd65_0_symsG_ok (capply_runD (csel (ckeys Sd65_0_xsG Sd65_0_goalM ys) Sd65_0_netG) ys h)
def Sd65_0_Z (s : Nat) := bar dom_d65_0 Sd65_0_goalM Sd65_0_pairsG Sd65_0_r1sG Sd65_0_r2sG Sd65_0_mpG Sd65_0_SD Sd65_0_SS Sd65_0_NN Sd65_0_htAt Sd65_0_idxH Sd65_0_ori 0 Sd65_0_pool6G Sd65_0_cutHitH s
theorem Sd65_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd65_0_Z 0 i = true := by omega
theorem Sd65_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd65_0_Z 1 i = true := by omega
theorem Sd65_0_z2 : ∀ i, 0 ≤ i → i < 0 → Sd65_0_Z 2 i = true := by omega
theorem Sd65_0_z3 : ∀ i, 0 ≤ i → i < 0 → Sd65_0_Z 3 i = true := by omega
theorem Sd65_0_z4 : ∀ i, 0 ≤ i → i < 0 → Sd65_0_Z 4 i = true := by omega
theorem Sd65_0_z5_0 : span (Sd65_0_Z 5) 4 0 = true := by decide +kernel
theorem Sd65_0_z5_1 : span (Sd65_0_Z 5) 1 4 = true := by decide +kernel
theorem Sd65_0_z5 : ∀ i, 0 ≤ i → i < 5 → Sd65_0_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd65_0_z5_0 i (by omega) (by omega) else span_ok Sd65_0_z5_1 i (by omega) (by omega))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd65_0_z6 : ∀ i, 0 ≤ i → i < 1 → Sd65_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd65_0_Z 6) 1 0 = true)
theorem Sd65_0_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd65_0_NN s, Sd65_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd65_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd65_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd65_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd65_0_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd65_0_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd65_0_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd65_0_z6 i (Nat.zero_le i) hi
def Sd65_0_RootG (s : Nat) : Bool :=
  scr dom_d65_0 Sd65_0_goalM s Sd65_0_pool6G Sd65_0_xsM || Sd65_0_cutHit s (Sd65_0_ori Sd65_0_xsM) || found Sd65_0_SS Sd65_0_NN Sd65_0_idx s (Sd65_0_ori Sd65_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd65_0_rootChecked : span Sd65_0_RootG 3 4 = true := by decide +kernel
theorem Sd65_0_proper_failG : ∀ zs ∈ Sd65_0_xsM.sublists, zs ≠ Sd65_0_xsM → unorientedCov Sd65_0_pairsG zs = false := by decide +kernel
theorem Sd65_0_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d65_0 Sd65_0_goalM s Sd65_0_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd65_0_rootChecked s hmin (by omega)
  unfold Sd65_0_RootG at hr
  rw [scr_no Sd65_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd65_0_cutHit_sound hcut (Sd65_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd65_0_SD_eq (by decide +kernel) Sd65_0_ori_ok Sd65_0_cutHitH_sound Sd65_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd65_0_ori_ok h))
theorem Sd65_0_noCircuit : Lower dom_d65_0 roots_d65_0 goalT 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d65_0 goalT := by
    have h0 : isConstB dom_d65_0 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd65_0_xsM ∧ ws.Perm zs := by
    refine ⟨Sd65_0_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd65_0_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd65_0_xsM
  · subst heq; exact Sd65_0_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd65_0_pairsG (by decide +kernel) hrun'
    have hbad := Sd65_0_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d65_0 : Lower dom_d65_0 roots_d65_0 goalT 7 := Sd65_0_noCircuit

def dom_d97_1 : Nat := 2863311530
set_option maxRecDepth 100000 in
def roots_d97_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

theorem low_d97_1 : Lower dom_d97_1 roots_d97_1 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(2290649224, 17, 19)] (by decide +kernel) (by decide +kernel) low_d99_1

def dom_d72_0 : Nat := 71777214294589695
set_option maxRecDepth 100000 in
def roots_d72_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d72_0 : Lower dom_d72_0 roots_d72_0 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(57421771435671756, 16, 18)] (by decide +kernel) (by decide +kernel) low_d74_0

def dom_d88_16 : Nat := 71776119077928960
set_option maxRecDepth 100000 in
def roots_d88_16 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

theorem low_d88_16 : Lower dom_d88_16 roots_d88_16 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(57420895262343168, 16, 18)] (by decide +kernel) (by decide +kernel) low_d90_16

def dom_d66_2 : Nat := 14757395258967641292
set_option maxRecDepth 100000 in
def roots_d66_2 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d66_2 : Lower dom_d66_2 roots_d66_2 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(9838263505978427528, 34, 35)] (by decide +kernel) (by decide +kernel) low_d67_2

def dom_d82_2 : Nat := 225176545447116
set_option maxRecDepth 100000 in
def roots_d82_2 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

theorem low_d82_2 : Lower dom_d82_2 roots_d82_2 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(150117696964744, 34, 35)] (by decide +kernel) (by decide +kernel) low_d83_2

def dom_d64_0 : Nat := 18446744073709551615
set_option maxRecDepth 100000 in
def roots_d64_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd64_0_pairsG : List (Nat × Nat) := [(1, 33), (2, 18), (3, 19), (3, 35), (4, 12), (4, 36), (5, 13), (5, 21), (5, 37), (6, 14), (6, 22), (6, 38), (7, 15), (7, 23), (7, 39), (8, 12), (8, 24), (8, 40), (9, 13), (9, 25), (9, 41), (10, 14), (10, 26), (10, 42), (11, 15), (11, 27), (11, 43), (16, 18), (16, 24), (17, 19), (17, 21), (17, 25), (17, 49), (20, 21), (20, 22), (20, 28), (20, 52), (32, 33), (32, 36), (32, 40), (34, 35), (34, 38), (34, 42), (34, 50), (48, 49), (48, 50), (48, 52), (48, 56)]
set_option maxRecDepth 100000 in
def Sd64_0_r1sG : List Nat := [1, 2, 3, 3, 4, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 8, 9, 9, 9, 10, 10, 10, 11, 11, 11, 16, 16, 17, 17, 17, 17, 20, 20, 20, 20, 32, 32, 32, 34, 34, 34, 34, 48, 48, 48, 48]
set_option maxRecDepth 100000 in
def Sd64_0_r2sG : List Nat := [33, 18, 19, 35, 12, 36, 13, 21, 37, 14, 22, 38, 15, 23, 39, 12, 24, 40, 13, 25, 41, 14, 26, 42, 15, 27, 43, 18, 24, 19, 21, 25, 49, 21, 22, 28, 52, 33, 36, 40, 35, 38, 42, 50, 49, 50, 52, 56]
def Sd64_0_mpG : Nat := 2 ^ 48 - 1
set_option maxRecDepth 100000 in
def Sd64_0_pool6G : List Nat := []
def Sd64_0_xsM : List Nat := roots_d64_0.map (· &&& dom_d64_0)
def Sd64_0_goalM : Nat := goalT &&& dom_d64_0
def Sd64_0_NN : Nat → Nat
  | 2 => 2
  | 3 => 13
  | 4 => 53
  | 5 => 139
  | 6 => 330
  | 7 => 237
  | 8 => 27
  | 9 => 1
  | _ => 0
def Sd64_0_dictT : Nat → List Nat
  | 0 => [12297829382304604320, 18445899635891175372, 18446744009285038080, 14757395258967641292, 18445336677344935840, 12297829382473034410, 18445618178094268416, 18446744009285041920, 18446744073456906480, 18422818335610699680, 18442521884366008320, 18446462603027742720, 18442521884617670400, 18442521884617666560, 17361641477096079360, 18432388630850633676, 18446742978492887040, 18445883091677085696, 18446742978492890880, 17361641481122672640, 18422818335359037600, 18374966859414961920, 18374966859163299840, 18442240478360371200, 18442521884633399280, 18445899635840842956, 18446744073441177600, 18445336675919506090, 17361641481138401520, 18446744073692839680, 18446744069414584320, 18432107379212156928, 18422818335611355050, 18441958926039448812, 18445843354639715532, 18442521884381737200, 18374966859414958080, 14757451553104003071, 18445899635035524300, 18432388630800301260, 18446744073708564720, 18445336677261703850, 18432332555757604044, 18445336677082787840, 18422818335358976000, 18229723555192175820, 18446742978240245760, 18446462602775101440, 18446744073709547760, 18442505391943188480, 18085043208171727530, 18446744073708568560, 18446744073620093610, 18442505391958978800, 4294967295, 17361641477348724495, 18442505387664998400, 18442521880339415040, 281470681808895, 18445336677350834170, 17294086455919964160, 268374015, 4222189076152335, 1085102592571150095]
  | 1 => [17298308644996116495, 18446744073456844800, 18085043209513904810, 18446744073692774400, 17361641481122611200, 4222189091881215, 252645135, 18446727516610621680, 18379189048491114255, 18374686483949813760, 16711935, 18374966855136706560, 4222189327814415, 18374966855153418495, 18445336673056194560, 6148914691236517205, 18445331178361367210, 18374966859415944975, 71777214294589695, 18446744073708568320, 18446744072277895850, 18216212550151634124, 16777215, 23925738098196565, 14757395259823292364, 1083695196212432650, 18446744069667229455, 17339123139398922400, 18225219886847425772, 18442520853841248000, 18446462598732840960, 18446744073709486080, 18446726485818470400, 12297829382472379040, 1085086035472220160, 18446479160126672655, 4042322160, 18446742978492825600, 18422724877122972330, 18446744069430313200, 18062524867779689130, 18446744009284059120, 12658122850304700330, 17361641481138339840, 47851476196393130, 18432388629994982604, 17361641481139384575, 18422818334185269930, 4238681750572815, 17361376567555522560, 4294963440, 18442521884628156320, 18446462603011031040, 4223219868303615, 252706815, 14973571339666640844, 67555025218437360, 18446744069415567375, 17361641479790960800, 14355442858917939, 1085102592571146240, 1085102592318504960, 1107620934310629215, 18229723554386857164]
  | 2 => [4293984240, 1095233372415, 1085102528146640640, 4294967040, 18446742978476179200, 983055, 18378925165700386575, 1080880403494997760, 18446727516610560000, 1085102592570167040, 18446744073456906240, 18446727516357980400, 71777214293606640, 18445320141726740720, 16557351571215, 18374966859430690800, 18379189044464520975, 12297829382557249455, 18446650250148948650, 18422537230001766400, 18085043209519168250, 17361640450346250240, 71777214277877760, 4294901760, 12659530246663417775, 4278255360, 18442240478376099840]
  | _ => []
def Sd64_0_wireAt (i : Nat) : Nat := (Sd64_0_dictT (i / 64)).getD (i % 64) 0
def Sd64_0_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2], [3, 4, 2]]
  | _ => []
def Sd64_0_stT_L3 : Nat → List (List Nat)
  | 0 => [[5, 6, 7, 8], [3, 9, 10, 11], [0, 10, 1, 11], [0, 3, 12, 2], [0, 3, 13, 11], [3, 10, 4, 11], [0, 14, 15, 16], [3, 14, 9, 16], [0, 3, 12, 16], [5, 17, 18, 8], [19, 20, 15, 11], [0, 15, 10, 11], [5, 1, 2, 8]]
  | _ => []
def Sd64_0_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 3, 21, 10, 11], [0, 14, 22, 15, 11], [5, 3, 23, 7, 8], [5, 3, 12, 16, 8], [5, 24, 25, 11, 26], [3, 24, 27, 11, 26], [28, 20, 15, 11, 29], [3, 19, 20, 11, 29], [5, 28, 17, 18, 30], [5, 3, 12, 2, 8], [3, 19, 21, 20, 11], [5, 14, 15, 16, 8], [5, 12, 25, 11, 8], [5, 14, 31, 18, 8], [0, 28, 15, 16, 30], [19, 32, 15, 11, 8], [3, 28, 9, 16, 30], [0, 12, 1, 11, 8], [28, 20, 33, 11, 29], [5, 12, 34, 11, 8], [5, 35, 25, 11, 29], [0, 3, 14, 36, 11], [5, 37, 12, 11, 8], [5, 10, 1, 11, 8], [0, 15, 12, 11, 8], [5, 24, 38, 11, 26], [3, 9, 12, 11, 8], [5, 39, 12, 11, 8], [5, 3, 13, 11, 8], [5, 28, 6, 7, 30], [0, 3, 10, 12, 11], [5, 31, 12, 11, 8], [5, 12, 6, 11, 8], [3, 12, 4, 11, 8], [5, 15, 10, 11, 8], [5, 3, 12, 11, 40], [3, 24, 41, 11, 26], [5, 42, 12, 11, 8], [0, 3, 14, 21, 16], [5, 21, 17, 11, 8], [5, 1, 11, 7, 8], [3, 20, 24, 11, 29], [5, 3, 24, 43, 11], [3, 28, 44, 11, 29], [5, 45, 35, 11, 29], [5, 28, 31, 46, 30], [5, 3, 12, 47, 48], [0, 3, 12, 11, 48], [3, 14, 22, 9, 11], [5, 3, 49, 18, 8], [0, 3, 22, 12, 11], [28, 50, 31, 18, 30], [5, 3, 10, 11, 51]]
  | _ => []
def Sd64_0_stT_L5 : Nat → List (List Nat)
  | 0 => [[5, 3, 24, 11, 26, 52], [5, 3, 53, 12, 11, 30], [3, 28, 20, 11, 8, 29], [54, 5, 28, 31, 18], [5, 3, 55, 21, 11, 8], [5, 3, 21, 56, 11, 40], [5, 3, 57, 24, 11, 26], [3, 14, 21, 9, 11, 8], [58, 5, 3, 12, 11, 8], [5, 3, 14, 22, 11, 51], [3, 28, 21, 20, 11, 29], [3, 28, 22, 9, 11, 30], [5, 28, 42, 12, 11, 30], [3, 50, 21, 53, 11, 30], [5, 3, 12, 47, 11, 8], [5, 3, 24, 59, 11, 26], [5, 3, 14, 21, 16, 8], [5, 28, 1, 11, 7, 30], [5, 3, 60, 57, 11, 51], [5, 3, 14, 36, 11, 8], [5, 14, 21, 39, 11, 8], [19, 28, 32, 15, 11, 30], [5, 37, 14, 21, 11, 8], [5, 15, 12, 11, 8], [61, 5, 3, 24, 11], [28, 21, 20, 33, 11, 30], [5, 3, 12, 11, 8, 48], [5, 28, 31, 12, 11, 30], [5, 3, 24, 11, 26, 8], [3, 19, 32, 24, 11, 30], [5, 28, 15, 11, 46, 30], [5, 21, 12, 1, 11, 8], [28, 50, 21, 31, 11, 30], [62, 5, 3, 24, 11, 26], [3, 19, 21, 32, 11, 8], [63, 5, 28, 31, 18, 30], [5, 3, 64, 11, 30], [5, 28, 15, 16, 30, 8], [3, 28, 32, 11, 65, 29], [5, 3, 10, 24, 11, 30], [3, 28, 66, 21, 11, 67], [0, 28, 22, 15, 11, 30], [0, 3, 28, 21, 16, 30], [5, 3, 14, 21, 47, 48], [63, 5, 31, 18, 30], [5, 3, 21, 10, 11, 8], [5, 3, 68, 21, 11, 40], [0, 3, 28, 36, 11, 30], [3, 21, 20, 24, 11, 30], [0, 3, 22, 24, 11, 30], [5, 3, 10, 12, 11, 8], [37, 28, 50, 21, 11, 30], [69, 5, 3, 12, 11, 8], [5, 14, 22, 15, 11, 8], [5, 19, 15, 24, 11, 30], [5, 28, 12, 1, 11, 8], [0, 3, 14, 22, 21, 11], [5, 3, 10, 35, 11, 29], [0, 3, 12, 11, 8], [63, 5, 3, 35, 11, 29], [5, 19, 21, 15, 11, 8], [5, 3, 10, 24, 11, 26], [5, 3, 12, 11, 8, 51], [58, 5, 3, 12, 8]]
  | 1 => [[70, 5, 3, 12, 11], [5, 3, 35, 11, 29, 51], [28, 45, 32, 11, 30, 29], [28, 21, 20, 15, 11, 30], [0, 14, 21, 15, 11, 8], [5, 60, 24, 38, 11, 30], [5, 3, 12, 11, 71, 8], [5, 3, 24, 11, 26, 51], [3, 28, 20, 11, 29], [5, 37, 28, 12, 11, 30], [28, 72, 32, 15, 11, 30], [5, 28, 12, 34, 11, 30], [3, 19, 32, 11, 8, 29], [5, 3, 55, 21, 11], [5, 3, 14, 73, 18, 8], [28, 32, 15, 11, 8, 29], [5, 3, 64, 24, 11, 30], [74, 5, 3, 35, 11, 29], [5, 28, 45, 75, 11, 29], [5, 14, 15, 11, 18, 8], [76, 5, 3, 11, 29], [5, 12, 1, 11, 8], [3, 32, 24, 11, 8, 29], [5, 3, 28, 77, 11], [5, 3, 60, 24, 78, 11], [3, 19, 32, 11, 30, 51], [5, 28, 21, 17, 11, 30], [5, 3, 23, 12, 11, 8], [0, 3, 21, 12, 11, 8], [79, 3, 24, 11, 26], [5, 14, 21, 42, 11, 8], [5, 21, 15, 12, 11, 8], [5, 3, 73, 12, 11, 8], [5, 3, 12, 11, 7, 8], [74, 5, 3, 35, 11], [3, 28, 50, 73, 18, 30], [69, 5, 3, 11, 8], [5, 3, 28, 23, 7, 30], [5, 3, 28, 77, 11, 29], [3, 21, 53, 80, 11, 30], [5, 3, 22, 12, 11, 8], [5, 14, 21, 31, 11, 8], [5, 3, 28, 10, 11, 29], [3, 28, 9, 11, 8, 29], [5, 15, 24, 11, 8, 29], [5, 28, 81, 15, 11, 30], [5, 3, 21, 49, 11, 8], [28, 50, 15, 11, 18, 30], [5, 3, 19, 75, 11, 51], [5, 3, 12, 11, 18, 8], [0, 3, 28, 22, 11, 29], [62, 5, 3, 11, 26], [5, 3, 19, 35, 11, 29], [5, 28, 15, 12, 11, 8], [3, 60, 24, 27, 11, 30], [5, 28, 12, 6, 11, 30], [28, 50, 21, 42, 11, 30], [3, 28, 21, 44, 11, 30], [5, 3, 12, 24, 11, 8], [82, 5, 3, 12, 11, 8], [5, 3, 28, 12, 11, 67], [76, 5, 3, 35, 11, 29], [54, 5, 3, 24, 11, 26], [70, 5, 3, 12, 11, 8]]
  | 2 => [[3, 28, 32, 11, 30, 83], [5, 28, 31, 18, 30, 8], [0, 3, 14, 21, 11, 48], [3, 28, 50, 21, 11, 67], [5, 3, 24, 11, 84, 26], [5, 14, 28, 31, 18, 30], [54, 5, 28, 31, 18, 30], [61, 5, 3, 24, 11, 26], [5, 3, 28, 49, 18, 30], [5, 3, 14, 21, 11, 40], [0, 3, 24, 11, 8, 29]]
  | _ => []
def Sd64_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[63, 5, 3, 21, 11, 67], [5, 3, 14, 22, 21, 11, 8], [63, 5, 3, 73, 18, 30], [76, 5, 3, 21, 11, 30], [54, 5, 28, 85, 21, 11, 30], [28, 21, 32, 15, 11, 30, 8], [82, 63, 3, 32, 11, 30], [5, 3, 28, 73, 12, 11, 30], [86, 5, 3, 28, 21, 11, 67], [58, 87, 3, 28, 21, 30], [63, 5, 3, 75, 11, 29], [54, 5, 88, 28, 21, 11], [89, 5, 3, 28, 21, 11, 30], [62, 5, 3, 60, 24, 11, 30], [5, 28, 21, 15, 11, 30, 90], [61, 5, 3, 28, 21, 11], [5, 37, 14, 28, 21, 11, 30], [91, 28, 92, 21, 32, 11, 30], [0, 3, 28, 21, 11, 30, 48], [5, 3, 24, 11, 26], [3, 28, 32, 93, 11, 30], [5, 3, 21, 56, 53, 11, 30], [63, 5, 3, 21, 94, 95], [3, 28, 21, 32, 11, 8, 29], [5, 3, 28, 21, 96, 30, 8], [63, 79, 21, 15, 11, 30], [54, 5, 3, 28, 21, 11, 67], [62, 5, 3, 60, 11, 30], [54, 5, 3, 28, 73, 18, 30], [97, 3, 28, 21, 11, 30, 51], [54, 5, 28, 21, 42, 11], [98, 5, 3, 21, 99, 30], [5, 3, 28, 73, 18, 30, 8], [63, 3, 50, 21, 11, 30], [100, 5, 3, 21, 24, 11, 30], [5, 3, 28, 21, 11, 30, 83], [63, 5, 3, 21, 101, 30], [54, 63, 3, 21, 32, 11], [79, 3, 28, 21, 11, 26], [63, 3, 21, 102, 11, 30], [58, 5, 3, 28, 12, 30], [5, 3, 28, 12, 11, 18, 30], [63, 5, 3, 21, 11, 26], [5, 3, 28, 21, 11, 30, 103], [63, 3, 104, 21, 11, 30], [5, 3, 19, 21, 24, 11, 30], [5, 3, 19, 24, 11, 30], [63, 5, 85, 21, 11, 30], [5, 3, 28, 21, 96, 30, 84], [63, 5, 3, 28, 75, 11, 29], [5, 3, 28, 21, 11, 105, 30], [0, 3, 21, 24, 11, 30, 8], [54, 5, 37, 28, 21, 11], [3, 28, 50, 21, 24, 11, 30], [69, 5, 3, 28, 21, 11, 30], [69, 5, 3, 28, 11, 30], [5, 3, 19, 21, 11, 30, 8], [82, 63, 79, 3, 11, 30], [63, 106, 3, 21, 11, 30], [5, 3, 68, 28, 21, 11, 67], [5, 28, 21, 15, 11, 30, 51], [5, 3, 28, 23, 12, 11, 30], [5, 3, 28, 24, 11, 26], [3, 28, 21, 32, 11, 30, 65]]
  | 1 => [[63, 5, 3, 28, 21, 94, 95], [5, 3, 14, 28, 73, 18, 30], [3, 28, 21, 9, 11, 30, 8], [3, 91, 21, 32, 24, 11, 30], [54, 28, 21, 32, 15, 11], [5, 3, 14, 21, 24, 11, 8], [5, 3, 14, 21, 11, 8, 48], [58, 63, 5, 37, 21, 30], [5, 3, 28, 21, 11, 26, 8], [70, 3, 28, 21, 32, 11, 30], [5, 3, 107, 21, 11, 30, 8], [5, 28, 21, 39, 11, 30, 8], [58, 63, 79, 3, 21, 30], [58, 3, 28, 32, 30, 29], [3, 28, 50, 21, 11, 71, 30], [108, 82, 63, 3, 11, 30], [5, 28, 85, 21, 11, 30, 8], [3, 28, 21, 72, 32, 11, 30], [5, 3, 28, 75, 11, 29, 51], [63, 5, 28, 21, 109, 11, 30], [5, 3, 28, 21, 24, 78, 11], [3, 19, 28, 21, 32, 11, 30], [63, 28, 21, 32, 15, 11, 30], [5, 3, 91, 21, 24, 11, 30], [58, 3, 28, 50, 21, 11, 30], [54, 5, 3, 60, 24, 11, 30], [5, 3, 28, 110, 21, 11, 30], [54, 82, 63, 5, 3, 11], [74, 3, 28, 32, 11, 30, 29], [63, 3, 28, 21, 111, 11, 30], [5, 3, 28, 21, 11, 30, 40], [82, 79, 28, 15, 11, 30], [70, 5, 3, 28, 21, 11, 30], [54, 5, 3, 21, 53, 11, 30], [54, 5, 3, 28, 21, 96], [54, 63, 79, 3, 21, 11], [82, 63, 5, 15, 11, 30], [58, 63, 3, 21, 32, 30], [5, 3, 28, 21, 11, 84, 26], [5, 3, 21, 53, 11, 30, 8], [82, 3, 28, 50, 21, 11, 30], [82, 3, 28, 50, 11, 30], [3, 28, 32, 11, 8, 29], [5, 3, 19, 21, 11, 30, 51], [54, 5, 3, 28, 73, 18], [5, 3, 28, 24, 11, 8, 29], [63, 106, 3, 28, 21, 11, 30], [112, 5, 3, 21, 53, 11, 30], [54, 82, 3, 28, 32, 11], [5, 3, 28, 21, 11, 8, 67], [5, 28, 31, 18, 30], [3, 19, 28, 32, 11, 30, 29], [54, 5, 3, 113, 21, 71, 30], [63, 5, 3, 21, 35, 11, 30], [114, 5, 3, 28, 21, 11, 30], [58, 63, 5, 21, 15, 30], [5, 3, 22, 24, 11, 30, 8], [5, 28, 21, 15, 11, 8, 29], [5, 3, 28, 21, 115, 11, 30], [63, 5, 3, 28, 21, 11, 67], [63, 5, 3, 28, 73, 18, 30], [76, 5, 3, 28, 21, 11, 30], [3, 113, 28, 32, 11, 30, 29], [5, 3, 28, 21, 47, 30, 48]]
  | 2 => [[5, 3, 14, 21, 11, 8, 51], [54, 79, 28, 21, 15, 11], [3, 28, 32, 116, 11, 30, 29], [117, 5, 3, 28, 21, 11, 30], [54, 63, 5, 21, 15, 11], [118, 5, 3, 28, 21, 11, 30], [28, 92, 21, 32, 11, 30], [5, 3, 28, 36, 11, 30, 8], [79, 3, 60, 24, 11, 30], [63, 5, 119, 21, 11, 30], [120, 5, 3, 21, 11, 30, 8], [5, 3, 60, 24, 11, 30, 51], [5, 3, 28, 12, 24, 11, 30], [28, 50, 21, 15, 11, 30], [5, 3, 14, 28, 21, 11, 67], [5, 28, 21, 12, 1, 11, 30], [74, 3, 28, 21, 32, 11, 30], [5, 28, 12, 1, 11, 30], [74, 3, 28, 32, 11, 30], [5, 3, 28, 21, 11, 26, 52], [54, 5, 28, 15, 11, 18, 30], [58, 82, 63, 5, 3, 30], [112, 5, 3, 21, 11, 30], [5, 3, 28, 21, 11, 30, 121], [0, 3, 28, 21, 11, 30, 51], [54, 5, 28, 85, 21, 11], [63, 5, 21, 31, 11, 30], [5, 3, 28, 21, 16, 30, 8], [5, 3, 19, 21, 11, 8, 29], [63, 5, 3, 28, 21, 101, 30], [3, 28, 50, 73, 21, 11, 30], [87, 63, 3, 21, 11, 30], [5, 3, 122, 21, 11, 71, 30], [63, 3, 28, 21, 102, 11, 30], [74, 5, 28, 21, 15, 11, 30], [74, 5, 3, 28, 21, 11, 30], [5, 14, 21, 15, 11, 8], [62, 3, 28, 21, 32, 11, 30], [54, 82, 79, 3, 28, 11], [123, 63, 5, 21, 11, 30], [100, 5, 28, 21, 15, 11, 30], [124, 5, 3, 28, 21, 11, 30], [70, 5, 28, 21, 15, 11, 30], [5, 3, 60, 24, 11, 30, 8], [5, 3, 21, 57, 24, 11, 8], [125, 5, 3, 21, 11, 90], [5, 3, 28, 21, 49, 11, 30], [126, 3, 28, 21, 32, 11, 30], [5, 3, 14, 21, 11, 71, 8], [5, 28, 45, 21, 11, 30, 29], [5, 28, 21, 72, 15, 11, 30], [63, 5, 127, 21, 11, 30], [3, 28, 32, 24, 11, 30, 29], [5, 19, 28, 21, 15, 11, 30], [5, 3, 28, 21, 11, 65, 29], [128, 5, 3, 28, 21, 11, 30], [54, 58, 5, 37, 28, 21], [62, 5, 3, 28, 21, 11, 30], [5, 3, 28, 21, 11, 67, 40], [74, 5, 3, 28, 75, 11, 29], [129, 5, 3, 28, 21, 11, 30], [54, 5, 28, 21, 31, 11, 30], [0, 28, 21, 15, 11, 30, 8], [3, 28, 21, 20, 11, 30, 8]]
  | 3 => [[3, 28, 21, 20, 11, 30], [63, 5, 3, 21, 53, 11, 30], [58, 5, 3, 14, 21, 11, 8], [54, 58, 63, 5, 3, 21], [130, 5, 3, 28, 21, 11, 30], [54, 108, 82, 3, 28, 11], [5, 3, 24, 11, 30, 26], [3, 21, 32, 24, 11, 30, 8], [131, 5, 3, 28, 21, 11, 30], [5, 28, 21, 31, 11, 30, 8], [5, 3, 113, 21, 71, 30, 8], [63, 5, 15, 11, 18, 30], [87, 28, 21, 15, 11, 30], [5, 3, 28, 21, 11, 46, 30], [63, 5, 3, 12, 11, 30], [5, 3, 60, 24, 11, 30, 84], [5, 3, 60, 24, 59, 11, 30], [82, 5, 3, 14, 21, 11, 8], [58, 3, 28, 50, 21, 30], [3, 28, 50, 21, 11, 18, 30], [5, 3, 28, 24, 11, 132, 30], [82, 5, 3, 14, 11, 8], [5, 28, 127, 21, 24, 11, 30], [133, 5, 3, 28, 21, 11, 30], [5, 3, 19, 28, 75, 11, 29], [5, 3, 21, 134, 11, 30], [5, 3, 35, 11, 29], [54, 82, 5, 28, 15, 11], [76, 5, 3, 21, 35, 11, 30], [5, 3, 28, 21, 71, 30, 65], [54, 58, 3, 28, 21, 32], [0, 3, 28, 21, 11, 8, 29], [91, 28, 21, 32, 15, 11, 30], [5, 14, 28, 21, 15, 11, 8], [5, 3, 19, 21, 11, 8], [5, 3, 14, 21, 53, 11, 30], [135, 5, 3, 72, 11, 30], [63, 5, 3, 21, 136, 30], [5, 3, 14, 21, 11, 18, 8], [5, 3, 28, 22, 11, 30, 51], [137, 5, 3, 28, 21, 11, 30], [5, 3, 28, 21, 11, 30, 138], [5, 91, 28, 21, 15, 11, 30], [5, 14, 28, 21, 31, 11, 30], [58, 82, 79, 3, 28, 30], [5, 28, 15, 11, 18, 30, 8], [5, 28, 21, 15, 12, 11, 30], [5, 3, 24, 11, 30, 8, 29], [87, 82, 3, 28, 11, 30], [5, 28, 15, 12, 11, 30], [5, 3, 21, 24, 11, 139, 30], [5, 3, 28, 24, 11, 30, 26], [63, 3, 32, 11, 30, 29], [86, 5, 3, 28, 21, 11, 30], [140, 5, 3, 28, 21, 11, 30], [74, 5, 3, 28, 75, 11], [63, 5, 28, 15, 11, 18, 30], [70, 5, 3, 14, 21, 11, 8], [3, 28, 21, 32, 141, 11, 30], [70, 5, 3, 14, 21, 11], [5, 3, 28, 57, 24, 11, 29], [3, 28, 21, 32, 11, 30, 90], [54, 5, 3, 60, 24, 11], [5, 3, 28, 12, 11, 71, 30]]
  | 4 => [[63, 5, 21, 42, 11, 30], [82, 5, 28, 127, 21, 11, 30], [5, 3, 28, 35, 11, 29], [82, 5, 28, 127, 11, 30], [54, 5, 3, 21, 53, 11], [5, 3, 14, 21, 47, 11, 8], [3, 28, 21, 24, 27, 11, 30], [5, 3, 21, 53, 11, 30, 40], [5, 28, 22, 15, 11, 30, 8], [0, 3, 14, 21, 11, 8], [58, 5, 3, 28, 12, 11, 30], [54, 58, 82, 5, 3, 28], [5, 3, 14, 73, 21, 11, 8], [63, 5, 119, 28, 21, 11, 30], [142, 5, 3, 28, 21, 11, 30], [62, 5, 28, 21, 15, 11, 30], [61, 5, 3, 28, 21, 11, 30], [70, 0, 3, 28, 21, 11, 30], [54, 5, 28, 21, 31, 11], [5, 3, 21, 12, 11, 8], [54, 58, 79, 3, 28, 21], [0, 3, 28, 22, 21, 11, 30], [5, 3, 12, 11, 8], [54, 5, 3, 28, 21, 96, 30], [82, 5, 3, 28, 12, 11, 30], [5, 14, 28, 15, 11, 18, 30], [54, 5, 3, 113, 21, 71], [63, 5, 37, 21, 11, 30], [69, 5, 3, 28, 12, 11, 30], [5, 3, 28, 21, 143, 11, 30], [5, 122, 28, 21, 15, 11, 30], [28, 32, 15, 11, 30, 29], [112, 5, 3, 28, 21, 11, 30], [5, 3, 28, 22, 11, 8, 29], [5, 28, 15, 24, 11, 30, 29], [54, 123, 5, 28, 21, 11], [5, 3, 28, 12, 11, 7, 30], [5, 3, 28, 21, 57, 11, 51], [54, 5, 28, 21, 42, 11, 30], [63, 5, 28, 21, 31, 11, 30], [5, 3, 21, 144, 11, 30], [63, 3, 28, 32, 11, 30, 29], [5, 28, 21, 42, 11, 30, 8], [5, 21, 15, 24, 11, 30, 8], [63, 5, 21, 109, 11, 30], [63, 21, 32, 15, 11, 30], [63, 5, 28, 21, 42, 11, 30], [3, 28, 21, 32, 11, 30, 51], [5, 3, 28, 21, 81, 11, 30], [63, 3, 21, 111, 11, 30], [58, 5, 3, 14, 21, 8], [54, 5, 37, 28, 21, 11, 30], [54, 58, 5, 28, 21, 15], [54, 5, 28, 15, 11, 18], [5, 37, 28, 21, 11, 30, 8], [5, 3, 28, 93, 11, 30, 29], [5, 3, 21, 24, 11, 8, 29], [5, 3, 28, 21, 12, 11, 8], [5, 3, 24, 11, 8, 29], [5, 3, 28, 12, 11, 8], [5, 3, 60, 57, 24, 11, 30], [5, 3, 28, 21, 11, 30, 51], [79, 3, 28, 21, 96, 30], [63, 5, 37, 28, 21, 11, 30]]
  | 5 => [[63, 5, 3, 21, 96, 30], [86, 5, 3, 28, 21, 11], [70, 145, 3, 28, 21, 11, 30], [5, 3, 19, 24, 11, 30, 29], [3, 28, 32, 11, 30, 29, 51], [89, 3, 28, 21, 32, 11, 30], [54, 5, 3, 28, 21, 11, 26], [61, 5, 3, 28, 21, 11, 26], [5, 14, 28, 21, 42, 11, 30], [5, 28, 21, 24, 38, 11, 30]]
  | _ => []
def Sd64_0_stT_L7 : Nat → List (List Nat)
  | 0 => [[5, 28, 21, 15, 11, 30, 29], [58, 5, 3, 28, 21, 30, 29], [5, 3, 28, 21, 11, 30, 8, 29], [5, 3, 28, 21, 11, 8, 29], [63, 5, 3, 28, 21, 11, 30, 29], [135, 63, 5, 3, 21, 11, 30], [54, 5, 3, 28, 21, 11, 71, 30], [63, 5, 3, 28, 21, 11, 146, 30], [3, 28, 21, 147, 32, 11, 30], [3, 28, 21, 32, 24, 11, 30], [5, 3, 28, 21, 24, 11, 30, 8], [5, 3, 28, 21, 11, 26], [3, 28, 21, 102, 11, 30], [5, 3, 28, 21, 11, 30, 29, 51], [54, 5, 28, 21, 15, 11, 30], [54, 58, 5, 3, 28, 21, 30], [54, 5, 28, 21, 15, 11], [5, 3, 28, 148, 21, 11, 71, 30], [5, 3, 28, 21, 101, 30], [79, 3, 60, 28, 21, 11, 30], [54, 5, 3, 28, 21, 11, 8], [82, 63, 5, 3, 21, 11, 30], [5, 3, 28, 21, 12, 11, 30], [54, 63, 5, 3, 28, 21, 11, 30], [3, 91, 28, 21, 32, 11, 30], [54, 63, 5, 3, 28, 21, 11], [79, 3, 28, 21, 11, 30, 29], [54, 58, 5, 3, 28, 21, 11, 30], [82, 5, 3, 113, 28, 11, 30], [5, 28, 148, 21, 15, 11, 30], [58, 5, 3, 28, 148, 21, 30], [5, 3, 28, 21, 24, 11, 30, 84], [5, 28, 21, 15, 24, 11, 30], [58, 5, 3, 28, 21, 24, 30], [54, 5, 3, 28, 21, 11, 71], [63, 5, 3, 21, 72, 11, 30], [5, 3, 28, 21, 11, 30, 65], [5, 3, 28, 21, 11, 30, 8, 95], [62, 5, 3, 28, 21, 24, 11, 30], [63, 5, 3, 28, 21, 11, 30, 95], [63, 5, 3, 28, 21, 24, 11, 30], [5, 3, 60, 28, 24, 11, 30], [54, 79, 3, 28, 21, 11], [3, 28, 50, 21, 11, 30], [63, 3, 21, 32, 11, 30], [54, 58, 5, 3, 28, 21], [5, 3, 28, 24, 11, 30, 29], [63, 5, 3, 21, 11, 18, 30], [135, 63, 5, 3, 28, 21, 11, 30], [5, 3, 14, 28, 21, 24, 11, 30], [5, 3, 28, 21, 11, 30, 90], [5, 3, 28, 21, 24, 11, 30, 51], [5, 3, 113, 28, 21, 11, 30, 29], [54, 58, 5, 3, 28, 21, 11], [5, 3, 19, 28, 21, 11, 30], [82, 5, 3, 28, 21, 11, 30, 84], [5, 28, 21, 31, 11, 30], [79, 3, 28, 21, 11, 30, 95], [5, 3, 28, 73, 18, 30], [79, 3, 28, 21, 24, 11, 30], [54, 82, 5, 3, 28, 11, 30], [5, 28, 21, 32, 15, 11, 30], [82, 5, 3, 28, 21, 11, 30, 8], [58, 5, 3, 28, 21, 32, 30]]
  | 1 => [[5, 3, 28, 21, 11, 30, 67], [82, 63, 5, 3, 28, 21, 11, 30], [63, 5, 3, 28, 21, 32, 11, 30], [74, 5, 3, 28, 21, 11, 30], [5, 3, 149, 28, 21, 11, 30], [54, 5, 3, 113, 28, 21, 11, 30], [5, 3, 91, 28, 21, 11, 30], [63, 5, 3, 21, 11, 30, 84], [63, 5, 21, 15, 11, 30], [82, 5, 3, 28, 11, 30, 29], [82, 5, 3, 14, 28, 21, 11, 30], [63, 5, 3, 21, 11, 30, 8], [5, 3, 28, 21, 94, 95], [63, 5, 3, 75, 21, 11, 30], [54, 5, 3, 28, 73, 21, 11, 30], [82, 79, 3, 28, 21, 11, 30], [5, 3, 14, 21, 11, 8], [5, 3, 28, 21, 24, 94, 11, 30], [5, 3, 28, 21, 11, 18, 30, 84], [150, 82, 5, 3, 28, 11, 30], [3, 28, 104, 21, 11, 30], [5, 3, 113, 28, 21, 24, 11, 30], [3, 28, 21, 32, 11, 30, 8], [123, 5, 28, 21, 11, 30], [5, 3, 28, 21, 116, 11, 30, 29], [63, 5, 3, 14, 21, 11, 30], [151, 54, 5, 3, 28, 21, 11], [5, 3, 28, 21, 11, 18, 30, 8], [5, 28, 21, 42, 11, 30], [63, 5, 3, 21, 11, 71, 30], [54, 82, 5, 3, 28, 11], [63, 5, 3, 28, 21, 11, 18, 30], [5, 3, 28, 21, 11, 67], [5, 3, 28, 21, 136, 30], [5, 3, 28, 21, 57, 24, 11, 30], [5, 3, 28, 21, 11, 30, 8, 48], [5, 3, 28, 21, 96, 30], [5, 3, 28, 21, 72, 11, 30], [3, 28, 32, 11, 30, 29], [63, 79, 3, 21, 11, 30], [54, 5, 3, 113, 28, 21, 11], [58, 63, 5, 3, 21, 30], [5, 3, 14, 28, 21, 11, 18, 30], [5, 28, 127, 21, 11, 30], [82, 5, 3, 28, 148, 11, 30], [63, 5, 3, 21, 11, 99, 30], [82, 5, 3, 28, 32, 11, 30], [82, 5, 3, 28, 24, 11, 30], [54, 5, 3, 60, 28, 21, 11, 30], [120, 5, 3, 28, 21, 11, 30], [58, 63, 5, 3, 21, 11, 30], [5, 28, 21, 109, 11, 30], [63, 5, 152, 3, 21, 11, 30], [28, 21, 32, 15, 11, 30], [79, 3, 28, 21, 11, 18, 30], [58, 3, 28, 21, 32, 30], [5, 28, 21, 15, 11, 30, 8], [54, 5, 3, 28, 73, 21, 11], [58, 5, 37, 28, 21, 30], [63, 3, 28, 21, 32, 11, 30], [63, 5, 3, 28, 21, 11, 30, 8], [63, 5, 3, 28, 75, 21, 11, 30], [63, 5, 3, 21, 94, 11, 30], [5, 14, 28, 21, 15, 11, 30]]
  | 2 => [[63, 5, 3, 113, 21, 11, 30], [5, 3, 28, 21, 11, 71, 30, 84], [5, 3, 113, 21, 71, 30], [100, 5, 3, 28, 21, 11, 30], [5, 3, 28, 21, 11, 71, 30, 8], [5, 3, 28, 75, 11, 29], [5, 3, 28, 21, 24, 11, 30, 29], [63, 5, 3, 28, 21, 11, 71, 30], [5, 3, 19, 28, 21, 11, 30, 29], [3, 28, 21, 111, 11, 30], [5, 3, 21, 53, 11, 30], [54, 5, 3, 60, 28, 21, 11], [5, 28, 21, 15, 11, 30, 84], [58, 5, 3, 28, 21, 30, 84], [58, 5, 28, 21, 15, 30], [153, 54, 5, 3, 28, 21, 11], [5, 37, 28, 21, 11, 30], [79, 3, 28, 21, 11, 30, 8], [58, 5, 3, 28, 21, 30, 8], [5, 3, 14, 28, 21, 11, 71, 30], [5, 3, 21, 35, 11, 30], [63, 5, 3, 28, 21, 11, 30, 84], [63, 5, 28, 21, 15, 11, 30], [58, 63, 5, 3, 28, 21, 30], [54, 5, 3, 28, 21, 11, 29], [82, 63, 5, 3, 11, 30], [74, 5, 3, 28, 21, 11, 30, 29], [5, 3, 28, 12, 11, 30], [87, 3, 28, 21, 11, 30], [125, 63, 5, 3, 21, 11, 30], [0, 3, 28, 21, 11, 30, 8], [108, 82, 3, 28, 11, 30], [54, 5, 3, 28, 21, 24, 11, 30], [54, 5, 3, 28, 21, 24, 11], [98, 63, 5, 3, 21, 11, 30], [58, 5, 3, 28, 21, 11, 30, 8], [58, 63, 5, 3, 28, 21, 11, 30], [58, 5, 3, 14, 28, 21, 30], [79, 3, 28, 21, 11, 71, 30], [82, 3, 28, 32, 11, 30], [5, 3, 14, 28, 21, 11, 8], [5, 3, 28, 21, 11, 30, 8, 51], [5, 3, 28, 22, 21, 11, 30, 8], [120, 82, 5, 3, 28, 11, 30], [5, 3, 28, 21, 24, 59, 11, 30], [5, 3, 28, 148, 21, 24, 11, 30], [58, 5, 3, 14, 28, 21, 11, 30], [79, 28, 21, 15, 11, 30], [62, 5, 3, 28, 21, 11, 30], [58, 79, 3, 28, 21, 30], [3, 113, 28, 21, 32, 11, 30], [63, 5, 3, 28, 21, 94, 11, 30], [5, 28, 85, 21, 11, 30], [5, 3, 28, 21, 93, 11, 30], [63, 5, 3, 73, 21, 11, 30], [63, 79, 3, 28, 21, 11, 30], [5, 3, 113, 28, 21, 71, 30], [54, 82, 5, 3, 28, 21, 11, 30], [54, 5, 3, 28, 21, 11, 95], [5, 3, 28, 21, 11, 30, 51], [5, 3, 28, 21, 53, 11, 30], [5, 3, 28, 21, 154, 24, 11, 30], [82, 5, 3, 28, 11, 30, 84], [82, 5, 28, 15, 11, 30]]
  | 3 => [[82, 5, 3, 28, 11, 30, 8], [5, 3, 28, 21, 35, 11, 30], [82, 5, 3, 28, 148, 21, 11, 30], [54, 63, 5, 3, 21, 11, 30], [82, 63, 5, 3, 28, 11, 30], [70, 5, 3, 28, 21, 11, 30, 8], [63, 5, 3, 60, 21, 11, 30], [5, 3, 28, 21, 11, 139, 30], [5, 3, 113, 28, 21, 11, 30, 8], [5, 3, 28, 21, 32, 24, 11, 30], [82, 5, 3, 14, 28, 11, 30], [63, 5, 3, 21, 11, 30, 29], [63, 5, 3, 148, 21, 11, 30], [63, 5, 3, 21, 11, 146, 30], [54, 5, 3, 28, 21, 11, 18, 30], [5, 3, 21, 24, 11, 30, 8], [54, 82, 5, 3, 28, 21, 11], [63, 5, 3, 21, 24, 11, 30], [5, 3, 60, 24, 11, 30], [5, 3, 122, 28, 21, 11, 30], [5, 3, 28, 73, 21, 11, 30, 8], [82, 79, 3, 28, 11, 30], [5, 3, 28, 21, 47, 11, 30, 8], [5, 28, 15, 11, 18, 30], [5, 3, 28, 21, 11, 132, 30], [3, 28, 21, 32, 11, 30, 29], [70, 5, 3, 28, 21, 11, 30], [63, 5, 3, 28, 73, 21, 11, 30], [58, 82, 5, 3, 28, 30], [5, 3, 28, 148, 21, 11, 18, 30], [54, 63, 5, 3, 21, 11], [5, 3, 28, 21, 11, 30, 26], [125, 63, 5, 3, 28, 21, 11, 30], [5, 3, 14, 28, 73, 21, 11, 30], [100, 54, 5, 3, 28, 21, 11], [98, 63, 5, 3, 28, 21, 11, 30], [63, 5, 3, 21, 11, 30, 90], [54, 3, 28, 21, 32, 11], [5, 3, 60, 28, 21, 11, 30, 84], [54, 5, 3, 28, 21, 11, 18], [63, 5, 3, 21, 11, 30, 95], [63, 5, 3, 21, 32, 11, 30], [5, 3, 107, 28, 21, 11, 30], [5, 3, 60, 28, 21, 11, 30, 8], [82, 5, 3, 28, 94, 11, 30]]
  | _ => []
def Sd64_0_stT_L8 : Nat → List (List Nat)
  | 0 => [[5, 3, 14, 28, 21, 11, 30], [79, 3, 28, 21, 11, 30], [5, 3, 28, 21, 11, 30, 95], [5, 28, 21, 15, 11, 30], [5, 3, 28, 75, 21, 11, 30], [5, 3, 28, 21, 11, 146, 30], [82, 5, 3, 28, 21, 11, 30], [5, 3, 28, 73, 21, 11, 30], [5, 3, 28, 21, 94, 11, 30], [5, 3, 28, 21, 11, 30, 84], [5, 3, 28, 21, 11, 30, 8], [5, 3, 60, 28, 21, 11, 30], [58, 5, 3, 28, 21, 11, 30], [5, 3, 28, 21, 11, 71, 30], [63, 5, 3, 28, 21, 11, 30], [54, 5, 3, 28, 21, 11, 30], [5, 3, 28, 21, 32, 11, 30], [5, 3, 28, 21, 11, 18, 30], [5, 3, 28, 21, 11, 30, 29], [5, 3, 28, 21, 24, 11, 30], [5, 3, 28, 148, 21, 11, 30], [54, 5, 3, 28, 21, 11], [58, 5, 3, 28, 21, 30], [63, 5, 3, 21, 11, 30], [82, 5, 3, 28, 11, 30], [3, 28, 21, 32, 11, 30], [5, 3, 113, 28, 21, 11, 30]]
  | _ => []
def Sd64_0_stT_L9 : Nat → List (List Nat)
  | 0 => [[5, 3, 28, 21, 11, 30]]
  | _ => []
def Sd64_0_stT : Nat → Nat → List (List Nat)
  | 2 => Sd64_0_stT_L2
  | 3 => Sd64_0_stT_L3
  | 4 => Sd64_0_stT_L4
  | 5 => Sd64_0_stT_L5
  | 6 => Sd64_0_stT_L6
  | 7 => Sd64_0_stT_L7
  | 8 => Sd64_0_stT_L8
  | 9 => Sd64_0_stT_L9
  | _ => fun _ => []
def Sd64_0_SS (s j : Nat) : List Nat := ((Sd64_0_stT s (j / 64)).getD (j % 64) []).map Sd64_0_wireAt
def Sd64_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd64_0_SS s j).map (fun w => (w, projBit Sd64_0_r1sG w, projBit Sd64_0_r2sG w))
theorem Sd64_0_SD_eq (s j : Nat) :
    Sd64_0_SD s j = (Sd64_0_SS s j).map (fun w => (w, projBit Sd64_0_r1sG w, projBit Sd64_0_r2sG w)) := rfl
def Sd64_0_htAt (s i : Nat) : Nat := hk 0 (Sd64_0_SS s i)
def Sd64_0_BM : Nat → Nat
  | 2 => 4
  | 3 => 20
  | 4 => 80
  | 5 => 209
  | 6 => 528
  | 7 => 356
  | 8 => 41
  | 9 => 2
  | _ => 1
def Sd64_0_btT_L2 : Nat → List Nat
  | 0 => [0, 0, 0, 1]
  | _ => []
def Sd64_0_btT_L3 : Nat → List Nat
  | 0 => [0, 2, 2, 2, 2, 4, 4, 4, 5, 5, 6, 6, 8, 9, 10, 11, 11, 12, 13, 13]
  | _ => []
def Sd64_0_btT_L4 : Nat → List Nat
  | 0 => [0, 1, 1, 3, 4, 4, 5, 5, 6, 7, 8, 8, 8, 8, 8, 9, 10, 10, 10, 12, 12, 13, 14, 17, 17, 19, 19, 20, 20, 20, 20, 20, 20, 20, 21, 21, 24, 27, 28, 29, 29, 29, 30, 31, 32, 33, 34, 34, 36, 37, 38, 38, 39, 39, 39, 41, 41, 41, 41, 41, 43, 44, 44, 44]
  | 1 => [47, 47, 47, 50, 51, 51, 52, 52, 52, 52, 53, 53, 53, 53, 53, 53]
  | _ => []
def Sd64_0_btT_L5 : Nat → List Nat
  | 0 => [0, 3, 3, 3, 3, 4, 4, 5, 8, 9, 10, 12, 13, 16, 16, 17, 19, 19, 19, 19, 20, 21, 21, 22, 23, 23, 27, 28, 29, 29, 29, 29, 29, 30, 30, 30, 30, 31, 32, 33, 34, 35, 36, 37, 37, 38, 38, 41, 41, 42, 42, 45, 45, 45, 45, 47, 49, 49, 49, 50, 51, 51, 52, 52]
  | 1 => [54, 54, 54, 55, 56, 56, 57, 58, 58, 59, 59, 61, 61, 61, 61, 62, 62, 64, 64, 64, 65, 65, 65, 65, 65, 65, 65, 65, 66, 66, 66, 66, 67, 71, 71, 71, 72, 74, 74, 75, 76, 76, 77, 78, 78, 79, 79, 79, 79, 79, 79, 79, 79, 79, 80, 81, 81, 81, 82, 82, 82, 83, 85, 85]
  | 2 => [87, 88, 88, 88, 88, 88, 88, 89, 89, 89, 90, 90, 90, 93, 93, 94, 95, 96, 98, 100, 100, 101, 101, 101, 102, 102, 102, 103, 104, 104, 104, 106, 107, 108, 109, 110, 112, 112, 112, 113, 113, 113, 114, 114, 115, 116, 117, 118, 118, 118, 118, 118, 118, 118, 121, 121, 122, 125, 126, 126, 126, 126, 127, 127]
  | 3 => [127, 128, 129, 129, 130, 132, 132, 134, 135, 135, 136, 136, 137, 138, 138, 138, 138]
  | _ => []
def Sd64_0_btT_L6_g0 : Nat → List Nat
  | 0 => [0, 1, 3, 3, 3, 3, 3, 4, 5, 5, 6, 8, 9, 9, 9, 10, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 13, 13, 14, 14, 15, 16, 17, 18, 18, 18, 18, 19, 19, 19, 21, 21, 21, 22, 22, 24, 24, 24, 26, 26, 26, 28, 30, 30, 30, 30, 30, 31, 32, 33, 34, 34, 34, 35]
  | 1 => [35, 35, 35, 37, 37, 37, 37, 39, 39, 40, 41, 43, 43, 44, 45, 45, 45, 45, 46, 46, 47, 47, 48, 49, 50, 51, 52, 53, 53, 53, 53, 54, 54, 54, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 58, 60, 60, 61, 63, 63, 63, 64, 64, 66, 66, 67, 67, 67, 67, 67, 67, 68, 68, 70]
  | 2 => [70, 71, 71, 72, 73, 73, 75, 75, 77, 77, 78, 79, 79, 80, 80, 81, 82, 83, 84, 84, 86, 86, 86, 86, 86, 87, 89, 89, 92, 93, 93, 94, 94, 94, 96, 97, 98, 99, 101, 101, 101, 102, 102, 104, 105, 105, 106, 107, 109, 109, 109, 109, 109, 111, 111, 111, 111, 113, 115, 116, 116, 116, 117, 118]
  | 3 => [118, 119, 119, 119, 120, 120, 120, 120, 123, 124, 125, 125, 125, 125, 125, 126, 126, 127, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 129, 131, 131, 131, 132, 135, 135, 135, 135, 138, 138, 138, 139, 139, 140, 140, 141, 141, 141, 141, 141, 141, 141, 144, 144, 146, 146, 148, 149, 149, 149, 149, 149, 150, 152]
  | 4 => [152, 153, 153, 153, 154, 155, 156, 156, 156, 157, 157, 158, 158, 159, 159, 160, 161, 163, 163, 164, 165, 166, 166, 166, 167, 167, 167, 168, 169, 169, 169, 169, 170, 171, 171, 173, 174, 175, 175, 175, 176, 176, 176, 179, 180, 181, 181, 182, 182, 185, 186, 188, 188, 188, 189, 192, 193, 193, 197, 198, 199, 201, 202, 202]
  | 5 => [202, 202, 202, 202, 202, 203, 203, 206, 206, 206, 208, 209, 211, 213, 214, 215, 216, 217, 217, 217, 220, 220, 221, 223, 223, 223, 225, 225, 226, 226, 226, 226, 226, 226, 226, 226, 227, 228, 229, 229, 229, 229, 230, 230, 230, 231, 231, 232, 232, 232, 232, 233, 234, 234, 234, 235, 236, 236, 237, 237, 237, 237, 237, 237]
  | 6 => [239, 241, 243, 243, 244, 244, 244, 244, 244, 244, 245, 247, 247, 247, 248, 250, 252, 252, 252, 254, 254, 254, 254, 254, 255, 256, 256, 257, 259, 259, 260, 260, 261, 262, 262, 263, 264, 265, 266, 266, 267, 267, 267, 267, 268, 269, 270, 271, 272, 272, 272, 275, 275, 276, 278, 279, 279, 280, 283, 283, 283, 284, 285, 285]
  | 7 => [286, 287, 288, 288, 288, 288, 288, 289, 291, 292, 294, 294, 294, 296, 296, 296, 297, 297, 298, 298, 299, 299, 299, 299, 300, 300, 301, 301, 301, 301, 301, 301, 301, 302, 302, 303, 304, 304, 305, 306, 306, 306, 306, 306, 307, 307, 307, 308, 308, 308, 309, 309, 309, 310, 311, 311, 311, 311, 312, 313, 313, 315, 315, 316]
  | _ => []
def Sd64_0_btT_L6_g1 : Nat → List Nat
  | 0 => [316, 318, 318, 319, 319, 320, 320, 322, 323, 324, 324, 325, 325, 327, 329, 329]
  | _ => []
def Sd64_0_btT_L6 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => Sd64_0_btT_L6_g0 (c % 8)
  | 1 => Sd64_0_btT_L6_g1 (c % 8)
  | _ => []
def Sd64_0_btT_L7 : Nat → List Nat
  | 0 => [0, 2, 2, 2, 2, 2, 4, 4, 4, 5, 5, 8, 9, 9, 11, 11, 11, 12, 12, 12, 12, 12, 12, 13, 13, 13, 14, 14, 18, 19, 19, 20, 20, 21, 23, 23, 26, 26, 26, 26, 26, 27, 28, 29, 29, 31, 31, 31, 31, 31, 31, 31, 31, 34, 34, 36, 38, 38, 38, 40, 40, 41, 41, 41]
  | 1 => [42, 42, 42, 42, 43, 43, 44, 45, 46, 46, 47, 49, 51, 51, 52, 52, 53, 53, 53, 53, 53, 53, 54, 54, 54, 55, 56, 58, 59, 60, 61, 65, 65, 65, 66, 66, 66, 66, 66, 67, 67, 67, 67, 70, 70, 71, 73, 74, 74, 75, 75, 77, 77, 77, 77, 77, 77, 78, 78, 78, 78, 78, 78, 78]
  | 2 => [78, 79, 81, 83, 87, 91, 91, 91, 92, 94, 95, 97, 99, 99, 99, 99, 100, 102, 102, 102, 103, 103, 104, 105, 105, 105, 108, 109, 109, 109, 110, 110, 110, 111, 111, 112, 112, 113, 114, 114, 116, 116, 117, 121, 121, 122, 122, 122, 122, 123, 123, 125, 125, 125, 125, 125, 125, 126, 126, 126, 127, 129, 129, 129]
  | 3 => [129, 130, 132, 132, 132, 132, 134, 134, 135, 136, 137, 137, 137, 138, 138, 138, 139, 140, 144, 146, 146, 146, 146, 147, 148, 149, 152, 153, 156, 157, 157, 157, 158, 159, 159, 162, 163, 164, 164, 164, 165, 167, 167, 167, 167, 168, 169, 169, 170, 171, 173, 173, 174, 174, 174, 175, 175, 175, 179, 179, 181, 181, 181, 183]
  | 4 => [183, 183, 185, 185, 185, 185, 185, 185, 186, 186, 186, 186, 186, 188, 188, 188, 189, 189, 189, 190, 192, 192, 192, 192, 192, 195, 195, 195, 197, 197, 197, 197, 197, 197, 198, 199, 199, 200, 202, 202, 202, 202, 202, 203, 203, 205, 205, 206, 206, 207, 208, 208, 209, 210, 210, 210, 211, 211, 211, 212, 215, 216, 218, 220]
  | 5 => [221, 221, 222, 222, 222, 222, 222, 222, 223, 224, 224, 224, 225, 225, 227, 227, 228, 228, 228, 228, 228, 228, 229, 229, 229, 230, 230, 231, 231, 232, 232, 235, 236, 236, 237, 237]
  | _ => []
def Sd64_0_btT_L8 : Nat → List Nat
  | 0 => [0, 0, 0, 0, 0, 1, 1, 3, 5, 5, 5, 6, 7, 7, 9, 9, 11, 11, 12, 12, 14, 15, 15, 15, 16, 16, 18, 18, 18, 19, 22, 23, 24, 24, 24, 24, 24, 24, 24, 24, 25]
  | _ => []
def Sd64_0_btT_L9 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd64_0_btT : Nat → Nat → List Nat
  | 2 => Sd64_0_btT_L2
  | 3 => Sd64_0_btT_L3
  | 4 => Sd64_0_btT_L4
  | 5 => Sd64_0_btT_L5
  | 6 => Sd64_0_btT_L6
  | 7 => Sd64_0_btT_L7
  | 8 => Sd64_0_btT_L8
  | 9 => Sd64_0_btT_L9
  | _ => fun _ => []
def Sd64_0_btAt (s b : Nat) : Nat := (Sd64_0_btT s (b / 64)).getD (b % 64) 0
def Sd64_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd64_0_htAt s) (Sd64_0_NN s) h1 4 (Sd64_0_btAt s (h1 % Sd64_0_BM s))
def Sd64_0_idx (s : Nat) (zs : List Nat) : Nat := Sd64_0_idxH s (hk 0 zs)
def Sd64_0_hdT : Nat → List (Nat × Nat)
  | 0 => [(3, 0), (1148548360733696, 0), (266499, 0), (1207440003840, 0), (864178148097, 0), (1095778816, 0), (1121612481280, 0), (528643, 0), (691611336987648, 0), (5, 0), (6, 0), (1139530564352, 0), (1207440003841, 0), (1167218587472896, 0), (843874816, 0), (1121612481281, 0), (1347437056, 0), (1139530564353, 0), (4, 0), (1360040449, 0), (1, 0), (658221335296, 0), (7, 0), (2, 0), (1095778817, 0), (1343246848, 0), (1162363393, 0), (1364230656, 0), (803077, 0), (827081216, 0), (1162363392, 0), (1736262030080, 0), (893927937, 0), (626016769, 0), (819456, 0), (1346912768, 0), (24832, 0), (1158173185, 0), (57600, 0), (9, 0), (558383617, 0), (1363968513, 0), (528640, 0), (894468608, 0), (626016768, 0), (1069312, 0), (1122346504960, 0), (1162641921, 0), (1085697, 0), (0, 0), (73984, 0), (12, 0), (1112572417, 0), (1118034744064, 0), (1065216, 0), (528647, 0), (620782080, 0), (1347453440, 0), (10, 0), (572590691072, 0), (843584001, 0), (894452224, 0), (1347191296, 0), (657952609024, 0)]
  | 1 => [(1081600, 0), (528641, 0), (1347437057, 0), (1162641920, 0), (541606401, 0), (893927936, 0), (1346912769, 0), (1139261592320, 0), (1129366016, 0), (558383616, 0), (620831232, 0), (823559, 0), (823552, 0), (827081217, 0), (807175, 0), (1347191297, 0), (88138241, 0), (843874817, 0), (1112019456, 0), (540928, 0), (889721345, 0), (1139261575936, 0), (1112572416, 0), (8, 0), (1363968512, 0), (24833, 0), (41217, 0), (540929, 0), (1129366017, 0), (57601, 0), (93360640, 0), (1069313, 0), (1360040448, 0), (352395776, 0), (1065217, 0), (11, 0), (541123072, 0), (1128292864, 0), (1128276480, 0), (8462848, 0), (73985, 0), (889721344, 0), (1162625536, 0), (545025, 0), (541090304, 0), (889266688, 0), (8430080, 0), (58794496, 0), (1097984, 0), (88105472, 0), (894468609, 0), (807169, 0), (889737728, 0), (1162367488, 0), (823553, 0), (625754624, 0), (790784, 0), (1052928, 0), (894452225, 0), (1364230657, 0), (8448, 0), (1364247040, 0), (92803584, 0), (1347453441, 0)]
  | 2 => [(541139456, 0), (1359778304, 0), (541106688, 0), (25240064, 0), (92819968, 0), (266496, 0), (1157652992, 0), (803073, 0), (541868544, 0), (25207296, 0), (1161847296, 0), (558371328, 0), (1381024256, 0), (42017280, 0), (41216, 0), (889217536, 0), (93344256, 0), (83927552, 0), (25223680, 0), (1360007680, 0), (1102081, 0), (1095258624, 0), (545024, 0), (1360056832, 0), (42000896, 0), (8413696, 0), (803072, 0), (1157669376, 0), (352363008, 0), (1359483392, 0), (1085696, 0), (1095242240, 0), (1129337344, 0), (1112560128, 0), (1102080, 0), (1128342016, 0), (807168, 0), (819457, 0), (8446464, 0), (624976384, 0), (893411840, 0), (1112035840, 0), (1081601, 0), (1097985, 0)]
  | _ => []
def Sd64_0_CM : Nat → Nat
  | 3 => 3
  | 4 => 35
  | 5 => 225
  | 6 => 1002
  | 7 => 548
  | 8 => 10
  | _ => 1
def Sd64_0_cpT_L3 : Nat → List Nat
  | 0 => [58636185436161, 86636012830722, 37199734767616, 52276255850496, 79637292777472]
  | _ => []
def Sd64_0_cpT_L4 : Nat → List Nat
  | 0 => [7102401675282, 2542280769543, 5455853322255, 6793158787081, 7239407370240, 2739230474247, 1053680402440, 4348982984710, 347346829316, 6148367843338, 5066195533831, 5222324371466, 7853978288128, 3906133032970, 4202225598473, 5263145238535, 7754142842892, 7784471592970, 1512758968320, 1753936101386, 7749811699718, 3883866390538, 7836677439497, 4815293513728, 5137650352146, 5716053786626, 8004372070400, 2229849096203, 5983761072147, 7843759325184, 77652164611, 4194683781136, 5691562393612, 4100822138882, 6265843023882, 2825397665798, 3368556232704, 5021456203788, 6688623951887, 2775578771470, 2566983188486, 3022347370503, 3813091573766, 4648538603530, 6974559551495, 7882054041600, 6764296405007, 1874428690438, 2680722817024, 4569490063377, 6377020981268, 2417293131788, 903213481991, 4065866022912, 2501485592589, 6076207202319, 7199689670677, 1313163771913, 1920750977024, 3884604391430, 3980125143055, 460141559813, 259052929024, 561588928512]
  | 1 => [801268170758, 767098421248, 1946732134400, 6426815496192]
  | _ => []
def Sd64_0_cpT_L5 : Nat → List Nat
  | 0 => [650241114135, 689718689831, 978512117760, 658063097863, 1051704950804, 71646773266, 389348261891, 452101537792, 642765619206, 741302272011, 957819322368, 1025077018624, 1056327204870, 1066420797463, 131615490058, 7737638912, 673438695489, 25944719366, 666615545922, 862110023680, 387736928279, 626957746231, 125224026119, 258742616082, 668087222281, 376738414615, 410350583818, 517783027730, 680513372178, 613826822183, 969417424896, 409713508406, 319328813074, 662651666442, 1057233240070, 357676613639, 548246126601, 145486381056, 185133563924, 10949099520, 213595127846, 446368120874, 118759555102, 80882499611, 655843131410, 675250962442, 981413920791, 977513938946, 320009273367, 335124365332, 461893926912, 822614032389, 849079959567, 314048446482, 465190060032, 667340701719, 14390591506, 415477268490, 744413593623, 303102361618, 999865778254, 1045467299858, 1049426067467, 515860070449]
  | 1 => [534567125002, 285212540928, 395249188874, 289295171629, 770027290634, 205714489350, 458896637970, 894339579978, 35384131607, 613625167890, 684645154834, 1084091138051, 406516072451, 844992806930, 884934180879, 1125571821568, 177632247831, 814926659594, 497520476166, 700432580618, 762821607474, 864428621824, 1027034251264, 1111225204817, 336231464970, 738751610890, 1239676616704, 1188655136768, 278857908268, 434149785609, 879804219412, 1104343400448, 48613490699, 472468815881, 15367208982, 524128747529, 833738244101, 1119304024071, 905974906885, 954697842688, 1099546624023, 282399145987, 1101973028880, 346865401856, 863539626057, 564042137600, 764238430215, 627426459655, 1084793683977, 789942698001, 848597024792, 210929909760, 292662280236, 72662319113, 406972465170, 641673003073, 965105614858, 313122553867, 364511887370, 588722667537, 714639867907, 726684139531, 806806224896, 29538254855]
  | 2 => [46662549522, 199780925458, 233624633354, 246459596803, 599103504384, 668972744711, 740329979922, 1206180380689, 921723797514, 1128201453571, 1210757349461, 258014707712, 532466958336, 311023239171, 435241091082, 458682859520, 1104666230821, 1129318711308, 128069206022, 237950271502, 1227483775016, 409934692362, 494435696694, 541630791686, 788557266954, 903964590087, 289509867566, 226907324436, 54774202393, 261053349898, 313233309696, 781806141449, 820125171721, 255694471168, 670998134852, 881220714506, 323566501898, 1081367003146, 1104046194698, 134649348107, 319794774019, 844710477824, 70024888329, 389091098626, 419653091335, 1054830034947, 135546994688, 417782956087, 860374237204, 1002499473418, 1082695090187, 648129544192, 988115763277, 1082175782915, 1123651682323, 12079202313, 922468548617, 468259373062, 844669386824, 40297103360, 68571037719, 117429305354, 351552733236, 405319843858]
  | 3 => [1012967669763, 1085884465170, 681451061248, 495605121030, 193393655828, 455156498444, 213469495296, 772890427461, 842115252242, 1163393892361, 1174654222360, 222199611432, 970603954176, 521044230149, 629578989591, 1125516836871, 667898019907, 223812648960, 391897939971, 520965455931, 555291115537, 774523715593, 871394181132, 167877410827, 197680758802, 296551710720, 1063474692175, 1186824192033, 163667116048, 284823519247, 1048672796683, 235903778832, 859012071424, 1214993203249, 934835060746, 1040396713984, 299590680576, 61880401946, 617358229527, 216525897767, 540343664650, 1171624230994, 733601792007, 1110330114048, 1180213837907, 460141887506, 919041867786, 1163005263890, 1207753637895, 114840829981, 185860816914, 764921577488, 829853859858, 810930143250, 879231762450, 1087181553664, 10128588810, 205397164069, 311462133769, 530171691018, 1033934864402, 1201712398339, 309178925104, 338923094028]
  | 4 => [370350817298, 206457012233, 249040404484, 405651521559, 692196081674, 194945351715, 1053777461254, 1121786593322, 407847501824, 891575468052, 1190025429002, 539528790016, 1058900672521, 462777614380, 485814632488, 128403636247, 364694536202, 808278818823, 873327951879, 1055730302985, 1240384733204, 220438265879, 976038002698, 583583334418, 683295899670, 810560061463, 919180083223, 923171815442, 1002188832786, 1229193281536, 190199758882, 211987726347, 614320898067, 202320576522, 161578156032, 220504915980, 205323829258, 265454092330, 307891994631, 961485996042, 131550412832, 431393734658, 381575888936, 608154615847, 1156847370247, 416415416329, 516154654778, 632468013056, 646473646119, 1194976215058, 328999895090, 713886597123, 747721195520, 789963079698, 340626243625, 524225871890, 378945273903, 640182386692, 931645882444, 202704093220, 380194979850, 552443772928, 792367398912, 118416932879]
  | 5 => [127315935238, 139359879201, 904018198548, 1222834716690, 123137032223, 871048282122, 1091657596928, 1198393655303, 113912184860, 601806405650, 225123565574, 558433632266, 604348219455, 138616307723, 401615355913, 1179781103636, 44131876873, 165962055691, 861029531659, 655568928775, 807424229399, 286223761408, 357409882122, 923951300618, 1070945271814, 1191932198922, 183992778757, 338951143475, 328121385009, 337380638720, 506825539584, 1102129135622, 1234161106951, 74719100937, 441984483385, 1130868310034, 18919129112, 36842045440, 395165433888, 855711809553, 942407680044, 20546715657, 56581292038, 274216058923, 627501563927, 1014644342828, 251853996073, 614323191831, 927162761225, 290173026351, 1182616322132, 770462908423, 812201082951, 780687048704, 340592099328, 418411839495, 630042263559, 311419863050, 297996255236, 430117879864, 284448653322, 150504931338, 741021384716, 17447714839]
  | 6 => [777642180652, 802488844358, 689160650752, 724134395915, 1187113467914, 369931780098, 974901870615, 682810736650, 864210124818, 1214993203218, 614000623623, 74669621248, 1144614682624, 586713595965, 1238608445526, 746504192003, 857145999370, 857777831943, 2532638720, 124333326359, 613424234496, 1126210732039, 328209858566, 714850762788, 1181365567492, 73912877056, 188871606272, 770604990474, 588397215806, 901009244235, 1245770416137, 309341388834, 465657790482, 597155905546, 258805006336, 393372237877, 885867675648, 1239579688967, 145057972247, 819499171849, 1067368841234, 1078154690584, 213266006016, 375967449097, 1086869995600, 1005850132490, 445900849161, 632376983616, 992034422810, 40071725060, 800860012559, 371934298122, 464784457728, 474118750208, 664079499287, 954157367296, 676508401664, 762765770752, 424387477522, 553920888892, 737444364332, 1229336215555, 629713666092, 1119585697807]
  | _ => []
def Sd64_0_cpT_L6_g0 : Nat → List Nat
  | 0 => [268241338368, 46085505147, 54427451402, 137730916375, 165889638445, 37211144206, 197973835785, 221757309009, 2208628754, 166070255616, 168788164618, 236618317831, 124933046308, 22017736728, 95032967177, 106410147905, 192705855596, 203283431467, 255264686089, 5833097226, 75869192192, 102525370391, 270035517582, 120073683063, 38332071946, 137220784153, 171936645130, 215951278089, 256247201815, 268614500362, 88703500311, 105877733386, 851312650, 2167341144, 140343836681, 141432913930, 32240369706, 97436106772, 202161651722, 70632800335, 174273724439, 217949995008, 184536662073, 260766630013, 105947529258, 255576047616, 168467169329, 191782518833, 148063584345, 78117535768, 116565803017, 217566347322, 236657442816, 13107724288, 91671035961, 162537930775, 249368477706, 38073663498, 82285887508, 103702855702, 237301858314, 93430677513, 58913849367, 171489820700]
  | 1 => [21608726537, 234459103242, 2373189721, 220355428384, 277544697882, 179781959680, 10837229664, 76524814354, 87136993280, 88307728407, 9354674185, 104301264945, 218747568205, 257189937161, 269420724224, 31043026982, 142021689344, 226661171288, 62176690185, 191226970135, 173895319552, 240845258775, 30842486863, 90882244628, 40594440202, 191673925652, 23442751511, 133795545176, 197560827924, 201052585993, 247208476672, 73850290267, 192007110666, 269039370363, 207304523776, 168283340889, 192279609353, 63574245376, 248684609536, 153256460288, 51479183448, 272220422194, 279366205538, 128694485022, 95815401472, 93795713054, 108562677853, 25781927954, 244027752457, 108015779860, 260576641066, 85600043040, 237938737238, 103907786752, 52164296828, 178914263063, 245586067474, 183379099677, 117809217672, 148182597655, 159948603449, 173258506249, 132660592647, 152158863360]
  | 2 => [199450296329, 273231904791, 53710880845, 176792338442, 256257622026, 120189157385, 98891399168, 211585269799, 12442730514, 38958858313, 139348672547, 162815475717, 160471777329, 3583246371, 163621699657, 246391898193, 119724703767, 247092936714, 42184146944, 73166946439, 184383111202, 187647393836, 226768453642, 202073112664, 48046997514, 68853891081, 161750188090, 60858040343, 70756073545, 193970634775, 118665445376, 201979199488, 144736452617, 218916847639, 50231574597, 118086434839, 140087787529, 189180215296, 210563891216, 159773294661, 98637578258, 141396606986, 51526762548, 21521039370, 156360769545, 157681844234, 90742325248, 147742654473, 149479358536, 201535782947, 233607397421, 261241897010, 159670337658, 275620036617, 84308656151, 28637593600, 70760333348, 273659658316, 100736958464, 179254001682, 12056199191, 44019679284, 46282965012, 159891783703]
  | 3 => [211023429646, 151687856128, 262972833801, 213588574350, 2795634752, 39685390456, 255128764425, 142139260998, 183393452059, 50722832407, 183521116183, 205723598886, 18303811584, 196176969748, 24974721031, 29571940417, 152981405696, 267156586496, 276664746061, 64869105687, 151228252169, 147146080329, 256309985303, 276967063570, 100750524504, 240710778920, 261448532004, 92017066002, 173450854418, 186978009098, 5410652169, 223994708106, 277040267264, 45871857673, 172383141898, 238659305559, 34526789632, 111956197406, 147241697329, 164420124721, 184213962752, 73868115968, 74458726400, 277925789731, 194143059978, 101136662528, 182231891986, 235537760256, 98370912274, 195640557577, 19090571294, 27785494618, 88868585561, 207398764553, 208000057344, 127814533138, 249411993600, 143517220896, 169787850752, 224996229120, 235818057735, 14123728896, 224959004809, 48864100401]
  | 4 => [54113271818, 215435968594, 221403545682, 103450869787, 123162460169, 268822380567, 4856283145, 91278147723, 200481636442, 224835862643, 227607314475, 245114470400, 251883683856, 24684199974, 15551889408, 44094259223, 52107477001, 191583354910, 223869272064, 243963265024, 245550612547, 10585243675, 105955393576, 134741688363, 263277576199, 147007209495, 109785186371, 145734369289, 148265631886, 185970131031, 206064713777, 203699257399, 152102961170, 46635876459, 4201447516, 113239719945, 194859434004, 248041242624, 154523533335, 12399018007, 37956288512, 154999324690, 189268361321, 216109219840, 144377053194, 199312605194, 8016822282, 233773989906, 274555338806, 9651290122, 10089398321, 14879358976, 49367679069, 244608663575, 14741340160, 23228973163, 93654024192, 214786965594, 76680069160, 128114491415, 53503328279, 96402735209, 114865537033, 87368138782]
  | 5 => [185458098328, 214133440601, 237001441303, 259731030023, 84743225344, 81345445906, 111611478039, 48379265033, 104211873802, 190671552521, 200179253270, 205109526548, 240922918992, 70586925129, 73825648663, 223845810199, 263145390134, 138796531722, 229943672920, 37116182626, 138595074198, 219545141258, 99956031595, 180128645193, 94918934538, 130831941650, 162570960903, 56249417737, 123884077138, 196882923534, 210858213540, 253249585273, 115476987904, 78862811163, 65816363017, 156990046217, 162175057927, 201366634531, 83377782784, 95706546186, 16465395814, 60944482313, 84936949760, 142984347671, 183049519127, 257118109706, 222739169303, 188866625546, 14794883172, 133055053834, 133706809344, 119596580916, 171225317394, 255762563105, 265609216000, 68816142354, 109384368197, 153606750208, 184149409802, 263744847872, 120253841431, 138376314889, 187176517756, 75886231632]
  | 6 => [85407498250, 225090469953, 256431030272, 111076245533, 215774134281, 101838225470, 116683702295, 10202906634, 190422122506, 30907105350, 60310814730, 217594527836, 255512281170, 276120338441, 58824458263, 144628776967, 14658043913, 18210619421, 116253786112, 244502364182, 8972599358, 75249811456, 83415465984, 196399464471, 34874523648, 245021081650, 51686146048, 11217141760, 18991874152, 261217779735, 56237162506, 272355688615, 29218766871, 151636738195, 173195919369, 263861305367, 246486204425, 163872571432, 168352153614, 128705757239, 191688015976, 84858109975, 90066714624, 156656205824, 213836562432, 138705895486, 143517810697, 155538423818, 252321595401, 45247430656, 152681644039, 173865435146, 249325617152, 4107468818, 117461614601, 138261037072, 82882134034, 7240417285, 18097831941, 24428871738, 180110753815, 217035702333, 53341650967, 78292254740]
  | 7 => [250627751945, 269632143380, 311754772, 159101354049, 254271750144, 244853047296, 191456215177, 45395410960, 267709906953, 72759508992, 274297520128, 430702615, 10000203786, 20327104522, 124170076221, 104240513165, 194102034442, 23381475328, 256875495447, 101583421450, 144804610097, 36890869760, 223005966336, 57307627520, 138720575502, 85362606142, 133050466327, 230477332566, 27368226924, 85080408074, 86488186909, 100071571456, 184765775895, 225104822272, 244998471703, 245864333319, 41853714442, 173150568453, 37858705428, 253855531008, 74441555991, 159091326994, 19873333287, 45854949390, 111139880983, 278485336087, 13561626624, 118435676160, 150191341578, 278411739281, 70145736738, 106794385408, 80284942341, 66808053803, 104739307529, 145802068003, 118146138173, 118997123081, 251623636992, 5682102272, 134739460103, 137313845266, 34691350577, 115238699038]
  | _ => []
def Sd64_0_cpT_L6_g1 : Nat → List Nat
  | 0 => [217863749715, 83474907201, 177900355631, 189746249728, 51714785303, 205609369660, 77743783986, 210299584530, 38289866802, 151955308696, 162536947735, 149989883914, 195262021642, 51036553303, 118467723273, 157372055634, 250665304108, 42285072393, 157148971051, 72249180182, 133165219840, 113672978448, 275914227722, 95292686454, 157618339849, 276170932247, 21383544875, 68344545298, 106733371419, 192447643709, 68961108025, 273249665073, 183677812736, 130296053843, 192139689994, 231791067145, 118049275927, 170162192391, 262572015625, 17977180170, 248936857607, 33779744777, 123850129475, 163522347017, 277910061074, 112729784368, 53136982111, 114132516878, 208195223561, 156674949125, 206047346727, 206980513792, 59839217664, 133954994225, 232761720881, 74683187200, 62114496521, 206335639713, 230680363008, 250239647768, 85518975050, 31745179743, 46475575296, 111085617240]
  | 1 => [195618078730, 67968499820, 201517498368, 237996277760, 180959444992, 49493245952, 269128892583, 1244463104, 45433159769, 50650742784, 268617449526, 52039647232, 95120982034, 190123868160, 226079277198, 15286337545, 18219991128, 58327040009, 254797742100, 8803450942, 191760760832, 205646856215, 69497258033, 127073779799, 138949230658, 160731168768, 261370216471, 84386512919, 16767123456, 118345171006, 237709361152, 88634097708, 205217333347, 165895471169, 28703981681, 61991288919, 207974432777, 241659150336, 91125055549, 67854467200, 223083954185, 239356805138, 36466524160, 192586776576, 143331688458, 39223689216, 52485488697, 58294206506, 118657974292, 194390589463, 270553645142, 88070881300, 100305403927, 115484262424, 182662594691, 242385485824, 104563867658, 123275902976, 50466062408, 53969944576, 259249012759, 12809928718, 41678143594, 108588957705]
  | 2 => [32381730816, 259767926807, 18049925187, 129063780387, 129543569447, 96710885428, 81917902945, 131383689236, 178974359570, 220778856541, 252004007945, 100755636242, 5932253277, 66971893796, 217105236035, 36198154275, 36677943415, 183298752512, 94609997912, 263006388297, 4588634154, 188266577929, 261269684234, 56624545802, 59365130279, 192929660982, 220262301740, 28338946071, 188174696489, 207358787677, 209322180771, 268614434816, 58169884672, 114358747165, 272686579712, 75369480210, 142912913426, 24617025536, 80115793925, 154087981079, 218199097367, 274959892552, 46419542049, 232882044964, 25943474210, 41687253002, 122653769877, 219415707671, 41405120522, 165889114198, 179761250313, 280752619550, 72348991488, 143161688175, 157990387779, 182094266440, 28433776724, 9681436694, 56740085844, 67464593431, 274962055177, 81734336535, 232078639127, 71052951559]
  | 3 => [78055538711, 111490564119, 221040345088, 254535401586, 18599116889, 18814664704, 103024492563, 209276502039, 53419311145, 100128391168, 133737218071, 37509529600, 179737919576, 280139464850, 19449708566, 64099647617, 193728544857, 220318203965, 247939465239, 104475721763, 103637516297, 213052882962, 74777755784, 85989785623, 260778426375, 47830073354, 72932917248, 121319456778, 273885036544, 112751214736, 173553221641, 184509268057, 10771890243, 151174316042, 171862065159, 85468053561, 147364577290, 174805352498, 245854437398, 193381138470, 30566776881, 57082577004, 85427486740, 94649384960, 142003077134, 267601051712, 36097687670, 202856726538, 15811346455, 173424050176, 195703210033, 198994034711, 29682958346, 267388780574, 274224578583, 61522968626, 86672015369, 212149928095, 219166933035, 6492717056, 181732311063, 125507272742, 130901278730, 206228881408]
  | 4 => [279949737994, 32344506484, 132233822226, 74167746569, 89498714226, 90941882377, 170775412736, 27186561042, 213806612489, 237508624470, 18050842712, 58772947065, 102035226633, 146576900241, 262797262848, 275168559127, 76497420288, 206275149833, 95108923415, 125812867155, 127592562776, 132888068103, 202763206656, 85923725330, 16054157335, 175058386944, 258883452955, 122122076204, 153046679552, 235265720387, 269987872786, 62873272329, 108378980361, 116265058388, 132424138875, 157985407130, 9601810455, 82436554761, 84571062364, 223712247808, 5032574986, 142400094275, 109940506767, 231429242890, 280308416535, 72380055627, 90111541271, 68537352324, 187217281068, 182813589504, 235737317376, 15084617751, 252490219527, 265564848128, 96038289444, 60083732547, 99873652736, 148795686912, 179937542167, 216153128978, 217475448832, 24551227410, 211693207708, 145705467904]
  | 5 => [106983850007, 184953274526, 259223388183, 222923915264, 65864204288, 207351054343, 70165921911, 247044505607, 187727413343, 279080599562, 279705944074, 73469722650, 149049245768, 163663904777, 217727500311, 234692214784, 48857219072, 78706573312, 188802990207, 20677460010, 269326811174, 56522113024, 124420947977, 175124709385, 83598311494, 121442336768, 121465602066, 223137300487, 115617955850, 273833066558, 134454444108, 186751582365, 247471210519, 69861310464, 116510425113, 117401714769, 145431986283, 62161027090, 64964395131, 111336489001, 256803274801, 84014268426, 77749616722, 210677661763, 210893471753, 64863993856, 90981728279, 124082585609, 216428052490, 240009609216, 63820529674, 227521396759, 11343495265, 14363263037, 125640572928, 1566572617, 8641576960, 50751078436, 48292954119, 262485901332, 74688299018, 232102625307, 233268314257, 97632125010]
  | 6 => [224132464663, 41295806482, 54047604863, 89511690319, 146708824084, 163602366473, 21132607527, 100051189783, 24697110537, 121846890505, 23482400768, 75765317654, 92913205271, 207922724874, 232802353234, 127581159424, 98950381568, 255675531264, 266508828701, 38580191242, 139670257687, 139215175703, 3099983962, 67594813458, 97425031190, 126608670730, 139936727122, 245779791926, 216661229604, 26796621933, 175063957559, 74404921354, 192125665303, 54545088512, 80786751508, 100060626970, 59392655369, 90204405805, 210572607513, 208142401559, 232470020119, 197623676938, 207954182202, 85452128256, 163328163929, 250568769559, 68817256448, 92952526975, 122460045377, 131454337174, 209385291825, 109355073603, 107499028490, 269516275712, 144877355008, 269126729797, 278242394184, 12887588894, 57108463639, 111553019904, 157513810053, 194108194816, 79263563794, 81074913303]
  | 7 => [201539780631, 63580471306, 128220856384, 133361303621, 256389742592, 271443755008, 7812939781, 22685483024, 176862265501, 59971993600, 188570271783, 27782152252, 230029131799, 42649780234, 89639944215, 168332558356, 265591914561, 58666713088, 113074110609, 205288767498, 206474772631, 75880661129, 114193268745, 118014607507, 222708498455, 231348240407, 262457196668, 4382261275, 15235874825, 18109104137, 196021387274, 7163740199, 63187320832, 201815097401, 216326733906, 53962080256, 273974427690, 55491428375, 261732237321, 9660596224, 210035933193, 239419785226, 39426850900, 108108775434, 109786693722, 56015388737, 69720211479, 72589770829, 53616443399, 134683820032, 18872139786, 19072090135, 240955949113, 123827257437, 213458485248, 254281580682, 42552131705, 139921981440, 153174540306, 235721654354, 252901195776, 184019255305, 94611832839, 178016354313]
  | _ => []
def Sd64_0_cpT_L6_g2 : Nat → List Nat
  | 0 => [233181872193, 243939606537, 139973427200, 263066550361, 9930014756, 62956765194, 221998481418, 278490120192, 53437530112, 187176386583, 225258635278, 234734026762, 265108979752, 69050171415, 208433643529, 234247880727, 238426456087, 65133150218, 28233236512, 46307409925, 196535189554, 80471195671, 135081951250, 139808407552, 146864078891, 6209863696, 179806601239, 27805941872, 257178796032, 14329905162, 29818093578, 154651525120, 49784750122, 111964782719, 126680760330, 152138022970, 217405259783, 40611872768, 177179656210, 220140863497, 53998452779, 178549227642, 140573016064, 191650463767, 91610021888, 222038130853, 118339993600, 219347681280, 238548222019, 247817437249, 115958612017, 35464413207, 105329786890, 144975265810, 135898529801, 159230066711, 251350482967, 188169781271, 196563697673, 277435842569, 47552004145, 77197475850, 100234100817, 252567879745]
  | 1 => [165594595337, 110455488556, 226016100374, 244367228951, 191654068247, 76383059990, 148970536983, 213178318955, 85529067569, 86201335831, 25613434889, 179539476500, 209167515671, 121601720468, 250224181321, 43727126535, 139767578706, 178050367497, 194088796278, 207557492759, 242465767444, 12673482831, 43793842298, 154629308426, 249309298770, 267449204758, 12007637021, 112673488982, 278819373118, 280635572233, 240865902633, 76421529623, 184108908554, 189831380992, 247843717206, 79459647626, 122276020267, 278624665673, 42499637292, 48951656471, 76692848640, 265575464960, 272139223040, 23262593033, 119617617938, 153716654153, 232160034816, 154978091094, 275628556322, 15052177509, 87531192385, 67087040643, 76587204695, 172029968412, 63382421513, 84965326868, 260982308864, 13488226339, 231955890199, 72096088071, 268574588938, 4511563776, 76265357312, 4331601992]
  | 2 => [8425373757, 163316760594, 249943818369, 197552373804, 9393799168, 12470911074, 39192428560, 92331180032, 149894987799, 85549908017, 43991957504, 117967093821, 138303569929, 26318864406, 108049465353, 149340749847, 152702943232, 185763299364, 259849453603, 180962328677, 215158751242, 14408024087, 164005478407, 267546525705, 78967603223, 104686747692, 216780046346, 61946200087, 148231225372, 230098731028, 31404195890, 117757116426, 180111147084, 192296845422, 206396915777, 29933764617, 234411065393, 201476472864, 204325715990, 229004017682, 39651966990, 129234632713, 141292994693, 79686139904, 86825631753, 125486563328, 154499940497, 239441870943, 112237281303, 175303950336, 114801836178, 184925356055, 244567900224, 250147962902, 261241110537, 20953432107, 72138686473, 155985707008, 252673589335, 231368097878, 279316398098, 166137823242, 182414147607, 27586134127]
  | 3 => [197548245150, 149628518444, 218643759104, 50591694938, 37626052657, 168375484446, 176987176970, 191107497984, 13235847191, 120729305115, 129674379274, 201026371594, 266590355489, 214805184584, 149529755648, 154587889684, 224819413002, 105435889673, 252735782921, 159663063050, 218823786506, 54354051101, 189461692416, 247198973972, 266453909504, 220769157129, 250878885946, 252724641815, 11095441413, 56207671319, 126346199164, 268236357632, 39179386889, 241697751063, 189343203338, 203871551577, 48066003049, 159870156827, 260482662434, 84203012105, 93996908579, 168956264532, 181076754476, 273670471760, 52728823933, 180953153536, 274464178245, 82928009225, 146445500452, 184987222039, 261662048256, 274641453089, 140294291456, 145276600329, 96930562057, 147634257938, 162638987284, 258715746322, 102755926026, 144227237888, 101711020154, 22995075072, 181598552133, 201281503242]
  | 4 => [220264202269, 190177411124, 254735089674, 258829582359, 81356259328, 94765121616, 4518707210, 112343973906, 161634844681, 184417452066, 254512922631, 261541789696, 127398576157, 21514878983, 123164295255, 160046252055, 233535635466, 236473417820, 23395893329, 9487974477, 11786256407, 203058905098, 266448797703, 121477857289, 1568866391, 153819349015, 217687326729, 126160928794, 177564352633, 93920755735, 146665963585, 92238839818, 24642060297, 241494196351, 278510174302, 54135226390, 119690166339, 139886067745, 264847949834, 94815912050, 216729976842, 237723451430, 154202210392, 20632305700, 39454965778, 150146580523, 2916417546, 26824540227, 103677296640, 154808942678, 209181999113, 214251405335, 117655601275, 247632363592, 275580125253, 31981633546, 121171017751, 94451007498, 27637972992, 137889382551, 149424898087, 117250916362, 246072868884, 77192953865]
  | 5 => [117344501770, 101718032476, 154766737480, 232584183808, 230479953920, 103252426752, 223785582610, 229859262594, 231688503305, 176765009938, 270718927001, 135325417490, 231398047767, 252711206922, 189229891604, 99589816378, 233729294370, 242296356882, 128354680842, 142202896463, 183503224935, 279272226864, 10403577879, 270006091796, 3273654363, 29995171875, 99443212288, 104517599276, 108745588736, 260361158666, 193548124160, 2314600466, 99279765553, 214059319340, 38702022755, 77191708690, 90002751511, 125072506903, 167495532573, 185216991322, 94834130944, 103214547011, 40345665545, 67464724562, 163296509952, 15217917975, 104555937802, 196788879378, 227698606142, 66349563976, 133292883991, 196779245615, 150485598215, 84425244672, 91933179966, 161259126871, 253446651913, 275530973213, 175300280359, 243101859850, 127213633545, 155539472384, 242011471872, 206840659978]
  | 6 => [92144140337, 231218020518, 234314137600, 257835794450, 34348007493, 112523280394, 223221448810, 266958667806, 22011117591, 277530148864, 112204775424, 180264435712, 192737378304, 194680324112, 273454989373, 152471470102, 261172494435, 43744755787, 252194258967, 252326117421, 266558767127, 28568911881, 32875610229, 55973642263, 115760168983, 210515394570, 62023860271, 96614088764, 270542045241, 32716423168, 258453340187, 76152504338, 87570513929, 25342509066, 131483172873, 263878737930, 38878773248, 197803245601, 60462006382, 124688269330, 262861684860, 258841837637, 177448484864, 223287771154, 63600918551, 65446019114, 244713914407, 250755285079, 2458583049, 42876665938, 55610638336, 157828120642, 17926914128, 94549049344, 276305215621, 165976211525, 161472774164, 177064837190, 187569078282, 198626574336, 14545846272, 69462851618, 163245522949, 220348743703]
  | 7 => [253480665097, 83257982986, 262777339904, 117203992599, 47365029911, 219742273554, 133575147637, 219125055614, 277029978237, 105760948229, 113903861760, 114997461012, 85368242176, 102590840866, 139280449559, 19524616199, 26655391811, 186065879069, 48953032722, 94386520082, 206267219968, 198477873217, 44404244487, 136197111875, 211428966486, 62617747478, 170853335089, 61998628887, 79126265866, 137152233482, 221065642112, 253572874250, 180455997440, 278328901632, 125492330519, 249168134154, 4235722752, 40972451863, 81754587180, 157059317780, 177262100546, 162961489985, 102315458560, 107913740430, 124308094983, 21905932288, 71077265541, 22898802753, 23072735298, 44117327879, 237502791689, 264822784049, 26667515913, 127285985280, 189403758615, 10784997386, 141696368723, 194821488697, 2544041991, 111828729866, 21060517906, 36269326359, 116006322186, 153126174777]
  | _ => []
def Sd64_0_cpT_L6_g3 : Nat → List Nat
  | 0 => [249636847639, 256004063292, 268353994859, 55313891351, 59056062521, 158688804918, 12028149830, 77742997513, 105870852119, 143555756032, 176423370856, 222330421248, 60681682944, 85437054976, 234253779013, 252671885330, 186549796874, 73508454472, 181834285131, 19041157143, 101756502026, 172618023068, 175176155218, 187816083456, 223395905556, 18162188288, 23216390250, 223661522954, 71314243718, 263367229463, 22280011875, 152408948736, 208582803546, 226088583256, 236945997912, 237783613440, 244653031424, 260296671389, 268780437604, 125849763849, 101180571736, 160436125785, 257008599097, 266078715933, 59573534730, 147568984073, 154861595, 97245986870, 276821639168, 121248677948, 126021992538, 111787442176, 196643127400, 227146465303, 263812415511, 24255987735, 119941038127, 143286861824, 240482582696, 146342215680, 84497203210, 241980080146, 53509488650, 82506088534]
  | 1 => [211977240599, 262345130007, 34514927623, 99586277399, 233621946386, 278348693513, 180866187273, 72644165674, 117244428342, 14355857507, 218403897408, 140938379360, 191439569055, 100452794391, 139473059850, 195613032495, 31875203187, 277281177623, 24804589588, 185483067427, 23310106634, 98024423554, 219566833682, 65221034007, 162946351114, 186316947479, 192810975232, 215280910400, 70180077617, 132931190853, 150530031626, 34228011015, 16778199049, 120012210176, 144976773120, 234982015046, 79297839134, 122543472649, 132111466496, 172360859657, 126656118784, 145043619858, 261972492288, 154593394688, 214627254281, 279197188169, 32214745132, 217632997390, 108377604210, 194605154446, 96131547159, 211569147914, 254684430346, 145289773066, 173656506375, 189325967383, 25577455639, 219549794314, 186331562057, 237065142281, 247515250688, 8272871424, 256244645911, 61424926720]
  | 2 => [126731288586, 193282834454, 172777341016, 275823329298, 8095334410, 26959216750, 104108785687, 142519631872, 165474861079, 196908154889, 250407354525, 93507354662, 226147106823, 268439584778, 12488802344, 42558357504, 80950853632, 86131802195, 138149953565, 143712452699, 236105302061, 80989913154, 208271769600, 211044466688, 10076094559, 237011075128, 47239921674, 84295286784, 29024059392, 60635152384, 195144056954, 274729140234, 32820166665, 102153650225, 99120119858, 122363445271, 184820301842, 190196875282, 191426592791, 14366670871, 85714796562, 230593265674, 234794909705, 50219843607, 74761764874, 129496907786, 166329712795, 196399005719, 232090763273, 247412621452, 101555765388, 264851488778, 10050011136, 5980160023, 75225432073, 3578789898, 153664421897, 231360692248, 235591761943, 90563477514, 236706988032, 51168215117, 126039687283, 48515055681]
  | 3 => [101284904967, 146135318672, 147233374218, 181691547648, 238982725655, 147456327760, 190321065994, 254609129545, 134311641230, 251624947721, 279829020672, 7626686508, 143792865303, 1911816202, 58396246039, 227503898715, 271452864522, 20385038336, 134358499328, 80859496471, 112890478615, 194269347850, 262124339269, 11308892160, 52972355584, 122241024030, 139672682518, 179165855804, 207149138077, 231096254473, 257678180374, 39366033418, 184715837570, 131747020800, 252544155657, 64115900423, 206420181154, 158811095050, 264155496458, 236761645074, 200849162250, 83393576960, 218341179401, 230645170217, 77035864087, 189170712585, 234152001545, 47795470379, 112211197952, 180827258890, 256839450681, 138546315287, 94032035840, 179986235402, 215230185490, 253318791309, 102878281755, 113735696411, 262273105938, 236393857047, 176248193031, 213668790272, 277293760542, 69962301463]
  | 4 => [4398055433, 123458813962, 213699002386, 228745412617, 236057133074, 29374087213, 187751596042, 227121758217, 267624382464, 28086566922, 97283014679, 116406878312, 173009469440, 267832721418, 15898247178, 175045279883, 184428134430, 74975477858, 199021166718, 71739703372, 10140319767, 36628529152, 153286541385, 268788432923, 65849327616, 163567239168, 169295740969, 4242210888, 211041255460, 271812198423, 46838710281, 55172268032, 175922806811, 231475773450, 64521633922, 238841954471, 8016363525, 130591424532, 258309161129, 83974750231, 198064734208, 213593030656, 18165596263, 90584055831, 85785509897, 205403979776, 213813756000, 7288717406, 108063096927, 230678855680, 121857703936, 249470451759, 157202186256, 158766923874, 278398959634, 7546601472, 20571357289, 31539396722, 226872328202, 189316923410, 11262296074, 34945040384, 69341937687, 138412163072]
  | 5 => [149020672022, 254801608740, 260818141214, 266225778730, 75911659543, 11184635904, 181078982656, 155143372953, 3105357824, 29698556013, 105886646281, 245854633984, 9715449856, 202154311689, 226610511882, 88490115072, 98054307863, 262422790228, 175252242515, 190427758612, 224918569067, 17220304919, 49255350295, 85788590166, 205646397463, 280856494145, 50848137226, 133045223515, 280900599948, 18197250058, 180387512320, 240560439319, 252312813595, 2950561841, 68385046652, 191988629514, 102078545925, 236849856530, 12834963465, 251002880, 4317970432, 56169398290, 164484218903, 217413713982, 511180823, 121361072157, 123806482497, 201274884105, 38894436352, 87572152343, 216501714960, 222897307730, 245602451456, 265259122820, 61154918400, 97577664512, 61649190922, 180577239060, 124548087870, 142219477015, 276860108834, 35497246764, 46450409482, 56777310218]
  | 6 => [105634988121, 219627454490, 88845058048, 212634697737, 120702107668, 122370064402, 210519326786, 200406401184, 200657731645, 42231726142, 66844688499, 97386102868, 43775098880, 138151133194, 243399393289, 262359023625, 42129621034, 137745793097, 205210976266, 57820512263, 64232226821, 235585536018, 107792105533, 227839246336, 25197477888, 211122126971, 115836780593, 121688883210, 123882242057, 173572096010, 271545139289, 25055723520, 148545863696, 205175586839, 237022150666, 42973397057, 26253459474, 227320528957, 251169079361, 259257729062, 12780437520, 47962914854, 280606146584, 91555102781, 201609314304, 88164990999, 15754068017, 176566763529, 184258986014, 219816001677, 278299672651, 45374111744, 53787426942, 141319340041, 170390388746, 82055987218, 113183555594, 235669422159, 54590767130, 216033984512, 119436083287, 190826151936, 154572488722, 264369602567]
  | 7 => [52908392457, 169924034687, 192825655358, 26795638892, 198377406464, 13239975950, 55728013440, 159443451914, 277152071680, 209669390359, 237827522569, 257097728000, 125066346503, 175753658395, 194462220288, 76156043287, 164142514219, 195860430853, 210732974096]
  | _ => []
def Sd64_0_cpT_L6 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => Sd64_0_cpT_L6_g0 (c % 8)
  | 1 => Sd64_0_cpT_L6_g1 (c % 8)
  | 2 => Sd64_0_cpT_L6_g2 (c % 8)
  | 3 => Sd64_0_cpT_L6_g3 (c % 8)
  | _ => []
def Sd64_0_cpT_L7_g0 : Nat → List Nat
  | 0 => [255837798476, 509562912939, 283445690378, 291416768619, 306218860553, 344424579242, 172867125331, 257564672034, 263411925113, 59684225062, 116693794826, 119979245618, 321810792448, 330633052302, 432896540682, 34122956809, 116955807794, 138801709076, 116580548741, 413500047484, 417254801572, 173512720473, 476345204746, 183724343314, 268261458062, 52085850233, 290437267466, 293409456138, 160057720996, 352904347668, 422911410334, 427366416407, 282217480313, 91099627662, 449413513307, 487587708962, 138784800818, 484498735142, 21313552394, 355671015466, 359350337546, 475549466624, 477718839319, 282339639438, 312580505600, 386118975575, 68662394930, 386318860308, 456737882135, 437168046118, 182766338048, 269926596608, 303156625570, 171285086244, 511393464409, 37812568064, 124671361073, 24216010772, 135510949888, 103355449394, 205242236948, 213732884613, 436604108915, 226505719958]
  | 1 => [492985384960, 255169265788, 380277161984, 499468337302, 429302218762, 19938082854, 203367448730, 122201571351, 68124213284, 79540453483, 29230301194, 82747719778, 108601671716, 277382692928, 15179645078, 381564289060, 413433856009, 375641997332, 449567653897, 396307464342, 407816831018, 348719087626, 357883510794, 372473724951, 473417187337, 384502464595, 503854858333, 353515012119, 437447819284, 269072662528, 398116192376, 511927910520, 135720927390, 501327986771, 86929768484, 230655000618, 278403416100, 447184437248, 184981389462, 322512748692, 338181029910, 408034672663, 418674049024, 21960720505, 237537198171, 285322313782, 364923191332, 345992462346, 479896797326, 173176389715, 314775109715, 512040173617, 50984321148, 74257530880, 139989614615, 146578145280, 233089007636, 415113019542, 473526042633, 178130255937, 328770519060, 371693060260, 462120419348, 67077341220]
  | 2 => [108160483382, 332931530842, 268570722446, 99058974758, 439167352925, 397596229681, 412267315248, 472010784791, 47367258232, 224727793779, 237395181578, 248001003530, 297208971300, 384385351689, 71719256064, 72256847881, 77219430423, 149630746647, 160366985380, 206837973037, 304709894144, 342978134099, 33185267722, 274078040222, 449958314117, 453637636096, 185260376212, 452948066397, 163166552073, 270211022848, 503070851082, 167651180553, 5940772884, 316797485065, 201244934164, 438372466830, 98493595813, 224585777175, 263674986650, 59447443466, 375946018958, 513044512880, 103677100077, 330168729764, 196613898263, 403396231218, 26472480817, 26681737239, 115943407634, 442123812913, 134487867392, 167888355351, 355829219470, 464580116518, 426523492361, 56386715658, 142151974962, 446396891159, 74795253836, 414903631990, 14703656998, 73770795017, 356373823524, 469929295892]
  | 3 => [18937151511, 131341484052, 215381573786, 136418558123, 347356266654, 355718004745, 122482655277, 154856259734, 73690382346, 189224058903, 244839940096, 472486903828, 499439960084, 82268258425, 184531746839, 408126095402, 496957653046, 496300916756, 289848164352, 79952543753, 200391000112, 36952211492, 136030191774, 244596998154, 349992386658, 432682893335, 231878295706, 33582546978, 285631578166, 306545164322, 472344887319, 8041791497, 26429554688, 220749627392, 307206553600, 338993152112, 478734057482, 101297094798, 173854818368, 231215595543, 422752354408, 441405472858, 312853004371, 377006260242, 33974845561, 227728228456, 231687127050, 440316395596, 347673133090, 200248983552, 35110649856, 44351356951, 52484308992, 164403478693, 177622876183, 190453383168, 232226685023, 351541198884, 45134250022, 161831321712, 172533612554, 196007297047, 305831936158, 181785264138]
  | 4 => [259067871367, 349850370048, 46665695315, 50345017354, 184712036352, 459570085898, 408247337102, 45389971498, 203384291362, 327081459722, 455433322550, 476346908681, 164960337943, 45058162711, 271098839049, 300043600036, 431028830208, 14903869531, 218877722647, 450401206442, 142060028046, 145739350026, 86716776448, 101119557642, 430302822450, 49627988017, 117601075210, 486650806282, 505235898377, 33856290980, 37535612938, 201022636055, 244778336276, 291558653952, 164684038144, 235313627145, 259208314929, 466818236558, 222189846562, 253140992050, 122204585984, 441160040448, 16941777038, 6330908814, 121111904276, 350366662674, 215163797654, 460709101730, 511714131991, 66636677211, 130710503517, 10373431429, 151147249687, 290106245130, 64042434560, 191462178825, 246217244695, 259116302346, 282029850647, 370897322073, 429010059313, 97259749412, 199523237906, 2275475456]
  | 5 => [64746094612, 162031009882, 468204585064, 291984179223, 439714578442, 482424127488, 354510635018, 147982123057, 53827272819, 167530856471, 161763098666, 166870384790, 252335423511, 279315087398, 373160542291, 385490157632, 466636832791, 246306897943, 333285097510, 475424030738, 386298937344, 349179346944, 84899266570, 231984398374, 275706806430, 387094085677, 94127980567, 179867287594, 194540929034, 281615401002, 285294723072, 308568457336, 403663225003, 452829904938, 503889264649, 48966336548, 151942987938, 238524891306, 316725002263, 119546576919, 156123267110, 339302416496, 425308192822, 468554875022, 489461448704, 30344413204, 174164082752, 317783867441, 9519497374, 13198819338, 195870982164, 32902021140, 62519246981, 360351137956, 462614626327, 56716034068, 159120883766, 162800205824, 324867129427, 245500608535, 259259826176, 347995897866, 80362274816, 158139678740]
  | 6 => [165397528576, 267007754250, 349669031978, 238382874624, 304407183383, 73376464896, 311245078538, 436415561728, 165922144256, 372199194647, 509104160880, 343965827136, 428489375892, 225431912560, 231446413312, 420261462158, 476580151383, 494972895336, 32760004608, 126600151060, 334902525975, 255051366476, 430612086834, 138342957098, 173007306801, 312057725092, 339065634836, 298671210589, 301586382868, 328539439124, 34339029146, 258971336704, 374447407239, 159553028116, 494066008084, 6573916209, 154810974362, 360714272888, 368474587178, 406450208863, 29490479152, 77032718358, 154148274199, 221970104320, 287981371415, 327295893504, 369012310016, 494830878720, 179091865698, 329692545024, 102963413001, 183552442488, 371571490816, 301283540992, 337746919433, 124069675008, 174896381975, 204140773415, 257725038592, 182000549908, 486801276962, 438137192497, 281553207438, 388064804884]
  | 7 => [216633638921, 498586025984, 67875962930, 193040678932, 317772333066, 336014344350, 49607999592, 59394949262, 129866399820, 127617138711, 363578327202, 399860170906, 485615730742, 397955170397, 406994485248, 247764418653, 3163815959, 274407489654, 333594361894, 334557937674, 418554642432, 297887203338, 274154586245, 111185625212, 332603785216, 216613060756, 384148242556, 203824234506, 22240624674, 85596110868, 152252252322, 124504113175, 426912841737, 287720931486, 299668144204, 395615273081, 127189319700, 314957168640, 385534328832, 478979031152, 252182593586, 313840697408, 377993953280, 397813153815, 9823715351, 62828511365, 232674820106, 261063770199, 437322317878, 491276795980, 494956118026, 256871104512, 463864987648, 503396106278, 309008793618, 351200870409, 108217827370, 218453442681, 443956330629, 27051950090, 212791722096, 216471044119, 280987369596, 406472491008]
  | _ => []
def Sd64_0_cpT_L7_g1 : Nat → List Nat
  | 0 => [47653388352, 51332710400, 75020763186, 321724022834, 506157400229, 263039811584, 511095799828, 122455916580, 300951142423, 322053996706, 414103437322, 77357777060, 107416125440, 300909330522, 352467877978, 87232086120, 127047303191, 368123314221, 482426224650, 66800451593, 232630255749, 375597629458, 69661294716, 3738697728, 48271982602, 195432415241, 31167348826, 425384345620, 387451977817, 462761885829, 299792924796, 361023537272, 211803832369, 290084356200, 8879538186, 282498105364, 304101392434, 307780714496, 504867455025, 511247777910, 325936218219, 474313326615, 104049082413, 211727745047, 212717076556, 232762704043, 26503479306, 67624370346, 218356973568, 55388012544, 425242329111, 260103995392, 208032170073, 200327561252, 470228533372, 455965409303, 26445676567, 54481125376, 217874366473, 266594287625, 23165730852, 93687185428, 143824584787, 483932962907]
  | 1 => [13694074890, 143680798762, 374148235328, 463817932850, 476411723786, 473270976550, 324072374376, 472225480727, 33205583926, 351348981910, 412886827031, 331097047040, 410606764068, 166187827320, 168525365290, 239218917518, 476873949273, 20644757504, 75407949847, 237361496084, 460285345812, 511439601687, 146903859200, 291928866978, 316852666472, 395924537465, 58677592222, 207083667494, 210762989591, 40663711827, 131015180452, 170722721812, 173032472576, 252491857970, 471123558515, 313626329097, 463418949796, 2239758345, 90628423680, 214595141786, 233444933668, 267849302036, 138271916130, 301717717002, 421463982098, 75992924169, 202505126021, 257760428194, 39536164988, 50778669056, 121339248663, 157489233929, 272212295703, 490993156208, 25741557922, 325854822464, 41033596951, 156368633865, 302882160663, 61561896996, 136058044558, 147315228672, 33305854047, 48228204642]
  | 2 => [335989571704, 460143329303, 97634091018, 295004995584, 509345726547, 109861142551, 120231952426, 283229814794, 316710649856, 397683392522, 447640698900, 448153845769, 151572316160, 27854307492, 147839844352, 57699205284, 300816924682, 422293602354, 59469267027, 89382125568, 1229848599, 125832986757, 382700158996, 17643536404, 36458463232, 194114486336, 498118098967, 53757476913, 51057655857, 115036192851, 128101449766, 233989668873, 33188413561, 150909812785, 227054649437, 28741599241, 154863599758, 496536322212, 144252731534, 369232183296, 500700151928, 119309271058, 235880448045, 311106535444, 419534274583, 411962900516, 46659862692, 227500949668, 45712539796, 110308950016, 201964257280, 329384001545, 105811673130, 212649705537, 258211512340, 233951264903, 234512842872, 238192164887, 378774290474, 58718617645, 109470089386, 166825033728, 369127260170, 154483556352]
  | 3 => [221180264471, 246737666048, 264997634137, 200636825636, 505312903168, 15932194826, 313610862754, 404647837789, 102989692951, 106678386846, 148768423956, 446786764848, 431954985075, 136836939776, 256279773238, 512426836063, 332213649462, 26262765568, 352236404898, 275613417514, 450820571290, 454499893271, 30746345472, 237189464074, 38350815255, 53012529188, 103837728844, 433367023625, 143603793970, 475276836953, 123355791380, 262812663941, 370438570020, 3517513886, 99843702908, 133013045413, 365076152343, 410916028452, 483412607138, 52544536596, 202107191319, 163796090903, 485285101606, 64287342634, 153118900278, 427900534793, 254483824660, 513624637450, 502015393792, 454435274775, 111075000343, 392168472626, 294418972714, 303942992034, 142360444964, 472199528606, 472560238634, 40375484549, 294956695552, 380384116854, 269413843065, 273093165056, 22323069086, 166083952790]
  | 4 => [214519251077, 468939374615, 51550290044, 125981163570, 335587639330, 381986013184, 339736789030, 101899042987, 225357267115, 263691304969, 470791553159, 130339569806, 171924455478, 50014060544, 183669424148, 20700463124, 130395799552, 196843470857, 460513214512, 40236744704, 406462136343, 447515787309, 48179904548, 158425808930, 394859773961, 449934262295, 192771522653, 128410714150, 380274409481, 300550520927, 386393440305, 395866341376, 27515027598, 236189712429, 509538533414, 89360236665, 324080697427, 471114579978, 264867807270, 396283674634, 406885957722, 512714276984, 193208713320, 192629506071, 289384824852, 27491172362, 366703018134, 145952145512, 289772470282, 367465005066, 298212458534, 419475030158, 481864450068, 90197131313, 300408504320, 338431770624, 135270170624, 305428234289, 443030962185, 11287396352, 197316771982, 214648356864, 315473068108, 340313440292]
  | 5 => [185440075883, 311271293092, 405991456813, 371220217879, 116870348962, 402255642624, 434669551639, 34162212906, 36987994224, 309950611568, 144812277824, 479894372417, 484920656042, 74126131236, 168507801718, 67536027737, 104146993228, 384609026048, 158729240596, 452476010546, 497616420874, 276038680621, 279297785876, 475229978673, 68294279322, 402309382294, 405988704266, 476776824850, 485274812492, 338146885782, 391718174720, 12342853681, 343436820571, 391375880242, 193115258903, 206789738608, 41651404864, 403430834297, 479752355879, 168365785111, 314614022153, 3227451401, 341974909070, 96190988381, 208442490900, 284405334052, 128297664562, 268135497751, 273948737612, 427405869056, 401260281906, 123464253558, 400257712293, 404182597682, 438831153242, 490389700698, 198660915218, 335896903714, 481872379946, 195009642586, 504080367692, 510333419584, 94097113177, 130648834190]
  | 6 => [204722274313, 330627416179, 373332770816, 182144598065, 225595293808, 60456960064, 352082919536, 438875652146, 445576183831, 48996745239, 304710549546, 511776653454, 242095095831, 474561708050, 492729597952, 298099408946, 422280364139, 473352699913, 260741988375, 286934499486, 400115695639, 234977361929, 25244663817, 32975355946, 192538673170, 242230099991, 268087328806, 19631570964, 194867625994, 341991424020, 436535885878, 505698648098, 29729292297, 291146956823, 446078779402, 69625184298, 300450578574, 5985796096, 29354491913, 304376315993, 375866327085, 400620978212, 86773334066, 174116176034, 1900019750, 5579341834, 105977151508, 257041432576, 94469750826, 474099220556, 58282803200, 163305881620, 196733239319, 63381504154, 316904964146, 31279939622, 109679018029, 193699643513, 304242556966, 123620163604, 253416505366, 259315925002, 23934599168, 232026275850]
  | 7 => [26011435115, 74238722066, 122900447394, 463008825492, 72153563201, 89842057280, 352327565348, 73259614208, 217796116489, 216555716608, 33476706437, 46176337962, 373585084436, 201081684006, 73784229888, 243823607884, 292934451223, 306290622512, 339927892103, 474044301322, 162657730583, 15326511124, 96849756160, 120430526464, 21871001693, 308644544532, 455892009058, 423389167778, 19739574434, 421931647010, 214350626839, 292702191626, 129649999967, 304128458752, 322129625088, 33008517120, 235124555786, 219887239206, 72837562377, 413190717564, 258875719800, 482181644330, 488421589154, 22802661376, 300129255424, 507770241073, 58709115000, 84626833428, 137668198550, 328394866726, 331671732344, 363903713280, 437415510016, 475573518370, 158521163796, 394407641111, 430658355223, 38545129634, 181713436692, 321648197641, 413039722496, 15088484456, 270325448846, 389368840202]
  | _ => []
def Sd64_0_cpT_L7_g2 : Nat → List Nat
  | 0 => [398997848197, 77982269516, 189159571466, 236028887164, 56648204338, 424047935488, 436173865005, 184194170880, 209386209314, 213065531415, 166663421961, 381262102528, 4138139790, 7817461770, 120504582209, 308993851457, 275016843418, 58459684874, 123641790487, 228510859384, 482248753152, 490206724208, 501473476618, 162191376407, 190086905879, 223504760886, 325068390464, 280101453862, 45999521792, 49300176916, 128051576967, 109112066097, 119445520426, 387880452141, 403233636494, 63690768538, 153854017546, 17184784504, 84090683481, 377717194775, 357030625280, 444818587802, 304131145804, 247316414584, 406394634263, 14870315158, 390539640854, 435569950740, 179289128983, 229357191333, 25646071920, 93610115193, 127909560343, 366572732537, 368508862487, 24109121626, 421836816407, 431537389606, 223140053042, 173438599188, 233492512922, 507282325513, 216588746762, 244750614538]
  | 1 => [402745393170, 370630852617, 429945782272, 2911502336, 65686798426, 369186570240, 463624143002]
  | _ => []
def Sd64_0_cpT_L7 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => Sd64_0_cpT_L7_g0 (c % 8)
  | 1 => Sd64_0_cpT_L7_g1 (c % 8)
  | 2 => Sd64_0_cpT_L7_g2 (c % 8)
  | _ => []
def Sd64_0_cpT_L8 : Nat → List Nat
  | 0 => [16296430665748, 21183317999665, 25805989216305, 27397518524465, 7579622309937, 11606851780657, 21576090976276, 27414466592817, 8572104605745, 20152773443633, 20481680998449, 7536527147057, 8597242904596, 14404762992660, 10226101190705, 10847637733425, 6921247785009, 2793941172244, 17689050218545]
  | _ => []
def Sd64_0_cpT : Nat → Nat → List Nat
  | 3 => Sd64_0_cpT_L3
  | 4 => Sd64_0_cpT_L4
  | 5 => Sd64_0_cpT_L5
  | 6 => Sd64_0_cpT_L6
  | 7 => Sd64_0_cpT_L7
  | 8 => Sd64_0_cpT_L8
  | _ => fun _ => []
def Sd64_0_cbT_L3 : Nat → List Nat
  | 0 => [0, 2, 5, 5]
  | _ => []
def Sd64_0_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 2, 5, 6, 8, 10, 13, 13, 18, 21, 23, 27, 30, 33, 35, 39, 40, 44, 44, 45, 46, 47, 47, 51, 52, 54, 57, 57, 61, 62, 63, 65, 66, 68, 68]
  | _ => []
def Sd64_0_cbT_L5 : Nat → List Nat
  | 0 => [0, 3, 3, 5, 11, 11, 14, 15, 17, 20, 22, 22, 24, 25, 29, 31, 32, 35, 37, 39, 41, 42, 43, 43, 47, 47, 48, 53, 55, 55, 56, 59, 61, 63, 65, 67, 68, 69, 72, 76, 78, 78, 80, 82, 83, 88, 90, 91, 91, 92, 96, 98, 98, 102, 105, 106, 106, 107, 108, 109, 111, 112, 113, 115]
  | 1 => [116, 117, 121, 122, 124, 127, 136, 139, 141, 146, 147, 149, 154, 155, 155, 156, 156, 159, 160, 161, 163, 164, 164, 165, 167, 170, 174, 179, 181, 183, 185, 187, 194, 195, 196, 198, 198, 203, 205, 208, 209, 214, 215, 216, 218, 220, 220, 223, 226, 226, 228, 229, 231, 234, 237, 238, 239, 241, 245, 248, 254, 254, 254, 257]
  | 2 => [261, 261, 264, 267, 269, 271, 277, 279, 279, 283, 286, 289, 290, 292, 292, 296, 298, 301, 306, 310, 312, 315, 319, 319, 324, 325, 328, 330, 332, 333, 334, 336, 337, 338, 339, 341, 343, 344, 346, 346, 347, 348, 351, 351, 353, 356, 357, 361, 366, 369, 371, 373, 373, 374, 377, 377, 378, 379, 380, 381, 383, 383, 383, 383]
  | 3 => [386, 389, 390, 391, 394, 394, 395, 396, 397, 399, 402, 406, 409, 412, 413, 415, 418, 422, 425, 425, 426, 428, 428, 429, 430, 433, 435, 440, 442, 443, 443, 444, 446, 448]
  | _ => []
def Sd64_0_cbT_L6_g0 : Nat → List Nat
  | 0 => [0, 1, 1, 1, 5, 6, 8, 8, 12, 13, 19, 22, 23, 24, 27, 30, 32, 36, 36, 39, 41, 42, 44, 45, 46, 48, 49, 49, 53, 57, 61, 62, 64, 66, 69, 69, 70, 74, 79, 82, 84, 86, 87, 88, 90, 91, 92, 95, 98, 99, 101, 101, 103, 103, 104, 107, 108, 109, 111, 113, 115, 117, 118, 121]
  | 1 => [122, 125, 126, 126, 130, 133, 134, 134, 136, 140, 141, 141, 141, 143, 144, 146, 146, 151, 152, 155, 158, 160, 162, 163, 164, 164, 167, 168, 170, 171, 174, 175, 180, 182, 183, 185, 186, 186, 188, 192, 193, 195, 196, 199, 201, 204, 206, 206, 209, 211, 212, 212, 213, 216, 216, 217, 217, 219, 222, 225, 226, 228, 233, 234]
  | 2 => [234, 236, 237, 240, 242, 247, 247, 249, 253, 255, 256, 259, 262, 267, 267, 269, 270, 275, 277, 278, 281, 282, 283, 283, 283, 284, 287, 288, 289, 290, 294, 295, 295, 300, 302, 305, 308, 310, 314, 316, 319, 321, 324, 325, 327, 333, 337, 339, 342, 343, 344, 347, 347, 352, 353, 354, 354, 356, 358, 360, 364, 366, 367, 368]
  | 3 => [368, 371, 372, 375, 376, 378, 378, 379, 379, 380, 380, 383, 387, 389, 391, 393, 393, 394, 398, 400, 404, 407, 408, 410, 411, 414, 416, 420, 420, 421, 421, 422, 423, 425, 429, 433, 436, 437, 439, 440, 441, 446, 450, 453, 454, 455, 457, 459, 463, 465, 467, 469, 471, 473, 475, 476, 484, 486, 488, 490, 494, 495, 498, 500]
  | 4 => [501, 504, 505, 507, 510, 511, 512, 513, 516, 518, 520, 521, 521, 523, 525, 529, 531, 533, 535, 538, 542, 542, 544, 545, 545, 547, 548, 550, 551, 553, 557, 558, 561, 564, 565, 567, 568, 572, 573, 577, 579, 580, 581, 583, 587, 591, 595, 598, 600, 603, 604, 606, 607, 608, 609, 610, 614, 615, 615, 618, 620, 621, 627, 627]
  | 5 => [630, 632, 634, 634, 637, 640, 642, 645, 646, 648, 651, 652, 655, 655, 658, 659, 660, 663, 667, 669, 672, 674, 674, 675, 677, 678, 682, 682, 684, 688, 688, 691, 692, 696, 697, 701, 703, 707, 707, 708, 708, 710, 712, 712, 712, 712, 715, 718, 721, 723, 724, 726, 728, 729, 733, 733, 734, 736, 739, 743, 744, 750, 752, 756]
  | 6 => [759, 763, 765, 769, 770, 771, 775, 778, 784, 786, 786, 788, 791, 792, 795, 797, 798, 799, 803, 804, 806, 808, 809, 810, 813, 814, 815, 817, 819, 821, 822, 823, 829, 831, 831, 832, 834, 835, 836, 838, 840, 843, 848, 848, 849, 851, 852, 853, 855, 856, 860, 860, 862, 863, 865, 869, 871, 873, 874, 877, 878, 881, 882, 884]
  | 7 => [884, 886, 887, 890, 892, 895, 896, 897, 902, 904, 906, 911, 912, 912, 912, 915, 917, 918, 924, 925, 925, 927, 929, 929, 932, 933, 935, 937, 939, 942, 945, 947, 948, 950, 953, 958, 960, 961, 966, 969, 971, 973, 977, 977, 981, 982, 985, 985, 987, 991, 994, 995, 997, 999, 1001, 1002, 1005, 1008, 1008, 1010, 1013, 1015, 1016, 1019]
  | _ => []
def Sd64_0_cbT_L6_g1 : Nat → List Nat
  | 0 => [1021, 1022, 1022, 1026, 1027, 1027, 1028, 1032, 1036, 1036, 1037, 1041, 1042, 1045, 1049, 1051, 1052, 1053, 1056, 1061, 1064, 1066, 1068, 1070, 1074, 1075, 1075, 1077, 1078, 1079, 1081, 1081, 1084, 1088, 1089, 1090, 1092, 1092, 1093, 1093, 1096, 1098, 1101, 1103, 1105, 1109, 1110, 1110, 1113, 1114, 1116, 1118, 1119, 1119, 1122, 1123, 1123, 1126, 1126, 1128, 1131, 1135, 1136, 1137]
  | 1 => [1139, 1141, 1142, 1142, 1142, 1145, 1145, 1147, 1149, 1151, 1155, 1156, 1161, 1162, 1165, 1171, 1173, 1176, 1179, 1182, 1183, 1187, 1188, 1189, 1190, 1192, 1195, 1200, 1202, 1207, 1211, 1213, 1215, 1217, 1219, 1220, 1223, 1223, 1224, 1225, 1229, 1230, 1233, 1235, 1237, 1241, 1244, 1248, 1250, 1252, 1255, 1260, 1260, 1263, 1263, 1268, 1270, 1274, 1276, 1277, 1279, 1281, 1284, 1285]
  | 2 => [1286, 1286, 1291, 1292, 1293, 1294, 1298, 1299, 1303, 1304, 1307, 1309, 1311, 1312, 1315, 1315, 1317, 1317, 1319, 1322, 1322, 1323, 1326, 1329, 1332, 1333, 1335, 1337, 1338, 1341, 1342, 1343, 1345, 1348, 1349, 1349, 1353, 1355, 1358, 1359, 1362, 1365, 1366, 1368, 1374, 1375, 1375, 1377, 1378, 1379, 1380, 1383, 1384, 1385, 1385, 1385, 1386, 1389, 1393, 1394, 1396, 1397, 1399, 1402]
  | 3 => [1402, 1403, 1404, 1407, 1408, 1411, 1411, 1411, 1412, 1412, 1416, 1418, 1419, 1422, 1422, 1423, 1424, 1424, 1425, 1429, 1429, 1431, 1434, 1437, 1439, 1441, 1441, 1444, 1444, 1446, 1446, 1449, 1450, 1452, 1453, 1456, 1458, 1460, 1463, 1464, 1468, 1473, 1475, 1476, 1477, 1478, 1481, 1484, 1487, 1490, 1490, 1493, 1494, 1497, 1499, 1502, 1504, 1506, 1508, 1513, 1514, 1517, 1519, 1520]
  | 4 => [1524, 1527, 1530, 1532, 1539, 1540, 1542, 1546, 1547, 1548, 1549, 1552, 1553, 1555, 1561, 1564, 1566, 1566, 1569, 1573, 1575, 1575, 1576, 1577, 1578, 1580, 1582, 1583, 1583, 1583, 1585, 1587, 1590, 1591, 1595, 1596, 1598, 1602, 1606, 1607, 1609, 1611, 1613, 1616, 1618, 1620, 1623, 1628, 1631, 1632, 1633, 1636, 1638, 1640, 1643, 1646, 1646, 1648, 1650, 1653, 1656, 1658, 1660, 1661]
  | 5 => [1663, 1666, 1668, 1672, 1672, 1675, 1675, 1678, 1681, 1682, 1685, 1688, 1689, 1690, 1692, 1696, 1698, 1699, 1703, 1707, 1712, 1714, 1716, 1717, 1717, 1717, 1719, 1723, 1725, 1727, 1731, 1731, 1733, 1735, 1736, 1739, 1741, 1743, 1745, 1747, 1751, 1751, 1759, 1761, 1763, 1765, 1767, 1768, 1769, 1772, 1775, 1779, 1780, 1781, 1783, 1784, 1787, 1788, 1791, 1792, 1795, 1797, 1801, 1804]
  | 6 => [1806, 1809, 1810, 1810, 1811, 1811, 1812, 1815, 1816, 1819, 1820, 1822, 1822, 1823, 1823, 1825, 1826, 1826, 1828, 1831, 1833, 1834, 1834, 1836, 1836, 1836, 1836, 1839, 1842, 1844, 1847, 1849, 1851, 1852, 1860, 1861, 1863, 1864, 1868, 1871, 1871, 1874, 1875, 1877, 1878, 1882, 1883, 1885, 1889, 1890, 1891, 1891, 1892, 1892, 1894, 1895, 1900, 1903, 1904, 1909, 1910, 1912, 1914, 1916]
  | 7 => [1917, 1922, 1924, 1924, 1926, 1926, 1927, 1929, 1932, 1932, 1934, 1936, 1939, 1942, 1944, 1946, 1949, 1951, 1951, 1955, 1956, 1959, 1960, 1962, 1963, 1965, 1966, 1971, 1974, 1975, 1977, 1978, 1980, 1982, 1984, 1987, 1989, 1990, 1993, 1994, 1996, 1999, 2003]
  | _ => []
def Sd64_0_cbT_L6 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => Sd64_0_cbT_L6_g0 (c % 8)
  | 1 => Sd64_0_cbT_L6_g1 (c % 8)
  | _ => []
def Sd64_0_cbT_L7_g0 : Nat → List Nat
  | 0 => [0, 0, 1, 2, 6, 9, 10, 13, 14, 15, 18, 19, 21, 23, 25, 26, 27, 27, 28, 29, 32, 33, 36, 38, 43, 45, 46, 49, 50, 51, 53, 55, 56, 57, 59, 59, 63, 65, 68, 69, 69, 69, 71, 72, 72, 74, 78, 80, 81, 82, 82, 83, 84, 85, 89, 91, 92, 93, 96, 97, 98, 102, 107, 111]
  | 1 => [113, 115, 115, 116, 123, 127, 127, 129, 130, 130, 131, 133, 136, 142, 146, 147, 150, 150, 154, 156, 156, 158, 159, 160, 162, 164, 165, 167, 170, 170, 172, 174, 176, 178, 178, 180, 182, 183, 186, 186, 188, 191, 191, 192, 195, 198, 200, 205, 206, 209, 210, 210, 211, 213, 213, 216, 216, 218, 219, 221, 222, 223, 229, 234]
  | 2 => [236, 240, 241, 242, 247, 250, 255, 258, 262, 263, 267, 268, 269, 269, 273, 275, 276, 278, 281, 283, 284, 285, 289, 290, 294, 294, 296, 298, 298, 299, 302, 305, 305, 307, 310, 313, 314, 316, 316, 317, 318, 319, 323, 324, 326, 327, 328, 330, 333, 337, 340, 341, 341, 342, 346, 349, 355, 359, 365, 367, 367, 368, 371, 374]
  | 3 => [375, 375, 379, 382, 386, 386, 387, 389, 392, 395, 397, 400, 402, 405, 407, 407, 411, 414, 417, 418, 419, 422, 424, 425, 425, 425, 432, 434, 434, 436, 437, 439, 439, 443, 445, 446, 446, 448, 450, 454, 454, 457, 458, 461, 463, 464, 467, 469, 470, 471, 473, 475, 476, 479, 481, 481, 484, 488, 492, 496, 499, 502, 502, 504]
  | 4 => [507, 512, 517, 519, 523, 527, 527, 531, 531, 531, 534, 535, 537, 537, 538, 540, 542, 544, 546, 548, 548, 552, 553, 554, 554, 554, 558, 561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 570, 570, 572, 576, 577, 577, 579, 581, 582, 584, 587, 589, 593, 598, 598, 602, 605, 611, 613, 618, 621, 624, 630, 632, 633, 635, 638]
  | 5 => [642, 645, 652, 653, 655, 658, 659, 660, 663, 663, 667, 668, 672, 674, 675, 678, 681, 685, 686, 686, 688, 692, 692, 695, 699, 703, 707, 707, 709, 712, 716, 716, 717, 718, 720, 720, 721, 723, 726, 726, 728, 732, 734, 737, 743, 745, 746, 747, 750, 751, 752, 753, 754, 756, 758, 761, 761, 761, 764, 766, 770, 774, 775, 779]
  | 6 => [781, 783, 787, 790, 790, 794, 795, 795, 797, 797, 797, 800, 801, 803, 805, 806, 807, 809, 810, 811, 813, 815, 818, 821, 822, 824, 827, 832, 835, 836, 838, 839, 841, 842, 845, 847, 847, 850, 853, 854, 855, 856, 861, 861, 862, 863, 866, 868, 871, 873, 875, 878, 882, 883, 883, 888, 888, 891, 893, 894, 899, 900, 900, 901]
  | 7 => [905, 908, 911, 914, 916, 917, 918, 923, 928, 929, 931, 933, 938, 940, 940, 943, 944, 946, 949, 951, 954, 955, 957, 958, 958, 958, 959, 960, 964, 967, 967, 969, 970, 970, 973, 974, 980, 981, 981, 984, 987, 988, 990, 992, 992, 993, 993, 993, 995, 995, 997, 998, 1000, 1003, 1006, 1009, 1014, 1017, 1021, 1025, 1028, 1031, 1032, 1032]
  | _ => []
def Sd64_0_cbT_L7_g1 : Nat → List Nat
  | 0 => [1034, 1035, 1036, 1038, 1040, 1041, 1044, 1047, 1051, 1052, 1053, 1054, 1054, 1055, 1059, 1061, 1064, 1064, 1064, 1065, 1066, 1067, 1069, 1070, 1072, 1074, 1076, 1079, 1082, 1083, 1086, 1089, 1091, 1093, 1094, 1094, 1095]
  | _ => []
def Sd64_0_cbT_L7 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => Sd64_0_cbT_L7_g0 (c % 8)
  | 1 => Sd64_0_cbT_L7_g1 (c % 8)
  | _ => []
def Sd64_0_cbT_L8 : Nat → List Nat
  | 0 => [0, 3, 4, 5, 8, 11, 11, 14, 16, 17, 19]
  | _ => []
def Sd64_0_cbT : Nat → Nat → List Nat
  | 3 => Sd64_0_cbT_L3
  | 4 => Sd64_0_cbT_L4
  | 5 => Sd64_0_cbT_L5
  | 6 => Sd64_0_cbT_L6
  | 7 => Sd64_0_cbT_L7
  | 8 => Sd64_0_cbT_L8
  | _ => fun _ => []
def Sd64_0_cbAt (s b : Nat) : Nat := (Sd64_0_cbT s (b / 64)).getD (b % 64) 0
def Sd64_0_cpAt (s i : Nat) : Nat := (Sd64_0_cpT s (i / 64)).getD (i % 64) 0
def Sd64_0_cvAt (k : Nat) : Nat :=
  let e := (Sd64_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd64_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d66_0 roots_d66_0 8 s ws hint
  | 1 => checkCutEntry dom_d65_0 roots_d65_0 7 s ws hint
  | 2 => checkCutEntry dom_d83_0 roots_d83_0 4 s ws hint
  | 3 => checkCutEntry dom_d97_1 roots_d97_1 5 s ws hint
  | 4 => checkCutEntry dom_d69_0 roots_d69_0 4 s ws hint
  | 5 => checkCutEntry dom_d72_0 roots_d72_0 6 s ws hint
  | 6 => checkCutEntry dom_d88_16 roots_d88_16 5 s ws hint
  | 7 => checkCutEntry dom_d66_2 roots_d66_2 6 s ws hint
  | 8 => checkCutEntry dom_d74_0 roots_d74_0 5 s ws hint
  | 9 => checkCutEntry dom_d82_2 roots_d82_2 5 s ws hint
  | 10 => checkCutEntry dom_d83_2 roots_d83_2 4 s ws hint
  | 11 => checkCutEntry dom_d97_0 roots_d97_0 4 s ws hint
  | 12 => checkCutEntry dom_d98_0 roots_d98_0 5 s ws hint
  | _ => false
def Sd64_0_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd64_0_cpAt s) (fun k => Sd64_0_checkCutByIdx s ws (Sd64_0_cvAt k)) (h1 / Sd64_0_CM s) 12
    (Sd64_0_cbAt s (h1 % Sd64_0_CM s)) (Sd64_0_cbAt s (h1 % Sd64_0_CM s + 1))
def Sd64_0_cutHit (s : Nat) (ws : List Nat) : Bool := Sd64_0_cutHitH s (hk 0 ws) ws
theorem Sd64_0_cutHitH_sound {u ys} (h : Sd64_0_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d64_0 Sd64_0_goalM u ys := by
  unfold Sd64_0_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd64_0_checkCutByIdx u ys (Sd64_0_cvAt k) = true := hk1
  unfold Sd64_0_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d66_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d65_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d83_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d97_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d69_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d72_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d88_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d66_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d74_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d82_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d83_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d97_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d98_0 _ hc
  · contradiction
theorem Sd64_0_cutHit_sound {u ys} (h : Sd64_0_cutHit u ys = true) : ¬ RunD dom_d64_0 Sd64_0_goalM u ys := Sd64_0_cutHitH_sound h
def Sd64_0_symsG : List (List (Nat × Nat)) := []
theorem Sd64_0_symsG_ok : Sd64_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d64_0 == dom_d64_0) && (applyMoves ms Sd64_0_goalM == Sd64_0_goalM)) = true := by decide +kernel
def Sd64_0_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd64_0_xsG : List Nat := []
def Sd64_0_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd64_0_symsG cz (hk 0 cz)
def Sd64_0_oriC (zs : List Nat) : List Nat := capply dom_d64_0 Sd64_0_goalM (csel (ckeys Sd64_0_xsG Sd64_0_goalM zs) Sd64_0_netG) zs
def Sd64_0_ori (zs : List Nat) : List Nat := Sd64_0_oriP (Sd64_0_oriC zs)
theorem Sd64_0_ori_ok {u ys} (h : RunD dom_d64_0 Sd64_0_goalM u ys) : RunD dom_d64_0 Sd64_0_goalM u (Sd64_0_ori ys) :=
  pickMin_runD 0 (Sd64_0_oriC ys) (capply_runD (csel (ckeys Sd64_0_xsG Sd64_0_goalM ys) Sd64_0_netG) ys h) Sd64_0_symsG (Sd64_0_oriC ys) (hk 0 (Sd64_0_oriC ys)) Sd64_0_symsG_ok (capply_runD (csel (ckeys Sd64_0_xsG Sd64_0_goalM ys) Sd64_0_netG) ys h)
def Sd64_0_Z (s : Nat) := bar dom_d64_0 Sd64_0_goalM Sd64_0_pairsG Sd64_0_r1sG Sd64_0_r2sG Sd64_0_mpG Sd64_0_SD Sd64_0_SS Sd64_0_NN Sd64_0_htAt Sd64_0_idxH Sd64_0_ori 0 Sd64_0_pool6G Sd64_0_cutHitH s
theorem Sd64_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd64_0_Z 0 i = true := by omega
theorem Sd64_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd64_0_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd64_0_z2 : ∀ i, 0 ≤ i → i < 2 → Sd64_0_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd64_0_Z 2) 2 0 = true)
theorem Sd64_0_z3_0 : span (Sd64_0_Z 3) 4 0 = true := by decide +kernel
theorem Sd64_0_z3_1 : span (Sd64_0_Z 3) 4 4 = true := by decide +kernel
theorem Sd64_0_z3_2 : span (Sd64_0_Z 3) 4 8 = true := by decide +kernel
theorem Sd64_0_z3_3 : span (Sd64_0_Z 3) 1 12 = true := by decide +kernel
theorem Sd64_0_z3 : ∀ i, 0 ≤ i → i < 13 → Sd64_0_Z 3 i = true := fun i _ hi =>
  (if h0 : i < 8 then (if h1 : i < 4 then span_ok Sd64_0_z3_0 i (by omega) (by omega) else span_ok Sd64_0_z3_1 i (by omega) (by omega)) else (if h1 : i < 12 then span_ok Sd64_0_z3_2 i (by omega) (by omega) else span_ok Sd64_0_z3_3 i (by omega) (by omega)))
theorem Sd64_0_z4_0 : span (Sd64_0_Z 4) 4 0 = true := by decide +kernel
theorem Sd64_0_z4_1 : span (Sd64_0_Z 4) 4 4 = true := by decide +kernel
theorem Sd64_0_z4_2 : span (Sd64_0_Z 4) 4 8 = true := by decide +kernel
theorem Sd64_0_z4_3 : span (Sd64_0_Z 4) 4 12 = true := by decide +kernel
theorem Sd64_0_z4_4 : span (Sd64_0_Z 4) 4 16 = true := by decide +kernel
theorem Sd64_0_z4_5 : span (Sd64_0_Z 4) 4 20 = true := by decide +kernel
theorem Sd64_0_z4_6 : span (Sd64_0_Z 4) 4 24 = true := by decide +kernel
theorem Sd64_0_z4_7 : span (Sd64_0_Z 4) 4 28 = true := by decide +kernel
theorem Sd64_0_z4_8 : span (Sd64_0_Z 4) 4 32 = true := by decide +kernel
theorem Sd64_0_z4_9 : span (Sd64_0_Z 4) 4 36 = true := by decide +kernel
theorem Sd64_0_z4_10 : span (Sd64_0_Z 4) 4 40 = true := by decide +kernel
theorem Sd64_0_z4_11 : span (Sd64_0_Z 4) 4 44 = true := by decide +kernel
theorem Sd64_0_z4_12 : span (Sd64_0_Z 4) 4 48 = true := by decide +kernel
theorem Sd64_0_z4_13 : span (Sd64_0_Z 4) 1 52 = true := by decide +kernel
theorem Sd64_0_z4 : ∀ i, 0 ≤ i → i < 53 → Sd64_0_Z 4 i = true := fun i _ hi =>
  (if h0 : i < 28 then (if h1 : i < 12 then (if h2 : i < 4 then span_ok Sd64_0_z4_0 i (by omega) (by omega) else (if h3 : i < 8 then span_ok Sd64_0_z4_1 i (by omega) (by omega) else span_ok Sd64_0_z4_2 i (by omega) (by omega))) else (if h2 : i < 20 then (if h3 : i < 16 then span_ok Sd64_0_z4_3 i (by omega) (by omega) else span_ok Sd64_0_z4_4 i (by omega) (by omega)) else (if h3 : i < 24 then span_ok Sd64_0_z4_5 i (by omega) (by omega) else span_ok Sd64_0_z4_6 i (by omega) (by omega)))) else (if h1 : i < 40 then (if h2 : i < 32 then span_ok Sd64_0_z4_7 i (by omega) (by omega) else (if h3 : i < 36 then span_ok Sd64_0_z4_8 i (by omega) (by omega) else span_ok Sd64_0_z4_9 i (by omega) (by omega))) else (if h2 : i < 48 then (if h3 : i < 44 then span_ok Sd64_0_z4_10 i (by omega) (by omega) else span_ok Sd64_0_z4_11 i (by omega) (by omega)) else (if h3 : i < 52 then span_ok Sd64_0_z4_12 i (by omega) (by omega) else span_ok Sd64_0_z4_13 i (by omega) (by omega)))))
theorem Sd64_0_z5_0 : span (Sd64_0_Z 5) 4 0 = true := by decide +kernel
theorem Sd64_0_z5_1 : span (Sd64_0_Z 5) 4 4 = true := by decide +kernel
theorem Sd64_0_z5_2 : span (Sd64_0_Z 5) 4 8 = true := by decide +kernel
theorem Sd64_0_z5_3 : span (Sd64_0_Z 5) 4 12 = true := by decide +kernel
theorem Sd64_0_z5_4 : span (Sd64_0_Z 5) 4 16 = true := by decide +kernel
theorem Sd64_0_z5_5 : span (Sd64_0_Z 5) 4 20 = true := by decide +kernel
theorem Sd64_0_z5_6 : span (Sd64_0_Z 5) 4 24 = true := by decide +kernel
theorem Sd64_0_z5_7 : span (Sd64_0_Z 5) 4 28 = true := by decide +kernel
theorem Sd64_0_z5_8 : span (Sd64_0_Z 5) 4 32 = true := by decide +kernel
theorem Sd64_0_z5_9 : span (Sd64_0_Z 5) 4 36 = true := by decide +kernel
theorem Sd64_0_z5_10 : span (Sd64_0_Z 5) 4 40 = true := by decide +kernel
theorem Sd64_0_z5_11 : span (Sd64_0_Z 5) 4 44 = true := by decide +kernel
theorem Sd64_0_z5_12 : span (Sd64_0_Z 5) 4 48 = true := by decide +kernel
theorem Sd64_0_z5_13 : span (Sd64_0_Z 5) 4 52 = true := by decide +kernel
theorem Sd64_0_z5_14 : span (Sd64_0_Z 5) 4 56 = true := by decide +kernel
theorem Sd64_0_z5_15 : span (Sd64_0_Z 5) 4 60 = true := by decide +kernel
theorem Sd64_0_z5_16 : span (Sd64_0_Z 5) 4 64 = true := by decide +kernel
theorem Sd64_0_z5_17 : span (Sd64_0_Z 5) 4 68 = true := by decide +kernel
theorem Sd64_0_z5_18 : span (Sd64_0_Z 5) 4 72 = true := by decide +kernel
theorem Sd64_0_z5_19 : span (Sd64_0_Z 5) 4 76 = true := by decide +kernel
theorem Sd64_0_z5_20 : span (Sd64_0_Z 5) 4 80 = true := by decide +kernel
theorem Sd64_0_z5_21 : span (Sd64_0_Z 5) 4 84 = true := by decide +kernel
theorem Sd64_0_z5_22 : span (Sd64_0_Z 5) 4 88 = true := by decide +kernel
theorem Sd64_0_z5_23 : span (Sd64_0_Z 5) 4 92 = true := by decide +kernel
theorem Sd64_0_z5_24 : span (Sd64_0_Z 5) 4 96 = true := by decide +kernel
theorem Sd64_0_z5_25 : span (Sd64_0_Z 5) 4 100 = true := by decide +kernel
theorem Sd64_0_z5_26 : span (Sd64_0_Z 5) 4 104 = true := by decide +kernel
theorem Sd64_0_z5_27 : span (Sd64_0_Z 5) 4 108 = true := by decide +kernel
theorem Sd64_0_z5_28 : span (Sd64_0_Z 5) 4 112 = true := by decide +kernel
theorem Sd64_0_z5_29 : span (Sd64_0_Z 5) 4 116 = true := by decide +kernel
theorem Sd64_0_z5_30 : span (Sd64_0_Z 5) 4 120 = true := by decide +kernel
theorem Sd64_0_z5_31 : span (Sd64_0_Z 5) 4 124 = true := by decide +kernel
theorem Sd64_0_z5_32 : span (Sd64_0_Z 5) 4 128 = true := by decide +kernel
theorem Sd64_0_z5_33 : span (Sd64_0_Z 5) 4 132 = true := by decide +kernel
theorem Sd64_0_z5_34 : span (Sd64_0_Z 5) 3 136 = true := by decide +kernel
theorem Sd64_0_z5 : ∀ i, 0 ≤ i → i < 139 → Sd64_0_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 68 then (if h1 : i < 32 then (if h2 : i < 16 then (if h3 : i < 8 then (if h4 : i < 4 then span_ok Sd64_0_z5_0 i (by omega) (by omega) else span_ok Sd64_0_z5_1 i (by omega) (by omega)) else (if h4 : i < 12 then span_ok Sd64_0_z5_2 i (by omega) (by omega) else span_ok Sd64_0_z5_3 i (by omega) (by omega))) else (if h3 : i < 24 then (if h4 : i < 20 then span_ok Sd64_0_z5_4 i (by omega) (by omega) else span_ok Sd64_0_z5_5 i (by omega) (by omega)) else (if h4 : i < 28 then span_ok Sd64_0_z5_6 i (by omega) (by omega) else span_ok Sd64_0_z5_7 i (by omega) (by omega)))) else (if h2 : i < 48 then (if h3 : i < 40 then (if h4 : i < 36 then span_ok Sd64_0_z5_8 i (by omega) (by omega) else span_ok Sd64_0_z5_9 i (by omega) (by omega)) else (if h4 : i < 44 then span_ok Sd64_0_z5_10 i (by omega) (by omega) else span_ok Sd64_0_z5_11 i (by omega) (by omega))) else (if h3 : i < 56 then (if h4 : i < 52 then span_ok Sd64_0_z5_12 i (by omega) (by omega) else span_ok Sd64_0_z5_13 i (by omega) (by omega)) else (if h4 : i < 60 then span_ok Sd64_0_z5_14 i (by omega) (by omega) else (if h5 : i < 64 then span_ok Sd64_0_z5_15 i (by omega) (by omega) else span_ok Sd64_0_z5_16 i (by omega) (by omega)))))) else (if h1 : i < 104 then (if h2 : i < 84 then (if h3 : i < 76 then (if h4 : i < 72 then span_ok Sd64_0_z5_17 i (by omega) (by omega) else span_ok Sd64_0_z5_18 i (by omega) (by omega)) else (if h4 : i < 80 then span_ok Sd64_0_z5_19 i (by omega) (by omega) else span_ok Sd64_0_z5_20 i (by omega) (by omega))) else (if h3 : i < 92 then (if h4 : i < 88 then span_ok Sd64_0_z5_21 i (by omega) (by omega) else span_ok Sd64_0_z5_22 i (by omega) (by omega)) else (if h4 : i < 96 then span_ok Sd64_0_z5_23 i (by omega) (by omega) else (if h5 : i < 100 then span_ok Sd64_0_z5_24 i (by omega) (by omega) else span_ok Sd64_0_z5_25 i (by omega) (by omega))))) else (if h2 : i < 120 then (if h3 : i < 112 then (if h4 : i < 108 then span_ok Sd64_0_z5_26 i (by omega) (by omega) else span_ok Sd64_0_z5_27 i (by omega) (by omega)) else (if h4 : i < 116 then span_ok Sd64_0_z5_28 i (by omega) (by omega) else span_ok Sd64_0_z5_29 i (by omega) (by omega))) else (if h3 : i < 128 then (if h4 : i < 124 then span_ok Sd64_0_z5_30 i (by omega) (by omega) else span_ok Sd64_0_z5_31 i (by omega) (by omega)) else (if h4 : i < 132 then span_ok Sd64_0_z5_32 i (by omega) (by omega) else (if h5 : i < 136 then span_ok Sd64_0_z5_33 i (by omega) (by omega) else span_ok Sd64_0_z5_34 i (by omega) (by omega)))))))
theorem Sd64_0_z6_0 : span (Sd64_0_Z 6) 4 0 = true := by decide +kernel
theorem Sd64_0_z6_1 : span (Sd64_0_Z 6) 4 4 = true := by decide +kernel
theorem Sd64_0_z6_2 : span (Sd64_0_Z 6) 4 8 = true := by decide +kernel
theorem Sd64_0_z6_3 : span (Sd64_0_Z 6) 4 12 = true := by decide +kernel
theorem Sd64_0_z6_4 : span (Sd64_0_Z 6) 4 16 = true := by decide +kernel
theorem Sd64_0_z6_5 : span (Sd64_0_Z 6) 4 20 = true := by decide +kernel
theorem Sd64_0_z6_6 : span (Sd64_0_Z 6) 4 24 = true := by decide +kernel
theorem Sd64_0_z6_7 : span (Sd64_0_Z 6) 4 28 = true := by decide +kernel
theorem Sd64_0_z6_8 : span (Sd64_0_Z 6) 4 32 = true := by decide +kernel
theorem Sd64_0_z6_9 : span (Sd64_0_Z 6) 4 36 = true := by decide +kernel
theorem Sd64_0_z6_10 : span (Sd64_0_Z 6) 4 40 = true := by decide +kernel
theorem Sd64_0_z6_11 : span (Sd64_0_Z 6) 4 44 = true := by decide +kernel
theorem Sd64_0_z6_12 : span (Sd64_0_Z 6) 4 48 = true := by decide +kernel
theorem Sd64_0_z6_13 : span (Sd64_0_Z 6) 4 52 = true := by decide +kernel
theorem Sd64_0_z6_14 : span (Sd64_0_Z 6) 4 56 = true := by decide +kernel
theorem Sd64_0_z6_15 : span (Sd64_0_Z 6) 4 60 = true := by decide +kernel
theorem Sd64_0_z6_16 : span (Sd64_0_Z 6) 4 64 = true := by decide +kernel
theorem Sd64_0_z6_17 : span (Sd64_0_Z 6) 4 68 = true := by decide +kernel
theorem Sd64_0_z6_18 : span (Sd64_0_Z 6) 4 72 = true := by decide +kernel
theorem Sd64_0_z6_19 : span (Sd64_0_Z 6) 4 76 = true := by decide +kernel
theorem Sd64_0_z6_20 : span (Sd64_0_Z 6) 4 80 = true := by decide +kernel
theorem Sd64_0_z6_21 : span (Sd64_0_Z 6) 4 84 = true := by decide +kernel
theorem Sd64_0_z6_22 : span (Sd64_0_Z 6) 4 88 = true := by decide +kernel
theorem Sd64_0_z6_23 : span (Sd64_0_Z 6) 4 92 = true := by decide +kernel
theorem Sd64_0_z6_24 : span (Sd64_0_Z 6) 4 96 = true := by decide +kernel
theorem Sd64_0_z6_25 : span (Sd64_0_Z 6) 4 100 = true := by decide +kernel
theorem Sd64_0_z6_26 : span (Sd64_0_Z 6) 4 104 = true := by decide +kernel
theorem Sd64_0_z6_27 : span (Sd64_0_Z 6) 4 108 = true := by decide +kernel
theorem Sd64_0_z6_28 : span (Sd64_0_Z 6) 4 112 = true := by decide +kernel
theorem Sd64_0_z6_29 : span (Sd64_0_Z 6) 4 116 = true := by decide +kernel
theorem Sd64_0_z6_30 : span (Sd64_0_Z 6) 4 120 = true := by decide +kernel
theorem Sd64_0_z6_31 : span (Sd64_0_Z 6) 4 124 = true := by decide +kernel
theorem Sd64_0_z6_32 : span (Sd64_0_Z 6) 4 128 = true := by decide +kernel
theorem Sd64_0_z6_33 : span (Sd64_0_Z 6) 4 132 = true := by decide +kernel
theorem Sd64_0_z6_34 : span (Sd64_0_Z 6) 4 136 = true := by decide +kernel
theorem Sd64_0_z6_35 : span (Sd64_0_Z 6) 4 140 = true := by decide +kernel
theorem Sd64_0_z6_36 : span (Sd64_0_Z 6) 4 144 = true := by decide +kernel
theorem Sd64_0_z6_37 : span (Sd64_0_Z 6) 4 148 = true := by decide +kernel
theorem Sd64_0_z6_38 : span (Sd64_0_Z 6) 4 152 = true := by decide +kernel
theorem Sd64_0_z6_39 : span (Sd64_0_Z 6) 4 156 = true := by decide +kernel
theorem Sd64_0_z6_40 : span (Sd64_0_Z 6) 4 160 = true := by decide +kernel
theorem Sd64_0_z6_41 : span (Sd64_0_Z 6) 4 164 = true := by decide +kernel
theorem Sd64_0_z6_42 : span (Sd64_0_Z 6) 4 168 = true := by decide +kernel
theorem Sd64_0_z6_43 : span (Sd64_0_Z 6) 4 172 = true := by decide +kernel
theorem Sd64_0_z6_44 : span (Sd64_0_Z 6) 4 176 = true := by decide +kernel
theorem Sd64_0_z6_45 : span (Sd64_0_Z 6) 4 180 = true := by decide +kernel
theorem Sd64_0_z6_46 : span (Sd64_0_Z 6) 4 184 = true := by decide +kernel
theorem Sd64_0_z6_47 : span (Sd64_0_Z 6) 4 188 = true := by decide +kernel
theorem Sd64_0_z6_48 : span (Sd64_0_Z 6) 4 192 = true := by decide +kernel
theorem Sd64_0_z6_49 : span (Sd64_0_Z 6) 4 196 = true := by decide +kernel
theorem Sd64_0_z6_50 : span (Sd64_0_Z 6) 4 200 = true := by decide +kernel
theorem Sd64_0_z6_51 : span (Sd64_0_Z 6) 4 204 = true := by decide +kernel
theorem Sd64_0_z6_52 : span (Sd64_0_Z 6) 4 208 = true := by decide +kernel
theorem Sd64_0_z6_53 : span (Sd64_0_Z 6) 4 212 = true := by decide +kernel
theorem Sd64_0_z6_54 : span (Sd64_0_Z 6) 4 216 = true := by decide +kernel
theorem Sd64_0_z6_55 : span (Sd64_0_Z 6) 4 220 = true := by decide +kernel
theorem Sd64_0_z6_56 : span (Sd64_0_Z 6) 4 224 = true := by decide +kernel
theorem Sd64_0_z6_57 : span (Sd64_0_Z 6) 4 228 = true := by decide +kernel
theorem Sd64_0_z6_58 : span (Sd64_0_Z 6) 4 232 = true := by decide +kernel
theorem Sd64_0_z6_59 : span (Sd64_0_Z 6) 4 236 = true := by decide +kernel
theorem Sd64_0_z6_60 : span (Sd64_0_Z 6) 4 240 = true := by decide +kernel
theorem Sd64_0_z6_61 : span (Sd64_0_Z 6) 4 244 = true := by decide +kernel
theorem Sd64_0_z6_62 : span (Sd64_0_Z 6) 4 248 = true := by decide +kernel
theorem Sd64_0_z6_63 : span (Sd64_0_Z 6) 4 252 = true := by decide +kernel
theorem Sd64_0_z6_64 : span (Sd64_0_Z 6) 4 256 = true := by decide +kernel
theorem Sd64_0_z6_65 : span (Sd64_0_Z 6) 4 260 = true := by decide +kernel
theorem Sd64_0_z6_66 : span (Sd64_0_Z 6) 4 264 = true := by decide +kernel
theorem Sd64_0_z6_67 : span (Sd64_0_Z 6) 4 268 = true := by decide +kernel
theorem Sd64_0_z6_68 : span (Sd64_0_Z 6) 4 272 = true := by decide +kernel
theorem Sd64_0_z6_69 : span (Sd64_0_Z 6) 4 276 = true := by decide +kernel
theorem Sd64_0_z6_70 : span (Sd64_0_Z 6) 4 280 = true := by decide +kernel
theorem Sd64_0_z6_71 : span (Sd64_0_Z 6) 4 284 = true := by decide +kernel
theorem Sd64_0_z6_72 : span (Sd64_0_Z 6) 4 288 = true := by decide +kernel
theorem Sd64_0_z6_73 : span (Sd64_0_Z 6) 4 292 = true := by decide +kernel
theorem Sd64_0_z6_74 : span (Sd64_0_Z 6) 4 296 = true := by decide +kernel
theorem Sd64_0_z6_75 : span (Sd64_0_Z 6) 4 300 = true := by decide +kernel
theorem Sd64_0_z6_76 : span (Sd64_0_Z 6) 4 304 = true := by decide +kernel
theorem Sd64_0_z6_77 : span (Sd64_0_Z 6) 4 308 = true := by decide +kernel
theorem Sd64_0_z6_78 : span (Sd64_0_Z 6) 4 312 = true := by decide +kernel
theorem Sd64_0_z6_79 : span (Sd64_0_Z 6) 4 316 = true := by decide +kernel
theorem Sd64_0_z6_80 : span (Sd64_0_Z 6) 4 320 = true := by decide +kernel
theorem Sd64_0_z6_81 : span (Sd64_0_Z 6) 4 324 = true := by decide +kernel
theorem Sd64_0_z6_82 : span (Sd64_0_Z 6) 2 328 = true := by decide +kernel
theorem Sd64_0_z6 : ∀ i, 0 ≤ i → i < 330 → Sd64_0_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 164 then (if h1 : i < 80 then (if h2 : i < 40 then (if h3 : i < 20 then (if h4 : i < 8 then (if h5 : i < 4 then span_ok Sd64_0_z6_0 i (by omega) (by omega) else span_ok Sd64_0_z6_1 i (by omega) (by omega)) else (if h5 : i < 12 then span_ok Sd64_0_z6_2 i (by omega) (by omega) else (if h6 : i < 16 then span_ok Sd64_0_z6_3 i (by omega) (by omega) else span_ok Sd64_0_z6_4 i (by omega) (by omega)))) else (if h4 : i < 28 then (if h5 : i < 24 then span_ok Sd64_0_z6_5 i (by omega) (by omega) else span_ok Sd64_0_z6_6 i (by omega) (by omega)) else (if h5 : i < 32 then span_ok Sd64_0_z6_7 i (by omega) (by omega) else (if h6 : i < 36 then span_ok Sd64_0_z6_8 i (by omega) (by omega) else span_ok Sd64_0_z6_9 i (by omega) (by omega))))) else (if h3 : i < 60 then (if h4 : i < 48 then (if h5 : i < 44 then span_ok Sd64_0_z6_10 i (by omega) (by omega) else span_ok Sd64_0_z6_11 i (by omega) (by omega)) else (if h5 : i < 52 then span_ok Sd64_0_z6_12 i (by omega) (by omega) else (if h6 : i < 56 then span_ok Sd64_0_z6_13 i (by omega) (by omega) else span_ok Sd64_0_z6_14 i (by omega) (by omega)))) else (if h4 : i < 68 then (if h5 : i < 64 then span_ok Sd64_0_z6_15 i (by omega) (by omega) else span_ok Sd64_0_z6_16 i (by omega) (by omega)) else (if h5 : i < 72 then span_ok Sd64_0_z6_17 i (by omega) (by omega) else (if h6 : i < 76 then span_ok Sd64_0_z6_18 i (by omega) (by omega) else span_ok Sd64_0_z6_19 i (by omega) (by omega)))))) else (if h2 : i < 120 then (if h3 : i < 100 then (if h4 : i < 88 then (if h5 : i < 84 then span_ok Sd64_0_z6_20 i (by omega) (by omega) else span_ok Sd64_0_z6_21 i (by omega) (by omega)) else (if h5 : i < 92 then span_ok Sd64_0_z6_22 i (by omega) (by omega) else (if h6 : i < 96 then span_ok Sd64_0_z6_23 i (by omega) (by omega) else span_ok Sd64_0_z6_24 i (by omega) (by omega)))) else (if h4 : i < 108 then (if h5 : i < 104 then span_ok Sd64_0_z6_25 i (by omega) (by omega) else span_ok Sd64_0_z6_26 i (by omega) (by omega)) else (if h5 : i < 112 then span_ok Sd64_0_z6_27 i (by omega) (by omega) else (if h6 : i < 116 then span_ok Sd64_0_z6_28 i (by omega) (by omega) else span_ok Sd64_0_z6_29 i (by omega) (by omega))))) else (if h3 : i < 140 then (if h4 : i < 128 then (if h5 : i < 124 then span_ok Sd64_0_z6_30 i (by omega) (by omega) else span_ok Sd64_0_z6_31 i (by omega) (by omega)) else (if h5 : i < 132 then span_ok Sd64_0_z6_32 i (by omega) (by omega) else (if h6 : i < 136 then span_ok Sd64_0_z6_33 i (by omega) (by omega) else span_ok Sd64_0_z6_34 i (by omega) (by omega)))) else (if h4 : i < 152 then (if h5 : i < 144 then span_ok Sd64_0_z6_35 i (by omega) (by omega) else (if h6 : i < 148 then span_ok Sd64_0_z6_36 i (by omega) (by omega) else span_ok Sd64_0_z6_37 i (by omega) (by omega))) else (if h5 : i < 156 then span_ok Sd64_0_z6_38 i (by omega) (by omega) else (if h6 : i < 160 then span_ok Sd64_0_z6_39 i (by omega) (by omega) else span_ok Sd64_0_z6_40 i (by omega) (by omega))))))) else (if h1 : i < 248 then (if h2 : i < 204 then (if h3 : i < 184 then (if h4 : i < 172 then (if h5 : i < 168 then span_ok Sd64_0_z6_41 i (by omega) (by omega) else span_ok Sd64_0_z6_42 i (by omega) (by omega)) else (if h5 : i < 176 then span_ok Sd64_0_z6_43 i (by omega) (by omega) else (if h6 : i < 180 then span_ok Sd64_0_z6_44 i (by omega) (by omega) else span_ok Sd64_0_z6_45 i (by omega) (by omega)))) else (if h4 : i < 192 then (if h5 : i < 188 then span_ok Sd64_0_z6_46 i (by omega) (by omega) else span_ok Sd64_0_z6_47 i (by omega) (by omega)) else (if h5 : i < 196 then span_ok Sd64_0_z6_48 i (by omega) (by omega) else (if h6 : i < 200 then span_ok Sd64_0_z6_49 i (by omega) (by omega) else span_ok Sd64_0_z6_50 i (by omega) (by omega))))) else (if h3 : i < 224 then (if h4 : i < 212 then (if h5 : i < 208 then span_ok Sd64_0_z6_51 i (by omega) (by omega) else span_ok Sd64_0_z6_52 i (by omega) (by omega)) else (if h5 : i < 216 then span_ok Sd64_0_z6_53 i (by omega) (by omega) else (if h6 : i < 220 then span_ok Sd64_0_z6_54 i (by omega) (by omega) else span_ok Sd64_0_z6_55 i (by omega) (by omega)))) else (if h4 : i < 236 then (if h5 : i < 228 then span_ok Sd64_0_z6_56 i (by omega) (by omega) else (if h6 : i < 232 then span_ok Sd64_0_z6_57 i (by omega) (by omega) else span_ok Sd64_0_z6_58 i (by omega) (by omega))) else (if h5 : i < 240 then span_ok Sd64_0_z6_59 i (by omega) (by omega) else (if h6 : i < 244 then span_ok Sd64_0_z6_60 i (by omega) (by omega) else span_ok Sd64_0_z6_61 i (by omega) (by omega)))))) else (if h2 : i < 288 then (if h3 : i < 268 then (if h4 : i < 256 then (if h5 : i < 252 then span_ok Sd64_0_z6_62 i (by omega) (by omega) else span_ok Sd64_0_z6_63 i (by omega) (by omega)) else (if h5 : i < 260 then span_ok Sd64_0_z6_64 i (by omega) (by omega) else (if h6 : i < 264 then span_ok Sd64_0_z6_65 i (by omega) (by omega) else span_ok Sd64_0_z6_66 i (by omega) (by omega)))) else (if h4 : i < 276 then (if h5 : i < 272 then span_ok Sd64_0_z6_67 i (by omega) (by omega) else span_ok Sd64_0_z6_68 i (by omega) (by omega)) else (if h5 : i < 280 then span_ok Sd64_0_z6_69 i (by omega) (by omega) else (if h6 : i < 284 then span_ok Sd64_0_z6_70 i (by omega) (by omega) else span_ok Sd64_0_z6_71 i (by omega) (by omega))))) else (if h3 : i < 308 then (if h4 : i < 296 then (if h5 : i < 292 then span_ok Sd64_0_z6_72 i (by omega) (by omega) else span_ok Sd64_0_z6_73 i (by omega) (by omega)) else (if h5 : i < 300 then span_ok Sd64_0_z6_74 i (by omega) (by omega) else (if h6 : i < 304 then span_ok Sd64_0_z6_75 i (by omega) (by omega) else span_ok Sd64_0_z6_76 i (by omega) (by omega)))) else (if h4 : i < 320 then (if h5 : i < 312 then span_ok Sd64_0_z6_77 i (by omega) (by omega) else (if h6 : i < 316 then span_ok Sd64_0_z6_78 i (by omega) (by omega) else span_ok Sd64_0_z6_79 i (by omega) (by omega))) else (if h5 : i < 324 then span_ok Sd64_0_z6_80 i (by omega) (by omega) else (if h6 : i < 328 then span_ok Sd64_0_z6_81 i (by omega) (by omega) else span_ok Sd64_0_z6_82 i (by omega) (by omega))))))))
theorem Sd64_0_z7_0 : span (Sd64_0_Z 7) 4 0 = true := by decide +kernel
theorem Sd64_0_z7_1 : span (Sd64_0_Z 7) 4 4 = true := by decide +kernel
theorem Sd64_0_z7_2 : span (Sd64_0_Z 7) 4 8 = true := by decide +kernel
theorem Sd64_0_z7_3 : span (Sd64_0_Z 7) 4 12 = true := by decide +kernel
theorem Sd64_0_z7_4 : span (Sd64_0_Z 7) 4 16 = true := by decide +kernel
theorem Sd64_0_z7_5 : span (Sd64_0_Z 7) 4 20 = true := by decide +kernel
theorem Sd64_0_z7_6 : span (Sd64_0_Z 7) 4 24 = true := by decide +kernel
theorem Sd64_0_z7_7 : span (Sd64_0_Z 7) 4 28 = true := by decide +kernel
theorem Sd64_0_z7_8 : span (Sd64_0_Z 7) 4 32 = true := by decide +kernel
theorem Sd64_0_z7_9 : span (Sd64_0_Z 7) 4 36 = true := by decide +kernel
theorem Sd64_0_z7_10 : span (Sd64_0_Z 7) 4 40 = true := by decide +kernel
theorem Sd64_0_z7_11 : span (Sd64_0_Z 7) 4 44 = true := by decide +kernel
theorem Sd64_0_z7_12 : span (Sd64_0_Z 7) 4 48 = true := by decide +kernel
theorem Sd64_0_z7_13 : span (Sd64_0_Z 7) 4 52 = true := by decide +kernel
theorem Sd64_0_z7_14 : span (Sd64_0_Z 7) 4 56 = true := by decide +kernel
theorem Sd64_0_z7_15 : span (Sd64_0_Z 7) 4 60 = true := by decide +kernel
theorem Sd64_0_z7_16 : span (Sd64_0_Z 7) 4 64 = true := by decide +kernel
theorem Sd64_0_z7_17 : span (Sd64_0_Z 7) 4 68 = true := by decide +kernel
theorem Sd64_0_z7_18 : span (Sd64_0_Z 7) 4 72 = true := by decide +kernel
theorem Sd64_0_z7_19 : span (Sd64_0_Z 7) 4 76 = true := by decide +kernel
theorem Sd64_0_z7_20 : span (Sd64_0_Z 7) 4 80 = true := by decide +kernel
theorem Sd64_0_z7_21 : span (Sd64_0_Z 7) 4 84 = true := by decide +kernel
theorem Sd64_0_z7_22 : span (Sd64_0_Z 7) 4 88 = true := by decide +kernel
theorem Sd64_0_z7_23 : span (Sd64_0_Z 7) 4 92 = true := by decide +kernel
theorem Sd64_0_z7_24 : span (Sd64_0_Z 7) 4 96 = true := by decide +kernel
theorem Sd64_0_z7_25 : span (Sd64_0_Z 7) 4 100 = true := by decide +kernel
theorem Sd64_0_z7_26 : span (Sd64_0_Z 7) 4 104 = true := by decide +kernel
theorem Sd64_0_z7_27 : span (Sd64_0_Z 7) 4 108 = true := by decide +kernel
theorem Sd64_0_z7_28 : span (Sd64_0_Z 7) 4 112 = true := by decide +kernel
theorem Sd64_0_z7_29 : span (Sd64_0_Z 7) 4 116 = true := by decide +kernel
theorem Sd64_0_z7_30 : span (Sd64_0_Z 7) 4 120 = true := by decide +kernel
theorem Sd64_0_z7_31 : span (Sd64_0_Z 7) 4 124 = true := by decide +kernel
theorem Sd64_0_z7_32 : span (Sd64_0_Z 7) 4 128 = true := by decide +kernel
theorem Sd64_0_z7_33 : span (Sd64_0_Z 7) 4 132 = true := by decide +kernel
theorem Sd64_0_z7_34 : span (Sd64_0_Z 7) 4 136 = true := by decide +kernel
theorem Sd64_0_z7_35 : span (Sd64_0_Z 7) 4 140 = true := by decide +kernel
theorem Sd64_0_z7_36 : span (Sd64_0_Z 7) 4 144 = true := by decide +kernel
theorem Sd64_0_z7_37 : span (Sd64_0_Z 7) 4 148 = true := by decide +kernel
theorem Sd64_0_z7_38 : span (Sd64_0_Z 7) 4 152 = true := by decide +kernel
theorem Sd64_0_z7_39 : span (Sd64_0_Z 7) 4 156 = true := by decide +kernel
theorem Sd64_0_z7_40 : span (Sd64_0_Z 7) 4 160 = true := by decide +kernel
theorem Sd64_0_z7_41 : span (Sd64_0_Z 7) 4 164 = true := by decide +kernel
theorem Sd64_0_z7_42 : span (Sd64_0_Z 7) 4 168 = true := by decide +kernel
theorem Sd64_0_z7_43 : span (Sd64_0_Z 7) 4 172 = true := by decide +kernel
theorem Sd64_0_z7_44 : span (Sd64_0_Z 7) 4 176 = true := by decide +kernel
theorem Sd64_0_z7_45 : span (Sd64_0_Z 7) 4 180 = true := by decide +kernel
theorem Sd64_0_z7_46 : span (Sd64_0_Z 7) 4 184 = true := by decide +kernel
theorem Sd64_0_z7_47 : span (Sd64_0_Z 7) 4 188 = true := by decide +kernel
theorem Sd64_0_z7_48 : span (Sd64_0_Z 7) 4 192 = true := by decide +kernel
theorem Sd64_0_z7_49 : span (Sd64_0_Z 7) 4 196 = true := by decide +kernel
theorem Sd64_0_z7_50 : span (Sd64_0_Z 7) 4 200 = true := by decide +kernel
theorem Sd64_0_z7_51 : span (Sd64_0_Z 7) 4 204 = true := by decide +kernel
theorem Sd64_0_z7_52 : span (Sd64_0_Z 7) 4 208 = true := by decide +kernel
theorem Sd64_0_z7_53 : span (Sd64_0_Z 7) 4 212 = true := by decide +kernel
theorem Sd64_0_z7_54 : span (Sd64_0_Z 7) 4 216 = true := by decide +kernel
theorem Sd64_0_z7_55 : span (Sd64_0_Z 7) 4 220 = true := by decide +kernel
theorem Sd64_0_z7_56 : span (Sd64_0_Z 7) 4 224 = true := by decide +kernel
theorem Sd64_0_z7_57 : span (Sd64_0_Z 7) 4 228 = true := by decide +kernel
theorem Sd64_0_z7_58 : span (Sd64_0_Z 7) 4 232 = true := by decide +kernel
theorem Sd64_0_z7_59 : span (Sd64_0_Z 7) 1 236 = true := by decide +kernel
theorem Sd64_0_z7 : ∀ i, 0 ≤ i → i < 237 → Sd64_0_Z 7 i = true := fun i _ hi =>
  (if h0 : i < 120 then (if h1 : i < 60 then (if h2 : i < 28 then (if h3 : i < 12 then (if h4 : i < 4 then span_ok Sd64_0_z7_0 i (by omega) (by omega) else (if h5 : i < 8 then span_ok Sd64_0_z7_1 i (by omega) (by omega) else span_ok Sd64_0_z7_2 i (by omega) (by omega))) else (if h4 : i < 20 then (if h5 : i < 16 then span_ok Sd64_0_z7_3 i (by omega) (by omega) else span_ok Sd64_0_z7_4 i (by omega) (by omega)) else (if h5 : i < 24 then span_ok Sd64_0_z7_5 i (by omega) (by omega) else span_ok Sd64_0_z7_6 i (by omega) (by omega)))) else (if h3 : i < 44 then (if h4 : i < 36 then (if h5 : i < 32 then span_ok Sd64_0_z7_7 i (by omega) (by omega) else span_ok Sd64_0_z7_8 i (by omega) (by omega)) else (if h5 : i < 40 then span_ok Sd64_0_z7_9 i (by omega) (by omega) else span_ok Sd64_0_z7_10 i (by omega) (by omega))) else (if h4 : i < 52 then (if h5 : i < 48 then span_ok Sd64_0_z7_11 i (by omega) (by omega) else span_ok Sd64_0_z7_12 i (by omega) (by omega)) else (if h5 : i < 56 then span_ok Sd64_0_z7_13 i (by omega) (by omega) else span_ok Sd64_0_z7_14 i (by omega) (by omega))))) else (if h2 : i < 88 then (if h3 : i < 72 then (if h4 : i < 64 then span_ok Sd64_0_z7_15 i (by omega) (by omega) else (if h5 : i < 68 then span_ok Sd64_0_z7_16 i (by omega) (by omega) else span_ok Sd64_0_z7_17 i (by omega) (by omega))) else (if h4 : i < 80 then (if h5 : i < 76 then span_ok Sd64_0_z7_18 i (by omega) (by omega) else span_ok Sd64_0_z7_19 i (by omega) (by omega)) else (if h5 : i < 84 then span_ok Sd64_0_z7_20 i (by omega) (by omega) else span_ok Sd64_0_z7_21 i (by omega) (by omega)))) else (if h3 : i < 104 then (if h4 : i < 96 then (if h5 : i < 92 then span_ok Sd64_0_z7_22 i (by omega) (by omega) else span_ok Sd64_0_z7_23 i (by omega) (by omega)) else (if h5 : i < 100 then span_ok Sd64_0_z7_24 i (by omega) (by omega) else span_ok Sd64_0_z7_25 i (by omega) (by omega))) else (if h4 : i < 112 then (if h5 : i < 108 then span_ok Sd64_0_z7_26 i (by omega) (by omega) else span_ok Sd64_0_z7_27 i (by omega) (by omega)) else (if h5 : i < 116 then span_ok Sd64_0_z7_28 i (by omega) (by omega) else span_ok Sd64_0_z7_29 i (by omega) (by omega)))))) else (if h1 : i < 180 then (if h2 : i < 148 then (if h3 : i < 132 then (if h4 : i < 124 then span_ok Sd64_0_z7_30 i (by omega) (by omega) else (if h5 : i < 128 then span_ok Sd64_0_z7_31 i (by omega) (by omega) else span_ok Sd64_0_z7_32 i (by omega) (by omega))) else (if h4 : i < 140 then (if h5 : i < 136 then span_ok Sd64_0_z7_33 i (by omega) (by omega) else span_ok Sd64_0_z7_34 i (by omega) (by omega)) else (if h5 : i < 144 then span_ok Sd64_0_z7_35 i (by omega) (by omega) else span_ok Sd64_0_z7_36 i (by omega) (by omega)))) else (if h3 : i < 164 then (if h4 : i < 156 then (if h5 : i < 152 then span_ok Sd64_0_z7_37 i (by omega) (by omega) else span_ok Sd64_0_z7_38 i (by omega) (by omega)) else (if h5 : i < 160 then span_ok Sd64_0_z7_39 i (by omega) (by omega) else span_ok Sd64_0_z7_40 i (by omega) (by omega))) else (if h4 : i < 172 then (if h5 : i < 168 then span_ok Sd64_0_z7_41 i (by omega) (by omega) else span_ok Sd64_0_z7_42 i (by omega) (by omega)) else (if h5 : i < 176 then span_ok Sd64_0_z7_43 i (by omega) (by omega) else span_ok Sd64_0_z7_44 i (by omega) (by omega))))) else (if h2 : i < 208 then (if h3 : i < 192 then (if h4 : i < 184 then span_ok Sd64_0_z7_45 i (by omega) (by omega) else (if h5 : i < 188 then span_ok Sd64_0_z7_46 i (by omega) (by omega) else span_ok Sd64_0_z7_47 i (by omega) (by omega))) else (if h4 : i < 200 then (if h5 : i < 196 then span_ok Sd64_0_z7_48 i (by omega) (by omega) else span_ok Sd64_0_z7_49 i (by omega) (by omega)) else (if h5 : i < 204 then span_ok Sd64_0_z7_50 i (by omega) (by omega) else span_ok Sd64_0_z7_51 i (by omega) (by omega)))) else (if h3 : i < 224 then (if h4 : i < 216 then (if h5 : i < 212 then span_ok Sd64_0_z7_52 i (by omega) (by omega) else span_ok Sd64_0_z7_53 i (by omega) (by omega)) else (if h5 : i < 220 then span_ok Sd64_0_z7_54 i (by omega) (by omega) else span_ok Sd64_0_z7_55 i (by omega) (by omega))) else (if h4 : i < 232 then (if h5 : i < 228 then span_ok Sd64_0_z7_56 i (by omega) (by omega) else span_ok Sd64_0_z7_57 i (by omega) (by omega)) else (if h5 : i < 236 then span_ok Sd64_0_z7_58 i (by omega) (by omega) else span_ok Sd64_0_z7_59 i (by omega) (by omega)))))))
theorem Sd64_0_z8_0 : span (Sd64_0_Z 8) 4 0 = true := by decide +kernel
theorem Sd64_0_z8_1 : span (Sd64_0_Z 8) 4 4 = true := by decide +kernel
theorem Sd64_0_z8_2 : span (Sd64_0_Z 8) 4 8 = true := by decide +kernel
theorem Sd64_0_z8_3 : span (Sd64_0_Z 8) 4 12 = true := by decide +kernel
theorem Sd64_0_z8_4 : span (Sd64_0_Z 8) 4 16 = true := by decide +kernel
theorem Sd64_0_z8_5 : span (Sd64_0_Z 8) 4 20 = true := by decide +kernel
theorem Sd64_0_z8_6 : span (Sd64_0_Z 8) 3 24 = true := by decide +kernel
theorem Sd64_0_z8 : ∀ i, 0 ≤ i → i < 27 → Sd64_0_Z 8 i = true := fun i _ hi =>
  (if h0 : i < 12 then (if h1 : i < 4 then span_ok Sd64_0_z8_0 i (by omega) (by omega) else (if h2 : i < 8 then span_ok Sd64_0_z8_1 i (by omega) (by omega) else span_ok Sd64_0_z8_2 i (by omega) (by omega))) else (if h1 : i < 20 then (if h2 : i < 16 then span_ok Sd64_0_z8_3 i (by omega) (by omega) else span_ok Sd64_0_z8_4 i (by omega) (by omega)) else (if h2 : i < 24 then span_ok Sd64_0_z8_5 i (by omega) (by omega) else span_ok Sd64_0_z8_6 i (by omega) (by omega))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd64_0_z9 : ∀ i, 0 ≤ i → i < 1 → Sd64_0_Z 9 i = true :=
  span_ok (by decide +kernel : span (Sd64_0_Z 9) 1 0 = true)
theorem Sd64_0_checked (s : Nat) (hs : s ≤ 9) : ∀ i < Sd64_0_NN s, Sd64_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd64_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd64_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd64_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd64_0_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd64_0_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd64_0_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd64_0_z6 i (Nat.zero_le i) hi
  · exact fun i hi => Sd64_0_z7 i (Nat.zero_le i) hi
  · exact fun i hi => Sd64_0_z8 i (Nat.zero_le i) hi
  · exact fun i hi => Sd64_0_z9 i (Nat.zero_le i) hi
def Sd64_0_RootG (s : Nat) : Bool :=
  scr dom_d64_0 Sd64_0_goalM s Sd64_0_pool6G Sd64_0_xsM || Sd64_0_cutHit s (Sd64_0_ori Sd64_0_xsM) || found Sd64_0_SS Sd64_0_NN Sd64_0_idx s (Sd64_0_ori Sd64_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd64_0_rootChecked : span Sd64_0_RootG 5 5 = true := by decide +kernel
theorem Sd64_0_proper_failG : ∀ zs ∈ Sd64_0_xsM.sublists, zs ≠ Sd64_0_xsM → unorientedCov Sd64_0_pairsG zs = false := by decide +kernel
theorem Sd64_0_noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_d64_0 Sd64_0_goalM s Sd64_0_xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok Sd64_0_rootChecked s hmin (by omega)
  unfold Sd64_0_RootG at hr
  rw [scr_no Sd64_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd64_0_cutHit_sound hcut (Sd64_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd64_0_SD_eq (by decide +kernel) Sd64_0_ori_ok Sd64_0_cutHitH_sound Sd64_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd64_0_ori_ok h))
theorem Sd64_0_noCircuit : Lower dom_d64_0 roots_d64_0 goalT 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d64_0 goalT := by
    have h0 : isConstB dom_d64_0 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd64_0_xsM ∧ ws.Perm zs := by
    refine ⟨Sd64_0_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd64_0_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd64_0_xsM
  · subst heq; exact Sd64_0_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd64_0_pairsG (by decide +kernel) hrun'
    have hbad := Sd64_0_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d64_0 : Lower dom_d64_0 roots_d64_0 goalT 10 := Sd64_0_noCircuit

def dom_127 : Nat := (18446744073709551615 * 18446744073709551616 + 18446744073709551615)
set_option maxRecDepth 100000 in
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_127 : Lower dom_127 roots_127 goalT 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((18446744073709551615 * 18446744073709551616 + 0), 0, 64)] (by decide +kernel) (by decide +kernel) low_d64_0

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
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 14]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_100443__k11_aux

theorem PEqualNP.Outside.V_meta_100443__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374325935315415040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374325935315415040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_100443__k11_aux.upper, PEqualNP.Outside.V_meta_100443__k11_aux.lower⟩
