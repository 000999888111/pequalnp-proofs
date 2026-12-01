import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_107932__k10_aux

def tabT : ℕ := 0xfffffeeefecc0000 * 2 ^ 64 + 0xf000f000f0000000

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

def dom_d67_64 : Nat := (1229782938247303441 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d67_64 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d67_64 : Lower dom_d67_64 roots_d67_64 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1157442765409226768 * 18446744073709551616 + 0), 88, 92)] (by decide +kernel) (by decide +kernel) low_d71_68

def dom_d78_72 : Nat := (216176080698999552 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d78_72 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d78_72 : List (Nat × Nat) := [((47851476196393130 * 18446744073709551616 + 47851476196393130), 7), ((723401728380766730 * 18446744073709551616 + 723401728380766730), 3), ((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1)]
theorem lowT_d78_72 : Lower dom_d71_68 roots_d71_68 (applyMoves isoMv_d78_72 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d71_68
theorem low_d78_72 : Lower dom_d78_72 roots_d78_72 goalT 4 :=
  lower_iso isoMv_d78_72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d78_72

def dom_d70_64 : Nat := (217020518514230019 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d70_64 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d70_64 : Lower dom_d70_64 roots_d70_64 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((216176080698999552 * 18446744073709551616 + 0), 81, 89)] (by decide +kernel) (by decide +kernel) low_d78_72

def dom_d75_72 : Nat := (1224997790627664128 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d75_72 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d75_72 : List (Nat × Nat) := [((67555025218437360 * 18446744073709551616 + 67555025218437360), 4)]
theorem lowT_d75_72 : Lower dom_d71_68 roots_d71_68 (applyMoves isoMv_d75_72 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d71_68
theorem low_d75_72 : Lower dom_d75_72 roots_d75_72 goalT 4 :=
  lower_iso isoMv_d75_72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d75_72

def dom_d74_72 : Nat := (3674993371882992384 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d74_72 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d74_72 : Lower dom_d74_72 roots_d74_72 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2449995581255328256 * 18446744073709551616 + 0), 88, 89)] (by decide +kernel) (by decide +kernel) low_d75_72

def dom_d70_68 : Nat := (3472328296227680304 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d70_68 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d70_68 : Lower dom_d70_68 roots_d70_68 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2314885530818453536 * 18446744073709551616 + 0), 100, 101)] (by decide +kernel) (by decide +kernel) low_d71_68

def dom_d66_64 : Nat := (3689348814741910323 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d66_64 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd66_64_pairsG : List (Nat × Nat) := [(65, 97), (69, 101), (73, 89), (73, 105), (76, 92), (76, 108), (77, 93), (77, 109), (80, 112), (81, 89), (81, 113), (84, 92), (84, 116), (85, 93), (85, 117), (88, 89), (88, 92), (88, 120), (96, 97), (96, 112), (100, 101), (100, 108), (100, 116), (104, 105), (104, 108), (104, 120)]
set_option maxRecDepth 100000 in
def Sd66_64_r1sG : List Nat := [65, 69, 73, 73, 76, 76, 77, 77, 80, 81, 81, 84, 84, 85, 85, 88, 88, 88, 96, 96, 100, 100, 100, 104, 104, 104]
set_option maxRecDepth 100000 in
def Sd66_64_r2sG : List Nat := [97, 101, 89, 105, 92, 108, 93, 109, 112, 89, 113, 92, 116, 93, 117, 89, 92, 120, 97, 112, 101, 108, 116, 105, 108, 120]
def Sd66_64_mpG : Nat := 2 ^ 26 - 1
set_option maxRecDepth 100000 in
def Sd66_64_pool6G : List Nat := []
def Sd66_64_xsM : List Nat := roots_d66_64.map (· &&& dom_d66_64)
def Sd66_64_goalM : Nat := goalT &&& dom_d66_64
def Sd66_64_NN : Nat → Nat
  | 4 => 3
  | 5 => 6
  | 6 => 1
  | _ => 0
def Sd66_64_dictT : Nat → List Nat
  | 0 => [(2459565876494606882 * 18446744073709551616 + 0), (3472328296227680304 * 18446744073709551616 + 0), (3674993371882979328 * 18446744073709551616 + 0), (3689292520605548544 * 18446744073709551616 + 0), (3689348813882916864 * 18446744073709551616 + 0), (3674993371882992384 * 18446744073709551616 + 0), (3689330049743462946 * 18446744073709551616 + 0), (3689292519746568192 * 18446744073709551616 + 0), (3689348814741897216 * 18446744073709551616 + 0), (56294136361779 * 18446744073709551616 + 0), (858993459 * 18446744073709551616 + 0)]
  | _ => []
def Sd66_64_wireAt (i : Nat) : Nat := (Sd66_64_dictT (i / 64)).getD (i % 64) 0
def Sd66_64_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4], [1, 5, 3, 6, 4], [0, 1, 5, 7, 8]]
  | _ => []
def Sd66_64_stT_L5 : Nat → List (List Nat)
  | 0 => [[9, 0, 1, 5, 3, 4], [0, 1, 5, 7, 3, 4], [10, 0, 1, 5, 3, 4], [10, 0, 1, 5, 3], [0, 1, 5, 3, 4, 8], [9, 0, 1, 5, 4]]
  | _ => []
def Sd66_64_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 5, 3, 4]]
  | _ => []
def Sd66_64_stT : Nat → Nat → List (List Nat)
  | 4 => Sd66_64_stT_L4
  | 5 => Sd66_64_stT_L5
  | 6 => Sd66_64_stT_L6
  | _ => fun _ => []
def Sd66_64_SS (s j : Nat) : List Nat := ((Sd66_64_stT s (j / 64)).getD (j % 64) []).map Sd66_64_wireAt
def Sd66_64_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd66_64_SS s j).map (fun w => (w, projBit Sd66_64_r1sG w, projBit Sd66_64_r2sG w))
theorem Sd66_64_SD_eq (s j : Nat) :
    Sd66_64_SD s j = (Sd66_64_SS s j).map (fun w => (w, projBit Sd66_64_r1sG w, projBit Sd66_64_r2sG w)) := rfl
def Sd66_64_htAt (s i : Nat) : Nat := hk 0 (Sd66_64_SS s i)
def Sd66_64_BM : Nat → Nat
  | 4 => 5
  | 5 => 10
  | 6 => 2
  | _ => 1
def Sd66_64_btT_L4 : Nat → List Nat
  | 0 => [0, 0, 1, 3, 3]
  | _ => []
def Sd66_64_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 0, 1, 1, 1, 1, 3, 4, 5]
  | _ => []
def Sd66_64_btT_L6 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd66_64_btT : Nat → Nat → List Nat
  | 4 => Sd66_64_btT_L4
  | 5 => Sd66_64_btT_L5
  | 6 => Sd66_64_btT_L6
  | _ => fun _ => []
def Sd66_64_btAt (s b : Nat) : Nat := (Sd66_64_btT s (b / 64)).getD (b % 64) 0
def Sd66_64_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd66_64_htAt s) (Sd66_64_NN s) h1 4 (Sd66_64_btAt s (h1 % Sd66_64_BM s))
def Sd66_64_idx (s : Nat) (zs : List Nat) : Nat := Sd66_64_idxH s (hk 0 zs)
def Sd66_64_hdT : Nat → List (Nat × Nat)
  | 0 => [(2, 0), (1, 0), (3, 0), (0, 0)]
  | _ => []
def Sd66_64_CM : Nat → Nat
  | 4 => 3
  | 5 => 14
  | _ => 1
def Sd66_64_cpT_L4 : Nat → List Nat
  | 0 => [23218032410625, 87263020122115, 15999655870464, 33438831083522, 91395877306371]
  | _ => []
def Sd66_64_cpT_L5 : Nat → List Nat
  | 0 => [14829808975875, 4576486752259, 9320697626625, 19433459744769, 7740478914563, 8870688391168, 362202988545, 16967958069251, 1403251392515, 8852031930371, 9095822049280, 13718358589441, 16616807268352, 19542963191809, 12717297106945, 12810987372544, 7708007530497, 16260224385025, 2621099474944, 4290632024067, 5593874038787, 9666816573440, 373260746755, 10502001131523, 2108778479619, 10545123229697, 19584830799875]
  | _ => []
def Sd66_64_cpT : Nat → Nat → List Nat
  | 4 => Sd66_64_cpT_L4
  | 5 => Sd66_64_cpT_L5
  | _ => fun _ => []
def Sd66_64_cbT_L4 : Nat → List Nat
  | 0 => [0, 2, 3, 5]
  | _ => []
def Sd66_64_cbT_L5 : Nat → List Nat
  | 0 => [0, 1, 2, 3, 3, 4, 6, 8, 12, 14, 16, 18, 22, 24, 27]
  | _ => []
def Sd66_64_cbT : Nat → Nat → List Nat
  | 4 => Sd66_64_cbT_L4
  | 5 => Sd66_64_cbT_L5
  | _ => fun _ => []
def Sd66_64_cbAt (s b : Nat) : Nat := (Sd66_64_cbT s (b / 64)).getD (b % 64) 0
def Sd66_64_cpAt (s i : Nat) : Nat := (Sd66_64_cpT s (i / 64)).getD (i % 64) 0
def Sd66_64_cvAt (k : Nat) : Nat :=
  let e := (Sd66_64_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd66_64_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d67_64 roots_d67_64 5 s ws hint
  | 1 => checkCutEntry dom_d70_64 roots_d70_64 5 s ws hint
  | 2 => checkCutEntry dom_d74_72 roots_d74_72 5 s ws hint
  | 3 => checkCutEntry dom_d70_68 roots_d70_68 5 s ws hint
  | _ => false
def Sd66_64_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd66_64_cpAt s) (fun k => Sd66_64_checkCutByIdx s ws (Sd66_64_cvAt k)) (h1 / Sd66_64_CM s) 12
    (Sd66_64_cbAt s (h1 % Sd66_64_CM s)) (Sd66_64_cbAt s (h1 % Sd66_64_CM s + 1))
def Sd66_64_cutHit (s : Nat) (ws : List Nat) : Bool := Sd66_64_cutHitH s (hk 0 ws) ws
theorem Sd66_64_cutHitH_sound {u ys} (h : Sd66_64_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d66_64 Sd66_64_goalM u ys := by
  unfold Sd66_64_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd66_64_checkCutByIdx u ys (Sd66_64_cvAt k) = true := hk1
  unfold Sd66_64_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d67_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d70_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d74_72 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d70_68 _ hc
  · contradiction
theorem Sd66_64_cutHit_sound {u ys} (h : Sd66_64_cutHit u ys = true) : ¬ RunD dom_d66_64 Sd66_64_goalM u ys := Sd66_64_cutHitH_sound h
def Sd66_64_symsG : List (List (Nat × Nat)) := []
theorem Sd66_64_symsG_ok : Sd66_64_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d66_64 == dom_d66_64) && (applyMoves ms Sd66_64_goalM == Sd66_64_goalM)) = true := by decide +kernel
def Sd66_64_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd66_64_xsG : List Nat := []
def Sd66_64_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd66_64_symsG cz (hk 0 cz)
def Sd66_64_oriC (zs : List Nat) : List Nat := capply dom_d66_64 Sd66_64_goalM (csel (ckeys Sd66_64_xsG Sd66_64_goalM zs) Sd66_64_netG) zs
def Sd66_64_ori (zs : List Nat) : List Nat := Sd66_64_oriP (Sd66_64_oriC zs)
theorem Sd66_64_ori_ok {u ys} (h : RunD dom_d66_64 Sd66_64_goalM u ys) : RunD dom_d66_64 Sd66_64_goalM u (Sd66_64_ori ys) :=
  pickMin_runD 0 (Sd66_64_oriC ys) (capply_runD (csel (ckeys Sd66_64_xsG Sd66_64_goalM ys) Sd66_64_netG) ys h) Sd66_64_symsG (Sd66_64_oriC ys) (hk 0 (Sd66_64_oriC ys)) Sd66_64_symsG_ok (capply_runD (csel (ckeys Sd66_64_xsG Sd66_64_goalM ys) Sd66_64_netG) ys h)
def Sd66_64_Z (s : Nat) := bar dom_d66_64 Sd66_64_goalM Sd66_64_pairsG Sd66_64_r1sG Sd66_64_r2sG Sd66_64_mpG Sd66_64_SD Sd66_64_SS Sd66_64_NN Sd66_64_htAt Sd66_64_idxH Sd66_64_ori 0 Sd66_64_pool6G Sd66_64_cutHitH s
theorem Sd66_64_z0 : ∀ i, 0 ≤ i → i < 0 → Sd66_64_Z 0 i = true := by omega
theorem Sd66_64_z1 : ∀ i, 0 ≤ i → i < 0 → Sd66_64_Z 1 i = true := by omega
theorem Sd66_64_z2 : ∀ i, 0 ≤ i → i < 0 → Sd66_64_Z 2 i = true := by omega
theorem Sd66_64_z3 : ∀ i, 0 ≤ i → i < 0 → Sd66_64_Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd66_64_z4 : ∀ i, 0 ≤ i → i < 3 → Sd66_64_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd66_64_Z 4) 3 0 = true)
theorem Sd66_64_z5_0 : span (Sd66_64_Z 5) 4 0 = true := by decide +kernel
theorem Sd66_64_z5_1 : span (Sd66_64_Z 5) 2 4 = true := by decide +kernel
theorem Sd66_64_z5 : ∀ i, 0 ≤ i → i < 6 → Sd66_64_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd66_64_z5_0 i (by omega) (by omega) else span_ok Sd66_64_z5_1 i (by omega) (by omega))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd66_64_z6 : ∀ i, 0 ≤ i → i < 1 → Sd66_64_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd66_64_Z 6) 1 0 = true)
theorem Sd66_64_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd66_64_NN s, Sd66_64_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd66_64_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd66_64_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd66_64_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd66_64_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd66_64_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd66_64_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd66_64_z6 i (Nat.zero_le i) hi
def Sd66_64_RootG (s : Nat) : Bool :=
  scr dom_d66_64 Sd66_64_goalM s Sd66_64_pool6G Sd66_64_xsM || Sd66_64_cutHit s (Sd66_64_ori Sd66_64_xsM) || found Sd66_64_SS Sd66_64_NN Sd66_64_idx s (Sd66_64_ori Sd66_64_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd66_64_rootChecked : span Sd66_64_RootG 3 4 = true := by decide +kernel
theorem Sd66_64_proper_failG : ∀ zs ∈ Sd66_64_xsM.sublists, zs ≠ Sd66_64_xsM → unorientedCov Sd66_64_pairsG zs = false := by decide +kernel
theorem Sd66_64_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d66_64 Sd66_64_goalM s Sd66_64_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd66_64_rootChecked s hmin (by omega)
  unfold Sd66_64_RootG at hr
  rw [scr_no Sd66_64_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd66_64_cutHit_sound hcut (Sd66_64_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd66_64_SD_eq (by decide +kernel) Sd66_64_ori_ok Sd66_64_cutHitH_sound Sd66_64_checked s hs _ hf.1 (Run.perm hf.2 (Sd66_64_ori_ok h))
theorem Sd66_64_noCircuit : Lower dom_d66_64 roots_d66_64 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd66_64_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd66_64_proper_failG Sd66_64_noRunFull
theorem low_d66_64 : Lower dom_d66_64 roots_d66_64 goalT 7 := Sd66_64_noCircuit

def dom_d2_0 : Nat := (3689348814741910323 * 18446744073709551616 + 3689348814741910323)
set_option maxRecDepth 100000 in
def roots_d2_0 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d2_0 : Lower dom_d2_0 roots_d2_0 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((3689348814741910323 * 18446744073709551616 + 0), 25, 89)] (by decide +kernel) (by decide +kernel) low_d66_64

def dom_d7_4 : Nat := (1157442765409226768 * 18446744073709551616 + 1157442765409226768)
set_option maxRecDepth 100000 in
def roots_d7_4 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_4 : Lower dom_d7_4 roots_d7_4 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1157442765409226768 * 18446744073709551616 + 0), 52, 116)] (by decide +kernel) (by decide +kernel) low_d71_68

def dom_d3_0 : Nat := (1229782938247303441 * 18446744073709551616 + 1229782938247303441)
set_option maxRecDepth 100000 in
def roots_d3_0 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d3_0 : Lower dom_d3_0 roots_d3_0 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1157442765409226768 * 18446744073709551616 + 1157442765409226768), 24, 28)] (by decide +kernel) (by decide +kernel) low_d7_4

def dom_d1_0 : Nat := (6148914691236517205 * 18446744073709551616 + 6148914691236517205)
set_option maxRecDepth 100000 in
def roots_d1_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d1_0 : Lower dom_d1_0 roots_d1_0 goalT 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4919131752989213764 * 18446744073709551616 + 4919131752989213764), 80, 82)] (by decide +kernel) (by decide +kernel) low_d3_0

def dom_d77_64 : Nat := (1407396358717445 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d77_64 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd77_64_pairsG : List (Nat × Nat) := [(66, 82), (66, 98), (80, 82), (80, 112), (96, 98), (96, 112)]
set_option maxRecDepth 100000 in
def Sd77_64_r1sG : List Nat := [66, 66, 80, 80, 96, 96]
set_option maxRecDepth 100000 in
def Sd77_64_r2sG : List Nat := [82, 98, 82, 112, 98, 112]
def Sd77_64_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd77_64_pool6G : List Nat := []
def Sd77_64_xsM : List Nat := roots_d77_64.map (· &&& dom_d77_64)
def Sd77_64_goalM : Nat := goalT &&& dom_d77_64
def Sd77_64_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd77_64_dictT : Nat → List Nat
  | 0 => [(1125917086973956 * 18446744073709551616 + 0), (1407374883880960 * 18446744073709551616 + 0), (1407396358389760 * 18446744073709551616 + 0)]
  | _ => []
def Sd77_64_wireAt (i : Nat) : Nat := (Sd77_64_dictT (i / 64)).getD (i % 64) 0
def Sd77_64_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd77_64_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd77_64_stT : Nat → Nat → List (List Nat)
  | 2 => Sd77_64_stT_L2
  | 3 => Sd77_64_stT_L3
  | _ => fun _ => []
def Sd77_64_SS (s j : Nat) : List Nat := ((Sd77_64_stT s (j / 64)).getD (j % 64) []).map Sd77_64_wireAt
def Sd77_64_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd77_64_SS s j).map (fun w => (w, projBit Sd77_64_r1sG w, projBit Sd77_64_r2sG w))
theorem Sd77_64_SD_eq (s j : Nat) :
    Sd77_64_SD s j = (Sd77_64_SS s j).map (fun w => (w, projBit Sd77_64_r1sG w, projBit Sd77_64_r2sG w)) := rfl
def Sd77_64_htAt (s i : Nat) : Nat := hk 0 (Sd77_64_SS s i)
def Sd77_64_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd77_64_btT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd77_64_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd77_64_btT : Nat → Nat → List Nat
  | 2 => Sd77_64_btT_L2
  | 3 => Sd77_64_btT_L3
  | _ => fun _ => []
def Sd77_64_btAt (s b : Nat) : Nat := (Sd77_64_btT s (b / 64)).getD (b % 64) 0
def Sd77_64_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd77_64_htAt s) (Sd77_64_NN s) h1 4 (Sd77_64_btAt s (h1 % Sd77_64_BM s))
def Sd77_64_idx (s : Nat) (zs : List Nat) : Nat := Sd77_64_idxH s (hk 0 zs)
def Sd77_64_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd77_64_CM : Nat → Nat
  | _ => 1
def Sd77_64_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd77_64_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd77_64_cbAt (s b : Nat) : Nat := (Sd77_64_cbT s (b / 64)).getD (b % 64) 0
def Sd77_64_cpAt (s i : Nat) : Nat := (Sd77_64_cpT s (i / 64)).getD (i % 64) 0
def Sd77_64_cvAt (k : Nat) : Nat :=
  let e := (Sd77_64_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd77_64_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd77_64_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd77_64_cpAt s) (fun k => Sd77_64_checkCutByIdx s ws (Sd77_64_cvAt k)) (h1 / Sd77_64_CM s) 12
    (Sd77_64_cbAt s (h1 % Sd77_64_CM s)) (Sd77_64_cbAt s (h1 % Sd77_64_CM s + 1))
def Sd77_64_cutHit (s : Nat) (ws : List Nat) : Bool := Sd77_64_cutHitH s (hk 0 ws) ws
theorem Sd77_64_cutHitH_sound {u ys} (h : Sd77_64_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d77_64 Sd77_64_goalM u ys := by
  unfold Sd77_64_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd77_64_checkCutByIdx u ys (Sd77_64_cvAt k) = true := hk1
  unfold Sd77_64_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd77_64_cutHit_sound {u ys} (h : Sd77_64_cutHit u ys = true) : ¬ RunD dom_d77_64 Sd77_64_goalM u ys := Sd77_64_cutHitH_sound h
def Sd77_64_symsG : List (List (Nat × Nat)) := []
theorem Sd77_64_symsG_ok : Sd77_64_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d77_64 == dom_d77_64) && (applyMoves ms Sd77_64_goalM == Sd77_64_goalM)) = true := by decide +kernel
def Sd77_64_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (225176545447116 * 18446744073709551616 + 225176545447116), 14), (1, 2, (4294901760 * 18446744073709551616 + 4294901760), 16), (0, 1, (225176545447116 * 18446744073709551616 + 225176545447116), 14)]
set_option maxRecDepth 100000 in
def Sd77_64_xsG : List Nat := [(1125917086973956 * 18446744073709551616 + 0), (1407374883880960 * 18446744073709551616 + 0), (1407396358389760 * 18446744073709551616 + 0)]
def Sd77_64_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd77_64_symsG cz (hk 0 cz)
def Sd77_64_oriC (zs : List Nat) : List Nat := capply dom_d77_64 Sd77_64_goalM (csel (ckeys Sd77_64_xsG Sd77_64_goalM zs) Sd77_64_netG) zs
def Sd77_64_ori (zs : List Nat) : List Nat := Sd77_64_oriP (Sd77_64_oriC zs)
theorem Sd77_64_ori_ok {u ys} (h : RunD dom_d77_64 Sd77_64_goalM u ys) : RunD dom_d77_64 Sd77_64_goalM u (Sd77_64_ori ys) :=
  pickMin_runD 0 (Sd77_64_oriC ys) (capply_runD (csel (ckeys Sd77_64_xsG Sd77_64_goalM ys) Sd77_64_netG) ys h) Sd77_64_symsG (Sd77_64_oriC ys) (hk 0 (Sd77_64_oriC ys)) Sd77_64_symsG_ok (capply_runD (csel (ckeys Sd77_64_xsG Sd77_64_goalM ys) Sd77_64_netG) ys h)
def Sd77_64_Z (s : Nat) := bar dom_d77_64 Sd77_64_goalM Sd77_64_pairsG Sd77_64_r1sG Sd77_64_r2sG Sd77_64_mpG Sd77_64_SD Sd77_64_SS Sd77_64_NN Sd77_64_htAt Sd77_64_idxH Sd77_64_ori 0 Sd77_64_pool6G Sd77_64_cutHitH s
theorem Sd77_64_z0 : ∀ i, 0 ≤ i → i < 0 → Sd77_64_Z 0 i = true := by omega
theorem Sd77_64_z1 : ∀ i, 0 ≤ i → i < 0 → Sd77_64_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd77_64_z2 : ∀ i, 0 ≤ i → i < 1 → Sd77_64_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd77_64_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd77_64_z3 : ∀ i, 0 ≤ i → i < 1 → Sd77_64_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd77_64_Z 3) 1 0 = true)
theorem Sd77_64_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd77_64_NN s, Sd77_64_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd77_64_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd77_64_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd77_64_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd77_64_z3 i (Nat.zero_le i) hi
def Sd77_64_RootG (s : Nat) : Bool :=
  scr dom_d77_64 Sd77_64_goalM s Sd77_64_pool6G Sd77_64_xsM || Sd77_64_cutHit s (Sd77_64_ori Sd77_64_xsM) || found Sd77_64_SS Sd77_64_NN Sd77_64_idx s (Sd77_64_ori Sd77_64_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd77_64_rootChecked : span Sd77_64_RootG 2 2 = true := by decide +kernel
theorem Sd77_64_proper_failG : ∀ zs ∈ Sd77_64_xsM.sublists, zs ≠ Sd77_64_xsM → unorientedCov Sd77_64_pairsG zs = false := by decide +kernel
theorem Sd77_64_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d77_64 Sd77_64_goalM s Sd77_64_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd77_64_rootChecked s hmin (by omega)
  unfold Sd77_64_RootG at hr
  rw [scr_no Sd77_64_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd77_64_cutHit_sound hcut (Sd77_64_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd77_64_SD_eq (by decide +kernel) Sd77_64_ori_ok Sd77_64_cutHitH_sound Sd77_64_checked s hs _ hf.1 (Run.perm hf.2 (Sd77_64_ori_ok h))
theorem Sd77_64_noCircuit : Lower dom_d77_64 roots_d77_64 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd77_64_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd77_64_proper_failG Sd77_64_noRunFull
theorem low_d77_64 : Lower dom_d77_64 roots_d77_64 goalT 4 := Sd77_64_noCircuit

def dom_d77_72 : Nat := (360293467831665920 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d77_72 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d77_72 : List (Nat × Nat) := [((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), ((868082074056920076 * 18446744073709551616 + 868082074056920076), 2)]
theorem lowT_d77_72 : Lower dom_d71_68 roots_d71_68 (applyMoves isoMv_d77_72 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d71_68
theorem low_d77_72 : Lower dom_d77_72 roots_d77_72 goalT 4 :=
  lower_iso isoMv_d77_72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d77_72

def dom_d76_72 : Nat := (1080880403494997760 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d76_72 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d76_72 : Lower dom_d76_72 roots_d76_72 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((720586935663331840 * 18446744073709551616 + 0), 88, 89)] (by decide +kernel) (by decide +kernel) low_d77_72

def dom_d68_64 : Nat := (1085102592571150095 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d68_64 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd68_64_pairsG : List (Nat × Nat) := [(65, 97), (66, 82), (66, 98), (67, 83), (67, 99), (73, 89), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (80, 82), (80, 112), (81, 83), (81, 89), (81, 113), (88, 89), (88, 90), (88, 120), (96, 97), (96, 98), (96, 112), (104, 105), (104, 106), (104, 120)]
set_option maxRecDepth 100000 in
def Sd68_64_r1sG : List Nat := [65, 66, 66, 67, 67, 73, 73, 74, 74, 75, 75, 80, 80, 81, 81, 81, 88, 88, 88, 96, 96, 96, 104, 104, 104]
set_option maxRecDepth 100000 in
def Sd68_64_r2sG : List Nat := [97, 82, 98, 83, 99, 89, 105, 90, 106, 91, 107, 82, 112, 83, 89, 113, 89, 90, 120, 97, 98, 112, 105, 106, 120]
def Sd68_64_mpG : Nat := 2 ^ 25 - 1
set_option maxRecDepth 100000 in
def Sd68_64_pool6G : List Nat := []
def Sd68_64_xsM : List Nat := roots_d68_64.map (· &&& dom_d68_64)
def Sd68_64_goalM : Nat := goalT &&& dom_d68_64
def Sd68_64_NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 6
  | 6 => 1
  | _ => 0
def Sd68_64_dictT : Nat → List Nat
  | 0 => [(723401728380766730 * 18446744073709551616 + 0), (1080880403494997760 * 18446744073709551616 + 0), (1085099281100835852 * 18446744073709551616 + 0), (1085102592571146240 * 18446744073709551616 + 0), (1085086035472220160 * 18446744073709551616 + 0), (1085102592318504960 * 18446744073709551616 + 0), (868082074056920076 * 18446744073709551616 + 0), (1085086035219578880 * 18446744073709551616 + 0), (1085097073453959690 * 18446744073709551616 + 0), (252645135 * 18446744073709551616 + 0), (16557098929935 * 18446744073709551616 + 0)]
  | _ => []
def Sd68_64_wireAt (i : Nat) : Nat := (Sd68_64_dictT (i / 64)).getD (i % 64) 0
def Sd68_64_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd68_64_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 4, 2, 5], [0, 6, 1, 7, 3], [6, 1, 4, 8, 5]]
  | _ => []
def Sd68_64_stT_L5 : Nat → List (List Nat)
  | 0 => [[9, 0, 6, 1, 4], [9, 0, 6, 1, 4, 5], [0, 6, 1, 7, 4, 5], [10, 0, 6, 1, 5], [0, 6, 1, 4, 5, 3], [10, 0, 6, 1, 4, 5]]
  | _ => []
def Sd68_64_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 6, 1, 4, 5]]
  | _ => []
def Sd68_64_stT : Nat → Nat → List (List Nat)
  | 3 => Sd68_64_stT_L3
  | 4 => Sd68_64_stT_L4
  | 5 => Sd68_64_stT_L5
  | 6 => Sd68_64_stT_L6
  | _ => fun _ => []
def Sd68_64_SS (s j : Nat) : List Nat := ((Sd68_64_stT s (j / 64)).getD (j % 64) []).map Sd68_64_wireAt
def Sd68_64_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd68_64_SS s j).map (fun w => (w, projBit Sd68_64_r1sG w, projBit Sd68_64_r2sG w))
theorem Sd68_64_SD_eq (s j : Nat) :
    Sd68_64_SD s j = (Sd68_64_SS s j).map (fun w => (w, projBit Sd68_64_r1sG w, projBit Sd68_64_r2sG w)) := rfl
def Sd68_64_htAt (s i : Nat) : Nat := hk 0 (Sd68_64_SS s i)
def Sd68_64_BM : Nat → Nat
  | 3 => 2
  | 4 => 5
  | 5 => 10
  | 6 => 2
  | _ => 1
def Sd68_64_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd68_64_btT_L4 : Nat → List Nat
  | 0 => [0, 1, 2, 2, 2]
  | _ => []
def Sd68_64_btT_L5 : Nat → List Nat
  | 0 => [0, 2, 3, 5, 5, 5, 5, 5, 5, 6]
  | _ => []
def Sd68_64_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd68_64_btT : Nat → Nat → List Nat
  | 3 => Sd68_64_btT_L3
  | 4 => Sd68_64_btT_L4
  | 5 => Sd68_64_btT_L5
  | 6 => Sd68_64_btT_L6
  | _ => fun _ => []
def Sd68_64_btAt (s b : Nat) : Nat := (Sd68_64_btT s (b / 64)).getD (b % 64) 0
def Sd68_64_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd68_64_htAt s) (Sd68_64_NN s) h1 4 (Sd68_64_btAt s (h1 % Sd68_64_BM s))
def Sd68_64_idx (s : Nat) (zs : List Nat) : Nat := Sd68_64_idxH s (hk 0 zs)
def Sd68_64_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (1, 0), (2, 0)]
  | _ => []
def Sd68_64_CM : Nat → Nat
  | 4 => 4
  | 5 => 16
  | _ => 1
def Sd68_64_cpT_L4 : Nat → List Nat
  | 0 => [42066979323904, 47178057580546, 9592471945216, 33752683642881, 37181689823233, 43428676042754, 54279219249153]
  | _ => []
def Sd68_64_cpT_L5 : Nat → List Nat
  | 0 => [6213068521472, 10516744830976, 12873163079680, 351291113473, 3918023163905, 5378610233345, 2634855153664, 15084810600450, 422119931905, 2472344682497, 16911572795393, 305304829953, 1948745334785, 14575639330816, 16436903804929, 16898537553920, 12783791767553, 10011505197057, 3511101161472, 6596247027712, 13691571470337, 14467625975809, 2400742080513, 13665476345857, 2607000649728, 6232373919745, 9131343020032, 11443582664704, 16082520113152, 16029981802496]
  | _ => []
def Sd68_64_cpT : Nat → Nat → List Nat
  | 4 => Sd68_64_cpT_L4
  | 5 => Sd68_64_cpT_L5
  | _ => fun _ => []
def Sd68_64_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 2, 5, 7]
  | _ => []
def Sd68_64_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 3, 3, 4, 6, 7, 8, 11, 16, 17, 18, 19, 22, 24, 29, 30]
  | _ => []
def Sd68_64_cbT : Nat → Nat → List Nat
  | 4 => Sd68_64_cbT_L4
  | 5 => Sd68_64_cbT_L5
  | _ => fun _ => []
def Sd68_64_cbAt (s b : Nat) : Nat := (Sd68_64_cbT s (b / 64)).getD (b % 64) 0
def Sd68_64_cpAt (s i : Nat) : Nat := (Sd68_64_cpT s (i / 64)).getD (i % 64) 0
def Sd68_64_cvAt (k : Nat) : Nat :=
  let e := (Sd68_64_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd68_64_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d70_64 roots_d70_64 5 s ws hint
  | 1 => checkCutEntry dom_d77_64 roots_d77_64 4 s ws hint
  | 2 => checkCutEntry dom_d76_72 roots_d76_72 5 s ws hint
  | _ => false
def Sd68_64_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd68_64_cpAt s) (fun k => Sd68_64_checkCutByIdx s ws (Sd68_64_cvAt k)) (h1 / Sd68_64_CM s) 12
    (Sd68_64_cbAt s (h1 % Sd68_64_CM s)) (Sd68_64_cbAt s (h1 % Sd68_64_CM s + 1))
def Sd68_64_cutHit (s : Nat) (ws : List Nat) : Bool := Sd68_64_cutHitH s (hk 0 ws) ws
theorem Sd68_64_cutHitH_sound {u ys} (h : Sd68_64_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d68_64 Sd68_64_goalM u ys := by
  unfold Sd68_64_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd68_64_checkCutByIdx u ys (Sd68_64_cvAt k) = true := hk1
  unfold Sd68_64_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d70_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d77_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d76_72 _ hc
  · contradiction
theorem Sd68_64_cutHit_sound {u ys} (h : Sd68_64_cutHit u ys = true) : ¬ RunD dom_d68_64 Sd68_64_goalM u ys := Sd68_64_cutHitH_sound h
def Sd68_64_symsG : List (List (Nat × Nat)) := []
theorem Sd68_64_symsG_ok : Sd68_64_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d68_64 == dom_d68_64) && (applyMoves ms Sd68_64_goalM == Sd68_64_goalM)) = true := by decide +kernel
def Sd68_64_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd68_64_xsG : List Nat := []
def Sd68_64_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd68_64_symsG cz (hk 0 cz)
def Sd68_64_oriC (zs : List Nat) : List Nat := capply dom_d68_64 Sd68_64_goalM (csel (ckeys Sd68_64_xsG Sd68_64_goalM zs) Sd68_64_netG) zs
def Sd68_64_ori (zs : List Nat) : List Nat := Sd68_64_oriP (Sd68_64_oriC zs)
theorem Sd68_64_ori_ok {u ys} (h : RunD dom_d68_64 Sd68_64_goalM u ys) : RunD dom_d68_64 Sd68_64_goalM u (Sd68_64_ori ys) :=
  pickMin_runD 0 (Sd68_64_oriC ys) (capply_runD (csel (ckeys Sd68_64_xsG Sd68_64_goalM ys) Sd68_64_netG) ys h) Sd68_64_symsG (Sd68_64_oriC ys) (hk 0 (Sd68_64_oriC ys)) Sd68_64_symsG_ok (capply_runD (csel (ckeys Sd68_64_xsG Sd68_64_goalM ys) Sd68_64_netG) ys h)
def Sd68_64_Z (s : Nat) := bar dom_d68_64 Sd68_64_goalM Sd68_64_pairsG Sd68_64_r1sG Sd68_64_r2sG Sd68_64_mpG Sd68_64_SD Sd68_64_SS Sd68_64_NN Sd68_64_htAt Sd68_64_idxH Sd68_64_ori 0 Sd68_64_pool6G Sd68_64_cutHitH s
theorem Sd68_64_z0 : ∀ i, 0 ≤ i → i < 0 → Sd68_64_Z 0 i = true := by omega
theorem Sd68_64_z1 : ∀ i, 0 ≤ i → i < 0 → Sd68_64_Z 1 i = true := by omega
theorem Sd68_64_z2 : ∀ i, 0 ≤ i → i < 0 → Sd68_64_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd68_64_z3 : ∀ i, 0 ≤ i → i < 1 → Sd68_64_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd68_64_Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd68_64_z4 : ∀ i, 0 ≤ i → i < 3 → Sd68_64_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd68_64_Z 4) 3 0 = true)
theorem Sd68_64_z5_0 : span (Sd68_64_Z 5) 4 0 = true := by decide +kernel
theorem Sd68_64_z5_1 : span (Sd68_64_Z 5) 2 4 = true := by decide +kernel
theorem Sd68_64_z5 : ∀ i, 0 ≤ i → i < 6 → Sd68_64_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd68_64_z5_0 i (by omega) (by omega) else span_ok Sd68_64_z5_1 i (by omega) (by omega))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd68_64_z6 : ∀ i, 0 ≤ i → i < 1 → Sd68_64_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd68_64_Z 6) 1 0 = true)
theorem Sd68_64_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd68_64_NN s, Sd68_64_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd68_64_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd68_64_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd68_64_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd68_64_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd68_64_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd68_64_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd68_64_z6 i (Nat.zero_le i) hi
def Sd68_64_RootG (s : Nat) : Bool :=
  scr dom_d68_64 Sd68_64_goalM s Sd68_64_pool6G Sd68_64_xsM || Sd68_64_cutHit s (Sd68_64_ori Sd68_64_xsM) || found Sd68_64_SS Sd68_64_NN Sd68_64_idx s (Sd68_64_ori Sd68_64_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd68_64_rootChecked : span Sd68_64_RootG 3 4 = true := by decide +kernel
theorem Sd68_64_proper_failG : ∀ zs ∈ Sd68_64_xsM.sublists, zs ≠ Sd68_64_xsM → unorientedCov Sd68_64_pairsG zs = false := by decide +kernel
theorem Sd68_64_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d68_64 Sd68_64_goalM s Sd68_64_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd68_64_rootChecked s hmin (by omega)
  unfold Sd68_64_RootG at hr
  rw [scr_no Sd68_64_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd68_64_cutHit_sound hcut (Sd68_64_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd68_64_SD_eq (by decide +kernel) Sd68_64_ori_ok Sd68_64_cutHitH_sound Sd68_64_checked s hs _ hf.1 (Run.perm hf.2 (Sd68_64_ori_ok h))
theorem Sd68_64_noCircuit : Lower dom_d68_64 roots_d68_64 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd68_64_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd68_64_proper_failG Sd68_64_noRunFull
theorem low_d68_64 : Lower dom_d68_64 roots_d68_64 goalT 7 := Sd68_64_noCircuit

def dom_d4_0 : Nat := (1085102592571150095 * 18446744073709551616 + 1085102592571150095)
set_option maxRecDepth 100000 in
def roots_d4_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d4_0 : Lower dom_d4_0 roots_d4_0 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1085102592571150095 * 18446744073709551616 + 0), 18, 82)] (by decide +kernel) (by decide +kernel) low_d68_64

def dom_d11_8 : Nat := (1224997790627664128 * 18446744073709551616 + 1224997790627664128)
set_option maxRecDepth 100000 in
def roots_d11_8 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d11_8 : Lower dom_d11_8 roots_d11_8 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1224997790627664128 * 18446744073709551616 + 0), 56, 120)] (by decide +kernel) (by decide +kernel) low_d75_72

def dom_d9_8 : Nat := (6124988953138320640 * 18446744073709551616 + 6124988953138320640)
set_option maxRecDepth 100000 in
def roots_d9_8 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d9_8 : Lower dom_d9_8 roots_d9_8 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4899991162510656512 * 18446744073709551616 + 4899991162510656512), 88, 90)] (by decide +kernel) (by decide +kernel) low_d11_8

def dom_d8_8 : Nat := (18374966859414961920 * 18446744073709551616 + 18374966859414961920)
set_option maxRecDepth 100000 in
def roots_d8_8 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d8_8 : Lower dom_d8_8 roots_d8_8 goalT 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((12249977906276641280 * 18446744073709551616 + 12249977906276641280), 88, 89)] (by decide +kernel) (by decide +kernel) low_d9_8

def dom_d64_64 : Nat := (18446744073709551615 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d64_64 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d64_64 : Lower dom_d64_64 roots_d64_64 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((14757395258967641292 * 18446744073709551616 + 0), 80, 82)] (by decide +kernel) (by decide +kernel) low_d66_64

def dom_d13_0 : Nat := (1407396358717445 * 18446744073709551616 + 1407396358717445)
set_option maxRecDepth 100000 in
def roots_d13_0 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d13_0 : Lower dom_d13_0 roots_d13_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1407396358717445 * 18446744073709551616 + 0), 18, 82)] (by decide +kernel) (by decide +kernel) low_d77_64

def dom_d12_0 : Nat := (4222189076152335 * 18446744073709551616 + 4222189076152335)
set_option maxRecDepth 100000 in
def roots_d12_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d12_0 : Lower dom_d12_0 roots_d12_0 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2814792717434890 * 18446744073709551616 + 2814792717434890), 96, 97)] (by decide +kernel) (by decide +kernel) low_d13_0

def dom_d19_17 : Nat := (2459528347070365696 * 18446744073709551616 + 2459528347070365696)
set_option maxRecDepth 100000 in
def roots_d19_17 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd19_17_pairsG : List (Nat × Nat) := [(21, 29), (25, 29), (25, 89), (49, 113), (53, 61), (53, 117), (57, 61), (57, 121), (81, 89), (81, 113), (85, 93), (85, 117)]
set_option maxRecDepth 100000 in
def Sd19_17_r1sG : List Nat := [21, 25, 25, 49, 53, 53, 57, 57, 81, 81, 85, 85]
set_option maxRecDepth 100000 in
def Sd19_17_r2sG : List Nat := [29, 29, 89, 113, 61, 117, 61, 121, 89, 113, 93, 117]
def Sd19_17_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd19_17_pool6G : List Nat := []
def Sd19_17_xsM : List Nat := roots_d19_17.map (· &&& dom_d19_17)
def Sd19_17_goalM : Nat := goalT &&& dom_d19_17
def Sd19_17_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd19_17_dictT : Nat → List Nat
  | 0 => [(2314850209007403008 * 18446744073709551616 + 2314850209007403008), (2449958197859975168 * 18446744073709551616 + 2449958197859975168), (2459528346497712128 * 18446744073709551616 + 2459528346497712128), (2459528347070365696 * 18446744073709551616 + 0)]
  | _ => []
def Sd19_17_wireAt (i : Nat) : Nat := (Sd19_17_dictT (i / 64)).getD (i % 64) 0
def Sd19_17_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd19_17_stT : Nat → Nat → List (List Nat)
  | 3 => Sd19_17_stT_L3
  | _ => fun _ => []
def Sd19_17_SS (s j : Nat) : List Nat := ((Sd19_17_stT s (j / 64)).getD (j % 64) []).map Sd19_17_wireAt
def Sd19_17_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd19_17_SS s j).map (fun w => (w, projBit Sd19_17_r1sG w, projBit Sd19_17_r2sG w))
theorem Sd19_17_SD_eq (s j : Nat) :
    Sd19_17_SD s j = (Sd19_17_SS s j).map (fun w => (w, projBit Sd19_17_r1sG w, projBit Sd19_17_r2sG w)) := rfl
def Sd19_17_htAt (s i : Nat) : Nat := hk 0 (Sd19_17_SS s i)
def Sd19_17_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd19_17_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd19_17_btT : Nat → Nat → List Nat
  | 3 => Sd19_17_btT_L3
  | _ => fun _ => []
def Sd19_17_btAt (s b : Nat) : Nat := (Sd19_17_btT s (b / 64)).getD (b % 64) 0
def Sd19_17_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd19_17_htAt s) (Sd19_17_NN s) h1 4 (Sd19_17_btAt s (h1 % Sd19_17_BM s))
def Sd19_17_idx (s : Nat) (zs : List Nat) : Nat := Sd19_17_idxH s (hk 0 zs)
def Sd19_17_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd19_17_CM : Nat → Nat
  | _ => 1
def Sd19_17_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd19_17_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd19_17_cbAt (s b : Nat) : Nat := (Sd19_17_cbT s (b / 64)).getD (b % 64) 0
def Sd19_17_cpAt (s i : Nat) : Nat := (Sd19_17_cpT s (i / 64)).getD (i % 64) 0
def Sd19_17_cvAt (k : Nat) : Nat :=
  let e := (Sd19_17_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd19_17_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd19_17_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd19_17_cpAt s) (fun k => Sd19_17_checkCutByIdx s ws (Sd19_17_cvAt k)) (h1 / Sd19_17_CM s) 12
    (Sd19_17_cbAt s (h1 % Sd19_17_CM s)) (Sd19_17_cbAt s (h1 % Sd19_17_CM s + 1))
def Sd19_17_cutHit (s : Nat) (ws : List Nat) : Bool := Sd19_17_cutHitH s (hk 0 ws) ws
theorem Sd19_17_cutHitH_sound {u ys} (h : Sd19_17_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d19_17 Sd19_17_goalM u ys := by
  unfold Sd19_17_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd19_17_checkCutByIdx u ys (Sd19_17_cvAt k) = true := hk1
  unfold Sd19_17_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd19_17_cutHit_sound {u ys} (h : Sd19_17_cutHit u ys = true) : ¬ RunD dom_d19_17 Sd19_17_goalM u ys := Sd19_17_cutHitH_sound h
def Sd19_17_symsG : List (List (Nat × Nat)) := [[((4042322160 * 18446744073709551616 + 4042322160), 28), (18374966859414961920, 56)]]
theorem Sd19_17_symsG_ok : Sd19_17_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d19_17 == dom_d19_17) && (applyMoves ms Sd19_17_goalM == Sd19_17_goalM)) = true := by decide +kernel
def Sd19_17_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd19_17_xsG : List Nat := []
def Sd19_17_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd19_17_symsG cz (hk 0 cz)
def Sd19_17_oriC (zs : List Nat) : List Nat := capply dom_d19_17 Sd19_17_goalM (csel (ckeys Sd19_17_xsG Sd19_17_goalM zs) Sd19_17_netG) zs
def Sd19_17_ori (zs : List Nat) : List Nat := Sd19_17_oriP (Sd19_17_oriC zs)
theorem Sd19_17_ori_ok {u ys} (h : RunD dom_d19_17 Sd19_17_goalM u ys) : RunD dom_d19_17 Sd19_17_goalM u (Sd19_17_ori ys) :=
  pickMin_runD 0 (Sd19_17_oriC ys) (capply_runD (csel (ckeys Sd19_17_xsG Sd19_17_goalM ys) Sd19_17_netG) ys h) Sd19_17_symsG (Sd19_17_oriC ys) (hk 0 (Sd19_17_oriC ys)) Sd19_17_symsG_ok (capply_runD (csel (ckeys Sd19_17_xsG Sd19_17_goalM ys) Sd19_17_netG) ys h)
def Sd19_17_Z (s : Nat) := bar dom_d19_17 Sd19_17_goalM Sd19_17_pairsG Sd19_17_r1sG Sd19_17_r2sG Sd19_17_mpG Sd19_17_SD Sd19_17_SS Sd19_17_NN Sd19_17_htAt Sd19_17_idxH Sd19_17_ori 0 Sd19_17_pool6G Sd19_17_cutHitH s
theorem Sd19_17_z0 : ∀ i, 0 ≤ i → i < 0 → Sd19_17_Z 0 i = true := by omega
theorem Sd19_17_z1 : ∀ i, 0 ≤ i → i < 0 → Sd19_17_Z 1 i = true := by omega
theorem Sd19_17_z2 : ∀ i, 0 ≤ i → i < 0 → Sd19_17_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd19_17_z3 : ∀ i, 0 ≤ i → i < 1 → Sd19_17_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd19_17_Z 3) 1 0 = true)
theorem Sd19_17_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd19_17_NN s, Sd19_17_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd19_17_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd19_17_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd19_17_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd19_17_z3 i (Nat.zero_le i) hi
def Sd19_17_RootG (s : Nat) : Bool :=
  scr dom_d19_17 Sd19_17_goalM s Sd19_17_pool6G Sd19_17_xsM || Sd19_17_cutHit s (Sd19_17_ori Sd19_17_xsM) || found Sd19_17_SS Sd19_17_NN Sd19_17_idx s (Sd19_17_ori Sd19_17_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd19_17_rootChecked : span Sd19_17_RootG 1 3 = true := by decide +kernel
theorem Sd19_17_proper_failG : ∀ zs ∈ Sd19_17_xsM.sublists, zs ≠ Sd19_17_xsM → unorientedCov Sd19_17_pairsG zs = false := by decide +kernel
theorem Sd19_17_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d19_17 Sd19_17_goalM s Sd19_17_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd19_17_rootChecked s hmin (by omega)
  unfold Sd19_17_RootG at hr
  rw [scr_no Sd19_17_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd19_17_cutHit_sound hcut (Sd19_17_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd19_17_SD_eq (by decide +kernel) Sd19_17_ori_ok Sd19_17_cutHitH_sound Sd19_17_checked s hs _ hf.1 (Run.perm hf.2 (Sd19_17_ori_ok h))
theorem Sd19_17_noCircuit : Lower dom_d19_17 roots_d19_17 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd19_17_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd19_17_proper_failG Sd19_17_noRunFull
theorem low_d19_17 : Lower dom_d19_17 roots_d19_17 goalT 4 := Sd19_17_noCircuit

def dom_d17_17 : Nat := (12297641735351828480 * 18446744073709551616 + 12297641735351828480)
set_option maxRecDepth 100000 in
def roots_d17_17 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d17_17 : Lower dom_d17_17 roots_d17_17 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9838113388281462784 * 18446744073709551616 + 9838113388281462784), 81, 83)] (by decide +kernel) (by decide +kernel) low_d19_17

def dom_d49_17 : Nat := (2863267840 * 18446744073709551616 + 2863267840)
set_option maxRecDepth 100000 in
def roots_d49_17 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def isoMv_d49_17 : List (Nat × Nat) := [((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((3435973836 * 18446744073709551616 + 3435973836), 30), (18374966859414961920, 56)]
theorem lowT_d49_17 : Lower dom_d19_17 roots_d19_17 (applyMoves isoMv_d49_17 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d19_17
theorem low_d49_17 : Lower dom_d49_17 roots_d49_17 goalT 4 :=
  lower_iso isoMv_d49_17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d49_17

def dom_d33_1 : Nat := (2863311530 * 18446744073709551616 + 2863311530)
set_option maxRecDepth 100000 in
def roots_d33_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d33_1 : Lower dom_d33_1 roots_d33_1 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2863267840 * 18446744073709551616 + 2863267840), 13, 29)] (by decide +kernel) (by decide +kernel) low_d49_17

def dom_d32_0 : Nat := (4294967295 * 18446744073709551616 + 4294967295)
set_option maxRecDepth 100000 in
def roots_d32_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d32_0 : Lower dom_d32_0 roots_d32_0 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2863311530 * 18446744073709551616 + 2863311530), 88, 89)] (by decide +kernel) (by decide +kernel) low_d33_1

def dom_d48_16 : Nat := (4294901760 * 18446744073709551616 + 4294901760)
set_option maxRecDepth 100000 in
def roots_d48_16 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

theorem low_d48_16 : Lower dom_d48_16 roots_d48_16 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2863267840 * 18446744073709551616 + 2863267840), 88, 89)] (by decide +kernel) (by decide +kernel) low_d49_17

def dom_d95_80 : Nat := (281474976776192 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d95_80 : List Nat := [xs256.getD 5 0]

theorem low_d95_80 : Lower dom_d95_80 roots_d95_80 goalT 0 := fun _ _ _ _ => Nat.zero_le _

def dom_d83_80 : Nat := (1229764173535182848 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d83_80 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

theorem low_d83_80 : Lower dom_d83_80 roots_d83_80 goalT 2 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1157425104503701504 * 18446744073709551616 + 0), 88, 92), ((1224979098929987584 * 18446744073709551616 + 0), 84, 92)] (by decide +kernel) (by decide +kernel) low_d95_80

def dom_d81_80 : Nat := (6148820867675914240 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d81_80 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

theorem low_d81_80 : Lower dom_d81_80 roots_d81_80 goalT 3 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4919056694140731392 * 18446744073709551616 + 0), 80, 82)] (by decide +kernel) (by decide +kernel) low_d83_80

def dom_d80_80 : Nat := (18446462603027742720 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d80_80 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

theorem low_d80_80 : Lower dom_d80_80 roots_d80_80 goalT 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((12297641735351828480 * 18446744073709551616 + 0), 88, 89)] (by decide +kernel) (by decide +kernel) low_d81_80

def dom_d111_96 : Nat := (281479271677952 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d111_96 : List Nat := [xs256.getD 4 0]

theorem low_d111_96 : Lower dom_d111_96 roots_d111_96 goalT 0 := fun _ _ _ _ => Nat.zero_le _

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
    [((4919131751843889152 * 18446744073709551616 + 0), 96, 98)] (by decide +kernel) (by decide +kernel) low_d99_96

def dom_d96_96 : Nat := (18446744069414584320 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d96_96 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

theorem low_d96_96 : Lower dom_d96_96 roots_d96_96 goalT 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((12297829379609722880 * 18446744073709551616 + 0), 96, 97)] (by decide +kernel) (by decide +kernel) low_d97_96

def dom_127 : Nat := (18446744073709551615 * 18446744073709551616 + 18446744073709551615)
set_option maxRecDepth 100000 in
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def S127_pairsG : List (Nat × Nat) := [(12, 28), (12, 44), (13, 29), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (18, 82), (19, 83), (20, 28), (21, 29), (22, 30), (22, 86), (23, 31), (23, 87), (24, 28), (25, 29), (25, 89), (26, 30), (26, 90), (27, 31), (27, 91), (33, 97), (34, 98), (35, 99), (36, 44), (37, 45), (38, 46), (39, 47), (40, 44), (41, 45), (42, 46), (43, 47), (52, 60), (53, 61), (56, 60), (57, 61), (65, 97), (66, 82), (66, 98), (67, 83), (67, 99), (69, 101), (70, 86), (70, 102), (71, 87), (71, 103), (73, 89), (74, 90), (80, 82), (81, 83), (84, 86), (85, 87), (88, 89), (88, 90), (96, 97), (96, 98), (100, 101), (100, 102), (104, 105), (104, 106)]
set_option maxRecDepth 100000 in
def S127_r1sG : List Nat := [12, 12, 13, 13, 14, 14, 15, 15, 18, 19, 20, 21, 22, 22, 23, 23, 24, 25, 25, 26, 26, 27, 27, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 52, 53, 56, 57, 65, 66, 66, 67, 67, 69, 70, 70, 71, 71, 73, 74, 80, 81, 84, 85, 88, 88, 96, 96, 100, 100, 104, 104]
set_option maxRecDepth 100000 in
def S127_r2sG : List Nat := [28, 44, 29, 45, 30, 46, 31, 47, 82, 83, 28, 29, 30, 86, 31, 87, 28, 29, 89, 30, 90, 31, 91, 97, 98, 99, 44, 45, 46, 47, 44, 45, 46, 47, 60, 61, 60, 61, 97, 82, 98, 83, 99, 101, 86, 102, 87, 103, 89, 90, 82, 83, 86, 87, 89, 90, 97, 98, 101, 102, 105, 106]
def S127_mpG : Nat := 2 ^ 62 - 1
set_option maxRecDepth 100000 in
def S127_pool6G : List Nat := [62020054637168, 46524519446354, 97080897073274, 78430789391205, 16726036407615, 65113456012408, 29782982815804, 71808986131817, 25637539556449, 88408940096628]
def S127_xsM : List Nat := roots_127.map (· &&& dom_127)
def S127_goalM : Nat := goalT &&& dom_127
def S127_NN : Nat → Nat
  | 5 => 1
  | 6 => 8
  | 7 => 26
  | 8 => 13
  | 9 => 1
  | _ => 0
def S127_dictT : Nat → List Nat
  | 0 => [(65535 * 18446744073709551616 + 18446744073709551615), (12297829382473034410 * 18446744073709551616 + 12297829382473034410), (14757395258967641292 * 18446744073709551616 + 14757395258967641292), (17361641481138401520 * 18446744073709551616 + 17361641481138401520), (18374966859414896640 * 18446744073709551616 + 18374966859414896640), (12297829382472990720 * 18446744073709551616 + 0), (18374966859414961920 * 18446744073709551616 + 18374966859414961920), (18446744073709486080 * 18446744073709551616 + 0), (18446744073709486080 * 18446744073709551616 + 18446744073709486080), (18446687778714209484 * 18446744073709551616 + 18446687778714209484), (18446744073709551615 * 18446744073709551616 + 0), (65535 * 18446744073709551616 + 65535), (71777214294589695 * 18446744073709551616 + 71777214294589695), (18446462603027742720 * 18446744073709551616 + 18446462603027742720), (18446744069414584320 * 18446744073709551616 + 18446744069414584320), (4294967295 * 18446744073709551616 + 4294967295), (281470681808895 * 18446744073709551616 + 281470681808895), (4294901760 * 18446744073709551616 + 4294901760), (6148914691236517205 * 18446744073709551616 + 6148914691236517205), (12297829382472990720 * 18446744073709551616 + 12297829382472990720), (18446744069414649855 * 18446744073709551616 + 18446744069414649855), (18446650248717314730 * 18446744073709551616 + 18446650248717314730), (18446462598732840960 * 18446744073709551616 + 18446462598732840960), (18446744072277895850 * 18446744073709551616 + 18446744072277895850), (18446650250148948650 * 18446744073709551616 + 18446650250148948650)]
  | _ => []
def S127_wireAt (i : Nat) : Nat := (S127_dictT (i / 64)).getD (i % 64) 0
def S127_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4]]
  | _ => []
def S127_stT_L6 : Nat → List (List Nat)
  | 0 => [[5, 2, 3, 6, 7, 8], [0, 1, 2, 3, 6, 8], [1, 3, 6, 9, 8, 10], [11, 12, 1, 2, 3, 10], [12, 1, 2, 3, 7, 8], [5, 2, 3, 6, 13, 14, 7], [1, 2, 3, 4, 14, 7], [1, 2, 3, 4, 7]]
  | _ => []
def S127_stT_L7 : Nat → List (List Nat)
  | 0 => [[15, 16, 1, 2, 3, 6, 10], [15, 12, 1, 2, 3, 13, 10], [1, 2, 3, 6, 14, 7, 8], [17, 15, 1, 2, 3, 6, 10], [15, 1, 2, 3, 6, 8, 10], [12, 1, 2, 3, 13, 8, 10], [18, 2, 3, 6, 14, 8, 10], [17, 1, 2, 3, 6, 14, 10], [19, 2, 3, 6, 8, 10], [12, 1, 2, 3, 14, 8, 10], [1, 2, 3, 6, 14, 20, 10], [19, 2, 3, 6, 14, 8, 10], [1, 3, 6, 13, 9, 14, 10], [18, 2, 3, 6, 8, 10], [16, 18, 2, 3, 6, 14, 10], [2, 3, 6, 13, 21, 14, 10], [1, 2, 3, 4, 8, 10], [1, 2, 3, 6, 22, 8, 10], [11, 1, 2, 3, 6, 10], [12, 1, 2, 3, 8, 10], [16, 12, 1, 2, 3, 14, 10], [1, 2, 3, 6, 7, 8], [15, 18, 2, 3, 6, 13, 10], [1, 2, 3, 4, 14, 8, 10], [1, 2, 3, 6, 13, 14, 7], [11, 1, 2, 3, 6, 14, 10]]
  | _ => []
def S127_stT_L8 : Nat → List (List Nat)
  | 0 => [[1, 2, 3, 6, 13, 14, 23, 10], [1, 2, 3, 6, 14, 8, 10], [1, 2, 3, 6, 13, 24, 14, 10], [15, 1, 2, 3, 6, 13, 10], [15, 1, 2, 3, 6, 13, 14, 10], [1, 2, 3, 6, 13, 8, 10], [16, 1, 2, 3, 6, 13, 14, 10], [18, 2, 3, 6, 13, 14, 10], [1, 2, 3, 6, 22, 13, 14, 10], [1, 2, 3, 6, 8, 10], [12, 1, 2, 3, 13, 14, 10], [16, 1, 2, 3, 6, 14, 10], [1, 2, 3, 6, 13, 14, 8, 10]]
  | _ => []
def S127_stT_L9 : Nat → List (List Nat)
  | 0 => [[1, 2, 3, 6, 13, 14, 10]]
  | _ => []
def S127_stT : Nat → Nat → List (List Nat)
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
  | 5 => 2
  | 6 => 13
  | 7 => 40
  | 8 => 20
  | 9 => 2
  | _ => 1
def S127_btT_L5 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def S127_btT_L6 : Nat → List Nat
  | 0 => [0, 0, 1, 4, 4, 4, 5, 5, 5, 5, 6, 8, 8]
  | _ => []
def S127_btT_L7 : Nat → List Nat
  | 0 => [0, 1, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 10, 10, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 13, 17, 19, 19, 22, 22, 22, 22, 24]
  | _ => []
def S127_btT_L8 : Nat → List Nat
  | 0 => [0, 0, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 7, 8, 9, 10, 11, 11, 11, 13]
  | _ => []
def S127_btT_L9 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def S127_btT : Nat → Nat → List Nat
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
  | 0 => [(130292962050, 0), (1479114019584, 0), (1156978885378, 0), (872960525, 0), (1925589291776, 0), (1479114019586, 0), (1443942914, 0), (1495776928514, 0), (1158451717, 0), (1449036940036, 0), (1925589291778, 0), (11, 0), (1380612, 0), (7, 0), (12, 0), (1128276480, 0), (110432772, 0), (1632961028, 0), (110154242, 0), (1128342018, 0), (1443942912, 0), (8462850, 0), (1611993604, 0), (10, 0), (1611715074, 0), (1414857220, 0), (1645269504, 0), (1413489156, 0), (1102081, 0), (1413538308, 0), (1616183812, 0), (906043904, 0), (1662325252, 0), (906043906, 0), (1611715072, 0), (1645269506, 0), (1128276482, 0), (1102083, 0), (1632682498, 0), (1128309248, 0), (110154240, 0), (8, 0), (1615905282, 0), (1129366018, 0), (823558, 0), (0, 0), (1615905280, 0), (1102082, 0), (1174495748, 0), (58794498, 0), (1128309250, 0), (823557, 0), (1178657282, 0), (1102080, 0), (8446466, 0), (4, 0), (73984, 0), (90372, 0), (1315076, 0), (2, 0), (41216, 0), (1097986, 0), (73988, 0), (8452, 0)]
  | 1 => [(790786, 0), (1052928, 0), (57602, 0), (57604, 0), (73986, 0), (1, 0), (1097984, 0), (3, 0), (1052932, 0), (8450, 0), (5, 0), (8448, 0), (41218, 0), (57600, 0), (1052930, 0), (9, 0), (790784, 0), (1376516, 0), (6, 0)]
  | _ => []
def S127_CM : Nat → Nat
  | 4 => 1
  | 5 => 14
  | 6 => 82
  | 7 => 163
  | 8 => 28
  | _ => 1
def S127_cpT_L4 : Nat → List Nat
  | 0 => [116330132602880]
  | _ => []
def S127_cpT_L5 : Nat → List Nat
  | 0 => [4195750772741, 5893816385541, 4583097040897, 118963568641, 2948152492035, 6898870845446, 13267753828354, 5453966737409, 12037238095882, 3262375460868, 9314325626889, 8318900568071, 16548821663755, 12084688191499, 15749487460352, 2007969366016, 2760315895810, 17576013594637, 18589374480398, 18401075462154, 9072323985416, 9761911930890, 19031091314689, 12243296714764, 14419232358406, 9955098886150, 16583260373001]
  | _ => []
def S127_cpT_L6 : Nat → List Nat
  | 0 => [2076043575347, 102019891206, 859490025512, 2352793452578, 2448132734982, 3429721178125, 1211418345492, 1416490778670, 1779367804939, 1339236483117, 2988930367535, 1947410300978, 245527412756, 398139981853, 434054758408, 449249214484, 1127476363300, 3043781509133, 772771676196, 1740514590768, 2226761236527, 1593706610701, 932360421417, 2108626763789, 992442318890, 1227337170987, 2026204299286, 344539987995, 1270983884815, 1614832205851, 2296437735435, 2531858120756, 2800831234063, 2001823137805, 1360103407636, 1144951799846, 790247112742, 885370650642, 2935507386388, 3300261903, 123201519634, 362015424529, 2094319992845, 3224696848408, 934586286098, 2609240145940, 2869992161304, 466566447134, 2441760473110, 3368204369954, 528342188047, 2004347912208, 2502436519949, 1679591342102, 279431020566, 1356309200913, 1385984032774, 1465430048802, 2849877000224, 3413818540045, 170112319502, 2059662393350, 1704957706246, 155980398605]
  | 1 => [623814901766, 703260917794, 2087707869216, 3169060847636, 95271321613, 343699226650, 1435199668230, 2969927745542, 299475206150, 687547547680, 2411440504868, 1873546575898, 143142486035, 1362745950240, 1649271373860, 2866005999659, 296804679703, 1111377444890, 2460656140324, 3191821041676, 600576819232, 2625562673186, 2770194792481, 621609943046, 1949375332378, 1458275221530, 1619519537165, 644883808285, 1322899800108, 1571327705127, 2928508403725, 3254346907659, 258055864333, 999522238480, 1915176026141, 2428915941414, 2814215585845, 3317745909780, 786288672805, 1647066415140, 3033679200282, 3101175054375, 2492177776651, 250813480981, 1835535564816, 2192491806733, 552361590809, 974263353381, 1704966160431, 3368511078433, 1010927992863, 3141099782186, 1137256890396, 2786395095082, 1076039319576, 2685903700007, 2990857060364, 375087759388, 1243457847331, 1464874500143, 313870188568, 338795167755, 1765757878321, 2358163406878]
  | 2 => [115271532561, 160856277004, 1125254955032, 3271886766134, 595656638495, 1994190749708, 3420120285228, 828686008359, 1903651258381, 3034028113938, 2679323426834, 3343626534918, 1381832982574, 2014577426459, 1533371482147, 1477275222044, 311665229848, 1844793376809, 2251091738640, 2929107730445, 3177535635496, 329342124057, 541632888840, 1122243051532, 3361605419035, 2603133108256, 88762286096, 719781756963, 1274761314344, 1840963977248, 2760999960626, 621537263649, 2730862051341, 3179936808966]
  | _ => []
def S127_cpT_L7 : Nat → List Nat
  | 0 => [1165474922509, 1208526831687, 1381276319757, 7594901559, 580968513587, 57773195309, 802805252174, 1036686524482, 954968506448, 653533642821, 16189751308, 179198165039, 1599607603262, 1023666815053, 1203668582471, 894934581260, 1319416823855, 276339884089, 1724457484353, 239059206156, 1222837075981, 1327267708983, 1607212597310, 398218756149, 626322964493, 165374328844, 794338525252, 341113897011, 1264457416778, 1645320208437, 1651513229381, 213354414093, 732665348109, 293165072455, 483530833971, 1111384326181, 212325498946, 271454371903, 1290873864204, 784412704821, 1094395756597, 6210256909, 1554905301037, 1338029047877, 150407479349, 881669701679, 69303271486, 645569249327, 863687344183, 458066755631, 1379098755100, 399612248076, 1019289862215, 1454154252335, 1624216961099, 169417375799, 712936980533, 1278357078028, 1702839320623, 461344669768, 587301912642, 639262261261, 701465428027, 719838314508]
  | 1 => [13681164344, 1446128582728, 48469835836, 429255819276, 321445429260, 1232576315469, 1421929218093, 127914016821, 1185117569091, 609176780860, 1009745461261, 708430987305, 1602259714109, 106861428801, 1065747873847, 342441394188, 364648398917, 113158062144, 771807379493, 1116087844877, 480823017485, 631204085829, 866953330739, 70355517503, 17046175801, 1167835201589, 115389562908, 173220626445, 389632753677, 489844703260, 949100347455, 1373582590025, 666686914588, 882647040078, 1265092198447, 150825205819, 453996052517, 812204490793, 1652066877517, 698398539788, 841489252399, 1122880782383, 1715166838796, 222272749621, 416937476143, 1159121731597, 646955270220, 675477323829, 1009446158381, 1461410070565, 201682714677, 979858554892, 86579019840, 403917766709, 974557347887, 1039511388217, 34463547429, 270644281413, 812678316044, 517915607052, 511336513589, 832693796935, 914848284709, 1196452282421]
  | 2 => [1497857196079, 1650334171218, 1551625420861, 1562710048815, 1155229876261, 1723736391742, 863089590319, 864245514253, 986486538315, 162525216821, 449033207855, 760658133061, 818086281276, 400468672569, 873267200028, 297326411829, 441696256047, 924907864128, 203076206604, 955061305372, 1664293797962, 944316284941, 1081821036556, 1506303279151, 1673752281129, 390765871170, 576742227981, 832474775614, 800359972911, 226633318453, 1058899820597, 1150507614289, 1711219605566, 21656174650, 667240562701, 1363281051660, 1400654528571, 787340263477, 789401043018, 1056836616260, 1317794807888, 24619843637, 699780366397, 901338103820, 1619757695033, 32405717039, 1043816906808, 1638096830511, 193432059966, 612827267125, 1579874779189, 1692539813967, 1262701445201, 1661557997632, 686760656966, 211962167309, 414686707781, 822387867719, 471103242313, 1364686798895, 257460011045, 782204403757, 14921498669, 1556772225037]
  | 3 => [220401434671, 825118752815, 1338483802140, 1029191761957, 1104480698445, 1195038670901, 1264874029093, 783322513420, 1309246357571, 1395445071925, 207381725237, 232475590724, 413215817788, 960164724749, 967935983629, 1407281397819, 1552022962249, 488777187386, 522070261834, 694459039756, 1056918667311, 624631939085, 999916240949, 1301321154607, 1440259113028, 52172685324, 866532458552, 1522476187722, 282034044998, 415828213807, 1427239403576, 452401561655, 495862022217, 996249763893, 25077088315, 564122091589, 726048440386, 676731158556, 1034329129017, 457781673997, 1223412219951, 653270515759, 1252726407224, 1103987343372, 159324045324, 1178930446405, 1607854260237, 199705886761, 895670157382, 1068609306683, 1380382539847, 603823931439, 837860720685, 1067015929925, 1496747933743, 30097276981, 862363779125, 1514683564094, 777504489523, 889296453660, 1721757007931, 931987484, 470704521229, 1166745010188]
  | 4 => [1233222500418, 1458807373852, 191415844921, 590804222005, 615898087492, 659495845965, 914419154999, 1473241612356, 1465017892932, 666993033291, 731519516751, 1220202790989, 704802062348, 1077881536524, 532951793676, 1672216969272, 416291225653, 596469743691, 1383338737717, 1684743651375, 435595182092, 653431013429, 134558908428, 759078649920, 564501020685, 303968157737, 960424575045, 1321999728709, 537649872947, 746058940496, 782052360205, 628582711343, 1528567627854, 1636148903992, 289080541239, 408861474882, 998502629429, 1487409840140, 1257981280322, 874629693514, 1515547918401, 1450438426693, 346943455285, 1505943027765, 751883059241, 860382625839, 1386830233681, 1575634731036, 1631961612301, 1709502431279, 154439319599, 221448699971, 619996840010, 29239869481, 219292172335, 754733875259, 916374290444, 799713722421, 1570051129397, 410915962948, 698382811189, 1158153109567, 517981405196, 673726267437]
  | 5 => [704206602318, 1429112291405, 53859713085, 1695678595084, 907451301900]
  | _ => []
def S127_cpT_L8 : Nat → List Nat
  | 0 => [263863533613, 704832798779, 1833195012155, 8709805113389, 2051365011501, 1353734357051, 3045062213691, 5738521755717, 5665139589175, 6776285298747, 7052425822253, 8268882509879, 3922049695789, 4145673404475, 9883407745069, 727325212746, 5593375768635, 6404828168261, 483788324923, 764081012805, 2478887534637, 8059410186295, 2802425331771, 4852863598661, 6695810826295, 7752802828333, 8748488065079, 411367112759, 1955228876855, 9491231277115, 1671784759367, 2637250691117, 3122282692663, 3472306274373, 4187912667207, 6679225040941, 7463960576045, 579087892539, 9798681952301, 8051298009133, 1015026024503, 206605320266, 1844728037421, 2150262702151, 6632153743419, 1480015282221, 2405506547783, 3616661635127, 857394249797, 3624845115451, 4339268649015, 5258532290605, 7027040976941, 8376001626183, 339656769595]
  | _ => []
def S127_cpT : Nat → Nat → List Nat
  | 4 => S127_cpT_L4
  | 5 => S127_cpT_L5
  | 6 => S127_cpT_L6
  | 7 => S127_cpT_L7
  | 8 => S127_cpT_L8
  | _ => fun _ => []
def S127_cbT_L4 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def S127_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 2, 3, 4, 7, 9, 11, 13, 15, 19, 20, 23, 25, 27]
  | _ => []
def S127_cbT_L6 : Nat → List Nat
  | 0 => [0, 1, 1, 2, 6, 9, 11, 12, 18, 21, 22, 24, 27, 29, 32, 33, 34, 34, 35, 36, 37, 39, 39, 40, 44, 47, 48, 48, 48, 50, 53, 53, 54, 54, 55, 60, 62, 63, 68, 72, 75, 76, 77, 80, 84, 84, 87, 88, 89, 91, 96, 102, 106, 107, 107, 110, 114, 115, 116, 118, 120, 121, 124, 128]
  | 1 => [132, 134, 135, 138, 140, 142, 143, 144, 149, 149, 153, 154, 154, 155, 158, 158, 158, 159, 162]
  | _ => []
def S127_cbT_L7 : Nat → List Nat
  | 0 => [0, 2, 3, 4, 5, 8, 9, 10, 13, 15, 17, 18, 19, 21, 23, 24, 24, 25, 27, 28, 31, 33, 36, 39, 41, 43, 44, 46, 49, 50, 50, 51, 55, 55, 59, 64, 66, 66, 68, 71, 73, 75, 77, 79, 81, 84, 87, 88, 90, 96, 97, 99, 103, 106, 107, 110, 112, 114, 116, 118, 119, 120, 123, 124]
  | 1 => [126, 129, 130, 130, 132, 134, 137, 141, 142, 143, 146, 148, 149, 153, 156, 157, 161, 162, 165, 166, 169, 169, 169, 173, 176, 180, 182, 183, 186, 186, 188, 190, 190, 192, 194, 195, 199, 202, 206, 208, 209, 210, 212, 213, 217, 220, 221, 221, 223, 226, 228, 229, 231, 233, 235, 236, 239, 243, 247, 250, 253, 258, 264, 265]
  | 2 => [266, 268, 270, 272, 276, 277, 278, 280, 281, 283, 284, 286, 287, 289, 290, 294, 295, 297, 298, 300, 300, 300, 302, 306, 307, 308, 309, 313, 315, 316, 318, 322, 323, 324, 325, 325]
  | _ => []
def S127_cbT_L8 : Nat → List Nat
  | 0 => [0, 4, 4, 5, 6, 8, 10, 12, 15, 18, 22, 22, 22, 23, 24, 27, 30, 31, 37, 39, 40, 40, 41, 41, 45, 48, 49, 54, 55]
  | _ => []
def S127_cbT : Nat → Nat → List Nat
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
  | 0 => checkCutEntry dom_d2_0 roots_d2_0 8 s ws hint
  | 1 => checkCutEntry dom_d1_0 roots_d1_0 7 s ws hint
  | 2 => checkCutEntry dom_d4_0 roots_d4_0 8 s ws hint
  | 3 => checkCutEntry dom_d8_8 roots_d8_8 7 s ws hint
  | 4 => checkCutEntry dom_d64_64 roots_d64_64 8 s ws hint
  | 5 => checkCutEntry dom_d12_0 roots_d12_0 6 s ws hint
  | 6 => checkCutEntry dom_d9_8 roots_d9_8 6 s ws hint
  | 7 => checkCutEntry dom_d17_17 roots_d17_17 5 s ws hint
  | 8 => checkCutEntry dom_d32_0 roots_d32_0 6 s ws hint
  | 9 => checkCutEntry dom_d48_16 roots_d48_16 5 s ws hint
  | 10 => checkCutEntry dom_d33_1 roots_d33_1 5 s ws hint
  | 11 => checkCutEntry dom_d80_80 roots_d80_80 4 s ws hint
  | 12 => checkCutEntry dom_d96_96 roots_d96_96 4 s ws hint
  | 13 => checkCutEntry dom_d13_0 roots_d13_0 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d2_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d1_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d8_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d64_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d12_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d9_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d17_17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d32_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d48_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d33_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d80_80 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d96_96 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d13_0 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S127_z5 : ∀ i, 0 ≤ i → i < 1 → S127_Z 5 i = true :=
  span_ok (by decide +kernel : span (S127_Z 5) 1 0 = true)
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
theorem S127_z7_6 : span (S127_Z 7) 2 24 = true := by decide +kernel
theorem S127_z7 : ∀ i, 0 ≤ i → i < 26 → S127_Z 7 i = true := fun i _ hi =>
  (if h0 : i < 12 then (if h1 : i < 4 then span_ok S127_z7_0 i (by omega) (by omega) else (if h2 : i < 8 then span_ok S127_z7_1 i (by omega) (by omega) else span_ok S127_z7_2 i (by omega) (by omega))) else (if h1 : i < 20 then (if h2 : i < 16 then span_ok S127_z7_3 i (by omega) (by omega) else span_ok S127_z7_4 i (by omega) (by omega)) else (if h2 : i < 24 then span_ok S127_z7_5 i (by omega) (by omega) else span_ok S127_z7_6 i (by omega) (by omega))))
theorem S127_z8_0 : span (S127_Z 8) 4 0 = true := by decide +kernel
theorem S127_z8_1 : span (S127_Z 8) 4 4 = true := by decide +kernel
theorem S127_z8_2 : span (S127_Z 8) 4 8 = true := by decide +kernel
theorem S127_z8_3 : span (S127_Z 8) 1 12 = true := by decide +kernel
theorem S127_z8 : ∀ i, 0 ≤ i → i < 13 → S127_Z 8 i = true := fun i _ hi =>
  (if h0 : i < 8 then (if h1 : i < 4 then span_ok S127_z8_0 i (by omega) (by omega) else span_ok S127_z8_1 i (by omega) (by omega)) else (if h1 : i < 12 then span_ok S127_z8_2 i (by omega) (by omega) else span_ok S127_z8_3 i (by omega) (by omega)))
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
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_107932__k10_aux

theorem PEqualNP.Outside.V_meta_107932__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282345291277747934063225064380170240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282345291277747934063225064380170240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_107932__k10_aux.upper, PEqualNP.Outside.V_meta_107932__k10_aux.lower⟩
