import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100405__k10_aux

def tabT : ℕ := 0xffffffffffc0ff80 * 2 ^ 64 + 0xfff00000c0c00000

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

def dom_d23_16 : Nat := (72339069031481344 * 18446744073709551616 + 72339069031481344)
set_option maxRecDepth 100000 in
def roots_d23_16 : List Nat := [xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd23_16_pairsG : List (Nat × Nat) := [(24, 56), (24, 88), (48, 56), (48, 112), (80, 88), (80, 112)]
set_option maxRecDepth 100000 in
def Sd23_16_r1sG : List Nat := [24, 24, 48, 48, 80, 80]
set_option maxRecDepth 100000 in
def Sd23_16_r2sG : List Nat := [56, 88, 56, 112, 88, 112]
def Sd23_16_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd23_16_pool6G : List Nat := []
def Sd23_16_xsM : List Nat := roots_d23_16.map (· &&& dom_d23_16)
def Sd23_16_goalM : Nat := goalT &&& dom_d23_16
def Sd23_16_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd23_16_dictT : Nat → List Nat
  | 0 => [(72057594054705152 * 18446744073709551616 + 72057594054705152), (72339069014638592 * 18446744073709551616 + 72339069014638592), (72339069031481344 * 18446744073709551616 + 0)]
  | _ => []
def Sd23_16_wireAt (i : Nat) : Nat := (Sd23_16_dictT (i / 64)).getD (i % 64) 0
def Sd23_16_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd23_16_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd23_16_stT : Nat → Nat → List (List Nat)
  | 2 => Sd23_16_stT_L2
  | 3 => Sd23_16_stT_L3
  | _ => fun _ => []
def Sd23_16_SS (s j : Nat) : List Nat := ((Sd23_16_stT s (j / 64)).getD (j % 64) []).map Sd23_16_wireAt
def Sd23_16_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd23_16_SS s j).map (fun w => (w, projBit Sd23_16_r1sG w, projBit Sd23_16_r2sG w))
theorem Sd23_16_SD_eq (s j : Nat) :
    Sd23_16_SD s j = (Sd23_16_SS s j).map (fun w => (w, projBit Sd23_16_r1sG w, projBit Sd23_16_r2sG w)) := rfl
def Sd23_16_htAt (s i : Nat) : Nat := hk 0 (Sd23_16_SS s i)
def Sd23_16_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd23_16_btT_L2 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd23_16_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd23_16_btT : Nat → Nat → List Nat
  | 2 => Sd23_16_btT_L2
  | 3 => Sd23_16_btT_L3
  | _ => fun _ => []
def Sd23_16_btAt (s b : Nat) : Nat := (Sd23_16_btT s (b / 64)).getD (b % 64) 0
def Sd23_16_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd23_16_htAt s) (Sd23_16_NN s) h1 4 (Sd23_16_btAt s (h1 % Sd23_16_BM s))
def Sd23_16_idx (s : Nat) (zs : List Nat) : Nat := Sd23_16_idxH s (hk 0 zs)
def Sd23_16_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd23_16_CM : Nat → Nat
  | _ => 1
def Sd23_16_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd23_16_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd23_16_cbAt (s b : Nat) : Nat := (Sd23_16_cbT s (b / 64)).getD (b % 64) 0
def Sd23_16_cpAt (s i : Nat) : Nat := (Sd23_16_cpT s (i / 64)).getD (i % 64) 0
def Sd23_16_cvAt (k : Nat) : Nat :=
  let e := (Sd23_16_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd23_16_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd23_16_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd23_16_cpAt s) (fun k => Sd23_16_checkCutByIdx s ws (Sd23_16_cvAt k)) (h1 / Sd23_16_CM s) 12
    (Sd23_16_cbAt s (h1 % Sd23_16_CM s)) (Sd23_16_cbAt s (h1 % Sd23_16_CM s + 1))
def Sd23_16_cutHit (s : Nat) (ws : List Nat) : Bool := Sd23_16_cutHitH s (hk 0 ws) ws
theorem Sd23_16_cutHitH_sound {u ys} (h : Sd23_16_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d23_16 Sd23_16_goalM u ys := by
  unfold Sd23_16_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd23_16_checkCutByIdx u ys (Sd23_16_cvAt k) = true := hk1
  unfold Sd23_16_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd23_16_cutHit_sound {u ys} (h : Sd23_16_cutHit u ys = true) : ¬ RunD dom_d23_16 Sd23_16_goalM u ys := Sd23_16_cutHitH_sound h
def Sd23_16_symsG : List (List (Nat × Nat)) := []
theorem Sd23_16_symsG_ok : Sd23_16_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d23_16 == dom_d23_16) && (applyMoves ms Sd23_16_goalM == Sd23_16_goalM)) = true := by decide +kernel
def Sd23_16_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (4278255360 * 18446744073709551616 + 4278255360), 24), (1, 2, 18446744069414584320, 32), (0, 1, (4278255360 * 18446744073709551616 + 4278255360), 24)]
set_option maxRecDepth 100000 in
def Sd23_16_xsG : List Nat := [(72057594054705152 * 18446744073709551616 + 72057594054705152), (72339069014638592 * 18446744073709551616 + 72339069014638592), (72339069031481344 * 18446744073709551616 + 0)]
def Sd23_16_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd23_16_symsG cz (hk 0 cz)
def Sd23_16_oriC (zs : List Nat) : List Nat := capply dom_d23_16 Sd23_16_goalM (csel (ckeys Sd23_16_xsG Sd23_16_goalM zs) Sd23_16_netG) zs
def Sd23_16_ori (zs : List Nat) : List Nat := Sd23_16_oriP (Sd23_16_oriC zs)
theorem Sd23_16_ori_ok {u ys} (h : RunD dom_d23_16 Sd23_16_goalM u ys) : RunD dom_d23_16 Sd23_16_goalM u (Sd23_16_ori ys) :=
  pickMin_runD 0 (Sd23_16_oriC ys) (capply_runD (csel (ckeys Sd23_16_xsG Sd23_16_goalM ys) Sd23_16_netG) ys h) Sd23_16_symsG (Sd23_16_oriC ys) (hk 0 (Sd23_16_oriC ys)) Sd23_16_symsG_ok (capply_runD (csel (ckeys Sd23_16_xsG Sd23_16_goalM ys) Sd23_16_netG) ys h)
def Sd23_16_Z (s : Nat) := bar dom_d23_16 Sd23_16_goalM Sd23_16_pairsG Sd23_16_r1sG Sd23_16_r2sG Sd23_16_mpG Sd23_16_SD Sd23_16_SS Sd23_16_NN Sd23_16_htAt Sd23_16_idxH Sd23_16_ori 0 Sd23_16_pool6G Sd23_16_cutHitH s
theorem Sd23_16_z0 : ∀ i, 0 ≤ i → i < 0 → Sd23_16_Z 0 i = true := by omega
theorem Sd23_16_z1 : ∀ i, 0 ≤ i → i < 0 → Sd23_16_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd23_16_z2 : ∀ i, 0 ≤ i → i < 1 → Sd23_16_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd23_16_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd23_16_z3 : ∀ i, 0 ≤ i → i < 1 → Sd23_16_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd23_16_Z 3) 1 0 = true)
theorem Sd23_16_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd23_16_NN s, Sd23_16_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd23_16_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd23_16_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd23_16_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd23_16_z3 i (Nat.zero_le i) hi
def Sd23_16_RootG (s : Nat) : Bool :=
  scr dom_d23_16 Sd23_16_goalM s Sd23_16_pool6G Sd23_16_xsM || Sd23_16_cutHit s (Sd23_16_ori Sd23_16_xsM) || found Sd23_16_SS Sd23_16_NN Sd23_16_idx s (Sd23_16_ori Sd23_16_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd23_16_rootChecked : span Sd23_16_RootG 2 2 = true := by decide +kernel
theorem Sd23_16_proper_failG : ∀ zs ∈ Sd23_16_xsM.sublists, zs ≠ Sd23_16_xsM → unorientedCov Sd23_16_pairsG zs = false := by decide +kernel
theorem Sd23_16_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d23_16 Sd23_16_goalM s Sd23_16_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd23_16_rootChecked s hmin (by omega)
  unfold Sd23_16_RootG at hr
  rw [scr_no Sd23_16_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd23_16_cutHit_sound hcut (Sd23_16_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd23_16_SD_eq (by decide +kernel) Sd23_16_ori_ok Sd23_16_cutHitH_sound Sd23_16_checked s hs _ hf.1 (Run.perm hf.2 (Sd23_16_ori_ok h))
theorem Sd23_16_noCircuit : Lower dom_d23_16 roots_d23_16 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d23_16 goalT := by
    have h0 : isConstB dom_d23_16 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd23_16_xsM ∧ ws.Perm zs := by
    refine ⟨Sd23_16_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd23_16_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd23_16_xsM
  · subst heq; exact Sd23_16_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd23_16_pairsG (by decide +kernel) hrun'
    have hbad := Sd23_16_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d23_16 : Lower dom_d23_16 roots_d23_16 goalT 4 := Sd23_16_noCircuit

def dom_d19_16 : Nat := (1229764173535182848 * 18446744073709551616 + 1229764173535182848)
set_option maxRecDepth 100000 in
def roots_d19_16 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d19_16 : Lower dom_d19_16 roots_d19_16 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1157425104503701504 * 18446744073709551616 + 1157425104503701504), 48, 52)] (by decide +kernel) (by decide +kernel) low_d23_16

def dom_d23_18 : Nat := (289356276125925376 * 18446744073709551616 + 289356276125925376)
set_option maxRecDepth 100000 in
def roots_d23_18 : List Nat := [xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd23_18_pairsG : List (Nat × Nat) := [(26, 58), (26, 90), (50, 58), (50, 114), (82, 90), (82, 114)]
set_option maxRecDepth 100000 in
def Sd23_18_r1sG : List Nat := [26, 26, 50, 50, 82, 82]
set_option maxRecDepth 100000 in
def Sd23_18_r2sG : List Nat := [58, 90, 58, 114, 90, 114]
def Sd23_18_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd23_18_pool6G : List Nat := []
def Sd23_18_xsM : List Nat := roots_d23_18.map (· &&& dom_d23_18)
def Sd23_18_goalM : Nat := goalT &&& dom_d23_18
def Sd23_18_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd23_18_dictT : Nat → List Nat
  | 0 => [(288230376218820608 * 18446744073709551616 + 288230376218820608), (289356276058554368 * 18446744073709551616 + 289356276058554368), (289356276125925376 * 18446744073709551616 + 0)]
  | _ => []
def Sd23_18_wireAt (i : Nat) : Nat := (Sd23_18_dictT (i / 64)).getD (i % 64) 0
def Sd23_18_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd23_18_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd23_18_stT : Nat → Nat → List (List Nat)
  | 2 => Sd23_18_stT_L2
  | 3 => Sd23_18_stT_L3
  | _ => fun _ => []
def Sd23_18_SS (s j : Nat) : List Nat := ((Sd23_18_stT s (j / 64)).getD (j % 64) []).map Sd23_18_wireAt
def Sd23_18_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd23_18_SS s j).map (fun w => (w, projBit Sd23_18_r1sG w, projBit Sd23_18_r2sG w))
theorem Sd23_18_SD_eq (s j : Nat) :
    Sd23_18_SD s j = (Sd23_18_SS s j).map (fun w => (w, projBit Sd23_18_r1sG w, projBit Sd23_18_r2sG w)) := rfl
def Sd23_18_htAt (s i : Nat) : Nat := hk 0 (Sd23_18_SS s i)
def Sd23_18_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd23_18_btT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd23_18_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd23_18_btT : Nat → Nat → List Nat
  | 2 => Sd23_18_btT_L2
  | 3 => Sd23_18_btT_L3
  | _ => fun _ => []
def Sd23_18_btAt (s b : Nat) : Nat := (Sd23_18_btT s (b / 64)).getD (b % 64) 0
def Sd23_18_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd23_18_htAt s) (Sd23_18_NN s) h1 4 (Sd23_18_btAt s (h1 % Sd23_18_BM s))
def Sd23_18_idx (s : Nat) (zs : List Nat) : Nat := Sd23_18_idxH s (hk 0 zs)
def Sd23_18_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd23_18_CM : Nat → Nat
  | _ => 1
def Sd23_18_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd23_18_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd23_18_cbAt (s b : Nat) : Nat := (Sd23_18_cbT s (b / 64)).getD (b % 64) 0
def Sd23_18_cpAt (s i : Nat) : Nat := (Sd23_18_cpT s (i / 64)).getD (i % 64) 0
def Sd23_18_cvAt (k : Nat) : Nat :=
  let e := (Sd23_18_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd23_18_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd23_18_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd23_18_cpAt s) (fun k => Sd23_18_checkCutByIdx s ws (Sd23_18_cvAt k)) (h1 / Sd23_18_CM s) 12
    (Sd23_18_cbAt s (h1 % Sd23_18_CM s)) (Sd23_18_cbAt s (h1 % Sd23_18_CM s + 1))
def Sd23_18_cutHit (s : Nat) (ws : List Nat) : Bool := Sd23_18_cutHitH s (hk 0 ws) ws
theorem Sd23_18_cutHitH_sound {u ys} (h : Sd23_18_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d23_18 Sd23_18_goalM u ys := by
  unfold Sd23_18_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd23_18_checkCutByIdx u ys (Sd23_18_cvAt k) = true := hk1
  unfold Sd23_18_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd23_18_cutHit_sound {u ys} (h : Sd23_18_cutHit u ys = true) : ¬ RunD dom_d23_18 Sd23_18_goalM u ys := Sd23_18_cutHitH_sound h
def Sd23_18_symsG : List (List (Nat × Nat)) := []
theorem Sd23_18_symsG_ok : Sd23_18_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d23_18 == dom_d23_18) && (applyMoves ms Sd23_18_goalM == Sd23_18_goalM)) = true := by decide +kernel
def Sd23_18_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (4278255360 * 18446744073709551616 + 4278255360), 24), (1, 2, 18446744069414584320, 32), (0, 1, (4278255360 * 18446744073709551616 + 4278255360), 24)]
set_option maxRecDepth 100000 in
def Sd23_18_xsG : List Nat := [(288230376218820608 * 18446744073709551616 + 288230376218820608), (289356276058554368 * 18446744073709551616 + 289356276058554368), (289356276125925376 * 18446744073709551616 + 0)]
def Sd23_18_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd23_18_symsG cz (hk 0 cz)
def Sd23_18_oriC (zs : List Nat) : List Nat := capply dom_d23_18 Sd23_18_goalM (csel (ckeys Sd23_18_xsG Sd23_18_goalM zs) Sd23_18_netG) zs
def Sd23_18_ori (zs : List Nat) : List Nat := Sd23_18_oriP (Sd23_18_oriC zs)
theorem Sd23_18_ori_ok {u ys} (h : RunD dom_d23_18 Sd23_18_goalM u ys) : RunD dom_d23_18 Sd23_18_goalM u (Sd23_18_ori ys) :=
  pickMin_runD 0 (Sd23_18_oriC ys) (capply_runD (csel (ckeys Sd23_18_xsG Sd23_18_goalM ys) Sd23_18_netG) ys h) Sd23_18_symsG (Sd23_18_oriC ys) (hk 0 (Sd23_18_oriC ys)) Sd23_18_symsG_ok (capply_runD (csel (ckeys Sd23_18_xsG Sd23_18_goalM ys) Sd23_18_netG) ys h)
def Sd23_18_Z (s : Nat) := bar dom_d23_18 Sd23_18_goalM Sd23_18_pairsG Sd23_18_r1sG Sd23_18_r2sG Sd23_18_mpG Sd23_18_SD Sd23_18_SS Sd23_18_NN Sd23_18_htAt Sd23_18_idxH Sd23_18_ori 0 Sd23_18_pool6G Sd23_18_cutHitH s
theorem Sd23_18_z0 : ∀ i, 0 ≤ i → i < 0 → Sd23_18_Z 0 i = true := by omega
theorem Sd23_18_z1 : ∀ i, 0 ≤ i → i < 0 → Sd23_18_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd23_18_z2 : ∀ i, 0 ≤ i → i < 1 → Sd23_18_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd23_18_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd23_18_z3 : ∀ i, 0 ≤ i → i < 1 → Sd23_18_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd23_18_Z 3) 1 0 = true)
theorem Sd23_18_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd23_18_NN s, Sd23_18_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd23_18_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd23_18_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd23_18_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd23_18_z3 i (Nat.zero_le i) hi
def Sd23_18_RootG (s : Nat) : Bool :=
  scr dom_d23_18 Sd23_18_goalM s Sd23_18_pool6G Sd23_18_xsM || Sd23_18_cutHit s (Sd23_18_ori Sd23_18_xsM) || found Sd23_18_SS Sd23_18_NN Sd23_18_idx s (Sd23_18_ori Sd23_18_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd23_18_rootChecked : span Sd23_18_RootG 2 2 = true := by decide +kernel
theorem Sd23_18_proper_failG : ∀ zs ∈ Sd23_18_xsM.sublists, zs ≠ Sd23_18_xsM → unorientedCov Sd23_18_pairsG zs = false := by decide +kernel
theorem Sd23_18_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d23_18 Sd23_18_goalM s Sd23_18_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd23_18_rootChecked s hmin (by omega)
  unfold Sd23_18_RootG at hr
  rw [scr_no Sd23_18_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd23_18_cutHit_sound hcut (Sd23_18_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd23_18_SD_eq (by decide +kernel) Sd23_18_ori_ok Sd23_18_cutHitH_sound Sd23_18_checked s hs _ hf.1 (Run.perm hf.2 (Sd23_18_ori_ok h))
theorem Sd23_18_noCircuit : Lower dom_d23_18 roots_d23_18 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d23_18 goalT := by
    have h0 : isConstB dom_d23_18 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd23_18_xsM ∧ ws.Perm zs := by
    refine ⟨Sd23_18_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd23_18_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd23_18_xsM
  · subst heq; exact Sd23_18_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd23_18_pairsG (by decide +kernel) hrun'
    have hbad := Sd23_18_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d23_18 : Lower dom_d23_18 roots_d23_18 goalT 4 := Sd23_18_noCircuit

def dom_d19_18 : Nat := (4919056694140731392 * 18446744073709551616 + 4919056694140731392)
set_option maxRecDepth 100000 in
def roots_d19_18 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d19_18 : Lower dom_d19_18 roots_d19_18 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4629700418014806016 * 18446744073709551616 + 4629700418014806016), 18, 22)] (by decide +kernel) (by decide +kernel) low_d23_18

def dom_d81_16 : Nat := 6148820867675914240
set_option maxRecDepth 100000 in
def roots_d81_16 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def Sd81_16_pairsG : List (Nat × Nat) := [(18, 22), (20, 22), (20, 52), (24, 56), (26, 30), (26, 58), (28, 30), (28, 60), (48, 52), (48, 56), (50, 54), (50, 58)]
set_option maxRecDepth 100000 in
def Sd81_16_r1sG : List Nat := [18, 20, 20, 24, 26, 26, 28, 28, 48, 48, 50, 50]
set_option maxRecDepth 100000 in
def Sd81_16_r2sG : List Nat := [22, 22, 52, 56, 30, 58, 30, 60, 52, 56, 54, 58]
def Sd81_16_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd81_16_pool6G : List Nat := []
def Sd81_16_xsM : List Nat := roots_d81_16.map (· &&& dom_d81_16)
def Sd81_16_goalM : Nat := goalT &&& dom_d81_16
def Sd81_16_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd81_16_dictT : Nat → List Nat
  | 0 => [4919056694140731392, 5787125522518507520, 6124895494649937920, 6148820866244280320]
  | _ => []
def Sd81_16_wireAt (i : Nat) : Nat := (Sd81_16_dictT (i / 64)).getD (i % 64) 0
def Sd81_16_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd81_16_stT : Nat → Nat → List (List Nat)
  | 3 => Sd81_16_stT_L3
  | _ => fun _ => []
def Sd81_16_SS (s j : Nat) : List Nat := ((Sd81_16_stT s (j / 64)).getD (j % 64) []).map Sd81_16_wireAt
def Sd81_16_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd81_16_SS s j).map (fun w => (w, projBit Sd81_16_r1sG w, projBit Sd81_16_r2sG w))
theorem Sd81_16_SD_eq (s j : Nat) :
    Sd81_16_SD s j = (Sd81_16_SS s j).map (fun w => (w, projBit Sd81_16_r1sG w, projBit Sd81_16_r2sG w)) := rfl
def Sd81_16_htAt (s i : Nat) : Nat := hk 0 (Sd81_16_SS s i)
def Sd81_16_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd81_16_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd81_16_btT : Nat → Nat → List Nat
  | 3 => Sd81_16_btT_L3
  | _ => fun _ => []
def Sd81_16_btAt (s b : Nat) : Nat := (Sd81_16_btT s (b / 64)).getD (b % 64) 0
def Sd81_16_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd81_16_htAt s) (Sd81_16_NN s) h1 4 (Sd81_16_btAt s (h1 % Sd81_16_BM s))
def Sd81_16_idx (s : Nat) (zs : List Nat) : Nat := Sd81_16_idxH s (hk 0 zs)
def Sd81_16_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd81_16_CM : Nat → Nat
  | _ => 1
def Sd81_16_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd81_16_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd81_16_cbAt (s b : Nat) : Nat := (Sd81_16_cbT s (b / 64)).getD (b % 64) 0
def Sd81_16_cpAt (s i : Nat) : Nat := (Sd81_16_cpT s (i / 64)).getD (i % 64) 0
def Sd81_16_cvAt (k : Nat) : Nat :=
  let e := (Sd81_16_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd81_16_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd81_16_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd81_16_cpAt s) (fun k => Sd81_16_checkCutByIdx s ws (Sd81_16_cvAt k)) (h1 / Sd81_16_CM s) 12
    (Sd81_16_cbAt s (h1 % Sd81_16_CM s)) (Sd81_16_cbAt s (h1 % Sd81_16_CM s + 1))
def Sd81_16_cutHit (s : Nat) (ws : List Nat) : Bool := Sd81_16_cutHitH s (hk 0 ws) ws
theorem Sd81_16_cutHitH_sound {u ys} (h : Sd81_16_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d81_16 Sd81_16_goalM u ys := by
  unfold Sd81_16_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd81_16_checkCutByIdx u ys (Sd81_16_cvAt k) = true := hk1
  unfold Sd81_16_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd81_16_cutHit_sound {u ys} (h : Sd81_16_cutHit u ys = true) : ¬ RunD dom_d81_16 Sd81_16_goalM u ys := Sd81_16_cutHitH_sound h
def Sd81_16_symsG : List (List (Nat × Nat)) := [[((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), ((4042322160 * 18446744073709551616 + 4042322160), 28)]]
theorem Sd81_16_symsG_ok : Sd81_16_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d81_16 == dom_d81_16) && (applyMoves ms Sd81_16_goalM == Sd81_16_goalM)) = true := by decide +kernel
def Sd81_16_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd81_16_xsG : List Nat := []
def Sd81_16_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd81_16_symsG cz (hk 0 cz)
def Sd81_16_oriC (zs : List Nat) : List Nat := capply dom_d81_16 Sd81_16_goalM (csel (ckeys Sd81_16_xsG Sd81_16_goalM zs) Sd81_16_netG) zs
def Sd81_16_ori (zs : List Nat) : List Nat := Sd81_16_oriP (Sd81_16_oriC zs)
theorem Sd81_16_ori_ok {u ys} (h : RunD dom_d81_16 Sd81_16_goalM u ys) : RunD dom_d81_16 Sd81_16_goalM u (Sd81_16_ori ys) :=
  pickMin_runD 0 (Sd81_16_oriC ys) (capply_runD (csel (ckeys Sd81_16_xsG Sd81_16_goalM ys) Sd81_16_netG) ys h) Sd81_16_symsG (Sd81_16_oriC ys) (hk 0 (Sd81_16_oriC ys)) Sd81_16_symsG_ok (capply_runD (csel (ckeys Sd81_16_xsG Sd81_16_goalM ys) Sd81_16_netG) ys h)
def Sd81_16_Z (s : Nat) := bar dom_d81_16 Sd81_16_goalM Sd81_16_pairsG Sd81_16_r1sG Sd81_16_r2sG Sd81_16_mpG Sd81_16_SD Sd81_16_SS Sd81_16_NN Sd81_16_htAt Sd81_16_idxH Sd81_16_ori 0 Sd81_16_pool6G Sd81_16_cutHitH s
theorem Sd81_16_z0 : ∀ i, 0 ≤ i → i < 0 → Sd81_16_Z 0 i = true := by omega
theorem Sd81_16_z1 : ∀ i, 0 ≤ i → i < 0 → Sd81_16_Z 1 i = true := by omega
theorem Sd81_16_z2 : ∀ i, 0 ≤ i → i < 0 → Sd81_16_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd81_16_z3 : ∀ i, 0 ≤ i → i < 1 → Sd81_16_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd81_16_Z 3) 1 0 = true)
theorem Sd81_16_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd81_16_NN s, Sd81_16_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd81_16_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd81_16_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd81_16_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd81_16_z3 i (Nat.zero_le i) hi
def Sd81_16_RootG (s : Nat) : Bool :=
  scr dom_d81_16 Sd81_16_goalM s Sd81_16_pool6G Sd81_16_xsM || Sd81_16_cutHit s (Sd81_16_ori Sd81_16_xsM) || found Sd81_16_SS Sd81_16_NN Sd81_16_idx s (Sd81_16_ori Sd81_16_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd81_16_rootChecked : span Sd81_16_RootG 1 3 = true := by decide +kernel
theorem Sd81_16_proper_failG : ∀ zs ∈ Sd81_16_xsM.sublists, zs ≠ Sd81_16_xsM → unorientedCov Sd81_16_pairsG zs = false := by decide +kernel
theorem Sd81_16_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d81_16 Sd81_16_goalM s Sd81_16_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd81_16_rootChecked s hmin (by omega)
  unfold Sd81_16_RootG at hr
  rw [scr_no Sd81_16_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd81_16_cutHit_sound hcut (Sd81_16_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd81_16_SD_eq (by decide +kernel) Sd81_16_ori_ok Sd81_16_cutHitH_sound Sd81_16_checked s hs _ hf.1 (Run.perm hf.2 (Sd81_16_ori_ok h))
theorem Sd81_16_noCircuit : Lower dom_d81_16 roots_d81_16 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d81_16 goalT := by
    have h0 : isConstB dom_d81_16 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd81_16_xsM ∧ ws.Perm zs := by
    refine ⟨Sd81_16_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd81_16_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd81_16_xsM
  · subst heq; exact Sd81_16_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd81_16_pairsG (by decide +kernel) hrun'
    have hbad := Sd81_16_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d81_16 : Lower dom_d81_16 roots_d81_16 goalT 4 := Sd81_16_noCircuit

def dom_d25_16 : Nat := (23925373025976320 * 18446744073709551616 + 23925373025976320)
set_option maxRecDepth 100000 in
def roots_d25_16 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd25_16_pairsG : List (Nat × Nat) := [(18, 22), (20, 22), (20, 52), (48, 52), (48, 112), (50, 54), (50, 114), (80, 112), (82, 86), (82, 114), (84, 86), (84, 116)]
set_option maxRecDepth 100000 in
def Sd25_16_r1sG : List Nat := [18, 20, 20, 48, 48, 50, 50, 80, 82, 82, 84, 84]
set_option maxRecDepth 100000 in
def Sd25_16_r2sG : List Nat := [22, 22, 52, 52, 112, 54, 114, 112, 86, 114, 86, 116]
def Sd25_16_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd25_16_pool6G : List Nat := []
def Sd25_16_xsM : List Nat := roots_d25_16.map (· &&& dom_d25_16)
def Sd25_16_goalM : Nat := goalT &&& dom_d25_16
def Sd25_16_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd25_16_dictT : Nat → List Nat
  | 0 => [(19140298420781056 * 18446744073709551616 + 19140298420781056), (22517998142095360 * 18446744073709551616 + 22517998142095360), (23925373020405760 * 18446744073709551616 + 23925373020405760), (23925373025976320 * 18446744073709551616 + 0)]
  | _ => []
def Sd25_16_wireAt (i : Nat) : Nat := (Sd25_16_dictT (i / 64)).getD (i % 64) 0
def Sd25_16_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd25_16_stT : Nat → Nat → List (List Nat)
  | 3 => Sd25_16_stT_L3
  | _ => fun _ => []
def Sd25_16_SS (s j : Nat) : List Nat := ((Sd25_16_stT s (j / 64)).getD (j % 64) []).map Sd25_16_wireAt
def Sd25_16_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd25_16_SS s j).map (fun w => (w, projBit Sd25_16_r1sG w, projBit Sd25_16_r2sG w))
theorem Sd25_16_SD_eq (s j : Nat) :
    Sd25_16_SD s j = (Sd25_16_SS s j).map (fun w => (w, projBit Sd25_16_r1sG w, projBit Sd25_16_r2sG w)) := rfl
def Sd25_16_htAt (s i : Nat) : Nat := hk 0 (Sd25_16_SS s i)
def Sd25_16_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd25_16_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd25_16_btT : Nat → Nat → List Nat
  | 3 => Sd25_16_btT_L3
  | _ => fun _ => []
def Sd25_16_btAt (s b : Nat) : Nat := (Sd25_16_btT s (b / 64)).getD (b % 64) 0
def Sd25_16_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd25_16_htAt s) (Sd25_16_NN s) h1 4 (Sd25_16_btAt s (h1 % Sd25_16_BM s))
def Sd25_16_idx (s : Nat) (zs : List Nat) : Nat := Sd25_16_idxH s (hk 0 zs)
def Sd25_16_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd25_16_CM : Nat → Nat
  | _ => 1
def Sd25_16_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd25_16_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd25_16_cbAt (s b : Nat) : Nat := (Sd25_16_cbT s (b / 64)).getD (b % 64) 0
def Sd25_16_cpAt (s i : Nat) : Nat := (Sd25_16_cpT s (i / 64)).getD (i % 64) 0
def Sd25_16_cvAt (k : Nat) : Nat :=
  let e := (Sd25_16_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd25_16_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd25_16_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd25_16_cpAt s) (fun k => Sd25_16_checkCutByIdx s ws (Sd25_16_cvAt k)) (h1 / Sd25_16_CM s) 12
    (Sd25_16_cbAt s (h1 % Sd25_16_CM s)) (Sd25_16_cbAt s (h1 % Sd25_16_CM s + 1))
def Sd25_16_cutHit (s : Nat) (ws : List Nat) : Bool := Sd25_16_cutHitH s (hk 0 ws) ws
theorem Sd25_16_cutHitH_sound {u ys} (h : Sd25_16_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d25_16 Sd25_16_goalM u ys := by
  unfold Sd25_16_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd25_16_checkCutByIdx u ys (Sd25_16_cvAt k) = true := hk1
  unfold Sd25_16_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd25_16_cutHit_sound {u ys} (h : Sd25_16_cutHit u ys = true) : ¬ RunD dom_d25_16 Sd25_16_goalM u ys := Sd25_16_cutHitH_sound h
def Sd25_16_symsG : List (List (Nat × Nat)) := [[(14757395258967641292, 62), ((4042322160 * 18446744073709551616 + 4042322160), 28)]]
theorem Sd25_16_symsG_ok : Sd25_16_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d25_16 == dom_d25_16) && (applyMoves ms Sd25_16_goalM == Sd25_16_goalM)) = true := by decide +kernel
def Sd25_16_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd25_16_xsG : List Nat := []
def Sd25_16_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd25_16_symsG cz (hk 0 cz)
def Sd25_16_oriC (zs : List Nat) : List Nat := capply dom_d25_16 Sd25_16_goalM (csel (ckeys Sd25_16_xsG Sd25_16_goalM zs) Sd25_16_netG) zs
def Sd25_16_ori (zs : List Nat) : List Nat := Sd25_16_oriP (Sd25_16_oriC zs)
theorem Sd25_16_ori_ok {u ys} (h : RunD dom_d25_16 Sd25_16_goalM u ys) : RunD dom_d25_16 Sd25_16_goalM u (Sd25_16_ori ys) :=
  pickMin_runD 0 (Sd25_16_oriC ys) (capply_runD (csel (ckeys Sd25_16_xsG Sd25_16_goalM ys) Sd25_16_netG) ys h) Sd25_16_symsG (Sd25_16_oriC ys) (hk 0 (Sd25_16_oriC ys)) Sd25_16_symsG_ok (capply_runD (csel (ckeys Sd25_16_xsG Sd25_16_goalM ys) Sd25_16_netG) ys h)
def Sd25_16_Z (s : Nat) := bar dom_d25_16 Sd25_16_goalM Sd25_16_pairsG Sd25_16_r1sG Sd25_16_r2sG Sd25_16_mpG Sd25_16_SD Sd25_16_SS Sd25_16_NN Sd25_16_htAt Sd25_16_idxH Sd25_16_ori 0 Sd25_16_pool6G Sd25_16_cutHitH s
theorem Sd25_16_z0 : ∀ i, 0 ≤ i → i < 0 → Sd25_16_Z 0 i = true := by omega
theorem Sd25_16_z1 : ∀ i, 0 ≤ i → i < 0 → Sd25_16_Z 1 i = true := by omega
theorem Sd25_16_z2 : ∀ i, 0 ≤ i → i < 0 → Sd25_16_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd25_16_z3 : ∀ i, 0 ≤ i → i < 1 → Sd25_16_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd25_16_Z 3) 1 0 = true)
theorem Sd25_16_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd25_16_NN s, Sd25_16_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd25_16_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd25_16_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd25_16_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd25_16_z3 i (Nat.zero_le i) hi
def Sd25_16_RootG (s : Nat) : Bool :=
  scr dom_d25_16 Sd25_16_goalM s Sd25_16_pool6G Sd25_16_xsM || Sd25_16_cutHit s (Sd25_16_ori Sd25_16_xsM) || found Sd25_16_SS Sd25_16_NN Sd25_16_idx s (Sd25_16_ori Sd25_16_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd25_16_rootChecked : span Sd25_16_RootG 1 3 = true := by decide +kernel
theorem Sd25_16_proper_failG : ∀ zs ∈ Sd25_16_xsM.sublists, zs ≠ Sd25_16_xsM → unorientedCov Sd25_16_pairsG zs = false := by decide +kernel
theorem Sd25_16_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d25_16 Sd25_16_goalM s Sd25_16_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd25_16_rootChecked s hmin (by omega)
  unfold Sd25_16_RootG at hr
  rw [scr_no Sd25_16_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd25_16_cutHit_sound hcut (Sd25_16_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd25_16_SD_eq (by decide +kernel) Sd25_16_ori_ok Sd25_16_cutHitH_sound Sd25_16_checked s hs _ hf.1 (Run.perm hf.2 (Sd25_16_ori_ok h))
theorem Sd25_16_noCircuit : Lower dom_d25_16 roots_d25_16 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d25_16 goalT := by
    have h0 : isConstB dom_d25_16 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd25_16_xsM ∧ ws.Perm zs := by
    refine ⟨Sd25_16_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd25_16_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd25_16_xsM
  · subst heq; exact Sd25_16_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd25_16_pairsG (by decide +kernel) hrun'
    have hbad := Sd25_16_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d25_16 : Lower dom_d25_16 roots_d25_16 goalT 4 := Sd25_16_noCircuit

def dom_d17_16 : Nat := (6148820867675914240 * 18446744073709551616 + 6148820867675914240)
set_option maxRecDepth 100000 in
def roots_d17_16 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd17_16_pairsG : List (Nat × Nat) := [(18, 22), (20, 22), (20, 52), (24, 56), (24, 88), (26, 30), (26, 58), (26, 90), (28, 30), (28, 60), (28, 92), (48, 52), (48, 56), (48, 112), (50, 54), (50, 58), (50, 114), (80, 88), (80, 112), (82, 86), (82, 90), (82, 114), (84, 86), (84, 92), (84, 116)]
set_option maxRecDepth 100000 in
def Sd17_16_r1sG : List Nat := [18, 20, 20, 24, 24, 26, 26, 26, 28, 28, 28, 48, 48, 48, 50, 50, 50, 80, 80, 82, 82, 82, 84, 84, 84]
set_option maxRecDepth 100000 in
def Sd17_16_r2sG : List Nat := [22, 22, 52, 56, 88, 30, 58, 90, 30, 60, 92, 52, 56, 112, 54, 58, 114, 88, 112, 86, 90, 114, 86, 92, 116]
def Sd17_16_mpG : Nat := 2 ^ 25 - 1
set_option maxRecDepth 100000 in
def Sd17_16_pool6G : List Nat := []
def Sd17_16_xsM : List Nat := roots_d17_16.map (· &&& dom_d17_16)
def Sd17_16_goalM : Nat := goalT &&& dom_d17_16
def Sd17_16_NN : Nat → Nat
  | 5 => 5
  | 6 => 1
  | _ => 0
def Sd17_16_dictT : Nat → List Nat
  | 0 => [(4919056694140731392 * 18446744073709551616 + 4919056694140731392), (5787125522518507520 * 18446744073709551616 + 5787125522518507520), (6124895494649937920 * 18446744073709551616 + 6124895494649937920), (6148820866244280320 * 18446744073709551616 + 6148820866244280320), (6148820867675914240 * 18446744073709551616 + 0), (6148820867675914240 * 18446744073709551616 + 6148820866244280320), (1431633920 * 18446744073709551616 + 1431633920), (6148820867675914240 * 18446744073709551616 + 6124895494649937920), 6148820867675914240]
  | _ => []
def Sd17_16_wireAt (i : Nat) : Nat := (Sd17_16_dictT (i / 64)).getD (i % 64) 0
def Sd17_16_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4, 5], [6, 0, 1, 2, 4], [0, 1, 2, 3, 4, 7], [6, 0, 1, 2, 3, 4], [8, 0, 1, 2, 3]]
  | _ => []
def Sd17_16_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4]]
  | _ => []
def Sd17_16_stT : Nat → Nat → List (List Nat)
  | 5 => Sd17_16_stT_L5
  | 6 => Sd17_16_stT_L6
  | _ => fun _ => []
def Sd17_16_SS (s j : Nat) : List Nat := ((Sd17_16_stT s (j / 64)).getD (j % 64) []).map Sd17_16_wireAt
def Sd17_16_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd17_16_SS s j).map (fun w => (w, projBit Sd17_16_r1sG w, projBit Sd17_16_r2sG w))
theorem Sd17_16_SD_eq (s j : Nat) :
    Sd17_16_SD s j = (Sd17_16_SS s j).map (fun w => (w, projBit Sd17_16_r1sG w, projBit Sd17_16_r2sG w)) := rfl
def Sd17_16_htAt (s i : Nat) : Nat := hk 0 (Sd17_16_SS s i)
def Sd17_16_BM : Nat → Nat
  | 5 => 8
  | 6 => 2
  | _ => 1
def Sd17_16_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 2, 2, 2, 3, 4, 5]
  | _ => []
def Sd17_16_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd17_16_btT : Nat → Nat → List Nat
  | 5 => Sd17_16_btT_L5
  | 6 => Sd17_16_btT_L6
  | _ => fun _ => []
def Sd17_16_btAt (s b : Nat) : Nat := (Sd17_16_btT s (b / 64)).getD (b % 64) 0
def Sd17_16_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd17_16_htAt s) (Sd17_16_NN s) h1 4 (Sd17_16_btAt s (h1 % Sd17_16_BM s))
def Sd17_16_idx (s : Nat) (zs : List Nat) : Nat := Sd17_16_idxH s (hk 0 zs)
def Sd17_16_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (4, 0), (3, 0), (1, 0), (2, 0)]
  | _ => []
def Sd17_16_CM : Nat → Nat
  | 4 => 3
  | 5 => 11
  | _ => 1
def Sd17_16_cpT_L4 : Nat → List Nat
  | 0 => [66571987386370, 19415115956224, 35716182704129, 61970590203906, 92335758901248]
  | _ => []
def Sd17_16_cpT_L5 : Nat → List Nat
  | 0 => [42137616387, 2013164011520, 25182479712256, 1110063775748, 14193742315521, 12538877968388, 15097402621956, 19391772753922, 2417219796994, 16990802739200, 18961829134336, 9678463893508, 24574418550784, 4976134717444, 10089745285120, 13603683827712, 19652842487812, 520062566400, 9160031666176, 22890153377792]
  | _ => []
def Sd17_16_cpT : Nat → Nat → List Nat
  | 4 => Sd17_16_cpT_L4
  | 5 => Sd17_16_cpT_L5
  | _ => fun _ => []
def Sd17_16_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 4, 5]
  | _ => []
def Sd17_16_cbT_L5 : Nat → List Nat
  | 0 => [0, 3, 5, 8, 9, 11, 11, 13, 17, 17, 20, 20]
  | _ => []
def Sd17_16_cbT : Nat → Nat → List Nat
  | 4 => Sd17_16_cbT_L4
  | 5 => Sd17_16_cbT_L5
  | _ => fun _ => []
def Sd17_16_cbAt (s b : Nat) : Nat := (Sd17_16_cbT s (b / 64)).getD (b % 64) 0
def Sd17_16_cpAt (s i : Nat) : Nat := (Sd17_16_cpT s (i / 64)).getD (i % 64) 0
def Sd17_16_cvAt (k : Nat) : Nat :=
  let e := (Sd17_16_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd17_16_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d19_16 roots_d19_16 5 s ws hint
  | 1 => checkCutEntry dom_d19_18 roots_d19_18 5 s ws hint
  | 2 => checkCutEntry dom_d23_16 roots_d23_16 4 s ws hint
  | 3 => checkCutEntry dom_d81_16 roots_d81_16 4 s ws hint
  | 4 => checkCutEntry dom_d25_16 roots_d25_16 4 s ws hint
  | _ => false
def Sd17_16_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd17_16_cpAt s) (fun k => Sd17_16_checkCutByIdx s ws (Sd17_16_cvAt k)) (h1 / Sd17_16_CM s) 12
    (Sd17_16_cbAt s (h1 % Sd17_16_CM s)) (Sd17_16_cbAt s (h1 % Sd17_16_CM s + 1))
def Sd17_16_cutHit (s : Nat) (ws : List Nat) : Bool := Sd17_16_cutHitH s (hk 0 ws) ws
theorem Sd17_16_cutHitH_sound {u ys} (h : Sd17_16_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d17_16 Sd17_16_goalM u ys := by
  unfold Sd17_16_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd17_16_checkCutByIdx u ys (Sd17_16_cvAt k) = true := hk1
  unfold Sd17_16_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_18 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d23_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d81_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d25_16 _ hc
  · contradiction
theorem Sd17_16_cutHit_sound {u ys} (h : Sd17_16_cutHit u ys = true) : ¬ RunD dom_d17_16 Sd17_16_goalM u ys := Sd17_16_cutHitH_sound h
def Sd17_16_symsG : List (List (Nat × Nat)) := []
theorem Sd17_16_symsG_ok : Sd17_16_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d17_16 == dom_d17_16) && (applyMoves ms Sd17_16_goalM == Sd17_16_goalM)) = true := by decide +kernel
def Sd17_16_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, 18374966859414961920, 56)]
set_option maxRecDepth 100000 in
def Sd17_16_xsG : List Nat := [(6124895494649937920 * 18446744073709551616 + 6124895494649937920), (6148820867675914240 * 18446744073709551616 + 0)]
def Sd17_16_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd17_16_symsG cz (hk 0 cz)
def Sd17_16_oriC (zs : List Nat) : List Nat := capply dom_d17_16 Sd17_16_goalM (csel (ckeys Sd17_16_xsG Sd17_16_goalM zs) Sd17_16_netG) zs
def Sd17_16_ori (zs : List Nat) : List Nat := Sd17_16_oriP (Sd17_16_oriC zs)
theorem Sd17_16_ori_ok {u ys} (h : RunD dom_d17_16 Sd17_16_goalM u ys) : RunD dom_d17_16 Sd17_16_goalM u (Sd17_16_ori ys) :=
  pickMin_runD 0 (Sd17_16_oriC ys) (capply_runD (csel (ckeys Sd17_16_xsG Sd17_16_goalM ys) Sd17_16_netG) ys h) Sd17_16_symsG (Sd17_16_oriC ys) (hk 0 (Sd17_16_oriC ys)) Sd17_16_symsG_ok (capply_runD (csel (ckeys Sd17_16_xsG Sd17_16_goalM ys) Sd17_16_netG) ys h)
def Sd17_16_Z (s : Nat) := bar dom_d17_16 Sd17_16_goalM Sd17_16_pairsG Sd17_16_r1sG Sd17_16_r2sG Sd17_16_mpG Sd17_16_SD Sd17_16_SS Sd17_16_NN Sd17_16_htAt Sd17_16_idxH Sd17_16_ori 0 Sd17_16_pool6G Sd17_16_cutHitH s
theorem Sd17_16_z0 : ∀ i, 0 ≤ i → i < 0 → Sd17_16_Z 0 i = true := by omega
theorem Sd17_16_z1 : ∀ i, 0 ≤ i → i < 0 → Sd17_16_Z 1 i = true := by omega
theorem Sd17_16_z2 : ∀ i, 0 ≤ i → i < 0 → Sd17_16_Z 2 i = true := by omega
theorem Sd17_16_z3 : ∀ i, 0 ≤ i → i < 0 → Sd17_16_Z 3 i = true := by omega
theorem Sd17_16_z4 : ∀ i, 0 ≤ i → i < 0 → Sd17_16_Z 4 i = true := by omega
theorem Sd17_16_z5_0 : span (Sd17_16_Z 5) 4 0 = true := by decide +kernel
theorem Sd17_16_z5_1 : span (Sd17_16_Z 5) 1 4 = true := by decide +kernel
theorem Sd17_16_z5 : ∀ i, 0 ≤ i → i < 5 → Sd17_16_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd17_16_z5_0 i (by omega) (by omega) else span_ok Sd17_16_z5_1 i (by omega) (by omega))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd17_16_z6 : ∀ i, 0 ≤ i → i < 1 → Sd17_16_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd17_16_Z 6) 1 0 = true)
theorem Sd17_16_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd17_16_NN s, Sd17_16_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd17_16_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_16_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_16_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_16_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_16_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_16_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_16_z6 i (Nat.zero_le i) hi
def Sd17_16_RootG (s : Nat) : Bool :=
  scr dom_d17_16 Sd17_16_goalM s Sd17_16_pool6G Sd17_16_xsM || Sd17_16_cutHit s (Sd17_16_ori Sd17_16_xsM) || found Sd17_16_SS Sd17_16_NN Sd17_16_idx s (Sd17_16_ori Sd17_16_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd17_16_rootChecked : span Sd17_16_RootG 3 4 = true := by decide +kernel
theorem Sd17_16_proper_failG : ∀ zs ∈ Sd17_16_xsM.sublists, zs ≠ Sd17_16_xsM → unorientedCov Sd17_16_pairsG zs = false := by decide +kernel
theorem Sd17_16_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d17_16 Sd17_16_goalM s Sd17_16_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd17_16_rootChecked s hmin (by omega)
  unfold Sd17_16_RootG at hr
  rw [scr_no Sd17_16_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd17_16_cutHit_sound hcut (Sd17_16_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd17_16_SD_eq (by decide +kernel) Sd17_16_ori_ok Sd17_16_cutHitH_sound Sd17_16_checked s hs _ hf.1 (Run.perm hf.2 (Sd17_16_ori_ok h))
theorem Sd17_16_noCircuit : Lower dom_d17_16 roots_d17_16 goalT 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d17_16 goalT := by
    have h0 : isConstB dom_d17_16 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd17_16_xsM ∧ ws.Perm zs := by
    refine ⟨Sd17_16_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd17_16_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd17_16_xsM
  · subst heq; exact Sd17_16_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd17_16_pairsG (by decide +kernel) hrun'
    have hbad := Sd17_16_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d17_16 : Lower dom_d17_16 roots_d17_16 goalT 7 := Sd17_16_noCircuit

def dom_d1_0 : Nat := (6148914691236517205 * 18446744073709551616 + 6148914691236517205)
set_option maxRecDepth 100000 in
def roots_d1_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d1_0 : Lower dom_d1_0 roots_d1_0 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((6148820867675914240 * 18446744073709551616 + 6148820867675914240), 6, 22)] (by decide +kernel) (by decide +kernel) low_d17_16

def dom_d23_19 : Nat := (578712552251850752 * 18446744073709551616 + 578712552251850752)
set_option maxRecDepth 100000 in
def roots_d23_19 : List Nat := [xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd23_19_pairsG : List (Nat × Nat) := [(27, 59), (27, 91), (51, 59), (51, 115), (83, 91), (83, 115)]
set_option maxRecDepth 100000 in
def Sd23_19_r1sG : List Nat := [27, 27, 51, 51, 83, 83]
set_option maxRecDepth 100000 in
def Sd23_19_r2sG : List Nat := [59, 91, 59, 115, 91, 115]
def Sd23_19_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd23_19_pool6G : List Nat := []
def Sd23_19_xsM : List Nat := roots_d23_19.map (· &&& dom_d23_19)
def Sd23_19_goalM : Nat := goalT &&& dom_d23_19
def Sd23_19_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd23_19_dictT : Nat → List Nat
  | 0 => [(576460752437641216 * 18446744073709551616 + 576460752437641216), (578712552117108736 * 18446744073709551616 + 578712552117108736), (578712552251850752 * 18446744073709551616 + 0)]
  | _ => []
def Sd23_19_wireAt (i : Nat) : Nat := (Sd23_19_dictT (i / 64)).getD (i % 64) 0
def Sd23_19_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd23_19_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd23_19_stT : Nat → Nat → List (List Nat)
  | 2 => Sd23_19_stT_L2
  | 3 => Sd23_19_stT_L3
  | _ => fun _ => []
def Sd23_19_SS (s j : Nat) : List Nat := ((Sd23_19_stT s (j / 64)).getD (j % 64) []).map Sd23_19_wireAt
def Sd23_19_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd23_19_SS s j).map (fun w => (w, projBit Sd23_19_r1sG w, projBit Sd23_19_r2sG w))
theorem Sd23_19_SD_eq (s j : Nat) :
    Sd23_19_SD s j = (Sd23_19_SS s j).map (fun w => (w, projBit Sd23_19_r1sG w, projBit Sd23_19_r2sG w)) := rfl
def Sd23_19_htAt (s i : Nat) : Nat := hk 0 (Sd23_19_SS s i)
def Sd23_19_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd23_19_btT_L2 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd23_19_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd23_19_btT : Nat → Nat → List Nat
  | 2 => Sd23_19_btT_L2
  | 3 => Sd23_19_btT_L3
  | _ => fun _ => []
def Sd23_19_btAt (s b : Nat) : Nat := (Sd23_19_btT s (b / 64)).getD (b % 64) 0
def Sd23_19_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd23_19_htAt s) (Sd23_19_NN s) h1 4 (Sd23_19_btAt s (h1 % Sd23_19_BM s))
def Sd23_19_idx (s : Nat) (zs : List Nat) : Nat := Sd23_19_idxH s (hk 0 zs)
def Sd23_19_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd23_19_CM : Nat → Nat
  | _ => 1
def Sd23_19_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd23_19_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd23_19_cbAt (s b : Nat) : Nat := (Sd23_19_cbT s (b / 64)).getD (b % 64) 0
def Sd23_19_cpAt (s i : Nat) : Nat := (Sd23_19_cpT s (i / 64)).getD (i % 64) 0
def Sd23_19_cvAt (k : Nat) : Nat :=
  let e := (Sd23_19_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd23_19_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd23_19_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd23_19_cpAt s) (fun k => Sd23_19_checkCutByIdx s ws (Sd23_19_cvAt k)) (h1 / Sd23_19_CM s) 12
    (Sd23_19_cbAt s (h1 % Sd23_19_CM s)) (Sd23_19_cbAt s (h1 % Sd23_19_CM s + 1))
def Sd23_19_cutHit (s : Nat) (ws : List Nat) : Bool := Sd23_19_cutHitH s (hk 0 ws) ws
theorem Sd23_19_cutHitH_sound {u ys} (h : Sd23_19_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d23_19 Sd23_19_goalM u ys := by
  unfold Sd23_19_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd23_19_checkCutByIdx u ys (Sd23_19_cvAt k) = true := hk1
  unfold Sd23_19_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd23_19_cutHit_sound {u ys} (h : Sd23_19_cutHit u ys = true) : ¬ RunD dom_d23_19 Sd23_19_goalM u ys := Sd23_19_cutHitH_sound h
def Sd23_19_symsG : List (List (Nat × Nat)) := []
theorem Sd23_19_symsG_ok : Sd23_19_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d23_19 == dom_d23_19) && (applyMoves ms Sd23_19_goalM == Sd23_19_goalM)) = true := by decide +kernel
def Sd23_19_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (4278255360 * 18446744073709551616 + 4278255360), 24), (1, 2, 18446744069414584320, 32), (0, 1, (4278255360 * 18446744073709551616 + 4278255360), 24)]
set_option maxRecDepth 100000 in
def Sd23_19_xsG : List Nat := [(576460752437641216 * 18446744073709551616 + 576460752437641216), (578712552117108736 * 18446744073709551616 + 578712552117108736), (578712552251850752 * 18446744073709551616 + 0)]
def Sd23_19_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd23_19_symsG cz (hk 0 cz)
def Sd23_19_oriC (zs : List Nat) : List Nat := capply dom_d23_19 Sd23_19_goalM (csel (ckeys Sd23_19_xsG Sd23_19_goalM zs) Sd23_19_netG) zs
def Sd23_19_ori (zs : List Nat) : List Nat := Sd23_19_oriP (Sd23_19_oriC zs)
theorem Sd23_19_ori_ok {u ys} (h : RunD dom_d23_19 Sd23_19_goalM u ys) : RunD dom_d23_19 Sd23_19_goalM u (Sd23_19_ori ys) :=
  pickMin_runD 0 (Sd23_19_oriC ys) (capply_runD (csel (ckeys Sd23_19_xsG Sd23_19_goalM ys) Sd23_19_netG) ys h) Sd23_19_symsG (Sd23_19_oriC ys) (hk 0 (Sd23_19_oriC ys)) Sd23_19_symsG_ok (capply_runD (csel (ckeys Sd23_19_xsG Sd23_19_goalM ys) Sd23_19_netG) ys h)
def Sd23_19_Z (s : Nat) := bar dom_d23_19 Sd23_19_goalM Sd23_19_pairsG Sd23_19_r1sG Sd23_19_r2sG Sd23_19_mpG Sd23_19_SD Sd23_19_SS Sd23_19_NN Sd23_19_htAt Sd23_19_idxH Sd23_19_ori 0 Sd23_19_pool6G Sd23_19_cutHitH s
theorem Sd23_19_z0 : ∀ i, 0 ≤ i → i < 0 → Sd23_19_Z 0 i = true := by omega
theorem Sd23_19_z1 : ∀ i, 0 ≤ i → i < 0 → Sd23_19_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd23_19_z2 : ∀ i, 0 ≤ i → i < 1 → Sd23_19_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd23_19_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd23_19_z3 : ∀ i, 0 ≤ i → i < 1 → Sd23_19_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd23_19_Z 3) 1 0 = true)
theorem Sd23_19_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd23_19_NN s, Sd23_19_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd23_19_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd23_19_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd23_19_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd23_19_z3 i (Nat.zero_le i) hi
def Sd23_19_RootG (s : Nat) : Bool :=
  scr dom_d23_19 Sd23_19_goalM s Sd23_19_pool6G Sd23_19_xsM || Sd23_19_cutHit s (Sd23_19_ori Sd23_19_xsM) || found Sd23_19_SS Sd23_19_NN Sd23_19_idx s (Sd23_19_ori Sd23_19_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd23_19_rootChecked : span Sd23_19_RootG 2 2 = true := by decide +kernel
theorem Sd23_19_proper_failG : ∀ zs ∈ Sd23_19_xsM.sublists, zs ≠ Sd23_19_xsM → unorientedCov Sd23_19_pairsG zs = false := by decide +kernel
theorem Sd23_19_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d23_19 Sd23_19_goalM s Sd23_19_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd23_19_rootChecked s hmin (by omega)
  unfold Sd23_19_RootG at hr
  rw [scr_no Sd23_19_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd23_19_cutHit_sound hcut (Sd23_19_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd23_19_SD_eq (by decide +kernel) Sd23_19_ori_ok Sd23_19_cutHitH_sound Sd23_19_checked s hs _ hf.1 (Run.perm hf.2 (Sd23_19_ori_ok h))
theorem Sd23_19_noCircuit : Lower dom_d23_19 roots_d23_19 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d23_19 goalT := by
    have h0 : isConstB dom_d23_19 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd23_19_xsM ∧ ws.Perm zs := by
    refine ⟨Sd23_19_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd23_19_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd23_19_xsM
  · subst heq; exact Sd23_19_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd23_19_pairsG (by decide +kernel) hrun'
    have hbad := Sd23_19_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d23_19 : Lower dom_d23_19 roots_d23_19 goalT 4 := Sd23_19_noCircuit

def dom_d7_3 : Nat := (578721382704613384 * 18446744073709551616 + 578721382704613384)
set_option maxRecDepth 100000 in
def roots_d7_3 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_3 : Lower dom_d7_3 roots_d7_3 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((578712552251850752 * 18446744073709551616 + 578712552251850752), 43, 59)] (by decide +kernel) (by decide +kernel) low_d23_19

def dom_d35_3 : Nat := (2290649224 * 18446744073709551616 + 2290649224)
set_option maxRecDepth 100000 in
def roots_d35_3 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def Sd35_3_pairsG : List (Nat × Nat) := [(7, 23), (7, 71), (11, 75), (15, 31), (15, 79), (19, 23), (27, 31), (27, 91), (67, 71), (67, 75), (83, 87), (83, 91)]
set_option maxRecDepth 100000 in
def Sd35_3_r1sG : List Nat := [7, 7, 11, 15, 15, 19, 27, 27, 67, 67, 83, 83]
set_option maxRecDepth 100000 in
def Sd35_3_r2sG : List Nat := [23, 71, 75, 31, 79, 23, 31, 91, 71, 75, 87, 91]
def Sd35_3_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd35_3_pool6G : List Nat := []
def Sd35_3_xsM : List Nat := roots_d35_3.map (· &&& dom_d35_3)
def Sd35_3_goalM : Nat := goalT &&& dom_d35_3
def Sd35_3_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd35_3_dictT : Nat → List Nat
  | 0 => [(2155905152 * 18446744073709551616 + 2155905152), (2281736192 * 18446744073709551616 + 2281736192), (2290614272 * 18446744073709551616 + 2290614272), (2290649224 * 18446744073709551616 + 0)]
  | _ => []
def Sd35_3_wireAt (i : Nat) : Nat := (Sd35_3_dictT (i / 64)).getD (i % 64) 0
def Sd35_3_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd35_3_stT : Nat → Nat → List (List Nat)
  | 3 => Sd35_3_stT_L3
  | _ => fun _ => []
def Sd35_3_SS (s j : Nat) : List Nat := ((Sd35_3_stT s (j / 64)).getD (j % 64) []).map Sd35_3_wireAt
def Sd35_3_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd35_3_SS s j).map (fun w => (w, projBit Sd35_3_r1sG w, projBit Sd35_3_r2sG w))
theorem Sd35_3_SD_eq (s j : Nat) :
    Sd35_3_SD s j = (Sd35_3_SS s j).map (fun w => (w, projBit Sd35_3_r1sG w, projBit Sd35_3_r2sG w)) := rfl
def Sd35_3_htAt (s i : Nat) : Nat := hk 0 (Sd35_3_SS s i)
def Sd35_3_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd35_3_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd35_3_btT : Nat → Nat → List Nat
  | 3 => Sd35_3_btT_L3
  | _ => fun _ => []
def Sd35_3_btAt (s b : Nat) : Nat := (Sd35_3_btT s (b / 64)).getD (b % 64) 0
def Sd35_3_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd35_3_htAt s) (Sd35_3_NN s) h1 4 (Sd35_3_btAt s (h1 % Sd35_3_BM s))
def Sd35_3_idx (s : Nat) (zs : List Nat) : Nat := Sd35_3_idxH s (hk 0 zs)
def Sd35_3_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd35_3_CM : Nat → Nat
  | _ => 1
def Sd35_3_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd35_3_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd35_3_cbAt (s b : Nat) : Nat := (Sd35_3_cbT s (b / 64)).getD (b % 64) 0
def Sd35_3_cpAt (s i : Nat) : Nat := (Sd35_3_cpT s (i / 64)).getD (i % 64) 0
def Sd35_3_cvAt (k : Nat) : Nat :=
  let e := (Sd35_3_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd35_3_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd35_3_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd35_3_cpAt s) (fun k => Sd35_3_checkCutByIdx s ws (Sd35_3_cvAt k)) (h1 / Sd35_3_CM s) 12
    (Sd35_3_cbAt s (h1 % Sd35_3_CM s)) (Sd35_3_cbAt s (h1 % Sd35_3_CM s + 1))
def Sd35_3_cutHit (s : Nat) (ws : List Nat) : Bool := Sd35_3_cutHitH s (hk 0 ws) ws
theorem Sd35_3_cutHitH_sound {u ys} (h : Sd35_3_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d35_3 Sd35_3_goalM u ys := by
  unfold Sd35_3_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd35_3_checkCutByIdx u ys (Sd35_3_cvAt k) = true := hk1
  unfold Sd35_3_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd35_3_cutHit_sound {u ys} (h : Sd35_3_cutHit u ys = true) : ¬ RunD dom_d35_3 Sd35_3_goalM u ys := Sd35_3_cutHitH_sound h
def Sd35_3_symsG : List (List (Nat × Nat)) := [[(17361641481138401520, 60), ((280375465148160 * 18446744073709551616 + 280375465148160), 8)]]
theorem Sd35_3_symsG_ok : Sd35_3_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d35_3 == dom_d35_3) && (applyMoves ms Sd35_3_goalM == Sd35_3_goalM)) = true := by decide +kernel
def Sd35_3_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd35_3_xsG : List Nat := []
def Sd35_3_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd35_3_symsG cz (hk 0 cz)
def Sd35_3_oriC (zs : List Nat) : List Nat := capply dom_d35_3 Sd35_3_goalM (csel (ckeys Sd35_3_xsG Sd35_3_goalM zs) Sd35_3_netG) zs
def Sd35_3_ori (zs : List Nat) : List Nat := Sd35_3_oriP (Sd35_3_oriC zs)
theorem Sd35_3_ori_ok {u ys} (h : RunD dom_d35_3 Sd35_3_goalM u ys) : RunD dom_d35_3 Sd35_3_goalM u (Sd35_3_ori ys) :=
  pickMin_runD 0 (Sd35_3_oriC ys) (capply_runD (csel (ckeys Sd35_3_xsG Sd35_3_goalM ys) Sd35_3_netG) ys h) Sd35_3_symsG (Sd35_3_oriC ys) (hk 0 (Sd35_3_oriC ys)) Sd35_3_symsG_ok (capply_runD (csel (ckeys Sd35_3_xsG Sd35_3_goalM ys) Sd35_3_netG) ys h)
def Sd35_3_Z (s : Nat) := bar dom_d35_3 Sd35_3_goalM Sd35_3_pairsG Sd35_3_r1sG Sd35_3_r2sG Sd35_3_mpG Sd35_3_SD Sd35_3_SS Sd35_3_NN Sd35_3_htAt Sd35_3_idxH Sd35_3_ori 0 Sd35_3_pool6G Sd35_3_cutHitH s
theorem Sd35_3_z0 : ∀ i, 0 ≤ i → i < 0 → Sd35_3_Z 0 i = true := by omega
theorem Sd35_3_z1 : ∀ i, 0 ≤ i → i < 0 → Sd35_3_Z 1 i = true := by omega
theorem Sd35_3_z2 : ∀ i, 0 ≤ i → i < 0 → Sd35_3_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd35_3_z3 : ∀ i, 0 ≤ i → i < 1 → Sd35_3_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd35_3_Z 3) 1 0 = true)
theorem Sd35_3_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd35_3_NN s, Sd35_3_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd35_3_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd35_3_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd35_3_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd35_3_z3 i (Nat.zero_le i) hi
def Sd35_3_RootG (s : Nat) : Bool :=
  scr dom_d35_3 Sd35_3_goalM s Sd35_3_pool6G Sd35_3_xsM || Sd35_3_cutHit s (Sd35_3_ori Sd35_3_xsM) || found Sd35_3_SS Sd35_3_NN Sd35_3_idx s (Sd35_3_ori Sd35_3_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd35_3_rootChecked : span Sd35_3_RootG 1 3 = true := by decide +kernel
theorem Sd35_3_proper_failG : ∀ zs ∈ Sd35_3_xsM.sublists, zs ≠ Sd35_3_xsM → unorientedCov Sd35_3_pairsG zs = false := by decide +kernel
theorem Sd35_3_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d35_3 Sd35_3_goalM s Sd35_3_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd35_3_rootChecked s hmin (by omega)
  unfold Sd35_3_RootG at hr
  rw [scr_no Sd35_3_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd35_3_cutHit_sound hcut (Sd35_3_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd35_3_SD_eq (by decide +kernel) Sd35_3_ori_ok Sd35_3_cutHitH_sound Sd35_3_checked s hs _ hf.1 (Run.perm hf.2 (Sd35_3_ori_ok h))
theorem Sd35_3_noCircuit : Lower dom_d35_3 roots_d35_3 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d35_3 goalT := by
    have h0 : isConstB dom_d35_3 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd35_3_xsM ∧ ws.Perm zs := by
    refine ⟨Sd35_3_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd35_3_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd35_3_xsM
  · subst heq; exact Sd35_3_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd35_3_pairsG (by decide +kernel) hrun'
    have hbad := Sd35_3_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d35_3 : Lower dom_d35_3 roots_d35_3 goalT 4 := Sd35_3_noCircuit

def dom_d19_19 : Nat := (9838113388281462784 * 18446744073709551616 + 9838113388281462784)
set_option maxRecDepth 100000 in
def roots_d19_19 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d19_19 : Lower dom_d19_19 roots_d19_19 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9259400836029612032 * 18446744073709551616 + 9259400836029612032), 19, 23)] (by decide +kernel) (by decide +kernel) low_d23_19

def dom_d11_3 : Nat := (38281180957114504 * 18446744073709551616 + 38281180957114504)
set_option maxRecDepth 100000 in
def roots_d11_3 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd11_3_pairsG : List (Nat × Nat) := [(7, 23), (7, 71), (19, 23), (35, 99), (39, 55), (39, 103), (51, 55), (51, 115), (67, 71), (67, 99), (83, 87), (83, 115)]
set_option maxRecDepth 100000 in
def Sd11_3_r1sG : List Nat := [7, 7, 19, 35, 39, 39, 51, 51, 67, 67, 83, 83]
set_option maxRecDepth 100000 in
def Sd11_3_r2sG : List Nat := [23, 71, 23, 99, 55, 103, 55, 115, 71, 99, 87, 115]
def Sd11_3_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd11_3_pool6G : List Nat := []
def Sd11_3_xsM : List Nat := roots_d11_3.map (· &&& dom_d11_3)
def Sd11_3_goalM : Nat := goalT &&& dom_d11_3
def Sd11_3_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd11_3_dictT : Nat → List Nat
  | 0 => [(36029346783166592 * 18446744073709551616 + 36029346783166592), (38280596841562112 * 18446744073709551616 + 38280596841562112), (38281180948201472 * 18446744073709551616 + 38281180948201472), (38281180957114504 * 18446744073709551616 + 0)]
  | _ => []
def Sd11_3_wireAt (i : Nat) : Nat := (Sd11_3_dictT (i / 64)).getD (i % 64) 0
def Sd11_3_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd11_3_stT : Nat → Nat → List (List Nat)
  | 3 => Sd11_3_stT_L3
  | _ => fun _ => []
def Sd11_3_SS (s j : Nat) : List Nat := ((Sd11_3_stT s (j / 64)).getD (j % 64) []).map Sd11_3_wireAt
def Sd11_3_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd11_3_SS s j).map (fun w => (w, projBit Sd11_3_r1sG w, projBit Sd11_3_r2sG w))
theorem Sd11_3_SD_eq (s j : Nat) :
    Sd11_3_SD s j = (Sd11_3_SS s j).map (fun w => (w, projBit Sd11_3_r1sG w, projBit Sd11_3_r2sG w)) := rfl
def Sd11_3_htAt (s i : Nat) : Nat := hk 0 (Sd11_3_SS s i)
def Sd11_3_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd11_3_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd11_3_btT : Nat → Nat → List Nat
  | 3 => Sd11_3_btT_L3
  | _ => fun _ => []
def Sd11_3_btAt (s b : Nat) : Nat := (Sd11_3_btT s (b / 64)).getD (b % 64) 0
def Sd11_3_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd11_3_htAt s) (Sd11_3_NN s) h1 4 (Sd11_3_btAt s (h1 % Sd11_3_BM s))
def Sd11_3_idx (s : Nat) (zs : List Nat) : Nat := Sd11_3_idxH s (hk 0 zs)
def Sd11_3_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd11_3_CM : Nat → Nat
  | _ => 1
def Sd11_3_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd11_3_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd11_3_cbAt (s b : Nat) : Nat := (Sd11_3_cbT s (b / 64)).getD (b % 64) 0
def Sd11_3_cpAt (s i : Nat) : Nat := (Sd11_3_cpT s (i / 64)).getD (i % 64) 0
def Sd11_3_cvAt (k : Nat) : Nat :=
  let e := (Sd11_3_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd11_3_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd11_3_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd11_3_cpAt s) (fun k => Sd11_3_checkCutByIdx s ws (Sd11_3_cvAt k)) (h1 / Sd11_3_CM s) 12
    (Sd11_3_cbAt s (h1 % Sd11_3_CM s)) (Sd11_3_cbAt s (h1 % Sd11_3_CM s + 1))
def Sd11_3_cutHit (s : Nat) (ws : List Nat) : Bool := Sd11_3_cutHitH s (hk 0 ws) ws
theorem Sd11_3_cutHitH_sound {u ys} (h : Sd11_3_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d11_3 Sd11_3_goalM u ys := by
  unfold Sd11_3_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd11_3_checkCutByIdx u ys (Sd11_3_cvAt k) = true := hk1
  unfold Sd11_3_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd11_3_cutHit_sound {u ys} (h : Sd11_3_cutHit u ys = true) : ¬ RunD dom_d11_3 Sd11_3_goalM u ys := Sd11_3_cutHitH_sound h
def Sd11_3_symsG : List (List (Nat × Nat)) := [[(17361641481138401520, 60), ((4294901760 * 18446744073709551616 + 4294901760), 16)]]
theorem Sd11_3_symsG_ok : Sd11_3_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d11_3 == dom_d11_3) && (applyMoves ms Sd11_3_goalM == Sd11_3_goalM)) = true := by decide +kernel
def Sd11_3_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd11_3_xsG : List Nat := []
def Sd11_3_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd11_3_symsG cz (hk 0 cz)
def Sd11_3_oriC (zs : List Nat) : List Nat := capply dom_d11_3 Sd11_3_goalM (csel (ckeys Sd11_3_xsG Sd11_3_goalM zs) Sd11_3_netG) zs
def Sd11_3_ori (zs : List Nat) : List Nat := Sd11_3_oriP (Sd11_3_oriC zs)
theorem Sd11_3_ori_ok {u ys} (h : RunD dom_d11_3 Sd11_3_goalM u ys) : RunD dom_d11_3 Sd11_3_goalM u (Sd11_3_ori ys) :=
  pickMin_runD 0 (Sd11_3_oriC ys) (capply_runD (csel (ckeys Sd11_3_xsG Sd11_3_goalM ys) Sd11_3_netG) ys h) Sd11_3_symsG (Sd11_3_oriC ys) (hk 0 (Sd11_3_oriC ys)) Sd11_3_symsG_ok (capply_runD (csel (ckeys Sd11_3_xsG Sd11_3_goalM ys) Sd11_3_netG) ys h)
def Sd11_3_Z (s : Nat) := bar dom_d11_3 Sd11_3_goalM Sd11_3_pairsG Sd11_3_r1sG Sd11_3_r2sG Sd11_3_mpG Sd11_3_SD Sd11_3_SS Sd11_3_NN Sd11_3_htAt Sd11_3_idxH Sd11_3_ori 0 Sd11_3_pool6G Sd11_3_cutHitH s
theorem Sd11_3_z0 : ∀ i, 0 ≤ i → i < 0 → Sd11_3_Z 0 i = true := by omega
theorem Sd11_3_z1 : ∀ i, 0 ≤ i → i < 0 → Sd11_3_Z 1 i = true := by omega
theorem Sd11_3_z2 : ∀ i, 0 ≤ i → i < 0 → Sd11_3_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd11_3_z3 : ∀ i, 0 ≤ i → i < 1 → Sd11_3_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd11_3_Z 3) 1 0 = true)
theorem Sd11_3_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd11_3_NN s, Sd11_3_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd11_3_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd11_3_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd11_3_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd11_3_z3 i (Nat.zero_le i) hi
def Sd11_3_RootG (s : Nat) : Bool :=
  scr dom_d11_3 Sd11_3_goalM s Sd11_3_pool6G Sd11_3_xsM || Sd11_3_cutHit s (Sd11_3_ori Sd11_3_xsM) || found Sd11_3_SS Sd11_3_NN Sd11_3_idx s (Sd11_3_ori Sd11_3_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd11_3_rootChecked : span Sd11_3_RootG 1 3 = true := by decide +kernel
theorem Sd11_3_proper_failG : ∀ zs ∈ Sd11_3_xsM.sublists, zs ≠ Sd11_3_xsM → unorientedCov Sd11_3_pairsG zs = false := by decide +kernel
theorem Sd11_3_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d11_3 Sd11_3_goalM s Sd11_3_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd11_3_rootChecked s hmin (by omega)
  unfold Sd11_3_RootG at hr
  rw [scr_no Sd11_3_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd11_3_cutHit_sound hcut (Sd11_3_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd11_3_SD_eq (by decide +kernel) Sd11_3_ori_ok Sd11_3_cutHitH_sound Sd11_3_checked s hs _ hf.1 (Run.perm hf.2 (Sd11_3_ori_ok h))
theorem Sd11_3_noCircuit : Lower dom_d11_3 roots_d11_3 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d11_3 goalT := by
    have h0 : isConstB dom_d11_3 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd11_3_xsM ∧ ws.Perm zs := by
    refine ⟨Sd11_3_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd11_3_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd11_3_xsM
  · subst heq; exact Sd11_3_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd11_3_pairsG (by decide +kernel) hrun'
    have hbad := Sd11_3_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d11_3 : Lower dom_d11_3 roots_d11_3 goalT 4 := Sd11_3_noCircuit

def dom_d3_3 : Nat := (9838263505978427528 * 18446744073709551616 + 9838263505978427528)
set_option maxRecDepth 100000 in
def roots_d3_3 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd3_3_pairsG : List (Nat × Nat) := [(7, 23), (7, 71), (11, 75), (15, 31), (15, 79), (19, 23), (27, 31), (27, 59), (27, 91), (35, 99), (39, 55), (39, 103), (43, 59), (43, 107), (47, 63), (47, 111), (51, 55), (51, 59), (51, 115), (67, 71), (67, 75), (67, 99), (83, 87), (83, 91), (83, 115)]
set_option maxRecDepth 100000 in
def Sd3_3_r1sG : List Nat := [7, 7, 11, 15, 15, 19, 27, 27, 27, 35, 39, 39, 43, 43, 47, 47, 51, 51, 51, 67, 67, 67, 83, 83, 83]
set_option maxRecDepth 100000 in
def Sd3_3_r2sG : List Nat := [23, 71, 75, 31, 79, 23, 31, 59, 91, 99, 55, 103, 59, 107, 63, 111, 55, 59, 115, 71, 75, 99, 87, 91, 115]
def Sd3_3_mpG : Nat := 2 ^ 25 - 1
set_option maxRecDepth 100000 in
def Sd3_3_pool6G : List Nat := []
def Sd3_3_xsM : List Nat := roots_d3_3.map (· &&& dom_d3_3)
def Sd3_3_goalM : Nat := goalT &&& dom_d3_3
def Sd3_3_NN : Nat → Nat
  | 4 => 1
  | 5 => 5
  | 6 => 1
  | _ => 0
def Sd3_3_dictT : Nat → List Nat
  | 0 => [9838113388281462784, (9259542123273814144 * 18446744073709551616 + 9259542123273814144), (9799982325021313024 * 18446744073709551616 + 9799982325021313024), (9838263503687778304 * 18446744073709551616 + 9838263503687778304), (9838263505978427528 * 18446744073709551616 + 0), 9838263505978427528, (9838113388281462784 * 18446744073709551616 + 9838113388281462784), (2290649224 * 18446744073709551616 + 2290649224), (9838263505978427528 * 18446744073709551616 + 9799982325021313024), (9838263505969514496 * 18446744073709551616 + 9838263505969514496)]
  | _ => []
def Sd3_3_wireAt (i : Nat) : Nat := (Sd3_3_dictT (i / 64)).getD (i % 64) 0
def Sd3_3_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4]]
  | _ => []
def Sd3_3_stT_L5 : Nat → List (List Nat)
  | 0 => [[5, 1, 2, 6, 3, 4], [7, 1, 2, 6, 4], [1, 2, 6, 3, 4, 8], [1, 2, 6, 3, 9, 4], [5, 1, 2, 6, 3]]
  | _ => []
def Sd3_3_stT_L6 : Nat → List (List Nat)
  | 0 => [[1, 2, 6, 3, 4]]
  | _ => []
def Sd3_3_stT : Nat → Nat → List (List Nat)
  | 4 => Sd3_3_stT_L4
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
  | 4 => 2
  | 5 => 8
  | 6 => 2
  | _ => 1
def Sd3_3_btT_L4 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd3_3_btT_L5 : Nat → List Nat
  | 0 => [0, 2, 4, 4, 4, 4, 5, 5]
  | _ => []
def Sd3_3_btT_L6 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd3_3_btT : Nat → Nat → List Nat
  | 4 => Sd3_3_btT_L4
  | 5 => Sd3_3_btT_L5
  | 6 => Sd3_3_btT_L6
  | _ => fun _ => []
def Sd3_3_btAt (s b : Nat) : Nat := (Sd3_3_btT s (b / 64)).getD (b % 64) 0
def Sd3_3_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd3_3_htAt s) (Sd3_3_NN s) h1 4 (Sd3_3_btAt s (h1 % Sd3_3_BM s))
def Sd3_3_idx (s : Nat) (zs : List Nat) : Nat := Sd3_3_idxH s (hk 0 zs)
def Sd3_3_hdT : Nat → List (Nat × Nat)
  | 0 => [(1, 0), (0, 0), (3, 0), (2, 0)]
  | _ => []
def Sd3_3_CM : Nat → Nat
  | 4 => 3
  | 5 => 11
  | _ => 1
def Sd3_3_cpT_L4 : Nat → List Nat
  | 0 => [60736844464130, 30456943869953, 92908770623488, 7822359199744]
  | _ => []
def Sd3_3_cpT_L5 : Nat → List Nat
  | 0 => [12544039518211, 4053761654785, 8100228431873, 9467167703043, 22155308367874, 8306439225345, 13603027484673, 19350583574529, 23531673944067, 17021062152192, 12801412497409, 20454802128899, 4780202786819, 6131770392579, 8979873267715, 3940723261441, 22310210240512, 134978535425, 11719406059521, 13547173117953]
  | _ => []
def Sd3_3_cpT : Nat → Nat → List Nat
  | 4 => Sd3_3_cpT_L4
  | 5 => Sd3_3_cpT_L5
  | _ => fun _ => []
def Sd3_3_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 3, 4]
  | _ => []
def Sd3_3_cbT_L5 : Nat → List Nat
  | 0 => [0, 1, 1, 5, 9, 10, 12, 15, 17, 18, 20, 20]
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
  | 1 => checkCutEntry dom_d35_3 roots_d35_3 4 s ws hint
  | 2 => checkCutEntry dom_d19_19 roots_d19_19 5 s ws hint
  | 3 => checkCutEntry dom_d11_3 roots_d11_3 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d35_3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_3 _ hc
  · contradiction
theorem Sd3_3_cutHit_sound {u ys} (h : Sd3_3_cutHit u ys = true) : ¬ RunD dom_d3_3 Sd3_3_goalM u ys := Sd3_3_cutHitH_sound h
def Sd3_3_symsG : List (List (Nat × Nat)) := []
theorem Sd3_3_symsG_ok : Sd3_3_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d3_3 == dom_d3_3) && (applyMoves ms Sd3_3_goalM == Sd3_3_goalM)) = true := by decide +kernel
def Sd3_3_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (4278255360 * 18446744073709551616 + 4278255360), 24)]
set_option maxRecDepth 100000 in
def Sd3_3_xsG : List Nat := [(9799982325021313024 * 18446744073709551616 + 9799982325021313024), (9838263503687778304 * 18446744073709551616 + 9838263503687778304)]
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd3_3_z4 : ∀ i, 0 ≤ i → i < 1 → Sd3_3_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd3_3_Z 4) 1 0 = true)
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
theorem Sd3_3_noCircuit : Lower dom_d3_3 roots_d3_3 goalT 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d3_3 goalT := by
    have h0 : isConstB dom_d3_3 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd3_3_xsM ∧ ws.Perm zs := by
    refine ⟨Sd3_3_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd3_3_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd3_3_xsM
  · subst heq; exact Sd3_3_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd3_3_pairsG (by decide +kernel) hrun'
    have hbad := Sd3_3_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d3_3 : Lower dom_d3_3 roots_d3_3 goalT 7 := Sd3_3_noCircuit

def dom_d1_1 : Nat := (12297829382473034410 * 18446744073709551616 + 12297829382473034410)
set_option maxRecDepth 100000 in
def roots_d1_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d1_1 : Lower dom_d1_1 roots_d1_1 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9838263505978427528 * 18446744073709551616 + 9838263505978427528), 21, 23)] (by decide +kernel) (by decide +kernel) low_d3_3

def dom_d2_2 : Nat := (14757395258967641292 * 18446744073709551616 + 14757395258967641292)
set_option maxRecDepth 100000 in
def roots_d2_2 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d2_2 : Lower dom_d2_2 roots_d2_2 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9838263505978427528 * 18446744073709551616 + 9838263505978427528), 70, 71)] (by decide +kernel) (by decide +kernel) low_d3_3

def dom_d7_4 : Nat := (1157442765409226768 * 18446744073709551616 + 1157442765409226768)
set_option maxRecDepth 100000 in
def roots_d7_4 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd7_4_pairsG : List (Nat × Nat) := [(12, 76), (20, 52), (28, 60), (28, 92), (36, 52), (36, 100), (44, 60), (44, 108), (68, 76), (68, 100), (84, 92), (84, 116)]
set_option maxRecDepth 100000 in
def Sd7_4_r1sG : List Nat := [12, 20, 28, 28, 36, 36, 44, 44, 68, 68, 84, 84]
set_option maxRecDepth 100000 in
def Sd7_4_r2sG : List Nat := [76, 52, 60, 92, 52, 100, 60, 108, 76, 100, 92, 116]
def Sd7_4_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd7_4_pool6G : List Nat := []
def Sd7_4_xsM : List Nat := roots_d7_4.map (· &&& dom_d7_4)
def Sd7_4_goalM : Nat := goalT &&& dom_d7_4
def Sd7_4_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd7_4_dictT : Nat → List Nat
  | 0 => [(1152939097061330944 * 18446744073709551616 + 1152939097061330944), (1157425104503701504 * 18446744073709551616 + 1157425104503701504), (1157442765139738624 * 18446744073709551616 + 1157442765139738624), (1157442765409226768 * 18446744073709551616 + 0)]
  | _ => []
def Sd7_4_wireAt (i : Nat) : Nat := (Sd7_4_dictT (i / 64)).getD (i % 64) 0
def Sd7_4_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd7_4_stT : Nat → Nat → List (List Nat)
  | 3 => Sd7_4_stT_L3
  | _ => fun _ => []
def Sd7_4_SS (s j : Nat) : List Nat := ((Sd7_4_stT s (j / 64)).getD (j % 64) []).map Sd7_4_wireAt
def Sd7_4_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd7_4_SS s j).map (fun w => (w, projBit Sd7_4_r1sG w, projBit Sd7_4_r2sG w))
theorem Sd7_4_SD_eq (s j : Nat) :
    Sd7_4_SD s j = (Sd7_4_SS s j).map (fun w => (w, projBit Sd7_4_r1sG w, projBit Sd7_4_r2sG w)) := rfl
def Sd7_4_htAt (s i : Nat) : Nat := hk 0 (Sd7_4_SS s i)
def Sd7_4_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd7_4_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd7_4_btT : Nat → Nat → List Nat
  | 3 => Sd7_4_btT_L3
  | _ => fun _ => []
def Sd7_4_btAt (s b : Nat) : Nat := (Sd7_4_btT s (b / 64)).getD (b % 64) 0
def Sd7_4_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd7_4_htAt s) (Sd7_4_NN s) h1 4 (Sd7_4_btAt s (h1 % Sd7_4_BM s))
def Sd7_4_idx (s : Nat) (zs : List Nat) : Nat := Sd7_4_idxH s (hk 0 zs)
def Sd7_4_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd7_4_CM : Nat → Nat
  | _ => 1
def Sd7_4_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd7_4_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd7_4_cbAt (s b : Nat) : Nat := (Sd7_4_cbT s (b / 64)).getD (b % 64) 0
def Sd7_4_cpAt (s i : Nat) : Nat := (Sd7_4_cpT s (i / 64)).getD (i % 64) 0
def Sd7_4_cvAt (k : Nat) : Nat :=
  let e := (Sd7_4_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd7_4_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd7_4_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd7_4_cpAt s) (fun k => Sd7_4_checkCutByIdx s ws (Sd7_4_cvAt k)) (h1 / Sd7_4_CM s) 12
    (Sd7_4_cbAt s (h1 % Sd7_4_CM s)) (Sd7_4_cbAt s (h1 % Sd7_4_CM s + 1))
def Sd7_4_cutHit (s : Nat) (ws : List Nat) : Bool := Sd7_4_cutHitH s (hk 0 ws) ws
theorem Sd7_4_cutHitH_sound {u ys} (h : Sd7_4_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d7_4 Sd7_4_goalM u ys := by
  unfold Sd7_4_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd7_4_checkCutByIdx u ys (Sd7_4_cvAt k) = true := hk1
  unfold Sd7_4_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd7_4_cutHit_sound {u ys} (h : Sd7_4_cutHit u ys = true) : ¬ RunD dom_d7_4 Sd7_4_goalM u ys := Sd7_4_cutHitH_sound h
def Sd7_4_symsG : List (List (Nat × Nat)) := [[((280375465148160 * 18446744073709551616 + 280375465148160), 8), (18446744069414584320, 32)]]
theorem Sd7_4_symsG_ok : Sd7_4_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d7_4 == dom_d7_4) && (applyMoves ms Sd7_4_goalM == Sd7_4_goalM)) = true := by decide +kernel
def Sd7_4_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd7_4_xsG : List Nat := []
def Sd7_4_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd7_4_symsG cz (hk 0 cz)
def Sd7_4_oriC (zs : List Nat) : List Nat := capply dom_d7_4 Sd7_4_goalM (csel (ckeys Sd7_4_xsG Sd7_4_goalM zs) Sd7_4_netG) zs
def Sd7_4_ori (zs : List Nat) : List Nat := Sd7_4_oriP (Sd7_4_oriC zs)
theorem Sd7_4_ori_ok {u ys} (h : RunD dom_d7_4 Sd7_4_goalM u ys) : RunD dom_d7_4 Sd7_4_goalM u (Sd7_4_ori ys) :=
  pickMin_runD 0 (Sd7_4_oriC ys) (capply_runD (csel (ckeys Sd7_4_xsG Sd7_4_goalM ys) Sd7_4_netG) ys h) Sd7_4_symsG (Sd7_4_oriC ys) (hk 0 (Sd7_4_oriC ys)) Sd7_4_symsG_ok (capply_runD (csel (ckeys Sd7_4_xsG Sd7_4_goalM ys) Sd7_4_netG) ys h)
def Sd7_4_Z (s : Nat) := bar dom_d7_4 Sd7_4_goalM Sd7_4_pairsG Sd7_4_r1sG Sd7_4_r2sG Sd7_4_mpG Sd7_4_SD Sd7_4_SS Sd7_4_NN Sd7_4_htAt Sd7_4_idxH Sd7_4_ori 0 Sd7_4_pool6G Sd7_4_cutHitH s
theorem Sd7_4_z0 : ∀ i, 0 ≤ i → i < 0 → Sd7_4_Z 0 i = true := by omega
theorem Sd7_4_z1 : ∀ i, 0 ≤ i → i < 0 → Sd7_4_Z 1 i = true := by omega
theorem Sd7_4_z2 : ∀ i, 0 ≤ i → i < 0 → Sd7_4_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd7_4_z3 : ∀ i, 0 ≤ i → i < 1 → Sd7_4_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd7_4_Z 3) 1 0 = true)
theorem Sd7_4_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd7_4_NN s, Sd7_4_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd7_4_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd7_4_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd7_4_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd7_4_z3 i (Nat.zero_le i) hi
def Sd7_4_RootG (s : Nat) : Bool :=
  scr dom_d7_4 Sd7_4_goalM s Sd7_4_pool6G Sd7_4_xsM || Sd7_4_cutHit s (Sd7_4_ori Sd7_4_xsM) || found Sd7_4_SS Sd7_4_NN Sd7_4_idx s (Sd7_4_ori Sd7_4_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd7_4_rootChecked : span Sd7_4_RootG 1 3 = true := by decide +kernel
theorem Sd7_4_proper_failG : ∀ zs ∈ Sd7_4_xsM.sublists, zs ≠ Sd7_4_xsM → unorientedCov Sd7_4_pairsG zs = false := by decide +kernel
theorem Sd7_4_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d7_4 Sd7_4_goalM s Sd7_4_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd7_4_rootChecked s hmin (by omega)
  unfold Sd7_4_RootG at hr
  rw [scr_no Sd7_4_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd7_4_cutHit_sound hcut (Sd7_4_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd7_4_SD_eq (by decide +kernel) Sd7_4_ori_ok Sd7_4_cutHitH_sound Sd7_4_checked s hs _ hf.1 (Run.perm hf.2 (Sd7_4_ori_ok h))
theorem Sd7_4_noCircuit : Lower dom_d7_4 roots_d7_4 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d7_4 goalT := by
    have h0 : isConstB dom_d7_4 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd7_4_xsM ∧ ws.Perm zs := by
    refine ⟨Sd7_4_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd7_4_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd7_4_xsM
  · subst heq; exact Sd7_4_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd7_4_pairsG (by decide +kernel) hrun'
    have hbad := Sd7_4_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d7_4 : Lower dom_d7_4 roots_d7_4 goalT 4 := Sd7_4_noCircuit

def dom_d5_4 : Nat := (5787213827046133840 * 18446744073709551616 + 5787213827046133840)
set_option maxRecDepth 100000 in
def roots_d5_4 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d5_4 : Lower dom_d5_4 roots_d5_4 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4629771061636907072 * 18446744073709551616 + 4629771061636907072), 20, 22)] (by decide +kernel) (by decide +kernel) low_d7_4

def dom_d7_5 : Nat := (2314885530818453536 * 18446744073709551616 + 2314885530818453536)
set_option maxRecDepth 100000 in
def roots_d7_5 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd7_5_pairsG : List (Nat × Nat) := [(13, 77), (21, 53), (29, 61), (29, 93), (37, 53), (37, 101), (45, 61), (45, 109), (69, 77), (69, 101), (85, 93), (85, 117)]
set_option maxRecDepth 100000 in
def Sd7_5_r1sG : List Nat := [13, 21, 29, 29, 37, 37, 45, 45, 69, 69, 85, 85]
set_option maxRecDepth 100000 in
def Sd7_5_r2sG : List Nat := [77, 53, 61, 93, 53, 101, 61, 109, 77, 101, 93, 117]
def Sd7_5_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd7_5_pool6G : List Nat := []
def Sd7_5_xsM : List Nat := roots_d7_5.map (· &&& dom_d7_5)
def Sd7_5_goalM : Nat := goalT &&& dom_d7_5
def Sd7_5_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd7_5_dictT : Nat → List Nat
  | 0 => [(2305878194122661888 * 18446744073709551616 + 2305878194122661888), (2314850209007403008 * 18446744073709551616 + 2314850209007403008), (2314885530279477248 * 18446744073709551616 + 2314885530279477248), (2314885530818453536 * 18446744073709551616 + 0)]
  | _ => []
def Sd7_5_wireAt (i : Nat) : Nat := (Sd7_5_dictT (i / 64)).getD (i % 64) 0
def Sd7_5_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd7_5_stT : Nat → Nat → List (List Nat)
  | 3 => Sd7_5_stT_L3
  | _ => fun _ => []
def Sd7_5_SS (s j : Nat) : List Nat := ((Sd7_5_stT s (j / 64)).getD (j % 64) []).map Sd7_5_wireAt
def Sd7_5_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd7_5_SS s j).map (fun w => (w, projBit Sd7_5_r1sG w, projBit Sd7_5_r2sG w))
theorem Sd7_5_SD_eq (s j : Nat) :
    Sd7_5_SD s j = (Sd7_5_SS s j).map (fun w => (w, projBit Sd7_5_r1sG w, projBit Sd7_5_r2sG w)) := rfl
def Sd7_5_htAt (s i : Nat) : Nat := hk 0 (Sd7_5_SS s i)
def Sd7_5_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd7_5_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd7_5_btT : Nat → Nat → List Nat
  | 3 => Sd7_5_btT_L3
  | _ => fun _ => []
def Sd7_5_btAt (s b : Nat) : Nat := (Sd7_5_btT s (b / 64)).getD (b % 64) 0
def Sd7_5_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd7_5_htAt s) (Sd7_5_NN s) h1 4 (Sd7_5_btAt s (h1 % Sd7_5_BM s))
def Sd7_5_idx (s : Nat) (zs : List Nat) : Nat := Sd7_5_idxH s (hk 0 zs)
def Sd7_5_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd7_5_CM : Nat → Nat
  | _ => 1
def Sd7_5_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd7_5_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd7_5_cbAt (s b : Nat) : Nat := (Sd7_5_cbT s (b / 64)).getD (b % 64) 0
def Sd7_5_cpAt (s i : Nat) : Nat := (Sd7_5_cpT s (i / 64)).getD (i % 64) 0
def Sd7_5_cvAt (k : Nat) : Nat :=
  let e := (Sd7_5_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd7_5_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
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
  · contradiction
theorem Sd7_5_cutHit_sound {u ys} (h : Sd7_5_cutHit u ys = true) : ¬ RunD dom_d7_5 Sd7_5_goalM u ys := Sd7_5_cutHitH_sound h
def Sd7_5_symsG : List (List (Nat × Nat)) := [[((280375465148160 * 18446744073709551616 + 280375465148160), 8), (18446744069414584320, 32)]]
theorem Sd7_5_symsG_ok : Sd7_5_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d7_5 == dom_d7_5) && (applyMoves ms Sd7_5_goalM == Sd7_5_goalM)) = true := by decide +kernel
def Sd7_5_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd7_5_xsG : List Nat := []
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
theorem Sd7_5_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd7_5_NN s, Sd7_5_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd7_5_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd7_5_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd7_5_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd7_5_z3 i (Nat.zero_le i) hi
def Sd7_5_RootG (s : Nat) : Bool :=
  scr dom_d7_5 Sd7_5_goalM s Sd7_5_pool6G Sd7_5_xsM || Sd7_5_cutHit s (Sd7_5_ori Sd7_5_xsM) || found Sd7_5_SS Sd7_5_NN Sd7_5_idx s (Sd7_5_ori Sd7_5_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd7_5_rootChecked : span Sd7_5_RootG 1 3 = true := by decide +kernel
theorem Sd7_5_proper_failG : ∀ zs ∈ Sd7_5_xsM.sublists, zs ≠ Sd7_5_xsM → unorientedCov Sd7_5_pairsG zs = false := by decide +kernel
theorem Sd7_5_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d7_5 Sd7_5_goalM s Sd7_5_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd7_5_rootChecked s hmin (by omega)
  unfold Sd7_5_RootG at hr
  rw [scr_no Sd7_5_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd7_5_cutHit_sound hcut (Sd7_5_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd7_5_SD_eq (by decide +kernel) Sd7_5_ori_ok Sd7_5_cutHitH_sound Sd7_5_checked s hs _ hf.1 (Run.perm hf.2 (Sd7_5_ori_ok h))
theorem Sd7_5_noCircuit : Lower dom_d7_5 roots_d7_5 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d7_5 goalT := by
    have h0 : isConstB dom_d7_5 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd7_5_xsM ∧ ws.Perm zs := by
    refine ⟨Sd7_5_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd7_5_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd7_5_xsM
  · subst heq; exact Sd7_5_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd7_5_pairsG (by decide +kernel) hrun'
    have hbad := Sd7_5_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d7_5 : Lower dom_d7_5 roots_d7_5 goalT 4 := Sd7_5_noCircuit

def dom_d5_5 : Nat := (11574427654092267680 * 18446744073709551616 + 11574427654092267680)
set_option maxRecDepth 100000 in
def roots_d5_5 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d5_5 : Lower dom_d5_5 roots_d5_5 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9259542123273814144 * 18446744073709551616 + 9259542123273814144), 21, 23)] (by decide +kernel) (by decide +kernel) low_d7_5

def dom_d37_5 : Nat := (2694881440 * 18446744073709551616 + 2694881440)
set_option maxRecDepth 100000 in
def roots_d37_5 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def Sd37_5_pairsG : List (Nat × Nat) := [(7, 23), (7, 71), (13, 77), (15, 31), (15, 79), (21, 23), (29, 31), (29, 93), (69, 71), (69, 77), (85, 87), (85, 93)]
set_option maxRecDepth 100000 in
def Sd37_5_r1sG : List Nat := [7, 7, 13, 15, 15, 21, 29, 29, 69, 69, 85, 85]
set_option maxRecDepth 100000 in
def Sd37_5_r2sG : List Nat := [23, 71, 77, 31, 79, 23, 31, 93, 71, 77, 87, 93]
def Sd37_5_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd37_5_pool6G : List Nat := []
def Sd37_5_xsM : List Nat := roots_d37_5.map (· &&& dom_d37_5)
def Sd37_5_goalM : Nat := goalT &&& dom_d37_5
def Sd37_5_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd37_5_dictT : Nat → List Nat
  | 0 => [(2155905152 * 18446744073709551616 + 2155905152), (2684395520 * 18446744073709551616 + 2684395520), (2694840320 * 18446744073709551616 + 2694840320), (2694881440 * 18446744073709551616 + 0)]
  | _ => []
def Sd37_5_wireAt (i : Nat) : Nat := (Sd37_5_dictT (i / 64)).getD (i % 64) 0
def Sd37_5_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd37_5_stT : Nat → Nat → List (List Nat)
  | 3 => Sd37_5_stT_L3
  | _ => fun _ => []
def Sd37_5_SS (s j : Nat) : List Nat := ((Sd37_5_stT s (j / 64)).getD (j % 64) []).map Sd37_5_wireAt
def Sd37_5_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd37_5_SS s j).map (fun w => (w, projBit Sd37_5_r1sG w, projBit Sd37_5_r2sG w))
theorem Sd37_5_SD_eq (s j : Nat) :
    Sd37_5_SD s j = (Sd37_5_SS s j).map (fun w => (w, projBit Sd37_5_r1sG w, projBit Sd37_5_r2sG w)) := rfl
def Sd37_5_htAt (s i : Nat) : Nat := hk 0 (Sd37_5_SS s i)
def Sd37_5_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd37_5_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd37_5_btT : Nat → Nat → List Nat
  | 3 => Sd37_5_btT_L3
  | _ => fun _ => []
def Sd37_5_btAt (s b : Nat) : Nat := (Sd37_5_btT s (b / 64)).getD (b % 64) 0
def Sd37_5_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd37_5_htAt s) (Sd37_5_NN s) h1 4 (Sd37_5_btAt s (h1 % Sd37_5_BM s))
def Sd37_5_idx (s : Nat) (zs : List Nat) : Nat := Sd37_5_idxH s (hk 0 zs)
def Sd37_5_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd37_5_CM : Nat → Nat
  | _ => 1
def Sd37_5_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd37_5_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd37_5_cbAt (s b : Nat) : Nat := (Sd37_5_cbT s (b / 64)).getD (b % 64) 0
def Sd37_5_cpAt (s i : Nat) : Nat := (Sd37_5_cpT s (i / 64)).getD (i % 64) 0
def Sd37_5_cvAt (k : Nat) : Nat :=
  let e := (Sd37_5_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd37_5_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd37_5_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd37_5_cpAt s) (fun k => Sd37_5_checkCutByIdx s ws (Sd37_5_cvAt k)) (h1 / Sd37_5_CM s) 12
    (Sd37_5_cbAt s (h1 % Sd37_5_CM s)) (Sd37_5_cbAt s (h1 % Sd37_5_CM s + 1))
def Sd37_5_cutHit (s : Nat) (ws : List Nat) : Bool := Sd37_5_cutHitH s (hk 0 ws) ws
theorem Sd37_5_cutHitH_sound {u ys} (h : Sd37_5_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d37_5 Sd37_5_goalM u ys := by
  unfold Sd37_5_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd37_5_checkCutByIdx u ys (Sd37_5_cvAt k) = true := hk1
  unfold Sd37_5_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd37_5_cutHit_sound {u ys} (h : Sd37_5_cutHit u ys = true) : ¬ RunD dom_d37_5 Sd37_5_goalM u ys := Sd37_5_cutHitH_sound h
def Sd37_5_symsG : List (List (Nat × Nat)) := [[(14757395258967641292, 62), ((280375465148160 * 18446744073709551616 + 280375465148160), 8)]]
theorem Sd37_5_symsG_ok : Sd37_5_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d37_5 == dom_d37_5) && (applyMoves ms Sd37_5_goalM == Sd37_5_goalM)) = true := by decide +kernel
def Sd37_5_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd37_5_xsG : List Nat := []
def Sd37_5_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd37_5_symsG cz (hk 0 cz)
def Sd37_5_oriC (zs : List Nat) : List Nat := capply dom_d37_5 Sd37_5_goalM (csel (ckeys Sd37_5_xsG Sd37_5_goalM zs) Sd37_5_netG) zs
def Sd37_5_ori (zs : List Nat) : List Nat := Sd37_5_oriP (Sd37_5_oriC zs)
theorem Sd37_5_ori_ok {u ys} (h : RunD dom_d37_5 Sd37_5_goalM u ys) : RunD dom_d37_5 Sd37_5_goalM u (Sd37_5_ori ys) :=
  pickMin_runD 0 (Sd37_5_oriC ys) (capply_runD (csel (ckeys Sd37_5_xsG Sd37_5_goalM ys) Sd37_5_netG) ys h) Sd37_5_symsG (Sd37_5_oriC ys) (hk 0 (Sd37_5_oriC ys)) Sd37_5_symsG_ok (capply_runD (csel (ckeys Sd37_5_xsG Sd37_5_goalM ys) Sd37_5_netG) ys h)
def Sd37_5_Z (s : Nat) := bar dom_d37_5 Sd37_5_goalM Sd37_5_pairsG Sd37_5_r1sG Sd37_5_r2sG Sd37_5_mpG Sd37_5_SD Sd37_5_SS Sd37_5_NN Sd37_5_htAt Sd37_5_idxH Sd37_5_ori 0 Sd37_5_pool6G Sd37_5_cutHitH s
theorem Sd37_5_z0 : ∀ i, 0 ≤ i → i < 0 → Sd37_5_Z 0 i = true := by omega
theorem Sd37_5_z1 : ∀ i, 0 ≤ i → i < 0 → Sd37_5_Z 1 i = true := by omega
theorem Sd37_5_z2 : ∀ i, 0 ≤ i → i < 0 → Sd37_5_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd37_5_z3 : ∀ i, 0 ≤ i → i < 1 → Sd37_5_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd37_5_Z 3) 1 0 = true)
theorem Sd37_5_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd37_5_NN s, Sd37_5_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd37_5_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd37_5_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd37_5_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd37_5_z3 i (Nat.zero_le i) hi
def Sd37_5_RootG (s : Nat) : Bool :=
  scr dom_d37_5 Sd37_5_goalM s Sd37_5_pool6G Sd37_5_xsM || Sd37_5_cutHit s (Sd37_5_ori Sd37_5_xsM) || found Sd37_5_SS Sd37_5_NN Sd37_5_idx s (Sd37_5_ori Sd37_5_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd37_5_rootChecked : span Sd37_5_RootG 1 3 = true := by decide +kernel
theorem Sd37_5_proper_failG : ∀ zs ∈ Sd37_5_xsM.sublists, zs ≠ Sd37_5_xsM → unorientedCov Sd37_5_pairsG zs = false := by decide +kernel
theorem Sd37_5_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d37_5 Sd37_5_goalM s Sd37_5_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd37_5_rootChecked s hmin (by omega)
  unfold Sd37_5_RootG at hr
  rw [scr_no Sd37_5_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd37_5_cutHit_sound hcut (Sd37_5_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd37_5_SD_eq (by decide +kernel) Sd37_5_ori_ok Sd37_5_cutHitH_sound Sd37_5_checked s hs _ hf.1 (Run.perm hf.2 (Sd37_5_ori_ok h))
theorem Sd37_5_noCircuit : Lower dom_d37_5 roots_d37_5 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d37_5 goalT := by
    have h0 : isConstB dom_d37_5 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd37_5_xsM ∧ ws.Perm zs := by
    refine ⟨Sd37_5_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd37_5_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd37_5_xsM
  · subst heq; exact Sd37_5_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd37_5_pairsG (by decide +kernel) hrun'
    have hbad := Sd37_5_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d37_5 : Lower dom_d37_5 roots_d37_5 goalT 4 := Sd37_5_noCircuit

def dom_d36_4 : Nat := (4042322160 * 18446744073709551616 + 4042322160)
set_option maxRecDepth 100000 in
def roots_d36_4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d36_4 : Lower dom_d36_4 roots_d36_4 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2694881440 * 18446744073709551616 + 2694881440), 70, 71)] (by decide +kernel) (by decide +kernel) low_d37_5

def dom_d13_4 : Nat := (22518341739479120 * 18446744073709551616 + 22518341739479120)
set_option maxRecDepth 100000 in
def roots_d13_4 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd13_4_pairsG : List (Nat × Nat) := [(6, 22), (20, 22), (20, 52), (36, 52), (36, 100), (38, 54), (38, 102), (68, 100), (70, 86), (70, 102), (84, 86), (84, 116)]
set_option maxRecDepth 100000 in
def Sd13_4_r1sG : List Nat := [6, 20, 20, 36, 36, 38, 38, 68, 70, 70, 84, 84]
set_option maxRecDepth 100000 in
def Sd13_4_r2sG : List Nat := [22, 22, 52, 52, 100, 54, 102, 100, 86, 102, 86, 116]
def Sd13_4_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd13_4_pool6G : List Nat := []
def Sd13_4_xsM : List Nat := roots_d13_4.map (· &&& dom_d13_4)
def Sd13_4_goalM : Nat := goalT &&& dom_d13_4
def Sd13_4_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd13_4_dictT : Nat → List Nat
  | 0 => [(18014673391583296 * 18446744073709551616 + 18014673391583296), (22517998142095360 * 18446744073709551616 + 22517998142095360), (22518341734236160 * 18446744073709551616 + 22518341734236160), (22518341739479120 * 18446744073709551616 + 0)]
  | _ => []
def Sd13_4_wireAt (i : Nat) : Nat := (Sd13_4_dictT (i / 64)).getD (i % 64) 0
def Sd13_4_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd13_4_stT : Nat → Nat → List (List Nat)
  | 3 => Sd13_4_stT_L3
  | _ => fun _ => []
def Sd13_4_SS (s j : Nat) : List Nat := ((Sd13_4_stT s (j / 64)).getD (j % 64) []).map Sd13_4_wireAt
def Sd13_4_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd13_4_SS s j).map (fun w => (w, projBit Sd13_4_r1sG w, projBit Sd13_4_r2sG w))
theorem Sd13_4_SD_eq (s j : Nat) :
    Sd13_4_SD s j = (Sd13_4_SS s j).map (fun w => (w, projBit Sd13_4_r1sG w, projBit Sd13_4_r2sG w)) := rfl
def Sd13_4_htAt (s i : Nat) : Nat := hk 0 (Sd13_4_SS s i)
def Sd13_4_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd13_4_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd13_4_btT : Nat → Nat → List Nat
  | 3 => Sd13_4_btT_L3
  | _ => fun _ => []
def Sd13_4_btAt (s b : Nat) : Nat := (Sd13_4_btT s (b / 64)).getD (b % 64) 0
def Sd13_4_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd13_4_htAt s) (Sd13_4_NN s) h1 4 (Sd13_4_btAt s (h1 % Sd13_4_BM s))
def Sd13_4_idx (s : Nat) (zs : List Nat) : Nat := Sd13_4_idxH s (hk 0 zs)
def Sd13_4_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd13_4_CM : Nat → Nat
  | _ => 1
def Sd13_4_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd13_4_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd13_4_cbAt (s b : Nat) : Nat := (Sd13_4_cbT s (b / 64)).getD (b % 64) 0
def Sd13_4_cpAt (s i : Nat) : Nat := (Sd13_4_cpT s (i / 64)).getD (i % 64) 0
def Sd13_4_cvAt (k : Nat) : Nat :=
  let e := (Sd13_4_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd13_4_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd13_4_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd13_4_cpAt s) (fun k => Sd13_4_checkCutByIdx s ws (Sd13_4_cvAt k)) (h1 / Sd13_4_CM s) 12
    (Sd13_4_cbAt s (h1 % Sd13_4_CM s)) (Sd13_4_cbAt s (h1 % Sd13_4_CM s + 1))
def Sd13_4_cutHit (s : Nat) (ws : List Nat) : Bool := Sd13_4_cutHitH s (hk 0 ws) ws
theorem Sd13_4_cutHitH_sound {u ys} (h : Sd13_4_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d13_4 Sd13_4_goalM u ys := by
  unfold Sd13_4_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd13_4_checkCutByIdx u ys (Sd13_4_cvAt k) = true := hk1
  unfold Sd13_4_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd13_4_cutHit_sound {u ys} (h : Sd13_4_cutHit u ys = true) : ¬ RunD dom_d13_4 Sd13_4_goalM u ys := Sd13_4_cutHitH_sound h
def Sd13_4_symsG : List (List (Nat × Nat)) := [[(14757395258967641292, 62), ((4294901760 * 18446744073709551616 + 4294901760), 16)]]
theorem Sd13_4_symsG_ok : Sd13_4_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d13_4 == dom_d13_4) && (applyMoves ms Sd13_4_goalM == Sd13_4_goalM)) = true := by decide +kernel
def Sd13_4_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd13_4_xsG : List Nat := []
def Sd13_4_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd13_4_symsG cz (hk 0 cz)
def Sd13_4_oriC (zs : List Nat) : List Nat := capply dom_d13_4 Sd13_4_goalM (csel (ckeys Sd13_4_xsG Sd13_4_goalM zs) Sd13_4_netG) zs
def Sd13_4_ori (zs : List Nat) : List Nat := Sd13_4_oriP (Sd13_4_oriC zs)
theorem Sd13_4_ori_ok {u ys} (h : RunD dom_d13_4 Sd13_4_goalM u ys) : RunD dom_d13_4 Sd13_4_goalM u (Sd13_4_ori ys) :=
  pickMin_runD 0 (Sd13_4_oriC ys) (capply_runD (csel (ckeys Sd13_4_xsG Sd13_4_goalM ys) Sd13_4_netG) ys h) Sd13_4_symsG (Sd13_4_oriC ys) (hk 0 (Sd13_4_oriC ys)) Sd13_4_symsG_ok (capply_runD (csel (ckeys Sd13_4_xsG Sd13_4_goalM ys) Sd13_4_netG) ys h)
def Sd13_4_Z (s : Nat) := bar dom_d13_4 Sd13_4_goalM Sd13_4_pairsG Sd13_4_r1sG Sd13_4_r2sG Sd13_4_mpG Sd13_4_SD Sd13_4_SS Sd13_4_NN Sd13_4_htAt Sd13_4_idxH Sd13_4_ori 0 Sd13_4_pool6G Sd13_4_cutHitH s
theorem Sd13_4_z0 : ∀ i, 0 ≤ i → i < 0 → Sd13_4_Z 0 i = true := by omega
theorem Sd13_4_z1 : ∀ i, 0 ≤ i → i < 0 → Sd13_4_Z 1 i = true := by omega
theorem Sd13_4_z2 : ∀ i, 0 ≤ i → i < 0 → Sd13_4_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd13_4_z3 : ∀ i, 0 ≤ i → i < 1 → Sd13_4_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd13_4_Z 3) 1 0 = true)
theorem Sd13_4_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd13_4_NN s, Sd13_4_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd13_4_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd13_4_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd13_4_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd13_4_z3 i (Nat.zero_le i) hi
def Sd13_4_RootG (s : Nat) : Bool :=
  scr dom_d13_4 Sd13_4_goalM s Sd13_4_pool6G Sd13_4_xsM || Sd13_4_cutHit s (Sd13_4_ori Sd13_4_xsM) || found Sd13_4_SS Sd13_4_NN Sd13_4_idx s (Sd13_4_ori Sd13_4_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd13_4_rootChecked : span Sd13_4_RootG 1 3 = true := by decide +kernel
theorem Sd13_4_proper_failG : ∀ zs ∈ Sd13_4_xsM.sublists, zs ≠ Sd13_4_xsM → unorientedCov Sd13_4_pairsG zs = false := by decide +kernel
theorem Sd13_4_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d13_4 Sd13_4_goalM s Sd13_4_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd13_4_rootChecked s hmin (by omega)
  unfold Sd13_4_RootG at hr
  rw [scr_no Sd13_4_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd13_4_cutHit_sound hcut (Sd13_4_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd13_4_SD_eq (by decide +kernel) Sd13_4_ori_ok Sd13_4_cutHitH_sound Sd13_4_checked s hs _ hf.1 (Run.perm hf.2 (Sd13_4_ori_ok h))
theorem Sd13_4_noCircuit : Lower dom_d13_4 roots_d13_4 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d13_4 goalT := by
    have h0 : isConstB dom_d13_4 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd13_4_xsM ∧ ws.Perm zs := by
    refine ⟨Sd13_4_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd13_4_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd13_4_xsM
  · subst heq; exact Sd13_4_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd13_4_pairsG (by decide +kernel) hrun'
    have hbad := Sd13_4_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d13_4 : Lower dom_d13_4 roots_d13_4 goalT 4 := Sd13_4_noCircuit

def dom_d12_4 : Nat := (67555025218437360 * 18446744073709551616 + 67555025218437360)
set_option maxRecDepth 100000 in
def roots_d12_4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d12_4 : Lower dom_d12_4 roots_d12_4 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((45036683478958240 * 18446744073709551616 + 45036683478958240), 70, 71)] (by decide +kernel) (by decide +kernel) low_d13_4

def dom_d4_4 : Nat := (17361641481138401520 * 18446744073709551616 + 17361641481138401520)
set_option maxRecDepth 100000 in
def roots_d4_4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd4_4_pairsG : List (Nat × Nat) := [(6, 22), (7, 23), (7, 71), (12, 76), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (20, 22), (20, 52), (21, 23), (21, 53), (28, 30), (28, 60), (28, 92), (29, 31), (29, 61), (29, 93), (36, 52), (36, 100), (37, 53), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (68, 76), (68, 100), (69, 71), (69, 77), (69, 101), (70, 71), (70, 78), (70, 86), (70, 102), (84, 86), (84, 92), (84, 116), (85, 87), (85, 93), (85, 117)]
set_option maxRecDepth 100000 in
def Sd4_4_r1sG : List Nat := [6, 7, 7, 12, 13, 14, 14, 15, 15, 20, 20, 21, 21, 28, 28, 28, 29, 29, 29, 36, 36, 37, 37, 38, 38, 39, 39, 44, 44, 45, 45, 46, 46, 47, 47, 68, 68, 69, 69, 69, 70, 70, 70, 70, 84, 84, 84, 85, 85, 85]
set_option maxRecDepth 100000 in
def Sd4_4_r2sG : List Nat := [22, 23, 71, 76, 77, 30, 78, 31, 79, 22, 52, 23, 53, 30, 60, 92, 31, 61, 93, 52, 100, 53, 101, 54, 102, 55, 103, 60, 108, 61, 109, 62, 110, 63, 111, 76, 100, 71, 77, 101, 71, 78, 86, 102, 86, 92, 116, 87, 93, 117]
def Sd4_4_mpG : Nat := 2 ^ 50 - 1
set_option maxRecDepth 100000 in
def Sd4_4_pool6G : List Nat := []
def Sd4_4_xsM : List Nat := roots_d4_4.map (· &&& dom_d4_4)
def Sd4_4_goalM : Nat := goalT &&& dom_d4_4
def Sd4_4_NN : Nat → Nat
  | 6 => 1
  | _ => 0
def Sd4_4_dictT : Nat → List Nat
  | 0 => [(11574427654092267680 * 18446744073709551616 + 11574427654092267680), (13889313184910721216 * 18446744073709551616 + 13889313184910721216), (17294086455919964160 * 18446744073709551616 + 17294086455919964160), (17361376567555522560 * 18446744073709551616 + 17361376567555522560), (17361641477096079360 * 18446744073709551616 + 17361641477096079360), (17361641481138401520 * 18446744073709551616 + 0)]
  | _ => []
def Sd4_4_wireAt (i : Nat) : Nat := (Sd4_4_dictT (i / 64)).getD (i % 64) 0
def Sd4_4_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4, 5]]
  | _ => []
def Sd4_4_stT : Nat → Nat → List (List Nat)
  | 6 => Sd4_4_stT_L6
  | _ => fun _ => []
def Sd4_4_SS (s j : Nat) : List Nat := ((Sd4_4_stT s (j / 64)).getD (j % 64) []).map Sd4_4_wireAt
def Sd4_4_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd4_4_SS s j).map (fun w => (w, projBit Sd4_4_r1sG w, projBit Sd4_4_r2sG w))
theorem Sd4_4_SD_eq (s j : Nat) :
    Sd4_4_SD s j = (Sd4_4_SS s j).map (fun w => (w, projBit Sd4_4_r1sG w, projBit Sd4_4_r2sG w)) := rfl
def Sd4_4_htAt (s i : Nat) : Nat := hk 0 (Sd4_4_SS s i)
def Sd4_4_BM : Nat → Nat
  | 6 => 2
  | _ => 1
def Sd4_4_btT_L6 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd4_4_btT : Nat → Nat → List Nat
  | 6 => Sd4_4_btT_L6
  | _ => fun _ => []
def Sd4_4_btAt (s b : Nat) : Nat := (Sd4_4_btT s (b / 64)).getD (b % 64) 0
def Sd4_4_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd4_4_htAt s) (Sd4_4_NN s) h1 4 (Sd4_4_btAt s (h1 % Sd4_4_BM s))
def Sd4_4_idx (s : Nat) (zs : List Nat) : Nat := Sd4_4_idxH s (hk 0 zs)
def Sd4_4_hdT : Nat → List (Nat × Nat)
  | 0 => [(1, 0), (0, 0), (3, 0), (2, 0)]
  | _ => []
def Sd4_4_CM : Nat → Nat
  | 5 => 5
  | _ => 1
def Sd4_4_cpT_L5 : Nat → List Nat
  | 0 => [16926068375554, 48592219668481, 37434880688128, 3190144172032, 12458092658689, 12628454146049, 22327335911424, 37244601040899, 19374081048579]
  | _ => []
def Sd4_4_cpT : Nat → Nat → List Nat
  | 5 => Sd4_4_cpT_L5
  | _ => fun _ => []
def Sd4_4_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 2, 3, 8, 9]
  | _ => []
def Sd4_4_cbT : Nat → Nat → List Nat
  | 5 => Sd4_4_cbT_L5
  | _ => fun _ => []
def Sd4_4_cbAt (s b : Nat) : Nat := (Sd4_4_cbT s (b / 64)).getD (b % 64) 0
def Sd4_4_cpAt (s i : Nat) : Nat := (Sd4_4_cpT s (i / 64)).getD (i % 64) 0
def Sd4_4_cvAt (k : Nat) : Nat :=
  let e := (Sd4_4_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd4_4_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d5_4 roots_d5_4 5 s ws hint
  | 1 => checkCutEntry dom_d5_5 roots_d5_5 5 s ws hint
  | 2 => checkCutEntry dom_d36_4 roots_d36_4 5 s ws hint
  | 3 => checkCutEntry dom_d12_4 roots_d12_4 5 s ws hint
  | _ => false
def Sd4_4_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd4_4_cpAt s) (fun k => Sd4_4_checkCutByIdx s ws (Sd4_4_cvAt k)) (h1 / Sd4_4_CM s) 12
    (Sd4_4_cbAt s (h1 % Sd4_4_CM s)) (Sd4_4_cbAt s (h1 % Sd4_4_CM s + 1))
def Sd4_4_cutHit (s : Nat) (ws : List Nat) : Bool := Sd4_4_cutHitH s (hk 0 ws) ws
theorem Sd4_4_cutHitH_sound {u ys} (h : Sd4_4_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d4_4 Sd4_4_goalM u ys := by
  unfold Sd4_4_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd4_4_checkCutByIdx u ys (Sd4_4_cvAt k) = true := hk1
  unfold Sd4_4_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_5 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d36_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d12_4 _ hc
  · contradiction
theorem Sd4_4_cutHit_sound {u ys} (h : Sd4_4_cutHit u ys = true) : ¬ RunD dom_d4_4 Sd4_4_goalM u ys := Sd4_4_cutHitH_sound h
def Sd4_4_symsG : List (List (Nat × Nat)) := []
theorem Sd4_4_symsG_ok : Sd4_4_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d4_4 == dom_d4_4) && (applyMoves ms Sd4_4_goalM == Sd4_4_goalM)) = true := by decide +kernel
def Sd4_4_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd4_4_xsG : List Nat := []
def Sd4_4_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd4_4_symsG cz (hk 0 cz)
def Sd4_4_oriC (zs : List Nat) : List Nat := capply dom_d4_4 Sd4_4_goalM (csel (ckeys Sd4_4_xsG Sd4_4_goalM zs) Sd4_4_netG) zs
def Sd4_4_ori (zs : List Nat) : List Nat := Sd4_4_oriP (Sd4_4_oriC zs)
theorem Sd4_4_ori_ok {u ys} (h : RunD dom_d4_4 Sd4_4_goalM u ys) : RunD dom_d4_4 Sd4_4_goalM u (Sd4_4_ori ys) :=
  pickMin_runD 0 (Sd4_4_oriC ys) (capply_runD (csel (ckeys Sd4_4_xsG Sd4_4_goalM ys) Sd4_4_netG) ys h) Sd4_4_symsG (Sd4_4_oriC ys) (hk 0 (Sd4_4_oriC ys)) Sd4_4_symsG_ok (capply_runD (csel (ckeys Sd4_4_xsG Sd4_4_goalM ys) Sd4_4_netG) ys h)
def Sd4_4_Z (s : Nat) := bar dom_d4_4 Sd4_4_goalM Sd4_4_pairsG Sd4_4_r1sG Sd4_4_r2sG Sd4_4_mpG Sd4_4_SD Sd4_4_SS Sd4_4_NN Sd4_4_htAt Sd4_4_idxH Sd4_4_ori 0 Sd4_4_pool6G Sd4_4_cutHitH s
theorem Sd4_4_z0 : ∀ i, 0 ≤ i → i < 0 → Sd4_4_Z 0 i = true := by omega
theorem Sd4_4_z1 : ∀ i, 0 ≤ i → i < 0 → Sd4_4_Z 1 i = true := by omega
theorem Sd4_4_z2 : ∀ i, 0 ≤ i → i < 0 → Sd4_4_Z 2 i = true := by omega
theorem Sd4_4_z3 : ∀ i, 0 ≤ i → i < 0 → Sd4_4_Z 3 i = true := by omega
theorem Sd4_4_z4 : ∀ i, 0 ≤ i → i < 0 → Sd4_4_Z 4 i = true := by omega
theorem Sd4_4_z5 : ∀ i, 0 ≤ i → i < 0 → Sd4_4_Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd4_4_z6 : ∀ i, 0 ≤ i → i < 1 → Sd4_4_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd4_4_Z 6) 1 0 = true)
theorem Sd4_4_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd4_4_NN s, Sd4_4_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd4_4_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_4_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_4_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_4_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_4_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_4_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_4_z6 i (Nat.zero_le i) hi
def Sd4_4_RootG (s : Nat) : Bool :=
  scr dom_d4_4 Sd4_4_goalM s Sd4_4_pool6G Sd4_4_xsM || Sd4_4_cutHit s (Sd4_4_ori Sd4_4_xsM) || found Sd4_4_SS Sd4_4_NN Sd4_4_idx s (Sd4_4_ori Sd4_4_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd4_4_rootChecked : span Sd4_4_RootG 2 5 = true := by decide +kernel
theorem Sd4_4_proper_failG : ∀ zs ∈ Sd4_4_xsM.sublists, zs ≠ Sd4_4_xsM → unorientedCov Sd4_4_pairsG zs = false := by decide +kernel
theorem Sd4_4_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d4_4 Sd4_4_goalM s Sd4_4_xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok Sd4_4_rootChecked s hmin (by omega)
  unfold Sd4_4_RootG at hr
  rw [scr_no Sd4_4_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd4_4_cutHit_sound hcut (Sd4_4_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd4_4_SD_eq (by decide +kernel) Sd4_4_ori_ok Sd4_4_cutHitH_sound Sd4_4_checked s hs _ hf.1 (Run.perm hf.2 (Sd4_4_ori_ok h))
theorem Sd4_4_noCircuit : Lower dom_d4_4 roots_d4_4 goalT 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d4_4 goalT := by
    have h0 : isConstB dom_d4_4 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd4_4_xsM ∧ ws.Perm zs := by
    refine ⟨Sd4_4_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd4_4_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd4_4_xsM
  · subst heq; exact Sd4_4_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd4_4_pairsG (by decide +kernel) hrun'
    have hbad := Sd4_4_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d4_4 : Lower dom_d4_4 roots_d4_4 goalT 7 := Sd4_4_noCircuit

def dom_d9_0 : Nat := (23925738098196565 * 18446744073709551616 + 23925738098196565)
set_option maxRecDepth 100000 in
def roots_d9_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d9_0 : Lower dom_d9_0 roots_d9_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((22518341739479120 * 18446744073709551616 + 22518341739479120), 18, 22)] (by decide +kernel) (by decide +kernel) low_d13_4

def dom_d9_1 : Nat := (47851476196393130 * 18446744073709551616 + 47851476196393130)
set_option maxRecDepth 100000 in
def roots_d9_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d9_1 : Lower dom_d9_1 roots_d9_1 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((38281180957114504 * 18446744073709551616 + 38281180957114504), 21, 23)] (by decide +kernel) (by decide +kernel) low_d11_3

def dom_d10_2 : Nat := (57421771435671756 * 18446744073709551616 + 57421771435671756)
set_option maxRecDepth 100000 in
def roots_d10_2 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d10_2 : Lower dom_d10_2 roots_d10_2 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((38281180957114504 * 18446744073709551616 + 38281180957114504), 70, 71)] (by decide +kernel) (by decide +kernel) low_d11_3

def dom_d8_0 : Nat := (71777214294589695 * 18446744073709551616 + 71777214294589695)
set_option maxRecDepth 100000 in
def roots_d8_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd8_0_pairsG : List (Nat × Nat) := [(6, 22), (7, 23), (7, 71), (18, 22), (19, 23), (20, 22), (20, 52), (21, 23), (21, 53), (32, 96), (33, 97), (34, 98), (35, 99), (36, 52), (36, 100), (37, 53), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (48, 52), (48, 112), (49, 53), (49, 113), (50, 54), (50, 114), (51, 55), (51, 115), (64, 96), (65, 97), (66, 98), (67, 71), (67, 99), (68, 100), (69, 71), (69, 101), (70, 71), (70, 86), (70, 102), (80, 112), (81, 113), (82, 86), (82, 114), (83, 87), (83, 115), (84, 86), (84, 116), (85, 87), (85, 117)]
set_option maxRecDepth 100000 in
def Sd8_0_r1sG : List Nat := [6, 7, 7, 18, 19, 20, 20, 21, 21, 32, 33, 34, 35, 36, 36, 37, 37, 38, 38, 39, 39, 48, 48, 49, 49, 50, 50, 51, 51, 64, 65, 66, 67, 67, 68, 69, 69, 70, 70, 70, 80, 81, 82, 82, 83, 83, 84, 84, 85, 85]
set_option maxRecDepth 100000 in
def Sd8_0_r2sG : List Nat := [22, 23, 71, 22, 23, 22, 52, 23, 53, 96, 97, 98, 99, 52, 100, 53, 101, 54, 102, 55, 103, 52, 112, 53, 113, 54, 114, 55, 115, 96, 97, 98, 71, 99, 100, 71, 101, 71, 86, 102, 112, 113, 86, 114, 87, 115, 86, 116, 87, 117]
def Sd8_0_mpG : Nat := 2 ^ 50 - 1
set_option maxRecDepth 100000 in
def Sd8_0_pool6G : List Nat := []
def Sd8_0_xsM : List Nat := roots_d8_0.map (· &&& dom_d8_0)
def Sd8_0_goalM : Nat := goalT &&& dom_d8_0
def Sd8_0_NN : Nat → Nat
  | 6 => 1
  | _ => 0
def Sd8_0_dictT : Nat → List Nat
  | 0 => [(47851476196393130 * 18446744073709551616 + 47851476196393130), (57421771435671756 * 18446744073709551616 + 57421771435671756), (67555025218437360 * 18446744073709551616 + 67555025218437360), (71776119077928960 * 18446744073709551616 + 71776119077928960), (71777214277877760 * 18446744073709551616 + 71777214277877760), (71777214294589695 * 18446744073709551616 + 0)]
  | _ => []
def Sd8_0_wireAt (i : Nat) : Nat := (Sd8_0_dictT (i / 64)).getD (i % 64) 0
def Sd8_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4, 5]]
  | _ => []
def Sd8_0_stT : Nat → Nat → List (List Nat)
  | 6 => Sd8_0_stT_L6
  | _ => fun _ => []
def Sd8_0_SS (s j : Nat) : List Nat := ((Sd8_0_stT s (j / 64)).getD (j % 64) []).map Sd8_0_wireAt
def Sd8_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd8_0_SS s j).map (fun w => (w, projBit Sd8_0_r1sG w, projBit Sd8_0_r2sG w))
theorem Sd8_0_SD_eq (s j : Nat) :
    Sd8_0_SD s j = (Sd8_0_SS s j).map (fun w => (w, projBit Sd8_0_r1sG w, projBit Sd8_0_r2sG w)) := rfl
def Sd8_0_htAt (s i : Nat) : Nat := hk 0 (Sd8_0_SS s i)
def Sd8_0_BM : Nat → Nat
  | 6 => 2
  | _ => 1
def Sd8_0_btT_L6 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd8_0_btT : Nat → Nat → List Nat
  | 6 => Sd8_0_btT_L6
  | _ => fun _ => []
def Sd8_0_btAt (s b : Nat) : Nat := (Sd8_0_btT s (b / 64)).getD (b % 64) 0
def Sd8_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd8_0_htAt s) (Sd8_0_NN s) h1 4 (Sd8_0_btAt s (h1 % Sd8_0_BM s))
def Sd8_0_idx (s : Nat) (zs : List Nat) : Nat := Sd8_0_idxH s (hk 0 zs)
def Sd8_0_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (1, 0), (2, 0), (3, 0)]
  | _ => []
def Sd8_0_CM : Nat → Nat
  | 5 => 5
  | _ => 1
def Sd8_0_cpT_L5 : Nat → List Nat
  | 0 => [20108281511937, 21132051611650, 21603026337794, 22597342330880, 15496377729024, 51103450464259, 4484806803456, 6288730423296, 26238640390145]
  | _ => []
def Sd8_0_cpT : Nat → Nat → List Nat
  | 5 => Sd8_0_cpT_L5
  | _ => fun _ => []
def Sd8_0_cbT_L5 : Nat → List Nat
  | 0 => [0, 0, 4, 6, 9, 9]
  | _ => []
def Sd8_0_cbT : Nat → Nat → List Nat
  | 5 => Sd8_0_cbT_L5
  | _ => fun _ => []
def Sd8_0_cbAt (s b : Nat) : Nat := (Sd8_0_cbT s (b / 64)).getD (b % 64) 0
def Sd8_0_cpAt (s i : Nat) : Nat := (Sd8_0_cpT s (i / 64)).getD (i % 64) 0
def Sd8_0_cvAt (k : Nat) : Nat :=
  let e := (Sd8_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd8_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d9_0 roots_d9_0 5 s ws hint
  | 1 => checkCutEntry dom_d9_1 roots_d9_1 5 s ws hint
  | 2 => checkCutEntry dom_d12_4 roots_d12_4 5 s ws hint
  | 3 => checkCutEntry dom_d10_2 roots_d10_2 5 s ws hint
  | _ => false
def Sd8_0_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd8_0_cpAt s) (fun k => Sd8_0_checkCutByIdx s ws (Sd8_0_cvAt k)) (h1 / Sd8_0_CM s) 12
    (Sd8_0_cbAt s (h1 % Sd8_0_CM s)) (Sd8_0_cbAt s (h1 % Sd8_0_CM s + 1))
def Sd8_0_cutHit (s : Nat) (ws : List Nat) : Bool := Sd8_0_cutHitH s (hk 0 ws) ws
theorem Sd8_0_cutHitH_sound {u ys} (h : Sd8_0_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d8_0 Sd8_0_goalM u ys := by
  unfold Sd8_0_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd8_0_checkCutByIdx u ys (Sd8_0_cvAt k) = true := hk1
  unfold Sd8_0_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d9_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d9_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d12_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d10_2 _ hc
  · contradiction
theorem Sd8_0_cutHit_sound {u ys} (h : Sd8_0_cutHit u ys = true) : ¬ RunD dom_d8_0 Sd8_0_goalM u ys := Sd8_0_cutHitH_sound h
def Sd8_0_symsG : List (List (Nat × Nat)) := []
theorem Sd8_0_symsG_ok : Sd8_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d8_0 == dom_d8_0) && (applyMoves ms Sd8_0_goalM == Sd8_0_goalM)) = true := by decide +kernel
def Sd8_0_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd8_0_xsG : List Nat := []
def Sd8_0_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd8_0_symsG cz (hk 0 cz)
def Sd8_0_oriC (zs : List Nat) : List Nat := capply dom_d8_0 Sd8_0_goalM (csel (ckeys Sd8_0_xsG Sd8_0_goalM zs) Sd8_0_netG) zs
def Sd8_0_ori (zs : List Nat) : List Nat := Sd8_0_oriP (Sd8_0_oriC zs)
theorem Sd8_0_ori_ok {u ys} (h : RunD dom_d8_0 Sd8_0_goalM u ys) : RunD dom_d8_0 Sd8_0_goalM u (Sd8_0_ori ys) :=
  pickMin_runD 0 (Sd8_0_oriC ys) (capply_runD (csel (ckeys Sd8_0_xsG Sd8_0_goalM ys) Sd8_0_netG) ys h) Sd8_0_symsG (Sd8_0_oriC ys) (hk 0 (Sd8_0_oriC ys)) Sd8_0_symsG_ok (capply_runD (csel (ckeys Sd8_0_xsG Sd8_0_goalM ys) Sd8_0_netG) ys h)
def Sd8_0_Z (s : Nat) := bar dom_d8_0 Sd8_0_goalM Sd8_0_pairsG Sd8_0_r1sG Sd8_0_r2sG Sd8_0_mpG Sd8_0_SD Sd8_0_SS Sd8_0_NN Sd8_0_htAt Sd8_0_idxH Sd8_0_ori 0 Sd8_0_pool6G Sd8_0_cutHitH s
theorem Sd8_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd8_0_Z 0 i = true := by omega
theorem Sd8_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd8_0_Z 1 i = true := by omega
theorem Sd8_0_z2 : ∀ i, 0 ≤ i → i < 0 → Sd8_0_Z 2 i = true := by omega
theorem Sd8_0_z3 : ∀ i, 0 ≤ i → i < 0 → Sd8_0_Z 3 i = true := by omega
theorem Sd8_0_z4 : ∀ i, 0 ≤ i → i < 0 → Sd8_0_Z 4 i = true := by omega
theorem Sd8_0_z5 : ∀ i, 0 ≤ i → i < 0 → Sd8_0_Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd8_0_z6 : ∀ i, 0 ≤ i → i < 1 → Sd8_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd8_0_Z 6) 1 0 = true)
theorem Sd8_0_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd8_0_NN s, Sd8_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd8_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_0_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_0_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_0_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_0_z6 i (Nat.zero_le i) hi
def Sd8_0_RootG (s : Nat) : Bool :=
  scr dom_d8_0 Sd8_0_goalM s Sd8_0_pool6G Sd8_0_xsM || Sd8_0_cutHit s (Sd8_0_ori Sd8_0_xsM) || found Sd8_0_SS Sd8_0_NN Sd8_0_idx s (Sd8_0_ori Sd8_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd8_0_rootChecked : span Sd8_0_RootG 2 5 = true := by decide +kernel
theorem Sd8_0_proper_failG : ∀ zs ∈ Sd8_0_xsM.sublists, zs ≠ Sd8_0_xsM → unorientedCov Sd8_0_pairsG zs = false := by decide +kernel
theorem Sd8_0_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d8_0 Sd8_0_goalM s Sd8_0_xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok Sd8_0_rootChecked s hmin (by omega)
  unfold Sd8_0_RootG at hr
  rw [scr_no Sd8_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd8_0_cutHit_sound hcut (Sd8_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd8_0_SD_eq (by decide +kernel) Sd8_0_ori_ok Sd8_0_cutHitH_sound Sd8_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd8_0_ori_ok h))
theorem Sd8_0_noCircuit : Lower dom_d8_0 roots_d8_0 goalT 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d8_0 goalT := by
    have h0 : isConstB dom_d8_0 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd8_0_xsM ∧ ws.Perm zs := by
    refine ⟨Sd8_0_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd8_0_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd8_0_xsM
  · subst heq; exact Sd8_0_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd8_0_pairsG (by decide +kernel) hrun'
    have hbad := Sd8_0_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d8_0 : Lower dom_d8_0 roots_d8_0 goalT 7 := Sd8_0_noCircuit

def dom_d7_0 : Nat := (72340172838076673 * 18446744073709551616 + 72340172838076673)
set_option maxRecDepth 100000 in
def roots_d7_0 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_0 : Lower dom_d7_0 roots_d7_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((72339069031481344 * 18446744073709551616 + 72339069031481344), 40, 56)] (by decide +kernel) (by decide +kernel) low_d23_16

def dom_d65_0 : Nat := 6148914691236517205
set_option maxRecDepth 100000 in
def roots_d65_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d65_0 : Lower dom_d65_0 roots_d65_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(6148820867675914240, 6, 22)] (by decide +kernel) (by decide +kernel) low_d81_16

def dom_d63_38 : Nat := (274877906944 * 18446744073709551616 + 274877906944)
set_option maxRecDepth 100000 in
def roots_d63_38 : List Nat := [xs256.getD 6 0]

theorem low_d63_38 : Lower dom_d63_38 roots_d63_38 goalT 0 := fun _ _ _ _ => Nat.zero_le _

def dom_d31_6 : Nat := (274877907008 * 18446744073709551616 + 274877907008)
set_option maxRecDepth 100000 in
def roots_d31_6 : List Nat := [xs256.getD 5 0, xs256.getD 6 0]

theorem low_d31_6 : Lower dom_d31_6 roots_d31_6 goalT 1 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((274877906944 * 18446744073709551616 + 274877906944), 70, 102)] (by decide +kernel) (by decide +kernel) low_d63_38

def dom_d15_6 : Nat := (18014673391583296 * 18446744073709551616 + 18014673391583296)
set_option maxRecDepth 100000 in
def roots_d15_6 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d15_6 : Lower dom_d15_6 roots_d15_6 goalT 2 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((18014398513676288 * 18446744073709551616 + 18014398513676288), 6, 22)] (by decide +kernel) (by decide +kernel) low_d31_6

def dom_d7_6 : Nat := (4629771061636907072 * 18446744073709551616 + 4629771061636907072)
set_option maxRecDepth 100000 in
def roots_d7_6 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_6 : Lower dom_d7_6 roots_d7_6 goalT 3 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4611756388245323776 * 18446744073709551616 + 4611756388245323776), 70, 78)] (by decide +kernel) (by decide +kernel) low_d15_6

def dom_d6_6 : Nat := (13889313184910721216 * 18446744073709551616 + 13889313184910721216)
set_option maxRecDepth 100000 in
def roots_d6_6 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d6_6 : Lower dom_d6_6 roots_d6_6 goalT 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9259542123273814144 * 18446744073709551616 + 9259542123273814144), 70, 71)] (by decide +kernel) (by decide +kernel) low_d7_6

def dom_d95_70 : Nat := (274877907008 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d95_70 : List Nat := [xs256.getD 5 0]

theorem low_d95_70 : Lower dom_d95_70 roots_d95_70 goalT 0 := fun _ _ _ _ => Nat.zero_le _

def dom_d79_70 : Nat := (18014673391583296 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d79_70 : List Nat := [xs256.getD 4 0, xs256.getD 5 0]

theorem low_d79_70 : Lower dom_d79_70 roots_d79_70 goalT 1 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((18014398513676288 * 18446744073709551616 + 0), 70, 86)] (by decide +kernel) (by decide +kernel) low_d95_70

def dom_d71_70 : Nat := (4629771061636907072 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d71_70 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d71_70 : Lower dom_d71_70 roots_d71_70 goalT 2 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4611756388245323776 * 18446744073709551616 + 0), 70, 78)] (by decide +kernel) (by decide +kernel) low_d79_70

def dom_d70_70 : Nat := (13889313184910721216 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d70_70 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d70_70 : Lower dom_d70_70 roots_d70_70 goalT 3 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9259542123273814144 * 18446744073709551616 + 0), 70, 71)] (by decide +kernel) (by decide +kernel) low_d71_70

def dom_127 : Nat := (18446744073709551615 * 18446744073709551616 + 18446744073709551615)
set_option maxRecDepth 100000 in
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def S127_pairsG : List (Nat × Nat) := [(6, 22), (7, 23), (7, 71), (8, 72), (9, 73), (10, 74), (11, 75), (12, 76), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (18, 22), (19, 23), (20, 22), (20, 52), (21, 23), (21, 53), (24, 56), (24, 88), (25, 57), (26, 30), (26, 58), (27, 31), (27, 59), (28, 30), (28, 60), (29, 31), (29, 61), (36, 52), (37, 53), (38, 54), (39, 55), (40, 56), (41, 57), (42, 58), (48, 52), (48, 56), (49, 53), (49, 57), (50, 54), (50, 58), (51, 55), (51, 59), (64, 72), (64, 96), (65, 73), (65, 97), (66, 74), (66, 98), (67, 71), (67, 75), (68, 76), (69, 71), (69, 77), (70, 71), (70, 78), (82, 86), (83, 87), (84, 86), (85, 87)]
set_option maxRecDepth 100000 in
def S127_r1sG : List Nat := [6, 7, 7, 8, 9, 10, 11, 12, 13, 14, 14, 15, 15, 18, 19, 20, 20, 21, 21, 24, 24, 25, 26, 26, 27, 27, 28, 28, 29, 29, 36, 37, 38, 39, 40, 41, 42, 48, 48, 49, 49, 50, 50, 51, 51, 64, 64, 65, 65, 66, 66, 67, 67, 68, 69, 69, 70, 70, 82, 83, 84, 85]
set_option maxRecDepth 100000 in
def S127_r2sG : List Nat := [22, 23, 71, 72, 73, 74, 75, 76, 77, 30, 78, 31, 79, 22, 23, 22, 52, 23, 53, 56, 88, 57, 30, 58, 31, 59, 30, 60, 31, 61, 52, 53, 54, 55, 56, 57, 58, 52, 56, 53, 57, 54, 58, 55, 59, 72, 96, 73, 97, 74, 98, 71, 75, 76, 71, 77, 71, 78, 86, 87, 86, 87]
def S127_mpG : Nat := 2 ^ 62 - 1
set_option maxRecDepth 100000 in
def S127_pool6G : List Nat := [56226076845938, 38659627705672, 74935728150118, 89414062406768, 11175744653643, 45140834018892, 73719664949593, 8998716466506, 73844234205257, 76996069050470]
def S127_xsM : List Nat := roots_127.map (· &&& dom_127)
def S127_goalM : Nat := goalT &&& dom_127
def S127_NN : Nat → Nat
  | 6 => 9
  | 7 => 38
  | 8 => 12
  | 9 => 1
  | _ => 0
def S127_dictT : Nat → List Nat
  | 0 => [18446744073709551615, (12297829382473034410 * 18446744073709551616 + 12297829382473034410), (17361641481138401520 * 18446744073709551616 + 17361641481138401520), (18374966859414961920 * 18446744073709551616 + 18374966859414961920), (18446462603027742720 * 18446744073709551616 + 18446462603027742720), (18446744072648442048 * 18446744073709551616 + 18446744072648442048), (14757395258967641292 * 18446744073709551616 + 14757395258967641292), (18446744073692839680 * 18446744073709551616 + 18374966859414961920), (18446744073709551615 * 18446744073709551616 + 18446744069414584320), (18446462601966649344 * 18446744073709551616 + 18446462601966649344), (18446744069414584320 * 18446744073709551616 + 18446744069414584320), (18446744073709551615 * 18446744073709551616 + 0), (18446744073692839680 * 18446744073709551616 + 18446744073692839680), (18374966859414961920 * 18446744073709551616 + 18374966859431673855), (71777214294589695 * 18446744073709551616 + 71777214294589695), (1061109567 * 18446744073709551616 + 1061109567), (1085102592571150095 * 18446744073709551616 + 1085102592571150095), (13889313184910721216 * 18446744073709551616 + 13889313184910721216), 4294967295, (4294967295 * 18446744073709551616 + 4294967295), 18446462603027742720, (18446744073709551615 * 18446744073709551616 + 18374966859414961920), (4294967295 * 18446744073709551616 + 0), (18446744069414584320 * 18446744073709551616 + 18446744073709551615), (3435973836 * 18446744073709551616 + 3435973836), (18374966859414961920 * 18446744073709551616 + 18374966855136706560), 71777214294589695, (16711935 * 18446744073709551616 + 16711935), (18446744073709551615 * 18446744073709551616 + 18446744073692839680), (18446744069414584320 * 18446744073709551616 + 0)]
  | _ => []
def S127_wireAt (i : Nat) : Nat := (S127_dictT (i / 64)).getD (i % 64) 0
def S127_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4, 5], [1, 6, 2, 4, 7, 8], [1, 2, 3, 9, 10, 5, 11], [1, 2, 3, 4, 5, 12, 11], [1, 6, 2, 13, 4, 10, 11], [1, 2, 3, 4, 5, 8], [14, 1, 2, 4, 5, 11], [15, 1, 2, 3, 4, 11], [1, 2, 3, 9, 5, 11]]
  | _ => []
def S127_stT_L7 : Nat → List (List Nat)
  | 0 => [[16, 1, 6, 3, 4, 10, 8], [1, 17, 2, 3, 4, 10, 12, 11], [18, 1, 6, 2, 3, 4, 10], [14, 1, 17, 2, 4, 10, 11], [1, 6, 2, 3, 4, 12, 11, 8], [0, 1, 17, 2, 3, 4, 10, 11], [19, 1, 17, 2, 3, 4, 11], [1, 17, 2, 3, 4, 10, 11, 8], [20, 0, 1, 6, 2, 3, 10], [1, 6, 2, 4, 10, 12, 11, 21], [19, 14, 1, 6, 2, 4, 11], [22, 19, 1, 6, 2, 3, 4], [1, 2, 3, 4, 10, 5, 11], [1, 6, 2, 3, 4, 10, 23], [1, 6, 2, 3, 4, 12, 8], [0, 1, 17, 2, 3, 4, 10], [24, 19, 1, 2, 3, 4, 11], [1, 17, 2, 3, 4, 10, 8], [20, 1, 6, 2, 3, 10, 11], [0, 14, 1, 6, 2, 4, 10], [14, 1, 6, 2, 4, 10, 8], [0, 19, 1, 6, 2, 3, 4], [19, 1, 6, 2, 3, 4, 8], [1, 6, 2, 25, 4, 10, 8], [26, 1, 6, 2, 3, 4, 10, 11], [1, 6, 2, 3, 4, 10, 7, 11], [1, 6, 2, 25, 4, 10, 11, 8], [22, 1, 6, 2, 3, 4, 10], [27, 1, 6, 2, 3, 4, 10, 11], [1, 6, 2, 3, 4, 10, 11, 28], [1, 6, 2, 3, 4, 29, 8], [1, 6, 2, 4, 10, 7, 11], [14, 16, 1, 6, 4, 10, 11], [19, 16, 1, 6, 3, 4, 11], [1, 2, 3, 4, 5, 11], [18, 1, 6, 2, 3, 4, 10, 11], [1, 17, 2, 3, 4, 10, 11, 21], [0, 16, 1, 6, 3, 4, 10]]
  | _ => []
def S127_stT_L8 : Nat → List (List Nat)
  | 0 => [[16, 1, 6, 3, 4, 10, 11], [0, 1, 6, 2, 3, 4, 10, 11], [1, 6, 2, 3, 4, 29, 10, 11], [1, 17, 2, 3, 4, 10, 11], [19, 1, 6, 2, 3, 4, 11], [0, 1, 6, 2, 3, 4, 10], [14, 1, 6, 2, 4, 10, 11], [1, 6, 2, 3, 4, 10, 11, 21], [1, 6, 2, 3, 4, 10, 11, 8], [19, 1, 6, 2, 3, 4, 10, 11], [1, 6, 2, 3, 4, 10, 12, 11], [1, 6, 2, 3, 4, 10, 8]]
  | _ => []
def S127_stT_L9 : Nat → List (List Nat)
  | 0 => [[1, 6, 2, 3, 4, 10, 11]]
  | _ => []
def S127_stT : Nat → Nat → List (List Nat)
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
  | 6 => 14
  | 7 => 58
  | 8 => 21
  | 9 => 2
  | _ => 1
def S127_btT_L6 : Nat → List Nat
  | 0 => [0, 0, 2, 2, 3, 3, 4, 4, 4, 4, 5, 6, 8, 9]
  | _ => []
def S127_btT_L7 : Nat → List Nat
  | 0 => [0, 2, 3, 4, 5, 7, 8, 8, 8, 9, 9, 9, 12, 13, 13, 13, 15, 17, 18, 19, 19, 19, 19, 19, 20, 21, 22, 23, 24, 24, 25, 26, 27, 27, 28, 28, 29, 29, 29, 29, 29, 30, 31, 31, 33, 33, 34, 34, 36, 36, 36, 36, 37, 37, 37, 37, 37, 37]
  | _ => []
def S127_btT_L8 : Nat → List Nat
  | 0 => [0, 0, 0, 1, 1, 1, 2, 2, 3, 4, 6, 6, 6, 8, 8, 10, 10, 11, 11, 12, 12]
  | _ => []
def S127_btT_L9 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def S127_btT : Nat → Nat → List Nat
  | 6 => S127_btT_L6
  | 7 => S127_btT_L7
  | 8 => S127_btT_L8
  | 9 => S127_btT_L9
  | _ => fun _ => []
def S127_btAt (s b : Nat) : Nat := (S127_btT s (b / 64)).getD (b % 64) 0
def S127_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (S127_htAt s) (S127_NN s) h1 4 (S127_btAt s (h1 % S127_BM s))
def S127_idx (s : Nat) (zs : List Nat) : Nat := S127_idxH s (hk 0 zs)
def S127_hdT : Nat → List (Nat × Nat)
  | 0 => [(1178862080, 0), (10, 0), (1662013955, 0), (1976863818497, 0), (1976863818496, 0), (1112560131, 0), (1178862081, 0), (540934, 0), (1662013954, 0), (6, 0), (7, 0), (2, 0), (540932, 0), (906060289, 0), (0, 0), (893649413, 0), (9, 0), (8, 0), (1645548032, 0), (1069315, 0), (1649738241, 0), (1069314, 0), (5, 0), (906060290, 0), (1179140612, 0), (1085699, 0), (262401, 0), (1, 0), (1649738242, 0), (262400, 0), (1380611, 0), (1649738240, 0), (1381024261, 0), (4, 0), (3, 0), (1102085, 0), (906060288, 0), (100737536, 0), (262405, 0), (24832, 0), (90368, 0), (41218, 0), (73986, 0), (1380609, 0), (1085698, 0), (90370, 0), (1376512, 0), (1380608, 0), (1085701, 0), (73985, 0), (90369, 0), (1347842, 0), (73984, 0), (1347841, 0), (24834, 0), (41216, 0), (24833, 0), (1085696, 0), (1380610, 0), (1376513, 0), (823557, 0), (1347840, 0), (73989, 0), (1085697, 0)]
  | 1 => [(1376514, 0), (41221, 0), (41217, 0), (57605, 0), (1097989, 0), (24837, 0)]
  | _ => []
def S127_CM : Nat → Nat
  | 5 => 7
  | 6 => 62
  | 7 => 136
  | 8 => 28
  | _ => 1
def S127_cpT_L5 : Nat → List Nat
  | 0 => [12498488983556, 19791731163144, 26740445937673, 17424364929025, 8502953902082, 12268852609027, 16631035527173, 17222506315782, 17396303593479, 7847282475009, 2350492745728, 15681047822337]
  | _ => []
def S127_cpT_L6 : Nat → List Nat
  | 0 => [3295572525075, 3362518401048, 4101506334756, 4299660394515, 366369570835, 2043537457165, 2107627208704, 284412870672, 743510900748, 969916743693, 4012370886685, 3127354589208, 3659349884928, 510587699219, 639104581652, 878981808134, 1085720428544, 4390061015040, 665677463558, 2728497053711, 509242376201, 3029194899465, 3352360517651, 254889885711, 2716017360927, 131156803584, 2228463992832, 3789048512527, 1554387828755, 3252533985299, 4205461438485, 127461031936, 1335997759517, 25500975114, 30192893963, 1728339050507, 1951730040847, 4427502780447, 2535108509706, 3917055524888, 2956505972769, 1433830359060, 1673707585542, 2226156273673, 2258256527377, 3496649949216, 3736527175695, 2780492464149, 2837467103247, 673572585493, 840501297175, 2276840374273, 685745766400, 2387859275782, 3028807254051, 4335528837135, 1802709958657, 3101798760448, 4511178424349, 1350530498560, 1518044512257, 2139869478928, 3515345403925, 4240702963749]
  | 1 => [3492447780874, 4130638528512, 875282694164, 2719882936352, 1771248222222, 2583775608858, 3885034569742, 1340293906447, 1365952495616, 702478221334, 3421259235328, 1447217594386, 803639984143, 4120406720536, 4409238290451, 3379117752320, 1386632970240, 3156012171284, 3395889397766, 3861943418899, 449857388553, 804613259280, 3645412802579, 2890442407946, 385445330944, 2286197407761, 3942570655771, 3741352001537, 175190900749, 856917475352, 1304414912540, 3985688494099, 365934084114, 691427344399, 1084771205145, 2621029941275, 1052580052993, 1725816569886, 2134105391135, 2373982617600, 2266623574026, 3354166624271, 62268243968, 340219068433, 1151550160922, 1193596747803, 2445060014095, 3382030827520, 2993313349666, 3250175475745, 4042476486675, 4410870595590, 169649242124, 453799641107, 1457887510537, 609926774784, 233778249742, 3219827589135, 3963589099556]
  | _ => []
def S127_cpT_L7 : Nat → List Nat
  | 0 => [1170251513902, 1621912190985, 1789181755456, 1808384786482, 374878896183, 1766295076893, 1991752548361, 495251357751, 1682039046213, 1763003334722, 1638582386728, 906096345122, 1034878386190, 2025136717884, 401532649498, 1060313169930, 1171431686156, 1598658183202, 599348936733, 1198210613277, 1437297147972, 1778893127727, 1596416327720, 81549459499, 682637787190, 1288691187721, 1661596926013, 319714820150, 1028377346095, 1638424576034, 1025735458860, 1915067105314, 231653900338, 1103478259752, 270660403229, 296834498613, 1186644951066, 63527387145, 535439278127, 1802199629891, 1239673929745, 1527881400384, 159006851089, 488706998331, 701219143697, 1926899040278, 1435534884910, 2025548021811, 234110582829, 776086093834, 72926822410, 640162267191, 1016766201906, 1081946800181, 1121291730978, 1977974063159, 523828133938, 558733721634, 844715655182, 1630351523899, 1691344830486, 156209446939, 262367477771, 1386934173729]
  | 1 => [1686668181513, 585037709329, 133479661597, 296520187951, 1149422010377, 1516967886915, 1568588169238, 1521604100125, 1976511037507, 645520162850, 1166352252968, 517566627882, 720775675933, 741635981368, 977109778474, 1084733653055, 398913241121, 1140912226338, 772984668193, 1365879226406, 528278159398, 651376066607, 744092663862, 528269049904, 550896926760, 616077525053, 1526748282936, 1939021365298, 2004201963573, 158437998639, 1869845954623, 57958858792, 1209942540323, 1634250129470, 36729454631, 1424235364364, 1446083297330, 139107958795, 956220571658, 347136852002, 379827126329, 985656066105, 1736574828573, 9102688266, 1239587553297, 179533054000, 1812475281441, 39231160346, 1994705076257, 2045334650891, 888776491017, 730827259937, 1348319641609, 821727461441, 69242847274, 1208172412991, 1572952080411, 1654782296073, 1270265872439, 1961583575098, 2020807213085, 139742937117, 237889191969, 1941327249460]
  | 2 => [509080305678, 816180297768, 1442632171530, 123279638573, 881360896061, 576564822065, 734383702026, 1384253947939, 1865837314070, 2066306564137, 876747685955, 1036107972657, 1378917220420, 323242229800, 756516651022, 1648612802594, 727038951453, 654436270109, 891315879971, 1875209224226, 1403976679481, 1940955725858, 384852688954, 643117875238, 1038564655146, 1791411486788, 135386365990, 1361677123633, 1522225184777, 996038869057, 1148699738147, 1343812665358, 1821220274225, 254201888797, 807480786958, 254042898484, 370956107793, 1767979876381, 331201445940, 1671022313532, 265442557986, 792010227776, 251736883233, 1244634939403, 84323139624, 1064224620556, 1590769352726, 1328394141764, 2004201242676, 1395117522983, 1987386146838, 379334492216, 1326162378791, 2020581769259, 722432163903, 1669260050489, 2058316742712, 455589822499, 1641560342574, 1516939575308, 1230664171530, 1809836081185, 1167624241190, 1482789486602]
  | 3 => [1808613310511, 511240241212, 895807848500, 1095958265903, 1355350999092, 701294903305, 443850883115, 470864166964, 915044958243, 1166800846882, 1315675242543, 1407957729310, 930407317556, 997745492030, 1951868452925, 932070031398, 56717279243, 1614488404026, 1420398231607, 446307565626, 1359134261277, 594305220647, 851008421947, 1221648842774, 505980387337, 1228963184683, 523337007138, 1948930539534, 753178574886, 1341935648806, 736025116715, 1749386526765, 159187402779, 214263332913, 58092486697, 673806483505, 1069742424078, 1161091219508, 1636120723515, 1620634370100, 840748105794, 1172056899646, 16397238283, 1237237497904, 2023397326886, 146101895214, 665777602593, 1106381439014, 1765723406370, 1933261602825, 1125320753185, 97432240172, 679118831678, 1883905523741, 1657038438414, 4884135974, 1008018915378, 172655640621, 237836238899, 1329660624905, 1507727573061, 515080847410, 524753698825, 763093909551]
  | 4 => [303144042505, 137299820577, 951057907773, 1178998997021, 446459543564, 270155841583, 888777211956, 1300398211106, 447582306318, 534112698379, 768353828889, 1332888535074, 1399110696994, 1525200453642, 1658280280107]
  | _ => []
def S127_cpT_L8 : Nat → List Nat
  | 0 => [704832798754, 1833195012129, 8709805113355, 6753930641419, 2051365011467, 1353734357014, 3045062213666, 5738521755662, 6324886962190, 7040493355035, 6776285298722, 7656114487318, 7052425822219, 8268882509838, 3922049695758, 4145673404425, 9883407745035, 727325212705, 801218232347, 6404828168206, 764081012750, 2478887534603, 2802425331721, 5280743358491, 4852863598606, 9879621664782, 4865444282390, 7752802828299, 8748488065046, 411367112726, 1955228876833, 9491231277090, 1671784759318, 2637250691083, 3472306274318, 4187912667150, 6679225040907, 7463960576014, 579087892514, 9798681952267, 8051298009099, 8591102377998, 1555487522838, 206605320225, 1844728037387, 9617389387798, 2405506547745, 3616661635086, 857394249742, 2428162670606, 8001315274766, 708832067606, 3624845115406, 5258532290571, 7027040976910]
  | _ => []
def S127_cpT : Nat → Nat → List Nat
  | 5 => S127_cpT_L5
  | 6 => S127_cpT_L6
  | 7 => S127_cpT_L7
  | 8 => S127_cpT_L8
  | _ => fun _ => []
def S127_cbT_L5 : Nat → List Nat
  | 0 => [0, 0, 3, 4, 6, 9, 10, 12]
  | _ => []
def S127_cbT_L6 : Nat → List Nat
  | 0 => [0, 4, 7, 8, 10, 11, 13, 16, 16, 18, 20, 23, 25, 27, 27, 28, 31, 33, 37, 37, 37, 38, 40, 41, 41, 47, 49, 52, 54, 56, 59, 64, 66, 68, 71, 73, 73, 74, 75, 76, 77, 79, 80, 84, 87, 88, 91, 92, 96, 100, 104, 106, 107, 109, 109, 111, 112, 112, 116, 119, 120, 121, 123]
  | _ => []
def S127_cbT_L7 : Nat → List Nat
  | 0 => [0, 0, 3, 4, 7, 10, 11, 14, 18, 22, 22, 23, 27, 30, 32, 34, 37, 40, 42, 46, 48, 50, 52, 53, 54, 56, 56, 57, 61, 65, 65, 66, 71, 73, 73, 73, 74, 74, 75, 78, 79, 80, 82, 82, 84, 87, 89, 92, 93, 95, 98, 101, 103, 107, 109, 111, 114, 115, 117, 118, 122, 125, 128, 128]
  | 1 => [131, 133, 138, 141, 144, 145, 147, 148, 150, 154, 157, 161, 163, 163, 166, 168, 170, 170, 172, 174, 175, 177, 179, 180, 182, 183, 185, 187, 188, 190, 191, 191, 193, 196, 197, 198, 204, 206, 207, 208, 210, 211, 213, 216, 218, 220, 222, 222, 224, 224, 226, 231, 232, 234, 237, 242, 243, 246, 247, 249, 250, 253, 253, 255]
  | 2 => [255, 255, 255, 256, 257, 260, 261, 264, 271]
  | _ => []
def S127_cbT_L8 : Nat → List Nat
  | 0 => [0, 3, 4, 5, 6, 10, 12, 14, 17, 20, 22, 22, 22, 24, 26, 29, 32, 33, 38, 40, 42, 42, 42, 43, 46, 48, 51, 55, 55]
  | _ => []
def S127_cbT : Nat → Nat → List Nat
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
  | 1 => checkCutEntry dom_d1_1 roots_d1_1 8 s ws hint
  | 2 => checkCutEntry dom_d2_2 roots_d2_2 8 s ws hint
  | 3 => checkCutEntry dom_d4_4 roots_d4_4 7 s ws hint
  | 4 => checkCutEntry dom_d8_0 roots_d8_0 7 s ws hint
  | 5 => checkCutEntry dom_d17_16 roots_d17_16 7 s ws hint
  | 6 => checkCutEntry dom_d7_0 roots_d7_0 5 s ws hint
  | 7 => checkCutEntry dom_d36_4 roots_d36_4 5 s ws hint
  | 8 => checkCutEntry dom_d65_0 roots_d65_0 5 s ws hint
  | 9 => checkCutEntry dom_d6_6 roots_d6_6 4 s ws hint
  | 10 => checkCutEntry dom_d70_70 roots_d70_70 3 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d2_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d8_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d17_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d36_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d65_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d6_6 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d70_70 _ hc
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
theorem S127_z5 : ∀ i, 0 ≤ i → i < 0 → S127_Z 5 i = true := by omega
theorem S127_z6_0 : span (S127_Z 6) 4 0 = true := by decide +kernel
theorem S127_z6_1 : span (S127_Z 6) 4 4 = true := by decide +kernel
theorem S127_z6_2 : span (S127_Z 6) 1 8 = true := by decide +kernel
theorem S127_z6 : ∀ i, 0 ≤ i → i < 9 → S127_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok S127_z6_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok S127_z6_1 i (by omega) (by omega) else span_ok S127_z6_2 i (by omega) (by omega)))
theorem S127_z7_0 : span (S127_Z 7) 4 0 = true := by decide +kernel
theorem S127_z7_1 : span (S127_Z 7) 4 4 = true := by decide +kernel
theorem S127_z7_2 : span (S127_Z 7) 4 8 = true := by decide +kernel
theorem S127_z7_3 : span (S127_Z 7) 4 12 = true := by decide +kernel
theorem S127_z7_4 : span (S127_Z 7) 4 16 = true := by decide +kernel
theorem S127_z7_5 : span (S127_Z 7) 4 20 = true := by decide +kernel
theorem S127_z7_6 : span (S127_Z 7) 4 24 = true := by decide +kernel
theorem S127_z7_7 : span (S127_Z 7) 4 28 = true := by decide +kernel
theorem S127_z7_8 : span (S127_Z 7) 4 32 = true := by decide +kernel
theorem S127_z7_9 : span (S127_Z 7) 2 36 = true := by decide +kernel
theorem S127_z7 : ∀ i, 0 ≤ i → i < 38 → S127_Z 7 i = true := fun i _ hi =>
  (if h0 : i < 20 then (if h1 : i < 8 then (if h2 : i < 4 then span_ok S127_z7_0 i (by omega) (by omega) else span_ok S127_z7_1 i (by omega) (by omega)) else (if h2 : i < 12 then span_ok S127_z7_2 i (by omega) (by omega) else (if h3 : i < 16 then span_ok S127_z7_3 i (by omega) (by omega) else span_ok S127_z7_4 i (by omega) (by omega)))) else (if h1 : i < 28 then (if h2 : i < 24 then span_ok S127_z7_5 i (by omega) (by omega) else span_ok S127_z7_6 i (by omega) (by omega)) else (if h2 : i < 32 then span_ok S127_z7_7 i (by omega) (by omega) else (if h3 : i < 36 then span_ok S127_z7_8 i (by omega) (by omega) else span_ok S127_z7_9 i (by omega) (by omega)))))
theorem S127_z8_0 : span (S127_Z 8) 4 0 = true := by decide +kernel
theorem S127_z8_1 : span (S127_Z 8) 4 4 = true := by decide +kernel
theorem S127_z8_2 : span (S127_Z 8) 4 8 = true := by decide +kernel
theorem S127_z8 : ∀ i, 0 ≤ i → i < 12 → S127_Z 8 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok S127_z8_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok S127_z8_1 i (by omega) (by omega) else span_ok S127_z8_2 i (by omega) (by omega)))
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
theorem S127_noCircuit : Lower dom_127 roots_127 goalT 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_127 goalT := by
    have h0 : isConstB dom_127 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist S127_xsM ∧ ws.Perm zs := by
    refine ⟨S127_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : S127_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = S127_xsM
  · subst heq; exact S127_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) S127_pairsG (by decide +kernel) hrun'
    have hbad := S127_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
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
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_100405__k10_aux

theorem PEqualNP.Outside.V_meta_100405__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920862298793997884836255105024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920862298793997884836255105024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_100405__k10_aux.upper, PEqualNP.Outside.V_meta_100405__k10_aux.lower⟩
