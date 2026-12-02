import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129050__k11_aux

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

-- Backward extraction: NatReach d roots p bank + Avail d bank T -> RunD d (T &&& d) s ws!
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

-- Essential variable lemma + lower_slice + lower_base + lower_iso!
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

-- moveBits & lower_iso!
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

-- lower_slice!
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

-- poolCut (compact 52-bit hint!) + covers + eval6 + bar!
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

-- covers, eval6, hw256, hk, bsr, bar, bar_all!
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

-- Fast bitmask-decorated covers (150x faster than per-pair testBit!)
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

-- Bridge: HasCircuitSize 8 fG s -> Lower mask256 xs256 (enc256 fG) lb -> lb <= s!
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
    -- Use gvN_step directly on roots=roots:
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

def dom_28 : Nat := 0x11111111
def goal_28 : Nat := 0xf0ff0f0ff0ff0f0ff0ff0f0ff0ff0f0ff0ff0f0ff0ff0f0ff0ff0f0ff0ff0f0f
def roots_28 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_37 : Nat := 0x3300000033
def goal_37 : Nat := 0xf5f5f5f50f0f0f0ff5f5f5f50f0f0f0ff5f5f5f50f0f0f0ff5f5f5f50f0f0f0f
def roots_37 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xf0ff030ff0ff030ff0ff030ff0ff030ff0ff030ff0ff030ff0ff030ff0ff030f
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0x33ff33ff030f030f33ff33ff030f030f33ff33ff030f030f33ff33ff030f030f
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0xfffff5f5ffff0f0ffffff5f5ffff0f0ffffff5f5ffff0f0ffffff5f5ffff0f0f
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xaaff555500ffffffaaff555500ffffffaaff555500ffffffaaff555500ffffff
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xf0fffffff0ff0f0ff0fffffff0ff0f0ff0fffffff0ff0f0ff0fffffff0ff0f0f
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x31f531f5030f030f31f531f5030f030f31f531f5030f030f31f531f5030f030f
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xaaff115500ff33ffaaff115500ff33ffaaff115500ff33ffaaff115500ff33ff
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xfafff5f5f0ff0f0ffafff5f5f0ff0f0ffafff5f5f0ff0f0ffafff5f5f0ff0f0f
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xf0ff33fff0ff030ff0ff33fff0ff030ff0ff33fff0ff030ff0ff33fff0ff030f
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfaff31f5f0ff030ffaff31f5f0ff030ffaff31f5f0ff030ffaff31f5f0ff030f
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_28
def pairsG : List (Nat × Nat) := [(4, 0), (4, 20), (12, 8), (24, 8), (12, 28), (24, 16), (24, 28)]
def r1sG : List Nat := [4, 4, 12, 24, 12, 24, 24]
def r2sG : List Nat := [0, 20, 8, 8, 28, 16, 28]
def mpG : Nat := 0x7f
def pool6G : List Nat := [13245880467456]
def xsM : List Nat := roots_28.map (· &&& dom_28)
def goalM : Nat := goal_28 &&& dom_28
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x84e78ec
  | 3, 0 => 0x88f3a05863f010e454b4e6324947a2ab1b62bd97155cb7fb
  | 4, 0 => 0x4947a2ab
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x808080c44044422002200000111188880000044004622000010101010
  | 0, 1 => 0x11000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x380335733603350350433023
  | 4, 0, 0 => 0x3503
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 29 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xd1ffe17d00f417
  | 0, 1 => 0x68
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5b7ae0de48e952
  | 0, 1 => 0x50
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_28 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_28 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_28 goalM u ys) : RunD dom_28 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_28 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_28 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_28 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_28 roots_28 goal_28 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_28 goal_28 := by
    have h0 : isConstB dom_28 goal_28 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_28

theorem low_28 : Lower dom_28 roots_28 goal_28 5 := S_28.noCircuit

def isoMv_37 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_37 : Lower dom_37 roots_37 goal_37 5 :=
  lower_iso isoMv_37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28

theorem low_30 : Lower dom_30 roots_30 goal_30 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44444444, 8, 10)] (by decide +kernel) (by decide +kernel) low_28

namespace S_46
def pairsG : List (Nat × Nat) := [(4, 0), (6, 2), (10, 2), (4, 36), (6, 38), (10, 8), (12, 8), (12, 44), (42, 34), (46, 38), (42, 40), (46, 44)]
def r1sG : List Nat := [4, 6, 10, 4, 6, 10, 12, 12, 42, 46, 42, 46]
def r2sG : List Nat := [0, 2, 2, 36, 38, 8, 8, 44, 34, 38, 40, 44]
def mpG : Nat := 0xfff
def pool6G : List Nat := [50775875125248]
def xsM : List Nat := roots_46.map (· &&& dom_46)
def goalM : Nat := goal_46 &&& dom_46
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x746380d4
  | 4, 0 => 0xc59b7b69
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x55000000550088880000888955540000000282800002828440000004400
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x50b4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 47 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe4f36f00adbf24
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xce0316f98a98000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_46 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_46 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_46 == dom_46) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_46 goalM u ys) : RunD dom_46 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_46 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_46 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_46 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_46 roots_46 goal_46 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_46 goal_46 := by
    have h0 : isConstB dom_46 goal_46 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_46

theorem low_46 : Lower dom_46 roots_46 goal_46 5 := S_46.noCircuit

theorem low_53 : Lower dom_53 roots_53 goal_53 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x33000000330000, 4, 20)] (by decide +kernel) (by decide +kernel) low_37

namespace S_57
def pairsG : List (Nat × Nat) := [(33, 1), (24, 8), (25, 9), (41, 9), (24, 16), (25, 17), (25, 57), (33, 32), (33, 49), (41, 40), (56, 40), (41, 57), (56, 48), (56, 57)]
def r1sG : List Nat := [33, 24, 25, 41, 24, 25, 25, 33, 33, 41, 56, 41, 56, 56]
def r2sG : List Nat := [1, 8, 9, 9, 16, 17, 57, 32, 49, 40, 40, 57, 48, 57]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [27595584372993]
def xsM : List Nat := roots_57.map (· &&& dom_57)
def goalM : Nat := goal_57 &&& dom_57
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 7
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x42eae9a2
  | 3, 0 => 0xf6e1673a795c82fd68cf16c758b00a36193f5d180eca795e
  | 4, 0 => 0xeb1dce78e0a8eabebc812ecc9f1f72ba795c82fd4b3af45d3aad8827
  | 5, 0 => 0x4b3af45d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc000c000c000c0000030300000303c080c080c000c0300000003000000c0c00000c0c000003000300030003c0800000c00000202020200000000
  | 0, 1 => 0x4040404040404070303030000000080808080808080901010103030303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x378337037063350334033023
  | 4, 0, 0 => 0xa3494a3924a37b43790403703a3794a7964
  | 5, 0, 0 => 0xa3794
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 58 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf9f8b89ffff476d1d8181d1d8b89
  | 0, 1 => 0xd04bf892fb7476
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb93868fbd3a840e5c11b1a502940
  | 0, 1 => 0x5a4bfc0a5b56bf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 12 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 12 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 12 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 12 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_57 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_57 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_57 == dom_57) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_57 goalM u ys) : RunD dom_57 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_57 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_57 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_57 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_57 roots_57 goal_57 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_57 goal_57 := by
    have h0 : isConstB dom_57 goal_57 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_57

theorem low_57 : Lower dom_57 roots_57 goal_57 6 := S_57.noCircuit

theorem low_60 : Lower dom_60 roots_60 goal_60 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1111111100000000, 4, 36)] (by decide +kernel) (by decide +kernel) low_28

namespace S_47
def pairsG : List (Nat × Nat) := [(4, 0), (5, 1), (33, 1), (6, 2), (10, 2), (7, 3), (11, 3), (35, 3), (4, 36), (5, 37), (6, 38), (7, 39), (10, 8), (12, 8), (11, 9), (13, 9), (41, 9), (12, 44), (13, 45), (33, 32), (33, 37), (35, 34), (42, 34), (35, 39), (46, 38), (47, 39), (41, 40), (42, 40), (41, 45), (46, 44), (47, 45)]
def r1sG : List Nat := [4, 5, 33, 6, 10, 7, 11, 35, 4, 5, 6, 7, 10, 12, 11, 13, 41, 12, 13, 33, 33, 35, 42, 35, 46, 47, 41, 42, 41, 46, 47]
def r2sG : List Nat := [0, 1, 1, 2, 2, 3, 3, 3, 36, 37, 38, 39, 8, 8, 9, 9, 9, 44, 45, 32, 37, 34, 34, 39, 38, 39, 40, 40, 45, 44, 45]
def mpG : Nat := 0x7fffffff
def pool6G : List Nat := [51879698497536]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 3 => 5
  | 4 => 27
  | 5 => 31
  | 6 => 12
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf2f31231cb299b1aaef5f6846105df761b8b8328
  | 4, 0 => 0xfbeea21bfa21bf36f6ee51efef6df387e6ccf679e415876ee379c640d1f75e3bc14e2c46bd0b2c09a28e5d698c7d01ed83b876fc8198054b786a86f078602d7b76e4e7116c311b6263e490f66383de935a799f4b3c1b19df32bca4ab2808d8fc24136eb01fe775491b8b8328
  | 5, 0 => 0xfad8b02bf2898410e95c05b5e951ac40e7d665d6dd229a27d8c6a806cb6b1e10bb755f7ca3ae23709afebaa998fa57c19504ed75949e65a0946fee588c7d01ed6ce020e06b133dfb68842ebf67dfd0b4605f724c5dd063105c03802b57be753e55070633546b4505323fab0b2dfcaace2744f37c137fdc2e0e46d7dd
  | 6, 0 => 0xd975ad84cec1e1d5ccf4fef0ca65efb4983672417f3856a26bca2ef049b826cb2c66de410bf0396e058fe46505616d1d
  | 7, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfafa0000f0f0f0f0000000000f0f00000f0fffff00000000f5f50000f0f0fafa00000000f0f00000f0f0cc000000cc00
  | 0, 1 => 0xa0a00000a0a55550000000000000000ffff555500005555aaaa00000000ff000000ff00cccc0000cccc05050000ffff
  | 0, 2 => 0xffff0000aaaafafa0000aaaaffff0000f0f0aaaa0000aaaaaaaa0000a0a0aaaa0000fffffafa0000fafa050500000505
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x4083398062014c830188203
  | 4, 0, 0 => 0x5082942041340824d48882042041040816d42016545052842040f42040e451cc940818d42018540980b4509254008203
  | 4, 0, 1 => 0x50ad48840d4200af424405410414425820420412422869420820421c204a98144
  | 5, 0, 0 => 0x28414a29342b55510a5aa00828d4229257a9151495404050a8024420450829a291560a548a0a64a4508295228e14a92210516aa3268a40828d5
  | 5, 0, 1 => 0x5c810515414c9aaa8882952282982a8295b548a4acaa02040b4228297290260515414b1aa40828552292c2aa8264ad404081895204145
  | 6, 0, 0 => 0x2829a35404526855011510a540020414422a214d188a0a68d6b91414d18045052b5228264d188a0a6856011414b16a4505346
  | 7, 0, 0 => 0x4505345
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xef7f5f5f8c000000e7ca86a7ff90084d68d5e57dee402131835795eb405050
  | 0, 1 => 0x29728188a50000000037fbda9423519ad720109fd1fc1435f02e7c0846ff7b
  | 0, 2 => 0xfffb95cddef72b9bfffd7d7d6bdcae6ad7b154d5affffffbdff7f788401010
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe72c1e01ce583c00634f87ffffe0f00fffc1e01ce583c039cb078000000000
  | 0, 1 => 0x381ccb5a81400000f87fad6a3519a5281401f01fc0001f0067c0c69f0ff
  | 0, 2 => 0xffff9fcdce5f3f9bfff07805295cae6a52814014a57ebff9cbe7f30c683019
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 31 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 31 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 24 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 24 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 24 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 24 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 3 => 3
  | 4 => 27
  | 5 => 31
  | 6 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xbb0018ea5478bdac3842895f
  | 4, 0 => 0xfb7815edf78c4d5ff5bf6a7af4b41ea2deef9202cd8ba024ca65efb4beadf6b8a171694396bd9d9494f0baaf8adb4ad28aa47db68276179a7ff0b207783b3dc87608b307728292556376bf5f59d2b2ae540e52a53412fb622f22f6532e5a4fef11b3e28a07f8c4810623d785
  | 5, 0 => 0xfbccc997f4a9f5c1ec863eabd4755d58d4683e24b7c7b1fca708dd0fa4081b579c2ab6e08a3f56046a3ebdda69da857665a59d676421da035fdfd8f15802747a4617139e3d30bc133b576e792f9f757d2be83d992ad46640213471ea1f86a5e41f678f0519fcdcbd0f49110e0d7c2e2909e483210764227303532a38
  | 6, 0 => 0xdb303c9fd0d157b6bcaa8a54a2db35a48dc9fe8e7bde9db267219c70578aea253f42ac8c3c6da0a33c08d0233b576e7914f99a1c14de6d04058847cc
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1000000000006100002004040041100000084000080100000284023041200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x464503751645156262524303211
  | 5, 0 => 0x8878877522578753378817674164757
  | 6, 0 => 0x887777777777887
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_37 roots_37 5 s ws hint
  | 1 => checkCutEntry dom_46 roots_46 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_37 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_47 == dom_47) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 27 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 27 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 31 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 31 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 12 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_47 goal_47 := by
    have h0 : isConstB dom_47 goal_47 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_47

theorem low_47 : Lower dom_47 roots_47 goal_47 8 := S_47.noCircuit

theorem low_59 : Lower dom_59 roots_59 goal_59 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0c0c0c0c, 8, 10)] (by decide +kernel) (by decide +kernel) low_57

namespace S_61
def pairsG : List (Nat × Nat) := [(4, 0), (5, 1), (33, 1), (4, 20), (4, 36), (5, 21), (5, 37), (12, 8), (24, 8), (13, 9), (25, 9), (41, 9), (12, 28), (12, 44), (13, 29), (13, 45), (24, 16), (25, 17), (24, 28), (25, 29), (25, 57), (33, 32), (33, 37), (33, 49), (41, 40), (56, 40), (41, 45), (41, 57), (56, 48), (56, 57), (56, 60)]
def r1sG : List Nat := [4, 5, 33, 4, 4, 5, 5, 12, 24, 13, 25, 41, 12, 12, 13, 13, 24, 25, 24, 25, 25, 33, 33, 33, 41, 56, 41, 41, 56, 56, 56]
def r2sG : List Nat := [0, 1, 1, 20, 36, 21, 37, 8, 8, 9, 9, 9, 28, 44, 29, 45, 16, 17, 28, 29, 57, 32, 37, 49, 40, 40, 45, 57, 48, 57, 60]
def mpG : Nat := 0x7fffffff
def pool6G : List Nat := [14349703839744]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 4
  | 5 => 61
  | 6 => 76
  | 7 => 18
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf90cf3baa277944c9f4cae87575d2321
  | 5, 0 => 0xff9f0fa2fea945fbf56b6f96f16f69abec9530f8e26b3a92e22205b5dd3b0847d7ff114ad4edf6b6d3af844cd1eee3f6cc107746c5a87c37c1e21f57bc8555c4b87e8b95b06517a5aeefbf1ead0b4829a5a83310a4ea823fa4184edca3228535a0534e289ff49d709d04d00f9894597a9498538f947b7775902ab4fa8c88cb6a8b26b07b887815707f352b0a7c91b1c779aee1e37517cdda7089b680665b5e9160a6ce8551bb7cf450f2305c5034320d4fd581554cf62a714ceb0630474138c0464b6f193a2b30fa31714aaa2d75a4bc2b08a88a1c46e8f913b2a064123c07f61175b3f60b8822d50b48de8b09844875089208ef
  | 6, 0 => 0xe1c2782edff51e1cdefb5bc1d7f91da1d5b63666d57b8762d3d4dffdcef6ce76b7fbde4ab70e598cb4e69fc1b2b79cd3af7648c1aeea3562ad8e852dac092051a92ebb179852f4fe912064e78cfcb37b8b84ec7a89ae3562853dbecd83688a938141b8e27d0dd7437578ee6373700db070a2ec0770235e056d989c7d66096fec630d28bb61c1332d619ea7dd60ca41805fa9004d5ad2fdf158a3fb0353ef87fb5363749c50825f8b4700022045ab9a48449839e443e2c35c43bf601d438ca3064149bbcb3e034e363cdd97603ccc343839f31c3b37bbfe1834494ecb33ea9e1332f4d46c2bdfaa4b28f2ca8b1e7960b51e1aaffd1698f7940a78b975005c05b7
  | 6, 1 => 0xfc3f9204f908b37af71871dff68c5e80f62dadc8f4cb49d7f4a6a8c5f3ab496feca725adeb4b7578ea849814e85c0296
  | 7, 0 => 0xe3c1d732e335c3d3e054aec2d56418a1cc9e836fc7ac3e4dc50133acc2be4c71b9bca21d788d0285782e51cd653667d8390efd9130ead9672f8f293220f2b41e0b22c60803425ce7
  | 8, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccc0ccc0ccc00002222222200000000ccc80000ccc00003030303030303030cccccccc00000003333000033330000ccc0c0c0ccc0c0c3232323230303030
  | 0, 1 => 0xc0c0c0c0c0c0c0c00033330000333300000000cccccccc10101010101010100cc00cc00cc00cf333333333330000ccccc0c0ccccc0c3300330033003300
  | 0, 2 => 0xc8c8c8c8c8c8c8cb232323200000000888888888c8c8c8f3003303330033034444444444444444003000300030003888888888888ccce222222222222222
  | 0, 3 => 0xcccf3333232333332328888888888cc88cf330222033302220c8c8c8c8c8c80003300000033000000cccccccc04040407330333033303330
  | 0, 4 => 0xcc00cc44cc00cc4723232323200320000000000c8c8c8cb332333233323332cc00cc00cc00cccc101010103030303000c0c0c000c0c0f332333233303330
  | 0, 5 => 0x444400004444000000003030303ccccccccc8c8c8cb3333333333033300000000000cc00cf333333333003300ccccccc0ccccccc3333333330303030
  | 0, 6 => 0x33333333333330300044004400440044000030300000303cccc8888cccc888b322332233223322
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x289200408710640c500440c20404
  | 5, 0, 0 => 0xc218f2d4204440d521710e354320010e5282200115811038d50c24cf2d43084192508858431485d610e50c2204554309411050c2113494308811152103ce354308430b5
  | 5, 0, 1 => 0x881067d5e08858450c2204754309c11052822063d430886c45642204314a24810650c84cf3942697584509a40f35590885c450c21c4414009610b40c810c394220430d5
  | 5, 0, 2 => 0xc2204894240f2cd50d810639430811135282604194308442150c268431430a00045642204414269710d50c2680114311048e508441235436044ce500858439032063ce5
  | 5, 0, 3 => 0x25c42cd50c20042d4009a58440c26863d430a711050c9088014308898450885c4954308110650a421611430a311050c26933d425d610b5
  | 6, 0, 0 => 0xc260811360e9098110600308810c5a0309a1106003081110528308840f600321710e500221710d500308800450de0885c46283248110600360440e500260440d500320418e500a08810650022175845
  | 6, 0, 1 => 0xc908810660030884cf5b430885c460c2608106628309811060c29181106b03098110600309a113500309a40f50c269711060c220442b6a8308840f60c220441260021102cd50c220441f60c90881136
  | 6, 0, 2 => 0x30981065a0308440b600309a5c45003084412500811038d500309811350000885844a830885c4600308818f50c220442f62830885c4600309a10650c29085c460de0881106a8309811060c220442e6
  | 6, 0, 3 => 0xc22044326a0320440e60f1098110624220440d609820440d60c263011062a8088110600308418b50c221710c60f108840f60c29081106b0308811060030844cb50030903cb50c2c0840f60c25c440b6
  | 6, 0, 4 => 0xc220440c6d0308811060032044ce50032103ce50022103cd50f10885c460c220443360c85c440e600309710b50c2c085c460c2604412600268440d5
  | 7, 0, 0 => 0xc2217110600309a1105a030881106a8308811060c908811060c26081106283088110600320440e500220440d500308811050f1088110600308440b50c2c0811060030885c4500309811050030881065
  | 7, 0, 1 => 0x3088113500308840f5
  | 8, 0, 0 => 0x30881105
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 40
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe3e1a003780201390f82800000f2fbffc01009c87c140390ffbfd8de0faff
  | 0, 1 => 0xfffe1a083783ebfc00ffbfdf205010001c000fffffc341390ffbfdff1fff80
  | 0, 2 => 0x1bf5fdfe378020106ffe7b37fffff84e40a6332038000106fd7f7f8dface66
  | 0, 3 => 0x1e5f7fffffffc6fd673fff1fcf621bf41809c87c1403ff284827f1ffffb
  | 0, 4 => 0xfe3fff3237ebfa1000d7b7dfffffffffe3ffff7c87c14006f004027fffffff
  | 0, 5 => 0x6132007c1403ffd7f7fffffffff000000f7fffffe13f8ffffdffe0faff
  | 0, 6 => 0x7fffffff0000003237802013fffe7b37fffffe6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xdeb9e0f0b342010344e2814444cf078ffe140a1e27d40a362e783c6cdcf078
  | 0, 1 => 0x77661f0e1d82bf5c007afd79321018121c600ffffffc1e3e6ff83c6f1cff80
  | 0, 2 => 0xd9bdfcfdb342814166de7f3ef3cff87a64a6332428c001d66d67f3acdace66
  | 0, 3 => 0x1f0ff37ff9f966de737ec5cde68d9bde0f1a0714003ff8d0e8ef5cfff8
  | 0, 4 => 0xde79ff23b373f9400072f176fdefffede39ff0e4c8c3e1c9d187c3efdcfff8
  | 0, 5 => 0x6404322000c3e1ffff7f3f7ffcfff80006005ffff3ff43feffffc7ffcf078
  | 0, 6 => 0x7ffff078204200320c803e1fe6fef376fdeffe6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 31 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 31 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 53 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 53 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 53 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 53 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 3 => 4
  | 4 => 36
  | 5 => 263
  | 6 => 341
  | 7 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xf19598e8573de1113716ac2417a2ce8e
  | 4, 0 => 0xfe3ca1a3f7f11d71f56b6f96f544b478d6cb3ce7d28aa266cef18c57b7b89a4db69a7885b1aedeefaf260c0baf1df5379894597a980aa93397478bfe853dbecd7d99aec17703e1a0736acb9167a00d1e6448cb095d99659a5b13b7bf59fa733058c10bce51906f2250f2305c3e80b7aa339fa5a331e653551a2ccb841693b5751365438208c20a4306d630d70393c29c
  | 5, 0 => 0x38a1b82a388f9f0b3835e4ad37dad3ec373c66ae367256dd35faff6933bf9e84338f6027338a54b733679f6230f13b0130ead9672f8cfea82ed5ee352bfff00a2b2a1cfd2b25408f2ab0be852990e189272e1712226b58eb20f2b41e1dfaa2761dcf54221d66e2451d3437781ac5a5601a09808218d2b91e17e97a2716e5a174160f474d159cc7ff1570f330154b2a7b147a6243139a0e2413984eae125e260511defc601174534f10542b000f2f613b0f1fc0e20d64d7280b22c6080afc0f760aa129480a4259630a105bd40955c10108b46d51088db6c507ad915d077b26a906d630d70655d6820355026f03425ce7033d1ac802c3bc500217865500366b5f
  | 5, 1 => 0x853dbecd8223b01a81f477c181a7a22d7f81ee867ede8fcc7e5b61b27ac6c40f7aa66a3e78baf83e788d0285782e51cd77d067eb75f5bb8b7549ea9674d9473074b91d2273b980be73862d907349529271e95be76cb300b36aa681a86a7bffd667783f64674622a866fc82f566e771f066ba0f496673363a653667d85ffc3f905d9b48db5ced53995c8ea2e15ab648525a90a01e5916548657f6541e57395e09564b9eda5507004653c8ccdd5362e0f3533cb97e52f2e4df5078d1e4504427884f9680274d49b6e84cec51864adb015c49cb2fda48b8ffc146cfb623464d62b345ecbe6145816c3d44afdd2a42bb4d4d426b12b73b35c29d3ad334bc3a886b92
  | 5, 2 => 0xb8b527b0b7f27836b536f09db4cd6a3ab3918076b2c28415b248aac6b1e9fa0eb1de1662b0f43067b05f40aaaf421f31af1a38d3aeb0ffddad06f5ffad0686afac64c932abe1ec29a76ef0bba6597c81a64863e7a50cae9ea4dc2004a476ff94a4353d8fa18fcd08a186f346a0a3c0b7a0916b789e420e139db7f1b39d36eccb9ca61f579c78bcb09c1a0bf89bc75a8a9b3a6ca49a69739a98e111c798e0db98981afb029817ff1b97e650a69439a2d793bb4b2d92d215859169e19c9158140990f9a9c99003ac318f1eb5168dbeae048bfabce38b305a2a8afb3c3389896ed48928fce088e4b3c288904dd18886030a86cf626a86c6a85d8667f7a5860f258f
  | 5, 3 => 0xf602ae39f5af6881f4f2111ef4bd66c2f419886ff35dec8dee58d64bec24d236eae606f6e8354778e7b39542e5e43731e5a4ab38e532ac00e5088aa1e4166ccce3e339b9e3c1d732e335c3d3e2c9f590e2c5a366e255572ee24d6923e1eeb86bde67d8a8dbb5a5e8da35acfbd9d6fc43d9c3f912d8e1329cd7dfd7b4d62d2b04d56418a1d3ceee5ed28d9c84d2325d4bcfa23d38cf549af4ced3649bcdcd228ecdc09c7ccd9b48a6c9140513c890c2ecc6242583c622f3f5c5e9b28cc5981224c507e4a6c470b997c3b5c344c2ff002ac2cce36ec26e32b6c240d00fc1572ebcc05d215cbd12a8d7bc26a50cbadcf35bb9e9f94fb9c469b5b984acdeb8e1cb46
  | 5, 4 => 0xfffdc05affccd9e9fdb7f518fd0db40cfbb29d43f9523369f68ec198
  | 6, 0 => 0x32ebfd3a32d20854327c7d04327939dc32624a7831a0703c31961e903159427d30ead9672f8f29322ec86fcd2e2278742de2902e2d3836de2d299f7e2c9b71eb2b0b941929ea52e6285a2086270d52a326460bbe25a9ce3524ddf23124454322241d2fd823b7f5d722a464bc228457bb21232dd120f2b41e1c751f171bde04401acbddc71a81b71a195f74301944d73e1886e889163e719b163a46dc145db8a31427e3451351829f121598db120450360f85a7b30f0e041b0ef334200e75550c0cb469a50b8b0e640b22c6080afefb0508f8b390072d9afa0694ebeb04d4008404c36f2003b7da4a03b5e5e903425ce701fcf090018aaa500182928b0112603d
  | 6, 1 => 0x659c1a78653667d86455fb33638a249361bc536d5f542ded5f3e9b105ee01e1c5e540abd5b9ff6d75a663c1159e07bb957c8972c5285d2f051b16e5150d3b5b04f4675c74e2ffb6d4dce4ba54dabe36e4c65983e4c06e7864b29f2c94a9ddf6a4a751f1f4a501a0d499f19ae4996b8ec494068f64910300648cb8ba948bbeb504798b6294637ada7449fb97144460e5c4441741444099ede43bc545e437d8b7f433ec29143008fa742e5c3df4287132741b0659940bda86c40a3b3863b801f053a26d96d399ca66b397687b1393df5b3390efd913848117737d9ef1636487f0135abe04d358d480d3537f899352ee47534e41ba734d6177a332976b233054d3b
  | 6, 2 => 0x91ef97289132a1139130054090b5a53b9062c41f8f6e5e9c8e72be008e58c91a8cff9f0a8c7e9ded8b14505d8af98e908972880789222203885acfb5869254df86410cf2857113ac856ec4e784c46055848fb5f9838cf90c8268ca73817645f3813a7bca81357f0280bd7ff27e7a98b77e60a3d17dffc10e7d1812c87c198fe07b80e0d17ac6c40f7aa3c06379bff56a799e7086788d0285782e51cd7803523e77e3282076ade485758e1915747577fd744bcd4e7445d9ac728ae19f704f405f70362a276ed843656cb46a0c6b87f51f6b6a8db46aed91dc6aaa787e69393e0e6921a5eb6890b5bb6888f6dc67f910586711cf2a66c80b756685bbcb65b8335c
  | 6, 3 => 0xcb41f3f9ca098e08c9dab419c99fd69fc7d0788ec7ac3e4dc7a5af52c72d62cfc6df124ec6cbd1a8c57e2f84c50133acc45200cdc2be4c71c2a4578bc1ca31ebc13e1e8cc0e48d2fc0b83bf7bfbe005bbf31356ebe752266bcaa5343bbb03a6fb9bca21db8d7d2d6b79a6cebb67a6c83b61bbbcbb479dde1b36c735ab0b46aecb0587256ae1a988cae00940fad0686afabd57362ab5134f3a9550c6ba93cae5aa7305970a6e0c42ea6821376a6762fcaa5e25b97a4d17b18a442ac16a3491945a323d1d69ff788ff9fbcd9fb9ef210199ed5c8239beb60b0995ce72299574d2198e273eb98c15e149816f00697443339938a29819360afdc92bc0a07928b0726
  | 6, 4 => 0xee1b43fded448ad2eaf3f0ade97b344ee92b20c1e8bab34ee8865fd0e828ad6be7ad1545e72101e6e7146636e708ad03e702f0b4e6a9fc4be68852d7e6804f56e66f4d47e5b63f85e5537acfe4f948cde3c1d732e335c3d3e23bf65ce2325008e2065f60e2025804e14ab7a0e054aec2e02f146adff5a6efdf966d64dea8d90cdda09adcdc34dd31dc166af8db02d8fadaa42842da69793ed94f56b4d8d4ca31d857ce59d84ea8a8d71af2a0d6f5bc3ed6882a0dd614e71ed5fe33e3d5faf238d5bc71e4d56418a1d53d5d83d5012384d4b4cdfdd3b21256d3798aa9d28d9c84d1df93b0d1191397cd9b1e41cd133ccaccb48c12cc9e836fcc3269eecc003137
  | 6, 5 => 0xfffcab18ff343c92fefb0ed7fdf10938fd0694b5fc32b63ffbdcfa7dfb7e49c5fb534a36fb439ac1f74a8e9bf6b9c127f66afed4f35dec8df34c98b7f2500e80f21735f1f204cb47f0bb3d21f09884d1ee343dd0
  | 7, 0 => 0xe8865fd0dda09adcd3b21256c57e2f84c2a4578bb479dde1a323d1d6938a29818cff9f0a6921a5eb6888f6dc66c80b75433ec29136487f0126460bbe1acbddc71944d73e
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x6103000000e10000000841040000080101000000000300000061010000084100000000610400000061000000041102000000000100000021000000041104000000e1030000041101000000000400000c0100000000210400000000000000006102003404120300048c020000144c020000210c0200000000a102003000a200003000620000230412010000000002000008410294144c030000324c0200
  | 1 => 0xc9103000000a103000000e104000004110300000c9104000000210200000c0103000000a1010000002103000000a104000000a1000000002101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x41000
  | 4, 0 => 0xc14014b1071840062822041092080031461041c61440c2
  | 4, 1 => 0x18920b
  | 5, 0 => 0x71165754f54f6cf31a6583571d61d50cb5130d24503ce34b
  | 5, 1 => 0x7833dd15c1d10db54d6c478e3cd4c73df41e70375641c003
  | 5, 2 => 0x3a179c9031e45a28c37d36170d545155740f0e21c28603c3
  | 5, 3 => 0x3d00c33863d97185644139839962e58d65d10a034268441b
  | 5, 4 => 0x5a17833d434d883866382952a1f5649d990312111e3dc08d
  | 5, 5 => 0x7199c23d585e74f4155cd2d04e64da3ce3515250a66cc5d6
  | 5, 6 => 0x6d63c39110c3a1161680e0da3c33cc80c6a28955943d9568
  | 5, 7 => 0x6997595173183d20c77153d19103543e670c34885e0cf69c
  | 5, 8 => 0x1154d324820
  | 6, 0 => 0x35b41084d0c341d51b55555536335f39c70f559490615410
  | 6, 1 => 0x6dd5df54d3d06d04214293479556d034d4510d00cd38d54d
  | 6, 2 => 0x5430d054356654d54340d3836e135e4036d008d415355563
  | 6, 3 => 0x4104036db5d034e6d50e539b35b7435430cd55988da536e8
  | 6, 4 => 0x91589e4d50d5a9b35835b34da1854f58d0d05536d58cd7c3
  | 6, 5 => 0xcc6d54106d86d735908d3653559103530c30db34d40d364
  | 6, 6 => 0x4104100c361556179d0d4a0d4126cd56841440356635b0d5
  | 6, 7 => 0x4569dba9b6cd3430cd3cd42069034359d6eb54f422a5b55e
  | 6, 8 => 0x4134150c354755541935536235b6c34d03433434150cd350
  | 6, 9 => 0x6d041b5556d081a82242969741550c40d5500cd7106db0d0
  | 6, 10 => 0x355141b56a49b6c30d56c3350410a50
  | 7, 0 => 0x1b4100d06d035b55535540d343
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_57 roots_57 6 s ws hint
  | 1 => checkCutEntry dom_37 roots_37 5 s ws hint
  | 2 => checkCutEntry dom_28 roots_28 5 s ws hint
  | 3 => checkCutEntry dom_53 roots_53 6 s ws hint
  | 4 => checkCutEntry dom_60 roots_60 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_37 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 61 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 61 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 76 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 76 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 18 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 18 → Z 7 i = true := (range_split z7_0 z7_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_61 goal_61 := by
    have h0 : isConstB dom_61 goal_61 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_61

theorem low_61 : Lower dom_61 roots_61 goal_61 9 := S_61.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(4, 0), (6, 2), (10, 2), (4, 20), (4, 36), (6, 22), (6, 38), (10, 8), (12, 8), (24, 8), (12, 28), (12, 44), (14, 30), (24, 16), (26, 18), (24, 28), (26, 30), (42, 34), (46, 38), (42, 40), (56, 40), (46, 44), (46, 62), (56, 48), (58, 50), (56, 60), (58, 62)]
def r1sG : List Nat := [4, 6, 10, 4, 4, 6, 6, 10, 12, 24, 12, 12, 14, 24, 26, 24, 26, 42, 46, 42, 56, 46, 46, 56, 58, 56, 58]
def r2sG : List Nat := [0, 2, 2, 20, 36, 22, 38, 8, 8, 8, 28, 44, 30, 16, 18, 28, 30, 34, 38, 40, 40, 44, 62, 48, 50, 60, 62]
def mpG : Nat := 0x7ffffff
def pool6G : List Nat := [50775875125248]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 4 => 3
  | 5 => 18
  | 6 => 11
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd410d00782c0ff4931ef8287
  | 5, 0 => 0xfda217eafcff0cc4ddb691eadc8a5da9b6cffbab9e703c39955d246d93787a548c8fef7d7a48f00478657e982d5e13cc24cca6a3226651e710f81cd20d4f12330aa3934b087e73df
  | 6, 0 => 0xeffd9163d1229a47b9f5ec8ea92b752490cbb5b285d3f3cd616ad6cd5f32b75e1a3d9d911a38d81412ad2285
  | 7, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaab55555555540110028282828282828280055115500551155aaaaaaaa000000015554000155540002a8022002a8022000505050505050505
  | 0, 1 => 0xaaaa0000aaab4141414141400002aa82aa82aa82aa8500050005000500088aa88aa88aa88aa0154015401540156a802a802a802a804444444444444444
  | 0, 2 => 0x2aaaaa802aaaaa805555505055555050aaaaaaaa0a0a0a0a0000444400004446aaaaaaaaaaa80005555444455554444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x308254188a44188204
  | 5, 0, 0 => 0x98925428c490954624014b11150a500c412a0ca853d4701240b31250051892592c449401470104aa34a00f5124ae428c4d6214622ad4a2495075
  | 5, 0, 1 => 0x701154a3124ab5
  | 6, 0, 0 => 0x38092551d4492a186249500600c49401411124a8500d2543d4624950a6189a92a18031150a51d0492a1862495886
  | 7, 0, 0 => 0x3124a85
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3bfffffca10320ebd8000d7bffc0001e478803fff94279be284
  | 0, 1 => 0xdc3bfe1900003ffffff8641d00adea1fe00001efffffc256f50e6
  | 0, 2 => 0x3ffffc27f5ff7bfffc5080003467fff1007fff2e6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x70fffe714332ce3c1be6bffffc10a1f07d0a320ca0019a6387
  | 0, 1 => 0x7c17af99671e33ecffc6619c00b8ee0fe61981ff3ccfc05475066
  | 0, 2 => 0x3fcffd47e5fc78ffcd7ae0e02e47fffe3c7c7f46e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 27 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 27 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 22 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 22 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 22 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 22 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 5
  | 5 => 32
  | 6 => 24
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x958e572355efe0d341528b02198fc3150e980130
  | 5, 0 => 0xf4d1c4a8f02ec419e94d4757e4c0070be3289260e276f2b0ddf667accc604799ca011d10c6330426c16885b4b0904dc9ac1fffb2a95ca7daa0d445b49dd492579bf2f7f898532ea0860526837430300b69386e2655d22f785520dbb9539a1009482ccf6f3b0dd74531c95a6222ae17d31a6ed04717b655ee0c99170a0a069275
  | 6, 0 => 0xfd6d7d12f9219bcdf438b0ceef945754e96adfeac872f5e8b88e7d9fb0c2758fa4e5cfaca21300479e7b792b9c0899408159b5297d2307bf4a8681084a759e84482da8f13ee011902957f7c720b8053b0cca49c00c99170a02274ca801faf53b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x60880000061020000c200001044080000000000021020001c2000032440800050800000a1020000000400000006106090000008101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x10100
  | 5, 0 => 0x7d2822462542cb39d3722cba98765432
  | 6, 0 => 0x393323999233293933399393
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_30 roots_30 6 s ws hint
  | 1 => checkCutEntry dom_46 roots_46 5 s ws hint
  | 2 => checkCutEntry dom_60 roots_60 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 18 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 18 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 11 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_62 goal_62 := by
    have h0 : isConstB dom_62 goal_62 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_62

theorem low_62 : Lower dom_62 roots_62 goal_62 8 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(4, 0), (5, 1), (33, 1), (6, 2), (10, 2), (7, 3), (11, 3), (35, 3), (4, 20), (4, 36), (5, 21), (5, 37), (6, 22), (6, 38), (7, 23), (7, 39), (10, 8), (12, 8), (24, 8), (11, 9), (13, 9), (25, 9), (41, 9), (12, 28), (12, 44), (13, 29), (13, 45), (14, 30), (15, 31), (24, 16), (25, 17), (26, 18), (27, 19), (24, 28), (25, 29), (25, 57), (26, 30), (27, 31), (27, 59), (33, 32), (33, 37), (33, 49), (35, 34), (42, 34), (35, 39), (35, 51), (46, 38), (47, 39), (41, 40), (42, 40), (56, 40), (41, 45), (41, 57), (43, 59), (46, 44), (47, 45), (46, 62), (47, 63), (56, 48), (58, 50), (56, 57), (56, 60), (58, 59), (58, 62)]
def r1sG : List Nat := [4, 5, 33, 6, 10, 7, 11, 35, 4, 4, 5, 5, 6, 6, 7, 7, 10, 12, 24, 11, 13, 25, 41, 12, 12, 13, 13, 14, 15, 24, 25, 26, 27, 24, 25, 25, 26, 27, 27, 33, 33, 33, 35, 42, 35, 35, 46, 47, 41, 42, 56, 41, 41, 43, 46, 47, 46, 47, 56, 58, 56, 56, 58, 58]
def r2sG : List Nat := [0, 1, 1, 2, 2, 3, 3, 3, 20, 36, 21, 37, 22, 38, 23, 39, 8, 8, 8, 9, 9, 9, 9, 28, 44, 29, 45, 30, 31, 16, 17, 18, 19, 28, 29, 57, 30, 31, 59, 32, 37, 49, 34, 34, 39, 51, 38, 39, 40, 40, 40, 45, 57, 59, 44, 45, 62, 63, 48, 50, 57, 60, 59, 62]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [51879698497536]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 14
  | 5 => 206
  | 6 => 871
  | 7 => 950
  | 8 => 262
  | 9 => 24
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfc2bb19cf3813bf4e7691036e61d9c69e2ffbf05e08ae00fcad55300bafa36d5a278a3c988d7041e6a10d75f53e1362d4b3517e5156b6e3b
  | 5, 0 => 0x50f3dcd350ddbdf750541fd44b16da6f4962665c48934fbb477eabe6476b3e1746b511be442a08b743903d4841a04e89417bd4883fe52df23f7c7f773f6ec3dc3eb9df1c3e86aaf23e22232a3c8ce5a53c6981e43b3502b63afd7d263a77aff739e0956c397e5d1d38bdbfb234cfeb053237751c30e0bebf30a11d482fa5bdb12e40a4a52d9a19fb2d11829c294aac7d28b93e1f2800430f27563fc524de9966243e4d0823fe11041fc07e3316aed8d41609be46158e1e0c13e9967f1159a34b0e7a5b300bf766c30bdfcfc20bc6e6f1083e073e07d7c5ad07ca27d50685f6f405c9ec2705674d2005184ff10435711e03385c1802936ff200cfcb440027bfd8
  | 5, 1 => 0x9bcd433d9b75520c9a82e5fb9a2bf01498581c419743bc2d969e63e294a818e693994946917fca7d910ba78890bb6c3690495d7590203fc38faac8308ee8de078c45f2bf8c2550a98bfe8a228ac91c5389750f1488d7041e87f02a548684254a84ddbce1847d8f7d83fb2164834447c47fe755887fe4f69f7e7fdd93797a5da77850a12a77d15b79768a079876711ec77646e57076381fa074cb591b7391d6ac734f38d072f4989172e5940a7283b5fd710e996b6febaf636f9b0c806f7e328d6dde98e769dd072e6926680d67bdf88b65def646647e1b0563ee2ca259c3a9e558a6c22b5744c27d56df9b27563e75ee5627b42d55584c5b53f8470b52a64765
  | 5, 2 => 0xf33a3f1bf1c81fabf1b5a91cf1b32480f1523b9cf12e5d20ee72220dedee7f9aedd9d151ed19a303eb31eab8e9aa02b2e889f0c4e848b30ae6f4de42e649a4fde5fcd05ee5a23882e3cabd95e2c9cef0e19d9642e08ae00fe02017e0df38a196de7d37a7d5c71c57d4873f04d2007e2bd136a4f4cfcd7821cdbb41e9cd1ff9a0cd04f49fc905a81ec783783ec7239f79c6560086c46de1bbc3a13398c350fa01c2e8c793c1eefa53bc711688bc1167fdbb87f5cdb8c0c18cb70a4230b5ed5a76b5e5dddfb56b9b50b56752dcb4acd3feb347baf2aed21b03ac82b993abe9b9bfa930e2c8a547dc37a508b4cba4bbeb4da2e591e69da602639d49c9a59d1fefff
  | 5, 3 => 0xffa6bc03ff2596a7fe12d544fdcca487fdaf615afd6f97bdfce2aeb7fbb5df5efa926ffefa3fb1a1f6fa0d0ff4e8e9c5f4a21c82f346eeae
  | 6, 0 => 0x109b9df4108d56fb0ff8a2310f9ed38a0f84a5c90f7e5fa20f7c311c0f7a172e0f47b66e0f46a7b50f455de70f06c4770eb489f50e8c4c7f0e8a79250e2430830d446dc30d2893920c44bbe20c277c5c0bee38290bdfcfc20bc7e6190bc6e6f10b132bf10a912cb50a532bb40a4a5c0309fa4f0908e79ed6087aaa9a0839aceb08251c5f07e6888507c589f607c45d50075ece2e07033fe306c42f0906957de5068d64cb06071a810603c6a8055651ac04ab5bb5044a801d03770d53034a21ae02f8cf5802b86c9002b860e00221063e0217c3b20205f0cd01bc72570188a9370182fec10161ef600148a066010741e300c79c9100bf18a7009842f400372fcd
  | 6, 1 => 0x258b2779258269012581879a252a91b3251ef192250421aa24696b63241b8b14233db2a2233c9c0123186c702274063621ca63be2140c59b212233ff21132af5210ee9db20ad7c04208de6062073aa47205b68722023dde11f17b8491ed577a01eb46e121d802da81cfc2d911cc1f2411c7e6c1c1c5cfef31c36cdd41b9cb0c61b9b9bdc1b60e7e51b3a2e0e1b1ee1621adf809119f0853419a72f86199f7454199dd3761901924818fa96ac1857e3de180a3236177c24c6173afc241682c4e016242c4f15d769f6153d1db2150c972314d63f8d148e9b8613d5a5bd1374ab17128bf46911f1a9ab11ed5c4b1190d3e31100321e10f67c0110ee47b110ba5bd1
  | 6, 2 => 0x39ebfaca394b65e8388ffbf93851e2be37c7bf07365086963631e395362447b534df3dd534dad269348afa5b34666b693460b930342f846733ff08f933bdeaaf33678fb1333c467d33062eb732dbf56031e3c10731dae6a731c1fdd63160690b315a22e4302cd19a3026e69c3007566a2faf64e72f89a8812f422ef02f19cddd2f11e04a2ebafa892eab957c2e32632a2dea79f82da3a95b2d50a5e42d1c2e652c9fc04d2c8f0db42c62e6d52c3ac6742c257dbe2bedc5d12b98e5632b084b482b02aa232ad870cc2aabb1002a929a7f2a24e02d2a0041d929f9425f298c2afd28e5c10d28ade84b2871412727ce063b278d094826ba889826b7d6d025e1dcf9
  | 6, 3 => 0x4d09a9da4ce49b884cde6d654cbecbbe4c4e0ab64bc651ac4b4b019d4b2cec4e4ac1637a4abf4c704abd1b06495571e848cd45d9489d831c48939a12480143ec47ec95a34766eabb475e2c4346f85e634697d1b84692afc446875a8f465d31f04659b8c745f19337458f07bc457a8313456247554545e69145185f4344f42fb2449884db4475245744440e7b43bcc704429cb51642974ac94282e4ec4239efca41d881bd4107a29440df738e40c8f13b40903154406fce263feea8743fd957b43fbf8a8c3f1037213ec22c683e90c1713e86aaf23d9ede943d8d64de3bb808923b6b14453b3834973ae728893a9da4613a8d63b53a6624b43a3c85f83a32dc32
  | 6, 4 => 0x5f7aa1d65f1c9e2a5edc5c8f5eb89c145eb205e85e5b70485e5663c55daec0b05d2c19155ca634445b45a6f85ad560095a4964f95a3605d159f26f1259c3a9e559b980555983b15e58b9e38858a6c22b58908bd95862532d57b3187357825c0f5744c27d56f5730956ae815456792ce95613ca6c55f2840455ca62a855c8a3b055a1765f556ed50955371a1554ad7aee54a53450548e238c53380846528e863a52453af75214bd6151b849e851b244395158a95c5146497b50818a0150645df8502e59365028c5444ffc86634fe6bec14f6c835a4f3ac08a4e90fa4c4e8adf234e4f9ba04e14da6d4e07c3154e0141004df8ac9f4da0b7784d65a43b4d4d036d
  | 6, 5 => 0x70000daf6feee1176fc691696fa0e25e6f4713b76f43267a6eff79756ecc442a6e3138026e03afd66dfc5ad16dc13ed56db9b6896d82585f6d776a776cf0f31d6c4e18946bfb27c86becfc0f6a0d4c9969dd072e69ad4ed06944c2086917c9836913516c68f761c66897d79068748e976827da4e680c1e0a67d0eb4d67bb5db4678b09a967536ca3673217fc666e21ef6631fe1565e3bff165dc1e2065d9ab4365c5f2b8654556f8652c047b650f0d3064cf33c964a8620864a661e66493b3bf6481c1d7641041cb637769f7633c8d06632c47a5624b9168623337b561ca6bb661ae30fa61a4c356619b4dce60b032206098bb4660813d545fd583ce5f85e0a3
  | 6, 6 => 0x831778ff82cfa07482cc0271828ade0d8280c95f8213076181b4f64f81747a6f8108361680b4e34280a2987a808c1c837fbec0ca7faacd9e7f4b00877ea1d9107e79ce057e2034de7e10d5567df921747dbbc4cc7da2894e7d8764d97d3fd9627cb0de5c7c2cfebf7c11c9137baad70e7b987f877b442cbd79f1ee44795e1f51794d52607936845578ed213978986e6777f91bf077aae82677a466f276775d3f7672d44076609e71763f765e7627408675ec39a974e1e1c974d6bad874d0eb4f74a8a451749abc437470195e7449d02c74297a2b72ae08b5727aedcf726fc1cc726e3c9d7200ab40714c526c71379ca170b7953a708a59d9707e76a7702aa76d
  | 6, 7 => 0x944b850e941216f293fe2d0c93d56d5a93ca2cf2930b6e5992d0840492c55fe792b885a092a0ab0b92661d1b91dc4cc4918326d4917bae9391412051910ba78890f6216390be0bcb9017b50c9009eddf8fe838288fd81e138eba20778e8a99d18e52f9b48d830c3a8d81c0e78d66d34d8d07ff868cbff8ec8c95ff338c749b948c6288118c4a396e8c48007a8bb345848b8912128b57b3da8af383118ac6e3ef8ab3e19a8aa55da28aa378ed8a67f2028a5051d98a28ddbc8a1a1f7f89f7e4ac896d723f895621ad88d2b7cb88c1f73f88931dff87ffe5a58684254a85b9c689859e700b859ab80e845feaed8456872d843460b983ec2791835a657b834447c4
  | 6, 8 => 0xa655fa48a6299559a6293a7ca5e3c6f8a5a269a9a564b980a519f432a4dddef6a4da6df3a3eecaa3a3d26484a3b84ff3a3a6d682a389ee32a3752aaea32969cfa2e16349a2cc197da2a12c99a290a684a2381214a2243cc4a1f0748ea1647ee0a13f43a2a0c7d6109f9e76dc9f73208d9f5edee09eba257d9e6cc6c29e3ccd099e0c9f679dbfbcdf9d4cbca09d1fefff9cefb7ad9c96329a9c8df8dd9c833b139c7542e79c1b4a029bcdb1869bb312db9ba3c6899ba24f159b5bad729b4cd0a29b1247979ae074c49ab7f3729911120a9834e77c980b52779790f0c6974d3d1696b7b78a96717ac996053d6d95ee0b1e95bb3360948a744994626eef944dbe02
  | 6, 9 => 0xba04a7adb95ec9e6b93516f9b90d70dfb85a30f7b84aef4eb75e6be4b7470cd9b7277feeb71a1d14b69f1060b68197d4b63e729db60d4a47b5f53973b57ad505b5698446b547dc24b4dc0598b4194683b30500b0b28a3c09b266f480b1aca52fb16d544fb1497049b1319265b10769c6b0f4dc1eb0f25f79b0476abaaf77a220af6b10adaee5192dae9bbc2eae505ed6ae35112fae25fcb0ae0b0b5dade74b8cadc6c0b3adbcb9beadb4fe98acd3d68dac9d4a5aac7f3c2fac670bebac59af4cac351265ab23472dab0731fdaa838f8aaa6ee141aa51c356a9be2e21a97081b0a93f5ea9a92ad514a8f1578aa87024eaa827425ca7cf13d7a777c67fa75affb6
  | 6, 10 => 0xcacd1acccab22979ca7409bbca2688acc9fe73b5c8de6975c87cad4bc85bf6e1c7f15d39c78da67dc78d3d46c743236cc7094a1fc6f5b774c6b20d2ec68048adc5efdecec58ec249c471da8fc42a0204c4160743c40b2a55c3a85e1ec3966ccfc31b06e4c2b4c572c2a39952c1f6529cc1dcf752c1d17afbc197ddb8c160cd81c095e8bfc058724dc04bae35c04b9ebec0467bf0bff1ba98bfd9bc60bf6d3b01bf666da2bf3cf82ebf287fe2beb75db2bea074a7be90df57bdf6ca6bbd91f716bd6ef42cbd560b39bcca73d7bcb9a22dbc4c1ab8bc3bcbf3bb7992fbbb766a8abb6a0ffebb131a17bae3eb25bae0efa3bab45a19ba72634bba5399a5ba346190
  | 6, 11 => 0xdf6700f7df530dcbdf4ab76edf1779a3ded3f68ade4a193dddd0f9d3dd570c16dd4ac97bdcb5a323dc98d8b4dc599b37dc558e23dc0ad9e8dbf27e72db37fd73daa9fcebda9e7aa0da5f324dda3b0331d9a375ced8db6fd8d897ba89d7168eb6d6b691eed5a81f92d599aa34d5424eacd4eb58c5d41ac234d3e6899bd3bf4f84d38d21f9d3770c60d35ceb78d316ce88d2e32d08d2d9ce45d2ce22bbd2232dfcd1de03e0d1807c7cd179a6ced083e319d07ea66fd07069b6d059a9c2cfbc8779cf41c2f4cf202744cede1d6dcedc2277ce25d52dcda49afecd997d95cd830333cd075ce3ccbaa6a8cc3f332ecc122ec9cb5a69f6cb41e1cdcadfa874cadc2f4b
  | 6, 12 => 0xef7540d7ef2c32a8ef0f6028eecc850ceeb932cdeeb193b9eea26becee8b3de7edec1ea2ede65403edac0d98ed362d38ed2b0135ed00c7deec5b7ee6ec356351eb928ecfeb853b89eb7d972beb7d7c57eb4cd050eb1e6bdaeacae340eaba2cb7ea89b7e5ea5c21c7ea58708dea4bb91ae9bd8c82e9ae7affe95a24fae843888de7cba210e7c87bd9e76d89a0e756925fe74c990fe6f6f846e6f6af28e6de0f75e6cfef37e6b6a718e65dcb42e649a4fde6343fa9e61ea7a8e6114e74e59a94f1e54e4e0fe4dbe0a5e49552ffe3fec75ae3f04b79e2ef6fe0e2505dc0e2464912e23255e6e1bae781e18b0b7fe140f86ee1370215e1296158e09320f4dfc81d7c
  | 6, 13 => 0xff2d4a6cfe7464c8fe355e79fe1062b2fd1ae4ebfd148c92fcf85638fc7a3de2fc42960afbf4e4b0fbdc5923fb79ea8dfb301086fb1bbae2fb1945a3fab7331afa737dcbf9fe2a32f9fd658ff7b8c6b5f7975a68f73d9dadf73444c5f70cbfe7f5cabd20f5a28c66f552cfa2f43eb466f41104c1f3556a10f30b30bdf2b3ae86f25fa65bf24f3daef243b559f0544636f02e9329f0119909ef805e40
  | 7, 0 => 0xf88b3880f5e8c8c0f47b66e0eeac9300eabbbcd0e8c4c7f0e42e9630dea00600ddb596b0dc46a8a0d4c96070d00b0500cf96de80cf9380f0c79b8d20c7515ce0c2225300bf0099c0b953e880b91b6850b70e1e80b1e92010b0ab8450a9cd3050a37a9f30a35091a09eb7fb1097f4255095a8d790945fced08e31aa608c04d1d0835910107e50f9707e0118d07d5316f07c7c2ea07c589f60756736a0730cf0006d1977a06a21a960684991f065e50b6063e63f905e0220305d7d4d705806f9705406a46052d9e0f050cdc22043ba35503fcd6e203834602035222fb0351243e02dd52e5023e56a50229a829015f4010012d94cb00a5f28c0069d0220010041b
  | 7, 1 => 0x2116d1c721090dae209745b2208cb3241ff941171fcef5c61f0fd3db1ec849061ea10e361e4340ea1dfd94721de93ccb1de8e6291dd645d51d714dfe1d64beba1d55a8d21c6ef0421b5aa7ce1af080381abeb4041a5571791a0a201f19d6e25419b45c24198a28e3197fff53196c97d4196939d2191f047118e90b6918b26e22188c8d0c186d412918570ad7181b6ec817b2df75176a6ff91769b9701768cf8b1703f31a16ca4299168f7015165dfe40160aab6c155737d0154ef3781525de6914c71e6b13e16ae813a781c71357233a130e3cd91182c6e91159d12b10bfb41810a586571099f4e710663e751039159510200e991007fdc50fe3bfab0fd56a83
  | 7, 2 => 0x333fecef32d4864e32a284ca32814999322f4985318d6313316e3c87314db228307b48703050d8d73032c0d8302c87ea2ff0c8502fe696962fb5d0db2efe1d172ed106232dccac912dafee422d7eac952d5d0d202d4ca52a2cc6f9c52cbfb75d2cb9c5f12caf1be12c5db9652bdb38e82bc4f4362ad101ba2aa184d62a9ce4ac2a7ffae22a7dc5052a71ab6e29a3862c293af7802920d6ee290c466228eee6c9289037b8283b0d95282e0aca27f8177827d136052651f78025fd7cc6258c71b6255eaa502554a61f25492096252ce78024b8d037246ee10624394cfe23c56da62336a1a422f2c6a322a39c5a2215c11621da66e821a0019821701c68213b8299
  | 7, 3 => 0x43fd432643f8ab5743e3fd0e43b2a68f436ce94c430ac6c242f9159c42e4851042a5c7fd4200541c41e6977c40f0d3c740eb971d40e06b1a40580cfb3fd957b43faa646c3fa78b803f73c4e33f64b0643f13f64b3e7f362e3e471fb43e118bac3e098a5f3dec9d2e3dccbcab3d7d309f3d1bf2473ced2cc43c7bdb083be010773bd5fbc93bcdabd33bc75aa43b53bcc03b1805a83aba81aa3a8e31643a6fbc5c39f7320a389113b2382d8f773820348c37808de03729f2733705812c36dc39d836c90eb036950bcc36271d6f361d9e3a35fbb2f73582312935389f973532e67c352d7e5734decb3d3471f69f345c3685344dc783340feda733f8b6f9338c9ad2
  | 7, 4 => 0x52504350522c9c1952084b2c51ccfdab51a26a8f5193c445518fdc61513f899f511914bb50f4e59f50bfd8285068e2414f5a6fd74f35bafb4e8393474e4876704e3475334e10be834da0b7784ce7323a4cc021bd4cacc4fc4ca9aba14c7d48184c3196cf4a632e214a5fa1184a4cbebc4a16d0d74a117e824a04c69849ee2667494860864922247a4910e1cf48b5303e489636af485ac8da4810d7fb4808953047bcbcaa47b8b246473a6d924732366746ace627469f3873467e11b7465d31f0464aa448464827a34646e00c463f6b224623f1104615dd324615104045eb319d45d5b36a459d32e4459604e5458f1ecb455f94b3454de4cd44dda792442669eb
  | 7, 5 => 0x65df9c0165d9ab4365d46e9965c94296655c4e5a64e5e39264a3f10764984a85644d283364499c76640cd66f6398e38262fa632862ef45bf62d8cb5d62bc2e5c62b211d5628d6eec62626a1b624689f461c69d91617b5421610788a560b03220601407685f7c50d65f6dd4f55f00935f5e34319f5d97f1e35c8048ac5c4617e25c18b51f5bb9c0fe5b45a6f85b1a06355b04eb6c5ae48a735ada60e35ab8a9c85a49f41f5a2687af5a0f56b159e3c8af59c7a2b959b16c6759a1e07958c852f75874c9ef580f57e757238dd856d76f905637f9c7562ee55155b0e7c0552e066a5498b4a95496d325540d25dc53e24d0653878570537ad3725356191252c4bc56
  | 7, 6 => 0x798dec2e794613a378bfd33b78367974780ea2eb77817eff77496a0976f1123b76c426967696cf1f7691306e768b95547668f3307588598475187efb74f44fdf74f244e374391d8f7389ab1572dc9b3e72949a0a72929234728a4963721cf68871cee00e71af636171ab3a677148469c7126115e710533a270cbec127095893270827fab7050cc06700eb7ac6ffe95486fd038096efe08486efc04706eec8df16e3138026ded82b36d567dbe6c3ef1636bd84a996afde7bc6ad9b6196ad93c0c6ad5748f6a86c4cf6a4a0e886a36bc496a161b4269b9a14269b46fdc69956f2568ccd48a6885ccd06821124f677efbbb6752dea366f87fdc66e6d34666cf6ef8
  | 7, 7 => 0x87a505d887997d83877e346f872ef2b786eeafff86bb989c86ab4905864cf5ee8580cb7b8577d8858569583985676133851b0f9a850d081f84ac2d0784652852843161b584224d36841371a88413062b84075be383f83416839e5a0f838cae8a836dadd382c0ac9d8280c95f8232e66481acfd11816d22cc81573a69814fd14e80bf11f480a2987a8023194e7ff196777fa181447f3d56057f348d087f31b5e47edca55a7eb814087e7c2fb57e7658d47e7089337e45d66b7e2fc5837e2e4f667d6f894a7d197eef7ce0aeae7cb55eb97c991b207c96fbdd7c024af17b9edc3f7b1b91967aaad3e87aa0aa587a9d90c97a083cc179f474e879eb1b2979cf9fd2
  | 7, 8 => 0x9b9703f59b6f9ad19a8cdd559a43ff86995be1e1994e82a698d3324e989fe9d897925b579747c87496f4423d96de716196d0132196b7b78a965d0a0d964c72dd95ee0b1e9594c00d95546bd0948d2fdd948312969478e906942c4ee79400e2b093e899989386fda9936f4b1e93662adc934ff48a93384e8a92f9ae42926e1ede926d1fab912ace6d9103db518ff3586c8facd3798f8ed6c38f16b5ae8ec451bd8e62c1308e1bf7958dff31bb8d3ca74e8ce2148e8cca85dd8cbb13f68c6310518bd4c2288baa2aad8b90331e8b8379158b7132678b69e9128b4628978ac431318aa3ab568a8e52cd89ca6908890bfb0b88d4431e88869c0b87b698fb87a82a1f
  | 7, 9 => 0xac7a8dfcac670bebac5f4282ac2a5629aba47018ab6b6daeab627818ab590dcdab49c28aab377bdcaa77224aaa5036e3a9925c3da8ca7341a87be044a76b4f4da680339fa655fa48a61023fba5fb4e81a5ef34eaa5bca11da593c971a56dc7a2a55dc5efa54714f0a50767fba4f34512a4da6df3a4da518da4d427cca4cfdf58a4c7b710a49c6fdfa42b71c7a3ea8041a3a0eb84a3731f65a3451d52a333f748a307e057a303ad69a23d3a6aa1c22db6a18ed7a9a13530fba0c6aa12a0ba2447a093d74aa0855b699fe6f4df9f67cab99f65ca979eddf8a19e4ff7719debb0569daa7bcd9d9623759ce4fca09cbf3d7b9ca607d99c7c6d9a9beb460f9bd8d400
  | 7, 10 => 0xbf1f539ebeab9042be9b00bdbe03b075bd5cac81bd5c6ceabd012136bccc3fbdbcb2ce6fbbf9644abbe92203bbc0f54cbbb787a8bb7be6e9bb37a523bae0efa3bad8312bba4d6184ba3fb5e4b9c476c0b9aff4dbb976c444b9238bb6b8a83227b8997bc3b892642bb86e349ab8387008b758a4ccb7570902b737b8cab6fac3c3b664b205b5ed0ddcb5e3ae30b5df2d63b57ac8adb5636fb9b5627960b55927edb520c544b4e8245bb47aa5bdb46a988ab4053364b3535c9cb34d471eb2cca7dab18896bbb146c193b1200722b0e9a2f8b0c0f706b08bf13baf88ed45af5930fcaf552038af0603d3aee5192dad5c62cbad4fc582acebc603acbf819aac8550d0
  | 7, 11 => 0xd0523ab0cffefdfbcf73c5f6cf563f19cf0bdce5cee2179ccebb68a3ce8dcdf0ce8805dace32cfb9cd8357a1cd330f57cd2585cccc7b4a84cbde152dcba64ec0cb14503ccae7dc61cad584d8caca598cca3d6bbfc9854c91c9123dc7c8fd7c87c8d21028c87fb9aac85bf6e1c83b9b3dc8002be9c76aca4fc72a8082c71e4066c6d01dfac6af14d6c5c197f6c57caec6c50fba8ac4f17c22c4b98e87c48380a3c47ed87dc44c184fc43ee399c3a85e1ec3583e79c3404222c32274bbc2aa9be2c298d698c281ae0fc245b8f5c204e40bc19366aec18edf55c182f155c17b45e8c1438dfbc0dd1e2fc0c2d2c5c058724dc035b94cbfd83e40bf96011cbf581b4a
  | 7, 12 => 0xe34e74c9e2d452cfe2cbffe1e2b50a36e25bb276e257e2a3e1d5d790e1b40182e1875ef9e14d2e2fe0385a31dffb111edfd228b2dfce5343df99d6a4df51b9fede91cd35de694b7fdd570c16dd22f5f6dc91ce6bdc8fc509dc7a461adbffd1b8dbff3966db873ec1db136172dae2e9fed9b89b17d9b07ceed9a4f755d95feaead95dc4d9d9137c0cd8df31bfd8681368d80be5c6d809fbf4d7caf959d78a46b3d734ab98d632e366d5ab43d9d5a576d8d57fac65d51f7162d51552b6d4f171c4d415874cd3e45aa5d32f5de1d317d4d0d2ffe58bd2f4a6bed29a875cd20ca5c7d1c7e360d1967357d18f4277d1689b67d130e37ad10ff778d10d190dd0eed897
  | 7, 13 => 0xf0ccf46df0c49457f09b91ceefa703a7ef520e25eeb49d42ee570dc6ee2ae944edebceb8ede65403ed8d83bded49a4baecf958ccecd82439ecb91f5fecb36f5deca61c17ec72c60aec2cbd00ec192f01ebff9629ebe8a748ebbb6a07ebaa9873eb8e72e5eb1e6bdaeb1daaa6ea8d3e5aea5edef2ea2a795ee9fafc7ae9ed0cc6e9a37503e9447cf1e942831ce88e6a2ee865be06e817d8d4e79d5b38e7948539e789f63ae77177a8e76a858be6e489dbe69551c9e669c3c7e6538932e62b425de60e9ef2e5f4f2b7e57ab028e54ed277e542f83be529538ce51e8298e502a835e4c24b84e4b821f4e4052d0ee3a563cae38f2d78e37a1297e3789a30e368e5ff
  | 7, 14 => 0xfffea3a6ffbe385cffa45b0bff945926ff0316fafe6d91adfe4d29f0fdca56c1fda51dacfda10017fd676c26fd630203fd3ce5b2fc677da8fc457a60fbadb3c7fba0a2cafb945e59fb88fb78fb1bbae2fb10699bfa5d4e62f9fe2a32f96609f5f914bcf6f8efbda3f8ec24adf8cd3221f8552553f82e5cddf7813a1af72273a5f6fb34a4f67021e0f604e2f5f5967a7cf55f94f4f4dba8cdf4b303e2f4764a9ef3f82decf3e3cb0df391f779f390d9c5f376a56cf3733036f2f55546f2c6f385f2713ad7f25261f5f2091ed0f1de31ecf17526c4f1327997
  | 8, 0 => 0x398139f1392a121938f6b3ae3889bf72387f886f35db239334bd92e33265f799321505a531b30d7c30d6b1693069bd2d304644a530452eee2dbb214e2d2b64b72c9d909e2ad2a9b42a5066c528a5bcb4289aca2c27e4956726c74c062595651924c639ab241a19e72085ba6f2019f95b1f1e75001eb180c41d291e511d0c61251c1a73291c1160c61c02e4e51ae554351a51558f1a01f531196939d2181674c7180f157b16ed244d140ddc3211ecc40711c9fc5911b6e00f10009c120ff672820f1c517e0ee3b4580ecd7e060e9187990d4c5b2b0c19eec00bedd9ed0b0c603f0a9f6c030a6e47250a4a18090907828d0701029106940e550451cc9a02fbbdeb
  | 8, 1 => 0x813e6f7281127705807372d0801c3ae37d57e2b57c3a52057b9abeb87ad078527a98c065795af5387937382478e4f5a2779b444e73a4843a7278be2071e79695711403f870dd06eb70227bd66f0e63416ea16f056ce00edd6afb3f026a75398c6952e2d9690b0d396855adb5684ad96a67f04f86670bfc6165a802da63e033f761d112ae60c081b75f9333e95b1760205a0f56b158bcfd23552e066a5514da2a52b23514509cfade4cae6cf64c8d80f44b0d465449dfd61948a30f484691d9b8465f78f84541e84844aae86243cb07284307780a42a809fe41e4c45340fa3842409f8ab4408d44063ce83b323cc117773c8ae61d3bd5fbc93a9cdd1a3a2919be
  | 8, 2 => 0xb98f1528b9653685b806c79fb7f96484b4659c05b3535c9cb1838f47b0b62913b0b06ff8af5a155fae08364cadacd301ad7136f2aba7945faa7ba693a8fc3611a8aceb64a64e8b36a5fb4e81a3d3d878a38fee89a1cf80fca0c6aa12a08ce91fa039bc459dc6e8679d717a869d1d8b149c86972a9b4c7f429a80d3c498a6ec6897de4ccf95546bd094ea2150928a0576923c767591bd45d290dec3a290c13cd3907613238f95124e8ed4acb68ea1b5b78e6a85208e3118c78d8425078d29a2818c27a7848b1d15ca8ae474e188c8f860877f470c86ac8c48868841c1861b4d85861a5c818513d73f84fccbd184d0ab2d83b31a7d824f20f6816c4ed881555e53
  | 8, 3 => 0xfd76da79fc4e4806fc3c9b70fb1f0ac0fab21684fa359d84f9f9b931f9ee12aff87f3071f7a272fef79c521ef71c65bbf4c39d1ff42e45c1f06fce5fef7c4fd9ef073491ed652011eac36ef1e68136c5e62388c3e6044e4be2760958e2182b15dfcb65f5dfb8f64bde77eca4de53bb01de0af868ddc41370da025fd3d94e7381d7a6873cd753c3f4d6363344d5053b33d35f5289d271ba71d0145ca1ce63f497cad7f953ca5896e9ca1e5d15c9b1feafc98e47ffc82a4e78c634e73dc5a6a101c5825014c2d474bfc2afbfe3c242cba7c21cc1efc2157f87c18ac36bc11abc60c026c9e4be769f18be620e8cbd90d5bfbd880469bae239e0bab4727ab9c4a930
  | 8, 4 => 0xfffdfc59ff9fd6b2ff0a3806feeb374ffe96364ffe3e3619
  | 9, 0 => 0xfe971ab2f61649e1ee12c54de5f2c308d43a869fc708d5a6c68acfd0c02871debc1d1430b4743d2ab40748eeb158ad0fb03b1c5fa42346309393fe438f8b65ae77cbd1827319db9a46d957713e51fe3b3d084ce73ba45360358f846f242a74e0
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfafafafaf000c000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f05050505ffffffffffff0000ffff0000ff00cc00ff00cc00f0f0f0f00f0f0f0faaaaaaaaaaaaaaaa
  | 0, 1 => 0xfff0fcf0ff00cc00fff0fcf000000000ff00cc00fff0fcf0aaaaaaaa00000000fafafafa00000000fafafafaf0f0f0f0f0f0f0f00000000000ff33ff00ff33ff
  | 0, 2 => 0x5555555555005500fffff0f0ffff0000cccccccccccccccc00ff00ff00ff00ffffaaeeaaffaaeeaa050505050f0f0f0fffff0505ffff0505f0f0f0f0f000c000
  | 0, 3 => 0xfafafafaaaaaaaaaf0f0f0f0f0f00000ff00ff0000ff00ffff00ff00ff00ff00ccfeccfeccfeccfefafafafafafafafaf0a0e0a0f0a0e0a0ffffffff00000000
  | 0, 4 => 0xfffffffffafafafafafafafaf0f00000fffa0000fff0000000000000ffffffff00003333000033330505050505050505cccdcccdccffccfffffffffff0f0f0f0
  | 0, 5 => 0xfffffefe00000000f00ff00ff00ff00fffff0000fffa0000ccddccddccddccddaaaaaaaaaa008800aaaaaaaafffffffffffafefaff00cc00aaaaaaaaaaa0a8a0
  | 0, 6 => 0xaaaaaaaaaaffbbfff5f5f5f50f0f0f0ffafafafa05050505ccffccffccffccff0a0a0a0a0a0a0a0affffccccffffccccffffffffff00cc0000000000fafafafa
  | 0, 7 => 0xfffff0f000000000000000000f0f0f0ff5f5f5f5f0f0f0f0fffafffa00000000fff0fcf0fff0fcf0fafafafafafaeaeafafafafafaf0f8f0fafafafafa00fa00
  | 0, 8 => 0xffffffff050505050000ffff0000ffffaaaaaaaaa0a0a0a0ffaaffaaffaaffaa55555555505050505555555500000000fafafafafafaf8f8fffafefa00000000
  | 0, 9 => 0xaaaaaaaaaaffaafffffafffafffafffaffff0005ffff0005aaaaaaaafafafafafffa0000fffa0000fff0fff00000000000000f0f0000fffffffffefefffffefe
  | 0, 10 => 0xfafafafafaf0faf05555555555004400cccfcccfcccfcccfaaaaaaaaaaa0aaa05555555555555555aaaaaaaaaaaabbbbfffffcfc00000000f0a0f0a0f0a0f0a0
  | 0, 11 => 0xfffafffaff00ff00fafafafaafafafaf0000fffa0000fffaffffffffffffccccff00cc00ff00fc00fff0fff0fff0fff0ffff0000ffff0f0ffffafefafffafefa
  | 0, 12 => 0xffffffffff00ff00ffff0000fff00000fa05fa05fa05fa05f0f0e0e0f0f0e0e0cccdcccdcccdcccdfafafafafafac8c8aaaaaaaaaaaa8888ccccccccccffccff
  | 0, 13 => 0xfffffcfcfffffcfcfffafffafff0fff0fa00fa00f000f00000000000f0f0f0f00505050500000000ffffeeeeffffeeeeaaaaaaaaafafafaf0000000000ff33ff
  | 0, 14 => 0xfafafafafa00c800fffffefeffffccccaaaaaaaaaa00aa00aaaaaaaaaaaaa8a8050505050f0fffff5555555555554444fafafafafaaaeaaafafafafafaaafaaa
  | 0, 15 => 0xccccccccccccccff00000000fff0fff0ccfcccfcccfcccfcf5f0f5f0f5f0f5f0ff00ff0000000000fffffff0fffffff0fafafafafafa0000ff00cc00fff0ccc0
  | 1, 0 => 0xccccccccfffffcfcaaaaaaaaaaaaffffaaaaaaaa00ff00ffffffffffaaaaaaaaffffffff00000505f000f000f000f0000055005500550055000000000000ffff
  | 1, 1 => 0xfffff0f0fffff0f055555555555055500f0f0f0f00000000fa00fa00fa00fa00fffffffffffff0f0fffffffafffffffafffffafafffff0f0ccffccffcccccccc
  | 1, 2 => 0xffffffffffff0000fafafafafafafa00aafaaafa0000000055555555005500550000000000003333000f000f000f000f5505550555055505aaaaaaaafffafffa
  | 1, 3 => 0x505000005050005000500050005aaaaaaaafffffafaccccccccfcfcfcfc00000f0f00000f0ff5f5f5f5f5f5f0f0fafafafafffafffaaaaaaaaaaaaa0000
  | 1, 4 => 0xfffffffffff0fcf0ffffffff0500050000000000fffafffa00fa00fa00fa00faaafaaafa00f000f05555555555555050f0f0f0f0f0f0c0c0fffffcfcffffcccc
  | 1, 5 => 0xffffcccfffffcccfccccccddccccccddffffff00ffffff00fffffffffff0fff0ff00ff00f000f000fafafafafafaf0f00f0a0f0a0f0a0f0a0a0a0a0a0f0f0f0f
  | 1, 6 => 0x111100001111fffffffffa00fa005555555550005000000005050000fffffaaafaaafaaafaaa00ff00ff000f000f0000555500005555ff00ff00fff0fff0
  | 1, 7 => 0xaaaaaaaa0a000a00aafaaafaaafaaafaffffccccfffffcfcfff0fff0ff00ff00fffffafa00000000fafafafafafaaaaaffffffff0f000f000000000000ff00ff
  | 1, 8 => 0xffff0000fffff0f0f555f555f000f0000505050505050000fffffffaffffff00aaaaaaaaffaaffaaccffccffccfcccfcf0f0f0f0f000f0005555555555550000
  | 1, 9 => 0x5050505f0f0a0a0f0f0a0a0ff00ff11ff00ff11ffffffffffaaffaaaaaaaaaaaaafaaaf0555055505550555ff00ff00ff00ff33ffffffffffaaeeaa
  | 1, 10 => 0xff05ff05ff05ff0500ff00fff0fff0fffffffafaffff0000fffffffffffafffaffffffffffffff00ff00ff03ff00ff03fffffffffaaafaaafaaafaaa00000000
  | 1, 11 => 0xff00ff00fa00fa00aaaaaaaa0f0f0f0fffffffaaffffffaacccccccfcccccccff0f5f0f5f0f5f0f5000f030f000f030ff5f5f5f5f5f0f5f0ffffffff000f000f
  | 1, 12 => 0xfffffafacccfcccfccffccffffffffff00050005cccccccccccfcccffff0fff0fff00000005511550055115500000000fffff0f0ffffffff00000f0f
  | 1, 13 => 0xaaaaaaaaafffafffccccccccccddccddfffffffffffffcfcfafafafafafaffff0000030300000303050505050505ffffaaaaaaaa00a000a00000ffff0000fff0
  | 1, 14 => 0xffffaaaaffffaaaafafafafaf000f0005555555505050505ffffffffffffeeeeaaaaaaaaaaaaa0a05555555555555500fffffafafffffafafafafafafafffaff
  | 1, 15 => 0xaaaaaaaaaaaaafafaaaaaaaaaaaaaa000505050505ff05ffffff0000ffff000fffffccddffffccddffffccccffffccff0500050005000500000000000000f0f0
  | 2, 0 => 0xff00ff000000000005000500ff00ff055505550fff0ffffaaafaaaf000f0000505050505000500fffffffffffffafaaaaaaaaaaaaaaaffaaaaaaaa0000ffff
  | 2, 1 => 0xf000f0f0f0f0f00000000ff00ff000f000f000f000f00ffaaffaaf0a0f0a0ffaaffaaffaa0000f0fff0fff0f0f0f0afaaafaaafaaafaa000000000fff0fff
  | 2, 2 => 0xfffffffff000f0000f0f0a0a0f0f0a0a00f000f000f000f0000f000f00ff00fffffffffffffffff0ffffffffffffffaa00000000000000ffffff0055ffff0055
  | 2, 3 => 0xf0f0f0f0f0f0ffff0f0f0f0f0f0f0000aaafaaafaaafaaaffffff0f0ff00f00000ff00ff00f000f0000000000000555500000000000f000f0f0f0f0f0f000f00
  | 2, 4 => 0xff00ff00ff0fff0fffffffff005500550000000f0000000f0000005500000055fffafffafafafafaffff000fffff000fffff0f0fffff0000f0f0f0f0fff0fff0
  | 2, 5 => 0xfffffff0ffffff000000000000550055fff0fff0f0f0f0f0ffaaf0a0ffaaf0a0ffffffff00f000f0ffffffffffffaaaaf0f0f0f0f0fff0ff0000000000000f0f
  | 2, 6 => 0xffff0000ffff00ffff0fff0fff00ff00aaaaafafaaaaafafff00ff0fff00ff0faaaaaaaaa000a000ff00ff00ff00ffff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1808121240182c0a084088081606401818080840180814104018080c0440183c040a401838040a4018340c0c40182c0c0840182812084018080e064018080a0440180802004
  | 5, 0, 0 => 0x18680c08122858061c0a8494061c0581846a18018080c22501870160610a880060208001406150281028a03010680c0450c00c3e0604280c381e0a8494061d0d0182aa030e02c0c1b50c00c041a0ca86006020305d42c030505428a030980816065
  | 5, 0, 1 => 0x18000a081228b4380b030554061c0581858a1801808560550c00c0406092860060215015406290102c0ca030e854000550c00c040614289c0602058194061c0102812a03130182a1451287014090aa80c040a03091406020d02c0aa180181844085
  | 5, 0, 2 => 0xc00c043903280c38020581943003010e00ca18018080c375018706c1509280c3835030554061c0502468a0301014662451900c040a04a8c4060205019406020d01860a250e02c0c1550180818051228bc06020d019406020581844a031705400245
  | 5, 0, 3 => 0x182c68050a2860060619821430030310810a3201828121450c00c044103280c80020d01947e030505428a03030a8102450c00c040b02a80c0409000f9406061a01028a18018087a06519044380b03280c780203001430031d80814a180180874065
  | 5, 0, 4 => 0x2400c040b0328c8060b030514061c0301046a0a04854284652380c04061128000602050250060b0300010a030e02c0c3451900c040b0328700c150211943003011140aa3201870121251880c040c02a80c880205819430030101886a3f018702a125
  | 5, 0, 5 => 0x2880c040606286006020d1414061c0581446a18018080a2250c00c040627a80c1a06000914064e0102c0ca03010680a2452687016060aa80c040626091438090a8488ca4b0e0182a0450192804060628602202030894061c0505492a320187002005
  | 5, 0, 6 => 0x1960040b032870021500119430030115c0ca031e008340650c00c04062b2800060b03021030031715400a0b030542846501818120c0428c40602058194300301018a8a00018081606425870161502a860062e0a94d430032981410a18018080c525
  | 5, 0, 7 => 0x1870040602287016060a9754063b0102c0ca5c018081606501818a60812280cb60600091430030501810a31018080c4552380c040600280cb4020581943003010280ca030581836145018080c2212280c380b03155430590101800a200182400085
  | 5, 0, 8 => 0x1808140b03286006022101543003011840aa18018b82a0c50c00c180504280c340b03021406021501448a030e818c000501870040b02a8c8061c028114061c05818c0a030e0286c1550197c040b0328602202030014061c2f0042aa030305408145
  | 5, 0, 9 => 0x3307016060aa80c040b000154060a048d028a3201818081450c00cca060aa80c380b1a0154300301068c8a3201808160550c00c0c2a0428702a05021194061c05818c6a1801808c40650c00c0a3304280c1215090514061c030d008a32018080c045
  | 5, 0, 10 => 0x1780c040600280c1e020303140c15020508ca18018080c6b50c00c16060428000602030110d4030102c0ca18018080c6952380c041a03280c1c0203031464030581428a030085400145018080c0c34280c0406198914ce030102c0ca030303010245
  | 5, 0, 11 => 0xc00c0406392860060622821430030681800a1801808e20650c00c047003282c2a050a119430030101898a000180816054018080c0018280c380a0488d4061c00854d2a6f01808160650c044041a03280cdc6d048554060203030d8a030581868145
  | 5, 0, 12 => 0x40030102c0ca033c018002450c00c047703280c040608031406400101800a030114c0a2453b00c040b03286006020501543003011d40aa03050782a145018740c1527a8600602031d1430030d01410a030e0182a735
  | 6, 0, 0 => 0x1818fa000a0918301c2b8182a4660c00c381a3e0558064e0e0182a0463380cf638030558300301068160663d00c380b03055830030e14c0a2361e07034060a919830030e1e42a0560c00c26020d0198306a01808000561006006020d019806090a800283e62380c38150288980018018083e065
  | 6, 0, 1 => 0x187016060aa058061c03024182360c07014060a9198cc1c0305400246018700c1522a01838060a8888c2462712c380b03055864030e0a80a2460c00c3802030cd830030e018fe0060c00c380203109830030e0680c1b63380c3a060a8018061c03054187e60c07c0c150a11983003058540a146
  | 6, 0, 2 => 0x18700c870009183003030550c1460186816061a051834060a8508c2460c00c38060aa15800030e02c0c2350192838150601580018018080c225420600606000218306f0180800056238700c1500119906030e0680c1560196904152989180003010680c2453380c0406000918b41c058182a466
  | 6, 0, 3 => 0x1938788c030558300303054861461900c380a058198064405a300c15601938380b0a8158303201870840561886006020314d8303201870c20560c00c38060a9a58640300014282464580c380b03055830060a888284664500c380b0305588e030e0680c1564480c380a04855830030d01910146
  | 6, 0, 4 => 0xc0c8061c310198300303055221460012c380b03055406060f054181460c00cdc6d03055830030e0182a90600060060629821430030a9140a1460c00c0c0002821840030e024002360191016060a85191e3f01870141560c00c381527815830030e0182a8e60c00c040600235830031a0300a146
  | 6, 0, 5 => 0x18700c154a0918061c0314c4624601870f2060a891830030e018aa5363500c0406000918061c04854d23e60c00c380a0308d8be1c058182a46601870040b030018066e0e028121560c00c6805198518061c030d0542460c00c04060024d806820a801242461900c040615091830030101818056
  | 6, 0, 6 => 0xc00c26020001583032018080c336100600602000158300301018006860c00c0c341505183032018080c4261000c3c15000518065a0e0182a0460c00c38152a0158408f01870161560c00c3896030558784b0e0680c1560c00cb4020314d8300303000102460c00c0c154a85182c030305418146
  | 6, 0, 7 => 0x4b80c380a0a8158063c0e0682a0560c00c76020314d8b818018080c5361386006020d01983003070080c0063780c04060009183048018080c0060c00cf2060a85183815150148c2461900c380b0001588e0303054441460c00c38061a0cd830030e018684260c00c04060c80180003050242a145
  | 6, 0, 8 => 0x18702a05110918061c030549e246018700c154e891806061a030282460e0193800230918300301018009260c0700c2c001198304d0e0182a0060c00c380a0aa6d80003010000a2451900c0c2a0a0918ce3201870160660c00c389a030558061c4c8182a2460c00c38570a815830030aa600a146
  | 6, 0, 9 => 0x1938168c030558302d0e0680c1560c00c040650801830030e0680c2c60c00d1000028518064a03054181464480c380b03055830a0018080c0060e02816060a9198061c058182a9f60187034500a891800030e0242a1250c0702a420291982a00028508c2460187016060aa7983003270080c006
  | 6, 0, 10 => 0x4780c380a0a8918061c0305400a560c00c2a051105183003030549e1460c0c80606198518061c0d02c0c2360c00c041a030898064e058182a1460c0c80606210518060b0305428a46018682a050a091830030e018c05360c00c0c1551851806060a930282460c00c38500a889830030e0182aa26
  | 6, 0, 11 => 0x18702a055409183032018700c696238c8061c0d019830032fa300c156019b8380b03055830030e0300a2360c00c0406001b18304b0e054000560c00c1e02030018061c05818680060c00cb4820a8a9830030d1402a14653860060203001830030e008a60565300c38060a889864030102c0c006
  | 6, 0, 12 => 0xe02c2a000291983003058186814601969041506091830030e014662360000c3802058194065f0e02c2a0560c00caa0002851830030e0682aa960c23c060a0a8518961c0d02c0c1560184c04060009180032018700c045018700406048318400301018002463380cf6060a93d8d4320187016066
  | 6, 0, 13 => 0x1000c3802048018ce1c058182a466188600602030318de3201870160660c0c8221c0d019830250e0280c1560c00cb002030018063c0e0182a2260000c040615091464030e018186c65680cb40b0305595803558242a0060c00c0c152a05187e030e054180560c00c38aa0a81580003058182a145
  | 6, 0, 14 => 0x1900c3806000c192e03050182a146018f034060a851830030306c0014601871560b030558308f018702a1260e0182a3323091830030e018aa0060c2c00c1500119830030e018542360c2bc061c03001800030e0042a0050c00c380657001840030e0782a45603054541423091864030581800146
  | 6, 0, 15 => 0xc00c0406080018061c058182ab46018182a220a0918061c05acc0c1560c00c3802050198065a05a300c156000600602030cd55a030e0182a04600060060203109430030e0182aa8600060060203185406060a801642460187016060aac58001801818180850c00cae060a851800320187016055
  | 6, 1, 0 => 0x2380c0c15000518061c0303046246258700c1500091830030e018aa0c60c00c38342981583003030d08a1460c00c38060aad5830060a8cc284660c0c80602298158065a058182a14601870040629891830060a908284660c00c382c0001583003050182a146018703c15000f983032018700c726
  | 6, 1, 1 => 0x5c80c38060a83183003222302a0562387034060a9198640301018120c60c0c8061c3a8158067b0318000b860c00c0c7d2985192e030e0182a1265680cbe0b03055830030d0d00a14601870146d048558301c03054005d60c00c0406002dd830032d0080c0c65b00c380b03055908180180834066
  | 6, 1, 2 => 0x100c8061c058198301c03054d64663386006020314d8003201808160655680c380b0a8158061c03054081461000c381e0aa61864030e14c0a246000700c15021194ec3201870160660187174060a8918300322008340660187118060a8118301c03054d2466018700c091a031830320187014056
  | 6, 1, 3 => 0x197c16060a851840030e0242a6960187014090a8498403201808120060c00d74060a851800030102c0c00518880060203001838060a8308c6c60197c168c0305583032018700c1760c00c380630001830035e0080c0060c00c760203031976030e054000562e060060203031800030e02c0c345
  | 6, 1, 4 => 0x1870041a0581992e030a8300a14601870168c0a815830030f818681460187016060aae187e030305418146018700c155f09183003550182a1460c00c041a030918b818018080c616058182a000a1198061c058182a2261900c381a0301197a030e018002461000c38091a001830320194c0a146
  | 6, 1, 5 => 0xc00c380a030d1840030e0782a5364780c38060a8118303201808140662380c380b030558640303024181460c00c383d4105583032018700c2260187016150285195818018080c0060c0700c1526119830030d018000860c00c3806300318001c058540a4650c00c380b0308d838060a8008c306
  | 6, 1, 6 => 0x1818c0000a091830030101982006018680c340a0918061d0305400b86000c8060b03051430030e05580056018700c34298918061515014282460c00c38155f815830030e00818056100600602031158ce030e02c2a0561900c0406298918301c380182a466018700c2c000918300341054a6926
  | 6, 1, 7 => 0x181938000a0918403201824001460c00d045500249864030e0280c2460191118060a891988030e02c0c1560c12006020d01983003030d0441460c00c3838030558304b0e02c0c1561900c381a05815830030e055860560000c380a0f05543003460182a8160c00c38066100188e030e0182a6b6
  | 6, 1, 8 => 0xc1bc06020314d830030e3180c1560c134381a030558001601870141550e054a60523091830030e018c60060182816060a8518301c050540a4660c00c38060ab15830030a9080a1460c0702a7502919830030e0080a3360c00c0406000f992e030e02c2a05601870166d03055908180180800056
  | 6, 1, 9 => 0xc0700c150b91988e030e0682a05600060060229815430030e0080c2a6018700c1565091830030e0680a2360c0c8060a030518303201b240c006018700c7d000918401c058182a4660c00c88020001599018018080c0060c00c9c020d01983003272302a0566380c38060a831830030e0188a236
  | 6, 1, 10 => 0xc0c806cd030018061c0d0182aa56138c8061c0581999818018080c0060880c380b030558061c058182a1260c00c38060ab2d8381a0305408466018700215000f98301529814284665d80c0c1500051916030e0782a0c60c00c040002a35800030e0540a0450c00c381534815864030314c28246
  | 6, 1, 11 => 0xc0c80602060158061c01018182460c0c8061c0304980c090a830284660c0700c15111198303201870540566880c38d00305583003010000a2460c12c381a0a81592e030e0548a0560c00c38060aa198061c058182acf601870340b030d18061c0d02d9c1560000c040604831464030106816066
  | 6, 1, 12 => 0x6a00c380b030558002001808120050c00c381f0308d830030e0190e006018702a00028c183003031f4181460002c0c150a119430030e15d821561886006020d0198060b0a8000a1466980c380b03055806020d02c0c0060c00c3834060158061c058182a9b60c0c806d203001800000180816064
  | 6, 1, 13 => 0x18182a330a091864030e0300a2460e0280c15230918063400014282460c00c0c156005183032018080a336178c8061c0d019830030e029821561900c380b0308984018018080c5360e0681615029198061c03054184963380c16060a851800030e0980c1550c00c387c0a88980018018680c085
  | 6, 1, 14 => 0xc00d18060aa799b0030e0182a0c601910040600091806d70e02c0c156000600602031d5464030d02c0c1460193918060a891806060a801ac2460c00c040600205830032d208aa00633860060203031830032c008340660c0700c55001199aa030e02c2a056100242a000a119830030e0d00a336
  | 6, 1, 15 => 0xc0280c150a119830030101800da60c00c38d903055830030e018682a6018700c15348918061c1c02c0c1561900c381a030c18000301018a62450c0c80602030a9830032d008340664b80c16060a851830030d018361460187034061189180602030000a2460c00c381a03155800180180814065
  | 6, 2, 0 => 0x2380c34060a8518961c0d0182a2461387016060a9198061c03055202460c0c8061c1c019830030e018c04f60c00c381a6d855830030e008160660c00c38790305591e03058182a14603054a6142309188e030e0182a2260c00c040628001864030e014662460c00c38061108d83032018300a146
  | 6, 2, 1 => 0x18700c34060918304b0e0182a2260c00c38150b8158000303054081451900c0406060918301c0d0182a5d60c0c80605198518300341054189266e80c380b03055840030e0782a0c60c00c0c153485183032018707a0660c00c76020d0198300317054009260c00c38066e0018b8180180834066
  | 6, 2, 2 => 0xc00c0406003898061c0305418e167000c38060a83192e03030548a1460c00c3899030558061c6f82c0c1560c0700c6000119830030e2200005601870341502811830320187016056019ec0c1527ae18301c03054244660c00c0c15358518301c0a8a80a4660c00c38060ab79864030e024003e6
  | 6, 2, 3 => 0xc00c38060a93d830030e0680c6060c00c38060aa758061c380182a2460c0700c9c001198621801808000565d80c381a0a815806061a0a82824601938380b030558303201818541460187016060aa49806e30e0182a0c60187016060aa91806060a830286c60c0c8061c20819830030e0182aa36
  | 6, 2, 4 => 0x187014060aa0180018018b82a0050c00c0c152605180003058540a145018182a000a0c1830030e00834056000600600028214306f018080c0c60000c041a05819430030e019cc0060e054180523091958033db042a0067280c38060a801830030e019c80060c00c3802031158380b0305444466
  | 6, 2, 5 => 0x1900c881c058198308f01870141566a80c16060a85183003030d0661461900d6006000918640303030282460c0c8061c0310d83003380182a1460c00c0c34210518067b0d0182ab86000600602060154301c0305400e865300c381a030558340b03054284660187166060a8918061c0305400e76
  | 6, 2, 6 => 0xc00c381502aa18ce033d9c00c1560c07070060a9198300303055d21463380cf61a0a815830030e02c0c3460c00cb40200015830030e018c07560c0c80602058198061c00014462460e0540a3323091830030e154000560c05418050a11983032018708a056018701415028918381a030548c306
  | 6, 2, 7 => 0x1854a6050a091830032d0b82a0060c0540a330a1198065a41054542460c0707a060a91983003050540a146018182a4f0a0919da18018080c0060c00c2a75028518063c2d2082a0061e0700c1500119830030e3b00c1560c00c383d0a889830030101800eb6000600602028cd430030e0182aea6
  | 6, 2, 8 => 0xc07016150291980018018080c2a501870142603055830030e0182aef60c00c38067700184003058182a1460c00c38020f8198401801818000860c00c7602000158b81801808000560e0242a00230f992e030e0280c156018080c00121b1830030e018360061000c387903055800030e8182a005
  | 6, 2, 9 => 0xc0182a2a0a1198061c03054442465c80c38150601583003250080c0064b80c380a0f05588e32018700c226188600602030ad84018018080c0c64180c38060a8018620301018002460c00c0c150b85184e030e02c2a056000600602030ad400320187014095018700c1502089830030e0680c636
  | 6, 2, 10 => 0xc00c386000015830030e068680560c0c806020d0158061c010680c2467880c38060a811830030e3c00c1562380c38060a801800030300010245018680c1502051830030e018684560c0c8060b03051830032d2082a4261000c38010a801976030e0182a2260c0c80602031158060b030d000146
  | 6, 2, 11 => 0x30541814230918301c0305486466018700c2a118918300301068000560c0c8221c030898061c0a8300a8060c00c381579815830030305444146240c8061c0581983051018080c0060000c040606091430030e0182af260c00c380203089976030d0182a1460c00c38063e94d830030e0283c156
  | 6, 2, 12 => 0x18700c155409195a030e028121561900c9c1c058198ce1801808340660c198381a03055864030e0680a2460c0702a45029198067b0a8000ab861900c3806260918061c0d02ca0156019680406000918881c058182a466018701615028899e818018080c006018700c5500091960060a8008c246
  | 6, 2, 13 => 0xc0c8061c031498061c0d0540a3060c00c38062108d840660e0242a0060c00c0c55000518061c03054983060c0c80606228518060a03054282461e12c38060a801830030e3d80c1567880c380b0a81583032018700a226018681615028518061c03055ea2460c0c8061c0313d8ce033d8182a226
  | 6, 2, 14 => 0xc00c38aa0f0558063c0e05400056338600602031d584e18018080c006018700c15063e1830030e0e02a0567b80c380b0a8159aa030e0280c1560c00c381f030d183032018680a1460c0c806020f8198063b01018002462e00c0406000918300303024000860c00c38061988d91e030e02816156
  | 6, 2, 15 => 0x187034061a0918061c0d3382a2460c02c0c150a119958030e02c0c1560c3e8061c0300186403010680c2460c00dae060abe5800320187016065018700c150909192e030e0980c156238700c1511119830030e0f42a0560187014090a8518001801808160650c00c6853028518001c050242a465
  | 6, 3, 0 => 0xc00c0c1509051864031e070340660c00c2a2a02851806020d0180024601870040002891830030e0980c15601818123406051830030e018682260c00c38ce0a8898300301018a60560c00c0406320018306a01808340660187016060abe583032018080c2261380c16060a8518061c0318000246
  | 6, 3, 1 => 0xc00c0c60000518941c03054184668100c380b03055830030d3382a1460c00c38060ac058061c0581800236018700c15802018300301018002260c0c8061f03051830030e0182aff60c00c38157f0158000305818681450c00c38060abf5830fc0e0182a0060c0c8061c2b819830fb018700c006
  | 6, 3, 2 => 0x1900cb41c0581989c1c058182a4660c00c0c9c0005180031018080c0c50c00c3815430158303201870140660c1bc06020d019806060a830288060187016060a8f9864030e018442460c00c0c15798518381a0a8148c2460c0c8b21c03001838060a9308c2460c00c0406002e18065a252082a0c6
  | 6, 3, 3 => 0xc0182a450a1198ce033d818c00060006006020d015406150601428246018182abe0a091830030e05486056338600602000158301c0d1402a4660c19838150001595a030e02c0c156238c8061c030018060b03054441460c0702a05111198301c030549e4661000c12340005180018018080c455
  | 6, 3, 4 => 0x18540a330a091806061a14c282464b80c38060ac018061a03054283062e0c8061c058198300305018681467880c16060a8519ca030e0680c1560187070060a8918303201818441460c0682a050a1198061c0ab0c0a2462587016060a8018061c030544430601910380b0a815864030d01828246
  | 6, 3, 5 => 0x18f00c150005195803252082a0060c00c38060ac15830030e0182b0060c00c38063e831830032d2082a5460187016060a8518061c820182a2460c00c70060a8519ee03058182a1460007016060a9194300303308001460c0c8221c03001830030e0182b0360187034060ab9d8061c058182a806
  | 6, 3, 6 => 0x61c1a0000a246018702a6902891830031e8182a1461900c0400028918061c01018542460187016060ac19864032f87016066
  | 7, 0, 0 => 0xc00c0cce0a80028e180187166060a891c301c03054008123399c301c03054184670c00c38060a80210e18378c8061c03031c003201870340b03308030030e0548a0570c1e8061c0d0182ae18018702a0002c1dc30030e0182a9802b880301c03054a64671000c38090a80028e185680cb4060a831c4018018700c1521b800401c0485400466
  | 7, 0, 1 => 0xe0182a000291848e182712c381a03055c0018018182a330a321030030e0182a2270006064030e0300ac000c07014060a91980018018182a420a300030031a0000a146220700c150011848e000c0700c153a9198ce1801870ae060ab860061c558182a0c70c044061c0305444e004b80c380b030558065a0e0182a0c1238010818018080c006
  | 7, 0, 2 => 0xc00c3815848000ae030e068140b03055c001801910040600319c30030e0280c1570c00c3815000147ce18018700c60002e1c06440e0680c1512380c38060a94c2824700060064e460182ac185680d78060a801c008f0187016060ab00038060a94c8c2460c168381a030548ce180187034060aa05c30030e0280c150a3a1030060a80028467
  | 7, 0, 3 => 0x5c860061c0a8000aed30c00c38060a94dc0018018700c1534b060061c03054a69b70c00e161c0305400e002380c381a03055800000c00c040629a86006440e0182a2270c00cb4060a83028e970c00c0c154c051c3003850182a000a380030030e0680c23642060061a0305428e000c00c0406000158303201968380002b86038062805400467
  | 7, 0, 4 => 0x1900c380600090d8ead01870340b03055d2e180187014060abbdc061c0a8000a2470c00c881a0305428e000c0182a530a1199da181900c380600386006440d2300c1570c00c9c1c0d0540ae000000c38060a811516180187034060ab8600c1500014284670c0c8061c03001d6e000c0c8061c028cd83003860700c1500386114030e0680c157
  | 7, 0, 5 => 0xc00dae1c0305444e000c0c8060203031830ad018702a0c02b860061c0a8000a8070c23c061c050182ae1801af00c1500051c30030e054a60586b8003032018700c2a60000c38060a830d8c000c00c0406000918308f018700c153ab800304b0e0680c1560025c061c030548ac8b1000c38090a801cce18018182a530a397030320187000057
  | 7, 0, 6 => 0x187034060a8921ce470c00c38060a801c30f70185400050a3800060b03054001460c00c38020d01800e1801968380b03055c30060a8002846123ab0061c03054002470c00c388c0a8000ae000c00c38061a031840181900c3806063a3c061c03054a62470c00c38060a80170e18018700c1511091c40180181868000a3b3030030e05400057
  | 7, 0, 7 => 0x1870340b0305428e000181868000a091830ad018702a0519b80c3806608540024700070340b030548cc030e019041529891c061c0d02c2a0002b80c381a05a300c157100611e030e0682ae18018680c150a091c000001870161502a860061c03054011170000c38060a80060c188800c38060a801c30030e0182a0087ba5c300303054a6147
  | 7, 0, 8 => 0x10060061c0a94c0aef40c0c8061c03001c061c0305400241f38803003030548a1474b860061c5d0182ae000c0702a0c029198303201870340002b99c061c0d02c0c1570c354061c0d0182ae18018700c15062e1c307a018702a0002b801aa030e02c0c1565606006060a80028e001900c3806060918308f018182a530a3c4830030e0182a007
  | 7, 0, 9 => 0xc00cb41c030548ae032707034060a891c06060a80028245c3800303201818181465619c067b0305400e182d0702a0002919c30030e054000540b99c303201870340670c00c0cc10a80028e670c00c381506015d163f018700c150038615a030e0182a2a74b860061c550182ae3201968380600091c3059018700c15003860061c0a8300a147
  | 7, 0, 10 => 0xc00c38060a94d24e18018702a0519851c30030e0680c154fb800061c0a94c0a2460c00c9c1c0305444e18018182a000a0f9c001801870000511b21030030a8000a1470c00c381a030553ce000c0702a051991991e3f018700c15063a5c061c0d02c0c15700060061c050540ac03220702a0002891c0018018702a7502b25c40030e0680c157
  | 7, 0, 11 => 0x89860061c0305400e18019102a0002851c0018018700c150bb060064e0d0182a1475680c38060a83048e1801818123400051c38060a8008c24363860061a0305428a4733860061c0a81466e970c00c381506015c30032706918060aba2c30030e054000573380cf6066085400e8f01870340b03055c00200187016060ab17064030e01800247
  | 7, 0, 12 => 0xc00c38060a8019ee000187034060a811840180e0182a0c233800303201870160660c00c381a030d000e000c00c2a5302851800032d2082a001233dc06060a800282470c00c38060a8a828e181900c041a03001cce181900c38063ab8611e030e054180571386064030e01800e000c0700c151511983011018700c1500380c388c0305400247
  | 7, 0, 13 => 0x60061c0305444c181900c380629815c061c058182a00113860d43201870340670c224061c050182ae001886006020300199818018182a000a380176030e0680c1560c00c0c150005100e970c00c3815028cdc30030a8000a8d0a3860061c030b0008170c00cb44a4105400e18018700c1500451c304a0e0182a00233860061c0315400927
  | 7, 0, 14 => 0x6a060061c0305400e000c00c38020d019806b00e0182a0012380c38060a830282470000030030300010a200c00c38060008dc001c0305418461230c8061c0d018002470c00c2a000285048ed34b80c38060a831c300303054a6148ab88030030e0280c157018702a00028921ce180196838060aa61cf4030e0182a0012380006060485418146
  | 7, 0, 15 => 0xc23c061c0305454e0001870340b0a8158061c0d0182a00183860061c03054189b70c0c8061c0300170e00000600602030314b41c03054004612380c38060a801022470c00c3815000162ce185680cb41a03055de2030e02c0c1500386064030e018002270186816060a80028e180e0682a0002919d2e030e0182a0c02b8000003058182a145
  | 7, 1, 0 => 0x600c15060508cc000c0c8061c03115830036b8700c15003860061c03054011875da3c061c0305400e030e0680c15120c1c3032018680c000a3800400304854001468b860061c03054a6e000187014060a8918ce180e0680c15233860066e0e0280c157018700c151501448e18018182abe00051c306f1900c381a033b4c30030e0182a0c7
  | 7, 1, 1 => 0xc00c38380305400e000c0c8061c0d015830030e0182a008cb99c303201870000576380c38060a80048e003380cf61a030559aa030e06816060abab030030e0182a45700060065a0101800c1801871561a03055c4018018182a530a380cb41c0d0182a2470c2b4061c058182ae00018700c0011891830030e0182a691f380030030e018aa006
  | 7, 1, 2 => 0x4780c38060a83048e030305400050a091c0018018280c150a3060065a0d2300c15769860061c03055fce03220182a000a091c40030e2ac1215003800300303054ea1460c00c3815060161ae971000c381500015c30030e019041515380c380628054002473386006060a83028e180196838060a889d16030e0182a00123860061c0d0182ab17
  | 7, 1, 3 => 0xc00c0c500a80028e970c00c0c1506051d1618018182a000a3860061c03054011a75b060061c0d0182ae1801870168c03055d2e18018700c15603860061500014289273386038060a9d48ce270c0700c1500119c0018018ec0406003000b818018080c0060000c0c152985048c180196834060a851c300327070a015003860061c0305484057
  | 7, 1, 4 => 0xc0700c15298148ce000c00c381515015830030e018120011b8615a030e0182a4570c23c06060a83028e18018700c1527ae1c40030e06816060ab89c30030e0680c1570c00cb41c0315400e030e019041506091c00270187016060ab060061c058182a1470c00c38060a800fce18018700c15228f9c30030305400148db800301c058182a466
  | 7, 1, 5 => 0xc0c8061c0d02c0ce18018700c1543001c0018018700c60003060d43201870000570c00c941c0a8000ae000c00c381a030d1840181900c381a03387034060a8008c2470006064030e07c0cc200c00c381506015c30030e0182a00493860061c0305400a47000606403010680cc185680c381a0a815c30030e0182a0054b80030030e0182a126
  | 7, 1, 6 => 0xc23c061c058182ae671900c380600091c311c018700c15003800061c0a8300a2460c2b4065a0a8000ae03270f038060a801c061c030540115123800061c058182a2260c0700c150011970e000c00c041a030018001801870040002b2b030030e3042a0070000c38060a83100c180e0182a0011119c061c03054010d12380c38060f05400247
  | 7, 1, 7 => 0xc00c38060ac7400e000c0c8061c03089800030d02c0c150a3000301c0d0540a466338603815000148ce1801968f61a03055c306f1900c380002b860061c0d2302a0570c00c381a0305570e18018183c1500051c30030e0182a450a3860061c0305418927000c8061c0d01848c000c0700c1522919800033d8182a005c306034060a80028467
  | 7, 1, 8 => 0xc00c38060a8023ce00018702a0519891800180185418050a30003003030557c14656060061c03054a6e18018700c15113e5c30030e054000558b99c30030e0682a0570000c381a0305460c840c00c0c3400051c0067019ec2a0002b060061c558540005723860061c0d0182ae032d0702a0002891c30030e0682a050a3801e2030e02c0c156
  | 7, 1, 9 => 0xc488061c0305400e189080c381500015c061c900182a0012386006061a0000a1470c00c38060a9d570e18018680c150a41dc30032d05400050a3860061c8f8182a00700060061c1c0182ac007b80c380b030559581801aac0c15003a5c4003030540014733860061c380182ae000c0c8061a0305183016018182a000a38615a030e07c0c157
  | 7, 1, 10 => 0x350c8061c0300048e00018701215000f995a030e0680c151238611e030e0182a4570c00c0c15060522ae18018700c154c201c0018018540a330a306064030e018009370c00c38790305400e000c00c383d0305592e1801870341502b8003003030d0a614610060061c0101800e47018700c1500089c30030e019821529b86064030e01818057
  | 7, 1, 11 => 0x606403010000ac00018700406000918301c0d02c0c15233a2c30030e0182a4570c00c381f0305428e200c07034060a919c06060a8002824363800301c0f8182a46600060061c058540ac000c00c3904030558303201968380629b80c38060a80048e170c2b4061c0305444e18018700c15298f9cce18018702a7502b89c30030e05400057
  | 7, 1, 12 => 0xc00c38060a80248e670c00c38060a85dc3003250182a000a3a1030032d2082a0070c00e461c0d0182ae1801870f61a0a815c4018018182a0c0a3ab4065a03054002474b80cb41c0305418e000c00c383400015840181900c380002bc5c30030e0182a0c71380c381a058182ae1801910381a28055c0018018182a2a0a306006061a00028247
  | 7, 1, 13 => 0x187034060a85048e000c00c38060aa198065a0e0182a2a12380c9c1c058182a0070007034060a91848c5c0c0c8061c0314dcce1c03054004612389c303201870340670c044061c0d0182ae030e0682a0002891cde32018700c001238003003031f40014601870348c0305448e1801870146d03055c063c2d0700c150038609032018700c007
  | 7, 1, 14 => 0xd60060a80048c00018182a0c0a091830030e05400055c386064030e0180092700060061c0305486c0033860060203001830030e0182a220a380c38060a801622473380c381a0305448e001900c380002891800180e0182a22233060061c03054a68070c00c381a030559ee18018700c1527801c061c558182a00123860061c460182a227
  | 7, 1, 15 => 0x6034060a8508cc00018700c15618918061c598182a001238614032018700c00700060061c0a9140ac18018682a0002851c061c0d02c0c1511399c30030e0182a22769860061c0d0182ae000c00cb4820a94d830030e0182a0092b80006440e02c0c1560c0c8064e0e01800e180187034060aa6dc30032d1ec2a0002b80000180180834065
  | 7, 2, 0 => 0xc0c8061c0d01844e200c00c38060a9a5c300303054001458ba5c061c0d0182a24733860061a0305428e180187014060a849c40181900c04060038003032018000a14645860061c0305530ed40c00c381a03055c30030e0080c09003860065a0e0182a427019680c150005048e00018700c1e0a831830f1018702a0002b86038060a8011a467
  | 7, 2, 1 => 0x4b880061c030548ae1801b5c381a03055da618018700c153ab80c381500014483e70c0fc061c0a8000ae8f0187034060a891c0016018700c15063060061500014290774b860061c0305444e840c00c38060008dc30032d2082a0012386038060a8300a4670c00c38b30305594ef101870340b03055c307a018700c1529b88030030e01868007
  | 7, 2, 2 => 0x11c061c0305444c18018700c000288dd5818018700c1500380000030e028121550000c38061a00048c201900c380600091c30030e06870060abc9830030e0182a0077b80c381a058182ae970c00c34060a851c30030e0182a7502b800640301018002465680c38150001448e182d0700c1529919c001801a082a004930611e030e0182a227
  | 7, 2, 3 => 0xc00e4e1c0305400e030e0182a0011091d2e030e0182a001f3a2c30030e0182a53700060061c0aa600ac1801870f6060a889c30030e0680c158738003003058182a1460c23c061a0305428e200c0702a0002919cce18018182a750a380030030e018a62361386006060a80028e000c00c387903055800183500c040600300c38060a94c0a247
  | 7, 2, 4 => 0x18680c150005048e030e05400050a091c00183780c04060030003815000148c2460c00c38060008c48eac0c00c38060a831c300303054a6050a380c38060a80048b8781060061c0305400e186e80c381a03055c30030e0183c154c3860061c0d02c2a05701968380b0305400e200c0c8060600051c0032018700c2a12309c301c0d0182a467
  | 7, 2, 5 => 0xc00c381a0305548e001900c0c000a091800000c00c040002a860640301018120070000c381a0a81448c18018182a0011051c30030e37c34060ab99c061c0a8000a24778aec061c0305400e00018700c1526091830032716904150038609c1c03054004677880c38060a80048e1801969041500249c30030e0182a001f386038060a80124467
  | 7, 2, 6 => 0x60061c0a81444c000c00c38060a93d8001801818680c0a3060064e0e0680c1570c00c0c150005170e670c00c380630001c30030e0198215063a5c061c0a8000a8d70006064030e01866cd30c00c381500015c30030e0181234003860061c0d0182a9270000c9c1c058182ac971000c38060aa61c00181900c38062130003032018700c616
  | 7, 2, 7 => 0x5680c38060a8a848e000187166060a8918064e1e07034060ab860061c030540128700060061a0a81428c181900c3806002ddc06440e06816060ab86064032d0700c0c74b80c38150001448e670c00c2a0002851d08181900c381a033860061c03054183e70c3c406060a80028e000c00c0c15228518301c0d0182a2223380030150001428466
  | 7, 2, 8 => 0xc0fc06060a80028e18018700c1529c55c401c030540046123860061c0a8000b1874b80c38060a83100e181900c881c0d019c30030e2ac0c1522b80cb44a0e0182a0c74780c38150001448eac0c19838060a801c00184780c380a0ab060061c948182a0073380cf6060a80170e180e0182a00231b1c30030e0182a5386b860061c030782a537
  | 7, 2, 9 => 0x6006130101800c185680c38060a8cdc00200c00c04060034a830030e0680c1570c00c38db0305400e185680c38060a909c3003220700c2c003880061c0d0182a2470c0c806060480028e181900d781c03001d2e20018700c1529b8611e030e0182af372e06064030e01818e000000c380b0305552e180185400050a399c3032018700c537
  | 7, 2, 10 => 0xc781c0d0182ad2b0c00c0c1500051c001801969041506322c30030e0182af37018700c151505048e180187016060a889c401803054001423399c30030e0e00c1570c00c3815000161ce000e0182a2a230918003201870160600308030030e0182a2270c23c06150001428e973380c38060a831c30032d0702a5302b860061c0305418807
  | 7, 2, 11 => 0x6980c38060a80048e030e0182a004d891c30030d02c0c150a38000003010180024510060061a0305428e186e80c381500015c304e258700c1500380030030f8182a1460c00c381a3c8182aed10c00c38b303055c8e030e0680c1511386064030e0680c2472e06064030e018c2e1801cb038060a801c0018018182a980a30012e030e0280c156
  | 7, 2, 12 => 0xc00c38060a90828e18018680c3400051c30032d0700c152a3800301c03054664660c00c381a0305460e0001968380b030558307a018700c15063800301c0305484466000182a000a11848c18018700c1515015d0818018700406003800061c03054442460c00c38060a888d6e270c00c381a0a815c30f10187016060abab03032018700c007
  | 7, 2, 13 => 0xc00c38060a80236e18018182a000a26dc3003270702a0002b800061a03054282463380c0c150005048e184500c38060a801c30030e0540005493860061c030550c8070c00c38060a8025ce18018702a0002aa5c30039687034060ab8008e030e0182a0065600c941c0305400e000c00c0c8800051830030e0182a330a38803032018700c457
  | 7, 2, 14 => 0x18700c150601448e8b0c00c381e0a801c064e0e06816060ab86064030e018003e74206064030e0000ae000c00c38020314d830481900c381a033ab4061c058182a00745a5c061c0305418e8f018700c1515091c0018018182a220a3060061c01018000570c16838060a8308ce189780c38060a801c061c0a8000b0d123a10301c0d0182a467
  | 7, 2, 15 => 0xc0c806440e0000ae181900c9c1c0d019cce180e0182a53233860065a0e0280c15745860061c0305418e030e019041515091c306f1900c380629b860061c0305400ca70006006020302400c180196838060a9d5c300303054008d0a3860881c0d0182a4674b80c0c150005048e1801870341502889c30ad019680c1529b80030030e01818236
  | 7, 3, 0 => 0xc00cbe1c0d0182ae030e02d18060a801d2e18018700c1543386006060a8300a1470006064030e14c0ac000197c380b03055830f101870341502b860061c01018002470c0181215000508ce180187156060a94dc30bc0e0182a002338611e030e0182a4274780c0c150005048e032d0700c1529891c40030e0182a0040399c067b0305400057
  | 7, 3, 1 => 0xc8061c0302418c18019680c1529851e2e18018700c1598b860381a030548c2476606064030e01800e030e0182a00121f9c30030e01904152138012e030e054180566e80c38060a80048e030e02c0c1500051c303201870000546bca830030e054000570c00c3815000163ce20018702a0002891c001c058182a0023306007300e0182a007
  | 7, 3, 2 => 0x18700c150024848e3201870340b03001c00001900c380b03288030030a8000a1470000c38151501448c270c00c38060a889d5818019690415003a1030030e018680075606038060a8008ce181900c380002891d2e030e0183c15063a103032018080c0070c3dc061c0d0540ae270187034060a891c30030e0182a0024b8615a030305400927
  | 7, 3, 3 => 0x60061c030b000c1801cc838060a801c30030e0182a004fb860380660854004670c0c80602030000ae180187034060abe5c30030e0182a004f389c30030d0182a1470c00c38060a8321ae18018700c1e0a831d58180187034060abb6030030e0182a0070c00c38b3680182aeac0c00c38060a951c064e0e0182a00123880301c030548a467
  | 7, 3, 4 => 0xc00c38060a8322ae0001870140b0305580018018702a4202b060064e460182a0070000c2a000285048cac1000c38090a801d2e20018703c15003a3c061c058182a00700060061c030d0a6c200c0c8061c0314dc3003968702a0002b8003032018080c5360c2b4061c0a94c0ae00018700c9c00091830030e018680002b80040320187012006
  | 7, 3, 5 => 0x2380c381a0305400e970c00c387903055d2e20018700c15063c0830030e0680c1570c0c8061c0300102e180187034060008dc3003270182a000a399c3032018700c0c701968381a058182ae180e0182a00230f9c0018018680c340a3210301c0a8000a4670c00c0c150005124e18018182a000a291c061c0d0182a22123860061c0305666007
  | 7, 3, 6 => 0xc138381a030548cef10187034060a891c3032018080c00123a10303201818001470c00cb41c0a8300ae970c00c38154c015d5818018700c153ab860061c0d0182a3e71900c38060001448e000c0c8061c050199081801870341502b860065a03054010770c00c38060a9a400e3201910380600091c00181900c38063ab2b4061c030242a0c7
  | 7, 3, 7 => 0x33860061c030549ee18018702a5302851c40030e0242a001f3800301c0a94c0a4660c3c4061c0305444e470c00c38060a889c30030d0182a220a3860061c03054a6b8778aec061c0d0182ae005680c380b03055806060a8002915123860061c030d0002470c1103815000148ce001900c380629891830039a0702a0002b86064032d07034067
  | 7, 3, 8 => 0x6606038060a8008ce187880c34060a851c40ad018701215003a1030030e2cc0c1570c0c806060001428ef70187034060a891c0018018700c1565319c30030e054a60570c00dc61c0305400e18018182a000a1b1c30030e01982153ab8603815000151a4670c00c38060a801c2ee00c00c38060a801c304b0e0680c1500386006440e0682a057
  | 7, 3, 9 => 0x380b030548ca004b80c0c1506051800030e02c2a0002b00cbe1c0d02c0c15766060061c0d0182ae0001870168c03055830030e0680c154038603815000148c2479506006060a80028e030e018121506051c4003030540014123861ee030e0182a227000700c090a8308cd17018700c1500091cb8181900c381a033800303201818a6146
  | 7, 3, 10 => 0x60061c0101818c003380c380b030559a218018700c15003860064e0e02c0c1575680c38060a94c48e181900c0c000a091c061c033382a00123860061c0d0540a2470c00cf6060a80124e185680c380a03055c30032d0700c15153861ee030d0182a1474b860061c0a94c0ae000187016060a8518381a058182a002338626a030e0182a007
  | 7, 3, 11 => 0x15818018702a0002bb4c30030e0182a98710060cc1c0305400e184780c381529815c0018018700c1560300006060a8a828246
  | 8, 0, 0 => 0xc00c881c0305400058000003032018080c006000615a030e054000570c1e91e030e0182a0080c375ee030e0182a0080000030030e02c0c15610060061c0d0182a008000611e030e0680c157338611e030e0182a0080019c30030e0182a7570009c30030e0182a00742060061c03054000580025c30030e0680c1574b99c30030e0182a00800060065a030540014700060061c598182a007
  | 8, 0, 1 => 0x458611e030e0182a00800060061a030540014700060061c0a8000a14700000301c0a8000a4660c00c38060a8000a24800060065a3d8182a00700060061c0305400b870000064030e0180024645a5c30030e0182a00800060061c03054002270000c381a030540024700060061c3d8680c15700060061c03054a60575608030030e0182a0080000030030e01868006000803032018700c007
  | 8, 0, 2 => 0x80301c0305400467000611e030e054000574b860061c030782a008002b4061c03054002470006064030e018120070000030030e2cc0c1560025c30030e0540005795061ee030e0182a0080c37406440e0182a0080006006060a80029077100615a030e0182a00800000303201818001460000030030e0682a0560019c30030e0540005710060061c03054003e800061e2030e0182a007
  | 8, 0, 3 => 0x18018080c0050c2b4061c030242a00800000061c0d0182a2460019c061c03054002474b88030030e0182a0080000c38060a800282470000038060a8008c2460c3dc065a0e0182a00800060061c0d02c0c15700060061c3d854000570008030030e0680c1573388030030e0182a0080000030030e07c0c15613860061c0d0182a00810060061c03054001480c00c9c440e0182a008
  | 8, 0, 4 => 0xc00c3806048540014800060380604854004670023c061c030540024742060065a0e0182a0080c3c4061c0d0182a00800060061c0a8000b0d74588030030e0182a0080000030030d0182a1460025c061c03054002470019c300303054001470c00c381a03054002280000030060a80028466100611e030e0182a0080000030030e0182a2260034c30030e0182a00700060061c03054009b7
  | 8, 0, 5 => 0x60061c0d0182a2270000030030a8000a146002103032018700c00700060064e0e0182a00700060061c030540092700000061c0a8000a2460009c30030e0680c1570c00cb41c030540024800061ba030e0182a0070008030030e05400057000611e03030540014700060065a0e0182a5370000c380641054002470c00cb4440e0182a0080025c3003030540014700060061c0305418057
  | 8, 0, 6 => 0x45c30030e0182a0070006064030e01800247420615a030e0182a00800061ee030e0680c15733861ee030e0182a008000012e030e0182a0c6004a830030e0182a00700080061c03054002470c00c9c5a0e0182a0080006006060a80029157000003032018700c5360c00cb41c030540092800061e2030e0680c1570006064030e01800057000606403220700c00733860061c0305400b88
  | 8, 0, 7 => 0x25c30030e0182a9870c00c9c1c0d0182a0080021030030e0680c1576606006440e0182a00842060061c030540014800210301c03054004670c23c7e030e0182a0080000030030e0182a4260000006060a8002824600060072d0e0182a00710060061c558182a008000615a030e0182a5370c2b4061c03054000580c3c51e030e0182a008000803003030540014700000061c0305454246
  | 8, 0, 8 => 0x420611e030e0182a00800060060604854001470006006bc0e0182a0070019c30030e0182a53733860061c03054000581388030030e0182a0080006006440e0680c1573386006440e0182a00800060061c03054a61476999c30030e0182a00800000301c03054a64660c00c38060a8000a1480006038060a8000a46700060881c03054004670c2b4061c030540024800060065a0e0182a0c7
  | 8, 0, 9 => 0xc00c881c031402a008002b030030e0182a007000611e030e0182a53742060061c032082a0080c23c06440e0182a00800060061c0d0182a2470025c30030e0182a5370c23c061c03054009b80c00c881c03054008184b860061c030540005800061ee030e054000570c00c38060a8002824800000061c058182a0064b86006440e0182a0080006038060a8008c24769a5c30030e0182a008
  | 8, 0, 10 => 0x3dc061c03054002470006006440e0540005700060064e0e0680c1570c00c3806410540024856060065a0e0182a0080006064032d0700c00700060061c03054003e710061ee030e0182a0080021030030e054000570c00cb41c0d0182a0080c23c061c0305400248000003032018700c0c6000003003030d00014600060061c032082a5370c00c387b03054000580008030030e0182a457
  | 8, 0, 11 => 0x6064030e0680c0070000040030e0242a0061006006440e0182a00800060f4030e0182a0070000c381a058182a0070000000030e02c0c15500060061c0a8000a2470000030032d2082a00600061ee03030540014700000061c030242a0c60033030030e0182a007000615a030e0182a0c700060061c030540080700060061c0a8000a8d7001703032018700c0070000030030e054a6056
  | 8, 0, 12 => 0x22c30030e0182a00700000061c03054a624600060065a0e0680c15733860065a0e0182a0080000030030e0180023600210300303054001470000c38060a8000a2470000030030e0280c1560000c881c030540024700060b41c030540046700060061c03054008170019c30030e0182a0c79525c30030e0182a00800060061c03054181470008030030e0182a53700000301c0305418466
  | 8, 0, 13 => 0xc3c5ee030e0182a0080c00c381a030540014800060381a03054004670c00c381a460182a0080006006060a800282470000c38060a800490e700060061c032082a0c70c23c065a0e0182a00800000300303054a61464b860065a0e0182a0080c2b4061c0d0182a008000611e030e0182a0c70006006060a8000a14700060064403054001470c1e8065a0e0182a0080025c30030e0182a0c7
  | 8, 0, 14 => 0x615a030e0680c1570000030030e0182a2a60000c38060a800486c733860061c033042a0080c23c061c0d0182a0080000030030e0540a33600060065a0e054000574b860061c0d0182a0085619c30030e0182a0080025c40030e0182a0070000030320187034066000602c030e0182a0070019c3032018700c0070000030030e0541805633860061c0d0182a00800000061c0d02c0c156
  | 8, 0, 15 => 0xce033d8182a0060000cb41c030540024700060061c0d0182a14700000301c0d0182a4660019c301c030540046700060061c0d0540005700060de32018700c00700060061c0d2300c1576619c30030e0182a0080c3dc061c030540005800000061c0305418246000615a032d0182a0070000030030e0080c00610060065a0e0182a00800060d432018700c0070008030030e0182a0c7
  | 8, 1, 0 => 0x4b860061c0305400808000003003030541814600060061c0305400b170019c30030e0680c1570c00cb44a0e0182a0080000030320187000056
  | 9, 0, 0 => 0x4b860061c0305400e000c00c381a030558ce18018700c15003860061c03054001470006038060a8008cc185680c38060a801c00181900c3806003060061c0d0182a0070c00cb41c0305400e000c00c38060a831830030e0182a0012380030030e0182a5360c00c38060a8000ae180191038060a801d0818018700c15003861ee030e0182a007
  | 9, 0, 1 => 0xc00c38060485400e000c00c0c1500051800030e0182a0012308030030e0182a00700060061c0a8000ac1801870f6060a801c30030e01904150038611e030e0182a007
  | 10, 0, 0 => 0x30030e0182a006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
  | 9 => 67
  | 10 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3f9f7801840008403c0c0001f92ff2bfc3f3fffe06d00d4fc06087fffbfff7bfc04007fe0240000ffe6c87ff82d005003c0c07fe02d005002b9b7ed5678cce6
  | 0, 1 => 0xffe6c87ff82d0050ffe6c80000000000ffe6c87fffbfff7b02b9b7800040008403f9f7800040008403f9f7801fd2ffaf03c0c000000000000019378007d2ffaf
  | 0, 2 => 0xfd464812a9870010ffc4c07fe0240000cbe2fc719809f0f8000037800000ffaffffffffffe7dccf6fc06087fe02d0050fc06087fe025001003c0c00018000000
  | 0, 3 => 0x3f9f7ed5678cce603c0c00000000000ffffc8000040ff2bffffc87fffff0050cbe2fff19809ffff03f9f7ed5ffaffef03c0c0001e10cc22ffffff8000400084
  | 0, 4 => 0xffffffed5ffaffef03f9f78000400084fc04007fe02400000000007fffbfff7b0019038007d20f07fc060812a0050010cbe2fc719809fffbffffff801fd2ffaf
  | 0, 5 => 0xffffff800040008403c0f7801f920084fc04007fe0240000cbe2fc719809f3f902b9b7ed506800c402b9b7fffffffffffffffffff86d00d402b9b7ed5678cce6
  | 0, 6 => 0x2b9b7ed57faffefffc6c87fe02d005003f9f792a0450094cbe2fff19809ffff003937ed406800c4ffe6fc7ff82df0f8fffffffff86d00d40000006d5fbaff6b
  | 0, 7 => 0xffc4c000000000000000007fe02d0050ffc6c8001f92ff2bffffff8000400084ffe6c87fffbfff7b03f9f7ed5e78fcee03f9f7ed5ffaffef03f9f7ed5ffa00c4
  | 0, 8 => 0xffffff92a045009403fbff801fdbffff02b9b7801650cca6ffffffffffffccf6fd46480009823309fd4648000000000003f9f7ed5ffaffefffffff8000400084
  | 0, 9 => 0x2b9b7ed5678ffeffffffffffffffffffc04007fe024000002b9b7ed5ffaffeffc04007fe0240000ffffc80000400000003b3f801fdbffffffffffffffffffff
  | 0, 10 => 0x3f9f7ed5ffaffeffd464812a8050010cbe2fff19809f0fc02b9b7ed5678cce6fd464812a987331902b9b7ed57facfe7ffe6fc000000008003c0c0001f92cc22
  | 0, 11 => 0xffffffffffff00d403f9f7fff67dccf603fbff801fdbfffffffffffff86df0fcffe6c87fffbf0050ffffc87fffffff7bfc04007fe02d0050ffffffffffffffff
  | 0, 12 => 0xffffffffffff00d4fc04007fe024000003f9c06d5ffa004003c0c0001e10fc2acbe2fc719809f0f803f9f7ed5868f0ec02b9b7ed5068c0e4cbe2fc719809fffb
  | 0, 13 => 0xffe6fc7fffbffffbffffffffffffffff03f9c0001fd20000000000001f92ff2bfc06080000000000fffffffffe7dfcfe02b9b7fff67dccf6000000000792ff2b
  | 0, 14 => 0x3f9f7ed586800c4fffffffff86df0fc02b9b7ed567800c402b9b7ed5678cce6fc06087fffbfff7bfd464812a805301803f9f7ed5e78cce603f9f7ed5ffacce6
  | 0, 15 => 0xcbe2fc719809fffb0000007fffbfff7bcbe2fc719809fffbffc6c812bf97ff3bffffc80000400000ffffc87fffffff7b03f9f7ed40600084ffe6c87ff82df078
  | 1, 0 => 0xcbe2fc7fffbffffb02b9b7ed5ffbffff02b9b7800040ffafffffffed5678cce6ffffff800041009403c0c0001f9200000000000000003309000000001f9bff7b
  | 1, 1 => 0xffc4c07fffb6ff2bfd464812a9873319fc3f3f800040008403f9c06d5ffa0040fffffffffff6ffaffffffffffffffffffffdf7fffff6ffafcbe2fff19809f0fc
  | 1, 2 => 0xffffffffe064008403f9f7ed5ffa00c402b9b78000400084fd464800000033090000000007920f030000378000000084fd464812a987001002b9b7ffffffffff
  | 1, 3 => 0x2080000010010000000000000000002b9b7fffffeffefcbe2fc719f9bfffb003b3f80004900d4ffc6c812bf96ff2b03f9f7ffffffffff02b9b7ed40600084
  | 1, 4 => 0xffffffffffffffffffffff92a04500940000007fffbfff7b000037800000ffaf02b9b7800040ffaffd464812a986330903c0c0001800f028ffe6fc7ff82df0f8
  | 1, 5 => 0xffe6fffff82df0fccbe2fc719809f3f9ffffc87fffff0050ffffffffffffffffffffc8001fd2000003f9f7ed5ff2ffaffc3f3fffe06d00d4003937ffe06d00d4
  | 1, 6 => 0x1820301ffffffed5ffa00c4fd46480009820000000208001f9bff7b03f9f7ed5ffacce600003780000000840142480009833319ffffc87fffffff7b
  | 1, 7 => 0x2b9b7ed406800c402b9b7ed5678ffefffe6fc7fffbffffbffffc87fffff0050fffdf7800040008403f9f7ed5678cce6ffffffffe06d00d4000000000000ff2b
  | 1, 8 => 0xfc04007fffb6ff2bffc6c8001f920000fc060812a0040000ffffffffffff00d402b9b7ffffffccf6cbe2fff19809ffff03c0c0001f920000fd464812a0040000
  | 1, 9 => 0x12a0050010028080001610cc22ffffc87fffff0351ffffffffffffccf602b9b7ed5678cce6fc060812a0053319ffffc87fffff0f53fffffffffe7dccf6
  | 1, 10 => 0xffffc87fffff0050000037801f92ffaffffdf7ffe0640084ffffffffffffffffffffffffffff00d4ffffcbffffff0054ffffffed5ffacce603f9f78000400084
  | 1, 11 => 0xffffc86d5ffa004002b9b7ffe06d00d4ffffffffffffccf6cbe2fff19809f0fc03c0c0001f92ff2b0019378000400084ffc6c812bf97ff3bffffff8000400084
  | 1, 12 => 0x7fffbeff6bcbe2fff19809ffffffffff8000400084cbe2fc719809f0f8ffffc87fe064000000000000018233090000007fffb6ff2bffffff80004900d4
  | 1, 13 => 0x2b9b7fff67dffffcbe2fc719809f3f9ffffffffffffffff03f9f7ed5ffbffff0019038000400004fc060812bf9fff7b02b9b7800040cca603fbff801fdbffff
  | 1, 14 => 0xfebdb7fff67ccce603f9f7801fd20084fd464812a0050010fffffffffe7dfcfe02b9b7ed5670cca6fd464812a9870010fffdf7fffffeffef03f9f7ed5ffaffef
  | 1, 15 => 0x2b9b7ed5679ccf602b9b7ed567800c4fc060812a005ff3bfc04007fe0240000ffe6fc7ff82df3f9ffe6fc7ff82dfffbfc060812a0050010000000001f92ff2b
  | 2, 0 => 0x378000000084000000000000ff2bfc06087fe02dff7b03f9f7801fd20084fc060812a0050010fffffffffffeffef02b9b7ed5678ffef02b9b7801fdbffff
  | 2, 1 => 0x37ffe02d00d40000007fffbf0050fc3f087fe06d0050ffffff801fd2cca6ffffffffe064008403c0f7801f92ffaffebfbffff67dccf60000007fe02dff7b
  | 2, 2 => 0xffffff801fd20084fc3d37ffe06c00c4000000000000ff2b000037800000ffafffffffffffffffffffffffffffffccf6000000000000ff2bfc04007fe0243309
  | 2, 3 => 0x3c0c0001f9bff7bfc3f3fffe064008402b9b7ed5678cce6ffc4c07fffb60000000037800000ffaf00000000098333190000000000000000fc3f3fffe06d00d4
  | 2, 4 => 0xffffc87fffff0050ffffff800040338d00003780000000840000000000003309ffffffed5ffaffeffc0437ffe0240084fc3f3fffe064008403c0c07fffbfff7b
  | 2, 5 => 0xffffc87fffff00500000000000003309ffffc8001fd2ff2bffc4c07fffb6cc22ffffff800040ffaffffffffff67ccce603c0c0001f92ff2b0000000000090050
  | 2, 6 => 0xfc04007fe024ff2bffffffffffff00d402bbbfed5679ccf6ffffffffffff00d402b9b78016500084ffffc87fffffff7b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf3f8f37e1f80aa00a3c8d1361f80ff005c372ec9e07f00ff0c070cb7faff55ffff30227ffa805500f330007e1a800000a3c8d101e57faaff52b8b36d5678cce6
  | 0, 1 => 0xf3f8d17e1f80aa00f3f8d1480500aa00f330007e1a80550052b8b34804008800f3f8f3480500aa00f3f8f37e1f80ff00a3c8d1000500aa000ccfff81e57fffff
  | 0, 2 => 0xad474c9209872200fff8f37fff80ff00cb20fc719800f0f80c00ff81e000fffff3b8b37f5ef8cce60c070c81e07f00ffff372efffa875519a3c8d1361f80aa00
  | 0, 3 => 0xf3f8f36d5778eee6a3c8d1361f80ff00f3ff0049e50055fff3ff007e1fff0000cb20ff71d800fffef3f8f37f5ff8ffe6a38891361e80cc00ffffffc80500aa00
  | 0, 4 => 0xffffffff5ff8ffe6f3f8f37e1f80ff00f330227e1a80550000000037faff55ff00cf0180057f0a070c070c80a0070019cf20fcf1f800f5fffffffffe1f80ff00
  | 0, 5 => 0xfff8ff480500aa00afc82eb7ff8000ffff30227f5a805500cf20fcf1b800f3f952b8b36c1600880052b8b37ffeffddfff3f8f37e1f80aa0052b8b36c1600cc00
  | 0, 6 => 0x52b8b36df67fddffafcfdd81e57faafff3f8f348a507aa19cf20fff1f800ffff50302249407800e6ff30fe7ffa80f5f8fffffffe1f80aa00000000375af855e6
  | 0, 7 => 0xfff8f3480500aa0000000001e07f00ffafcfddb61f80ff00f3fff3480500aa00f3f8d17e1f80ff00f3f8f37f5ff8ffe6f3f8f37e1f80ff00f3f8f37e1ff8aa00
  | 0, 8 => 0xffffffc8a507aa1900cfdd80057faaff52b8b36c1600cc00f3ffb37f5fffcce6ad474c9209803300ad474c8001002200f3f8f37f5f80ffe0f3f8f3480500aa00
  | 0, 9 => 0x52b8b36df678ddfff3fff37f5fffffe6ff302efffa80551952b8b37f5ef8dde6f330227f5a805500f3ffd1480500aa0000070c80007f00fffff8ff7ffff8fffe
  | 0, 10 => 0xf3f8f37e1ff8ff00ad474c9209802200cf20fef1f800f0ff52b8b36c1678cc00ad474c92a987331952b8b36d567fcce7fff8ff480500aa00a3c891361f80cc00
  | 0, 11 => 0xf3fff37e1fffaa00f3f8f36df77feeff00cfd100057faae6ffffffffff80fff8f330007e1a800000f3ffd17e1fffff00ff30227ffaff55fff3f8f37f5ff8ffe6
  | 0, 12 => 0xfffffffe1fffaa00ff30227e1a805500fff80cfebff80019a388d1361e80fd00cf20fcf1b800f0f9f3f8f37f5f80ffe052b8b36d5600cce0cb20fc71f800f5ff
  | 0, 13 => 0xfff8ff7fff80fff8f3fff37e1fffff00f3f8007e1f800000000000361a8055000c070c8000000000ffb8ff7ffef8fdfe52b8b36df67fccff00000001e07f55ff
  | 0, 14 => 0xf3f8f37e1f80aa00fff8ff7fff80fff852b8b36c1678880052b8b36d5600cce00c070c81e07f00ffad474c92a9803318f3f8f37f5ff8eee6f3f8f37f5ff8eee6
  | 0, 15 => 0xcb20fc719800f0ff000000361aff5500cb20fd719800fff8a3cfd1361f87ff00f3ff004805000000fffff37fffffff00f3f8f37f5f80ff00f330007e1a805500
  | 1, 0 => 0xcb20fc77fa80f5f852b8b36d567fccff52b8b349e400ddffffffffed5778eee6ffffffc80507aa19a3c800361f8000000c004c80a000331900000000007f00ff
  | 1, 1 => 0xfff8f37fff80ff00ad474c92098733005c372ec800000000f3f8007e1ff80000ffffffffff80ff00fffff37fffffffe6fff8f37fff80ff00cf20fff19800faf8
  | 1, 2 => 0xffffffffff80ff00f3f8f37f5ff8ff0052b8f3480400aa00ad474c80a100331900000000007f00070c002e81e00000ffad470c92a987001952b8b37f5effdde6
  | 1, 3 => 0x70c80000700190c000c80a000001952b8b37ffef8dde6cb20fc779a80f5f800070c80007f00ffafcfddb6bf80ff00f3f8f37f5fffffe652b8b36d5600cc00
  | 1, 4 => 0xfffffffe1f80ff00ffffffc80507aa00000000375aff55e60000f3014000ffe652b8f3480400ff00ad474c92a9803300a3c8d1361f80ff00fff8ff7fff80fff8
  | 1, 5 => 0xff30fefffa80f5ffcb20fcf19800f2f9ffff227fffff5500fffffffe1fffff00f3ff007e1f800000f3f8f37f5f80ff0050372249407f00e650302249e07f00ff
  | 1, 6 => 0x47008001070201fffffffe1ff8aa00ad474c920980220000070c80007f00fff3f8b37f5ff8cce60c00ff81e000aaff00474c8001072219f3ff007e1fff5500
  | 1, 7 => 0x52b8b3480478880052b8f36d5678ffe6ff30fe7ffa80f5f8f3ffd17e1fffaa00fff8f3480500aa00f3f8f37f5ff8ffe6ffffffc8057faa0000000001e00055ff
  | 1, 8 => 0xff30227ffa805500afcf4cb61f8022000c070c80a0000000fffff37fffffff0052b8b37f5effcce6cf20fff19800fff8a3c8d1361f80aa00ad474c92a9803300
  | 1, 9 => 0xa0070019a38891361e80dd00f3ff00fe1fff0201ffffffff5fffeee652b8b36df678ccff0c074c80a0073319f3ff007e1fff0007ffffffff5ff8eee6
  | 1, 10 => 0xffff0cfebfff00190c00ffb7fa80fffffff8f37fff80ff00ffffffff5fffffe6ffffffffffffff00f3ff00fe1fff0007ffffffff5ff8eee6f3f8b34805008800
  | 1, 11 => 0xf3ff007e1ff8000052b8b349e47f88ffffffb37fffffdde6cb20fcf19800f0ffafc8ddb6bf80ff190c072e81e07f00ffafcfddb61f87ff00ffffffc9e500aaff
  | 1, 12 => 0x37faf855e6cf20fef1f800f5ffffffffc8a500aa19cb20fc71f800f0fff3ffd17e1f80ff000c474c80a107331900000037fa805500ffffffc8057faaff
  | 1, 13 => 0x52b8b36df67fddffcb20fc71b800f1f9ffffffffff80fff8f3f8f37f5fffffff00070080007f00070c070c80a07f00ff52b8b3480400cc0000cfdd80057faa00
  | 1, 14 => 0xffb8b37ffef8dde6f3f8f37e1f80aa00ad474c80a1072219fffffffffff8fffe52b8b36d5600cc00ad474c92a9873300fff8f37ffff8ffe6f3f8f37ffff8ffff
  | 1, 15 => 0x52b8b36d567fccff52b8b36d5678cc000c070c81e00755ffff30227ffa8055ffff30fefffa80f7f9ff30fe7ffa80f5ff00070000000700000000000000000000
  | 2, 0 => 0xc00ff800000aa000c000c81e00055ff0c074c81e07f77fff3f8b37e1f8088000c070c8000070000fffffffffff8ffe652b8b36d5678ccff52b8b348047f88ff
  | 2, 1 => 0xc002e81e07f00ff000000361aff000050370048007f0000f3ffb37e1f80cc00f3ffb37f5f80cc00afc8ffb61f80ff0052bfb36d567fcce600000001e07f55ff
  | 2, 2 => 0xfffffffe1f80aa005c302249e07800e60000d1000000ff000c002e81e00055ffffffffffffffff00ffffffffffffffe600000000000000ffff306efffa807719
  | 2, 3 => 0xa3c8d1361fffffff5c372ec9e00000005eb8bfedf678ccfffff8f37e1f80aa000c00ff800000ff00000000000007001900000001e00000ff5c372ec8007f0000
  | 2, 4 => 0xf3ff007fffff00ffffffffc8a500bb1900000c80000000ff00004c8000002219f3fff37f5ff8ffe6ff302efffa8055ffff372efffa805500a3c8d1361fffff00
  | 2, 5 => 0xfffff37fffffff0000000000a0001119f3ffd17e1f80ff00f3f8b37f5f80cc00ffffffc80500ff00fffffffffff8ffe6a3c8d137ff80ffff00000000007f00ff
  | 2, 6 => 0xff30227ffa8055ffffff2efe1fff000052bfbfed567fccfff3ff0cfe1fff00ff52b8b36c16008800f3ff007e1fff00ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 310 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 310 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 310 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 310 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 23
  | 5 => 428
  | 6 => 2345
  | 7 => 3718
  | 8 => 936
  | 9 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf3c8d433edee7f9ae52e08dad502a774cf81d1b4c9ef155ab47518dcab28e89b834447c47fcb5fa07267c015670955a0659cdf7b647e1b0556e60272443abb5434994d302735ada52547af931ab3e4240ccc1211068182d405cee72f
  | 5, 0 => 0x2401d9ac239e65902332085422b5a77e2280fddf21132af520eda21a2003f7e81e2f4f311dfd94721ce6115a1ce106e31bd4c4b21b70cfa11a3c32851973de45184b13ad16e9a98515efd0ec153d1db2152127ca14f9850a14c9ca38146aaeac12ddebfa12036e1f11a245d8111e7df7109b5fc71099f4e7106cd5d7106289c40f4d3c2e0f35534d0e943aa20e7a9f4b0e42e9630e380adc0decf29f0d22f49f0d0ed31a0d034ff50c64c0160aae92d60a413a650a1738e2097956d608ea026b0878523a0814ebf407ede7d1074ab74a0721211b054b423d053baced0400d8cf02feea3902e354b5023d7f7f01d1b3c2019033f7014b504d00df2f2600372fcd
  | 5, 1 => 0x46e1fd634607126144d3f7d0445cc1214419674c43bbc4494322eb2b430ac6c24263b65f41d881bd4124047c4064a0e94021386c3fd957b43f40cd2c3f13f64b3dde6ddb3cdf2e9c3c0a4b0d3bca73443b605b423b1c3eaf3acebe273a9da46139ac7d09398139f139517233392d46a33740a152372eb8ee3712829436c05a20368bbafa360851cd35e3057835ba2dbe35686442331d1fba330f0f57330b010c32e030e7322849ed320c9a5631587e9b3032b5182f156bc62ec6010f2e16a3222db33c142cf472932cdf9db42ccaf4492c3ac6742aa583b6290225d728f183b428759d16283f839526fe547926ea3b3325e7cca525635e7925116624247ce660
  | 5, 2 => 0x6d2a69876ba7ebfd6b7bb9d36b5398596b185f346ae167a3690d35d6686edbd46836eae567e4fd1966ded66366de389f66bdc00966bd36dd64a8620863f32eaf637bf65262f6a3f3614bfd23608d506c5f2c10725f0d84585f07a0d65e397e855e2ba88a5e17d11f5d4e3a205ca57b775c26ffde5bae5b2f5a8073535806e30057bfcf3156bc45e256b76d4a563db74654a6fcd553b9a0b05332d1f4528a9d5852837f495271b487504fd760500c17894fe0907b4fbb71ea4f926c6c4f437d6a4ddb98854c6d6f794c58b6de4c1613304bd0e5374ba9d3944b4b019d4ac1637a49302e6a491ed05a48da17bb480143ec47b7b073478b7ac24783342547317294
  | 5, 3 => 0x9c8b08be9b6afb079ac47edc9865cada97cab3b097bd660397186a78957af482948d2fdd944a2912943014819334095492f2938c92dfae7e91f5cf33916c31109167e89c913c0db48fa7563d8f4850b28ef611028eac11828d92ddf58be15c488ad1dacb8a28ddbc89f270c888834f53872f85d786f2252f85c4eeb88531788884b9a651849882df8465285281d63b22814871f781224d1480ec402e7ed604557dea0dc47d4f84c87cada5f57b64c7887b442cbd7a7487ee79f44cb578973be677f33a8977b90af076fbd86775bd2d9e753060067449d02c7373370e734fb7f870b7d9d57017254b6f9da3ac6f58b5e16f4a066a6eccb1366de7b9ee6db9b689
  | 5, 4 => 0xc6b4fac4c5f5ce1dc4333101c203566dc11c19f2c0f7456ebf97eecfbf901818bf691d61beb1a80abe90df57be89ce23be03b075bdd73f2bbd560b39bd44ad29bc1a6745bbd6269ebba20893bb733ccabaf8b0cebaf49dc2ba5c0a0db9fa858eb5f53973b464841fb42cb2e8b42c8d36b3535c9cb261e849b183197fb1621438b0f8c6c4b0bdce4cb087d4c4adeb0e97ad874f11acadf9e9aa838f8aaa6604b4a9ad63f1a9792906a93f5ea9a8bd8d8ba77b31dba6b99603a5b851eea5063ddea4fe48bea4ad5e8ea48b1b77a42b71c7a39891a0a1c318caa13782baa06e777ba05c482c9f518fc19e8969379e4d7fa69dcb29169dbcafc89da3c6f79cb6acd1
  | 5, 5 => 0xea005533e9f5385de919fc39e6e9463ee64ee968e5fb9694e51ebfc4e4ce5c9be438110ae3dc886ee3683fb2e0bccea1e03ec8cbddf9efceddefb960ddc3380edd570c16dcbcbc15dc0ad9e8db43ddb8db37fd73da47db82d9de23f2d9dc6ad9d9702d7dd9118c73d7f4ee30d7e263fdd7bb2039d7b6751ed69305bed5d10d2bd5b742abd539790ed52b4d23d526f6a7d43dab8bd43a100ed31913aad0f0d651d0d3ab52d0a2b242d0965043d0638af8d000ef43cf43d9fecf3f918acd9fe77ccd84967bcd4be14dcccd52b1cc95ec9ccc92910fcc7a8467cc74435ecb0ca60acac09f61ca53cf7ac9ef155ac9dc0dd6c8fdb2fec8be1d49c89bc098c8955945
  | 5, 6 => 0xffd5b310ff02f84dfe81939ffca00709fbb9e734fba1cf33fa7936e6f9fe2a32f9489c6ef8dccd6ef8b17179f83d15cbf82eac73f7d5808ff7843b02f6419fc9f59a3960f4d31592f45fcc2ef4201a30f3ebcdaff33d4160f30072c4f25d28daf206ac3ef1ce14c3f1c231f5f134aacff11038b1f09b811af068fbb7f038504eefea2c3feef5ad5dede92727edc930f0edbe20cfed8c5120eb937f70eb7d7c57ead97640ea83a231ea32fe0bea0bf1d7
  | 6, 0 => 0x891b76c0889d26708816f3c086b97d8084096aa081dc834080632fd07fdd2e907f93c2507e17dfe07e0118d07ac4794079a13630756736a074d1db40730cf00071d274a06f7f192064bea6c05ff7e3405e0220305cc0ebb05c53e5a05b3e04a05b235f8055b546205250efe052274d204ae7e0b049b768704827ab30464092d044924e603dfe64a03df1df803c97fa303c028430371376e035222fb031cca37031706ff02f7271b02e6d48e02d051dd029e49c7029b3eb6028ff858028251a301e272b901ba062601a3f8a4018e6daa018df62d018bbd3901808c0b013c59c90125f2ce010ce2dd00f6939e00ea837a0050d439003609f00023d8db0017df00
  | 6, 1 => 0xf382c6d0f34cc290f12b0110f09fc680efd143c0ee3b4580ed7c5800ed0512a0ea96d7b0ea54ad20e8fb07f0e771a290e5b2e0d0e3f773a0e2146200e11f88e0e0a26e20e00b1b00dade53f0d9316340d7c37040d4a9e8b0d0ed31a0cf9380f0ca127790c95253b0c7cbbab0c6b40640c6a59dc0c4dbbb90c1f35dc0c19eec00bf6ccee0bdc922e0bd88d5a0bcf73640bc24eb10b8603010b74d88a0b7126830af31bda0ae77f360ade84a20acd36070a8dc8420a85c5fe0a6c4f450a37a9f30a08234d09ee595b09eb7fb109eb0fb809b24615099990ec09509c150935cc820915fe1708f12b6408e8af6308d7f62e08c7100908ba74ab08ae6c00089a75e4
  | 6, 2 => 0x15a05b9a1575579d154a7685153bd21b1532d370151ecb5914f1126714d2f7b214c84cad14a24b9a149bd38a1486fc461461d13714241cc0141f789b13f3290a13e9255913bf42f213708f3f135155d213505c26134452dd1336350712d8e3c812a95bf8129fea291298f526128996b4127de2c11263f20b12511c56123f5e851233746c122e2776122df85812036e1f11f4231b11ae88e3118e965511836a52116ec4fa1166efd31161e45f114749ec113c0cc51127fae210efa41c10a70992109cb1b41099f4e7109075dc105633db104ddda310301a27102f2cb81007fdc510009c120fecd5120fc7e1e40fbe6a4c0f97247e0f8d560b0f4865960f40a225
  | 6, 3 => 0x1c91b02f1c8f87d01c8ad3561c88f9361c660f9a1c5d1ec61c4478291c30753d1bdb99c21bd9d1a81bb968751bb11a861ba0a3441b7c37521b5deaba1b38b7e11afe317c1af7bf701ae554351ad4612d1ac0b87a1aace10f1a46ab7919eb5fbe19b9178a19aab32119a7aa6f19989b7c198a28e3196bf43b1948c77d191e4d7b190ef78d18e3578118af2211189dfe06188dbd6b1883c026186b6505181674c71815480817ea037d17ace86d177250a0177194b41768cf8b1757717b1728727c1715e5a0171143c116ca429916a8d25d16816363166f53f7165dfe40164208581640ec8b161e143616157d22160436441603466915c2d8c915b4cce515b12148
  | 6, 4 => 0x227e4e52227c8dde2272e82422603083225618fd2250f6db2215c1162186af3121848642217e0380216150742155516121127c21210d603d21090dae20ae2cff20a75a5120744dcb2053cf6a201f956d2019f95b2014f6ab2008926f1ff941171ff3454b1fde28751fdd5b4b1fd76fd11fcacde31fba3c991f776ff91f767ba21f7476421f69a59c1f68bda21f502fbf1f48cab11f1e75001f0d60cd1ed966ad1ed403561ec2ffbb1eae82e51ea75e831e8136e51e44711f1e3514491e06cafd1dfffd831dfd94721de8e6291de02f151dde58651db91e6b1db3f7ea1d98bcd11d8518d71d7a54e61d698b1d1d3ac95f1d22605c1d14b91e1cefaa411cbd8afe
  | 6, 5 => 0x29569e50295255dc294d9b18294ca3fc2906c67428dc0c8628d3b4d428c0518e28a88fd8288899a1287d89802831e14d281bf6a627e4956727b2abce27ad6f2427a1b70127975acd27767793275ea59f2708ad3326fe34e326ed46ef26b96e1b26a5556126622a212650b4a126481ff4261dfef525d4438a25a542e5259dc6ee2543ccf4251f6a5c2503ebc424fd1e6724fc96af24e7763124d363b324cb5a8824bfbde424a4f105247a0d09246852762452e8e224522885244e1776242f2f082401d9ac23c6771623b9adad23b4aba023a1de6d237610272369b96f23646c792345d6ce22df7ddc22d0e19b22ced8f722ab39f722a3203c2291dabb228932ab
  | 6, 6 => 0x3096cf483059a211304644a5303b3f092ff09e262feb89712fe3d17d2fddeada2fdc74f22fd5f8b82fc1839f2fba03d82fb5d0db2f4ab9462f358ed92f1dde5d2edd184c2ed026c62eb1aa0b2eab36602e5e00f82e5295f42e4cd4602e3af11b2e1553212e0ac55d2d8c942f2d7859662d64f1522d4ce9c52d2bd7fc2d1c918b2d13fa8f2d0dbaa42cf1c38f2cd6e8472caf1be12ca7cc942c819aa62c5cc0362c39172b2c3624592c32b39c2c1f36612bc664442b95dbd02b95bcd92b6d191a2b5ba9002ae695562ae006da2ab4a5d72ab3b9702aa5d5152a81f5dd2a5031602a4b54ac2a2e72892a2306652a13b3952a081f1b29e03c7329d3ed8d29880ad6
  | 6, 7 => 0x366137e4365ad9b73627f2e1361d9e3a360df2333606e35935f8fb1d35f780d235f6102c35ba507235b6eb1c35aad00d3520161f34bd92e334ac059034ab51283491219934774e07345a9fd43440c3c7343e0048343b596d342be19a3422d9473421a385340feda733fe8f9733ef2f2b33d27cd833ae78f83390e8573382f1cf337cb72f3370da2a3353a53f334a883c3339b60c333436693329e38a332450c53309e9ff32fc7e7c32f68c2932f58acb32e8a3e132ccc23c32a8d7bb32a284ca32795f29325beb013243a3b33205a7fa31c9397031b1389a31a1b9b5316f6ac93155da70315395a63150b5d4314f62fe312188ef310416c430d6a99130a5ca10
  | 6, 8 => 0x3e7c507d3e6b4b123e53d7153e2c77ad3db75d043db71d983db08cc23d7a1d1b3d6089e83ceb53d23ce2c1c13cdc93423cd0fa053cc117773ca95b5d3c813bd03c80a6b73c7424f33c5a5e5c3c57f9a43c0f5e2d3bf666bc3bdf872f3bd5fbc93b9fda443b899fb63b8676633aef136b3aec2a2a3ad0dd6a3acf92f33acd5d973ab134423a8943103a6fbc5c3a518d1d3a2173023a1dc169398139f13940fc5039323db03908c1e738f6b3ae38f1a8e238ed0703388cacc0387b52bb386982bd383777333820f9db38027db237fe850437f9d77837e13aae37c23aba37b31a1f37a9faf5379a7acf376ff97f3746e5ca372c81cb3703111436ba470a36950bcc
  | 6, 9 => 0x457da1af456dfb87453a47da4516099d45001e1344f7f78644e50b7044b45fce449e6889445f01dd445a11944459c9ea443e78e944193257441460eb4407fcaf4405c3bb43be69364376da394348b4bc433b8b02432f6da54318554442f0df6c42e9237f42cafaf142a5c75142a166b4427b41c74271df46424c63c74244e50a420a1ffb41f1a3a441c6887841a88d3b41a832da419e2015417b9d31417a81cf414eb641414338c4414218fa41302bad4124db1540fa384240db820a40b529ef4061adba40596536404d3e04404757994010d78b400f94b0400e5ae6400e1bba3fba1ba73f77ffb73f6b787d3f1679343eff4e693edef2423ea34f7a3e90c616
  | 6, 10 => 0x4d36f3be4cf80d3a4cc528d04cbc9d3b4cb90bae4c8aef994c2b3d2d4c2717ee4c1b60e64c1970904c1531944bdde6a84bd4f6474ba48c3c4b83dd024b7caab04b4a1a684b3fe7374b2a9b564b21f2754af8354c4af3f27c4ab57ca14a952e964a8eb9b74a871b3f4a6f01d74a67bf004a4d55594a4b14a04a484ad249fcf09149f4bbfe49e94fda49d2f61849b8efc6497e06634929ae9648facd0148d5e0ca48d5412348aa3f58487e617148766c38485a28854852532247f0c1ec47c2b8a647b7b07347597573471f903647163b9246f604d546cef6a846ce43374687595b4686b8624666b990463e28dd461d05cd45fdbc6c45ade490459d32e4459a6438
  | 6, 11 => 0x5410a810540d25dc540449bd53f9a1f553f22b0f53d562f853ab7de653a45fd753a405a55399a844538c3cfb536b140b536694fc533fc90a530a7c5e52c4bc56528579b0528550ab526beaeb525a6bde52400c1e523fa89e523a5b5b52102204520d86d451e844e1514fab4b514df4e0512909485119df1b51171cdb511364cf5101bdf050e2778950dc5278509f2a8d50964d47509495af5054641b5048561b50244f7a4ff42aaa4fe9e6644fcb6ee14f74be6e4f5b13404f3c321d4efbae174ef9aaf34ebdd5254e838fd64e7290804e66e07c4e32de824e244a6d4e1594024e10fe2c4ddb9c964dca44c14dc98a5c4dc51e204dab34e04d79976c4d4f7904
  | 6, 12 => 0x5a9f40e95a93a70c5a69591d5a62290b5a49f41f5a2cc3f45a1d117d59ee7afc59d3a16b59cf8bfe59cd97d9594bbcc158f8451358f3112758eeb7e258ea858158c00e4f58bcfd2358548f2b582c49d8582133a7580f57e75803963e58000af757f1303457dd267057c70ba957a505f25788842f5779bc365776b10f5770446a575e97d4573fcff95738c89657171e8a57031d0356f8ab3956f4b5fa56dd2dfa56b2cb5b56ab4506565b554156529482564c63a15636631656303852560b47a955fb9e9b55ddf31455b49385559997ce5594a737558bb072557f10375570229f554ecd3e550ff9ab5501481054edb6f954c3ac9d54c1a0f054849afd545ba0d7
  | 6, 13 => 0x626cddb16267c1cd62566aff622a91d06227b046620a751261ca0b8861a7f26c61679373614335d8610cb6896108626f60fe01b860cfaeca60c081b760af1acb60a7355660a2f6e1608521b96070096b60644cd4605de2af605813bf6041c9f06034f679602e64e66011a1ad5fdde6065f72a2e65f5a5f135f3c4f115f3c4d2a5f180ebf5f0d84585ef79c135ec597de5e6f1aae5e537b285e4fe8355e36959b5e34319f5e20dd425e139d215df171055d75102f5d656ed05d619d695d48a1385d47e06c5d4066905d013caf5ceeb28c5cd1fa5f5cbcdb6a5cb57cb45cb579025cb19d475c45d2c05beed67c5bd662ec5ba2f8495b4e44675b10ef0c5ae48a73
  | 6, 14 => 0x69efaa4469babd1e69904ec969832ff76973e2ef696fb4f46960870b6905dda768ccd48a68c08eac68be3e4468aa067968a6fef4688667796855adb5684acf2e6843961067ffb6f167cb641767b3db4467b2e79067823c4c6776277a674ee3df6735b8f166cf6ef8669b175f669258e76691f8ed6677846866427f57664273e165f0242d65d46e99657d127865529d7b654ab28f6543eb2465140f3d6509d9eb6504d3e06500914f64db0c7864d6c94f64bd795b64a4064264818a9364736bd66471b7cf64612bec644c8be76417848163eb977263c5030463c431ad63c18e88636a5273634f199a6346fd2e633590f66326ba4e631f557062d8cb5d628b168c
  | 6, 15 => 0x6f6285da6f614bef6f33ec1c6f0a959c6f03d5df6ecb36396ec993116ec5a9766eb4e6e16ea78a116ea1860d6e8f62fd6e878f2f6e7d72fe6e2902b56e13b8366df724286de7263c6ddd27ba6ddc886b6dca69bd6dbf0bc76db2c7586d9475ee6d9466f66d910c646d89a1566d6465f86d4907116d4352b96d3fe0e16d356da46cfd3d336cfb82376cf0b04c6ce00edd6cdef1086c91d5506c62582e6c216b096c17e74c6c129a096c08372d6bbb70406bb71ab36ba26c6a6b9b69be6b9356246b7e97616b555c0a6b40efe76b3d6a6a6b1eb97f6aff60ac6af21dc96ad9fc9e6aca00436aa5b93d6a86c4cf6a801e876a36bc496a2e166469fd26ac69f22a84
  | 6, 16 => 0x7706196e76f3cb3576f1123b76c4582a76c426967692efcb7689dbf57680f792767b40b17650f8d8760b162375d7845575b1263a75ac5cdd75a60f8e7516871b750a937674fef6d274acc4977495b7877494179c74709886746be5ba74391d8f74161e9d73cad92173b775f17371c75b73706ce4736aa94c734fb7f87319db9a72ef6dca72ef281172e32cbb72dd8132728a4963725e7854725dd7ff7228674771e7969571af636171aa9f20718ea6fc71871b767185cd72718188d3716af8007148469c7136d68270c44dfb70c1c2d870b2846f709adddc7073b5c1705d0262704e53c2703777bb701d6163701232276fe085106fd46fe16fcf47576f9da3ac
  | 6, 17 => 0x7fa243fb7f85c0f17f5c59617f5697167f3234a87f2f9c5f7f242a767f20a8887f1f48967f1c29d27f0aee527efb0f767ef032df7eea6f4e7ed8cffd7eaece7a7e4b676c7e3564237e2c68097de1882a7dce86837dc2aa607dbd6a677d9dbe297d831b9e7d6f571c7d5bca797cc86bd07c85a8167be36d2d7b80bd707b783a927b761b4f7b5a16757b3832d67b221b9d7b0eba737b00666c7af489ac7ae0a11d7ad48c877ad078527aaad3e87a98c0657a7487ee7a6c4f1b7a68a2227a2fa29279eb1b2979ead9fb79d9bd197983bf99797e7a77796447717949d42c78fafbfc78e7c8c678c7d28f78bcc26e78a9060e789dd68c785b0b1778371883772a9080
  | 6, 18 => 0x8825b57d87ea4fac87e605ab87c6006687b67c548755af51873e4cbd8721eac187181f8f86f2620686ddb89b86d57be186d3bd0486cb5aba86a07d2586a070d2867fc984866871858652591685bec3e185b9636d85532d39854e1d108501589884fccbd184da58b284a797f0844e920d8443850f843161b584075be383b56f8c83b0131883858d7e83446e6f8341e6cc833bb76a831ea2848305193682fbd61382f225d8828d188e828861688282dca182332726823172d881f0db4581c973e881b43f7881ae2af081654f40811f405f811a89f280cf7a728098daff808b5bba808661d7805c0b0b8024ccf8801c8df87ffca0847ff4ae5b7fd467cf7fac3dbf
  | 6, 19 => 0x8da5810b8da317cf8d92ddf58d67b2cc8d4a06098d42e7fa8d2fe40c8d1dcc678d1dc55e8cfc69268cf2f5398cdc7ad78ccb739d8cc2cc658c6b17d18c0ca97f8c00a5f58be7afb98bd8e9ee8baae3858ba5e4ab8b766b3b8b6b42ed8b66e97f8b2661778b24911a8b1351568b02f4388ae40acd8ad325088aafb8db8aaf9b958a45796a8a3f37df8a34f76c8a22d7458a1eae188a1b88c98a19a66b8a02e61b89f5a01189f4a3a589f45fd989eacaa089ea70d589e90e3889e0f13d89b5945889a34a71899bad02899996b8898f820a898af070895df4a08915adf088cc271c88b5d703888a453688869c0b88506665884bf627883be7b28837e1198829429d
  | 6, 20 => 0x95088cbc94e18279948d2fdd94831296945a6111943a6bc39436e1fb94042a8993a4b7de939ae951938445b093643685935a3c049356b9259346bb4293400af5932815ae92f9ae4292c42ceb928ecd3d925cee42924958e99236a7ab9224c1c992156df291f7525c91bde65291baa8ce91b2319891af1a7391a86fea91a0bbb29166e839915a92c89154f0719134d7e49131e8d5910c61f790fd1ff790faec7790d31e7290cf1ffe9090aa23907f395c90794372901b161f90127e2d9004b25e8fccf2108fae239a8fa1a63c8f94fb748f186ac58f16b5ae8f0596708f04f61b8ef656288ed966de8eb2bcc98e6a85208e678a408e52b44c8e3abd628e2047fd
  | 6, 21 => 0x9b69ac439b612b639b5a3db99b54f94d9b15ab979b0a5cb69af07c7b9abf70c39a9f13e19a8ad20e9a88a6469a860d4c9a84c9509a77653b9a629a769a6008b19a36ce599a33f4ec9a055a6b99f7f24499cced0999bf67e799b79d2b99a2e9d799a07bbf9991b7639986ab68994acedd98f8e73698a50f78989fe9d8987df0ac986d33bd986b7ea5986a0d90985c24cb9833b312980da2d19801f19497f1322d97b251c097a7848897a6c531976aa5be97651624975b5a4c97186a789713afd796f24a5d96dceb72969704fc961d0f5f96144f1b9613ecff95ad347595ac196095a69c6395978c2995733b3c956b09a0955a87c29553e342953dfbb6952f0301
  | 6, 22 => 0xa2735aa2a262a599a2586348a252fdeba24a2baea20e6304a1c6ac1da1bf0ab1a19e3f14a18f5809a18c082ba0f4c1b5a0c0945ea09a7e99a091d43aa0834d9fa07e4297a072704fa06f9ed3a05eed8fa03777b7a019d6b3a00547c99fe696de9fd6573e9fd0f58a9fc717859fc0d3509facb8849faa49c59f9275b99f33bf719f30cd289f2f7f849f2185dd9ee6bc229edd90569ecbdb5b9eb297609dedadbf9de869029dd78d5f9dce889b9db26b999d7ba7379d51de919d4879ff9d3746289d1d8b149d1ceabd9d13f6189cdd57e49cdc29ae9cd3d8bb9c86972a9c431dc19c283ba89c1d1f969c0b65d49befc6679beb460f9bcb48929bc85fb79bbbe39e
  | 6, 23 => 0xa9847e7da98398f3a96993e6a95641bca94d8750a9438616a93db95ba93d64f1a92df0d0a929f417a8fc3611a8ab4c70a89a1b07a84434c7a816afdaa7eebd50a7c3529ea7b74b29a7af7d58a71105b8a6ea7df4a6d5e29ea6bfdf85a6a3e872a68a484da6886639a681d938a680339fa66f7140a6271e6ca618a28ba61023fba5c8de28a5b851eea5909da0a58c2b5aa58700b8a57face2a579b139a55dc5efa5329f8aa510b255a4e53ec2a4e0dc78a4deff35a4d427cca4cee4b2a4b9722ea48d6b46a48b1b77a48759dda41db2a9a409ce84a3cc9e87a3998022a384d6b7a349b54ca342f2bca33194aca31ec6a7a2e3f958a2c8b296a2af93c1a2a465ca
  | 6, 24 => 0xb13161ecb0e66e44b0e189dfb0cf0a34b0b62913b0b52a20b0a8cc00b092519eb00b54a1b0001035afeb5cb9afe72911afdd2a8fafcbd1e6afa9e173af7b87ffaf5a155faf23fb5aaf0bef25aecbdfe5aeb9c127ae69b861ae44a629ae329fbfae30a9f3ae0f20a9ade9db15adc28d1aadafa625ada75d31ad8fafeead849fcdad7a3c8ead4c1f4aad459646ad25799dad228f82acbd3eedacb5f3ebac8478d9ac6badcaac63d9beac52c511ac251fbdabedb7e0abca2bd7ab86e542ab3ecb68ab18a0f3aace447faabd3eb6aaa647f4aa9cf560aa27b969aa1edbdbaa04e01ba9f76890a9f354cda9d70228a9d270d5a9c6d431a9b00d85a9a530bea9a1c3a8
  | 6, 25 => 0xb6436a44b612a53db5f34b7ab5e155f5b5da9890b5cfef88b5bb9a14b5a5a76db561fa69b560b85eb5400809b53fea7ab5396a11b5315315b4c53ba6b4be4cd5b4985049b488f539b4864b63b4743d2ab46c53b1b46a907fb42f2ed7b40c339ab40a363cb405e927b400c776b3f2a11cb3d00307b3b24cadb39a3949b3927452b38df4dab382c8d7b37fb1b2b3535c9cb326f889b3109b26b2e67422b2d708e4b2d6afb9b2ce1b0cb2c42d7bb2bd7d83b2915dc8b28a4b85b25c4252b25a85abb2527b3bb223a7d8b22337b7b219a752b206a3e3b1ffa79bb1f6d961b1e54ffab1deaedab1a8b552b1a67c95b19d2cfdb19a49bfb188a095b153be27b133677a
  | 6, 26 => 0xbd419cb5bd09dd96bcfd5dbcbccc3fbdbc57203abc541ca3bc27da15bc0d9efabbf76e5fbbf2ac13bbf07120bbeabe43bba708f4bba463c7bb91ede1bb7f85dbbb684e31bb390de7bb3156b7bb2935fbbb1b661cbb01de2abaf8b0cebad8312bbaa014beba909dacba8846c2ba75a6b7ba46743bba11b840ba09c7fcb9c4a930b9b026a8b99f5d12b98347cab9653685b94cf4ddb93fc994b91a6528b8a97675b8980e98b892642bb877f077b8404b10b83e6cdcb83bc209b82a9571b810243bb80394c9b7f31432b7f0428ab7d6c609b7abe127b7a24510b773f038b76d0ea6b76577b3b74aba00b724fb4eb722026cb6f21876b6bd45bbb6865acbb659e8a5
  | 6, 27 => 0xc309043ec2d474bfc2be1ad6c29053b2c281a026c27d7d01c24bb30ac245454cc22a6080c21eacbdc21cc1efc21825fcc2070705c204e40bc1f7c16bc1f2a3d0c1eeee88c1c4d328c19ffbcbc18edf55c187bc06c17b45e8c155a17ec11abc60c1045c1bc0fd491fc0dff6bec0d9d08ec0bb6704c0b0f8a6c089fdefc07e302bc0728620c061fdb3c043cfa4c038b9c4bff74d00bff0e139bfee3ed6bfea10d8bfe925b1bfd8b2c8bfce03a7bfcab2d2bfc5beccbf8eb4d8bf70933abf68e9a2bf57eb90bf1d0bf0bf0d94a0bef81fb9bebd7d70beae2bbebeaa9447be881086be749687be51de21be09a2abbdbca969bd9dd6d4bd9609ecbd88623bbd62390c
  | 6, 28 => 0xca948df4ca86325cca7511d4ca7492f5ca6edb80ca67c116ca3b04ecca345165ca34054fca10fc20c9e45d1ac9defdd7c9b7bc2ec9b067fec9a30de5c96b7a33c95a4735c8f9d006c8ec682fc88cd586c8513648c84b52f5c7fa7e40c7a4a16ac798ea62c786d596c78015b0c77eb061c74d6610c74c8bd5c7113648c6fa342cc6e5dee4c6c914e3c6c5f9f7c6aaa7f4c694a4dbc689107ac5fd5fd8c5fd5e6bc56c8203c5693652c53f9d83c533b304c52b2386c521266ac50d622ac4f42bf5c4d6fbcac4c6cfa4c4b1d979c4ab1ea8c4aa987cc48d4bdac486eedbc47dacd7c4505560c4229849c3ebe547c3bf15c9c3728acdc36c6b4cc35f915bc31e030b
  | 6, 29 => 0xd10e9cb9d0ffbe9cd0e4fcf5d097a818d095f42ad083c0fdd0654d0ad05be954d03a4fa0d02908c2d0248651d018bedad006fc6ccfcff1f0cf9e505ccf89d86acf76da84cf3169a1cf1808ebcf155016cf0991c3cefbd24bced9b0dbced2389aceac3ec6cea4f6face95cf48ce5c1ebbce444b19cdd66c68cdcfe8d2cdc44dbacdbbce3fcda112ffcd85fb60cd762850cd5b0785cd31eaefcd295e57ccd45c02ccc9cef3ccc5c1a9ccc5af0dcc2d8698cc22a61bcc164a1ccc11cb49cc10aa7ecbfb7665cbb368d3cb60df43cb5e19f7cb341afecb294a92cb215dbdcb1fda0bcb0ff5e8cafcee64caf3c11ecaec01c6cae93014cad7f953caca9e27caa301ac
  | 6, 30 => 0xd77f1bf2d7761582d76feb36d757587dd74732dad73c0d26d72bc128d714b4cfd6f1edb9d6e74cc7d6877cd1d66abb65d65bac92d65a599cd640224cd5c18344d5bef1b9d5905f6ad57cdbabd5778bdad55e8c19d55d8a5fd55303c4d5512ae7d544709ed4f933abd4e58af8d4e0f41fd4e0239dd4d1b38dd4c6020bd4a83640d40abee1d3e68e40d3dc439fd3ca03dbd36463d7d358a304d34c175dd33b1a12d3315ec6d32ecbe5d325338bd320e774d2f4a6bed2f4711ed2a300e5d2a224bdd263657cd234f6c6d2301433d22c0ad0d1ff2387d1eae7f6d1e41fcbd1dbd377d1cdf293d1c0e224d1a4f84fd19c6ca2d1954040d1846b86d16efec7d1134075
  | 6, 31 => 0xde77eca4de5cac86de520282de326f1bde1bb3ebde0de5b6ddf5ce2fdddd9ca3dddc23a3ddd1dceeddc41370ddb0c131dd893ef7dd82b20add75ab92dd628520dd179674dd07d7a3dcd03befdca52eaedc91ce6bdc873abedc775ab7dc67067bdc64be46dc261b47dc02ab35dbf6eb6bdbe8ff74dbc2eadadbb25b53db6ff897db4e5851db374e9fdb351166db2de02cdb1ded97daff0480dafd4b67daded934da814efcda56efcbda421f09da10f872da0a27f8da010457d9bc78c9d9a8e503d9a47bd8d98089d5d97616d3d94e7381d948d1e8d938d451d8e8c8a7d8cca263d8b313f0d869439dd836fecbd833d92cd81192abd801bac8d7c5e24fd78a46b3
  | 6, 32 => 0xe5f4f2b7e5f4209ae5cd4a73e5b8f249e5ae4ba3e57ab028e5417d1ce53b549de50aad06e4e49f1de4c24b84e4713dcbe46ccca2e4471a2ee443655ee43bc7c0e411f305e3e97b18e3d70c28e3a7915fe36d19d4e365a37be30184c4e2f88752e2adf97ee29613a5e28d61cfe254ebf9e24f3388e246b61ee233c16be21cb3d1e20e08e5e1fd0350e1ddaf2fe1d241a2e1a67614e19b4a11e1851c4ce1712910e169f26fe15fa959e15c7fa5e1572ca2e1424a29e14106f5e13c58e5e0b827ace0b33483e077421be056edfae0504764e006af77dfca1563df2db9dadf28be42df1e12dedf1ad05cdf1099eedf042a02decc6aa3debe692ede9edf87de9cdeec
  | 6, 33 => 0xec4582deec186758ec089385ec02639febf95514ebf3d00debb11d6beba62286eba482bfeb9a9c7beb937f70eb8bf20beb7ef562eb7d36fdeb7aaceeeb53de99eb4df12eeb473d75eb2cd265eb2552f2eb2135c1eb0d135cead63f5deac337d9ea6898c8ea4e9a82ea1974c7ea0c25f7ea014770e9fcca18e9c5d505e974ada4e9678231e9600439e95a11e7e9382024e92090aae911acb9e8d410f9e8c8a4d5e8aa7748e872ec00e85c7a84e84cdbbfe7a79fd2e79a3833e7902385e771bc43e76a858be719f544e7156822e6e6e5cae6e68ceae691c275e67ed172e6692cf9e6597019e657861ae6535bd2e63fa052e629e418e60bc35be6044e4be5fc6f4e
  | 6, 34 => 0xf40bd775f38ce635f37e0968f3600ed9f330d3e1f3167b60f314027af311d981f2ed9561f2e31283f2d1800af2aa959bf2960b7ef293f434f24b9ffef223e7f5f20623b9f1f05dbcf1dd7802f1a55959f19d4d6ff17b1178f15a71c5f15930dcf1575aa0f11efd99f0bd33aaf0adab7bf09e1a1af0168debeff93416efbff551efb2d313efb22faaefa010fcef604983ef44e89def1e8f09ef0a07b5ef052199eef1d04eeeecce41eeea117eeedf015deedb998beedaaf93eead87e6eeaab381edfb1fa9eded8e8bede2fd8fedb7deaeedb5bad5ed6f5abaed652011ed38b708ed2150faed1a96a3ecfd4c4decf272d0ecd8019aecc7c508ecbaf191ec4a9ec2
  | 6, 35 => 0xfb1f0ac0fb149793fb0d8a47fad9fc6dfac394dcfac118f0fab503d2fa9a3b70fa7936e6fa4f80c9fa288612fa20922cfa0f9c6ef9f474f6f9d25207f9c4c7d9f9c0ed84f9ae1c62f9adeaadf972fc07f96609f5f95df659f95adf34f90a1a39f8f89debf8f30f0af8e4f538f8b62e59f8ac4efef8a51b90f89f5afdf896a7dcf8901d90f86f02c3f85c3051f84d4fa5f8392baaf8135d33f7cb441ff7b68b49f79c521ef7676ff7f763ce17f6e15bfdf6c97123f6bb19eef6b8372ef683f982f667d92af64f9965f63f4529f631d9e5f5e68223f5c25693f58fe6c3f57dbf59f56aa232f524d58ef50cae3df4d7432ef4c39d1ff439b9e0f4215352f40f8089
  | 6, 36 => 0xfffb8167ffe7b76affdc8cf9ffca62b9ffc74d98ffaeeb31ffa40a49ffa2742dff9fd6b2ff36b8dfff190230ff0316faff01193efed6e363fe80f1f0fe7ee412fe71d8adfe6d91adfe42c9bdfe3e3619fe183a70fe0aa20afdca56c1fda64cabfd76da79fd5af625fd51ad9bfd0f7f9bfcf9b0d9fcdac7c2fcc2afc1fc9e9f6efc8e7bc6fc3c3965fbd25725fb9a1774fb90f242fb89d0f7fb7388bffb61377ffb469d1a
  | 7, 0 => 0x4baaeb0047e8d15047724df04715e16046f3483044924e6043a6e84042d2f9d04297839040aaf0b040a2ce20405c08203f53a5403e8aec703e0152903dc30aa03bf2a5503be42c303afd08103ad58cf039d2c0803610dcb0343f5940342ee7a0335143e0328288202ff1fd802e42d5302df9ee002db817802d338cd02bb630f0295a90b0263fddc025d3a570253055d02463e470229742c0229321f021f2246020343d9020181a201ef9d1c01e6dac601ac8f3d019f51af018d077601851965016d7b820167dd250122554d010ce2dd00eb434700e82e2600c5aea200c4ead700bcc8890039e2be0025265100242408001c45a10017d70e001528ba00053ce1
  | 7, 1 => 0x90422d808da97c208cb9ce108c78f8508c07176089bc0210895d5190893c4d7088ec9d50883b66b087d4564086df8bb08576a7b084564110814753608028ac807df2a5807d513eb07cfa02807c6446507a1618d07983db6077e2f71076c3ff507656877074e4c28074e33b2073325e0071ebcc60700674a06d187dc06d133fa06c0c02a06b4747606a471e50680e71e0674bcee067308080654a908064355600620bd3c05f6b71805f2387405e0f05005d7f35005c97e6d05c0e5f605b8ad5a05b329cf05b2eac505ab6a7705a8bf0c057f58270573298d056af0ba0567fa510544cdf60533fba605323fee052b654504fa6d9d04f5e95404e108d104d064d1
  | 7, 2 => 0xd1892a30d152e4a0cfdf2310cf5c0fb0cd3e9650ca4221a0c93bc140c9328990c854abc0c7aa9730c79115c0c6eb1cc0c6443de0c5be1980c5496660c516e970c3025590c2d1daa0c1b94cd0c19eec00c0fe2340c0c1c3f0c023b560bff65300bf7de240bf1fbec0bbea25c0bb355150bb2f74a0bb25d320bab456f0ba5a4d20b6c46ab0b619aaf0b56d81a0b4a5c000b236e970accf95f0a9570fa0a94a9750a6dfb220a6c4f450a61674a0a5db90d0a56f05a0a4a18090a49c2db0a36dea50a3643350a1c88f40a01adfb09f7f41009e5203509bca5c509baeccb09897a5809618cf2095537f9093db680093426e00931d2630920a14b091eb377090b2c30
  | 7, 3 => 0x10dd9bd910da826310cbe37910ae3699109fac4d109959ad108dfb0010873aff107e292e106c5f9a106946241065a98b105ccc4510562e96104ddda31048e8a5101cfc11101cf31010009c120ffd599a0fd8b3870fd7443b0fcf05c80fb89c5c0fb172a50fb0910d0fb065620f9f8c4e0f8e768b0f856abc0f7b5a820f66eb650f549abe0f4df9e70f4449ac0f29ba8b0f27162b0f26a12a0f250b2c0f203bde0f10c86d0ee2931f0ed7fff80ed51c0e0ed4b88e0ed442a10e6f1de20e68f5ce0e592e150e5684bd0e36022c0dfece380dfa82c30df6814f0df40d960de050250daeef0b0d8f4d4d0d8b9d1e0d8b3a6a0d4b6ee40d4180e80d37803a0d1a2027
  | 7, 4 => 0x15613a2615554fd0154a768515441b09152b3c7115154c3c150a05e714c62e1414a98756149a4ea114916fcd147670b2147236601461f922145613db144ddb3d1410a82113fda56313f695b113f1bd2713d3a4da13ce3c3e13c8287413b13c8e13ac2e7a13aa7742139ec34f139e8f96138eec7e138b2c4d138177d5136027421345c7c5133bd6551332ca0113244ead13181fe31307281b12e4a74a12d8e3c812cf697112cef26b12b75a7112b6d815128fa588128412671231c29f1229b7271205328f11cd590511c9fc5911bea57911bd924211ac34501194d57e116ebe311158f64f1158bc8d11500d461149f222113876301134c6be110db5a010f31c58
  | 7, 5 => 0x1a74c2051a5e63101a3020dc1a28899f1a044d351a0397ba1a01f53119ed676819dd7b8f19ce7c3119bede9419996e0719729319195e4838192a885a191c8807190ae40b18f4e10a18b4e504189a36991892754218917f94188f0b2a187ffb9c1864a273185ae1601836c62e1833af09182077a4181c66fd17e17fa417bc20f017b09b261788ef501783d36c1783a818176b84f01747ce401746a36f17403b34173ef4c4173d300d17355bf6170706f516f738fb16d1054216bf2a3716bb34f816b566be169ad4dc1682538b1674e95d1669e48c165cb2a91656f99b162f61481605706515e3d4b915bf0bfb159e41e51586e4e0157b12831578ed03156abd5e
  | 7, 6 => 0x1e82e74f1e6d19541e56cbc31e3c1ecb1e32e5dc1e2f7dc81e21ef461e1b2e8b1e153d671e0807f01e056e4b1e0058df1dfd14991df5c4f81de210981ddd26ef1dda8a961dcde2e21dc0ed751dabb3e41da1c6791da1be511d5587171d2bedce1d2962ec1d1f37111d1bc8901d1a31a91d114d191d0c61251cce2bb41cc8338b1cbc6c011ca711891ca6c8251c92106b1c59986f1c54452b1c1695531c166f5f1c0f2cc31c0377111c02e4e51c01b2da1bf541bb1bf4b44a1bbe39af1bb5a1481bb5557a1b9b06e31b77905d1b55c5ef1b3609e11b2cb94c1b13bb7c1b0cee2b1af7262a1af445b41adb9ef91ad9f8181acdea841ac88afd1a939d131a76b50e
  | 7, 7 => 0x23e1233a23dff6a623bebf2123b7752d23aa133923a55835238b82022380f5722371f15e237151092363757d23450ca423439c88230d7c2c22ddbc2722a78fbf22670883224a0743223d23a7222383cc21f0ebfc21a06acf217de21421677a512164fee02161cccc215f5027214525f5212015352118d8ca21148a432109b4d6210940e420fe3bd920fce69520fb4f1320e5768320db1d2720c2d72820b14afe2076b11e202b40b2202839e4200848ee1ffbcd6c1ff874121fe1b0c91fd820ab1fcf63731fa9b9161fa465041f9548cc1f90ec081f6a63f21f4a28031f4677561f1742f61eff32671ef8920b1ee0ac651ed603e91ea89fbe1e93433d1e85d81f
  | 7, 8 => 0x27da4ea927d6d48b27d27a5a27bee5a62794709c27872db9277a89f32773e4862771952f276900822748bb4a2726dd472707f9c226d8735f26c8b5c626c7434a26bb045c26aab89b269d04852695edf6268aa00e2663c3e12652e8212650b4a126404aea2624521a2622528f26144d3626099ed52608f2df260856bf25cb5ca825c5d19325c4720925bbaabe25a22a7f25a09b1c259aed97259918d02570de492522ba3a25151cf425029ba324fe889724fc8f4624c4815c24bff09524bc32c924b658dd24b5c5fe24a75246249f1d5e2466b75c242f2f08242a74e0241d8197241a19e72417414e2405376e23f4b53323f1c22923efb98523e95a4623e5f4a6
  | 7, 9 => 0x2c56f4bc2c32b39c2c2d9a8c2c13df762c0d41422be0b6e52bbc899e2bbb38e22b7f1e142b7d99b12b7940bf2b6d142c2b3290202b2604c72aff1c0f2af4ce1b2ac5b9242abf74ef2ab2c1112a97319a2a8854e22a7f6c962a71985b2a5f79ad2a5af2ea2a3de8392a374aa32a335b0a2a20277c2a19c0be2a05c5f029d523c129c9501129b0293b298caa25297400f82973011f2967649129675f10295e95d32959a0af294b4036293c0fd52937a962292ec3ba2919d838290de78028f04e5128e4fcec28e4af2928e07b2128c3a7c328bf031828acf73c2885da4d28827cdd286ba395285080302841347c282ec36b281f1571281da14c27f479c127e49567
  | 7, 10 => 0x3067662a306461c730566f67304644a53044b9103037a380303247ff302f8f99302a0ae3301c9a442ff107542fd90f922f89bd162f7e31ac2f76da822f6d42392f6ca9782f5694862f472c512f244e602ef590472ef501342e8c28742e8a83252e79a6882e65c3952e55d47d2e557c142e4e0e2d2e400bc22e28a2bd2e251b222e1f778a2e1d68462e1add622e0948b22df952922ddbe4da2dd5e4112dba570b2da3a6b82da08c252d727c8c2d59f7b92d48cd4d2d1a98902d1928f62d189d522d0f860f2d0b08af2cff6d652cfd4cb22cfaddda2cf8972e2cf366bf2cd6ef4e2cc6b4a22ca651be2c9c92ba2c8aa9ca2c87d0ef2c81bcac2c7739642c67e436
  | 7, 11 => 0x34ee4cf734dd061934d04f5c34c730bd34bea71934b3dda734aeaf24348ee9a33483201c34774e07346b68ca345c4899345999223457b9423454e35b3442cbb63426fff1341c5d5033f9e51d33f67b8d33e033d933bdd48c33b8069c33addc9633a22547337098c03326806b331fce8c3309ff4532ea982232c2068732b645a532ac8e81328aacd032830aed3270438c3247800a3242697d32416ccd322456fd320f04dc31f3ad7631eb022d31d4843d31bdaf9d31b7afd631b52cbf318e383a3188d9d431173372311656bb3107d3ae3104b20b30e872bc30da716d30d3ff1530c2219f30b6f38d309c69a1308f3f3f307e06ca307c57413074800e306caa7b
  | 7, 12 => 0x39956045398a7b2b395f96ae394b5a23393fefff393e4cc339235e40391f6c3e391ab80638f9c63438f267cf38e99df938d7a32138d3faad38d12d8038c12eb93899b8e13890da0d38876712387cf5323864c6d4384d62593811164c37f131a537dc1a3637c82cde378e0f84378a8f7f374cd303372ed2c1371be021371a9bf53701a1ab36f10f7e36e5af4c36d7cbaa36d73d8636d40a5d36c6fa5e369e9c9d36817d763669b83f3648f488362670f8362303d43622fc1e3620a0303620182036156f8735f43c8c35db239335d968a535ccf2f835b2022735a75d52358f846f35611ca33558608f354cd085353f3678353b912135100fb9350e8d433502d308
  | 7, 13 => 0x3d6c78043d65748f3d5db2783d35d61a3d1d40f43d084ce73d0545823ceaa2313cc0bad23cb7623b3c9c71603c98eb5e3c8bfb653c7ebbf73c7eb0e93c73d4ee3c6977bf3c5d3ae03c59c13f3c4b2c0a3c2f78233c1fe1e43c05e1c63bfbc27a3bf073813bed95723bc01a9d3bbb8b303ba453603b9dcfd13b901f663b749aa03b726dab3b6e6ab53b58f2743b5500ec3b3ea1f73b3c9a4d3b1fa0fa3b1ea6523b1437703ae89a9b3ad5750c3ac692903ac38fcc3abe94773aa762e53aa0418d3a9deb413a9cdd1a3a8ed4723a8927f03a69b24c3a6372fa3a579aa73a5731083a46f6ad3a3b06ec3a37bb343a32ce193a24acdc3a15b8653a12897039cfc3b7
  | 7, 14 => 0x423eadcb4224a1e642134c434208476141eec1fc41e403b9418bb654417ae7e74177f91141588a444156fa744133cc20410e938c40fd5c8940eb068640d524be40ba3bb340a486c740a4490c40a1669c4098e045407b21bb405d22dc402f62f5401e87ad3ff1e5783feb4bf63fe1dd833fc6f07c3fbcee743fa021c53f9fabee3f5b35893f4ed1d33f4d583b3f3a97443f36e8fe3f2fbf1d3f1f0e073f1cfa913efae0763ef7982f3ef413743ee60e733ebf5c103ebb84db3eb782c13e81c75e3e7f90f43e51fe3b3e435d163e294fff3e2424c43e209aba3e19f81b3e066e433e0301fa3def7ffc3dc733513d99a0973d964f053d7b3eea3d776d8e3d71fd59
  | 7, 15 => 0x46831588466fc30e4666b9904606945f45f3049045e42abb45e12de845b6924c45b5059c45a4de7d45a4d2f2459eb65d459ded53459d1a4f4599525b458c9eb8458c1b08458bc1a6457ce1024566e4914566213445661be64561370c4555d85f44e903af44d5ebfc44b0b53e44a2d48b447f5f9c447e12ba4479c384446609b644611424445d2992442d00d1442c39194421a80f441fad5c4405a4ab43ff470e43fb9b2c43f9671443f8662a43c11da543bdd24743879ed5437f917b437cd528436cd639436b278c434d0023433fa33f4318554442f0df6c42e7690642bd3b9a42a809fe42a6c56a429d17f4426f3ed6426dd9344266f78e42428944423f8f0e
  | 7, 16 => 0x4ae809a44adda6ee4ac0c02e4abb17904aac3dc34aaa954e4a9393794a871b3f4a86e95a4a4cd7ba4a2917854a2198354a0bf8684a07ce474a058ddf49f621b149cb1fe649b03c2b49a68b81499f41ff497f90f9497b09134975047e49622c00494f1930492a2f2d4904ab3748fdf2d748eaf00048d8910148c04c3848bd77d348af750d489e7dbe4887d501486b9cc54860daab485a28854852601f483f6f0a483be76747fbf96f47f6f31247ef23c547e55ee647cd22e347b5773047ac84a947a798f0478a6e5d477912bf4778ffe147594c1b47506286474a10fc47308869472f49f74710109f4706a6fe46ec1be346de68bf46d957714697f60b4691d9b8
  | 7, 17 => 0x4ea88e0a4ea2bd074e96e5c74e4db1944e3c11704e2ff7f04e2e2ce84e2ab54d4e1dc9614e1ca4aa4defa2b84def43ed4deb64974ddfac4c4ddc293e4dd9ec3c4dbcbe694dabd0274da171e74d6e1b0c4d5e53024d595cf34d4aaa764d46f6c24d10f7f14d0e53624d098e084cf5d6d54cf01bbb4ce4445c4cc3be474cc2d6d04cc0f5cc4ca4bd904c80d1ce4c7de44c4c5f6f204c4d50724c4bcb864c36b62c4c36ac474c35789e4c2f80744c2e2dab4bfbeabe4bf3e4014bf1bf454bd65d2f4bb6a0f34b9779ef4b92cec84b6bf52e4b5bc0344b5a26174b550f714b491e144b37e6e14b31c1eb4b3060ba4b0cb4714b0889f54b0721694afc9a304aee9569
  | 7, 18 => 0x533d603a532862f05321ec1752f39efe52f219fd52c0609052bc8da352b1d9c252afc25752a96c2e52996d67528b5c3a528577355271f78f526918bb523c23fc5237fd6952368d01522d049a520b52db5208b2f252083abf520551e451fb152a51e844e151db4f1a51d54e5151d30ba651be1e2651b72dd551b5763d519f6d3b516eeee8511c228a510ac6f250fcb6f250fc017750f73d0950dfb50850cafb8050b83f3050b5442c50841c1b507d7ea7506f73195062e4425032f2b950039fe04ffb3acc4fcde3704fbcef414fb750c94f961a4d4f87c10a4f7e88544f6f0ebb4f5b7a724f0a1a614ee5feae4ee201a54ed214934ecb75194ebdb7684eb544c7
  | 7, 19 => 0x57106ce8570229de56fb2fd856f51c3656d5741356cbbe3e56cabbf056b8c95b56af60d256ac910056abf8c156ab69a856a14018569e151f569a6a5b5690e8e556884bea566fadcc565a3d7756590b955656853856468bb956415b8a563fe677562fd87f5621884955f8209255f262bd55eaa36555a924185593c9de558e81ee557b7a6a55784b9c556da6c7554860d65539a68b55207afc550f9dbf55073dee550243ad54d6592e54c65b6454c0517154ba88d254b65dcd54acffc254acc0f054920a805478803b5471d1aa5467132054617bf9545e03ba5431b23f542a9fec54221d93540efd8e53f8e5f453ddd8b053dc75bd53bbb74d535d66b7534ac4ae
  | 7, 20 => 0x5b212d615b1b4a615b1760205b143d1b5afa021e5adc2a955ad097475aca5d735a9cf1fb5a79a54a5a7796375a757c235a7264ec5a6c9d4f5a4d2e935a2cc3f45a1effc55a06035559d8d2e559d3750159caa76759c25e085966fabd595aae7d592b5eae591ff81c59166efa58ec85ee58e9a7b558d6963f58c7437a58c5e68058c2ef5958c29df858acce9758a31f1d589a9cc45897919d58849cff586b8e7658612ef1583b74235827cd6658224c15581d665c58198bc7581980fa581596885813abce58039e4a57fe0e8857c8fa5857bac9bd579bb54d577474e75761bc1b574e6661574a3c075737977757378c3857359e81573423d15720bd415710d068
  | 7, 21 => 0x5fa64a485fa624535f9ac98d5f8d96835f87524e5f83829a5f687c825f66e6445f6459b65f5fcfdb5f5776295f4dc09b5f3d762a5f3975ba5f35ce335f13a1b05f0fe0325f0d84585ef7b5895ee804db5ec1425d5ea6b4275e917e035e88f3ec5e864f5e5e7b8a525e3ee8a25e2b0c335e06b56e5e053f7f5e0226725e0129b55e0044cb5de29db05dd275755dcbb89c5da496675d6e4c365d472c355d3db7035d2e1c305d2b433d5d185d8f5d1815015d16f8cf5d0fb70a5d068fe35d05a0265ceeb28c5cda09215c9a57b95c8704475c7c04cf5c4882b35c3bc1e55beebaa65bb6bcf65b799ad45b679dae5b60eb4b5b38b7205b3784745b3254e55b29580d
  | 7, 22 => 0x639d7a8163965c28634f7dbd634890d46332e169632c3492632afeaa631a15e46305ed4162fec6b962e545a562d6318562c1305262b0a60762adb27b628d6179627f268162778cce6266c28a62641666625bb74b6245d479623f17f66216a7f36210aaac6205d88361f7222a61e2833e61d112ae61c7627361bd9d94617ec33d617079bf616793736162aa7e615fe206615287296151516d6132823b60fec69460e5b79460dd91ac60d3573560acc2c760abc951608f0109607e89b7607ce25b6061a65e605c2bfe60513f656041c9f0603fd012602ebcf1602bde88601fc3c1601d50b96013f4555fea561e5fded30d5fdec53c5fc6f96e5fc4a3aa5faa2c4f
  | 7, 23 => 0x67f04f8667d44f0c67bd3c8767bb7b7267adb0e367a5da8667977d716785dc5d67796d5c6767de4a6763546f6758fd15674b1edf6742a7d367283fb66722e9246722c01367198ebb670bfc6166fac07966e46e6666c4c6f166c18c7966c0728d66bb724e66ae5133669c619c6698bf27668c7880667cc29c666e9a366660800b6653a3d96640f86d663c2b096609914065f8600b65f7a9dd65e93dc065dd7ad365b4cf4a6598c753657ed0ec657bd76d65571c9e651f5e41650c780064d8318264b7656c64a6aa8e64a0ecf164a08c946493563e6483cd406467ddbc6456718464519a75642ef581642cc938642800c463d0bb3c63ccff8763b72ebb63b38c40
  | 7, 24 => 0x6c3d6c836c195fe56c0ecbaf6bf872a76bf5eeca6bee9c076be0f1a06bcc8d236bbf84746bb6c94b6ba0ff156b9ca6a46b79b4256b504f2a6b3804a96b010c036affe7c36addd2ff6ada373b6ac5e7666ac4e77d6aac0dae6aa33a2e6a90f3806a3a5f1d6a30c6d46a2dde326a2d75566a1cb47d6a1c364869cae70769c9e54d69c7945069c1222869bc6b266992759d6991695b69904ec9698f8f77698f25f46986998d69768c8369658e9969658b746960870b6956c7026954d6016951e5e6694afd7b6940c098693e0e7b693c5b7b691cc0ba69146fc769136c29690b0d3968ff83c268ebf65168ddca6368a31cda689eda766875b9f5684bfce067f8c41b
  | 7, 25 => 0x6facf3ad6fa86fbd6f508a4a6f4597c26f318fab6f2ef3376f266db86f0b2f436f0a6fb16edf7c9c6ed13d906eb50fec6eb17b956eae97dc6eac48236ea2ad826e9f0d0f6e9a9bc16e9840396e8f62fd6e8e9c7b6e89117c6e69e79f6e553f6a6e4aff166e41a8da6e36e1126e2bac986e0d8dc26e09f0ed6e0929b46e0026636df0fec26dcfa7436dbdca856dba452e6da5f5c16da035b16d890c186d87aff76d7922ef6d72199c6d6196406d5e6aec6d44eb276d1b550a6d16eb2e6cfd717f6cfb1d196ce00edd6cd7fb416cd4e41c6cca26066cc64b1c6cbc204a6cb455396cabb9786c873f416c81d66a6c8189526c6b07056c55ce416c4a4ff06c40ebc8
  | 7, 26 => 0x7445e3d37440f117741431587412504373ff5c9c73fec65d73e8c98073cad92173b7125c73b11193739d6ef273944620737eb88d73722950732734957324b6a27321287b7319db9a730b3a7572d87a3472cadf5972c1e66372a6bec272a64171725b8f8c722f623071fe46de71faf6d871f599e571ebea7c71e7969571e37b3771d8fff671d3a02871cfa26f71cd22e171bccea571b6c75e71afb55271a7153371a437ce717d774a7160c8bd715a4b9671541dde713c77d0711403f870e8ab9670e175a870dd06eb70d1106770cd5ae4707653cd7073b5c17054ccaa704a65907047ec7a7030f8c66ff442ca6fe68a046fd5c76f6fd59d1b6fc727d96fc2e213
  | 7, 27 => 0x795af5387941415e793f4342792de5327928a4307920251f78ec302a78ebe05e78d5c40d78c04389789e7b0c789be7d6788c2ff57887bc037881ab04786dfc597860e639785ddb12784b710e7806e96477f2f36777dfd53c77dbdffd77cbd18277c666a777aafe61773a9c7c770282c077026e9376eb3c5676e3013076db12b376bbf7e376b7deac76b21c70769bbd88769312137692210f768d3e1e76883f0f765f42f5763e9c90763767a9762067a376010ff075cd0a4575c946f375c5f8b175b6981575a60f8e759e1ba8758efba475821912756c266b75496f4675486fbb751f62837510f5ce74fb6bb774dd2a1a7484cbd37480d24774730a6574709886
  | 7, 28 => 0x7de629e77dc7732a7d87996f7d6e9ad67d6b8e997d619e897d4a419d7d2a18b97d28b80a7d22d1117d0c8cbb7d02a2e17cf70da37cf5c9777cb6e8067cb5e48e7ca19dfe7c960f687c8a058f7c85f1297c7f02d67c72f4d57c68dd4f7c4f3aef7c42fc2b7c1ebfe47bde17317bd8a2127bd6da417bce845d7bb3936c7bac4d1a7b95687c7b8d2fa97b81fc207b6815b37b5c396f7b5a16757b564d3e7b1b91e17b103aa87adc533a7ad078527ac56af77ac3e1087ac25a5c7abd3eca7a9eb29b7a9173177a88c2e67a715ace7a6693bc7a5716df7a451b037a33f5d77a32e6c479ef6f1079d94eb879c9e69c79c81d3079c53e607999a79879893ff4795d8d63
  | 7, 29 => 0x833c7e948315c73283079e2782e9c97182e4820982d30a0c82d2137d82ca2daa82c9e5be82b0af5c8290070382771924826bebfa824020ed81f05b0081c8c2f4819b4b0881975c23818cb96681704eb8815ede6f814998378147aab08145ad868128f3f381274c7f80f8cbb080e3c6c680e20b5980d3e75480c5100980c3c81d80c324898074ee73806943d1805199b480411c17803b4860802c0787801b2c61801900037fe707dc7fce8be67f8349fe7f6c93bd7f5292427f295a5c7f2619507f1dbf9e7f197a457f1746c57efd88107eeda02d7ec9c7b37eb5102b7e9e811e7e9037aa7e7cb87c7e5eb0787e4c98d37e2be22d7e1ad5ed7e151cff7dffcae6
  | 7, 30 => 0x87dbfe0a8782d64e8778745f876f0e268762aa5887614ac6875f374e874f8de9874d5494874a584a87413bc78739d4ee8738119c87299de486e9d02786de67ba86d28a6386cb5aba86b039ef86945ef8868b04e48687ba56867fb44986740dc7865fd91e86453eb9864345b3863ce0d5861a5c818618a37a860c2be685f0642b85c3ded685a4cbd18574e55285721f6a855d1c4485089b3d84df166e84cdc56e84c8f40284bc8fc684b611ad8494ba2f8488c06e845b963e8453f5e7841e8ed6841cbaf984135e9583e19bc583ddb49583d6900c83c7b72d83b377ea83b31a7d8394a9d4838594c78369a809836650848363c3f6835f684e8341e6cc833dca22
  | 7, 31 => 0x8c4f1d258c488a708c3afb688c0dff588c095adc8bfbe3e68be58ad68bd8ba188bd8adc78bd84a478bd6858c8bc72c6c8bb47e078bb1328c8b7d663c8b793b1c8b731e078b69ff958b67488a8b6659f88b55b5f88b414eb68b0bab2e8ae474e18abc8d908aba401c8ab9758c8ab280c48aa94f158aa2abe88a7a9db88a0de2bd8a0183ea89f0af2c89dcda8889d77b1e89d4996d89d0fe8389ae061d8998ffc9898f820a898b3e29897e3b2c8964002f895abefd8952d79489274b778916dc0f89152cc98906e63988efdc9e88ef6b0288be59ce88b5d703888b0dc6888486d1887c62ff887a3d668869664f8856635b8842cb4f87f2185f87ec3b4887e29fff
  | 7, 32 => 0x900fa657900e35ef900c738d8faea48c8f8b65ae8f81b9038f6eb9328f64cf5a8f5b9df08f4ddcde8f46575b8f42b40b8f3d59828f215ec08f171ff98f088a868eff01518ef0bda98eef66838ed8dd848ed6728c8ecc8e8d8ec7b0ec8ec351418ebec9e28eb3be838eb2bcc98ead3fb68e97e38c8e902fad8e8d21e18e68f6f78e6302838e5910f58e50c49a8e4e66158e4b49138e46ca478e3eacf58e3ea5ec8e3d634f8e3abd628e3467d78e3031148e26e5f78dbecb828da850658d9ebf6c8d8bf85f8d8accb88d8425078d7aed198d7869e68d4c7a5e8d40c5ac8d3de02b8d3bd3218d145d498ce0caf98cb996418ca48d428c8d4e388c8c237b8c5216ac
  | 7, 33 => 0x949a11839493f2d89492ba7e948c81099489f60f947cc7b2946e01b294603ffe944b5ff9943f95f29430c686942cab8d941f45fe94188522940b25729407b31793e29c4493a98caf93a2254a9393fe439385ce829366d4d39365fa5e93593a8c93492b0a9345020293364e809323bdfe930ebcb392fb6e8992f2bb9f92eeee7292ddd80692db25c292c950789291bd31928ecd3d9276841a92646ea3923924e7923619c092352ad9922628d2920b519791f3ff0091e1923691be760791bd45d291b813ea91b41eab91b18ab19180cfe5917d6985910d719d90eb9e8f90c5b55c90b5dc02909c65449073fc369061903f9044a7e79025d6a99021167190195d06
  | 7, 34 => 0x98c6cc9598a38a6898a206619897bb2598921757987df0ac987780ca985e39879850b2c2983f626e9836ef269824d781982427d298132aeb9811ba83980f33cf97fd6b5a97f411f197e3684197e2e88d97e2ad7a97b7e58a97941ecf9785ee349781008d977f3c569773f442977147d69754dd7a974a5a39972d529c9728c2da970db1d896f9c0ce96e3be5796d72ef9969a8a4c96816d65967d96ad967d36c7967bbaf8967b6850966f3a8b965c9589964ecda796305e1095fc3bbb95f24b8195f134b595ef59af95cb079395c7433b9590b85b957ce2299556de689553881e954d6df6954a07bc9524095d94feee7c94e8795694c3f89494a6a29b94a5263e
  | 7, 35 => 0x9d1c0c8f9d14bd429d12b9ba9d020fbe9cf729b79cf4c6399cee05e09cebfdea9ce940459ce83a339ce503cd9cbdea8b9ca0aa3d9c86972a9c7a1c8d9c6d66999c4db9bc9c368c259c31e4e49c0a3ca09c0945a09c029e899bea9eb89bdee7689bb85e6a9bb771909ba5a9de9b8969d89b837b049b80e93f9b7956e89b5bb1f19b53791e9b3677959b2f12909b27740c9b17b3729b0132a19af07c7b9aeb76b19ad9b7239ad10a5e9ac15c4d9aa558329a9d4eb79a817b329a67f3379a5464e39a538d659a47073599b7a33f998e521e9986c4ba997e3ccf99729ca9995d02aa995814129937be1a991f47cd991a12f1991212bb990ffb6b98f5fe4c98d07cd0
  | 7, 36 => 0xa214873fa2066a62a1bcf586a1b20a73a14a8c27a139947fa1345213a1215afea120baa9a11e2498a11dae43a11daba0a116a24ca10bf6fba108c927a101dc92a0ffafa4a0e7f813a0e1b3dea0c6eeada0a58af5a09e7462a07ea6aaa06bbb55a050ed2fa048e404a042666ba03d4760a03a73baa03392da9ff67dd09ff15ca99fb4570d9facb8849fa3366c9f81a4f89f0e8e4d9f0dd7639f03d0f89ee7c6f89ee491dc9ed42a8b9eb1c3c19eab00239e846bb59e7937709e72bf1f9e63c5089e56811f9e36b0469e33d4ec9e2dbe589e0d47ce9e0665df9df4f9a79df4b9499deb9d439d8e14769d5b790e9d5333bc9d4e037f9d491c369d3e8f329d2bd959
  | 7, 37 => 0xa67792b1a6768364a66c3e40a66c152da63e017fa6375980a612076ea6070061a5f87e3ba5efc540a5ef21d7a5b088f5a5ae4bd4a5abfc05a5a83a6ba596fabaa593fad9a58968f4a55cdebaa54da927a54213c6a53f8738a51841d6a4f18a74a4e7b630a4d4300ea4d35194a4b7b929a4b5f3baa49c7515a48abf72a48a5667a454cffda44709a6a43fa735a43147a9a427599ba4261954a4234630a406231da4033f63a3fb12fca3d0744fa39c9fa5a381a8eba375a935a36b0c3ca35ea4b2a3569a00a35679daa33c3edda33be304a32d150fa304b735a2fae475a2e8a51ca2e78caba2da248ba2d7d3f6a2c803c2a2ace8b9a2a0d34ba26fa34ca241a4fd
  | 7, 38 => 0xab421eecab3fc371ab2ca36dab2bd264ab141e4aab10afb7aaf7e2b6aad1f4a3aad0ee13aac45fc2aac219e3aab8de38aaa55f0baa9df40aaa82d705aa6547cdaa4ad4a5aa452991aa28bfdcaa25f412aa0163e3a9d01b85a9ce7a41a9c34916a9851227a9744f92a946f7e0a930a090a927f774a90886d2a8fd293da8e4332ca8d0e661a8cd2faea89c906ba89a1b07a872668da843d86da84315e6a84135a5a8255610a82101fba8086fc2a7ff2422a7f6c32ca7e07051a7df1306a7dcea2da7c8dcf2a78974f5a7730644a76e1ed0a7352dc1a73369e3a70aed3fa7070867a6d9327ca6c48d24a6bd7744a6b17e2ea6b0199ca6ae84b7a699bdbfa697cd48
  | 7, 39 => 0xafa76b89af9eea97af8a98efaf82e6f1af7e5c2daf668ffaaf5dc336af470c66af3a1f85af0a244eaf007b4baeee63a6aee9412baee36da8aedd696eaedbeef0aed670efaec6af58aec114e0aeb8f7e5aeb5e5a7aeb0ede8aeacd1bbae9b1d1cae8466bdae7a07f8ae7415a5ae732135ae448bcfae28aeb7ae170e0fae0bcf42ae08364cae04ef61ade83b3dade70d20adc12d2fadb6c9f7adb40d89ad543dbdad4fb26fad35d9b8ad1d40b0ad13ee5aad09eef0acd3b800acc6719facb391a9aca8b8e4aca46ad4ac8e4406ac72a514ac6badcaac52d070ac526cf0ac261f43ac203c81abf9e0bdabd72b8daba7945fab7e2dacab73dc60ab6e4e8cab59fe6e
  | 7, 40 => 0xb37b6639b3686ebfb3562109b33dffa7b334208fb3333cbbb3278471b3268dd7b320141eb3156a73b2e61f3db2dcfa5eb2c75d23b2bb2a4db2ba9035b2a359d7b2a1789eb2a16f37b299699db28f99edb28b9fb9b27d87b3b252427ab23ccd8fb2232babb221b11eb2121efcb20383f1b1fcd682b1efeac2b1e9f931b1e54ffab1e54cafb1dec160b1a60c98b1908a5bb188cfc2b1838f47b177d426b16a3610b165918ab158ad0fb13161ecb129e2dcb124e6ceb11cca9ab0fe0b1db0ecb274b0e0351cb0bf5608b08e6291b0742a79b05f3adcb044ba39b0443e12b03b1c5fb01e0bfbaffbd78dafec201eafe9653dafd81807afd5efccafb5dacfafae9a9d
  | 7, 41 => 0xb7f96484b7d97460b7d4167cb7bed18eb7a98e0fb7a8f6efb7a54ad1b7996905b791c31db787d481b7821837b77ac933b72f4b60b6dc7aa2b6d59dc0b6d28a68b6c7113fb6c687fbb6c4937ab6acabcbb6a92fd4b6977c29b66db2f5b6632867b6358400b6286ee1b6043fc5b5ed5a28b5e1844eb5df9bc7b5b930d7b5b77e2ab5a9d5c7b556e661b5500f65b533f09fb5312130b52bb7ccb4d3a14db4d28f2cb4c8bb29b4be85ccb4add3aeb4a86d23b48bece8b474ed5db4743d2ab46b6fb3b46a907fb4659c05b4497cfab435d447b4348ac2b42f2ed7b41f3c63b4122ae2b40a363cb40748eeb3ef1ffcb3eefb9ab3e25050b3aebd22b394a505b38adc73
  | 7, 42 => 0xbc7ca571bc689002bc5e90babc4e049dbc2979f5bc1d1430bbfcd59abbf7f259bbf07120bbecc5edbbe6e79bbbe0a808bbdea910bbdaac58bbd221acbbc7133abb9f5d81bb6bf353bb66c8b2bb49c479bb45b8a5bb27b67dbb1f7adbbb151e4fbb0dc1a4bb0d1c18bb05c3b9bb047345bafab8a0bae435a9bae2731cbae239e0bad40945bad05b77ba99951eba97e60bba87a5c2ba3a7919ba39fcc9ba330d8eba2fc850ba2e2597ba26873dba1aa519b9dd9279b9cec865b9ca7d3ab9c6ad7bb985498cb923739db9114bf3b9085c14b8f7a697b8d85c30b8bf43d0b8b4c543b8acffccb88ab25bb8644295b839de42b82ebfcdb81852e2b8110090b80431b8
  | 7, 43 => 0xc180557dc172e78ac11b76cfc11abc60c10c93d2c10c1b3bc102d8c7c0eb8503c0e7a473c0e46e0dc0c437dac0b58cbbc0ae4188c0ad9bb0c0aa5d7fc0a7fd53c0a07d9dc059238fc0324461c02871dec01666bdc00b3d4dc005c2cebfe5d187bfe3c775bfd97408bfc803eebfc7555abfb0bb14bfa11cd6bf8fc338bf851e63bf6a8947bf52f044bf1361a9beedd0cabedbb925becd8a39bebc8c4ebeaa6da0be8849f2be83199abe4929dbbe390894be159bfbbe14d2e9bdef28d6bddeb96ebdbb02bebda6ebc3bd959818bd90d5bfbd87a977bd842415bd715c0bbd197d31bcfe4169bcf9ed34bcf80b4bbcf7eb2fbcef0966bceb6150bcc7e982bc885194
  | 7, 44 => 0xc5c82ef5c5b84604c5a7cf69c5a6a101c5825014c57fd30dc57a0d21c572457ac5502ebcc54d108ec54be99dc5481b76c5477277c53e1ac2c53b428bc532c1fdc5317dd1c523618ec51c6308c51224fec504e21bc4e8f3d0c4e571b1c4dff657c4dff209c4cca2acc4abdb4bc4aa3351c4745bfcc45b15b3c4337fcdc405f0aac3f90186c3f04a81c3e22da4c3daa286c3d804b9c39e5d8fc386a741c3818eddc37831f2c368bb42c367f158c35a978dc35a0575c34d56f3c339f945c33155b1c318a1f9c2efb357c2eec356c2e7ba3dc2e577f9c2c79a78c2a74c09c2a56e5cc273322ec242ca78c22b236ac21e29adc203fcd6c1fd94bec1f89e37c18ac36b
  | 7, 45 => 0xca011952c9f3d846c9da8fe4c9c45eccc9b067fec9adb614c99664fac98e47ffc97dda6fc96fe6b4c928a34fc900893ec8e2cba9c8da031cc8c688e1c8c4803ec8bbac56c8bad4eec8a7b624c894367ec88bdcdec889fe93c85246a6c81b12f1c80802e0c806bf72c7ef4cbdc7eb9b5dc7e93d08c7dd2e0fc7cb8882c7bd0ca1c7aac422c7a0b93ec79e44c6c79c227bc76ab8eac75b7024c740ca57c72d5dfdc7293beec722d832c7147b79c708d5a6c6fa342cc6f1b55ac6d9a3e1c6d7a1b6c6b414d7c69f7bf1c69e7be3c68acfd0c677c7a3c6607e11c6303997c62abf24c62aab9ec62a8d91c60dec1ac5f87b2fc5d82793c5d1109ac5ce3492c5ca4838
  | 7, 46 => 0xce562f7dce4a3ee5ce43ae61ce4058d3ce38db95ce2cf911cdfd7f97cdfbffc3cdefb0f9cde6dbdccde6a237cdd100f8cdb8e0f1cd5d3db9cd3f927ecd32abd7cd2fe93fcd0866afccffafb3ccfecc85ccf8af74ccf52781cce560caccc5c1a9ccc52a17ccbfa409ccadb7e5cc67d89bcc5e9a47cc5b0663cc32a41fcc2a050dcc14a1accc0ce254cb9f0c58cb9af471cb957383cb7d8f0bcb7c3922cb7a0fdfcb76685acb737e99cb676701cb5be57acb5012d4cb3a78bdcb349801cb31dcaecafc3a61cad89cbccac188fccabe2c2bcaae28b9caa8f2f0ca9ac229ca8a6730ca7074eeca6ba880ca5895baca546425ca4db1a5ca11e51bca0d48bdca04774e
  | 7, 47 => 0xd3548b17d2fbb24bd2f274dfd2edcde6d2d954e0d2d79b92d2d4b27bd2b65212d2b09aded28da698d28173c2d271ba71d266c4afd257e8b9d23c8d64d23889ebd228ce82d20a21c3d2098388d205d566d1e96afbd1c9ed1dd1b3db49d1b1b30ed1b1315ad1adc1ced17fd6a4d16ef345d16ca0bed15b7c90d13543f8d11c0b79d10ba971d0eb3043d0dcc7b2d0bf30ead0b92cb0d0b2fbe9d0ae3b77d097bb12d087aa70d07fa50ed05844a8d008a737cff9f400cff2d151cfe0b2a3cfbf212fcfb93b24cfb6afd6cfb35410cf8adf10cf65523ecf2e0516cf2707bccf0ee494cef7f5b3cef74cf6cee52e48cedaf033cea6dbeece9708dece95b829ce8368ca
  | 7, 48 => 0xd7809995d774e66cd74112a8d73f0427d73c146ed72c78d1d72a81e3d70d9e6ad6e7a459d6de9e40d6dc649ed6b13ff8d698d3ddd6986c68d68cd170d6827ea1d67e6aedd67be305d6585fc6d64732f5d61a4d78d61a1439d6058c11d601042bd5f8cc3ed5e6e299d5e6dcbdd5d51448d5c86342d5c59650d5c3318cd5aa7164d57f7a4cd579ee5dd5443201d5220327d5025119d4eb7512d4e7262dd4d302bbd4a4b803d47d3279d46c415ed45fe470d45e380ed441c802d43a869fd429d2d6d41e742ed41890d1d40806fed3ff0dd7d3d3e2c2d3d218a7d3cbe778d3c51035d3b5450fd3afa457d3ab9947d39eec29d39ebd23d3915026d379eceed35f5289
  | 7, 49 => 0xdaf02c62dae88803dadbdb6bdad4760ddab9d88ddab95c9ddab41f72da9e200cda868036da803c01da753f05da61dd2cda3fafebda34e9b4da2a45bcd9e72c21d9e0ee8ed9bc78c9d9bc721ed9b59298d984ba31d982c8fbd97f9688d9757ed3d96efa81d96c09f3d96a2915d9645274d95ef62fd95bb36bd94e7381d92ea3f0d90dd3c8d9046a3fd8e17f45d8df48fdd8d69c0bd8d63aa6d8d29d52d8c624d8d8c3bfbfd8bdf00cd89dfb22d871e3f2d8647d04d857b85ad848ff2fd841a5abd83e9696d8192466d8114742d80abb2ad7fdd228d7fb9027d7fb8f7bd7dd9946d7c3a15ed7bd6d5dd7bcbfb8d7b0827bd7ab4eafd793416cd792af89d7899138
  | 7, 50 => 0xdf76cc13df604d6adf4a8428df3f1804df3c9479df38302cdf21d78fdf1c9f79df138139df0bc77bdef54073deeb28edde9a83c1de9849e3de7e9979de5a7b7cde49630fde3e5131de2df357ddfa236fddea6151ddde2f58ddcf2d61dda81b4cdd8fb99fdd6d3538dd34b1f9dd2b7fa1dd2587bbdd09945fdd06e3d7dcf66048dce8df5adce3cb68dccedae9dc9fdce0dc989f69dc90d925dc8e32f7dc851221dc66a5e3dc515254dc4b70dcdc24bed2dc240b61dc15be7adc0b8b92dc054a56dc006c61dbffb9c2dbfb4742dbbe3bcedba270bddb94eee6db8f26fcdb7824f2db5c5c89db580fabdb4e2beedb3dab48db27b5cbdb24685edaff36dfdaf3b57d
  | 7, 51 => 0xe446398ce443e72ee43bc7c0e4226552e415aa6de40862a6e3c858aae3bd928fe385f4c2e37f5dabe370b8f2e36ea3a8e364a704e34c9d2fe33164c0e31de3dee30df211e2f73a11e2deeb6ee2c0314fe2bced21e2a3a791e283c095e27ebb7ee27b5cc0e2785dd5e2780d30e27552aee2708452e2632ab7e214a0a9e20b1b97e1fd13fee1fbab7ae1f74cd8e1f35799e1e4d452e1e47322e1d9083ae1b9431ae19b174de1954b4fe17c6927e173acfee1712910e0f7b8efe0f74a87e0e68156e0d65099e0c772e2e0b33524e0addcd6e0a4b7dfe07f22d5e077ba9fe0500651e04d6edde03ef36ce02abc3be00cfdeddfe94487dfbfc015df91ecdedf80bb97
  | 7, 52 => 0xe864106fe85a7ff3e8542496e8336057e8227d93e818f2fae80761dfe805dd06e7deeac6e7dd47d2e7d1f441e7baf5ffe7b8a9d0e79570c8e7902385e78a0d87e783d88de7794eede77516cae75621b1e71705cde715d345e70aea85e70827ede7014f86e6fd914fe6ee2b01e6ed781be6e4ee01e6d3c175e6c4b3e1e6936f92e67d713fe66fa745e6692cf9e6653cdde66072a9e65867bae657861ae65704d6e6334511e626c786e6044e4be6036716e5f2c308e5f263e5e5e52102e5e4a7f9e5e3417ae5e1b3ece58b88eee58377c9e5728106e550f252e4e5e95ae4de2dade4b1429ce4b0db6ae4a9c7bfe4a63fcce4a60a4fe4966ad9e46f7636e46f4b18
  | 7, 53 => 0xecc388c2ecb45ffeec99ef6dec72facaec6e369fec663f4bec65e546ec59b270ec41d777ebdaeb21ebcd9563ebb11d6bebaed3bfeb9cb511eb897956eb7e1f2aeb72283ceb6d571aeb650627eb5bbcf8eb584f55eb406b8feb222eefeb1f2649eb10434ceb01c5aeeadc87a5eac49d33eac36ef1eaa49568ea8c07c4ea8b3a97ea762c75ea50b532ea23b2a9ea20e6d9e9ea32a0e9d791d3e9b46a8ee9a4ea40e9a376e3e99a6c8be9942c9ce985868ae962f768e95c5000e95a11e7e947f339e944e2bbe93d90ece935373ae92b2b22e915f6bce9060583e8eda6b4e8cf8ba4e8c88060e8c4691de8c0dc35e8bd6cf6e8b32ee1e885de1ce881f5cbe87a4e92
  | 7, 54 => 0xf0d31038f0c0f18af0ba83bff0b6b375f0b4a34cf0a4ef4bf0857a5ff07b02c5f06a7954f065101ef05e0487f05ab396f04f03a7f04df3e5f0296f4df0260227efe96f36efd46819efced98defcdf7b2efae6c75efaa507bef95be8def929b43ef8bcdfbef85ff8eef7db586ef7c4fd9ef57b8faef50c008ef34ff6def335fc1ef135c91ef0e6f19ef0dfaddeec3a4a3eebd3a1bee96a5c4ee903b48ee803053ee6d2563ee6231baee599796ee587cc0ee4a0ad4ee459ecdee3b7731ee36c9a5ee12c54dee040048ee0296c1edf34286edf00c4cede8a596edc3c90cedc156a0ed652011ed53c201ed1724e2ed105b43ecde4c59ecdb1823eccded26ecc60c94
  | 7, 55 => 0xf5e05daef5d47131f5c74da0f5b82fb1f5b4f1e4f5ad433df5ad2c0ef58eacb7f57d6a1af545a6acf542c7dcf4c930adf4b1d833f4a15167f48e01d5f480ef67f46969daf457a097f44cfbc2f43fd104f4375beef41c0488f41b6008f4181ebdf4081177f3b5ae29f3b4d4c2f38469adf37209e4f36c808cf3270447f31eba3ff311152cf311073af30b8800f2d2b8d4f2c0d88ef2afb1f4f2962ebaf280ddebf27ff80ff24c0174f2397debf22dfdf2f2076571f205c88bf1e257c1f1d06b38f1ce8c09f1ce1097f1bbfcddf198f40df16b1c2cf15a13e5f14482d0f1441228f1411580f1267429f121d3f0f1195156f115e1fcf0fc1004f0f73096f0ddb18a
  | 7, 56 => 0xfae284f3facfb439faa9c379fa99b34efa9611f1fa565979fa4e962dfa2afac7fa197e79fa180c1bf9fa9f5cf9f9ce6cf9f95b30f9f899fef9e44067f9d10f84f9cd2f8cf9c44b15f98630cef9611aa0f8de9fadf8dbc959f8b827e0f880c6d4f874971ff86bf52cf848f742f847a8b0f821a1bdf8037aa5f7f54a0af7ea51b1f7c52febf7c46fa3f7c43d1bf7c2eb0df7bd89f7f78e3e05f760f6a9f75b3d8ef75095bbf737e08af732ec91f73208c6f6f4ac3ff6f4507cf6f300c9f6d56233f6c76e10f6c05a35f6b5bc52f69af728f68f2ba7f68e4a3df68b82c0f670f085f66671a5f65e2a99f644db99f644b462f61649e1f60f6f16f5fce4d8f5e5e62c
  | 7, 57 => 0xff8b1f48ff86098aff640b3dff52eed6ff4da10aff4a5af6ff3d1588ff391afeff1f3eceff12a3a2fecc54adfea4321afe971ab2fe82066dfe813061fe7e7e7afe6faf54fe6c5cd0fe69f639fe554becfe24198cfddd6bbcfdaefc54fd99ff10fd93ab53fd6e64c1fd5c799efd5af625fd470fcefd2ce99afd139ba0fcd4c3e5fcbd4b15fcb72a1cfcb0afc1fcafb956fcaa14ddfca7398bfca50785fc8bca0cfc82180dfc7d91adfc7569ebfc57229afc457a4bfc3c9b70fc2e6ad5fc212756fbf469bdfbc7748afbc60337fbc1bc8dfbbcb1d0fba0aebcfb9a1774fb665942fb5f8379fb5c9385fb50f6a5fb3e6e67fb31eed1fb2d2338fb2abd33fb155584
  | 7, 58 => 0xffff0634ffdc8cf9ffdba5c4ffda8dd9ffb86463ffb78fae
  | 8, 0 => 0x106602d20f88aeee0f1faec60ed133ec0eb2ba8a0e532e160de1f81f0db6ae630db3a33c0d359d660d31a8270d2c2e290cf6d6570cd4669f0cd29d6b0c9500f20c5bdf350c11c00d0c041eab0bf185b20b8d2fd30b8bbf6b0b5d6d290b203b970af1fed60a5133e109d69a7109c8d28f0970372308cb2a3508719fb80820a78307f0d02407a389060790ca2a07852a5a076d9aca0769545207540f0806d33f740626d89105a02dba052b8f9904be9b5d046cf47e0402104d03e572760346c6ec0327c54502f5fddb02ded44202c7e1c602b75e6a022dc36b0211e874020fff7e01dd076b01c0cf2f019bcd0d01737d880122554d011dc73700f26ece00339b29
  | 8, 1 => 0x1d43fbd41d42c60e1d3ebfa81d22f2e51cc1ea541c7f660e1c4478291c3bd1d81b9b06e31ad3e37a1a6beff41a3039c41a28899f19b15e6819959b0d1983ef5b19728323196926bf194eea6e1917953718ed5c0818bc18ae18b98c20189246be186b8f5c1867ad1418097fbf1803566017c02815179ba568178028051742223f174164871703b38d16c885cc169f5cd9167ebc1d164e93da161ad83314c25be7147be17a14755aa7147387c814445611141f8fdd13b478a213a260fd133606d9131d3b5412d88d1712b53745126ac74e122bc8a9117fcfcb116ebe311106cdc71101c9f510eee49c10dfc44d10af5719109989db108cbea2108a8de8108a262d
  | 8, 2 => 0x313507a630b17a1b30a9414830797d6f2f1583e82ee5f83b2eb1aa0b2ea7d59d2db401b12d6782ad2cc710002c8995d12b7a0cc62b5379482b384c952aa9504829e93d17293de1852900b4f7280d857f27d93e0027a4a97827928aca26dddbc7268e2ccc261b7d8625e008592563fe192547379b25029ba3250036df24f1d90e24c4815c24ba3ed624923197248349f2244d7067240356ad23bebf212385f93e22e094e222b3913a2238b79e2232fccd21f40ce021d460ea21b4474221a9023c214b27412136416c212e127120bd10b4204508b5200848ee1feb40ca1f505e561f28e87e1ed403561eb9c8591eaec2be1e21c84f1dbf2e791da3c2791da0f8bb
  | 8, 3 => 0x43a4cbbe438a0115436cd639436b49e5435ab78b42ed440f41a8351a417604ab414c6349411da5b740fd5c8940f62fdf40b9cff8409e34a440826b974027bccd3ff1a89f3fd89f2f3f643da43f521ef63f1911403eca17bc3eb72f933e22f7d83d9f9c853d9cd9ed3d88f5423d7b1e3a3d41059b3d0bb5b13d084ce73c79d3023c5cd0913c05e1c63bcc4b8e3b9517d93b76d13c3b458d6a3a4a87f93a1aa6c239c95bf039559c2f37a8b67b376a4f69375c328c36fa74a836aa1577368f6cac3661bf2536209e1535e8537e35982e9535895b04352b3a5934bca48e33e83ed833dbc03533c0c90033ac494933833edf33549545327c9e7a31c32ec3315f0dca
  | 8, 4 => 0x538ed0be532b31af532569085310cae852d41b9452c6dafb526f455b52652dd552377d0751a2f1b55164663951529dc45123e0195111b38450c1bb7d509f8ca35062e4424fed6a864fdd6dec4fc5f4ae4f85907a4f4e6d214f1c75a54f01e97c4ed214934ed13bb34e793bc74e2e245a4def43ed4d2f3c8a4d2e4be94cfebf194c50a0f34be20cd84bba97004b8b4c2a4b43cfa04b36c4a04a93910d4a258bc549c137dd497b09134937a4af490e14d748be36e9487c5601482cc71147f7376147e5621747aec13b479295b946f3f1d646d9577146cd9c5045d1eda1452de031452bb7f644ea4890449d41de443935d2443331984411bffa43cfd02243cc4196
  | 8, 5 => 0x63d8096f63ce023663a0070f63716914630363cc628874016285b169621b7fc5620d6f8d61b0ce8d619f6a45616775856162aa7e61318505611f665760f5b64260bf4dc96091d258608a602b604bbc7e60364b42602e64e66013f4555ff63ef25fecffb25fc170aa5f6ce3e65f037e3e5eec2d245ebd6c475e471a635d12d4cb5c6c86d75c5597f65c0fa18f5bf8a09c5bf5441b5bcd8fcd5b919bb95b8a9b545b7badac5ac80da45a9a33625a910ab5595bb8d459428c4e58871ddb57c8fa5856cdce4e56a65876567ab1f456713ef9564fc878563d6c9d563a3637562852a0560409b255fdc57d55b00d5b555e780a552f3dc75516b86d53fc1e2653e9ff78
  | 8, 6 => 0x76374ac775b7bbb075a33707759045d8752fd481751d0c7d74e1c74f749f06a7745985b3742c1b0373f742fa73be14ec739f2b3973793d24735a86ea72f58c2c72c2fd627244f78c71e3fb2171801e4470e422b0700149d46fef2b266f653f376f36b6b86e3ca8b56e13b8366d42739e6d16df326ce0bd3b6cd46e566c96dad26c8cdfa26c322cc86bf88c416bf5ec266bf2d3266bee9c076be3cd786be2999a6b3d020a6aeac5db6ad542766a866f276a314b0769904ec969415288690b81846843961067e36ec267d73bec67af13ba6716b473668b0c22664b1a336640f86d6608c41364ede01564bb1a68644d1520643af6726430b85d63ff7f4763e020e4
  | 8, 7 => 0x8969c355895dd9a188c3fb8588a3b6dc8899f1fd881c49d687ec3b4887abe5728726336286bb27768646d6de85db428985b3ccb185a3bc0f857f377784df166e84d2c17584135e9584013fe783c2ed8d836cb1a683490ab08319913682fc9636824ebd7681a2fbbd813745fe8130b34b8128f3f38124f5e7810644fc80b185228077f719804dee4d80067e947ff4ae5b7fbb0c1d7f82a65d7f2d59fd7f1e4fa97ed5e67c7e2a903d7dd7bdf57dc3c7c37db0481d7b7c8fb07b5a16757b592f407b4367897af98ef17ac297f57a076bf279ff8fe979fc07f67985c09778ba6f2e7834b398773a3b4c76e1ad9c76cf8eee76b73a477663a7c676518918764d3db5
  | 8, 8 => 0x99661cd8993e76f1991cda3d9914f27f98a7fe43989ed4679839f57d97b3be83979476b897941ecf9790a9e0977f3c56977c745d97181da996f519d996608734964fc4fc9629213695f9626495cb9afe95b97c50958aec45956af0e4955b050b94dbd1b49492ddb294213f909406f9df93a06ffc93080b4c9301e1e192e1305c92c42ceb92bd460991ffdd0791aceac4917f8e9791505196913e368f911bcb619097011990943691903af60b8fd39d578f6f46a38f66a91b8f0252678e5c135a8e349d828dbf9f568d452c7b8cb80d3c8ca877188c5ba5cf8c53b6888c0b847c8b9a7c8c8b3625d88b02f4388ac1d3288a713de38a3f96dd89d6b79189941c66
  | 8, 9 => 0xab2b8525aa7319c3aa70fe3daa6b1466aa51426ea99d0106a9536d8da8fdcabba888922ba7e56db2a7787976a6ea9da8a6304a8da5ef21d7a5dd0329a5c5513da5bb71b5a5938a8ba54e664ba4c9dd97a4c92733a451de4ea42a80b8a3bebdf8a3ac4ce7a304b735a2729855a26835d3a203df1fa1ea2ffda1d0719da185d949a184c90da0bdc985a0643912a05927dda04f7c219facb8849f574e1a9e60f45a9e34edaf9df24a1a9deb9d439de491ff9ddb52d89dd97e959d3b975e9cf9c3bc9cee05e09ce2885c9c6b500d9c4dfd449c26fc249c0a3ca09bed4a379bca85189b87d20b9b237b579b0e75849b0132a19a02cdee99d4553f99cced099982f7c7
  | 8, 10 => 0xbff74d00bfb0bb14bfa320febf942fc8bf75efa6bebd2cbbbe3ac516be2c3e52bd95ab3dbcc844cbbc64b401bbe6ae2bbb5f66ffbb553d6fbb32f41dba7a062eba322c81ba11faf3b9fd1a70b9fc0058b9a45e1db981579cb96d0978b96ac126b940c30cb93140c9b8db3bf4b8b93da7b800f691b7794bf6b6c414e4b6b375dab5f481dbb5e0fc76b535655eb4552c9db3ef6d88b3c7f7b0b399a266b25ec8e9b1f1f8aeb19e29acb158ad0fb14a7c74b0316723afe37ca7afabcd08af99e6ccaf8e44b8af359018af1d0a4eaf0a244eae9fb3e9ae6ff2a8ae5dd3faad8c8e58ad1f9a1cad066350acd99b96acab5189ac94bceeaba98afbab858806ab75d046
  | 8, 11 => 0xd175aa0ed118e234d111535ad0ab1f49d09be3c2d0926277cff609b7cfe49c9ccee4c42bcedaf033ceca0d03ce26f5aace16f6e3ce0e84ffcdef810bcde6a237cddc3d11cd79adfbcd52d7cdcccd458fcca5cfb7cb78c448cb694c08cb41d630cacb121ccaae28b9ca965058ca94fea2ca93785dca8c625dca32ce43ca261786ca146f43c9ad816cc972257ac9123a57c90dcec6c8f91191c8bac5fac88323f1c87c4895c840604cc7fd48dcc7abb727c6dc9e7ac66c1ee5c629c73fc5ca4838c58557c3c5547d17c54d108ec52d073fc4cca2acc3753fb4c33bcbb0c3101f35c169a7a0c1522335c11b76cfc0edcc81c0d361dbc0cf08e9c088584ac02126d4
  | 8, 12 => 0xe3a3bb46e3412cc1e337d007e2a072a0e286305de27df1c3e183f5d5e149ac2be07b3ab3e042b81de010dfbadffd34dddf5c7d15df1b03fddf0b1436deae0fc1de7c5035dd44ebefdd3b2710dccedae9dc851221dc5b1b28dbff73e2dbe0235adb747efcdb5c5c89db27b5cbdae1e332dadd5957dabcacbbdab6ff36da70651bda5e734eda3ecbd9da067d68d9f67adfd99ad6ebd992242bd982c8fbd963f390d916e5cfd7fdd228d7c3a15ed7c1c93cd749a837d6d37c15d69e5019d676da41d6494dafd5f72ec6d5be2d13d58f793dd544585fd4c65289d4034cd6d3f99519d3f12e28d358ca24d304bc80d2c7c583d2b37aa2d277431ed23eabb7d20f18d0
  | 8, 13 => 0xf28c5bebf2084b3af1dccc71f1af9c79f13196a3f10c8520f08e7f4af0715766f071128bf05ab396f029aa86ef2e9b0fee9a4055ee3f6fdfee18b783edacebaceda087bded71f1d3ed6973f8ed03ec8becf3ebfdece124ddeccf062fec85e6b5ec663512ec4ae460ec01c0ebebf3dd49ebeba476ebc575f6eb8687baeb7d2b56eb6b0ca8eb5881baeb406b8feb1c83beeacf38b1eace13c6ea5d0618ea36d74aea2c2158ea0c25f7e9f6ba3be9b88a37e9877a69e95ac8b5e8c274a3e8a9e5dbe892c0b4e7baf5ffe78c552be75e7b1ce7311744e72b167be6c3db03e6a45857e6918e0be6527f1ce620c3aae5856fa9e5685c65e5563db7e50d18f3e4d4507e
  | 8, 14 => 0xff89d50dff652815ff257e59ff123350fee73185fee14d72feceb7ccfebb539efe5a0e72fdf4a2a0fddc089cfd1304b1fcd4c3e5fbd97b37fbcfa734fb3c38d9fabb6945faa3a2ccf9dd0963f98cef47f8efc2edf8ec2452f8037aa5f7af6be0f779aaaaf75ba0adf6b22f67f6b00b97f6a010b9f63e7977f5b49804f542c7dcf4ed8e48f4da989ff46969daf43dcd05f3f2f90df3c7c4c5f36e4cfcf2937f2d
  | 9, 0 => 0xf9554771f92dd199eab44034c43bc065c0a94172ba47a138b749d50aa0e187959437159c8ff96af68302b3d669904ec962a89ff75d017f514e31041e44efaef6448b58423ef2c930196926bf1957081117a485a0167ebc1d154a7685
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x4ea302081c8049d15504401009924ca2820a010018830406303eca100b212804000001640081000c022a2618000095421003000002a260246001e460410390080000000000020000023041207648348a082804002544c400c00000018a82101800000000a107000008418240c4c62514205003aa2622840a006544c421004008e2b2408988011c1041632100800c418a8018200188305043038a8988a1028009513108401000988c102052001301a450814008e1020b0988010913114205000004a0a2601808000034041205
  | 1 => 0x232a41826060032114104c0800000006008280000315002040032a842006000000100028812128c08207201205181040640200000820144065536504401008004082c26180215181040e402000000000c20c556110d4010080026228409800010913108300eca088001c8040062514204c0000000000000300000000000058e0820301c8048506914105009928c0820320100188305053036e9328a0828040032002048c08002620009180000814244c3000022a261026000000000028419ba42a2820a010001a13012300
  | 2 => 0x1900a00c60400620c1048c0c3c8c082052010010913012300000000001c20b094604101900800a08988418000148454c130340a30208148040032100048c08008002c26180000004000e2048e9928a0828051c1040a039008006aa28409800001a3201230200000000000100000000304418000000001082f5584435004020010226014600dc2645540100800262808498000119131003004ea302080c804004244c028c0000002080310180109450813002ca088001c8040052100314c113ac2a2820a010181a45041402
  | 3 => 0x2a9928220080400104c8048c0a080d0aa8020170485450414020000086a00408001300a048c00b28220005201000005110d20300302261026000045509130c02128c082052010001a45081300001b28a102600dc255141050090a8c0820520100000000061050009884200601d542514105008000102c26180001192044c3008e082030148040000000038418008ca9226180704c945041402000980b102600000000020041c0000290629020004c2041230000102260246000046041038c08008c082051810001a520c1303
  | 4 => 0xc20e950691410500bb24202c42a010010913100300002120b0986000013002028c0000001828210180015320123024ca302081c8049d46041029008008aa2840980001182040e300000000000000e994501610500800c4182849818004c4000a300ca992822008040032006048c08008c1020318000000000411050032a26102600004244c008c000000200091024704105885402ec21a42a00805d9410164150080026028051800004c4500230000098a020a6000046081028c03b282200052010000032500204
  | 5 => 0xb102400000010d01880c000018284901800000000e104000000b21a4060042514104c080000200071000009915012302001328a00c6040000100028800000012a8010000000520c12030020a8a0826040065504400c08004c88205181000000180a203001b24a8826040000081048801328c08205201754c94504140240a302081c80400001002008119242a2820a014748545041402000140b0986001e265141050080064a2840980001592044c3004ca302080c804000010403880c0026004091800004c5010d300
  | 6 => 0x302820146040040016434c08000d22820981001804340a302000000000420e000000a048800002aa1a801810011825441302003008a992604000000010441c000000080082000000000a104000000010a20c0021484400c08000112803181000180180a302000040301c6040000000000004000028226100000000180a202002128000c604000540e048c080000014091018005541100302000000a824400000004c048800000d0aa801810001501812302000008a1024000026504028c080000228209010001925012302
  | 7 => 0x1828a0826040000014018808000001409101000c545041302000300301c6040000081400810008482803181001180080e3020000000000006000280e048c080000190091010001521412302003008281c6040000149130800000018203101800000080e20000034208246040041100038c08008000c091810000000012104003008299260400000c8018808008a02c20981000004000e202000008001440400104d5214c080000280849000000013108200000006481440000000060388080042a2820981000004344c200
  | 8 => 0x56041424c08000000405100000850180e302000000a8144060021500048c0800429920318100000038122020020a8201c6040000015048808000010226100000180181230200034208146040040006028c0800000980510000000505082000032820824604000000000841000c2a12031810004102812302001aa8a08260400000000000080000098801000000000104103002284a0826040010406038c08008c082031810011905841302000000000a20a0025514104c080020992031810000013002200
  | 9 => 0x828481c6040060509104c08000000c0910180041204063020000040a124000060504038c0800001822610000000425082000032a4220060400000d5400810000101c0918100141325043020010a800146040026514104c08000002c84901001192040e30200000842004000041016414c08002ca0007181000004240e203001020301c6040000816214c08002080c09181001804240e302000322a024604000000e028800002ca2801181000412140e302000006aa08406000001621480800c020a429810000603812302
  | 10 => 0xb098400000008521080c00c021a429810011921412302001920b0826040036514104c08000018205101800190590d3020000064004404000011431480c00c2992031810004103812302000000301c406000005404880c0020992091810000045085203000040501c6040000014028800000021226100001094000a302000008a004400000000e04880000c0908091810001a2550430200000209904040000109400800008aa90609818001502812302000000018a2080043500018c080000182091018000032412200
  | 11 => 0x808984000036504400c08004282c2098100081038123020000086a0a4060000145320808002090a09181000004500a202001928a0826040026455400c08000000000005001894140a3020030886a006040061514104c080000004091000008503812302002300100c604000180a048c08004c82c20981001804140630200192428246040000100434810000009840900000814504130200000a021a4000045514104c080080014091810019441402302001328a0046000000085320808000022a031018001a1040e302
  | 12 => 0x29aa0212604006510d008c08000019282101800004240620000302a2212604000000202880800ca00c05181000c901812302000000501c406000008541080c0020a12031810010d4000a30200102208146040036485048c0800c021a03181001090180e302002324080c604000010901880c000021205100001581050d30200000070244060010515324c08000d282421810000035481200001020b082604000000043440c000002c60901800002040a20000102208246040040094018c0800c2a1284181001000180e302
  | 13 => 0x6420040400000810388000086a28409800000015012202002000501c604004240e048c08008c92a209810008101812302000320b20a6040065109008c0800a4a808298100055315003020012a4a0826040021406048c08002080c0518100000058c82020010a42024604004000e048c08008c00405181001804140a302002000b10a604000008101880000c02120318100181324413020021a8a0826040001816104c08000c82c84981000000000e101000000000001200000410388080000082051010009801812302
  | 14 => 0x4aa004080060485104c08000020a031018000021012203001b24080c604000000041440c0020a12841810018121484302001322081c6040046141214c08000a19203181000c9450023020021a42a006040042548304c0c0020a120518100000305052030000001024404000000001441800c4a0205181000004240a20300102030146040042416104c08002a20009181000004200e200001b04a882604000010000881000a021a8298100000400122000002a648246040010485028c080020a12091810011932406302
  | 15 => 0x86a004000042508018c08000d10a07181000c905885302001b2408246040042016424c08008480c05181001044000a302003280100c6040000016204808008c1aa20981000003244c2000000086814406000010503880c004280407181000020180a302000008018a4080032485008c08004280c051810010901812302000008a8984000030514204c000040814091810011921402302000040302460400464c9048c080042a28011810005940006302000008481c4000060109028c08000019201100000000080e202
  | 16 => 0x8a9024000042402038c08004c88209181000004200220000082a210260400414c9410c0800001928010000085008063020010a420046040046494018c08000001407100001090281230200000848244000032504400c08008c10a80181000410280e302000008a9824060025002018c0800002000910100002028123020010a050246040016500028c08006480403181000004144c2000021a84a006040036485008c08002082c429810000000006103000000000a20e0061481018c080082a08051810005940012302
  | 17 => 0x1928000c6040021548304c0c000020842101800004140a20300232648046040036485400c080082a90609818000040006200001320b21a60400000c140081000c622a4298100000424022000010a0102460400254c9410c08002a90a80181000060280e302003008490a6040026504038c0800a4a8086981000854000e302000322a0146040032485400c08000002c8210180000204022000000c0b10a6040021016214c080064804091810011545085302003008a90a60400450d4204c00002a992801810011921500302
  | 18 => 0x826490a6040062505410c08000001009100001090080a302000828a90a6040000000018404008a02c40980000001500a2020030aa41826060046485210c08008c90a0718100145520c13030010a0101460400001404148000000102649000005542500302001928002460400000000184200000092261000005950109302003288690a6040042500038c08004c88203181000001041220200000208984000021500018c0800001a842901800c905006302001320b18a6040042402018c08004a200031810001a21412302
  | 19 => 0x420000000c504880c000021a0910100000000c1103000004280c404000009404880c000000084881800003040620200000a0908404000000032440c0000000050818000010505202000000001420400000000484000000000050800000021484202000008a8824040000041018808000000040880000000280e20200000a2a10404000000003840c00000040310100000324062020023264a006040020441038c0800a2a8084981000000200e20000000030244040025416104c0800000a8051018018943500302
  | 20 => 0x4282440400001094148080000280869010000015500202000000010a2060000081048808000002c20901000003140a2030000086814404000000021040c000010a0710100000454842020000084a004040000085008808000022807100000000000e1000000000024206000009401880c0000000848800000041402202000000021020000000d5410808000020a429010000041504202000004a88240400000004004000000000070810000041100202000008682440600000d52148080000282821010000045002202
  | 21 => 0x6082440400000001304000000192091010000032485202000008a9024040000085028808000029262901000003150020200000848244040000105400808000022a6090100000414122020000040814404000008143080000000006288180000000061000000082a0840600000d5104808000021a8010100000454c52020000084804404000009410480800002120710100000000c8102000008081c400000011421480800001822090100000104c5202000008000c40400000412148080000202051010000032500202
  | 22 => 0x86a0a40400001011048080000280849010000045006202000006090a406000010942080c00002020710100000404c9202000004aa08404000010942080800001926410000000525052020000060814404000000043440000001920110100000505092020000086a1840000000c1214808000020a0310100000210122020000000192200000010403880800001280910100000424122030000084814404000010d008808000020a051010000045485202000004220040400000414248080000192071000000021500202
  | 23 => 0xb21a4040000149434808000028a609018000021002202000000010220a000008503880c000020a071010000050105202000008400c40600000000084080000102031010000053509202000000009220000000c50088080000000648828000000085105000008a014400000010901880800001a8051000000021508202000004290240400001412148080000082649010000000041100000008201440400000550388000000218051000000040485202000004a00c4040000081104808000018a03101000002040e202
  | 24 => 0x8a99240400000c904880c000010a091018000030481200000008681440000000c91048080000000608800000041412203000008680c40400000163148080000000090810000042006202000006480c406000008501880c000000003081000000008d100000008490240400000c80488000000102869000000051481202000004a01c40000000d5204808000008286901000003140a202000008a00c406000014132080000000828410100000424c1202000000b18240400000164148080000202031010000031412202
  | 25 => 0x6280c406000010d008800000020a4090100000424c52020000064200400000010d424808000020a64901000004048120000000a21024040000144424808000018a40901000003040e20000000a4982404000010d204808000018a4290100000515092020000060824400000010d21480800002122090100000350812000000064004400000009404880000001a809100000004340e20000000608144000000109214808000021a09100000000000a1050000000202200000011402880c000010a20901000002140a203
  | 26 => 0x19020000000004304000000000648810000000108103000000020a20400000003044080000000840810000000084102000000010220400000004104080000000628810000000101102000000021a20400000002144080000000800810000000041102000000021220400000004144000000202051000000032504202
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0xe0240d018030300b0180a014040240902007018050100100c0200400
  | 5, 0 => 0xa8290a027098250902300022020210801f0781d0701406c1406819060170581505013048110400f
  | 5, 1 => 0xec3a0e4310e037070360502b0b40f0d4340cc3202414000140c42e0b00f0c02f0b8000882d0b02b
  | 5, 2 => 0x1344b1304b0b00812831124480a83e0c418068471181403c1c1144405043108411003f0f83d03c3c
  | 5, 3 => 0x1640f160570001c03c561540f1502514c52144500c41c03c14050310704f0002c03c0f0602213831
  | 5, 4 => 0x68091786b1786a1a4621a067198651905118c0f0b818188611802c17c0f178081743c0bc5c16c5a
  | 5, 5 => 0x1dc1f1d83d020651d40903c081107419473150141cc721c40f1c0611bc1403c0f0503f1b8181b46c
  | 5, 6 => 0x3c001f8091d03112c120f0150ac310cc3b1f43f0ec3303c491801803c7c03c7b0707a058790c478
  | 5, 7 => 0x2308b18c14228182243d10c8821c861a80f2148420c1411c5508882204650482e20017050431fc31
  | 5, 8 => 0x254082500824c8c0e8920c4480f891240820bc310582c23c8e144140f81416c31148180d88d19c08
  | 5, 9 => 0x1386f0f4360f072268610006026474140312600f0606003c320b4180449717c180703b0bc2b2580f
  | 5, 10 => 0x180720f49f14865024350ec35278310c00f03c1c194091e49d270741c0001781e0c4141000026c94
  | 5, 11 => 0x188091043d29049208180401806c00024a3020541883a03c822881c208312841c1f44c1d01228031
  | 5, 12 => 0xcc2c2a4001847b2405e29443050a80c49f020860f44d29c310c40005094024a62043f17431110a5
  | 5, 13 => 0x2b4ac2ac85250092a8522909d0d06b
  | 6, 0 => 0x543d0b4c430cc23043d300bf2f8bd114bc2ecba2e4b81c0b72d8b52d0b3194b22c4662c02d2bcae
  | 6, 1 => 0x3602d35cd6354d434c99348d1340cf33822334cc0f4cb328660b45b324371d0c831c6131810314b5
  | 6, 2 => 0x3ce7088e6394e41383338ce2114e1380df2c88c0b0de354933746a354d6114dc36cda2d0742d0d9
  | 6, 3 => 0x3e4f83dcb43d8f53d09f3cc650005b3c8f13c0ef3b8ed3b00f3ac1a0b4ea350c32ec893a4b43a062
  | 6, 4 => 0x424db4206234d0718506414b44102d3242c355034082d319012a9003fcfe3f4fc24cfb134fa3842d
  | 6, 5 => 0x1e11042861390b436ce30b0b43190f438c616cc30502d2883a1990d4302d070931c10b0b50a3a08c
  | 6, 6 => 0x4686a178822d4664651845cc316c2d0011613893414ec3d422330c3359154508244d1236911138c8
  | 6, 7 => 0x490892e865428153cd232082c4880f2d05b0546116d21480610882247d1e3f11d3fd1c39c6546cf1
  | 6, 8 => 0x1ecb54acd64a9292d10539c654092849cd02d926198d50b42c0cc2d338330b4db4943d0886603d1b
  | 6, 9 => 0x4153827c0f195370b5364d534054b44ccb63f5324c4d503c663f5304bc624b8da30cc74b4144b0b4
  | 6, 10 => 0x508140e9320b41450540460a20dc2c4fcc84f93d30c2d198604f0f72e4db0013b050624e9391e045
  | 6, 11 => 0x1384e5394d52c8c5314b0414a16c9f1a9493c437521433503c51cba0ccc35181c0003a4c94551143
  | 6, 12 => 0x1895b569593ed3d17958355572c0d54ed56554db551532d02d529522d10031151359385404f0014f
  | 6, 13 => 0x598fd4e82d360b830c65595285902d355630016219494371403b16150d603595f3855e574220f15c
  | 6, 14 => 0x231703006103d6f46cf10b56e504be5b42c5b02d51c6a5ac702d56a5a493199152fc625a04e42967
  | 6, 15 => 0x415e0b44e5dd762d0935d55230cf25d0f6400b030cb23c5732d0d645410444ca1a8c33dd7208971
  | 6, 16 => 0x1957d30c3c36c2d3d57c194c75506116c2d46d7b0b17a26462251154ec2d5e422114f730c745e02d
  | 6, 17 => 0x6103a58437251211998333cd60cc4f424f6608d66058030d1c30c0f03cef5dcc83c0ec5fd7e1388c
  | 6, 18 => 0x414b05089410c80618b0884e629890b10c24c61621870b0c82e44f39586088145349f5a5853dc9f
  | 6, 19 => 0x64d92231912d1094c8fb4c83d185532f19063c3c150ee638930b4932c8b22e4f7634185398c52cbc
  | 6, 20 => 0x6609f1506665cd50cd0018414658d42c9950b4221895e6502d198ea4141541cd52d11b1a94b0b584
  | 6, 21 => 0x685a067d9e674c35fd440ccc33285b2659c2e8ec2d0000f5204c8bc1899b669991cc4d27cc30b4c3
  | 6, 22 => 0x54cd6620d530d02138cd5742d5dd53089294bda30b527324b6409413b15e1a89f225170506a6882c
  | 6, 23 => 0x6ac2d071aa445a9689a8445a73dcf10b0d503c6a428d60b0784e4ea699a54bcce690d43551118905
  | 6, 24 => 0x6c42d4d40f6c0542ccc3539af0cc2c6b9595c04d24c2d0f0d05fcc34b4b4415ad0b500194b56b128
  | 6, 25 => 0x6d0705e4083382c054140b40f30c371c0d304123615202b866524c45d4936cc65584fc634611a9b2
  | 6, 26 => 0x424b26f111358dd6ecc32ed0e31dba318e11157d6e5b86dc2d0542d0b4e527d04355b62d5b50b5a1
  | 6, 27 => 0x709840b5c1050c30b0660ecc33c9c06fd005b8543d50a178935c82d6f862199a1051bd2b8d60414f
  | 6, 28 => 0x7346157dcc199cb359ca2247040102724be720c319866329c7718d371410355c4355680b5c316cf1
  | 6, 29 => 0x32060428b4425850b4b443cc34f461740df73dc44893b0b010374626f9ce47cc3364d80609947494
  | 6, 30 => 0x3306a4e0de319d5088d63d4ef7504d4150f2e1d3564180b44d2d1d23198b188704f437231d10cc66
  | 6, 31 => 0x4102d30cb53dd321e02d415d6320930004e0b50a089670885e318fb1881a0b4be3dcdd38541388f8
  | 6, 32 => 0x5c46100197340d60f180329da0cdd90b4b45ecb66690c5c4b0760f4710662e5d7475530b51b568b4
  | 6, 33 => 0xcc4e1a8ec35415040664bd2f13866788b46c105785e077cd5359de16cec44ddd770e23dddb408f7
  | 6, 34 => 0xccfb79c62194f13cde6360f8330f630c143edb251033089e5791e334cb536cf013445319a908861
  | 6, 35 => 0x5dd380b4e754c3d1389f2fde950c2c0b5e116d325349f0684e41833139090ccb37a0c3454101442d
  | 6, 36 => 0x7c42d5091f7c0a254d0e6bc107bdee7b53d7b0ca114897adea30c626680f4e1b6384ec134cc0202c
  | 6, 37 => 0x65df42e98d2ecc930d074604e3c4fd2d1055a4db7ccbe4555f230007c8334d49f194dd6f8d30b52f
  | 6, 38 => 0x30cb42c02d1ec2e3500f5c42c7e56862cd50e909230627e1f70b0b448c1c2c9f64bcd6310b5711f5
  | 6, 39 => 0x3213d18572461fb264e130c2d394105d51b355fa6b82d0890e2d1c730cb42d06a0550a1ec3d3942d
  | 6, 40 => 0x758b47f96f7f41c5b83330cd4185a303d842d1fc6103a318d530d2f358544e93d2c8627d1d33758e
  | 6, 41 => 0x68f1420fd27e03809bb8046a69c4e3d2002e4ce198d442815358db7fc9f30d5a375eb415721855f
  | 6, 42 => 0x3d4d5842c16c10088c30b553550f24782d35608184b030c4e766078195f2c109536053a604194c3
  | 6, 43 => 0x50cf828c7000b6054b403d0a1a9600ddc45a0d578a092d04f3f4600fd095dcbf359020404508889
  | 6, 44 => 0x624544160f6a9110410b0b4b43c4b430c000ce0e8352f8318b5643a3f5e53544d82c931386a30d0e
  | 6, 45 => 0xb45b51cc325065598ee84cd6001105a4668483d1891530cdd3744e0f4b419a11200c33de10394ce
  | 6, 46 => 0x310620b5c42d07024cfe0b08c2d9977104e415881897741d52856141a95303d4126444358d50005e
  | 6, 47 => 0x2e8101c04e7751b3502c36c6279cb5429f327c2c599c4860f785c610f51b0ea16315f77c569444e7
  | 6, 48 => 0x30cb447d4e2261c3dcbf2ca1b354b0379175b57544515678c78694450c652d0ae28a193a0d52b9e3
  | 6, 49 => 0xed5780c3c6bcc93cdfa1a8ed3946a38400534db3b8332d09f504e93900f87a1d4f5051982d2e43d
  | 6, 50 => 0x185064b4627fdad230d50003a1aa232d12f4a2228862027e1f385466f8892d1be0dc1069d530b50a
  | 6, 51 => 0x2d0b18a4d57fa28354fc198e731d0a4d6272d02d30d0b31cf78982c2ca253dc6636cc38921934033
  | 6, 52 => 0x30c2d65d2e27c224bc105f86a8b114139ce1391b448db8ad68195a003d2035a2a0b40f5855943c00
  | 6, 53 => 0x1993d27c2255cdd30cf70b02c0551e3fd3830e2d1991b400dd75db70b42d1382c421534117530dae
  | 6, 54 => 0xb40f341114a0c62d18b810a28c4d53745b8c12516cec0b515710748bc330b493400d50722e1d062
  | 6, 55 => 0x53535726110f2368d493428ea461c78b8fb2652e041c58d0d58cc6a27e000b06119a3230da12302d
  | 6, 56 => 0x50db2f0610fc2d1a8c98e23728865264932c1431c0930404d4e932115054dcec31cc3811322d82d
  | 6, 57 => 0x445778e8118609369ce56ccc33548c414f143cda3503742d05000f730d440ccc347c2d31e3919815
  | 6, 58 => 0x5d42d13854551614142d08a3d0b08c36d022095e0406262d690b63c13e3b454d6184820b60c138e0
  | 6, 59 => 0x138220f4ca0b0d558532581802d02d194e5185a51852f134ec9023f6141c8f84f355580404556882
  | 6, 60 => 0xcc930b5a465c6690cc385cdd041680b4f746d0a13cb490815904b83396503d640715e0b11585465
  | 6, 61 => 0x7905e0b1e01aa4427d9a4552f1ec106a5c75cd2f0b4d588cc3840623002d3dc621a8d40e86a3856c
  | 6, 62 => 0x3e2c30c100cd84454a53b0002d0c63ecc30ed7527cf8088623d9e72d4f7180fb914be03ce1000be
  | 6, 63 => 0x921b603e13051a3198d4199683b415780b0054c3356475f8b60ccba91984610b5178f50f0c3348b3
  | 6, 64 => 0xb4ff230a2088bc4bc2d8bc654f42d050d57c0c3898cc2d0702d8ca0b4545de492d02d13911289c3
  | 6, 65 => 0x3554377c656fc33930b90e8b56698c31a3319a040693d47d0492ce53864a0b4c78c42d374c84880f
  | 6, 66 => 0x4c8b055cdb350ae93c661784d318db051f87dc6a6842d6464e2ba4d068b2185530b5847d5eb450dd
  | 6, 67 => 0x474f45395f374700b4c8454141840f52c5e9493b2ed4a944d5688f74449f186501959a6b8332fc22
  | 6, 68 => 0x414372513d9542d3586136c606f8653b15f950b40b4940b4c31a86232895480625a44e46c9419a53
  | 6, 69 => 0x970ec96d051ec6288c100f4b4425529690238465966588d20124e574a569801bf49cc30cc8c42656
  | 6, 70 => 0x1525e1ed3d615090b4bf6b9102c176265a1445ac5191a9742d088222d51f35630944ae3d5a6359a5
  | 6, 71 => 0x5520c00062444e15d4b4354fd16d497ccc3491613555f9803d7cdb1828e94161d0cdeb30e5f088c6
  | 6, 72 => 0x918c30b665070b91880f08a6498cd524c2d3ddfa42177334226f8656d14d13a62054669846a41433
  | 6, 73 => 0x2c99d1430d660550599965
  | 7, 0 => 0x4291f9d2739c89f668c10b02c0542d45a71199169c02d054c19b66f3de6e1aa6d9b26b0b26a9a668
  | 7, 1 => 0x5660498e729e41530cb69c4c19f02d4227b4282d8101573e7a2302c9dc939e4d50b2789de769d42c
  | 7, 2 => 0xa18154c6850ce84421a17810e3542ca0d220b58e3f68236a81a027f36e6a3de7e306719f42d9b672
  | 7, 3 => 0xa382da3685428e74f66a27cda0b68ca2c4e9a9979d68a0b553810da3a02da2415a206aa202da1cda
  | 7, 4 => 0xb55e05693a482da002da00c1a44fd811daa42043f688a3cc324e8d460933b0ec47e79428f79f09f
  | 7, 5 => 0x6182da5cc1a427c24c2ca58cc0b0ec3042d35686a568d7d82d394f70b2042f02da519a3582c24e81
  | 7, 6 => 0xa090e98e861aa9e24c3da429d9f0938569ca6e04920e22d1089c8669229a8542d19a990b42ca626d
  | 7, 7 => 0x3a2a30b415304b073e15a211fa8a04a1a7c3549324d189cc153b02da851847c8ca80223069f0b02d
  | 7, 8 => 0xb6ac9eda20542caac2daa893aa6a89b82d47ea79d6a69a543a1c2d9c4151a8d4a9586a644ea9204
  | 7, 9 => 0xb6b142a7fa6ea335893ac1e09a8933502c9202dabce20b648768c724c2c08aae0b4f79d49334ead
  | 7, 10 => 0x3c6ba9c6b9ae0ccadce76106aa65da0de9919ab6ad4f79c82c9fda10b2b40b2b30b5400b466ac975
  | 7, 11 => 0x1384f24e043546a0b1cfaf68661093aa58b0b0109b42dac2ad2319aaf18624e6a9ba9c9b27faee6c
  | 7, 12 => 0xafd9aa1a75685cf0b4f776a72330106847061a690b5cf9ca7727ebea1e8ba5a869c6a4812a543a6a
  | 7, 13 => 0xb1959a3c2cb14c12d05b354c171015a1ac4aee9945ac3a7ec2b05163fac00b49347cc9a5ab1a5185
  | 7, 14 => 0xb2a6d9dd1f9d8d631e6a812c9a10e831e69ab466a1e757fc93b20b4b1d4324c2d24d0831c930b690
  | 7, 15 => 0xb42cf0b2818111f34e700b5081c02d9e4d5b38150410a2d2cd6684f0b518b319774010b2cfd42286
  | 7, 16 => 0x9aabab2ed5922753b11f9b66ba2e8bb502cb4c3345ad29c6d12328fafcd50b20424c15359a29fea9
  | 7, 17 => 0x3de8b1354b7314a24e76230153a10e3042c0b6d8b5ed69dab1a028d3f42d35a8b24c4d330b935893
  | 7, 18 => 0xac4934294a46e040b2810b26aa3415b76769fc933c54b056dcb6d4a0b49324c4da3d18b0adab6415
  | 7, 19 => 0x47e75b7a04a284e3542d9aaa327e720cd430b48c36e7f8354b47cd43254a0ce8f9f2889a54330658
  | 7, 20 => 0x98e349d6e024c6a462630891bb7c153c02d0b015b029f24e6a4229d24ea85d4150544d4282d24e48
  | 7, 21 => 0x3042c230159d5089b27b0cd866fa9bb44151c0e20b6bea642d772da0b4939dcbc27c930f6680542d
  | 7, 22 => 0x1a82d30da20b2e29d44e922721c19a47e6f0b6cb504ae9e1e09b42c056e147de00882da102d0542d
  | 7, 23 => 0xa66a327c5b8127243a8faacc168575811539f2e424e63420bf768fe98d0eb76900cee30b0e247ce7
  | 7, 24 => 0x24ce70b66db9cf70b6d73dee635415618cc98c15504f73f66c16e6d3b2d913833afae50b66dae82d
  | 7, 25 => 0x54b4a40bb27d189f11f6f8c1474f70402d9c6699a6043ddbc13a6daf4f70b6ea0b0d3442e91aae8
  | 7, 26 => 0x50ebe30c2d0b4337691665ce80b2760b4d546ee10b2d29e2889f263bac33056860b4663066d68493
  | 7, 27 => 0x24e6a4f6b63fa63a4ab1ba690056c60b0c30b5080dcb40b6ed138cc0b6b4358bc0b0cca68ce0b2ec
  | 7, 28 => 0xb8ef19d42c0b4c1a12f00b284619860b02d0b4159c9cf422ef3302d985f243a8fb2c153066d922ee
  | 7, 29 => 0xa702d0b42d0b493bd6750544da591fb12dc45af4136f3bc89f35a700b41547c2db00fd47d860542c
  | 7, 30 => 0xbe02d1c14324c2d24ec50b42c73ef7b654324c33bd8c1a5a8f304c135941054c74c51f054ccab4f7
  | 7, 31 => 0xa40f70b49f9d415578159a91f24c4e4f6cea769f54efb2f263be8152c20d9c6bc812f924d160b696
  | 7, 32 => 0x9d42d1aaa9780d50b6ad05675b7a6ebb8bc24e93aa822054933debe45aaf0566dbf0d59a91808aa3
  | 7, 33 => 0x9d42d56470c02790b1220b50a0b415a1a9fbfda13591f24cf7b9815b98e816e8842015bf9a2bf67c
  | 7, 34 => 0xb6c2c087046ee60b42250c2da5a6366b01ac5a2a6d0a0566dafa7247c2d0ce86b582c0b2dc24ebf
  | 7, 35 => 0x4093a3f061c18bb5b0524c2d9d6c90cc15054f70b66d2c0f7c10e781116ab4228127c0b686c0d18
  | 7, 36 => 0x39e0dba6049a815a7271a72779b6a324e0da002d3f42c0b6153f687810b43568d35b073f86a9fe0d
  | 7, 37 => 0x1351f47cb4b4d8662c2dc227273e969fdcfa3c2c688e224ebabd46a47d1f24c3398cd40b26da1c93
  | 7, 38 => 0x24e713b204b182d9fe6908a719b2a3c26699f0f70b700056bf9b28d332ae9cc934282dbe50a36aad
  | 7, 39 => 0x476e40b26850eb13dce74426d0cc93a36719d42da3e6e05604a102d056eca00d53f59a476773f6be
  | 7, 40 => 0x475220cc2d684d613a040b293b76da24cbc0b6749c66f9b6730b015aa2dc0b2b70b2cac282224e6a
  | 7, 41 => 0xa3c33a6e844203d055a2668100b19a30675a542c0b51f330c1baabba8093bfebcac42c3c46ac2ea4
  | 7, 42 => 0x428c13de80b552fb2a63a5a8a0f50abac15a202c0b4f70f668c212f9d8d527c2cac61550e9605493
  | 7, 43 => 0xc142dc3066a1a690b1a262cae9b6c70b0c99dcb00b0c116ea39c82d45a8fa8acf0b6d20b45b24e6d
  | 7, 44 => 0xaf8c36891f0f4ec35b0d42acc2f0938115e422d5a21e0ab4c347cbc3dcc1b81e0af8100882da48ec
  | 7, 45 => 0xa3e042b8d630508054c319b0e5182d9f02d27c933042c0566da106a2fc932e5ddb48d5a6648adcf7
  | 7, 46 => 0x4e1bcbb84eab687c41e10b51f3a2be0b6880570fa4299a6ed216c2c056e2a80159c4b4bd0c19b682
  | 7, 47 => 0x9b69bc06ec3504ea06ab4e1976f82d0b4fd3fa8f4c673c44b4b9e909ff020b6d639c939d604a327c
  | 7, 48 => 0xb6c73302d27d0a528b49a8d5307120b68f3502da4e8dabc159f0d5304d49c4c12f1a2388d5a7c2d
  | 7, 49 => 0x3b02d4605b3542da681524e7f9d4e29f0930544f45a0424eae24d1b9c8930b29548ef8b45f6684c1
  | 7, 50 => 0xc52a1428b605713a8c2c0b271a8c2c98d1f056da0b1869ba9cb24e83c4f727c3359c93bb82d428db
  | 7, 51 => 0xb08c9ca8b9f0b59d685055cf0b67c0567227c8c5e02c0b49373d16a88d561a809ca9cb8cfd2d692
  | 7, 52 => 0xb5783dec047c155c42cbf271ab6759aaac055712d7159a2bd9c82d9b671922b00b42d9ba7108971
  | 7, 53 => 0xb4d4afa6c0b42da0204088fd0571650e8da660424e0d4227535541a40db0b13d38a86616720b6b0
  | 7, 54 => 0x4f42ca4143c3d9a9602daf5089b83d0550a3f82c0542c9dc4e0f6b824ccc618108102d61b172fa87
  | 7, 55 => 0xb2cba3d080b67c3c0c950e0d9ca77b842c055e03309f684150b0bcb369f3c305054f71390a6682c
  | 7, 56 => 0x9b4d648a7cb5cfe0b02d8102d3dd593dc930b4f03dcbf24c4ebe68d0b0b0a402d810103b28d9f02c
  | 7, 57 => 0xb4a719c28f0b0b4a49163a093a551608893ac319621daba8103504e50eeb688f7c602c16ec33de7f
  | 7, 58 => 0xc68f10ce7113893af81524e0f3042dc502d428da9c4fd0b677c666e3de6a9d0159a67bb242d78281
  | 7, 59 => 0x810da9a82d0b42d3542c9e46aa59180b71c688d49fe04a651f4bc2cb4aa23891b27ed23b271c6ce7
  | 7, 60 => 0x9a8ec462750b0c19dea942a84a3e7ca6e690b415bd6698f0c19f2adc0ce23f6860426e4f51f47f1d
  | 7, 61 => 0xb0c1c78d630e0da042ca1a7224e0d24e150b415b80d59214130c2c24c8c9a433adcc366a701342d
  | 7, 62 => 0xab543056860542c922a1a667ca8e040b09f420db30ec250c10338c10b4100b4c138b1faaa799bb16
  | 7, 63 => 0x54c3a32be0b02d0b51f9a8b64609347e70b982db7d382c26d9cb20b8815688e7a10b6af6699b28a
  | 7, 64 => 0x8a7d9f0c1a0ec7c866d4602d47e7b0b42d350e2054b64604d9b04e054c1b5ad63de750b2999b42d
  | 7, 65 => 0x922630b0939202c1c0e70b6903068139cf70b72234c2d0b5bc0542da202d9fda1305f65666c24c70
  | 7, 66 => 0x6f1866841505648c00fd1aa04a40f79b4e23fa48042b46867124e76a6ea30542d042e3338bc66abe
  | 7, 67 => 0x24d78356c0b74150b688a8ed924cb447d4e326c4a346aa3d0aac66a3fa90a19430b67524eca53a99
  | 7, 68 => 0x1a82ca1a75a42046f29c0b2990b6977ce6a0b04e3b02d53a6a0b4bc57a043dc2d3a323a3d4308b09
  | 7, 69 => 0xb309f920c99d4d524e0431ed773e9f811a13326ac9108088b50b66d5e02c47e850b31442ae0b5893
  | 7, 70 => 0x27eb6a710824d18056f246c10ba619c942cc22e031e92b144d42a8da6f194591f4586a9b4bc9c90e
  | 7, 71 => 0x54e8fb9de03dd439ca759b46a4602cac673a7269a4c8c3dc1538a729a8c1388c19d686b881531e71
  | 7, 72 => 0x3b0f7a4186ab8f7810dba8275088ec34e8b2302db342d73e720b0eca68d473c9324c2d1a815920c7
  | 7, 73 => 0x9a72742abea2d4b1982d356480b42d0567b1994ac98159b42d68604a1b0a9f11f9ba8566833ab4f7
  | 7, 74 => 0x24c154eead9c093af6909f02c2311d0b51f6f8933de0da3f1f3de6c0b27f9bcf7aa2c02332842918
  | 7, 75 => 0x71263aa6c3c8d9a0542cace6e669c468ae9aa8bc0b5189f02d684c99d54a24f299c6f2354b4712be
  | 7, 76 => 0xa1eee0890aa101547c5b81022a7cb4684159d90848aaba1866b642d0b604688c16142d0ccd40b4bc
  | 7, 77 => 0xa1a759c42c0b6f19aaf5057030b0dbb0a0d38acf68a6c47c2db3c159c2040b66316d38a42770566f
  | 7, 78 => 0x9e671a6c2daf2712e415b68e813a8da082d357240542d2e4f7307199c6f08102d9cc15aecc3b78e7
  | 7, 79 => 0x47c15a667c73cb9afa990b2969fe959b66e0cd8650c93054d49dcc13de6db2ccc9f11fc8f063c42d
  | 7, 80 => 0x5493c8d0e24e6333281ca8fd30cce056fcc848c9d82d056860b42ca6d1836d522f10e8126324c93
  | 7, 81 => 0xcb13d0572b0b586a8aa39c42d054e83df09c9b2439cbe1a8ccaee8830e6304280b0204aad433f4d5
  | 7, 82 => 0xab822306720cc1030c4d0b6e030466a7099923170b0c13042d810c1429753dd310b4d41389305686
  | 7, 83 => 0xb2ccc304939dc330b1089e6729dc8c9d415b102db12a4962823042d47e860cedd9bc2c4602c9b4ec
  | 7, 84 => 0xf72eab5419a3199d69c810c346e48768f0812040b6a3420c3b8a71cb6b552f0fb2c15ad2040b493
  | 7, 85 => 0x439160b5e09d6ff1c015055cf9a8c3cbc2dafa96088b03faf5306a347ecb24c337682d47e9f9fce7
  | 7, 86 => 0xa8e043de7fcc6942d2becc1a2668709d6e64206635305356790b2690543376a999aaa8b9815a942d
  | 7, 87 => 0x30493810f7b4508ad90a0ce639e67f056d69aa71cc8f7b170061a8124ef8a051b922e69c9169fc2d
  | 7, 88 => 0xab59acd1869f015a1a6aa19753fb339d4330b6159f2e60b6ba7d916a66b71c03d9fda19aa8f27e63
  | 7, 89 => 0x24e8b3dd86a342d2326836e810b04e0b7368102d9f1310b4bd9c8e70b66d0b42ccd69a0b5186158d
  | 7, 90 => 0x3f81516e73c7c2c0b11b31c939af1405672a1c2c0b4e2b46cc27e6a054ec9c82d33a8f7802d13a96
  | 7, 91 => 0x9d6d91986a9f26e054ccaf82c5d5169d586ab9169202d9b64808a803f5c80b4d650675a1a72684cc
  | 7, 92 => 0x685849d6993dcbc0551f98e9945b093f42dc066d9b66ea195345ac724c2c5d6ee0b4eccdc2dab90e
  | 7, 93 => 0xf66e9f42d812de3b2753dc2d3dc6a24c2d24d84812900ce0da6ecbac50836cc1accfd9b18442a6a
  | 7, 94 => 0x5415439a108870355a1ce02c24ee03f959a427c98c15ae02c47470a0ac0a760461271358bc24c93
  | 7, 95 => 0x3b20da2e7bb5aaf9b5e09c8b0c5c5b304d43502d9c015b5a8fa00e89d4fd3de950b4c3388f7a8ca2
  | 7, 96 => 0x9c7263269a39d0a35706811f324ebdb12e298eba428fda3cd466a6d9a8f7350668128f9dcd5330fd
  | 7, 97 => 0x3de721c18bb40c3ce4933b0f7a8c150ce6db86ab68a9561a9747da2b98d4c1aa2a3c5b0542d4bc93
  | 7, 98 => 0xb0930b42db9ed60b60436ef5b5ed62daf90b6d5a182d16d1fb8d7547c93a2e9633286c185b0b27f
  | 7, 99 => 0x47ed147f0a24c15a404e042720b27f9d82d3049998cc30b49308a75ae0feaa682428b405415304db
  | 7, 100 => 0x8a6d05410812749e25861a9316d0a305e09d719a06510b4159d67f6168f9ccd40b1189c42c39d3d
  | 7, 101 => 0x92015af49335893304fea3dda088d461ac6b8d10388f70b5089d613306c2cbb14440d4acd4a3b0f7
  | 7, 102 => 0xb2d0836e8c054cc9b52ccc4fd3051f0b4930b67c4581536f2353a6a4602d9a6e93b110a566a35466
  | 7, 103 => 0x836b7812a213a70a182c923239f0ec0542d24ea5b10b03c4fd0b2f2a40939e59a0b46aa10d60b02d
  | 7, 104 => 0x45abe30699be0d59ab1f2b95381204c08f72bac3c59e3a04c10b33a198703564881271a258b3b2d7
  | 7, 105 => 0xa4a63af0f7922719c33b9fc2d2b8150b6a8a64c12d4c19d6ac9d4f72ba8f0b42c0542db266fa4c93
  | 7, 106 => 0xcf4939e42d2fe699c82d47c3dc651f0b73c2d2be359719fedd422fc24e8f358bf9f0ae36ab098ecb
  | 7, 107 => 0x615a165cd443a6a3267d9fccc0b42d810bf686713527c3573f055e0c5cf136e99cf82c3b0c11385b
  | 7, 108 => 0x24dbea98d30b4b968b0227ee387cf70b50e689be462ad0b7010b5be3b0f74582dac6a147ce89de9f
  | 7, 109 => 0x9d5be9ca15835523305b47f003302d3b341811a10b11fd00ce9c286c28930b68d0b5da9c9433de95
  | 7, 110 => 0xcc0e74582c421daa69e013aa36189324c2dc28159b6b14895e35093354223c3425ec5b3a2caac42c
  | 7, 111 => 0x38aa0350f724d089ec15a1893056721391ba6e6e9d6860b41568a72afa7cbd686a1cb49aaa22fc93
  | 7, 112 => 0x9f2715d42c9b69b24e90b4a040b51b43a72a1986b302c9a493b58a205433afd0aac4e23f4f70b122
  | 7, 113 => 0x568f9dab31382c9c6999b8660b5869f02c0b42d9b42d136dc9c42239c1508a9c38a924626cc927c
  | 7, 114 => 0x9d541c8eb09c696ab4e29baad042cd0b5a123143a00d438ebb3f70c056a005415ad53d0b42cbfe6d
  | 7, 115 => 0x30553c902d0b17598c1524c93356cbb2a8f0b6729c30ab4d1fbe42d8102c056ee138d59dc2da102c
  | 7, 116 => 0x62c2da3e94abcc3
  | 8, 0 => 0x24cf7d1a8fa5b46a151f4291fd134324c2c24d0a9ccf7d151fd17449f2730b7430b02d0542ca14f7
  | 8, 1 => 0x3de753dc2c9e42cd267324c934282da6f470542ca34f79d493d13110b743d20f7d1cf7c64f79cc2d
  | 8, 2 => 0xd274b61b4ba149347f4d9c81547f4cd12f6d1b4747c2d47f110b42c0574b0b348d274476b4ad2093
  | 8, 3 => 0xd3f4ed0c15d26903df150b6b1c44f7056f60b41542af60b4930b50aa3cf747f1142311d374e47f4c
  | 8, 4 => 0xb2cb0542d0b02c0b346a1b4bc5415c4715d42040b296a1a753de8605744d13453df11d3685d3093
  | 8, 5 => 0x551f24f11d2e043df483de73d3748a3f110b4f781108d23520b29bb2f51d2745b2f15d442da2f11
  | 8, 6 => 0x3dc2dc551fd4f44c57440574c9c6f647c2dd3f5042b11d2b440b743d2f51d3f51d3f155d673bda85
  | 8, 7 => 0xd0c2d9f02d47c1547cf7d26730b673d45da47f4bc56853de6d3df15d110a9b4f79d8f7d1f4fc466d
  | 8, 8 => 0xd2b47d1c2d0550a47cf7428150b42da3f45d35869cf4cc5711c5673054f7c5508d1b440b7449cf43
  | 8, 9 => 0xb3460b42cd3b460b41547f233dc2c0b51f9d74b0b749d47493df4a3dcf7054f7d151f0b273d182d
  | 8, 10 => 0xa6d860b723a142d054f7d390a24cf747d0847c2cd374d810f7d302d42b4c0551fd2b11054f79d91f
  | 8, 11 => 0xc46d2d12710566d3ded2c651f3dc159b675a42d2d36d2d228f3df449a81505743a43440551fa4273
  | 8, 12 => 0xb3450b18624c2d47f49d1b4447f4447d0a0551fd18f7d1e04d3f453dc150b3449fcf79b51fc4679
  | 8, 13 => 0x24f4fbdb4f24f52d3b53c44f7d49daa17530574bd374cd3a8fd1ab147f4ac551f42a7247f480b42c
  | 8, 14 => 0xd1d1f0b711d2b51bdb513df15c551fc566a3dcf7d381547c2d3dd1fd44159f273d435247e96d4cf7
  | 8, 15 => 0xd0f4b9db44d0c2d0566d05673d22739cd1f3dc15056049c4930b3480b7449c42d0b10a9c493d38f7
  | 8, 16 => 0x42b4b47f4fd1c2da6d1f24e8f3df44d1343d0f4ad2b1124e73d234b9cef6a168542b114234dd134f
  | 8, 17 => 0xb7460b0f79e42c42a04d442dc5493d1f4747c933dc159d5daa3749bdb519ab15c468d0542d0b28d
  | 8, 18 => 0xa3d8605715a40f7b2c93b2f15a3c2c0b672d442d9cb4cd37479c815d302dd27493de72054f7c5686
  | 8, 19 => 0xa58f79cf45d2b11a14f7d1b44d0d1fd1675a402d3df4ad3a73ac42da40f7a1690a6f4dd374c9cf4c
  | 8, 20 => 0x9b711d1c93d3b4ed24930b7119cc2c47cf79d711d1f11d182c05508a2f44d0e7c47e8b9b750a2c15
  | 8, 21 => 0x3dc2dd302cbd8f79f3119db4b0b0159cf4f0574d3dc2d47f4c5d5753dc15d242d8102c0b74fd1b48
  | 8, 22 => 0x3de6ac5748c5673057460b685c5711d134e42815d1b48057480b3150b7153df4f8134fd14930b74d
  | 8, 23 => 0x9cd1f9cc2da2c2dd274ed1a719d91fbd815bd8f70b679c4711c4673d2f4b9d42d0b51f7691fd1493
  | 8, 24 => 0x4291f3df4aac74a0b34f3dc2c05690ac42cc57150b493a35860b0153df4a47c2dd1f43a3e9b47c15
  | 8, 25 => 0xc8c2d420f747f23c5748d43440b2960b0f7d3e7947f44d0c150550a9d42dd44930566a9b7159d6d2
  | 8, 26 => 0xc67439fe71ac51fbd8f747ef69c7199ce8fc4673c6415a174b0b71561b4447cf747e793df23a40f7
  | 8, 27 => 0x24f4ad4750a589324c930b42d3de7324e7c9fe040575247c2dd4e049c4159ff510b11f0b344d2cf7
  | 8, 28 => 0xd3685d310a0b02c0b35147e71d334ed18f724f4ad24f7a3d1f9c8f79c8159cb519d74505672d1f15
  | 8, 29 => 0xd39dad3a730b2049d8f7
  | 9, 0 => 0x10a4290a3dd0a4290a428f747cf74290a428f74290a428f747d1f47d0a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_47 roots_47 8 s ws hint
  | 1 => checkCutEntry dom_57 roots_57 6 s ws hint
  | 2 => checkCutEntry dom_61 roots_61 9 s ws hint
  | 3 => checkCutEntry dom_62 roots_62 8 s ws hint
  | 4 => checkCutEntry dom_59 roots_59 7 s ws hint
  | 5 => checkCutEntry dom_53 roots_53 6 s ws hint
  | 6 => checkCutEntry dom_30 roots_30 6 s ws hint
  | 7 => checkCutEntry dom_37 roots_37 5 s ws hint
  | 8 => checkCutEntry dom_28 roots_28 5 s ws hint
  | 9 => checkCutEntry dom_60 roots_60 6 s ws hint
  | 10 => checkCutEntry dom_46 roots_46 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 10 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_37 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 14 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 206 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 192 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 206 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_272 : ∀ i, 272 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_304 : ∀ i, 304 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_320 : ∀ i, 320 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_352 : ∀ i, 352 ≤ i → i < 368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_368 : ∀ i, 368 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_400 : ∀ i, 400 ≤ i → i < 416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_416 : ∀ i, 416 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_448 : ∀ i, 448 ≤ i → i < 464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_464 : ∀ i, 464 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_496 : ∀ i, 496 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_512 : ∀ i, 512 ≤ i → i < 528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_528 : ∀ i, 528 ≤ i → i < 544 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_544 : ∀ i, 544 ≤ i → i < 560 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_560 : ∀ i, 560 ≤ i → i < 576 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_576 : ∀ i, 576 ≤ i → i < 592 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_592 : ∀ i, 592 ≤ i → i < 608 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_608 : ∀ i, 608 ≤ i → i < 624 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_624 : ∀ i, 624 ≤ i → i < 640 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_640 : ∀ i, 640 ≤ i → i < 656 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_656 : ∀ i, 656 ≤ i → i < 672 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_672 : ∀ i, 672 ≤ i → i < 688 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_688 : ∀ i, 688 ≤ i → i < 704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_704 : ∀ i, 704 ≤ i → i < 720 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_720 : ∀ i, 720 ≤ i → i < 736 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_736 : ∀ i, 736 ≤ i → i < 752 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_752 : ∀ i, 752 ≤ i → i < 768 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_768 : ∀ i, 768 ≤ i → i < 784 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_784 : ∀ i, 784 ≤ i → i < 800 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_800 : ∀ i, 800 ≤ i → i < 816 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_816 : ∀ i, 816 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_832 : ∀ i, 832 ≤ i → i < 848 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_848 : ∀ i, 848 ≤ i → i < 864 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_864 : ∀ i, 864 ≤ i → i < 871 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 864 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 871 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304))) (range_split (range_split z6_320 (range_split z6_336 z6_352)) (range_split (range_split z6_368 z6_384) (range_split z6_400 z6_416))))) (range_split (range_split (range_split (range_split z6_432 (range_split z6_448 z6_464)) (range_split (range_split z6_480 z6_496) (range_split z6_512 z6_528))) (range_split (range_split z6_544 (range_split z6_560 z6_576)) (range_split (range_split z6_592 z6_608) (range_split z6_624 z6_640)))) (range_split (range_split (range_split z6_656 (range_split z6_672 z6_688)) (range_split (range_split z6_704 z6_720) (range_split z6_736 z6_752))) (range_split (range_split z6_768 (range_split z6_784 z6_800)) (range_split (range_split z6_816 z6_832) (range_split z6_848 z6_864))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_304 : ∀ i, 304 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : ∀ i, 336 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_352 : ∀ i, 352 ≤ i → i < 368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_368 : ∀ i, 368 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_400 : ∀ i, 400 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_416 : ∀ i, 416 ≤ i → i < 432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_432 : ∀ i, 432 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_448 : ∀ i, 448 ≤ i → i < 464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_464 : ∀ i, 464 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : ∀ i, 480 ≤ i → i < 496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_496 : ∀ i, 496 ≤ i → i < 512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_512 : ∀ i, 512 ≤ i → i < 528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_528 : ∀ i, 528 ≤ i → i < 544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_544 : ∀ i, 544 ≤ i → i < 560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_560 : ∀ i, 560 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_592 : ∀ i, 592 ≤ i → i < 608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_608 : ∀ i, 608 ≤ i → i < 624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_624 : ∀ i, 624 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_640 : ∀ i, 640 ≤ i → i < 656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_656 : ∀ i, 656 ≤ i → i < 672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_688 : ∀ i, 688 ≤ i → i < 704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_704 : ∀ i, 704 ≤ i → i < 720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_720 : ∀ i, 720 ≤ i → i < 736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_736 : ∀ i, 736 ≤ i → i < 752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_752 : ∀ i, 752 ≤ i → i < 768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_768 : ∀ i, 768 ≤ i → i < 784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_784 : ∀ i, 784 ≤ i → i < 800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_800 : ∀ i, 800 ≤ i → i < 816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_816 : ∀ i, 816 ≤ i → i < 832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_832 : ∀ i, 832 ≤ i → i < 848 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_848 : ∀ i, 848 ≤ i → i < 864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_864 : ∀ i, 864 ≤ i → i < 880 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_880 : ∀ i, 880 ≤ i → i < 896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_896 : ∀ i, 896 ≤ i → i < 912 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_912 : ∀ i, 912 ≤ i → i < 928 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_928 : ∀ i, 928 ≤ i → i < 944 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_944 : ∀ i, 944 ≤ i → i < 950 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 944 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 950 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336))) (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400)) (range_split (range_split z7_416 z7_432) (range_split z7_448 z7_464))))) (range_split (range_split (range_split (range_split z7_480 (range_split z7_496 z7_512)) (range_split (range_split z7_528 z7_544) (range_split z7_560 z7_576))) (range_split (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640)) (range_split (range_split z7_656 z7_672) (range_split z7_688 z7_704)))) (range_split (range_split (range_split z7_720 (range_split z7_736 z7_752)) (range_split (range_split z7_768 z7_784) (range_split z7_800 z7_816))) (range_split (range_split (range_split z7_832 z7_848) (range_split z7_864 z7_880)) (range_split (range_split z7_896 z7_912) (range_split z7_928 z7_944))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 80 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_80 : ∀ i, 80 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 112 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_112 : ∀ i, 112 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_128 : ∀ i, 128 ≤ i → i < 144 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_144 : ∀ i, 144 ≤ i → i < 160 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_160 : ∀ i, 160 ≤ i → i < 176 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_176 : ∀ i, 176 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 208 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_208 : ∀ i, 208 ≤ i → i < 224 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_224 : ∀ i, 224 ≤ i → i < 240 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_240 : ∀ i, 240 ≤ i → i < 256 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_256 : ∀ i, 256 ≤ i → i < 262 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 256 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 262 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 (range_split z8_240 z8_256)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 24 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 8 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 24 → Z 9 i = true := (range_split z9_0 z9_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
  · exact fun i hi => z10 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 11 := S_63.noCircuit

def target (x : Fin 6 → Bool) : Bool := (18086229560923194127 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 0]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [4, 1]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.not, [7]⟩, ⟨.and, [2, 5]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [14, 13]⟩, ⟨.or, [9, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = goal_63 &&& dom_63 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_63.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_63 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = goal_63 &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hncT : ¬ IsConst dom_63 goal_63 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hwsD
  have hL := low_63 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_129050__k11_aux

theorem PEqualNP.Outside.V_meta_129050__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18086229560923194127 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18086229560923194127 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129050__k11_aux.upper, PEqualNP.Outside.V_meta_129050__k11_aux.lower⟩
