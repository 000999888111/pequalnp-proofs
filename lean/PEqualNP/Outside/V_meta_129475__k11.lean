import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129475__k11_aux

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

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0xd0d00000d0d00000d0d00000d0d00000d0d00000d0d00000d0d00000d0d0
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0x70707070d0d0d0d070707070d0d0d0d070707070d0d0d0d070707070d0d0d0d0
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0xfafaf0f000005050fafaf0f000005050fafaf0f000005050fafaf0f000005050
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0x3030f0f00000f0f03030f0f00000f0f03030f0f00000f0f03030f0f00000f0f0
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x323270700000d0d0323270700000d0d0323270700000d0d0323270700000d0d0
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x332277000000dd00332277000000dd00332277000000dd00332277000000dd00
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x333277700000ddd0333277700000ddd0333277700000ddd0333277700000ddd0
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_23
def pairsG : List (Nat × Nat) := [(0, 4), (2, 6), (3, 7), (5, 4), (20, 4), (5, 7), (22, 6), (23, 7)]
def r1sG : List Nat := [0, 2, 3, 5, 20, 5, 22, 23]
def r2sG : List Nat := [4, 6, 7, 4, 4, 7, 6, 7]
def mpG : Nat := 0xff
def pool6G : List Nat := [25387937825796]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff0000f000f0cc00ccaa00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 24 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xd0f8c6ac
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffe6a4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 8 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 8 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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
  scr dom_23 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_23 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_23 roots_23 goal_23 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_23 goal_23 := by
    have h0 : isConstB dom_23 goal_23 = false := by decide +kernel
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

end S_23

theorem low_23 : Lower dom_23 roots_23 goal_23 5 := S_23.noCircuit

namespace S_39
def pairsG : List (Nat × Nat) := [(0, 4), (2, 6), (3, 7), (5, 4), (5, 7), (5, 37), (39, 7), (32, 36), (33, 37), (34, 38), (39, 37), (39, 38)]
def r1sG : List Nat := [0, 2, 3, 5, 5, 5, 39, 32, 33, 34, 39, 39]
def r2sG : List Nat := [4, 6, 7, 4, 7, 37, 7, 36, 37, 38, 37, 38]
def mpG : Nat := 0xfff
def pool6G : List Nat := [43049111782404]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 3 => 2
  | 4 => 47
  | 5 => 18
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x4c690c8420b3ccf9
  | 4, 0 => 0xf30447dff027716edb6b3943cd4b4082c7fb9ddebb4da4f5b6f5a4a5b2f4a1b5aa1ca3759b5b93199a5fc0bb965ebdcb87ebf7b482eb26087ec5af2f7ea6ce1f7cde2aef7aa5cb2f76e5fe7b6fa607716ec2c0b36d592d156a7cb24a6a0cfd4b630cbc935a501a915868965154e87f32497dcd0945a9bd324504d59a41a8ba423e9727f52ffd691d2ffabb1e2a0faba629feee132201440b1f669be71e5b4ca9192ff34917d382da1671b39715850e3b0f8653f4059a170800327ba9
  | 5, 0 => 0xb6f5a4a5b2f4a1b5a7717904a58940fea25e47989b5b931992bf07eb8fe2317a8ac538fc76e5fe7b708f56695a501a913e9727f5385d57c42b6625b42b3eec7d195b4b5b059a1708
  | 6, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000c0000000c0aa000000aaff000000558800000088f0000000f0aa000000002200000022
  | 0, 1 => 0xffff000000aafc00000000a8000000a83f0000003f5f0000005fcc000000cc55000000ff
  | 0, 2 => 0xf0000000000f0000000fee00000000ee000000eefa000000005500000055a0000000a0a000000000
  | 0, 3 => 0xcc00000000ff0000000f500000005030000000303300000033fc000000fc8000000080af000000af
  | 0, 4 => 0xff000000f0fa000000faff000000cc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x1020cc20403
  | 4, 0, 0 => 0x1c2191408914f41c250344c224541c2192408945040850cf4387083434224541c224c41c214b41c224a41c2140408914841c218540861414
  | 4, 0, 1 => 0x24558f4102252408944f41c224541c215c40856cf41da18541c215941c2258408948f41c214341022454085043409718541c615640952454
  | 4, 0, 2 => 0x1c945641e125141c9496408614f478915648027c541c915641c225141c961641c225241c50d641c2443478224541c225d41c20d24
  | 5, 0, 0 => 0x1c25c915601c224551c224545401c225241c2245594784224551c224549401c2245488708915401c214340022453d070897c55387089154708914f51c22450d401c21854
  | 5, 0, 1 => 0x724559001c22514
  | 6, 0, 0 => 0x1c22454
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc0c40d7cfc3c44c78d40138
  | 0, 1 => 0x3fffce40c7c3bf387e462bf
  | 0, 2 => 0xc40387f40f7ed40283c78c40
  | 0, 3 => 0xe40fc70000381b9e7ec40fff
  | 0, 4 => 0xff8d7cfc6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfa0a56574fab054fff520520
  | 0, 1 => 0x5fff4fa05745a9a8ba56adf
  | 0, 2 => 0xfa0000f20f76fa0a8b574520
  | 0, 3 => 0xa00fa0a8b5a95a9fff054574
  | 0, 4 => 0xffffffff6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 35 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 35 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 35 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 35 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_39 == dom_39) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 47 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 47 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 18 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 18 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_39 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_39 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_39 roots_39 goal_39 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_39 goal_39 := by
    have h0 : isConstB dom_39 goal_39 = false := by decide +kernel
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

end S_39

theorem low_39 : Lower dom_39 roots_39 goal_39 7 := S_39.noCircuit

namespace S_53
def pairsG : List (Nat × Nat) := [(0, 4), (5, 4), (20, 4), (5, 37), (17, 49), (20, 52), (21, 53), (32, 36), (33, 37), (33, 49), (48, 49), (48, 52)]
def r1sG : List Nat := [0, 5, 20, 5, 17, 20, 21, 32, 33, 33, 48, 48]
def r2sG : List Nat := [4, 4, 4, 37, 49, 52, 53, 36, 37, 49, 49, 52]
def mpG : Nat := 0xfff
def pool6G : List Nat := [23180291081220]
def xsM : List Nat := roots_53.map (· &&& dom_53)
def goalM : Nat := goal_53 &&& dom_53
def NN : Nat → Nat
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd6ebbf2477ec0a57531db19e4b506e33
  | 5, 0 => 0x531db19e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x30003000300030000cc000000cf3003300000000cc000000cc00030003000300030880088008800880000000330033
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x8ce488d48d146884
  | 5, 0, 0 => 0x8d14
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 54 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf9138bf80c7406e35a07f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x61018fff8e709ef758007
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_53 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_53 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_53 == dom_53) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_53 goalM u ys) : RunD dom_53 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_53 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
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
  scr dom_53 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_53 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_53 roots_53 goal_53 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_53 goal_53 := by
    have h0 : isConstB dom_53 goal_53 = false := by decide +kernel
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

end S_53

theorem low_53 : Lower dom_53 roots_53 goal_53 6 := S_53.noCircuit

namespace S_54
def pairsG : List (Nat × Nat) := [(0, 4), (2, 6), (20, 4), (22, 6), (20, 52), (32, 36), (34, 38), (54, 38), (48, 52), (54, 52)]
def r1sG : List Nat := [0, 2, 20, 22, 20, 32, 34, 54, 48, 54]
def r2sG : List Nat := [4, 6, 4, 6, 52, 36, 38, 38, 52, 52]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [59606462366724]
def xsM : List Nat := roots_54.map (· &&& dom_54)
def goalM : Nat := goal_54 &&& dom_54
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x86e9c2f8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa0000000154000001540002800280028002844004400440044
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 55 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf839ca72ca
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc310ffcca
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_54 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_54 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_54 goalM u ys) : RunD dom_54 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_54 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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
  scr dom_54 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_54 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_54 roots_54 goal_54 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_54 goal_54 := by
    have h0 : isConstB dom_54 goal_54 = false := by decide +kernel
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

end S_54

theorem low_54 : Lower dom_54 roots_54 goal_54 5 := S_54.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(0, 4), (2, 6), (3, 7), (5, 4), (20, 4), (5, 7), (5, 37), (22, 6), (23, 7), (39, 7), (17, 49), (20, 52), (21, 53), (32, 36), (33, 37), (33, 49), (34, 38), (39, 37), (39, 38), (54, 38), (48, 49), (48, 52), (51, 49), (54, 52), (55, 53)]
def r1sG : List Nat := [0, 2, 3, 5, 20, 5, 5, 22, 23, 39, 17, 20, 21, 32, 33, 33, 34, 39, 39, 54, 48, 48, 51, 54, 55]
def r2sG : List Nat := [4, 6, 7, 4, 4, 7, 37, 6, 7, 7, 49, 52, 53, 36, 37, 49, 38, 37, 38, 38, 49, 52, 49, 52, 53]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [60710285739012]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 78
  | 5 => 1121
  | 6 => 2114
  | 7 => 507
  | 8 => 26
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd792e591d0b58c63cfbbcf90cb1a679bc635bfb2c61d3accc5875a0dc155929bbf44e95fbb4b5c4ab301b1e4aeb6db71ae9ca7ccad9405819db886b992c7526c8f0ff88f8b94769989f524428975578b830dfa7b7f9195f07f77624b7ecd844375fb69fe71965fe66f9e9b026f4e58e26cfa74c66ce041216914959268fa61ed5f35d4ef5e770b3d5d6dab915ccac1c456e2ece94f6fc0644d4614204d2be07b4aa4eec545eed00043b9d8db43a6c4313b92fd0f3b6b630639d0c64e305b90c42f90fefb20c349fc1d8f2e6f1d74faca1bfd273f165e1b77163a6795149c6d6f10c5baf4103763570ff832a30bb47d55089a6f5b088027010435654302075160
  | 4, 1 => 0xffbd6737feef593efe76e5e2f69f79b0f286ea2bf274e7ceed2edbc9ed0eabedeb8a5102e394e3a5e1ff7cf0e0a63cdadb4e2e78d7fde81d
  | 5, 0 => 0xacf2eb40a94271c0a4be4b309d137d3099afae709539c6908f96f7a08cedf4608b155a908905de4086d49a508539a2807e7c2d507db2a15077df29c07728c47075d272f0752bb02074ec9bc07237de707140f910709f3db0705736406eb3fbf0625d4a205fb24fa05dc4b3205c2178d05bc15c40537806605356f270514b6f605013c6f04e4af6a04b99952046f373c0422d86f040eb345032ab584032552170321a01803153b43030b1e72027a157d0207516001dafe2f01b04e8701a1ac7101961ae20160febe015eb38400eca9f300c9e08300c41b5f00be131700afacde008d3aa8008bb38a007e9981005a71590030e82e002460c90024577a000a2d24
  | 5, 1 => 0x17411bbd170fc9e016eec15116b80ff516642e4316640132165150121649e856162fb4b1161d9d9f15e9645f15dda0e115cf30ba15bdd65d1589b9441565055c1563183e14efec5d1466c0f4144a90d1141452461403c47b13813f1813332ee612f6454a12dc11a5127dfe3b126dd814123f16f612273d1f12067c8011e4de3e119e62131192ca6e1168eaed10f1d9f410dcc4ce10d2097e1098d3bb108d9cc5107c0d8210255a4b0fb7fc8e0f7150490f674ab50ed6159d0e5e89f10e483a6e0df725110dd151ce0db1e1310d0d7b0d0cf74f4e0c99dc120bf8661d0bf418d50bd9e5300bab5e2f0b76c3260b6e545a0b50d51c0b5049d70b1fc9610b0cdb33
  | 5, 2 => 0x23e15c9823c83b282397640823152e9322b775e8229d424322873bb422143441220d778c2206b8ad21e8ae2a219d119f2157e033212ff40c20c163a220b5dc1120109f011fc082741fb6b3421fb5d19e1fa935691fa106331f4cca4c1f022b7f1ea6d2371e82ac9c1dd3fc501dcc26681da6501a1d92d6f71d74003c1d0667571cf4eb201cec33b21c9975871c860e171c83aeae1c508e2e1c45033d1c0cf6af1bd5ada81bcfe4b91bb53cc41b75ac011b079b8f1afe94561a6874121a2ae68f19f826d819ce4e4519c6eff219c560d719c3b4e619a7b5e2198e2108193ac2d019387f651893d6e118735253181ee6a517e6c56f17b9423b17b7243717681f28
  | 5, 3 => 0x32afd87832a9363b329c14bc3281e117326a8aca3260e338322b6e273210d07531fb35353198cbee3184d8e03177c35f31411203312c96e13100d86530bc8fb630bc326b3027849e300b21662ff8aabc2f7fb6da2f77b18a2f4bf5d12f4226dc2f18bbbe2ef654832ee62edb2e68cbf52e5e5fc82e4e98502e1fb4572e1c0cfb2d962b1d2d4fda512d02626a2cf1b49a2ce4afb52ccdbc532cc819042cabe9a72c43252c2c40bd8c2c3eb2c82c1f76d02c0b46962be22ec32b6161e12af4789a2aaa594429dff2fb29c63a1c28578e5e283edf5d2820cae727ff4f5827a1cbf1277d24ab27700aa2276fe81d26d3f81026cc88702666eaa22506da922412e8ae
  | 5, 4 => 0x41b92831414f11154149c78640d1059d40b6d1f84093af0f403152703fd36e143f94d7f63f2a8b6b3f1057c63ed012c83e791dc23e1619d73e0990333e013b013dfa66173de032723ddd79673dc3b4bb3da981163d812c143cfe757e3ceaf48c3cbe854b3ca9ac883ca96c5d3c7da21d3c5b80273c12aeda3ba4cfbd3b97de4e3b971a1e3b2fcdde3b16cd243abdc5ee3a990c643a3e1e483a09f00b39fb7c0139e1485c39828b6c38e2006538c2342e38b6a52c3873aed838597b3338551139383c667137e8699437ce35ef37bbacd4379da2513704956c36e6eb2f36df73c13676449a3672ef7b366d28963658e6c735abb95434da291533dede7b32e63fb8
  | 5, 5 => 0x528f0693528c341852642c1e5262ff8e51c3250251c16c9c51bd65db513de3704f81e8c74f1f2e084ec5a5a64eafe2024e32f9ff4d7f80d74d7f4f824d7f00f94d728f684d2c34134d12006e4c99d2834c0ddaee4bc4de854bc0aa614b472f4b4b354ec64ae440b04a9e088f4a159eaa49a8e7094977be11492a77894902ef1d48d5600548ce1779484571554824c9be47dc8950479208c4473a4ed946f02f5246b5cc8c46b4da2f45b1cbd4459620ba45881b4a4541b352452ca5b144dfa11644df573e44cc9661447055ed4425fc864391b2dd43777f3842a558df42a1e18e429740d0427d0d2b426bb2ce426471d442453c8a420e8b2e41fd359741d35bd6
  | 5, 6 => 0x6459c04e643aac16641393fa63b4fefc63434d7a630b6fa662930f59624c583d61f47d3261e7b4886093ce11607822f7603b02305f8fb7a45f780f445eecb1885ee5472e5eaefe945e103a325df6068d5d79e4bf5d674bae5cf5db145c46fa255bbc0ef15b335e705ac13c495a76da335a6891be5a5fac8659fd8a0d59b95df3599fc5db595fbbe6591c753b5902419658fc4dff58ec096758de992058a6ef8158907da65881b8745878d24c58402cc157dd534e57946fe2578baec55785d438573ac91456d2c7f75611d01b55a2ed885588b9e355751cef550080dd54bb4ced54ba41f554b47380549989de53f0547b53d620d6537b75dc52f3a5c052c29d21
  | 5, 7 => 0x708362d7707aadf76fcbefa56f9e9b026f7c77bf6f228bec6eea519f6eda48fa6ed318f06e5be3a86dfbd4186df65fbb6dbfbb876db136526d76a45a6d70a6966d6cc1456d4501cb6d0e46fa6c3757a86c216c406c05b2476bd83b276bb2e14b6bacceac6b31a14c6b26fa336ace459d6a945cf36a9033af6a63153969c62e72697e0d49697359ea69665fdf6960bf006925d02368fa422168ce289c68ae10356828c28b68111a2b680667a06802a88867cdac7567badbd467ba44ce67b819fc67b06b7967a0a82f677079be67564619673fae2e67258a28671d4b44671b125366f5da8f668b6796667a1954657b57ff6561245a65288377650e4fd264e7a850
  | 5, 8 => 0x7fe66a6b7fd110d57fb6dd307f057f407eef005c7ee8f8147e4e4a187e1a0f6e7dffd6d87de3d0bc7db156d27d6535bb7d55fcef7d4b283a7d288d637d16502f7cfea0217cf60d167c26ce3b7c0c25a37be339dd7ba52ea47b8afaff7b22afc57affd2167a7f47db79f960ff79ebcb45795f142c7930f733791a5f4879002ba378d4e6a178c949ff78b3f57b784eb98677e3600777c4fbee779a19a9776849e67765419e7718ce3e76b9559e763471687528939e7522b87f74ce394a74c25cd574a902f073ffb00173a768177377ffed736e286772abb43a728a58b37266555c7255c0cb72544b86724f4cc972351924722aefa5713175f27106374d70e23851
  | 5, 9 => 0x8d16b31c8c6cc9208bbe257b8bba78008b6565148b1ec4fd8af8b7e48abf7c328a5d7e458a5605dc89c84e2d89877d36897b2ed48972de218970a3768947aaf388af8baa88aa0df1877f66568778337d86c554588695e4b2868eb455864266328614dc1285dddeb885c1344c85be7876859b0d8785975b8885768c31851bc8c284dcff9284ac6fb4845ddb4e84270114841be748836a89588368d5b18333ce87831acc5282e0322b82aa2ba8829e169a829a1c398290f96682707e5b824aad4b8243dde28229aa3d8221c52781f0ca0881df9c7781b0a862819fd77a8190cfaa8180cf67817f4853816d69d380c502b9807f5dea806eb01a7ff4ff567ff00517
  | 5, 10 => 0x99a1a5cd998e5d3e98bfa3c698aec9e1985f1fcf983d1ab8981c91719800f4fd979f523d974a85109721bdb496f78fa796e19c0e9688696a95d8df7e956c00ba9540c8d895297bc695295326951f47ad94cf060b94a7c5f29474cd53945a99ae93fd9a0e93da3aab9361e399932de7489323a315931a43709311570d92ffc16992f7236892ef49ec92c7526c92b873729296f11a928ce570927c1be69273c67d924743db91e42339918e090b9161c1ff911a726590e96aed90d1d33890b79f9390532aa39039da6e8ffa9d9d8fb03b878f2fb7938f1df77a8f1cbef18f1caa9f8ed9513b8eac4cf58e69d4458e61eadf8e374c328e28f00a8e017f558dbb19c8
  | 5, 11 => 0xa9fff9b7a9ffc238a9d28a77a9c2cad1a9b28e35a98f87bba9754182a95fde17a9565211a8fe5883a8e23b29a8bc4d28a8baafeea8a7dc5da86ccb68a787498ca6cff551a5b4ebc5a59acd1aa52d3158a4d74514a4911841a45cfa0aa456cd00a43c995ba421f4f5a41c9461a3e93109a33c7319a2f08e46a2e0e0bba2db08b0a2a1757aa29cea7aa18aeca1a175d77ba13a56f1a10dbd0ea0eebca8a0cb6840a0841808a004e9dfa002be219f8e71f19f7c22c79f2dfd1d9e6480569e55cff09dafe53e9dab62ac9da26b089d2718a89c87f12b9c82662f9c79cc169c3116c79bc4c8ea9bbac0129ba93e229b9db4099b7359de9ab44b9b9a2cdfa799cc32da
  | 5, 12 => 0xb7078431b6c4a516b6a6cb27b6805c67b643530bb5e3bfc3b5d4a247b5b3c7c7b5650590b511d02cb4d69ea8b4bfed46b490382db4712fbfb45ef0c9b400892ab3e3d87fb32fd6a5b320557eb315080bb2dc0ccfb243046bb20d2ab6b2048a3db17bf8e2b169230bb14eef66b0f03dd6b0edd6c1b0dc3927b0d41b38b0b058e5b0956fc7b092447ab0693fc2afee0469afbead48af8b617eaf580819aef77216aeb8e09caea2e527ae603aa5ae5d1749ae42e3a4ade58d3ead33d753acf5ced5acc8280aaca6b24daca3004eac8c7ea8ac88cca9ac0321aaab77acbaab6555c0ab165b71aaf8d7d0aab49acdaaa411e7aa6ef445aa6e0a29aa6118f8aa55d5ba
  | 5, 13 => 0xca9f28d9ca95f93cc8d549a5c88a3b04c8817c41c81961d4c7e8733fc78dd0e6c77418f8c6f42f42c6e5746dc639a1e3c6076e4dc5f552b4c5615cc3c53d5868c50cfc40c42865c2c41c9f2ec3f7a977c3c06ce0c3bf82f6c38583cbc322f84ac31d41e2c2b6ea41c2a10049c29cb69cc28b5c3fc2501470c17aca59c09cd7cec0912a16c041420bc039702bc02cb5c6bfb63366bf98cfbebf8f6730bf703f52bf052fbbbeea6b0dbe6e4fdabe5629d6be1faddfbde8ecfebdbfbcf3bd14b34ebcd42367bc4ffb63bbf66b98bbdc37f3bbd7a451bb4f747cbabd7692ba7fe4d1ba602fbdba5e2504ba48c9dbba086316b96b1ef6b8d44586b88305e4b7fed9da
  | 5, 14 => 0xd8f3a2b5d8bd0790d8a1bf30d829681ed7e46661d7dad6ced7b186ded70b738bd69c182bd64e9c8ed6444a11d5e8e337d5af703cd56da026d561e70ed556908fd532b9b1d51b8a1fd50c2e79d4fdcae7d4ea6553d40644c6d3d96b32d3882107d348568fd3170cbad27582f0d1a52524d1606566d139ca7ed122fd06d0fdd118d0c15806d0b43097d0b151d4d095ca04d05974f4d04900f4d01d72f2cff53c47cff330facfe84ad8cfde3ef1cfc01357cfbbcf90cfa1ef83cf68596ccf635b08cf0432f1ceae209cce2aac7dce23bb90ce0eef89cd3ea132cd0c2d57ccf1f9b2ccde6a33cc79993dcc643847cc38d61ecc1ea279cbcc1c89cb7446b7cab95c7e
  | 5, 15 => 0xeb2843f4eb0fece0eaf705d5eaf33abbeadcd230ea544c11e9e6352ee9dd70fbe9978fe9e9936432e95f2b47e92cb108e8f2ead3e8d8f94ce73f662fe6e6df93e6bb5191e6af658ce628fa83e5fd1eb1e5ec6dd0e59b5ebbe58e374ce52307a9e512dd76e4c19a2fe4a72587e3d505b8e3b33b75e3b2e482e3555513e297fcf6e2935e5ae21f7bdce2044218e199ce44e1933dc2e17ca09de116360ee017d921dff9ce9edfa4165ddf0a7ea0def04afbdebf1784deac63d8de8651dedd4ef7d1dd446ca3dc5676b1dbd65f4ddae7b356dacf5969dacb00a6daa4a9c1da9536fbda6499efda3b7b6bd9be3bbdd999fd03d974a62ad930c85fd91c54bbd90de9bb
  | 5, 16 => 0xfa1967bbf9edb966f9ba17b0f910045df8e2aba7f8dc9b14f8aa2cd8f8969645f84117adf7f686b9f7d814f8f792d7a6f73dbc16f628008df618fee6f60fd7b7f5fac291f5f5a412f5efe0ebf5afb6d2f595832df548cccdf4e43a9bf4c88f81f4c50839f4740babf4473dcbf4264efbf3f30a68f2414d67f1dbba97f1aacd9ff1a46279f19a1912f1790e5bf1605d1cf13141e4f12ce0bef07a31c6f05ffe21f033ff8af015dcd4ef87f603ef703036ef2dc413ef11f8d9ef017545eee968c1eec746bdeeb10d4bee106699ede44797eddbcd3feda6f534ecd8456fec6fe815ec55b470ec061cbdebeaa084ebe92917eb8a5102eb876e9beb46a3a4eb3b7731
  | 5, 17 => 0xffd56ee8ffb99579ffb8ebbfffb81954ff6bc886ff5cbfffff3fc242ff0f3898fee933defe5ed74bfe445115fdde1478fdbf9f96fd5b8e24fcfba05dfcd79848fca9b009fc7944ecfc792f15fc5f1147fc311544fc196ce4fbc0e648fb822c06fb6e154cfb53e1a7fb11e98cfaf7b5e7faee234afabf2af8faa0db2ffa82d0acfa53fb55
  | 6, 0 => 0x66ea6de065d69710639c076061c78fe060ffa6105f5c6bc05db9c14055869790536c5c3051c921e05105b8f04fb3e2204bbf4cb04b9995204aa4cde04a6aa76048c76d1045ef2c30446e7ab0429b46c040f80c703d7f8cc03c71d9703c11eb903608970033bf015033abe290322b61c030cb94b02f39b3e02ee0b1602edbe8102d38adc02cefd8702b4c9e2028215af0267e20a025a5548024a52df0246cc45024021a3023ef854021182490200437101e5f44701d9e3ed01d0fbc601992b3701956e5501922b2c018699b001733b76016d9d35015eb384014cd4d701035ad000d1709f00797143007592480074a2520042bd28003e4e18003d8cb500141c50
  | 6, 1 => 0xefcb8350ee284900ea632f00e990dee0e89c5a80e84ff120de625890ddb20840dd53ef80dbfd07f0dabc1410d77d8f00d5e10590d2fac860d04092e0cf719990ce9d5890ccb26cc0c8ccfdc0c64589f0c107b9b0bf8afcd0bc129eb0b751e600b735fcc0b6fd4b10b6b61cb0b52e2f00ac680e60ab5c2050a9982c90a79a3b80a5f70130a5e13fe0a5ad0d40a2084000a14032d09fce0c809e8288809bd739109819c36094859a6090a091c08f96f7a08748adf0873cfc10850394d08384a230811f40a07c5a52807c3c96307add95a07ab7183078eb52a078317c5076990ab075a5968073e02a9073894f40736c1af0719d3fa06b61e07068f01cb068ac445
  | 6, 2 => 0x17b9423b1728e25d1720025616f4f1b316eecb7616ed2d1816eb2a4b16ea88c316dabe0e1696a5e5167c7240162e383716224595160c623415f3cbc215c096f515bdd65d1598b4fd1587f0601587127d152e2ee21517936a150018be14f4359e14f34c9c14a4c4931464d753145421f71410f6561403c47b13c0a561139d01201371d006134f936d134b19c513478ea81341d42313403cda12e6967e12de0bea12c3d84512a3f503128b17b5128383ec12519f5d1247691e1193c1421153a2c6114f0cab113c3c0a1122086510f1d9f410d7a64f10c257b2109c79651085cab810773ac510094b840fd06be30fbf396f0fb2b18e0f8070a30f663cfe0f2fb34a
  | 6, 3 => 0x200d40031ff8538a1fe6b5b11fddea591fc2b3c51fb5d19e1f804df41f743d871f6c35a41f07a53f1e755f8e1e37fce31e2da31e1e286fb21dd0f9471d793f5c1d62cd811d373f7f1d01d7181cf4bd0f1cf088851cd78d7b1cd552d01ccb16c31cb44aaf1cb2f15d1cb1a2c91cb04bd21c80c3171c59fdd41c497f741c31dc981c0ef2ae1bf6f4e81bc2d9a21bb810bf1b9f9a8a1b9699041b87f9fe1b6ab4221ae3feaa1ae17c581ab2d6281a9e8b7e1a7115d51a5e0dc719c12acf1996888819845393197571e3192327d0191c954218dcb5df1869743c1865755f18523885184f4097183a9025183709d6183175cc1815f6ca180b7bd417f44e2717ea0534
  | 6, 4 => 0x280eff9628025d7a27f4cbf127e2fefc27d9735e27ceb06727ca73cb2781370e2756675327387e2e273564282730c64726cc8870269d1cb72682e912267dc72e26475b61261bcd5f25e043e425cd91e925b93abb25b22e89259f0716259976df257b85062571b4e22515d98724fbde3c24f5cf3024eed28524d278ea24325861242d345e2400a81123e5580c23de2f342383bed7236d2b7b2363dc6f231add8a22cc5f8722c8d83f22b2576922a2814b2287793a228159f92275b3f722526ec0224ccb712226e0be220830c522082c8c21ce839f21ae85be219942312182bb76215430a321439958212a774921223d39209568982092b5ff2083d69c200db015
  | 6, 5 => 0x2f0ff4d52ee013912ecf6e292eb53a842ea3e0272e578de72e5178662e3cf02d2e311c4b2df2fc7d2dc853b52d7a4ba42d6b83d12d60e5852d6017ff2d45653c2d3663d92d2b31972d2776ff2d0dfcc72d0655272cf32cbf2cce93642cbe81932ca4381f2c85b1192c59d6092c3733f42c1f76d02c090a342bcc0d812ba428fd2b722a3e2b5eb6ea2b5bf8922b3208982b2b00ec2b0037c52af955942aed70862ae7f32a2a7a319c2a64b44a2a5dcdf62a4e657f2a4887162a1df22e29ff020229ea2ade29d1b34729d0300429c4b64e29c2f99829aa82a92995caff2919a3ff28e2155b28dca08c28c26ce728923e7628780ad1284bd6bb282aa73528178a2a
  | 6, 6 => 0x396537eb3950343739057f5f38fba47c38d1ffdc3873aed8385dd4153846084737cf8283377542b0374c65fc36fd3f8036d3f98e36c6ced136a95e2936a8294e3657f3fc35ffb1fc35d155d235cef4b035c3a9ab358ac37b356e47c0355dd7c3355327d834d841ea349cc1f03464adce33dede7b33dde3743385ed6e33095d1b32f852173269d178325e87b632533aaa3251e72132445411322b6e2731c5221731c166cb31a73326317f27453179e0ab311f5f2c3103416d30ee27fb30d2d2b930c663f930b8edaa30b4804b30a7eb2f30a0531f3057e872302551462ff94a0e2fda65712fc3c6682fa095782f95c6212f8be73b2f7892332f250e2f2f18bbbe
  | 6, 7 => 0x420c8e5b41d80bf8419304f6414b5eae4139688041255ccd412457fe40ec9f6240a93605408ff859406e0ea340646a57404e347e4024898f401252eb3fded4783f73862f3f5ae55d3f2d99763f219b903f1aa6e93f0dc3283f0576bc3f020b743efbf8cc3ef5a9fa3ee8828b3edb76553ec0efd43eb4265e3e9797923e7b0acb3e76a78e3e6c27083e683b3e3e5066413e3d11b73e3487233e1a537e3da67d933d8291d43d5c8bbc3d0473553cf994a23c65f63c3c31eb7a3c2338303bd9b31c3ba4d2533b973c6f3b707c193b4ab1973b1dcdb33b004c913aff7c4b3a6bdd0f3a2cd1e83a242b6539f5085a39f23b4439d8079f39cf7d0b39b45b92396af5ab
  | 6, 8 => 0x49a78dfa4994d53349841e574957664549186f3d48fda44c48f7da3448af5d5348a71fcf489ecaf1486d09e1483e64b9482dc50a482a413c482834e248249ca047f4e78747ac06ec479e5ac54791d3474784272047706675476c3cb34713af8846de753746c4ed4e46c319e346c295dd46b92040469707db467fe24d46753d4245edf6e0459cdc9545738ec0452ca5b1451f143f44dacecc44c74f31448b570744708d344440e88144375dae44312ecd43e8630843c1a66343bfef7543bfdb5243aad30a43a5bbd043910b5e438ae283437fc5aa43763ad7436c7203435b36e24331fee84309fb4942e9332342d4d8c942c8d91542b7d833422a66cf4210332a
  | 6, 9 => 0x52bebc6452b839295204781751ca9d7851a7f7de518a336f515a5ae5512503d85111dc5d510f05c3510aa6c85109a15c50ff06d150f15aaa50db4b9650b6276f50a067ed508ece46505259755024e41450182d274ff6684f4f81e8c74f577b814f45e3c44f0a3c464eed4b4d4eae918e4e9be9574dd713ec4dd5ab314dd508c04dbdef234da762f84d2f26af4d2f17ee4cda2d654cc421894cbff9c04cbbe1424c991b384c6993d84c4a83584c0783024bf6dd5f4be931384bb8147b4ba003b54b9682884b8237e74b71b1c64b19ba784af737b14af565564ae72bed4ae228234acab8c04ac2b8084aba66654aa7df9f4aa5547e4a8f27c04a01944149cdb59c
  | 6, 10 => 0x5a12fd7859e3124d59daa69159cfdd8759a155e65996289b5979957f5958989d59536b55591dd18958dd5fc058db0a4b58cfe9e958ce159f58c8f2a958c60c1d58a72e83589022135878d24c58676d6258649411581b793d5806309d57f54b3b57adc6a0575f278c57501069572e21c057226b93571bd677570672f656feecf056f8bd1d56ea33255692bc1a568436f956565079561b999b56120ec8560a0507560165f655f7db2355f00b9955bb0108559fdf51558f964755557d3b5527753854d17ba054d058765492894d549246d7547855a8547163f5546142185445d5f353f0547b53f0475553a251f453605b7c53371376531052e152d6de0e52caadc7
  | 6, 11 => 0x63069edd628f1b65628e47cb6283f106626527af6212cff66207ec0861f9688361e2ae8161bc0a1561b2a37f6180c74a617645fc614c1bf160dcb3c860c04ea860b7cda660a143f960769a716070dcb1605c66cc605c4e01605957b46056a90c601bc7b6601ba6245ffad1175f869b765f4f10655f1b7c6d5ef32aa95eefee6b5ee665c65ed6a2bf5e9e82b55e4444f25e2a114d5e2515675debfd865dda433c5dae20ab5d796c975d7133a25d56fffd5cee8f9a5cb136db5c9d305f5c8b04be5c0b77255bf40d8f5be846495ba866b65b8e33115b68451a5b5ab9455b0feca25ad8c8525acf0d6c5aafa2345aa854365a8e20915a66700e5a5ce53b5a2346d6
  | 6, 12 => 0x6a592c6b6a509f886a47fc526a3f452b6a3ab6476a25118669c7c17669b2539869af29386992d8b5697512a3695c9b03693ad1dd692e3a6f691bd7f068df5ef768d90d0d68b3205268691f8168645bea685ead3f6831019368111a2b6805739167fe743d67e92cd567d8fdf367d2429067bd52d967afbafc6798c319678df1d66783373667302e5567224d4967046a8266f7ca1166efac1a66ebaf6266dd966c66d5817766643a24665eb0ee6626aa266617c8b3660c3f4265ff929865ebe31265aa275b654b1c6b6511c49064e6368e64cf7c7064bbb324648e369a6476d770647402f563fe805e63f25c0d63c4b07163afda196394be69638e93816364e489
  | 6, 13 => 0x704bff76702e14286ff5deb06fd83afd6fc6aea06fbbb0286f8dd8e76f7e202a6f6a38ad6f524f406ef600eb6ee5a3856ed249926eb5a9a06eaa892b6e8a1b9e6e8264bd6e7e90fd6e7c0b3b6e77e1796e61d7966e5dadd46e5cedb36e59f2806df9e6556de4b9b46dcebea96dc949496db48b046d98b7286d80e2086d6cc1456d66ae636cf22bba6ce9b0126c8104156c7bd8066c6069696c45d4c16c2fe09c6c21b6ea6bd185706bcd7daf6bbfe13e6bae139b6b75fff96b70d9b56b505e0e6b4302746b42a0846b3349b76b28cecf6b2551fe6b1916126b1636386b07bbb56af7d4b26aebf4b46ad777f86ad063fd6a81df9d6a707d4d6a6a28986a67abf8
  | 6, 14 => 0x79ebcb4579e8b27b79d7151279c3ddef792e7af2792c266a78fb07b778b39ca4789968ff7893b90d788fc60d7886a01978859327784d2369783eeb3e78257242780bd4e178015b4077f2a55977e7279b77e6f05c77ccbcb777bb625a7787ee5d76b3a45a76aa9c3076a70d61768e42077651888a760da77475bff82675312fac74f7ed1c74e773d374e14ff774a70f7c748a31ad747983dd7461500274519b5d743abcb4742a57f47420890f7411851373850aec7366e6997351f4b7733c27ce7335b6d273328a80733075b7730cc0a272dbea2872c6e1ae723e10ee721e3a547219951c71be67f0719707dd71727038716771bf7143b1fb709938c670561bff
  | 6, 15 => 0x809c91f8808c01b880853a45807eb3f8806b06a0805645aa7fd4976f7fcd1dba7fba63ca7f8be3bb7f8193347f7038d77f5d22c27f5605327f03b6197f00f0017eef005c7ee6bc5c7eb5e4677eab52fe7ea1c82b7e5bb52f7e57ea157e51d0917e41818a7e36a1b87e2085db7e0a91b67e0461e37df4f7d97dea2e3e7de3d0bc7ddf03b47dcc01b37da826697d88c4b57d85b8cd7d67265e7d037fe97d011d587cfe73177cfc66f87cc9b6c57cc6a5ce7cac72297c9b17cc7c89c1b17c4c31b37c4215b07c36f0b57c355e2e7c33dd857c31c6cf7c19a9e07bfb40777bbb19297b8fa49a7b45524c7b26855a7ab24d3d7ab17d097a9c5efd7a98e1947a2e78f1
  | 6, 16 => 0x84f7d11f84c2d984849bee0f8495f13e848b493b846ff4d184507ccc844f9f5d8430ff62841f6de2840c3d0f8405716083f8eb6e83ee2d8083e69d4c83deb7c983d77f9683bb0f4a83a3e19d838c9c9183626563834bc67483478b548326231f831070d082ff2f4d82f5e3bb82f1fdba82a68ba2829a1c398287a9fe827baf068273e9e0826b5c4e825568298252476e824f3856824c47c28221d69e821379568202ddc981f4476381f4248181f17b8d81d3b81481d39b2881c6e48781c5ed8b81c59d0c81b5855c818d6c90817ab7b081688a01814e565c8139f041811fdb76811e803b8118f01381117c4180ed3c3280c4885680c28c6a80acfaac80a78464
  | 6, 17 => 0x8d98f1498d7e17158d6a55b48d324eec8d27fdf38d1deffd8d181b478cd92be78cbcf43e8c8cb3948c7f64408c46f3438c459b858c39a14e8c332f018c2c90108c0f43a28bdb21368bd1c7a28bc0ed918bbd515a8baf03478ba2bded8b4e7ca58aae05938a9a18e28a9a133c89d80328899ceb2b897b2ed4890653d488b299b588acb088889e160d889b986c888e5574885206a28843c1e187e8588e87ce24e987bc4a6487ac813387aac890873c77f5871c65e686e5769286db71e486c04bfb86bec05386a7f61686a5269b867ca2528654147b864d2bb9861d3601860528f78600ed05859b0d878586dd6a856379f18545ddaf8544b8f7850518fa84fec86c
  | 6, 18 => 0x945a99ae94589eef940885de93fb6a3193d2bbd793b0425593a8602a93a195a1938906d49367956493597e919322260493119900930822aa92fa8c9092cefe8e92c7ed4c92adb9a792aa94f69292cb7e928fbc50925ae5bb924627539230f6c4922bfcb092029aa091e1555991d583bf91ca21e691b52c2791a4f4509191178c918f2a78917d255f915931179130b64c912c1a30912266769070db0e9065b9b490358bef9025f7a98fe3ecb38fdcac138fcf9cad8fc48abd8fa2b8c98f52f35c8f4e9c108f2725d88f1cbef18f136fe58f1336098f0f97828edc73df8ea467df8e7062e78e69d4458e100f488e01ad318df5dba38de1263d8de11d3b8dc6f298
  | 6, 19 => 0x9b89f8e79b83f6a99b70914b9b587ff79b2825a99b250e7e9b1f6dd29b0814b39aefce899a8c1ba89a75fa669a6702d29a4a6c649a3ee2869a3a80bb99db81ea9935f85d991024bc990c615598dc7bc098ca0cb698bfa3c698bd903d98afd91198a98f799893590f985f1fcf985e433b9803533a97fc6d6697f73cbf97ec6c149786a96697617d0097606b09974563039712c3bf9709678b97079adc96e50d8696b23fc896abab5c96a0ca2d968f64de967bcd379661eed3965e780c963660d195e48c8295d8781095a71ac1959c931f9595c0649580ab3e957b8cbf956c00ba9555077894eb21ea94d0ee4594cf060b949263329474cd53946a1b4794643524
  | 6, 20 => 0xa520317fa4fd34aaa4e0abe3a4943c8aa484f62ba440f97ea41bde6fa3d546d7a3d3068fa3a39ea2a3805151a357d679a33da2d4a308868ba2ea9ca4a2b889c0a258f19fa253a5c9a2103d09a1f60964a1f06101a192ee9da177e6efa15e54e1a15bd46ba151b45ba127951ea11b9356a102bb4ea0973221a076a9bfa0411d09a03a1fb8a028835aa022b60aa01fec13a00937389ffd8ab59fee6c479fcaea4a9fba03319f7c22c79f7716079f5d15779f58c82f9f3e948a9f143a289ef576069ef2cc619ecda7389e825a5d9e66ed969e1cfa8f9e119aae9dfdb56e9deb67719d5f7aea9d5724a69cf495869ce9738b9c764aa59c3e876a9bb2b4429b98809d
  | 6, 21 => 0xace8a31eacd132e9accc0c72acc0b8c5ac88a4d1ac7656afac68042fac3a71beac246742abee60bfabe1d277abc27b59ab9bb8c1ab687230aae96690aacd86cbaab49acdaab19eeaaa984157aa84bb06aa8134f0aa7e0db2aa7818eaaa6e0a29aa472b08aa34aed5aa20f1beaa0d13c0a9fff9b7a9f84364a94bcb91a93a06c7a907bac6a8f34a0ea8d2894da8865c76a82b803ca81e58cda7fff23aa7f0db58a7d86644a7c0affca7b7b271a7b3292aa790a964a7879b28a75e4485a753a14ba710d560a701bacea69a8b65a697d5a8a689632da65b137ca5f99564a5f706b1a5d61b4ba5bbe7a6a5a1cebaa59acd1aa588dc10a57b393da542467ea52d3158
  | 6, 22 => 0xb39a3af3b3992cbdb3835d26b364f025b3529809b352387ab34dee3bb3456234b32ea91ab2dd6c68b2c7a6edb2c338c3b2b6e83bb20b8191b1f3c0c1b1b601d2b14dad36b1452999b1232236b0de8765b0dbb99eb0d41b38b0cc2e26b0ba74b7b0b095cfb09cb72db0956fc7b07811f1b06cc65cb033bd91b0261a32b014c865aff00714afec4bc8afda9846afd21823afbb250eafb27716af9d0848af97f67eaf954493af5dab68af580819af4377c3af0e4704aef0b1b2aee317caaed2d02caec879c3aebb7b91aeb8e09cae9c90d0ae53ef3bae2c666aae2366cfadbf038cadbe503aadab2812ad5ab9d6ad593a4cad1d5fc0ad174729ad0c653cad02d6c3
  | 6, 23 => 0xbc78e1afbc721c5fbc713771bc6da44bbc67f6b4bc5f6c20bc411a1bbc2b5e53bc21dc22bc12dcecbc07a87dbc05d4c4bbc75647bbc0772cbb63feb2bb070ef7baf5f7aabaecdb52bae18474bac4576aba5e2504ba4ac349b9e77e9eb99b6116b98bcdf9b9853ea7b984916eb97e0f85b9184b71b8e470deb8b51ca7b89e5ffbb84f1062b831edecb82e0b3cb813d797b8027d3ab7fd65b9b7624c2fb72842dbb7261a46b71c8749b6f53a3bb6a7278bb6a022bfb65ae833b655d6a8b63f47b6b5ed8aa6b5a15a81b583895db56831bab5597706b511d02cb4e11ff4b4d44326b4ce5c24b437223bb433a2b9b4196f14b3f0be14b3e76adeb3b3cfdfb39edd8d
  | 6, 24 => 0xc362aa04c3601c39c35d5a16c346c10dc2f6d219c2dc60e4c2d2d611c2acff33c29c373fc281d74cc26a4363c2436907c233ca6fc21996cac1ef797fc1d545dac1a05e39c1a046dbc19aa5cec180dfc3c180d194c17b322cc173d68ac172a798c16b656ac15c5108c15873f3c1322b3ec0912a16c07f6a4bc06cb295c05025cec03bc4bec039702bc0323028c0109901bff3b26dbff2d5e4bfd688c9bf51e56abf50a44fbef810dabee0e5c1bec75a7ebeb7d13bbeaf04d0bea98e65bea83e35be79552abe7595d4be665036be5107c9be4b8545be2624c9be2579c7bdbfbcf3bd9dd5c8bd3b319cbd136788bcb53994bcb044d5bca837e5bc9807b8bc8c5004
  | 6, 25 => 0xcbd81b37cbb36c0acb7efe93cb6d95a4cb616e90cb5fefc1cb45bc1ccb148661cae44c50cacf0e7cca31faebca141635ca0b0550c9fb2a5fc98e72efc97375c8c95997aec95430a7c94157b6c939dac0c92a959fc92a4845c90f2ba4c9089eaac8cb253ac8b80dbfc84b10bfc83077e3c7f89a99c7555c86c74b54f2c7342820c7011277c7004502c6f41a55c6e517d3c6dd3ed3c6c373ccc67ea0e2c662efd5c63a4ff2c6076e4dc5fd56d4c5eb6863c5e51e8ac5d6063ec5cffbeec59b3892c57b7c1dc55144efc550e95cc51b144fc50e6bb0c50cfc40c4ddcc32c4655ee0c4491746c4426da5c420e1c5c4003a4cc3c7c192c3adc383c3a4deb1c36e3448
  | 6, 26 => 0xd39079ead36d24a2d3461684d331015ed32ee17dd32b7522d327fabad2d6bba7d2b5907fd2a75d87d2a0fb75d28d29e2d28c9351d263e949d25a1b65d22f2aa9d220f27ed206bed9d1fe8986d1ecb60cd1ec1174d1db291ed14fb27fd13b6116d12c9684d11262dfd0bfeb3ed0928255d0784eb0d06324d8d04ccf5ccff53c47cff24884cfe84ad8cfaac634cfa92bd1cfa1ef83cf7bb6f5cf4fe8d5cf2585cbcf0ace5fcefbc978cee40b0acec9d765cebbab15ce969519ce90fc45ce7b9f3ace65d4aece3fae74ce15dd14cdf50f7ccdde3a63cdc88e4ecda12f21cd80acdfcd7ff2cdcd242b7bccc78c6ccc38d61ecc262de7cc1ea279cbe5aa91cbdc43b6
  | 6, 27 => 0xdaf30fa4da6f8831d9e50cf3d9d34bb3d9b9180ed98f109ad982e1a3d97621dfd963c6d5d958bed9d9252b6cd8d8709ad8b86ad3d8b47d6cd8afb585d8a1bf30d8939db0d891550bd88fcaf0d887ca38d8817d93d85951fcd83f1e57d8314e5ed818a8f8d80687e8d803c9bdd7daf9e6d7d9d4add7c6197dd7a391bfd79d4208d79d2005d7978fddd77e5052d74e8f35d72b9a76d7206d2bd71166d1d7063986d6f4df29d6f233fad6cab4bfd6b6569cd6a9c838d6a57379d6a4f1d8d66bc8f1d63baff3d5f1b1f2d5a7f562d5602175d542988cd5380b30d51dd78bd4d7524ad464df12d444f47dd3f85e69d3f447e4d3ea5cb6d3df43e3d3cdd285d3b39ee0
  | 6, 28 => 0xe3c76726e3ad3381e396c85ae36dfef2e34c982de31e7148e2e69821e24bb574e23956eae2316904e1fda2c4e1c73afbe17ca09de1626cf8e156680fe0df468ae0bdc49fe0b4aa5ae0a23494e090e36de085f5a2e0847ab5e076afc8e06fe6dde0012ed3dfe6ef12dfddf8c1dfd9eb6adfcfc096dfb58cf1df6cfee0df52b608df3de617df2c1e0bdef5c108de724b62de66f858de5e01b9de421236de2b20fdde08e708dde6ab5cdde09228ddb2cc51dda7d2cfdd9b05b0dd617b6edd5bd81fdd4747c9dd24897adcbcb0a2dcbb78d1dca716f0dc79b24ddc2f9535dbe219bbdbc358c1dbb5a5b4db7670e9db6b439edb5cbef0db4eb082db239feddb063916
  | 6, 29 => 0xebc0cb4aeba3f5dfeb9b8b93eb98503deb72fefdeb69c1b4eb4f8e0feab08377ea964fd2ea6e4ecaea692d05ea623ca5ea5eaf99ea309744ea2f3b48e9ef7fcee9eeab8ce9e6352ee9d9f28ee9c44732e975e829e900daf5e8fda6bee8e0eaa0e8b55c9ee883b73de861f50ae8395527e823941ae7f1136fe7a01660e79e3ee7e7425405e72f800ce703f20ae6e02536e6ddebf2e6d90888e6bafe05e6a01c7be6969534e6443368e5f86468e5f15ee0e5cd3bdae5b3cee2e59d0ffbe59b5ebbe5812b16e537b481e5261bf6e51c0967e4dbb9e0e4a7b7a5e480dc81e479f0aae469504ae465ade3e41f254ee4104251e3ee7eb4e3e881eae3d476c8e3d44b0f
  | 6, 30 => 0xf10f4f7cf106cf25f0f44c6df0f1c6abf0ec9b80f0a76495f0950fbef07fa42ef0718f88f05a8a6ef0558296f04cfc7cf0447a19f04223b2f032c8d7f01b45f6f01ad06af00df44ff0009cc5efe94cedefc8557eefbc39a3efb49827efaa781aef8b011fef60592cef311113ef214c6deefb59eaeec746bdeeb242d6ee94fa1cee4df697ee396b36ee1b48b2ee0b20b2edc0be9cedb8bde4edb2713feda90527eda6a073eda3dad9ed691ff7ed45f4b8ed2bc113ed1a66b6ed08fb9aeceec7f5ece08e9decdd6d98ecce13b1ecc88389ecbdb7c2ecba0b0fecb5009bec741bccec60fd59ec5c8e22ec4a394bec459850ec425a7dec26b915ebdc1b4febcb9cdd
  | 6, 31 => 0xf955b0d1f94475e3f93c39bcf8d46126f8bb8196f8b3c900f8aa2cd8f89ef29ef89530abf88edcd3f83c91cdf7815b18f773c46df75bdc30f7570b67f6fd4cd1f6b66afaf69c3755f66b1bc9f65b8d9bf64159f6f5ff72f7f5eaf40ef5d32840f5c5eee3f5aefc29f5783d95f52f6079f5226123f4e43a9bf4c88f81f4c50839f4b734dcf465a6ddf43c1d24f4354947f3c14eaff3b5a580f39fb18af397ec04f377e17bf35c14a9f35514f5f3375a94f3182832f310cc46f2f91e47f2cbf95cf2cbd76ff29af1d2f280a713f25160e2f23caf36f231540cf20acc41f1faa0b8f1b49c84f1aba172f19a68dff153d20df12d6722f113337df1130d67f1107970
  | 6, 32 => 0xffbd6cdaff9dbde6ff9baf93ff9b6fb6ff936efeff9177f1ff8d2259ff72eeb4ff6b5c3fff3c613efee3a529fec8b241fead95f5fea8c4cbfea334a3fe8e9126fe8900fefe81e113fe6c08f7fe54db47fe2e9a6afe1d0b97fe164648fe06ef03fdf90c4dfdd74ff1fdc7c493fdb56cfefda5bf89fda2ed5afd4754b9fd3bc33dfd218f98fcdb4f8dfc792f15fc6bed2dfc6186b5fc5e6debfc4ae9abfc454104fbe1d87efbd11027fbc0e648fba6b2a3fb901ab8fb6b16fafb354d6cfb2b36a2fafc5b89facc4f0efac7a86dfa806707fa7716b0fa75f176fa62bf82fa5cabccfa488bddfa3ca624fa2b1cfdfa22727ffa140641f9f9d29cf9bc4fe7f96baeed
  | 6, 33 => 0xfff9e8abffdc8bfe
  | 7, 0 => 0x1bd8c2d11b3fc8261af51e6e19d0e52b19b1e6cb198658c9183709d6180b7bd417a9b9cb1760dd5a16ea88c316d8e31016bdbeac16ad550e1617511115ef63bb15704800153da8bc1505006114a6b234146a710a141b4aa413d1ffbe13c367f913c0a56113a671bc11d6054511927a61111a234f110cd5c31085cab81065ccb21056e1ad0fe011240fa80a5c0e7be9980b0410e40a5e13fe0934404a08922b2d079c5f8106f55670066ea6de064e77b90559226604e9a55004e4426f04c1c6d703de45710322b61c02faf5b502f294c302801eab024a52df0211824901e5f4470176ab710138461700f0143800d1709f00c30f670096414b00804d26007a1d53
  | 7, 1 => 0x3ed527903e9797923e5066413d7cca673d22f5d73ceab78b3c7becc63c701abe3c505ec43c111c863aa3c6ac39f23b4437fe1d8c36a95e293639c19a35c85379355327d834df97ca34b409c833d40a233368b7d333531ba132aa6b3d3262073831d366d831c0a473300f6a4c2f7892332f542f782f28a1762f0d06222e5c7c902dcbb22c2d73b74a2d0dfcc72c2660292b4844bd2afc17e62aa13bac2a6e16e52a28e49a2a0579872911a7e1284bd6bb2823286127b801ee269ef6b425cd91e924b9db402485f879236d2b7b23415b6d22afdb2822166f9821ce839f2182bb76216887d120fda0a31fe4139a1e286fb21dfa6d7e1cd880781c3177671c29bcc4
  | 7, 2 => 0x5d68cb145c4907235ad9765e5acf0d6c5a3bd4ed59a155e65996289b588af1ec584fd6aa582cb4a0582448a857f475df57e3e8db57adc6a056da9a8256baafed568436f9566a035456438df555bbd1f4551d18f7550dcfe654e58f1d54cfd6d55496da985496adee53d161ef53a251f453206d3253083dc55245951b51b0349f5159c67a4f577b814f3d47dc4eae918e4dd5ab314c28cb2a4b2664564a4e01194a47c5f849a9e3904943982c483fbe5d47bdbdb2479e5ac5477f15a44675f5bc463ad9dc460f4bda44b1e24244a985df446534ef43f7124543e86308439cd6364241a02e42191045416dcc4a40c6c3393f689c733f5ab9a13f1df3553f020b74
  | 7, 3 => 0x7b2b9aeb7aa7035f79ebcb4579d197a0792c266a78d1490b783eeb3e7824b79977e734e477cdffa47594339674e14ff774c71c52742a57f473a32292737c8a957342a81b72c2b7ec72908bda72883256727d77ed725ca45471ec330e7171fa2171368d1d6fbbb0286f7eb70a6f719c506ed249926eca933f6ebff4bb6e9c74856e5d89626ddf7d246dc599e96d263ee76d05db7a6cf22bba6ce40a3a6c5436476beba3996b70d9b56b56a6106b454bb36abf779668111a2b676f7f1766643a24663d229665e65ebd64ad2e2f63f25c0d63cc237f635fadec63069edd62b8a4db62457c0660769a71602887c15fd736de5ea08a5d5e74fc5b5d7bdf545d6f512d
  | 7, 4 => 0x99324fa5992e50c8990c61559661eed3963660d195d4b45e9553c75a9519b07394777ece944bf0cc93bb1ec893b1f77a93679564927f06f491f62c13917273a590494c0c90217cb18f79c49e8f1cbef18f028b4c8dfb50e08cef5f288c643e1c8a3b60988a2394ca895fdb3b8936babe88d2dd728885b5d187e8588e87ac8133873043c0871c65e686b568b98672ae14856379f18555411e8544b8f784f7d11f84d010b88399aa59838c081b8289d7c082112b2682092a6e8202ddc981a621fa811e803b8118f01380b3046080acfaac8092c7078086db77801eba697fbd10297fb17ead7f3410367e36a1b87e049ea67dc654b37cd87af27cb261947c89c1b1
  | 7, 5 => 0xbf4c1bcdbe98f3a0be4f6e8cbe254cb7bde63789bdae4142bd073831bca28e85bc67f6b4bc5f6c20bc45387bbac38cb1ba931e1dba81b0f9b9c2216cb944f33eb8d9af2eb7ee5f6eb52035ecb4d44326b437223bb2fba125b19cac3db1452999b12f08fdb017b92fb014fb2caff00714afec2b2dafd47cfcafbb20acaf70b01eaf45221caecf7acfadf37a74add0b0a7ad08d041ace6fe9cac3a71beab07f9e6aa8d91b7aa84bb06a9f6f27ea82ef62ba72ff670a6bd2373a6a2efcea542467ea52812d9a3f876e6a3e41fb8a3c9ec13a2103d09a1a05f13a0dd3c669eb9b91a9e3895129dbf802e9c14f6c19bbef4ca9b17ebb99ae7da409adf2fac9adb30cf
  | 7, 6 => 0xe55b1352e2ec55e1e2e69821e2a34922e23af241e10fe8d3e0ba0062e096023fdfe6ef12df48f99fde659d0dde3a0f0bde1e2226dd1e0fa6dc6253a6db712f9fdacab1a6daa6184bd90bc9ecd8f9f269d891550bd887ca38d7a7b4ebd70f8264d70844bdd6daea31d6949a0bd632c631d3806238d37d4eead36b5dc9d3461684d32be2dfd1cdf8fbd1cd36f1cfe2c6eccf4fe8d5ce7d3e72cda308cecb6151a6ca21c25cca141635ca0cd8a8c978fa51c94d6c4fc91c9e4dc8f59dbdc87aabadc7af0354c635aae5c53e9485c5109df3c5095a34c4a0223fc305b3c9c24c3ed9c2251f88c220b0d7c1ead472c1d0a0cdc1bbf05bc16b656ac0aa4293bf95a6f1
  | 7, 7 => 0xfffe8025ff936efeff793b59ff3c613efee96144fea998f5fea4568cfe51a01efd51f139fc6186b5fc39995ffb295814fadd1be6fab4a6aefa86fca3fa7716b0fa5cabccf8ca36a9f8c743faf7570b67f6b07824f64c3086f56c9b62f3a1be04f3763002f2afbcc5f23c6a10f208b3b4f0f1c6abf0ed9ce9f0bb180bf08f8a09f0447a19eff69d78ede69525edb8bde4eda90527ecf79b0dece08e9decb5009bebfc2520ebabc705eb919360eb83014deb33ae96eb20c6baeb082094eadbf83ceaa6bd03ea8085d1e9a5e9c5e96d8581e91abde0e847c2ffe7d6134fe7aa854de7878000e703f20ae5da9ff9
  | 8, 0 => 0xfc6186b5fab4a6aef7570b67ede69525d8f9f269d1cd36f1bf98b147bef1a836a5e2e6eba3f876e69661eed3963660d182092a6e6e21827567d0cec255bbd1f444608fe23ed527902932dee327b801ee2659db28236d2b7b2352f7d611927a610322b61c003c1023
  | 9, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00000000cc00cc00cc00cc5a005a005a005a0000ff000000ffff000000ff0000f000f000f000f0cc00cc00dd00ddaa00aa00000000
  | 0, 1 => 0xa500a500a500a555005500ee00ee55005500aa00aa3300330033003300000000ff00ffff000000f00000aa00aa00aa00aa0f000f00f000f0
  | 0, 2 => 0xfa00fa00000000ff00ff000500050f000f000f000fcd00cd00dd00dd55005500ff00ffff000500ff0005cd00cd00cd00cda000a000a000a0
  | 0, 3 => 0xc300c300c300c3cc00cc0033003355005500550055aa00aa002000203300330000000032003200220022aa00aa00550055aa00aa00110011
  | 0, 4 => 0xf000f0000f000fcc00cc00c000c0aa00aa00a000a00000ff000000f0ff000000ff000ff000f000000000cc00cc00cf00cf0000fa000000fa
  | 0, 5 => 0xcc00cc00880088ba00ba0000000022002200220022fa000000fa0000aa00aa00af00af33003300220022cc00cc00ff003333003300200020
  | 0, 6 => 0xc800c800c800c8cc00cc00ff00ff55005500dd00dddd00dd00dd00dd44004400ff00ffcc00cc00df00dfcc00cc00dc00dc99009900990099
  | 0, 7 => 0xcc00c000cc00c0aa00af00aa00af0c000c000c000cff00ff00f000f0cf00cf00cf00cfcc000c00cc000cff00ff00220022aa00aa00500050
  | 0, 8 => 0xea00ea00ea00eafa000000f00000ff00ff0044004433003f0033003f37003700370037fa00fa00fa00faf000a000f000a0c800c800c000c0
  | 0, 9 => 0xff000000fc0000cc008800cc008833003300300030ff00ff00cc00cccc00cc0000000000000000fe00fe55005500500050ff00aa00000000
  | 0, 10 => 0xfe000000fe0000af00af00af00afcc00c800cc00c805000500050005ee00ee00e000e08800880088008800000000cc00ccff00fc00000000
  | 0, 11 => 0xf500f500f500f5c800c800880088fc00fc00fc00fcc000c000c000c0aa00a000aa00a0fa00fa00f000f0ff00ff0000000fcc00cf00cc00cf
  | 0, 12 => 0xfe00fe0000000000000000ff00f000000000110011ff00ff00ee00ee3300330033002205000500ff00ffff000c00ff000cff00fa00000000
  | 0, 13 => 0x3200320032003233007700330077ff00ff00cc000cff00a000ff00a0cc008000cc0080ff00ff00010001fe00fe00ee00ee00000000f000f0
  | 0, 14 => 0xcc00dd00cc00ddaa00aa00aa00a0ff000000fa0000aa00a800aa00a8ff00ee00000000ff00f000000000aa000a00aa000aee00ee00ee00ee
  | 0, 15 => 0xf000fcc00cc00800080ff00aa00ff00aa03000300030003ff00ff000f000f00000f00ff00ffff00ff00550055aa00aa00ff00ff
  | 1, 0 => 0xfe00fe00fe00fee000e000e000e0ff000000ff0003ff005500ff0055ff00ff00fa00fa330033003200320a000a000a000aff000f00ff000f
  | 1, 1 => 0x33002200330022550054005500540f000f00ff00fff000f000a000a0cc00cc00cc000000000000330033500050005000500000f3000000f3
  | 1, 2 => 0xff00af0000000000000000fa00fafa00fa00aa00aaff00ff00aa00aaff00aa00cc008855005500550050ff00ff00af00af0f005f000f005f
  | 1, 3 => 0xff00ff000c000c55005000550050ff00a0000000000000000055005500000000aa00aaf300f300f000f0aa00aa00a800a8fa00aa00f000a0
  | 1, 4 => 0xae00ae00ae00aeff00ff0050005055005500000000bb00bb00aa00aaff00f000ff00f0cc00cc00c800c8cc00cc00cc00c05f005f005f005f
  | 1, 5 => 0xff00a000ff0000ff00ff00ff00000c000c00ff00ffff00ff0000005533003300770077ff00ff00fc00fc00000000ee00ee33003300330030
  | 1, 6 => 0x50005000f000f00005500ff00fffc00fc00000000cc00dc00cc00dcf000f000e000e0ff000000ff00cccc00cc008c008cf000f000c000c0
  | 1, 7 => 0xfa00fa00c800c855005f0055005f330033003f003fff00ff00cc00445100510051005130003000300030ff000000ff0005f500a000f500a0
  | 1, 8 => 0xff00ff0030003000000000ff00a0cc00cc00440044aa00ab00aa00abf500f500f000f0f200f200f200f20f000f00000000cc00df00cc00df
  | 1, 9 => 0xaa00aa00ab00ab00000000ff00cc550055005f005fcc00cc00cc008800000000ff00aaf000f000ff00ff1100110011001100005500000055
  | 1, 10 => 0x32003200300030aa00aa00fa00faff003000ff000000000000ff00fcaa00aa00ee00eefa00fa00ea00eaff00ff00ff00f0cc00cc00cc00dd
  | 1, 11 => 0xff00ff00080008a800a800a800a8cc00cc000c000cfa005000fa0050ff00ff00000005cc008c00cc008cff00fa00ff00faaa00aa00ff00ee
  | 1, 12 => 0x33002000330020cc00c800c000c000000000bb00bbff00ff00a000a00f000f005f005fee00ae00ee00aeee00ee00000000f000f000fa00fa
  | 1, 13 => 0xfa00aa00000000f3000000f00000ff000500ff000fcc008800cc0080ee00e000ee00e0ff00ff0000001100000000500050aa00aa00aa00af
  | 1, 14 => 0xff00f000cc00c08c008c008c008c0000ff000000fcff000800ff0008ba00ba00aa00aa330030003300300e000e000e000e00005f000000ff
  | 1, 15 => 0xff00ff00000050ba00ba00ba00ba55005500110011ff000100ff0001ff00ff0000005faa00aa00880088ff00ff00000003f000a000f00000
  | 2, 0 => 0xcc00cc00cc00cf00000000ff00eeff00ff00e000e000005f0000005fcc00cd00cc00cdee00aa00ee00eecc00c80088008800000000f300f3
  | 2, 1 => 0xff00ff00ea00ea33003200330032fc00fc00a800a8f200f200000000fa00fa00a000a0cc00cc008800800000000088008844004400440044
  | 2, 2 => 0xff00ff00ec00ec0000fe000000feff00f000aa00a0000000005f005f0000fa000000f00f000f000c000ca200a200a000a05d005d005d005d
  | 2, 3 => 0x550055005400540000ff000000fa00000000ff00fa88008800cc00cc550055004400440f000c000f000cff00f000ff0000ff002000ff0020
  | 2, 4 => 0xcd00cd00cf00cff2000000f2000000000f0000000fff00cc00ff00cc05000500550055fc00fc00ec00ecfa00f000000000cc00cc00cd00cd
  | 2, 5 => 0xee00ee00cc00ccff00cc00f000c0ec00ec00ec00ecff000f00ff0000ff00c000ff00c0ff000000ff00ff000000000000ffff00cc00000000
  | 2, 6 => 0xff00fc00cc00ccaa008800aa0088f000c000f000c0fa00fa00fa00f000007700000077f0005000f0005000003f0000003fc000c000f000f0
  | 2, 7 => 0xf000f000500050ff00ff00ff00aaaa00aa00aa0000ff00f000ff00c08f008f008f008fff00ff00ff00fcf0000000f000f0ff00fa00ff00aa
  | 2, 8 => 0xff00ff00f000c0fc00fc00f000f054005400540054f000f000f0000055004400550044000033000000330a000a00000000ff003000ff0030
  | 2, 9 => 0xff00ff00f000a0fe00fe00aa00aaee00ee00ec00ec000033000000fff000f300f000f355005500550000ff00ff00a800a800000000050005
  | 2, 10 => 0xff008800ff008811001100330033f000f500f000f5ff00aa00ff0000fc00fc00fc00ccf000e000f000e0aa00aa00bb00bbaa00bb00aa00bb
  | 2, 11 => 0x30003000f000f33003300330000f000f000f000a0fc00fc00cc00cc00000000fc00fcdd00dd00cc00cc000055000000ffff00ee00ff00cc
  | 2, 12 => 0xee00ec00ee00ec10001000100010ff00fa00f000f0ff00ff00ff00c0000000003f003f00000000770077ff002200ff0022af00af00aa00aa
  | 2, 13 => 0xff00ee00ff00aadc00dc00dc00dcff00ff00ff00ccdd00dd00000000f800f800f800f8ff00ff00ff00eeaa000000aa00aaff00fc00ff00fc
  | 2, 14 => 0xfe00fe00fc00fc00000500000005fe00fe00cc00cc13001300130013ff00ec00ff00ecf000f000f000c0ff00ff000a000aff00ee00ff0000
  | 2, 15 => 0x50005000f000f00f000f000f00ffff000a00ff000aff00aa00f000a0ff005000ff0050fa00f800fa00f8cc00cc00fc00fc0f000f000f0000
  | 3, 0 => 0xff00aa00ff00a0f400f400f400f4ff000000ff00aa00000000030003cf00cf000f000ffa00fa00f800f8ff00fc00ff00ccea00ea00c000c0
  | 3, 1 => 0xff00ee00aa00aaaf00af000000000800080008000800000000300030ff00ff00ff000fd000d000d000d0ff00ea00ff00eaff00cf00ff00cf
  | 3, 2 => 0xff003300ff0000ef00ef00ef00efa000a000f000f00f000a000f000aff000000ff0033ff00ff0088008800000000a000a015001500150015
  | 3, 3 => 0xff00ee00cc00cc00000f000000ff00001100000011ff00fa00ff0000ff000000ff00f000003000000030ff00cc00aa008807000700070007
  | 3, 4 => 0x11001100550055ff005500ff0000ff00fa00aa00aa30003000000000ff000300ff0003ff00ff00c000c0a000a00000000020002000200020
  | 3, 5 => 0xce00ce00ce00ceff00ff00030003ec00ec00cc00ccff00af00ff00afff00fe00ff00feee00ee00aa00aacc00cc00ee00eeaf00af000f000f
  | 3, 6 => 0xff00ff00cf00cfff00ff00ff00faff00ee00ff00eeff00ff00fe00fecc00cc00cc00ff0f000f000a000aee00ee00ee00ccff00ff00110011
  | 3, 7 => 0xff00fc00f000f0ff00fc00ff0000f500f500000000fa00c800fa00c8fa00fa00fa0000fa00ea00fa00eaff004400ff0044cf00cf00cc00cc
  | 3, 8 => 0xff00ff00ff00a0ff00f000ff00a0f000f000f000ff000000000000f0ff00ff00aa00a0fc00a800fc00a8aa00aa00aa00ff8a008a008a008a
  | 3, 9 => 0xf000c000f0000000005000000050ff000f0000000003000300330033f000f000f300f3c000c000cc00ccf100f100f100f1ff00fa00ff00f0
  | 3, 10 => 0xff00a800ff00a822002200000000f000f000f500f5ff00f800ff00f8ff00ff00ff0088ff00ff00f800f8ee00ee00ee0000fe00fe00f000f0
  | 3, 11 => 0xec00ec00a000a0cc000000cc00ccfa00fa00fa00aaff00cc00ff0000f0008000f000801f001f001f001fff00ff00aa0088cc004400cc0044
  | 3, 12 => 0xff00ff0000003301000100010001ff00e000ff00e0ff005500000000000000000000550000000000000fab00ab00ab00abe000e000c000c0
  | 3, 13 => 0xf800f800880088ff00aa00ff0088ff001100ff0011fc00ec00fc00ecfe00fe00fa00faff00fc00ff00f0f000f000fc00fca000a000aa00aa
  | 3, 14 => 0xe000e000a000a088008800aa00aa50005000000000f000f000800080c400c400c400c40f000f003f003faa00aa000a000a00000300000003
  | 3, 15 => 0xfc00fc00fc00000f003f000f003fcf00cf0000000000000000000033ff000000ff0055
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x185c0c0540b00c0c0f4018181a154010181a0440380c220f401808280040180802134018181e0b40384822104038181e044018080c0e4018081a0c4018180a0b40501812084038180a0440180802004
  | 4, 0, 1 => 0x18085209401808002840189c4c094110184a24411888420940b81820204018183215401018320440380c3e1d4018083c1d401808381b401808001a40185c0c0f401808320c4018080c1840905c0c104
  | 4, 0, 2 => 0x38b00c0f4018085e0d40189c42094018085c2d4038b00c054018040015401004000440189c0c2b40187c120b40387c120440189c0c09401898120840187812154010781204401800541540100054044
  | 4, 0, 3 => 0x380c6e054018086c354018080c1941189c0c09401808683340189c0c1d4018086400401808620040180802194018085e19401808600b40380c601540380860044118880c254038480c0f40380c0c0f4
  | 4, 0, 4 => 0x1808262a403024100440380c1e0c40509c0c094018184a0840380c0a0c40182418084138181204401808002a40380c6e0f4018080c3840189c0c2540189c120c4018183a084
  | 5, 0, 0 => 0x3808124302280c84410302d40e230101812a07050183a1550380c80090aa80c04091502d446060485416a0701100120450380c043f1f281c063b0e8f5478031107418a0301004120050380c763a04a81c062506055472030100018a070109418045
  | 5, 0, 1 => 0x18080c0925281c14020312540e03010984aa0301094180b52400c044703280c2e0208031406020300054a45018183a1550380c221d0aa81c8c020483148a020307408a07018085e2550000c040100201c06092205540e030490c2aa07090086e095
  | 5, 0, 2 => 0x18086c1d28a81c2402030754a003010fc12a072781812155038080c1d1228f006222702540e03049342aa07010249a04501808124405a80c04092182d49803258742aa4c0112c3a0450380c040607a82804060e82d49003010d00ca0301100120b5
  | 5, 0, 3 => 0x3000c04062da81c065f03159406170117812a48018183a15503828042506281c065d2e16d4b2030101812a032d088800952c80c045804a95c2e020302540e46010184aa07160080c5650b00c0c1d0aa81c06422a84140e0320818a8a0701808a6525
  | 5, 0, 4 => 0x19a404060028280406049a1406420b818b6a59018087e0950199c040608280c0c090a9994060203000caa640181800155320080c0002281c06020498d40e030107018a4f01018120b5018080c1031280c04092682d40e61010183aa07018181e545
  | 5, 0, 5 => 0x380c846b08281c06063a0554e6030113812a03048302a0b50185c041d0629c806022c02540e0303158e2a07118080c2b503828040926a81cae023814940e0301040dea4801908820650380c041d3729b406060485540e6c01908d6a6a018080c095
  | 5, 0, 6 => 0x18087e093d281c8c060485540e750109812a79018080c7850199c043704a81c06023b82540e0301098eca07160080c2550380c02090aa81c0401048114d8032105c0ca03010dc126251e0880c1d02281cea0217825484171601820a07030942a045
  | 5, 0, 7 => 0x1808020905a80c44060e9fd40e03011f83aa0701808421d53e80c2e0206281c063f049f1478031101892a03030942a0b5010184a0405a81c14090605540617030402aa0301018e80b50b8080c1002280c8417030414984f0112c12a7b050080c095
  | 5, 0, 8 => 0x3000c043704a81c06874314940e220302448a03338080c1d503a14040604a80c04010300140e030100054a4601018120b54200c2e02032a0c06170304140e0a010bc12a03010183a6250380c040941281c06062b20540e800316c2aa030b8089c095
  | 5, 0, 9 => 0x2d118440604a85c0437048114065a4601800a07018083a6f503848040906280c048b04a2940e020483048a2311018127f50380cbe890628f014220307540e230108412a07050184a1551e00c442506281c06021f895414020483016a07030242a885
  | 5, 0, 10 => 0x380cba1f04a82804061282d526030112c12a0716018121553000c04060ea81c0602032494fa03338080ca4801824181554880c040600281c06420324140e03010751ea07018080c8e53e80c04063128f0062604a3540e030107812a030b8dc12155
  | 5, 0, 11 => 0x380d3002032a5c060604855490030109812a2c01018129650185c0c1d0aa85c04060e811498030107812a0701a54044e5039f4060237a8f09e220302547803110249aa07010184a2452400c042f04aa5006020306540e03010ac18a07010dc12205
  | 5, 0, 12 => 0x18080c194e28f006221782540e03010fceca032105c820653e80c2e060aa80c04780626d406020006c5aa034d088120c5038ec123d0228f0440906011406022c02416a072b9080c105018080c094b281c04060e8814a0032e97012a0701974b8995
  | 5, 0, 13 => 0x397c0c8902280c040906189406170101940a030b808124354f80c04060ea93096090a811478220309408a94018089c00505018121505a80c4409061fd40e03010fd3ca3c018884c0950185c044004a80c76091e82d40e2c0104412a9d01808e0065
  | 5, 0, 14 => 0x1809182f00285858020302540e030100400a034a808000c50380c04091828f0068c0300140e0301284b6a0701808e03050380c041104a80cce020483140e0321218a4a031b0242a515038480c090aa8086c090214540e060485448a4c1600896095
  | 5, 0, 15 => 0x380cb41006284804060482d40e03030ac2aa07010185604501018122405a80c2e062b05540e61030242aa0701809441d50197c0c8905a80c4406129fd41402110183aa0701808fc2550380c042112a8000e03010c10780a1102418a03010884a0c5
  | 5, 1, 0 => 0x5300c040652a80c2e090605542e020483008a4f010880c09501808440926a80c044b0ea2940602030ac16a0701809482d5308080c0905a81c060937055546030b818b6a3c050880c2550380c844e08298006020483142c030101812a7201974b8095
  | 5, 1, 1 => 0x4a00c040055a81c84370801140602030d416a0301024dc0b51e0b0440604a80c2e021782540e120104412a03031e02a9b501018f0044daaa806221302540602031e152a070180812a850380cba5c12a81c06065385540e020329c08a07018086e5b5
  | 5, 1, 2 => 0x380cfc090aa81c047e0481140e03588242aa0701884121550380842090228f006b025825528030100054a0757808120c5018080ca705a81c58021b84155c07361080ca030b8084c09501818121556a81c1402030ad558030102418a070102418205
  | 5, 1, 3 => 0x4a8080c00022a500602200014e480030242aa033381812155338080c0902280c04b30300142e460101812ab2018086c095019086e1005a80c0c090a989404060498808a16090080c0955180c2e06082ab006023b82540e03010d09ca2203024087f5
  | 5, 1, 4 => 0x2800c04062da80c04060ead940e5a0304008a0701809421d50380c126f0aa81c04093781140e03270742aa4f5a8080c095018880c250aa80844061281140642110184aa3c018887e09501808fc0905a80c04210482d40e03012d012a034a81800155
  | 5, 1, 5 => 0x19680c1005a9200602049b940e03211049ca031101812b7501808126f05a8284406049fd40e0a0108412a03011383a0b505008440906298006060485540e031b840a8aa30185c6e09523008440604aa0c062203095406024601800a07018251e155
  | 5, 1, 6 => 0x38181215102a50060006055528020003008a07018094425505008440612a80c4e22030254f2030100412aa30185c0c1d50380c841021aaa806b0258254b20301018b6a0701ae0040650b818121502281c58021b8754060204a3c16a3c1101812245
  | 5, 1, 7 => 0x5e00c04060ea81c58023814940e03032ec2aa07019086ea050380d34095d2a50060213001404060488016a07381482a0454a00c042f00280c4e06049fd40eaf030242aa0705174b809503ae4040604aab0060604855478031101856a070180802785
  | 5, 1, 8 => 0x2400c040947a9c806021f96d40e420803008a03381482a0b5011c0a40405aa508c020300149003011383aa035f808960950380c043104a81c06021faf940e03010757aa9f01818121554f8080c09022a50060200801406020316cf4a030b8087e095
  | 5, 1, 9 => 0x905c040604a80c048c0304d40e03510242aa070128812045018085e004e281c0602190254e4030128412a3c0188842095050880c090aa81c0642178414f6030302582a0740008b00950388c04060ea920065d2e02540e2c0104018a070180980095
  | 5, 1, 10 => 0x2600c04c50ea81c0602508954064b0485514a0225824088a50380c040662280c04a20482d406020080138a073a809440950380d860644a81c063b1f82540e032109820a0321040180b50185c040644a81c06c20803140602048316ca50018080c1d5
  | 5, 1, 11 => 0x38b0041d06280c2e02033214c0030115412a94018085e1356380c04090da81c3a0c0a81140e0a0128812a030101812c650380c040047a9c806021b82540e0308030a8aa30185c120c54a0b004060029640602030f94b203010183aa94030002a045
  | 5, 1, 12 => 0x3900c04061f281c04260e8114061d0605416a020e830080b50380c04cd06280d94060499940e03013303aa07018083e095018080c1d65a80c84171b8414f6036501812a07018bc3a155038085e1d02281c06526485540e022932408a03010183a335
  | 5, 1, 13 => 0x380c04d004a80c04526482d40e2c030402aaa30199c0c0950380c7e5b0aa81c06421f96d40e03010199ea0301018320050380c043e06281c06020e83152803010fc00a03010d812ce5018080c1d3d281c06260e8555460303024c4a07018086e255
  | 5, 1, 14 => 0x18080c004e281c06425003140e230102418a4203040080b503a8c060937a80c04260e82d40606048556ca07018084c4953900c043f0ea81c06a10485554603110184aad1018880c2555600c040600281c462203025546034a81800a03010bc3a0b5
  | 5, 1, 15 => 0x38b06e090aa80cba172e0254065a0b81820a000189c0c09401809420905a81c060212af54a0030102418a0301000182a50185c040937a80c0422108254064e0485416a0701809320c501808021d05a8b004060802d40e0301284eca03010fcb60b5
  | 5, 2, 0 => 0x2c80c04090628f006225102540667011c0a4a4c01808965b53e80c2e0227280c04066b26d40ed50102418a07118080c255018080c096a281c0c102a011406066985416a020334c080b52c80c440604a81c14021307540e03210fc20a03690080c005
  | 5, 2, 1 => 0x380db4090aa81c06020884142e020302440ad90185c0c10503848840608280c04066c02d406021b8252ca07278084c095039d4043704a81c064203015406060815016a07160183a1550380c04096ba80cb42203041458021b82416a072300880095
  | 5, 2, 2 => 0x1808120c3d29ec060612855406020483196a4801938121552600dba090aa81c06095e85540e0204af408a0701b70040652400c040616a8b004060e82d4c803010bc00a07018183a1556d80c040604a8183a150202d40e03033342aa07010199a045
  | 5, 2, 3 => 0x1a54045e00281c06064c85540e020326408a0721019400450380c040915281c46060485540602030f816a0701844205450380c7e1d0aa81c06020312540e0a010dc12a03010199a0b54000c2e0604a80c04060ea594ce570101812a073a8080c1d5
  | 5, 2, 4 => 0x380c4c250aa81c0426128114e403010184aa032d0880c1d56f80c0c090aaa74060203075406020304d38a072b974b80950185c04066f2800060604821006420b84018a500181812155038b0040650281c58020490d4780311018b6a03010257a0b5
  | 5, 2, 5 => 0x38480c1d0aa85806021b825406170128812a037001812685018080c9905a80c84065002d40e032b03102a2301018120b50380c840607a858060608151478030b81820a3c018884c1d50380c042506281c14020333540e0301154b6a03010fc3a0b5
  | 5, 2, 6 => 0x19080c1031281cc2060e85540e03211f820a7d01968440650001c060602a12006021b825406021309416a3c018183a8d51e00c44a104a81c58062b05540e03710182aa9401974b80052280c04060ea81c0602088755280301384a4a070500812bd5
  | 5, 2, 7 => 0x380c841037a81c5e090a81140e0301019d0a07050084c255038b0120c0aa81cfa030104540e0301025cea4801809cc0950b00c04060ea80cce42030414060203075caa0701819405450380c040926ab9006023f0014060203001c6a07050080c995
  | 5, 2, 8 => 0x185c04062da98006420304140e2c0109812a2c01024180b57500c040604a8f006221b82540e03048302aa030101800e950181812153d281c4c090a8114c8030101800a0906054080b52600c044b4ca81c06cc04855406060485596a07160085e095
  | 5, 2, 9 => 0x1098120405a9ec14060485540007018181e872018fc121550395c04066f29c806421f82540602048312ca0301330120b5039d4040906298006022702540e033b8242aa0701808ec0c50380c0c0907a9c80602031d94062f0485416a0217824080b5
  | 5, 2, 10 => 0x380c04112b281dda020302540e062b20408a6c0185c040651e00c44060ea85c58020304140e03030942aa07010184a0451e00c440666a81c06024f0314e403010193ca420b81820045018087e0933281c060276095406260485416a0701809d6525
  | 5, 2, 11 => 0x4a00c04a200280c0c564082d406020309416aac018089c0950185c040608281c14260485540e03010fce8a0777008120c5039d4040612a81c06022a8754065a1102418a0721018202054e80c04090628f0062204af5406023b82416a070180802095
  | 5, 2, 12 => 0x185c0c102a281c06062b3c540e031381812a3c018884c255050084c0905a9e40602528314065a110184aa9101818001550b8b0043704a81c040604bc14fa03778080ca072e9703a0451e00c120c46a8f006220326540e8001018b6a3c118880c095
  | 5, 2, 13 => 0x380c84a208299006020304d458060485416a17160080c1d52400c047006281c06023587540e03013cc18a3c018184a8d52400c04cc04a8000602030350065d2e07416a1601808120c50185c043704a9cc06020307540e021302448a0701808b6f25
  | 5, 2, 14 => 0x2400c040612a81c06064f05540e030116012a030b8080c1d50380ce0f60aa81c065d1f96d40e032d10020a03030242a9650101812044b281cea060485540e0203025eaa4801808ee0950380c0c760aa81de8060485540e030109856a4c0180896255
  | 5, 2, 15 => 0x1e00c440906280c04064f02d40e0343971bca07018082809501808440666a8f044260481140e570101820a0751be00c095018fc121505abdc0602258254b4220302408a9d01818121553d80c042104a81c06871b8414ea020302416a0301018ec0b5
  | 5, 3, 0 => 0x3bf0040604a91406060485540e03088242aa4501018120450380822090229c806022a8255f6030101812a0727974b8095018080c0065a80c2e02208194fa030b8080ca940180896fa54f80c0c1d0aa81c140604855406420b81940af9018080c095
  | 5, 3, 1 => 0x38080c0912281cae021b825406021101932a6401809c25257f80c040604a81c06027f0b547803110184aa7b018183ac15050080c0905a81c06023b8014062213024fea79018194a1553c8080ca502281c5802032254780604a3408a0301019fa0b5
  | 5, 3, 2 => 0x380c840682281c06020ebc94780a1109812a48019c00c15501808442612a81c060281825478035a97012a03030251a7f50180a040605a85806060485542c020302408a720180a0209501808220905a80c048c0003140e120101812a03030242b005
  | 5, 3, 3 => 0x18089c095b28f0140604a3542e2c0102418a03010184a8d50395c04060ea81c0ca70a81140e032e970e8a07019086e5b501b280c1d34281c0602030ad4061701018aca94018086e0058280c040600280c0c2b0a82d4e6030102418a61030242a0b5
  | 5, 3, 4 => 0x18086c0984a81c06025f03140e031a4202aa07010d2100453900c04065f280d6a020326540e030141c12a073600c84375018080c0983280c2e0204831406065385416a07210b06e1050380cba3f0ea93014022582540e5a2301820a0701808bc1d5
  | 5, 3, 5 => 0x18880c093fa80c04348402d40e030108412a070180a145b50185c040612a80c42090a82d4ce2c0101812aaa01ad4b80951e1d4440604a81c06422e3794e4030116c18a0701954121551e00c44063b28b004060498940e03210dc20a160180822095
  | 5, 3, 6 => 0x1808440612a9ec060906305498030122c3aa072e8b0b8095039b0065a0329c90002030254070d0101800a0386008120c501c2c040600280d180600055406022a82416a02460180004501909180600281c5802049bd4e403011c0a4a070180860c95
  | 5, 3, 7 => 0x38086e1d02280d9409061a1414021109812a0301018f0cb50b8b00c090aa81c066b048554e40301025e4a03010b8120c58780c0406002974b8090202d490030101992a7301818121550380c040937a81c06022d911506034601800a0701808130e5
  | 5, 3, 8 => 0x18086e1d05aa5006026600140e03032f82aa72019747e095018080c090ca98006021f82552803178002aa94010bc000451e00c4e0604a828040604a35406023582416a030b818121550b8080c090228e406020486d40e570102418a07018dc3a155
  | 5, 3, 9 => 0x380cb60c0aa80c04062d999490030115412a0701908b60c50380c84411ba9c806062d8554e40321018b6aac018080c09501ad4040612a81c04060488153a03011ac12a0311018567f50000c04060ca25006020003140e030108456a750b8080c095
  | 5, 3, 10 => 0x3a8c061104a990060225be9406022d83016a07160080cde503908581006281c06020eaad40e030144418a070187c127c53900c041d06281c06021796d40602032f816a07019703a7c54f818121502280c041e04a2940e03034402aa0757808e0065
  | 5, 3, 11 => 0x38080c098b2c5406020300140e032104018a72019080c1050185c041104a81c580251025406020300228a0701808121a5038080c0989a9315e02030254f6030302624a7b03025820450505c040604a81c06020e8a940e6c0190818a07018084c5b5
  | 5, 3, 12 => 0x38280470292b280c09021a140f180102418a0311084127f50380c041d22281c06060784140e030107486ae401808000c58b80c040600281c06097905540e03011003aa0701968820650388d940604a80c044e04b2d406020003138a0701818ac5b5
  | 5, 3, 13 => 0x18084e0604a9e406020346d40e800302634a5701018120b5018094800062a5006060005540e460101820a07278080c1d50380c041d26a81c06022709540e032f0242aa0701178120451e00c0c0904281e3202270254060204bc816a072b81812155
  | 5, 3, 14 => 0x19080c5b05a9200602060b549003011c0a4a07278080c995052d4040604a81c061d060554060203074cca72018183a1550199cba5c04a80cba3f0482d528750101800a9401808260c5018080c098ea81c0606082dd406022f02416a03011c2380b5
  | 5, 3, 15 => 0x2600d16090aa90858060802d406060005538a94050080c0050101800044e281c06020347d406020e83016a0301024002a50185c045504a81c06022483140e03010999aa030b8086e1050380d84095d281c040604c7940e0301160b6a030316c2a0b5
  | 5, 4, 0 => 0x19080c1005a8f006223814940602380196ca07230080c1d5019080c104b281cea420304140e030316ca8ae40181800155720080c0002281c06029002540e03010043aa07019c09c1550000c04001521b006420302d546034601800a0701908820c5
  | 5, 4, 1 => 0x39b006062a280c04060048d52803010181aa50018080c74501c88040600281c58060815140e030334c2aa0701019a604501808e04e05a81c0602132654e4030102488a00018083c0940388c042604a81c14020e8314d89d019080caa301c840c095
  | 5, 4, 2 => 0x185c04370ea8086e090202d40e0301019b0a9401818261554a0080c1302281c9e020483140e0303040a8aa30185c0c095018080cd305a80c04060482140e03011004aa000380c3e094038288406082a7406420304140e030102450a071b8242a045
  | 5, 4, 3 => 0x3200c04000628f006222f02540e03010180aa7301808e05252600c844b082a8c06171f82540e2c010183aa072e024f8045018880c0933292006020e8314060203094d0a030b8181325503c9074090aa81c0642088414066701019bca031b8242a0b5
  | 5, 4, 4 => 0x380c122a0aa81c0602030f940e02048a808a0701808b03e50380c04580ea80c0c1d0a82d4fa030b8086ea070181892155038080c4902281c06095585540e0204aac08a16019080c10501808120c33281c9e020309540e03010949aa720182418155
  | 5, 4, 5 => 0x380c044e64a80c04062482d40e03011d018a7b018080c2550180812ab05a9c80602031d140617011c0a4a72018084c0950380c052704a92006023813940e421601940a07018080c19503c98040906280cb8093e02d490032101820a72018085e095
  | 5, 4, 6 => 0x70901820545
  | 6, 0, 0 => 0x1c0642032816560301018120b6018080c1d0602d80f2a01018132963900c84020302580007118080c095264a006020302580e03010003a0c60380c040604a71806950b8080c0960001c06021f87540e80019740c0960380c04413801995c3c018880c0966881c06020316d80e030302540156
  | 6, 0, 1 => 0x38080c09021fd80e03030242a7c6038080c093e01187803030242a0b61e0080c090202d80636030242a0b67201c06020302580007018080c995010d80c090202d80e0301024182a60380c040906055806020322c120b60380c84020483180f2c01818121560380c0406130758e4030101812156
  | 6, 0, 2 => 0x260084406048118060203025400b60380da4020302580e030302610156038080c09840118060297818120b60380c0c4e0485580f2e018080c0960380c04062dc9580e03010187e5b60014006020302547807018080c0960380c0426048958068701018120b60180a5a060482d80e03030242a7f6
  | 6, 0, 3 => 0x380c04060ea259a20701809420960380c04e10307580e03011c0a40b60380c0c000805580e0203000200460380c040604cc580e062b0242a0460380c0c090aa2980e0203024088a603c9006021b02580602034c0120b64181c06020483180007018084c25503a8c06021f96d898031101812156
  | 6, 0, 4 => 0x18080c4e0482d8f20701818121561e00c0422030758780705018121563c81c04060481180e0301138120060380c040604ccd80e03010184a1560380c05320307580e03210080c256018080c09059fd87807018087e096018080c093e02d80ea301809420961e00c44060494980e7d01808000c6
  | 6, 0, 5 => 0x3ad404060481180e0301018ac096018080c000802d80e03011c00c5664181c06020309589919018080c0960380c053504831806062b0242a0b6018080c0905a2980e0301019480960382804220302580059018080c095018080c098402d80e03011f8121060380e68020302580e03031582a816
  | 6, 0, 6 => 0x38080c090d81180e0301024184d60001c120c0a81140e0a01018127f63c80c04060482d8780a01018120b6039f406027081980f38018080c09603cdc06020302580e0321018961060381812151e81180e03010183a6860380c0470034d98060203074169b6038b004061b82580e035a81812156
  | 6, 0, 7 => 0x1c062f0485540007010bc1204503cf006020302580622030242ac160380c044b04a2980e0301018133b69d01c0602030258000716008120c51e01c04060489180e03048302a8163e920060604855806029c818120b63201c06021782580e030111c0c0060380c0c090d85580e030101812b76
  | 6, 0, 8 => 0xc0406049e94000701898121550001c04260481140003048302a0b500008120c0202d67c07018080d3d65700c2e020302595407018080c0960000c040604b2d40e4216018121560181812151e82d80ea3018086e0960380cba5c048419280701818001564a01c0406000118e403011c00c096
  | 6, 0, 9 => 0x380cba020316d8060203024d09b60380d2a022f02580003010bc120b5039f40602049b980ea30182418ba63d81c06020307580e03030003a156038080c000e81180e03030242b4260380c0c090ad0580e0301019ac0961e01c0602030ad80f4001808120c603a00060604b0580e03014fc0c096
  | 6, 0, 10 => 0xc84170304140ea301d180c09603a8c0602030f98000301098120b5001c806021f8255a207018080c1d60380c04700309580e03010183b4562600c05440302580e03010183b4369500c04060e82d8842c01018120b6019082e06048418000701808ee0950380c840604855898030112c128a6
  | 6, 0, 11 => 0x1c06062b20540602030003a0b601908040604a5980e03030242a516018080c09a102d806170101812526039d484020302580007018080c255038080c09021459060701818121564181c04060481180e03700080c0962400c04062702580e030315812816a381c06020302580e032e80812ba6
  | 6, 0, 12 => 0x3a8c06021f87580e03618080c1d64a01c065d2e02580e0301018134865180d94060482d80e030312c3a156039f406060005580e03010187d256038080c4b0e81180e03010183b256018080c090a82d95c0701808e05260380c04061f8758064201018120b60380d84020302580e0301074180b6
  | 6, 0, 13 => 0x6c98006020302580e030112c134260380e6a060485580e03014b40c0060380c04094483195c0301018128a603a0006060e85580e0301384120c60380c04060ed299060301018120b60001c14021302549807018080c5b6038b0040604951a9207018080c0964181cea020302580ea301818128d6
  | 6, 0, 14 => 0x382804060485580e0a210080c0960380c043b048f58780301088120c6284900602030259c80701808fc0960380c040604b8d80e0321018200b6018080c4b0e82d80e03a58080c0960380cbe06049518fa0301018000b60380cba5c0487580e03010184c2562828c06020302580e030110012006
  | 6, 0, 15 => 0x4181c14020302580e03015340c25601808120c05a6d80e03030242b1a6018080c09001a18000716018121550381812154081180e7d018089c1d60380c84020882580e0301018134c60380c044e0482da7c94018080c0060001c065d2e07540e0301018125461e00c4406049fd878070180842096
  | 6, 1, 0 => 0x1e00c0422030958980321008960962ca8c06020302580e7d01974b80963201c06020302580e7d01808128f60380d2a020314980e03380181215603818b8090a81180e030101aa0096a781c06020302580e6101818121560380e9c020302580e03010ec0c1d60380c0409061a1806029a818120b6
  | 6, 1, 1 => 0x3818120c0a8118002c01018120b50181812154082d80e03015480c096301f40602030258000701818121555700c04060486d80e032f8080c89603a8c06170302580e0301019a60b60001812150202d40e2c01018b80960380c0c560005580e030101812e960380c0406a8825898030112c12156
  | 6, 1, 2 => 0x2400c04060485589003210080c096572500602030018060238018120b601818b8090a82d80007018080c76501018b8090202d8f607018880c096038b004060483180e030102418c860380c05352582580f54018080c1d60380ea602030258780701974b80962c80c040604c9582c03210080c096
  | 6, 1, 3 => 0x380c12000605580e03030242af160380812000601180e03011dc12c861c81c06020302580602031e0200b66881c06220302580007018fc121553d80c04060480180ea301a1c0c096018080c0905c2580e03aa8080c0960000c040604a5940e03030bc12156038080c2f0481180e0301018129e6
  | 6, 1, 4 => 0x1a1c2e020302595c07ab8080c096689c806020302580e03030742a0b60380c040604d5980e0203074080b69500c04090602d80e1201018125469f01c06022702580e030309812156038080c260481180606048302a0b601018120c0202d80e032e8080c1d60001c0602032794f60701808120c6
  | 6, 1, 5 => 0xcb4220302540ea301818127c6018080c130e82d8009d018080c0950380c040604d6598e0701808120c60382804700302580e031101813256018080c2f0482d80f58018080c0960380c042f048019460301018127a6561f40602030259a20701808120c60380c040604c6d95c07018083a0c6
  | 6, 1, 6 => 0x2628c06220302580e027081812046018080c260482d80e03ae0080c0964a01c0602510258e40301018132563900c04061f8258060203024175b60380c04260480180e48018089c0960180812000602d80ea3018887e096000f006221302540e03015680c0960000c043f0482d40e03011dc0c096
  | 6, 1, 7 => 0x380c048c0307595c07019080c1061e00c4406048558780211018120461e00c84220302580e030101ac00960380c040604d7d94672018087e0960380cba020326580e0301024195e60380c055d0302580e0303025121560380c04090649580e0301025742d6038080c094481180e037081812156
  | 6, 1, 8 => 0x380c040604d8980e8001824181560380c84021b841806020302416a9603c9006020309580e46010181200601808452f0302580ea3018080c25603d840602030258003c01818128d56881c0602030959220701818121565713006024582589807018080c1d62800cba0203025800070180822095
  | 6, 1, 9 => 0x380c04342e07580e0301088e05260380c0c090a9a180e0a010184c0965501c065d2e02580e0203024086860001cc206048554060203025120b601818121505a6d8040604810169b60380d0e02381499063c018880c0960380c84022a82580e03010181363603a1006020e83180079018080ca55
  | 6, 1, 10 => 0x380c040604d9980f65018080c0960380c04340e8318060211018128a60380c043b048318004801808e0065018086c092902d89807018080c9960380c040604b2580e030101813046018080c780e82dac807018080c0960005806020302549003011c00c096018084406049fd80ea301ad40c096
  | 6, 1, 11 => 0x4a01c0602178758060203026d20b603a0006062b02592807018080c5b61e01c06025102580007018194e1553c80c0422030258780a010880c09603da00602031d18980301018129b60380c0c090ab218b207018080c0960380c05670316d80e030329c12156018080c09059a1806021101800106
  | 6, 1, 12 => 0x1e01c076b030258060203025900b69500c0c090a82d88417160080c096038b004060480180e872b8080c0960380c041d5283180ed9018080c5b603d500602048318fa0301018f00b60380cb402030418f60701818121563d81c04060481180e06048002a046b501c06020302580e03010183ac16
  | 6, 1, 13 => 0x3dbc0602030258000701808690856881c0602031d98003c018880c0953d80c04060482d80606048002a0b60101812000202d80e0301088bc0960380c84021b87580e03015b80c1d63900cba0203025adb28018080c0961e00c44700302580e03015b00c1d66881c06060485595c07018183a156
  | 6, 1, 14 => 0x380c05720302580e06258242a0460185c04060485580e03030fc121560380c840604c95ae207018080c096261ec060604855806420b8080c09603dc006020302580e03048302a0b6018080c090599980e0204830080b603a8c0602031d980e03010dc121060380c04700300180e030101812cb6
  | 6, 1, 15 => 0x380c040604dd9906030b8080c0960380eea020302580e03010bc120b603a8c06020327980e6c018080c1d6264a806020302580e030101813746038b004062582580ea3018fc121566880c04060482d80ea3019087e09603dcc06020302595c03010183a0b64a00c052f0300180e030117012de6
  | 6, 2, 0 => 0x2600c0470030018040625824080b6018080c099282d80e0301098120b6018091806048018060211018001d6018080c3f0482d80e84018080ca56039c806021f82580e7d01908043760380c043f0480180e032e8080c25603a1006060e85580e0301025bc0c60380c0c520e85580e02031483a046
  | 6, 2, 1 => 0x380ef4020302580602bc818120b6039f40602030b580003012300c0050001cba5c0481154603010fc120b61e01c06020316d80e03030242b7860380eee020302580e0301230120c60380c04220e83189872018080c0962600c04060480180e032105c0c1060181896090a82d87803110184c096
  | 6, 2, 2 => 0x8281c06020302580e031a0183a1560380c76060485580e021a0183a0460380876060481187807018084c1d60380d94020307590803010183a0b64000c0c090a82d8e603011c00c0960380cb4020307580e03011c0a41560380c04110302580e0321008e0526039f4064e0485580602031483a0b6
  | 6, 2, 3 => 0x2400c040604b2180ed9018086e0960000cba5c0482d40e0301024186f60380c8422030418fa03010880c0063d80c0c090ab0580073018080c0953e80c040604ad980f7d018181215603df006020302580e03010d00ca560380d0e420304180f7b018080c1d60380c852d0304192807018086e096
  | 6, 2, 4 => 0x380c84020803180e03010dc121d60380f04020302580f81018080c0960005c58020302540e03016000c0961e01c060250825898a301808960963e80c044e0482d80e03010889c0960380c040604dfd80e0301018137e60380c04090623d80e0301018008962601c060203095806023c024180b6
  | 6, 2, 5 => 0x3da006021f82580f87018080c0960380f0c020307580007018086e1d50380c0c1d5285580617011c00c096038080c1d5281180f85018080c0960380c040604e118f207018083a0c6039f4065a0101980f5401818121560180868060e82d806021d818120b69f01c06021782580e030160c0c096
  | 6, 2, 6 => 0x1c0602032f940e030101812ce6aa00c04060482d80ef7018080c0960395c840203025b1607018080c0960025006021780140e032e8181215603b6406020307580e03016280c09603e24060203025800030b8080c0950380c04090630580f8801818121564a01c06020307592803010bc12006
  | 6, 2, 7 => 0x1c806020316d40f28018080c1d6038b004060482d92807018080cfa60380c041d0606d80e0301024b60c60380c0c090ae3580602030754a0b63900c04060496d80e0301018138c65701c06090605580e7d018086e0960380c04342587580e03010ec960960380c04b00307580e0604854080b6
  | 6, 2, 8 => 0x380c040604e4180e0301018129660380c0c096f05580e03011c00d3d6038080c096f0119280301018001560380c04060032192803210080c0060027c06060485547807018086e0960197404060482d95c07018085e0960001c06022d83140f8f018080c0960380c0d8e0485580e03011c00c136
  | 6, 2, 9 => 0xc901c06020307580e03868080c0960380c0ca00e855898070181812156039b006020483180e0346018121560380c44060e85580ea301818128960380918060481180e02110183a0460380c848c0302580e03012180c1d65701c0602130258060203024179165700c04090602d80e030114c0c096
  | 6, 2, 10 => 0x180844090003180e030107418156001ec060604b0540e0301018139460380c84020e8318980301018121361e49006220302580e03010183aba60380d2a0203025878a3018880c0960380c04060ea7180e032ecd40c09603e4c06020302590694018080c006688f006220302580e03011040c1d6
  | 6, 2, 11 => 0x380c0596030258980301018133d603a8c06022a82580e03010fc120b61e01c06020307580e0301024200c60380c04360307580e03011c0200c6018080c09ca82d8e4030101812106018080c096f02d8fa48018089c0961e01c06020333580e0a2e8080c0967201c0602030759060701a300c096
  | 6, 2, 12 => 0x380c0470031e180e032d008120c60380cba3b04855806063c0242a0b601018f0090202d80f19018080c1d61e01c060204af580f9701808120c68781c0602030258980301018120b6039f40602033e980e030307610156038080c1d840118060246018120b60180844060e82d87807018884c096
  | 6, 2, 13 => 0xd9406049a14f207018080ca561e01c4602030258f207018183a1563c81c04060e81192807018080d366039f406420103180e57011c00c0960380c040604e6980e0365018127f60380c84060805580e42010182004603e64060203025800070180812f250380d94020483180e030101813986
  | 6, 2, 14 => 0x380c040604c4980e032e970120060380c0c090ab0592807018bc12156038080c096081180f9b018080c0960380c04e10494992807010bc120460380c04707094990607019080c1062601c14020302587807018080c9962600c040604ca580e030113812156018080c1d8402d80e03210089c096
  | 6, 2, 15 => 0x4a01c0602048318f203010183a0b64a1c806020302580e0301018139d639c900602030259280701809980964a00c04700300187807018084c2560b01c0602030258064201018200b62400cba0203025b38030b8080c096018086c0604a6d80e032d0080c2560380c04062b07580e840190804066
  | 6, 3, 0 => 0x380c0409066818060258018120060001c06062d85540007019080c5b50380c04061b87592803010bc120b60380c84370485580ed901808120c6039080437048119b272018080c0960025006020300173e48018080c0960380c040604e7980e7d018089c0060392006023801980e0303024b6156
  | 6, 3, 1 => 0x380d0e860302595c03030242a0b64a00c04061780195407018080c1d60380c0c091685580e03010183a3d603e8c06020302580e02030245a046d101c06020307580e03010243a0c60380c05440307580e03011c03a0c60180812000606d80e03012c0120c60380c0470036858e40301018121d6
  | 6, 3, 2 => 0x190804370482d80fa5018080c0960380c040906691a48030b8080c0964a01c06020309580e6c01818121560001c06020e83140e6c019080c0960380c04062e16d80f2801808120c60380c04060815180e03014fc0c1d65180c2e02030258060203024b60b6001c806020307540e421601812106
  | 6, 3, 3 => 0x380c04097d03180e02030742a0460380c0da80485580e03210183a1561e00cba220302580e42010183a04603a8c06220316d800073600c8406503a8c0602032f980e030101813a7603e980602030258000301018b60b50001c842c030414787b01818121560381812520a81189848018080c096
  | 6, 3, 4 => 0x380c44090605580602030245a0b60380ce0060805580e021102418046b681c06020307580e0238018200460380c040604c5180e03211c00c106039f406026602580e0301218120c60380c04062d8318fa030101812cb6018880c090005580e03016a40c096038b0040604949804220302400046
  | 6, 3, 5 => 0x101812520202d80007019080c1055501c06020326580e0301024189c63600c04060482d80e03016a80c10603a8c06022d83180e0301104120c603c5406020302580e03010d8b8096519c806020316d8060203024009c6039f406023803180f6801974b80960380c0c0908055898030101813a16
  | 6, 3, 6 => 0x3a1006023801980e03048302a7c61e01c06260485580e0365018121561e01c04260481180eca0101812046039f406023b82587872018080c0967201c0602048318f60301018127f60380cb40604855a2e07018080c0960396804060481180e03010885e0960181812520a82d8000301018009c5
  | 6, 3, 7 => 0x3c64fa020302580ea3018ec0c0963627406020302580e03010884c096039f40642030558060203024200b60180844090602d8060238018200b603eac06020302580ea301808e05260380c043704951800e4018080c0051e01c06020483180602030742a0b60380c04360483180642010183a0b6
  | 6, 3, 8 => 0x4e80c04060484180e0301098127f60380c048c0300180e03016b40c09601818128d0a82d8780301098120b603c9100020302580e0301075120c60196804060482d80602030741651603a8d00020302580e03010198a1d61e13006220302580e7d018080c25603c6406020483180fac0181812156
  | 6, 3, 9 => 0x380c04a40483180e0a01018121064a01c06060485580e03010183a5460380c84020328180e03210081243603a00040604c9580e030101812f260001c06370485547807018080c2560001c0437048114fa03210080c0b60380c05af0302580e7d0197c040667201c060203095b5c07018080c096
  | 6, 3, 10 => 0x4a01cea020302580e03380183a1561e01c14021302580e02380183a0460380d60060485580e0258018120460380c84b00302580e032e970120b60380c04099b031a6e72018080c0960380c05b103025b6007018080c09603b6406060485580e0301158120c603a8c060204bc98060204830168a6
  | 6, 3, 11 => 0x1c06060e85540e0321018ac1562600c044b0484180f2801818121560380c05aa030759280301018120b60385c58020302580e03048303615603808120c0d81180e03011c00ca562600c040604a3580e03030242bb260000c04370482d4c807018080c1d60380c0c090e85580094018080c135
  | 6, 3, 12 => 0x3201c0602033e980e0301018124965501c06020483180e0303025f41560180960060482d80e0203025f404603a8c065d1f82580e03016cc0c0960380c054404831b440301018120060001c065c049f140e03010ec125260380cba0604c959b20301018120b6019742e020302580e7d018080c546
  | 6, 3, 13 => 0x380c8441030258900301018121064a49006020300180e7d019c00c1564a01c06021780180e87160080c096038880c090a811928a3018080c00601808120c0d82d80e03010183a9e6001c806020483140e034301812156038090c060481180e03212180c096018080c090e82d80602380183a0b6
  | 6, 3, 14 => 0x1c0602048a940e020302574046039f40602d501980ea301a300c09603a8c06220307580e03030242a9c64a01c14020302580e2c010880c096038080c090227180003010183a0b503a8c06062d85580e032081812156c901c06060485580ea3019080c5b6c901c04060481180007018080c495
  | 6, 3, 15 => 0x380c04060ec6d80e7d018080c8160380c6c06048558060203025f40b6038086c0604811ada0701808120c67201c060604855b6807018080c0967201c04060481180007019088206503808120c0a81180e0321024181560380c04340322580e4201024180460380c04060832580e030302574156
  | 6, 4, 0 => 0x2600c2e020302580e0a01018121d65501c06020309580fb5018080c1d6018880c090a82d8042203024080b60380c04b02582580ea3018083a0c60380d0e020302580e03014b40c096018090c060482d80e03010244a0c60380d34020302580e72018080c5b61e01c06060485594672018080c1d6
  | 6, 4, 1 => 0x3c640606048559460301018b60b60180882060482d80e03016e00c096c900c04060482d80e03011c00ca063e920064201019b6e07018080c0960380c052f0302580e0301019fc0964f81c06060485580e03010bc12156db01c0602030258fa03011c00c0b603c9006020e83180e03210085e096
  | 6, 4, 2 => 0x1e01cea02030258064201024180b60380d84020483180e03ae0080c1d60001c1402030754060203025740b62625006022582580e030101a600960380cbe020483180e03dd0080c09603ee406020307587807018080c766018080c0905a7180007018084a0c50380c055a0307580e030113812c86
  | 6, 4, 3 => 0x1e00c04060482d8060604854167f64181c06021782580e03910080c0960380c040652a2580e03de0080c0960380c04062b15180f2c018080c0960380c0426048559c80301018120b60380f76020302580e03210084c0960380c0c1d4485588a0301018121d601808120c0a82d80e020307512046
  | 6, 4, 4 => 0x8c80c04060482d80f24019080c1062600c044b048758f6070181812c161e00c44060484189803012c0960960380c04221f82580e0301018965b603a8c06420304180045018080c1d50380c044b04be980e0301018127f6039b006020300180e0301018127c60380f7a020307580e030101813236
  | 6, 4, 5 => 0x6c92006020302580e030101b820960380c0c09e005580e03030266c156001300602258754060203075120b60380c0c560485580e02031581204603efc06020302580e0301018128a60380ce0062b05592848018080c0962600c042203025a4803010d8120b64181c06021302580fbe018080c096
  | 6, 4, 6 => 0x380c0c099d85580e03030dc121560380c04060eb2580e02030dc120460380f84020302580e572e8080c0960380c05390302580f68018080c5b60380c04062b205898030112c12fa62400c04060487580e0301024185465701c065d2e0258000701808124d503a8c060604b05806420b8080c106
  | 6, 4, 7 => 0x2600c0406000418c80701808120c60380e88060485580e033802418156018080c1d059a180ea3019086e09603808e0090601180602030266c0b63200c04060480192954018080c0063200c04700300180048018080c1d50380c040604f11b8607018080c096018080c560482d8987d0180896096
  | 6, 4, 8 => 0x261e406020302580fc6018080c0960001c06090605555c0301024181b61e1300602258258000301018126653c80c0422030758007201818121550380c0cdd0485580064018080c0055501c06060485580e03e28080c0965501c040604811b44070181812156038080c091e811b44070101812046
  | 6, 4, 9 => 0x3c9006020486d8060238024180b6039f406020332580e42030242a046e381c06020302580e032e808b81d63d81c06060e85589003011040c0960380c04090620580602030dc120b63e920060238019928032e8080c006019082e021b82587894018880c0960380c04370480180e6c01808d6096
  | 6, 4, 10 => 0x380c0c091285580e02030244a046038b004060485580e03011ac1210603ca80602030759540301018120b6018080c091e82dada070181812156d100c04060482d898035a8080c0960380c044b04cd980e03010ec127c603ed40602034d980602a2018120b65301c0602030258e40301018b8096
  | 6, 4, 11 => 0x1c0406128114060203358120b60001c0602031d140e032e8083a0c603a8c06220483180ed901808aa09603a10040604b2180f24018183a1561c81c0602048318000301024180b503f200602030258780311018121d65180c44060480187848018080c09603a8c06060e85580ea3019080c1d6
  | 6, 4, 12 => 0x380eb8022e0259467201808120c60101812150202d80e72018080c1d6019080c090a82d806420b8080c1d6210080c090202d8000701808020954181c58020302580e032f818121560397c0406048118003c018880c1d50380c0406159fd80007018184a1553900c04060483195d92018080c096
  | 6, 4, 13 => 0x5501c14020302580e0301018b82560380c04062d82d94603010183a0b6018080c091282d89894018080c00603a8c06ca0302595c03010d80c0960185c04060484180fb501808120c64a00c048c0300180e0301018122a6b680c04060482d80e03010181215603a8c065a0302580e03210080c096
  | 6, 4, 14 => 0x197c04060482d8065a0b8080c0964181c06020302580e032e9080c1060181812150594580003010184a0b50380eb802048318040604810165161e1f40622030258000705008120c50000c2e02030414060203728120b601b8004060482d8075c01018120060380f920203025a4803010183a0b6
  | 6, 4, 15 => 0x3d84060204831ada0701808960960380c04060027180e030101813cc62601c06020e83180e7d01808aa0960380c0441030018fa032105c040660380c0c093885580e031d8242a3d60380c043f048558980301018001d60380c84021f82580e03e58080c0960380c04061283180e03012180c006
  | 6, 5, 0 => 0x39c00c090a81180e0301040182d601a1cce02030258065a010880c0960380c76060e85580e0301024189b603a0006020307580007050080c25503a8c06020491187919018880c09603c900602258759c807018080c0065513006022582580e0a01018122560380c0c090a95180e0203024a8046
  | 6, 5, 1 => 0x380f54060485580f68018080c1d64a00c2e020302580e02d5018120462601c0642030418060203024a80b6261f406020300180e12018080c0960380c0421049fd800030b8086e0950380c040604a4180e0301018126563201c0606048558c80701018120461e00c04221302580fcd0181812156
  | 6, 5, 2 => 0x1808120c059a180e0301018131a60380c0c090aa0580e0203025020460380c8402032259b2030b8080c0960012006020483140e034a8080c1060380cd2020302580e030101813ce60384884020302580e0301018124d60380c040906325ada4c018089609603a8c06b00302580e2c011c00c096
  | 6, 5, 3 => 0x398404060485580e0301018ac0063d80c0c090005580e03017440c0960180b54060482d95da2018080c0960380fa0020302580e032e888b80960380c05cf030258c80301018120b60185c04060487580670030242a0b6011c00c090202d8e67d018080c0960380d0e5d2e0258780301018128d6
  | 6, 5, 4 => 0x380cba5c049f1ad050018080c09603f5006020302580f40018080c0960380c04370482d8060203025020b60380c04063c041ba607018080c0960380cba060e85580e5d010183a0463d81c0609060558000701808b00950380c058a03075ba407018080c0960000c0c090a82d400030b8080c1d5
  | 6, 5, 5 => 0x3e80c2e02030259543c018880c09603c9006090605580fb5018181215603a8c06090605594603010181266603a8c06420483192807018080d3d60380ed6020307580f2a01808120c64a01c06023814994672018181215603a8c060604ae994672019080c0960380c04110495180e03ea8080c096
  | 6, 5, 6 => 0x1f4061701019406420b808120c60380eb8060485580e0301024000c603a8c06021782580f5c01018120460380c040604bc58000705018121550380c0470000319640301018120b60197404060e82d80007018ec123d5000f00622048315460311018120b60180844090606d80e032e9680c096
  | 6, 5, 7 => 0x2601c04060e811b6a0301018120b601808440604be980ea3018084c09603a8c06060ea259460301024180b66881c06021302580e03010183a0b60b00c040604951878030b8080c0960380c0d600485580e03210080cc860380c041d060b580e03010194e1560380c040604d6d80e7201808120c6
  | 6, 5, 8 => 0x3f5c06020302580e032ead4b80960002804060482d72403010880c0964a00cb4020300180e034a8080c1d60380c0409067598c84c018089609603c900602031d18780311018122560382804062e02580f57018080c1d69200c04090602d80ea3018080c7460380c04010302589807018183a156
  | 6, 5, 9 => 0x380c040604a2580e03030242a9b60380c04860494980e0203024089b60380c0406ec07580e03011c00c8960380c0470431498980301024000c65701c0602508258004c0192c12155000f00622030954004c0112c12045039f406020304d80e03015340c09601d7004060482d80e030101812a96
  | 6, 5, 10 => 0x2600c04060e82d87803010880c096039f40602060b580003010d8125150380c05320302580007090080c095ec81c06020302580e03010183b29603a0006220302580e7d01808e05260001c04060489140ea301818ac0967200c04220302580e0a01018120c60001c065f0322540e03010403a0c6
  | 6, 5, 11 => 0x199c84020302580e03010d8125261e01c06023814980e0301018560960012006060485540e032eac00c0960380c76090605580e030176c0c09603a0006020483180e0303025921560380c04063c07580e0203025920460380c040604f6992207018080c0960190804060498980e6c019080c106
  | 6, 5, 12 => 0x380fba02030259a20701d100c0960393cba020302580e03010189625603da006020483180007018080c2b5b41c806020302580e0301018126862600c04e1030258060203024169b6018181215059a18040604810166860380d0e020337980fdc018080c1d6039f406950101988a07018080c1d6
  | 6, 5, 13 => 0x39f40602031e180e032ea180c0960380cba5c0485580e5d01170120460380cba422e0258060203778120b63d81c0c090a8118060203025920b63c80c040604a7180617010186e0960380c0c1d0ab05a7c07018080c1d60380c044e0484180e0321008126f62601c0602258758900301018b8096
  | 6, 5, 14 => 0x39f406420113980e5d0102418046da92006020302580602031e0129b60000c2e020483140e48018080c1d62600c0406049a180f2a018181215603a8c065d0316d92807018083a0c60380c0470033218c003210080c0962400c04060483180e0301018f09c603e7006020302595c07018086e096
  | 6, 5, 15 => 0x1974045c0482d8841701018120460000c04063c26d4c807018080c0063d81c06020302580e0303024001560380c044703041878035a8080c0960380ce0060005580e03210dc1210603808e0060001180e030177c0c0963d80c0c090a82d8003c11018120450380c04090d8b580e032e82418156
  | 6, 6, 0 => 0xd100c04220302580e0301018134564a01c06420304194603030242a0b64a1f406020300180e0301018134365180c84060482d80007019086e1055701cd8020302580e03011600c0960380c04060499980e0303025ec1562601c9e020302580e720181812156b881c060604855806420b81812156
  | 6, 6, 1 => 0x390804060488180007018084209503abc06020302592807018089c09603e9806020307580e032e8080c74603b640642030418065d01024180b66381c060203025a4803030242a0b64a00c0406002718780311018b80960380c04090983180f87018080c25603a8c06022c02595403010880c096
  | 6, 6, 2 => 0x1e00c4406048318000301018126250380c05e0030258c84c018080c00603b640602270258987b018080c0960380c045804c958980303024001560380c04090602d80667011c00c096260080c090001187894018080c0060000c4406049fd40e03010267a0c601808e0060002d806020302416cb6
  | 6, 6, 3 => 0x571300602030758060211018122560380d2a020483180003338080c0950380d8602030258780701a300c0961e01c0622030759a207018087e09601a5404060480180e030101820a56039f406020e83180e0301018135e62601c0609060558980701024180460380c0c100e85580e02030403a046
  | 6, 6, 4 => 0x1e00eb822030258003c050880c0951e01c06020e83180007018089c1d5038ec0c090a81180003010880c25503a0006420302580e0301018134a60000d2a020300140ea301818125460380c048c1782580f240192c121560380c05790302580e03010880c5b60380c041d062e980e0301138121d6
  | 6, 6, 5 => 0x380c040604de180007019680c1050185c04060495193e03010181215603a4c06020302580e03010184a0b62600c04090602d80e030b8080c106018080c100e82d8000701808126f50380e8c020307580e030102419296b292006020302580e0a01018120060380c043f04c9580fb5018080c006
  | 6, 6, 6 => 0x7201c0642030419000301018120b601b2804060e82d80e03011049c0960018006020302540e03c1818121560380c04470307580e03210080cde603f70fa020302580e7d01808e04e69200c044b0482d80e030101bc20960380c0478048318000701808128f5039f406420304180f680181812156
  | 6, 6, 7 => 0x9f01c06020483180e03014bc0c106b400c04060482d8f6030101812c160382804062582592807018183a1564a01c04060e81180f7d018080c0969f01c06026602580e03438080c1061e01c06420304180e03010ec0c0960380c040604f8980e03010183a8d65500d6a02030258063b030242a0b6
  | 6, 6, 8 => 0x3a8c065d0307580f5401808e0066039745802030259280301024000c6e181c06020316db6a73018080c0960380cb40220025b160701818121560380c2e021b82580e03010d8128a6039740c090a811800030b818121550380c120c0ab058001701018120450380c84025102587807018089c096
  | 6, 6, 9 => 0x380c0406003258000701018122054a00c04060e82d80e7d01808680660025006020003140e4801808120c60380c04060ea958061701018b809603da0073503025928070180812ab60380ed6060485580f6b01018120464181c06025102580e7d018088e066c280c04060482d80e031d92c12156
  | 6, 6, 10 => 0x380ce0092905580e0238024a40460185c04060483180e0301027420c60380d0e021b825806ca010181268603f9006020307580007578080c095019740c090a82d8ba0203024080b60380c040604f8d80e030302426156038080c09098119280701808122a603e20060203025800ac018080c095
  | 6, 6, 11 => 0x2655006020302580e030102436ba60380c0c090a82d80e030b8080c1d601dac04060482d92803013840c09603a8c075c0302580e03010886e0960380c04060e92580e03048305a15603f9406020302580e02048305a0465701c060266025806020302416ce60380c0c099e8558c80701808e0526
  | 6, 6, 12 => 0x3cac06020307580e03030242b9460380c040604f9980e03210186e1062601c58020302580e034a8181215603a5404060481180e7d018080ca5603d5c06060485580e7d018183a1560380c04b30302589807030242a046d29c806020302580f9f018080c0960001c06702905540007011c0a4045
  | 6, 6, 13 => 0x380d0e020307580e03014b40c1d60380c040604e55ada0701809160961e01c06060e85580e0304840181561e01c04060e81180e0204840180460380c84090803180602048305a0b60380c047003379bce07018080c0960380c040645875806020302416966018080c099e82d8060238024a40b6
  | 6, 6, 14 => 0x5713006020483180e03012300c0963e80c04060e82d80e03010880c1d60380c052f0307589803030242a0b6260080c090202d807e901018120b60000c04702902d40e0301018b61561e01c06220483180e03210080c5b60380c04210302580e03030242b296018080c09f402d80e03cb01812156
  | 6, 6, 15 => 0x3f7006060485580e8401808120c6039f406422081980e03031e012156038080c780481180e032f8083a0c601a5404060482d80e03010bc121060380fd602030258e4030101812526018080c1d05a7195c07018080c256039f406170101980fea018080c096ab80c04060482d8000701908200c5
  | 6, 7, 0 => 0x2601c044b0481180e7d01a1c040660382804060482d80e03010189c1d6039b006420101980e03010d0b80960390858020304180e03010183a7f60380c04060e9f180e0301098121061e00c04060e82d8060204840180b603ed4060238149806021b0183a0b61e01c0602031258000a010880c095
  | 6, 7, 1 => 0xee00c04060482d80e0301024188d60380c040604a3d806ca01024180b60380c0c560e85580e032e808760960380c0c090ac4980e03010183a8a6039f406029781980e06048558204601808e0063c02da7c0701818121560380c0406049bd89803010880c1d62601c064b0485587807018880c256
  | 6, 7, 2 => 0x3a8c065d2e02580e03013ac0c0961e01c1402030759280701824181560000c044b04a294060211018129b64a01c04090601180ed9019040c0960380c0409063c980e03210080c1063225006020300187807018084a0c64a00c0c09000559280203024000460380c0c560484180e03010d0120c6
  | 6, 7, 3 => 0x380c0c09d085580e02030274204603a8c065d0483180e035a8080c1d60390858021b82594672019740c0964a01c0602178258060604855820b63028c060203025b360301018120b69f00c04060482d80e5a230080c096002500606000554009401018000450392006060485580e2301018127f6
  | 6, 7, 4 => 0x1c041d0601140e0321018205464a01c060213025946032105c0c0964a00c04090602d8780701ac00c0960380c04095283180e03030742a3d64a00c04062e00180e03f60080c0960380c0c3a048558780301018126860380c121d06055806021b018126865600c040604b2180e020487418046
  | 6, 7, 5 => 0x4a00c04060003180e03010dc121560380c84021b8259280701808020960380c056e0302587807278080c0961e01c0602049358fa48018080c1d603fb406020302580e03010bc121d60380c04060e86d80e0301024a4c96261e406020307580e03011c0a4c960380c04700316d800070187418155
  | 6, 7, 6 => 0x380c043f0496d8000301074180b54181c06021b825878071101812046039f406090605580fee018080c0960390858020307580e06048402a046039080c090801180e0301098121d60380c2e02048318060204874180b65301c06020307580007018085e1d55701c0602031d98000701808a4c95
  | 6, 7, 7 => 0x380c0c100aa058787b018080c0960001c06021f96d40e03010183b4260380c043404b2580e032f8183a1560397c04060e81180e03048317415603808120c5d01195c4c0181812156039b006023801980007210182004501dd42e020302580007018084c1d5038b004060484180e03014b4b8096
  | 6, 7, 8 => 0x380c04060e85580e03a31080c0960380d0e020483180e03014b4120c60380c0406d402580602111c00c0060380c84020307580e034d008120c60380c042f04a7187807018241815603a1006060485580602d4818120b61e01c0409060118000701938121550001c58020304140e7d018085e096
  | 6, 7, 9 => 0xc040604ad940e0301025400c60380c045c049f180e7d018084c0963e80c04090602d80e0301088120c60380c052f0483180e03011c00c106018086c5c0482d80e03013f8120c60380c84062e04180606048402a0b60101812100202d8064203024200b60380e8c060485580f460101812046
  | 6, 7, 10 => 0x380c8e0604855a7c48018080c096038088e060481180e03010183a51603c9100060485580e0301000182d60197c04060e82d80e03f78080c0964181c06020307580f97018080c0960199cba020302580ea3400181215601808120c5d02d8000321018200b51e01c06021782580e0311018127f6
  | 6, 7, 11 => 0x380f5e060485580e03030251a1560380c0409061f187807018084c096038080c09468118780301024180b64200c04060482d806021b024180b60000c044e0482d40e0301004129c60388c060203025806ca030242a0b60380cb4020302580e0321018200c6650080c090202d878034a8880c096
  | 6, 7, 12 => 0x3eb00602030258060203024008a60380c84022081992807030242a0460380c04f80302580e03030742a5465501c06b00302580e03010fc121061e01c06061285580f7b018080c0961e01c0406128118074601018120b60380c68060485580e021a018120460380c0409061fd80e030101813f06
  | 6, 7, 13 => 0x380c0535030758060223818120b65501c9e020302580e0301000200c65713006022582580fb5018089c0964a01c58020302580e032b024181560380c0c09f885580e0301024188a61e01c14220302580e030302420546018080cd30482d80e03010880c2560001c58021b8254980301088120c6
  | 6, 7, 14 => 0x4a00c0c090a82d9280203024080b60380c0406129fd80e03030254a156038080c095281187803010184a0b63c81c0602048318780705008120c60380d6a022e02580e06048742a0460180868060482d80e030159c0c096038280406049498000701818205450028c0617030254000301019a60b5
  | 6, 7, 15 => 0x380c05f40302580e030101be61d603c92a8020302580e032e97012de603a00063b0302580e030101813f260001c58020307540e035a808120c603a8ea8020302580e03030742a8160380c76092905580e030107418c9603a8c076b0302580007030742a0454a01c06020302580e2c01018121d6
  | 6, 8, 0 => 0x380c040604ec980e03010187c0969f01c06020300180e03010d0960960380c0470030758060203026380b60380c0c5c0e85580e03012c00c096038080c5c0e81180e030b818121561e01c07440302580e17010181204601818121d0a82d8040604874080b65180cba060482d80e03013840c106
  | 6, 8, 1 => 0x38080c1d0601180ed9018087e0960001c0602030f940ff8018080c0960001c06020307540e03210080c5660380c05f7030258060203027ec0b60380d7e02030258fa4801808120c60000c0c1d0a82d4000203074080b50001c06020333552807018087e0960380c04060efd587807050080c256
  | 6, 8, 2 => 0x380a5a060481180048018089c0950380c0470033e995407018084c0960390858020483187807030242a046039f406060aa058900301018125265601c06020302580e030101813f9603a8c06950302580e030322c121564a01c0602000318c803013840c09603cac06060485580e030307418156
  | 6, 8, 3 => 0x380ff80203025b6e0701818121560380c040604fed8fa03030242a0b60380c44060485580e03010185e1d60380e5e060485580e0297818120461e01c58020302580e03012180c0960380ff4060485580e03010fc121d6018080c5c0e82d80e0343818121560380e5a060485580e870101812046
  | 6, 8, 4 => 0x38080c095001180e03dc01812156
  | 7, 0, 0 => 0xc04220302416c001e01c06020302580007018086c0604b01c065d0101812de70380c04220317012e007201c0602030258000701808120c0ab0000e0321008120c60001c06020302574c3c0380c047003025c0e030101812151eb8000e0301018129c65701c06020302400e0003a8c06020316d8000701808820604b0032407018080c096
  | 7, 0, 1 => 0x6880e030101812c000380c0544030258000701808e00906301c064201018125470001c0602030266cc000380c04062b02580e03ae008440604b8f00e03010184c09703c9006020302420e075180c040604841c0007018080c1d44b2b80e0301018960970380c04220302418e0003c640602030258980701974040604b81c0602030243a897
  | 7, 0, 2 => 0x1d4603010183ac000380c04060489580e0301018121540b802da07018080c09603c900602030243ae073e80c040604b21c000701018121502301d460301018121d70001c0642030242ac000390804060481180ed95180c040604b800000701808120c500000e4030101812a9403c90060203025c00aa0380c040604b2500ea3018080c097
  | 7, 0, 3 => 0x688f00e030101812e00018080c090594580e03014bc0c0900381c065d01018121070380c0406048302ae0701908040604831c000301018121505b000064201018120b65701c06020302416e000380cbe0203025800000380c040612a81c060203170121575701c0602030267ae070190804062e025c00079200c04060eb01e4928018080c097
  | 7, 0, 4 => 0x3c900602030266ce000380c040604a05800000380c0c090aaa500e032e8080c0970001c0602d501812d3e5701c060203025c00640380c040604b0000e0338018121560001c04700302408c4c0380c040604841cc80701808e00604b8000e0301018125460380c04060494816e3c03c90060203025c78075180c040604bab80e030101813297
  | 7, 0, 5 => 0x2601c0602030243ae4c0380c04b003025c000701d70040604b01cfa032e8080c0970001e48030102418c0003ed4060203025800075180c04090631312807018080c0970028ce4030101812c940380c048c03025c0fb501808e00604b8000e032e8080c1d60001d46031101812c000000c04060482d40e032e8080c090eb800060238018120b6
  | 7, 0, 6 => 0x1c06020302592c07018080c4b04855c0e03210080c4b04b81c0695010880c0970380c04700302592e4c039f4060203025c0e6c018080c090838000e0301018129b60000098030112c12a4c0380c040604be9d5c07018080c092938009807018080c1d60380c0406048002ae0701908040604801c780701974040604bdb40f24018080c097
  | 7, 0, 7 => 0x1c06020302400c000380c047003001800001e00c440604a8000e032e808120c60001e4803030242ac0701808e00604801c00075180c0c090ab2a80e032e8080c0970001d46032101812c0003ca80602030258000701974045c04b000f607018181215603a000602030242ae00018080c09059a18784c0380c040604b8000048018080c095
  | 7, 0, 8 => 0x380c04060485416e070190804060482dc0fb59200c040604b800980701808120c60001c0602030403acae0380c042203025c004c018080c090032a89807018080c09703a8c06020302418eae0380c040645825c0124018080c0905b001460301018120b603a8c06020317012e940380c040604841c00073900c040604b00006420b8080c096
  | 7, 0, 9 => 0x1c076b0101812c000380cba0604855800072e8080c0902300000030b8080c095002500e03010183ac940380c040604875c7807018080c09083b900e0301018121070380c042203024a4e0003da006020302580e0301018120b28b81cfa030101812107b69300e030101812e000380c760604855800074000c040604b0000f240180896096
  | 7, 0, 10 => 0x1300e03030242ac002601c040604811800000380c04702928000e0301018120b60001c0602048305ac073e80c040604875cc84c0380c040604b8000e0301018133d61e2500e030101812e000380c04700494980e03011c00c0905b800065d01018120b603b64fa030101812e000380c04060484d92807018080c094e3a500e7d018080c097
  | 7, 0, 11 => 0x1fb8030101812c000380c04063c02580e7d01808820604b800980301018120b60001c06020302652c001e01c0602030758000701808121006301e480301018120075701c0602030242ae07519c8060203025d5c0701908040604b8f00e0301018121d703a8c06020302400e000380d2a020302580007ab80c040604b0000e7d018080c1d6
  | 7, 0, 12 => 0x1c06020302742cae0380c047003025c0e0301018120b3438000094018080c0050001c90030101812c07b4490060203025c00940380c040906301ed0a3018080c0970025006020302400c000380c0c090ab058013e0380c040604b000980701808960960380c0406049482ae0701908040604949c78073e80c040604b81d46030101896097
  | 7, 0, 13 => 0x380c04062e02420e000380cbe02030759543c0380c040604b8000e030102418ba60380c84170101812e000001c064203041400ae2600c040604b0007807018880c0960001cfa030102418c000380c0c0908055800070101812100230000e0321018121060380cba020302400e000001c06020e83140f54018080c090038000e03010243a0c6
  | 7, 0, 14 => 0x322500e030101812e0001b2804060482d80007018088e0604b01c060211018121571e01c0602030244ae0701908042203025c9807018080c0900381c0687210080c0970380c04060484018e00018080c090802d8000701d18040604b01e480301018120b7000f00e030102418c075180c04060482dc00074200c040604b0000007018089c095
  | 7, 0, 15 => 0x380c04062e0243ae940380c040604831c00000380c0c1d0aa8000007010183a0450025006020302416c000380c040604a958000701818121d0ab0000e02030243a0460001d46032e81812c940380c04062e025c0f6801974040604b80128070181812156002500e020302408c001e01c0602030958000701808680604b0000e0301018128d6
  | 7, 1, 0 => 0x1c06870101812c000380c052d0302580e7d018080c5c04b80078070181812156000f00e020302408cd15701c060203025c0e0301088e00604b8000f2b018080c0960001c06020307418c0701a1c047003025c0000018080c1d05a81c0602030243a0c70001cfa03030242ac000380c04062e075800070185c040604b0000602030243a0b6
  | 7, 1, 1 => 0x3a8c060203024a4e002600c04220302580e03210080c090ab8f00e0301018120c70001c060203024fec07da9f4060203025c0007018080c093e3000780301018120b60000c04360302416c3c0380c04062e025c0e7d018080c090638000e030101812a06001f406020302416c000380c042203025800070180a5e0604b01c065d01018120b7
  | 7, 1, 2 => 0x4a01c06020302400e003e92006020302580007018080c090db00000070182418155000000e020483008a000380c0c090a8f58000701ad4040604b01c06020312c12107001e40e030101812c001e01c1402030259060701908040604b81c065a01018120072601c06020302416e000380c0406000418000701818ac090ab0000e0301018128a6
  | 7, 1, 3 => 0x380c0406258243ae073e80c040604801c00830380c040604b0000e0301018121560001c06420101812c940380c040625825c0007018080c000eb0000e0301018134260380c0470030242ae0701908047003025d5c0701974040604b8000007018084c0950000006020483016a0003908580203025800940380c04060030000007018085e095
  | 7, 1, 4 => 0x4060481016a000380c0470030258000701818b8090ab0000e0203170120460001c06060485502c3c0380c040625825c000003818121502281cfa0301018960970001c06029a81812c07018080c090802dc7807018080c0900381e4803010880c09703a8c06021101812eae2601c060203025c0007018080c4b0eb0000e7d018080c006
  | 7, 1, 5 => 0x3a8c06420101812e079200c040604d09c0e032e808440604b81c0602383840c0970380d0e5d0101812e7b0380c040604855c0007018080c1d05b000060203024180b60380c04060487416e000380c040900031800000380c043f04a800060203170120b64a01c06020302416e000380c0c09060558000701018120c0230000003030242a0b5
  | 7, 1, 6 => 0x380cbab50101812e079200c053503025c980701808440604b8000e0301018126860000c04060482d36c3c0380c04060482de7c940380c040604b8007803010880c0960380cba0203024f8e079200c040604855c0e7d018080c0905b8000e03010181289603c9006420101812eae0380c040604841c000701809c20604b01d46030101812157
  | 7, 1, 7 => 0x380c04062e02400e006881c060203025800ae0380c04060eb01cfa48018080c097004a806020302416c079200c047003025c0ea301808e00604bab80e0301018121d7001ec0e030101812c000380c0c0900055800070101812000231300e0301018128a70380c043b030242af3e039f4060203025c0007018080c096432b92807018080c097
  | 7, 1, 8 => 0xe032e97012a00018080c4b0482d800074200c04060eb2b87807018080c0970001d0003030242ac000380c040629075800075180c043f04b01c065d01018121570380c04060480018e0701974840203025c00070181896090ab0000e020312c120460001c0602030264ac000380c04090602d8000301018120005b2500e030101812527
  | 7, 1, 9 => 0x1c04060481016cae0380c054403025c000701974040604b01c065d011c00c0970001c0602030754ac0003d5006020302580e0301018121d52b8f00e0301018125270001c06021a0183ac000380c043b0302580e03010880c090839300e0301018121572601c06420101812e070180a5a0604841c00073e80c044e04b01cfa030101812527
  | 7, 1, 10 => 0x3a8c0602030264ae075180c04061f825c0e0301018120c05b8009807018080c0960001c06024601812c000380c0422030759a2075180c040604b9300e03011c00c0970001c060203025bcc0701808440604875edaae0380c040604b81c060203170120b7002b80e030102418c940380c042203025c0e0301018121560b8000e03030242a0b6
  | 7, 1, 11 => 0x2b80e03030242ac000380c040604b05800940380c042f04b0f00e0301018127f70380c04060482d36e078c80c042203025c00790380c04060eb01cfa03010189c0970001c06420101820c3c0380c042203025c0e030101812100ab81c064201018121070000c04063c02416c000380c04060ec2180e7d01808440604b81c0602030243b087
  | 7, 1, 12 => 0x3c90065d0101812e07018080c090e855d5c07018080c0906381c064201018121d703a8c065d0101812e00039b0060203025906940380c040604b8015c0301018120b60001c0602030245ac076c80c840203025d5c07018080c5c04ba500e0301018121574a01c06420101812e000001c06020316d4000701908043704b0000e0301018125b6
  | 7, 1, 13 => 0x2601d46030101812e001e01c0602130258000701b28040604b01cfa030101812157039f406420101812e000380cb402030258000301018125205b0000e0301018121060001c06021102418c000380c04700304180003010880c090030000e03010183a1560001c0642010183ac0701808e00604841c00070181812520ab0000e0203024a4046
  | 7, 1, 14 => 0x1c06020483036c07018080c5604855c0007018080c090eb2500e03010185e0970001c0602380183ac000380c04b00302580e03011c00c090eb8000ed9018080c096002500e030101812c000001c06021b8255063c0380c040604ba500e03011c00c0971e01c0602030242ae3c0380c840203025c98079200c040604b8000e7d0190804066
  | 7, 1, 15 => 0x39f406023801980007018880c090ab0000e0211018120460001c06024301812c075180c04060496dc0007018080c097d301c0642010186e097039f406023801812e0701808e08603025c00000380c04060ea8000f28018080c096
  | 8, 0, 0 => 0x380c04060485580e03210080c0960380c04220302580e0301018125265701c06020302580e0301018120b60380c04062582580e0301018120060380c0406048318000301018120b50380c04062e0258000701818121550001c0406048114000701808120c51e01c06020302580e7d018080c096
  | 8, 0, 1 => 0x1c06020307540e0301018121d64a01c06020302580e0301018121062601c06020302580e032e8080c09603c9006020302580ea3018080c0960001c06020302540e03011c00c096
  | 9, 0, 0 => 0x7018080c095
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 58
  | 9 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff10073c0e1991992807e26ffc0ec86386fe39e172f46c200
  | 0, 1 => 0x9b99b5ae4d7b9726ad830fc79000efffe066428daed871f9f8
  | 0, 2 => 0xe761007ff880ce3c80fff2b975c9efffe4f64ffe470f061368
  | 0, 3 => 0xdf73c0f3c79e572512746d26818700000351a28d952746ca11
  | 0, 4 => 0xc70303f3c0e028da6d007e268fc0ecbe3808039e0f0e06c26c
  | 0, 5 => 0xe7818251b080001a8d1c81d90a36bb78c3d1a39e3ff230f068
  | 0, 6 => 0xe701c273c7ffd72532fff2b97448efff3c3e5f9e172d762b15
  | 0, 7 => 0xe701c051fddbc82000dfffbf8fff3c3f24061bffecd146ca90
  | 0, 8 => 0xe76bf67206643ffc50431fc7f18fe3df3b7ff31c37f1ce0380
  | 0, 9 => 0xfc0cc87380e1061f0f1ffe386e7810000077f9725121fec200
  | 0, 10 => 0xe40ec85dfddbf9c0708312003e7e9f45180c1000030dff0200
  | 0, 11 => 0xdf9dfdf380c139e37fd8e0380a30bb473b6fe3ffc40fcfe387
  | 0, 12 => 0xe7e10000077e0001023fff7ee187e3c0c4f7fff23b2dfec200
  | 0, 13 => 0x6e3c0c7f1efffc70dfe1ff8e701c07ff88079fafdc0019f8
  | 0, 14 => 0xe791c3d1b5da3f03b2146176cffe1007f8080281aa09cfd7ee
  | 0, 15 => 0x203f3c0c03fdbff830e401fff303807f7ffffd52746dfff
  | 1, 0 => 0xe7efff6384fa3f03b23f93d93fffffe0c3f1e0818809f9fd97
  | 1, 1 => 0x186e3c2e42248e3fbff8e1368e781c000071e510112006e269
  | 1, 2 => 0xfff10000077f39daed9fff76cff61c22e4a243ffeede71e407
  | 1, 3 => 0xfff1032e02243fc0400000893000ab66fbefe28da6d9cedbf8
  | 1, 4 => 0xa3ebb77ffaa4172400176f76cff0ffc73c0e139e0700f9ec97
  | 1, 5 => 0xff0fc87fffe40823bffffe203187e7dfffeff8002bdc30fc78
  | 1, 6 => 0x189203804f7ff9e0401cf0386c709f47e0765b9e060d8e0380
  | 1, 7 => 0xe761c22e7a25c61f8ffffe3825c144880061e3f03b27be1bf8
  | 1, 8 => 0xfffd3c00077e39e050546f76ddf9dfc63b7fe0e3c001cfe387
  | 1, 9 => 0xa36bb6800765972592fcf0384000efe6387ffc605022012003
  | 1, 10 => 0x6c3c51b7ff3f03b20001dfea36bf773b5fb3fffff1cf0387
  | 1, 11 => 0xfff1025184db39e040dc81d90fff101f3c0e1bfdbff946dffe
  | 1, 12 => 0x180e3c7380e00003afbfff36838f64bf3f5fbb9f84018e1ffc
  | 1, 13 => 0xe761006e06643f27b2fce0380e70bf47ff880400112146d76f
  | 1, 14 => 0xff01c051c0c180fc4ddf81d94a36bb60c071e083880c01e06f
  | 1, 15 => 0xfff10051b7df1725023f83d91fff103d1b0c13ffc4038e1b90
  | 2, 0 => 0xe781c380077fbffe7d001e007e791c3f3b5fbb9c0608001df9
  | 2, 1 => 0xfffbf60c371e39e26d98ec200e769b473c0c00000208890082
  | 2, 2 => 0xfff9f701f09bbfc2ed0000c970361341c7801a0da6d0f92897
  | 2, 3 => 0x5c944901f89b0003bf94603865c90411c4101bfc3f21f81df8
  | 2, 4 => 0xff93c3e20764003c00fff1f96189449f3c4fbb9c0401cf0387
  | 2, 5 => 0xe7e1c37fc6e439e27ddf9fd90ff0fc87e077fc0000dfff0200
  | 2, 6 => 0xff81c35185c131c3721cedff800f035e20664003c0df8e1bf8
  | 2, 7 => 0xc705487fffff28dae01fe1f90bbf383ffffffb1033f1fedffc
  | 2, 8 => 0xfffdc873c6fe11211258e1b905c844900381a4818001f81df8
  | 2, 9 => 0xfffdfc73f5db39fa7dc00e06fc77dfcae4a243ffe6d8000003
  | 2, 10 => 0xff0fca0c0f1e71e77f7fedf90e78dcb6386fe28dbefb46f76d
  | 2, 11 => 0x1872038c3f0431c37f1cf0386000cff7fc8e180240dfffdf96
  | 2, 12 => 0xe78bf70002043fdb7f1ffff90000e3f80073eff1bbf177f76c
  | 2, 13 => 0xffeffe73c2e5bffff2dff2200e70dfe7fffffa802ad9ff1ffe
  | 2, 14 => 0xe7edff004800f9f870c30ec11ff8fff6386e43ffcc09ffdf90
  | 2, 15 => 0x440cfc1c791bff1bb29fedbf8fc0ec87387ff39e37fc71e400
  | 3, 0 => 0xff6ffc63c6febf03bf8000401fff303f3b6ff3fe3f2dcec380
  | 3, 1 => 0xffebb65df8800800008001878ffffcbe382e43fdbff9ffff97
  | 3, 2 => 0xfc7ec87ffdfbe0c37f070c404fc0efcfff8c100022d0312813
  | 3, 3 => 0xffe1c300781bc004003fedf90fc0efc00001a3fe2e0831e403
  | 3, 4 => 0x181449fe4f643fdaed8000000fc7ec8fff8e020c0400001068
  | 3, 5 => 0xe7e3c37ff98079e070dffffffffefff73f5db39e2fdd77e607
  | 3, 6 => 0xfff3c3ffffff3ffbffdfffffee781f79c790139faf0dffea11
  | 3, 7 => 0xff8dfc7fc7e437e4401ce1f94e76fc873b7ff3f23b25ffe386
  | 3, 8 => 0xfffffc7f87fe31c37fe000068fffbb47386ff28daedf46c704
  | 3, 9 => 0xc70dc80000003f3c00030fc79c70ffce380e1b7c77f3fedff8
  | 3, 10 => 0xff0ffe00300031c37f7fe1ffcffffca7ffeff39faf01cfdbf8
  | 3, 11 => 0xe789b4720061b9dbff9ff1f90c70dc81c7b05fffee09c90182
  | 3, 12 => 0xfff1348c08007fc3ff1f92000000001800001eedeedb8e0380
  | 3, 13 => 0xe701827fb7e53f07b23cf1bfee7effe7fc7fe31c37fd06176c
  | 3, 14 => 0xc709b45185db11000018e0300c781c11c7f1fe8d8c0800e001
  | 3, 15 => 0x1cf1b9038f237fff88000000d3f81d93
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffe200340e99fb59360f63fff84e006bdeffc1a077f52d440
  | 0, 1 => 0x8129b22b4ae995a5649f2fc590001dffc27002a5aec85087bf
  | 0, 2 => 0xfffe207fff100a108000d03bf5695dffc270001a074d025364
  | 0, 3 => 0x2ec3d303400655a513752d440f97e207cbf102a5a9b752d459
  | 0, 4 => 0xd7bc200340e9aa5aec80f63fff84e006bde1001a074c0f63ff
  | 0, 5 => 0x681927cbf102a5a881f09c00a96bb27cbf1001a0033f2fc40
  | 0, 6 => 0x681d30340efd5a577ead2bbf0681df8340efc1a077ea02b3d
  | 0, 7 => 0x681d354b5d90000001ffffff2ec3d30000003fff88152d4db
  | 0, 8 => 0xafebf37c27003fff985f2fc59f97e2cfffffff44b6c80d03a6
  | 0, 9 => 0xf84e000000c93e5f8b3ffffe60680000000efd5a5137f2dc40
  | 0, 10 => 0xf84e0054b5d901a074c000000afebf30000c9000074dfffc40
  | 0, 11 => 0xd7bdff8340c935ef7fe0d03a6a96bb27fffffffff8800d03a6
  | 0, 12 => 0xfffe200000efc000033ffffe6f97e200000effe13801fffc40
  | 0, 13 => 0xf97e2cffff36ffff881f2df640001927fff103ffffcc0003bf
  | 0, 14 => 0x691dfd4b5d93e1380152d764ffee207fff102a128015fd7e6
  | 0, 15 => 0x340c93e5bec8508400fffe200000efffff9b752d7ff
  | 1, 0 => 0xffffffc3d4f9be13801fdbc9bfffffffcbf164a10801f09c00
  | 1, 1 => 0xf96e202b4a26ca10f7faf7b6406800000000655a51360f63ff
  | 1, 2 => 0xf96e200000efffffec9ffff64f96fb22b4a26ffffec85da49b
  | 1, 3 => 0xfffe202b4a26fe5b88000009b0001927fffffea5aec9f2df64
  | 1, 4 => 0xa96bb27fff36d5a5001f2ff64ffffff8340e981a074cfdac9b
  | 1, 5 => 0xf96e207fff10000077ffffcdbf97e6dffffffc00074df2fc59
  | 1, 6 => 0x348eff5ef0800d23bfd7bdf37c27e981a0649af7be6
  | 1, 7 => 0xfffff32b4a26fe5f8b3fffcc256944de89e167e13801a25b64
  | 1, 8 => 0xfffe2c8000c901a010552d764d7bdffffffffca108000d23bf
  | 1, 9 => 0xa96bb20000e995a51360d03240001926bdeffd4050320d209b
  | 1, 10 => 0xf97e2cd4b5fffe5f8800003bfa96bf37ffff9bfffffe0d03bf
  | 1, 11 => 0xfffe204094d901a0001fdbc9bfffe200000c93ffffff52d7e6
  | 1, 12 => 0xf96e200340e9800067bffff6428424dd4b5d92bfa881af7bff
  | 1, 13 => 0xf96e207c27003e13800000324afebf37fff16400013752d764
  | 1, 14 => 0xfffff30000c901ec7fff09c00f97fb27cbf164a108000d23bf
  | 1, 15 => 0xfffe6dfcbfdf55a5033f09c00fffe6dd4b5d93fff881a25840
  | 2, 0 => 0x681d30000e9bffffcc0d209b0681d354b5f981a06480003bf
  | 2, 1 => 0xfffff37cbf1675ef6c9fffc40ffffb20340c900006480d0082
  | 2, 2 => 0xfffff303d8ffffffec800009b07b1ff9421002a5aec8ad289b
  | 2, 3 => 0x56944d83d8ffc00077e0003a65694411421003fff881f2dc40
  | 2, 4 => 0x681d37c27000000001fd9fa600004debdef9bfff8800d03a6
  | 2, 5 => 0xafebf37f67e9a1ea7cdf09c00fecfd37c27efc00077ffd9c00
  | 2, 6 => 0xfffff35425c935a374dffffff07b06deb4e26c04c0b20d03bf
  | 2, 7 => 0xd7bc6dffffd92a5a881ffffe62843927ffffff40377fffff64
  | 2, 8 => 0xfffff36bdeffd5a5137af78405684410098164a10801f2fc59
  | 2, 9 => 0xffffb27fffd92bfafcc0263ffd7bdffab4a003fffec8000000
  | 2, 10 => 0xf84f92280a0675ef7fff2dc40d7bdf36bd6f9aa5aefb52f77d
  | 2, 11 => 0x2842007cbf1035ef6c9af7be60001dfab4ae981a477fffdfe6
  | 2, 12 => 0xafebf3280a067ffffffffffe600000c800026fe5b88152d764
  | 2, 13 => 0xffefb22b4aeffffffccad2800d7bdfffffff9aa12e49ffffff
  | 2, 14 => 0xffffff8000003ffffccf0ac19ffeff36bdef9bfff881ffdc40
  | 2, 15 => 0x5695df9421effe13801f2df64fede4dffffffc1a077e508400
  | 3, 0 => 0xf96fb26bdefffe13e480000002ec2007ffffffffffcd5fd7e6
  | 3, 1 => 0xffefb254b5100000000000019fffe202b4aeffffbfcdfd9fa6
  | 3, 2 => 0xf97e2057f5f9a04a7fe508400f84e0cffffd90000648a02819
  | 3, 3 => 0xffeff30000efc004033fffc40f84fdf8098167fb3e48508400
  | 3, 4 => 0x50144dff6f003fffec9a27840f84e007ffff9a04a081025040
  | 3, 5 => 0x2ec3d37fff1021ea7cdf2df64ffffffd7f5d901a074d52d440
  | 3, 6 => 0xfffff37ffffffffbfcdffffff0681df9421002bfafcdfffc59
  | 3, 7 => 0xffffffffff1035ef081fd9fa6fffe207ff7f9bfb39045d87a6
  | 3, 8 => 0xffffb27fffd935ef7fe0003bfffffb26896d92a5affe508724
  | 3, 9 => 0xd68c00034826fe13800508419d7bdff8340e9b5ef7ffffffff
  | 3, 10 => 0xf96fb254b51035ef7ffffffffffffb27fffffebfa881ffffff
  | 3, 11 => 0x87a9b20000e9bfffec9fd9c00d00d923c2b067fffec80d0082
  | 3, 12 => 0xfffe2c8000003ffbfcdfdbc0000004d8000002a5aec90f53e6
  | 3, 13 => 0xd7bdb27cb7d93e17833af5be6fffffffffffff5ef7ff025364
  | 3, 14 => 0x87a9b20000c915a5001af7b640681d31421066a5a880000000
  | 3, 15 => 0x1af784029722c9761000000033f09c9b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 509 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 509 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 509 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 509 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 13 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 10
  | 5 => 887
  | 6 => 1774
  | 7 => 317
  | 8 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe0bc49dda004e9df86c55458817f48537f1e91f2797442f754d8d9d852abf21d3f220d951456db5a
  | 5, 0 => 0x1587127d14c9e1ca14a302831451a0f213e1290e13ac551913478ea81283500511927a61117896c9114f0cab113c3c0a112beac811220865111a234f11093c7010eba8a610d7a64f109eab7a1084a09e10773ac50f81f41d0f60ac3d0efcb8350ee284900e6908860ddb20840d62c9720c8ccfdc0c7fa86d0c1478ca0c0dcb2d0afb04d50aef0e870ac6550609b7042e08d1681b0866a7640812d60307d951ce07d4a18907c3bea007c2b065077b8536076562d3071c92af0717d0a706a43814068ee4170656e30005deb134056fb40d048691a8046c5e030425f09f03ce6b89033abe29025e92660246cc4501caece701956e55012ad1e9009dff4500759248
  | 5, 1 => 0x2726285a2721d1bb271e368626a89d022697b0652673dc11263091e225fa543f25b22e892597e0192550518d2506b80624dba2e924afcc3f243344c92400a81123cf3cdb23b50936236d2b7b232511aa230ade0522cd97f422b25769227b7f3d222d7caf2212a198214f8053212b0875203858dd20099c371f0485c91ee7f7da1ec3b55a1eb098041e2da31e1daea6641d9b9eba1d8610341d0ee6a31cf9c5d41ce58a651ccb14b41ca9c1c91c4c5c8d1bddefc41b1f27801b120aa21ab2d6281a49bac219c6296219a9975a1954f7a119499c4c193b39c1192d2b3a19179fb418fff75418ff60121856fe0a175b384b1722f34816ea88c316cd1ff7164d578f
  | 5, 2 => 0x3d148b693cf6f97b3cc9a0b23c7a3e903c3528a13b9992233b31443e3b26ad12391c8fb8383bd27e37e238463769284f372b899c36585ef8364c771d3611e90035c85379358ac37b356a32e534f3426733bc3978332a316d32e63618321fb8083210f99c31d366d831cf614b317d503930f7d12c30d2d2b930c2a8f430beb13d306eaaec302191942fc406902fc3c6682f1c6dbd2f02575c2e74d4052e30eb002db893ee2ce3c5992cb8b8522c5161872c0ff9602c0d86012bff9e042bcc0d812b722a3e2b3208982b2335252add82372a9597332a8ba8712a708b3c29fad57629827e64282f4728282aa7352824abb827ba00e027b801ee2781370e274d0084
  | 5, 3 => 0x4c5972744bdd210b4ba78f524b0fd3264af737b14abdabc44ab1f6c34ab0d9cd4a7970f04a7001214a518d46499c60ab49841e5749775b664948501948cf6ace48af5d5348977968485b2519482ed55047dd4b4947c04a504746e6a0473b92dd469aa68a466885db45b9017245a035fb459a373b44fb984944e1ec3944c56d71449ae00e4456728d43d4c28d439741884358015342c29cc3428b253a4278073e42766975423580ed421daf6841fecfaf41fe926d41f85df041dc86134190a22340e85b5f40e78cb640cbe5464022140b40205d033fa9bcf93fa334e33f9d29453f8657033e8674b63e5066413e3b728a3e1aade73deaaa7a3d7fa5c03d5d564e
  | 5, 4 => 0x5f7c88415f55b61a5ef3f3e75ee665c65e7943c55daf2f3f5d28b2145cb136db5c17f8565c081b2a5bde3d705bc526255ba3879d5b00586a5aa00dc05a50395f59d5dd2259b434e3595391c258afd57c57c5fab7577a4fb2577364d456d00d3a568a82c356479b9856438df55618806255a0295054ce1cf15398b876533f7ca75337137653107c19530b42ca52f10f2552b8c36b528536c7526cd121526b032251c59caf518c533e518777d75173947050e51ebe50ce98c050a067ed50756c975045d2784f7ff5cc4f6ca4fa4f510d674f18ebfd4eff27864edd02414eae918e4e8356524d9c24f84d654d324d5784eb4d2f17ee4d2a40b94cf05da24c599694
  | 5, 5 => 0x6f1f59af6ee5a3856eb1bb716e9c74856e885eae6e73e8e86e682a446df0a61e6de1a0736da4252b6d0b3bf06cf22bba6cd6a1ad6cb57ae56c92e4de6c3e07ef6be0e16e6bbe07826bb605c86af3a47e6ae51aa86a8264456a7728936a7490676a6912e369e129c369b3322b69b253986996ca006968d015695c9b03693ad1dd6930561c690b9c7e6882ba086829d7bc67e9b71767c1301667a615db6798c3196773ae5666bfceb6667b5bb5664785ae65faf9bb65df4c0765dd95896560836d651df9a26511c49064e6368e64dabbdc644cd43b63f25c0d636c452d62c726e96255c48761c6e33461803a10613bc8c1612edcb160c2e1f360749baf5fc4b341
  | 5, 6 => 0x81e542a581cfef5181a1d0f3816ceb938120370980ed697c80c7827380aacf1480684e158006b1507f8be3bb7f3817d57e9fdcd17e881cb17e36a1b87e10ca4c7deb8db07de5a3337dc684877d87a4fc7d39cea27cc9b6c57c957d277bf1f1fe7bd489de7bbbdadd7b5cbb607b43812f7b26855a7b24d95f7b103fb37ae16b8f7a3d30707a0373a579e9400079d197a079c4683179b37786791772af7885932778257242777921a076f4e8b076855f5575e3aa4c75891b4b7576adce750408ce74a83b6a749ecb52749d4338743abcb4742c857f7420890f7316c58972efed3672e022eb7238a06c712d622170fe9cf27053f4df705213827017b66f6f5db6f9
  | 5, 7 => 0x96e1f313969ddf3f951e2a4e9474c404940885de93b1f77a937c820d9367956492bbb62c929e3fcd9295f3ac9212f05291f6194291abfaae9173d566917273a59135c74091351dac9047605d8f215cdc8f0f97828f028b4c8ee9e59c8ebf1d968ea467df8e70d0918e1702db8dedd92d8de74bb08d40b77d8d30b93e8d0a18798ceaf0cd8c46f3438c33b6598ad8507289ea241689dcb5dc899fd868899939578953d2ba8919f38488e85969888652f1885206a286fc4d1886f95e6d8683b40a866980658617bd2e85dc458385592ad08509373284bad4058450b99f84338d04842609f7839619d68379a9018368807183626563833f9bf38330c37d8318b9ba
  | 5, 8 => 0xa8793428a83c38c5a80af308a8011420a7ce2b93a77a7788a73b825ea6fd40f0a6e5c2e4a6b0bdeca63f98a1a63df698a5f676f8a5e2e6eba5d842cca5d61c2ca59ab820a5559e55a542467ea52812d9a512fc6da4faeea8a4f147f9a48a26d4a484dee8a423424ea38b1075a3223f74a265e779a24bb3d4a22b8d0ea17d3f73a177e6efa119c65ba0dd3c66a05a0de6a024146d9fc72fb09f2bd0509eec331f9ec42acb9e2f779c9e24e2199deb67719ddb019d9dba32a79db03e059da7bee19d5697379d2f6ac69cdc8b4c9bd98b619b955af29b7eb25d9a6c79659917ed7c99131c3a9893590f98257821981b01fd980aca3297c758809765a7cd9733dbea
  | 5, 9 => 0xbc713771bbf2387bbbdf2337bbcabc80bbc0772cbbbd7a6cbae96a48b9df154ab9d8f51eb9531318b941b221b8e8aaebb8cb566cb7b7a796b7a2c700b782ae79b73f4de8b65750e4b5940d4cb5872e0fb5550819b4ad90d8b4a12997b44227bdb43689f7b3f51e77b3d3f322b37cc765b357f08db354cb2fb3529809b2fad466b2f47775b1da0d15b111ccbcb0fbc36fb0805363b0707aa8b0261a32b021f49ab0059af8afeede4cafd2318caf5dab68addcae58adc8e4c5ad861ff4ad84ae8bad3bbddead3ab699acf1d8d2acd33f4bacb30d37ac49bde2ac0796b4abc37d00ab469c1faa0d13c0a9f6f27ea9ca415da98f03e8a93c1e6ca8e3bffca8a21983
  | 5, 10 => 0xc94f7471c9464f80c92a959fc910ade0c83201fec8212bbfc81dd385c7af0354c7a5addac7555c86c72fb933c7004502c6f13dfdc6eb23e7c695631dc678e6ebc6780586c672ca39c62912c9c61f6e3ec5f1a1fbc5b4fdf5c5b3188bc5902cc5c5733bc2c55144efc54f9f73c51b144fc4d12b30c4aba3c8c45a9274c44f3148c4491746c4151b5ac346c10dc2e9fa89c281578ac27e8118c27541fdc25f4d93c2393db9c227f3c6c1a046dbc1158a25c0702187c05334d7bfb70f65bfaef5e6bfaba387bf9fe7f1bf6ef594bf2046cbbf13971dbef44fd6bee6487bbed13b97bebde820bd831fbabd4b3551bd3be6b4bd370b4dbd352863bcfbc815bcc93227
  | 5, 11 => 0xdfe41edcdf498e94df0c0436def094b1ddee665edd6c7e1fdd16c58adcc2c6c3dca5d000dc92d2d5dc7e75c1db9230abdb52eda0db063916da903cc0da84f07fda2147c6d9dcbfedd8f97959d8cbef17d8c71be4d8a06115d8868c28d87c2d7bd877f050d818a8f8d7edd84ed6ddd652d6c3a2add6a07c95d6660febd5fc1e25d580fe3ad54e70f8d504799fd4faf237d4831bc4d4728095d3cdd285d1fe61f2d18b5db3d1649fa7d13b6116d0d2f86fd0a72461d06b6162d02ecd4fd028eeebcf1697cece9f0d86ce1fd029ce1078d8cdff1e7bcdd6d788cdb23c0ecd936a25ccb1b2d5cc7cd871cc3413b1cbcbb506cb7e50c5cab821bbca1aa604c9dd11a2
  | 5, 12 => 0xf0f9af9cf0c028cef0a5f529f08a14c8f083e14cf0718f88ef53bd46eeb01910ee7cf87fee4df697ee1e4ff4eda75cbced1648c9ec26b915ebfe2d78ebdc1b4feb9df029ea623ca5ea3621fbea309744ea04ff2ce98d2d87e94c874ae9401335e91e897be89c432de886f325e85e9d58e823e97fe7f1136fe7d7f215e7d12a62e7cc954be7c50d0be7b8c4bee79e3ee7e7878000e7359e70e7226483e6ccabeee6bc515fe6ba9aace6a06707e69fe62be6787576e66be305e5952d6de5812b16e508d404e4094d60e3d9130ce3d02623e3ad850ae39b78b9e2febe19e2d09458e281d57be2790eb5e26324f4e2564779e25440efe16fa8fce1626cf8e085f5a2
  | 5, 13 => 0xffefdb15fe873997fe7d7af6fe75d350fe58f54dfe576890fe29215dfe23c07ffe1aea14fe0523e4fdfd79a2fdc031b0fd6b814ffd2fbcccfcfbf4a6fcf11ca4fcc39815fc6186b5fc2164d3fbb2b72dfba6b2a3fb901ab8fb4aa211fada0fa4fac62119fa97f238fa39c7b0f9b2a32ff987152df96b326bf90c508cf8d4f1f4f8970279f84071d3f83f5adcf75bdc30f736dad7f70deb2bf702c356f6b07824f5da2191f59d5333f50aff41f4933f98f3aba2acf36bb10cf2f91e47f2c9b04ff294aae9f2582b2bf22f94fbf1f8e1d8f17b9b4ef14aa0fdf11135a4
  | 6, 0 => 0x962b23b095f1567090554db08e0223e08d3dafa0893e08407f3401707ccfd6307babd9f07ac7e180790ff9c078bb9ca07658a98073b418c07308f750728131f0719914f069a549e068ec3220645b76305e46c5f05c2aad80547c13e052e3160052c7e41051a409904f7d9f504e9a55004bcf7a60451adc704501bb6042a54d803f2196303de457103b5bf6703aeef77038d2775038a5f250384ce400377ae3702faf5b502d9c95502b7d74902849bf1028316990270050402524f2001ba6d8401b950f8018852100176ab71015ba87a013d4a5c0138de81012ab14200fd529700c943e90099ec3e0097915e0096414b00804d26007a1d53003c10230018d777
  | 6, 1 => 0x114edfa1112ba981112b33e1111a234f1117b2e710e61e5710aca41e109eab7a1093e55010710c50106642801056e1ad1040c136101e6653100861690fe011240fa80a5c0f93b32e0f797f890f7923780f08354b0efa381c0ef8dc560ed4e76f0ece4eb90ec47a2b0ebf50cf0eaca0b00e7a930c0e6a75c40e50dca60e42433e0e3f67e20e3447020e0e3cfd0e0315ab0df9aa5b0dc7bc530d918d9c0d8586aa0d8114340d2df6430d1a1d7c0ceb1d0f0ca7ec170c4bebe70c087ab00bea09eb0bc98e2a0b1153dc0b0410e40afb958d0aaf61a90a9320ff0a89d50e0a3b91c10a3a35b20a1cae230a12195409fd114009fa3b3c09d6d65809a9a53a097ce5e0
  | 6, 2 => 0x1af3d06e1ab98f221a8ee79f1a6cb3971a61ca931a5d71ed1a5c81601a20c60519e51adb19ddf34919b4e25219a9975a19a234911966ede9191b49bd18dd5ed618a9549b1857a142184b41ba17fcb7531760dd5a1708e27a1701ef7216892838165dd27b16533cf21635af2f161eb1e016175111158e7f7715704800153da8bc151d80a2150df7d614df4f5a14d6624114d60b1614c26b9d14a6b234149288631488cf28145fc676143271e61428ebb713de89a113d1ffbe13cb471613a671bc137a3b1513665c521311a6fa12f7772312e8f302129b6c74128b312f1289c15e127f0dbb126f001111ee96fc11e967e211dbd2fd11d05d1d11a9267b11927a61
  | 6, 3 => 0x278a0ff927670369275fe89d26f831bc26f07dea2697b065268825122668b15c2659db2825de3ba025dd97ca25c4d8fc25be35cc25779fac256540b8251c74f32503b62524dee4f524dba2e924da814424c47b0f2485f879246101f7244c97b8242e829424054e8223d2b7f323c3c7392352f7d6232ec2e2232401ed2310a49c22afdb28229ac82a225869e9216b3176216887d120af5c9b20430dda203988a72007f8ec1f94281c1f78f0c61f3d119a1ec5ce291eab9a841e719cb11e1730151e05c3511d6589f91d3aaf421d28f86c1cfc4fc41cf6de961c719a5f1c6486281c51c69d1c507f9e1c4a52831bda94ab1ba8a5fd1b58d5fa1b53b8ed1b3fc826
  | 6, 4 => 0x31903baf3142d1e931400558313f26a9313e8e2f30c95f7630a103d830a0eeab3091e62c308a5c5c3082f97a30595bfc304fb5b52ff01c9c2fe8f6d32f8b2e3a2f25f2b22f0c3aa02eed2e672ed8a2292ebe6e842e91394b2e8679302dc427e52d9a67e82d86e4872d8034432d76b1fa2d4c67652d46ea762d3db0672d2c09862ce3c5992c7c9cd62c7156e82c4b56182c30f7972bbd0ca52b66a2db2b43082f2b35a62c2b02e9f02afc17e62aee4bc92ad4d5112acfedab2ac559f22ac1642d2ac09d5d2aa730882aa13bac2a6de6bb2a5ffced2a3df3a72a28e49a29c783a229b01c522994f0432932dee328f42f88283f0ffc2823286128174bb727b801ee
  | 6, 5 => 0x3b1724383aa3c6ac3a90eb823a3e597439ee06c339e241bd39cd5e30399e8c8039698e96394f8b2838f8bf0c38f40db538dcc86a38c6e1ff38be8a4338b326d538b29cd7389c43b5389af272389904e737b848e4379f8a16379323e637861774373c5a13373b4be5373232573713b78336db100f36bfde50368ba4663640c8603629c27236284ab635ce07a035cdabfd35c8537935761ae2356a32e53543d53235345f7b3530c74434b93686346e05463420cbf63415e35133e33bf833bd52de33947e483352dbce334b60d23323789c331e13c232f50e4332a114d132798afa32620738322fa0713222fe1631e70e6931e53e5b31d366d831b7271b31a06210
  | 6, 6 => 0x44608fe2445293054422bd26431d83034307075d42f0cf2f42aea5704287af7d42796b1f4273d35941e921ab41e0a93841a72548418c2a68416dcc4a40d45cfa40cbe54640c6c33940c3f614408322504075c4b44075745e402e03a240189f904017fba63fec254b3fdf94753f6ecc053f52dcb13f4634eb3f2c01463f2af5043f1df3553f048ba63ed527903ed13aa53e8cc70e3e3823683e2d10693dad40b43da9f26c3d9c381b3d8e9e233d7cca673d22f5d73cfaa5c03cbf47013c7c076b3c7becc63c593fc33c505ec43c4f2ad53c24ab443c2171963c111c863c09048b3c031f573bea60893bbf7f773b6ddb433b604ebf3b5648743b4790963b3ad837
  | 6, 7 => 0x4ed714c44ed642e74ecb40f34ebb82534e67560a4e0dbc164dff5d574dfc22b04ccf06594cc417924c846ff94c72ba304bed4f5d4b8931344b7d66b44ae1062c4adeac7c4aa7bd6e4a938cd34a8f1d444a3879994a1370e24a0d7c4249eb13d749e47ad249a9e39049a574a349991c8f4973cb5a49264d2748cda31c48786fe448749b75485a2736484d69e948458b0147cf14f847c0091547a1116747839132477f15a447685976476743ed473b92dd471d7c3446998ff54675f5bc4665aea84648b660461e84414605c57345f286e4459eca234599d24e45613a25454d86b444fb852e44e82dfe44e3961644a985df449daf36448f884c44849bb6446534ef
  | 6, 8 => 0x58cd2d3358a9500a588575b058838d08586c49c85831a0ef580a651f57b8a32957b6785e578e130c5769955f575b5a7b574126d657227ddb56f7805256da9a8256baafed569d0a84566a035456438df5560c8b8a55e3307255d25bae55ce76bc55bbd1f4559afae65558d2bb55459d8e552838bf551d18f75510444554cfd6d554b49f25549fd07d5496adee548256c05468231b53ee5ffd53de725f53bdbaba53083dc5529df5e0529b83aa5246f9235244153c51f63a5951c2ff68519c30a3518c533e5159c67a511544f2510302ff50f07323507980844fec8de84fa054fb4f87eb1f4f7e1dd54f74c6f94f3d47dc4f3ae8a24f08f1d64ef387e64ef2d06d
  | 6, 9 => 0x5fd736de5fc4b3415fa94c655fa87c915fa278a85f4afebb5f12804e5f088e455eee36fd5ee0d3b95edbf75f5ebffd685ea031945e9ec8ac5e62ab005e60e78a5e34b85c5e1788a25ddd94295ddaef795dd006335dc7966e5dbdb6de5da6b2e95d9831195d68cb145d5db0445d4dc7995d36dd0e5d0dc3c55cf08ee25cbf78c15c87b1925c4907235c3e13b85c134cd35bf093045ba630ee5b41aa875aedabc05ad129585ac5be6a5a82c2c75a7e8f6a5a70b92d5a6a74535a3b399e5a184e0b5a1447f359c3d7f859bf59a759b10f2f5994ca80598f714959852fc0598100db5975fa44596171bd595391c25940cbb9593c85445935d89e58f21bcf58d0eeea
  | 6, 10 => 0x68c866b2689b1a4d6883b896685077d1684ddb476837b9036816cdee67eee85b67d0cec267aa494b672809fe6715fab0670a1a2366db71296694e0be66795c2866579678664ece7c663d22966633f6ab660d30a965bb1bf565b9d90b65986bd4657e382f6560836d6553873964f790eb64c170e464a1ee75645bf5f164366dde643343a3642ac01e641974e563cc237f63a47331637e0c0a634ab0e4633956876317582162f9aef762ec7f2c62e99f1f62cb243d627c068c6258170662457c06622f81c661aedb276182b0ae61803a106171bbd761606481612482d961116b9b610874d860db804460b7726e6078db06602887c15ff285a75fe86d305fdc5be0
  | 6, 11 => 0x70f3f64470f01f987082adfb704ac9f67020e1b46ffea2da6ff960496ff958516ff3c3e66fac7afb6fa1acd96f8ffa6e6f7eb70a6f149ea96edab9be6ecd03346ebff4bb6e9c74856e98fec86e913a6e6e5ee4876e3686ba6e32058b6e2182756e01e2966de966546de3f2776ddf7d246dde2ab66d9dff646d8fa9a36d38c37e6d263ee76ce40a3a6cd363fb6cb3a3c46cb204806ca07b6e6c7bf11a6c6329846c5436476c4a227a6c379b826c29b0c96beba3996be4da556bbc48866b734c876b688df26b56a6106b454bb36b2a8b666b255b4a6b1f2db16aeadc896acbee926a8eab5e69e3424769935443699035ef69428e05693b6d15693b3d836930561c
  | 6, 12 => 0x79209e92791f18da78fd47dd78e6e9d878d1490b78a3cfd778a0d67378900869783d79767824b799780ea7c577f4742077e734e477d759c877276c6176fa133376d3e1ed76c1ada476b32d59768698b67678923b763754e576320aac762fc3d775ed9ceb75a9ceb275a62ca0753af60b74fcf48974c71c527491a27e74506bd27446fd95744373fa742b5d227402c09273fea73173f3ac3e73cb1ce873a32292737ccabd737c8a957374cea67336ac8b7335e43e7332d73f7325903173151e0e72f210f172d7a69572c2b7ec72908bda728e10427289154e72890b7a726ed7d57260bd947259347572358e0871a765697195e1b971890437711da4617112412d
  | 6, 13 => 0x80d0ba9e80b796388092c707808ee2d08079c0a5802b286e7fdc93b07fdc89477fc2600b7fbd10297fb17ead7f9023447f6a07897f60c37d7ed0f99f7ebe3b6b7e94519d7e9416b87e7381b17e6c312f7e3954d47e0eb4627e0652367df95a5e7df05e117dc654b37d87a4fc7d81034c7d76d1867d6e91107d0acbc57d00e7ef7cd87af27cb261947ca69fac7c7b11aa7c5c37947c597e387c285e9f7c209fc67c0675237baa4fd47b9b14bd7b6b84867b0cbde97b0498437ade78307ad112b57ace9ed97a8ce3ae7a847ae57a7b7e987a7026017a0c23d37a00701c79f9b19779d197a079a9aa4a799b825c797f7b04797c8e8f795ca8d879479c0b793b3421
  | 6, 14 => 0x88fd2e2288e0a7028885b5d1887421cf8853efe687f5aaef87b49ac287ab35d0878a282187847fcc8784056b876d137d875761c8873ceed1871085f686fc4d1886ef5b9c86c76937869f6fdc8661dfde865c76df864426f9863cd907861e251485ff490985c7346685a4927c858d86bf854f6d11853e63e6850fd91584fef1f684d44dd684d010b884b257af8450b99f84276a23842609f7840ca62d83d11bbc838e6bfb835168c0834713e6833f9bf38321616682e791ee82bd196b8289d7c082822985826cac618259b63b822dddfb82112b2682092a6e81f9508681ac4a31818189ba817c5df381622a4e81596099813d49238135e1bc81227e3280f1761f
  | 6, 15 => 0x92385891921f99c39216c31f91f62c1391cfd76191c7877591c540df91b2bb2491959cc1917273a591225c20910ec95e90e27a5d90dd504e90cc086990aa0272909820fb904e32cb9046e2499023b13090217cb1900a9b2f8fe299508fde160a8fd40b788fc35c1d8f8803a08f79c49e8f028b4c8e8a343a8e71dd088e5f6e9e8e36e8ae8e3346668dfb50e08dbc46ae8db0d2218d8500ee8d50220f8d0c5e4b8cef5f288cea35cc8ce236838cbf682a8cb01c8e8ca7b0b78c5f2bff8bf2a1508bcf563f8b0b9d198ab9d66d8aa7c4438a8e30f28a68fb878a3b60988a2394ca89d17b9889bdf4848999395789883cf18963fdcf895a9973892a72878919f384
  | 6, 16 => 0x9bdd52e89bd98b619bcc267e9bb58a959bb4d83c9bb0f5319ba1cf6a9b1b90899ae000759adf2fac9adb30cf9ac5675c9a86c48b9a40ccc19a2b83309a1c1fd199f393719999b508997fa9ea997e9dea996aad239964d93b99429d0798a4e63898794d12986fc1849856680397f6f82797cd94b19765a7cd97342622970843d396e0f4a196b27d6696026e0f95e1e5d29553dd509553c75a954c8cce952e211b9500d32594e758b694bf93e894a0be849499093e9491b8bc94846071945ca843941ee1eb93b1f77a93b0ee00938761fc938503d9935a64c5933de6cb9339a36f92e058eb92cde78092c6e9dc92a7c532928aab739281bf21927f06f4925ba5d7
  | 6, 17 => 0xa6bd2373a6a2efcea69a4b19a64ec511a644f84ba6294248a5e2e6eba5bd910ea593394ca5604925a52812d9a4b6ada2a496bbefa462ba4ba3f876e6a3e41fb8a367dc5aa301d43da2c5d619a2af4417a2a6b983a22f3376a22b8d0ea22757b3a21d0c9ba21828dda1e4af07a1b38003a1892c92a13b8999a1015fdaa0fdf99ba0dd3c66a09c5871a06f5ac9a068c9fca046b7b4a00529b49ff26b249fdade549f797d319f2b12ff9f1010669f026f449eda41989eba53fd9e8065169e7de89b9e5b66339e473c2f9e3a46d59e3895129e0e7b329de48b7b9de30f219dcd526a9db31ec59dafafae9d614c9b9cb9938c9cb8cc069c5f98b99c3591ce9c1d69ed
  | 6, 18 => 0xb00a894bafdcc968afcb470dafc61b8aafbb20acaf97cc46af6a0ba6af5fea50aefb2d1aaec03f88aea05b15ae793a2bae527cb6ae23c967adffad69ade83529adabb50eada11da5ad67c1d6ad5bbe65ad421112ad304fadacd804f3ac37332bac1b7ddbabf60a47abdca8cbabbfa781ab525bfcab4e769fab283e01ab154db8ab07f9e6aaf06b9aaab7463eaa8a1915aa5c0cdcaa0c63f4a9f6f27ea9bc9208a986dd8fa97567d7a96ded2ca912d827a9108defa8db3933a8cd4cbfa8c598eda8b855a8a88d2e80a872fadba86c28d1a836089ba82ef62ba8114c97a80c8279a7fd14e3a7ce71a2a7b6c8dca7b2b2cda798f585a7704c53a74266c5a724fb4d
  | 6, 19 => 0xba0a02c8b9ebfdb1b9df8a45b9c85841b9c7af9bb9c06fafb98d63e7b9812d71b8f4878eb8e8aaebb8c52ceab8c41bd0b8b12a81b860bf69b85fb9fdb811e7cab7fe2bf0b7a09212b77b1934b6e951bfb6181962b6176c05b5fa0f17b59fecddb57d81ceb56e4836b527f6d1b4c48bd5b490506bb480edc0b4481401b447f6ffb43eb7beb3fcfd5fb3f30cd6b3eb413cb3b3557db38a39eab37ea86eb36f9c8bb3590112b35159b3b3386464b30b15fbb2d81ddcb2d2b1f8b2c1ea0ab214e279b1e02e65b178269cb15f8b27b15f6a55b14e5d99b11d6932b110cd9bb0dd205eb0dac45db0d5e014b0c206e9b0a5a4b3b096edd5b095718fb066544eb036174d
  | 6, 20 => 0xc305b3c9c2ec775dc2d21151c2aa6df2c29ca9f3c2991117c28a2df8c281578ac224e873c210ee7ac1ead472c1c3eb7dc1ad7842c1975700c17a4716c0f30e58c0aa4293c0702187c06065eabf9c4780bf98b147bf6b3dd6bf358e79bef1a836beef13aebedddd35becf179bbeb385e3be98f3a0be7e79e0be75f5e5be576b4cbe4f6e8cbe4b4200be420fe7be36d424bdf68c99bde63789bdcc9f60bd640e17bd5cc3abbd53b0d3bd4efbd4bd267ae5bd0959f0bcd03ddabcbbc260bcb645d6bc8e0440bc620964bc611c44bc45387bbbf840b2bbe1576abbced012bb3a4e59bb15718bba93a546ba9306c2ba700d75ba305635ba302043ba2e0454ba154586
  | 6, 21 => 0xcc0d558bcbf24d8ecbe29745cbdc7b1fcba260b5cb1aa7e8caeeea85cad0e089cac5a77dcac213c4ca94c509ca724c08ca2edb65ca21c25cc9fd0828c9b1bd17c9a42ffbc96698fec91e774cc9185e8ac8f59dbdc8e6da34c8be71d0c8a44a30c87eebe7c7af0354c798904bc773e526c73777c2c7326d2ec719f47bc7014dc5c6fe0feac6e3dc45c6c9f784c6c902f8c6a355a6c635aae5c61131c0c5e1f439c5cdbcc3c5c844b6c5c4934fc5933e73c5595988c55364fbc53e9485c5095a34c4ef268fc4a0223fc4936ad8c4897f23c4808260c4646ae3c4350926c3e7cfd6c3e606a7c3cb1af8c3be3caec38cbe16c35e1d13c3290eb3c31b7085c30edb0e
  | 6, 22 => 0xd6c58860d6bbeb17d68a8424d68187d7d658cf6bd60fba40d5e42c3ed5e14284d592d5bdd580fe3ad54c997ed54b93a4d524c984d512b682d4faf237d4dd58c8d4acc26bd48167f6d477fa28d4728095d44aadc3d44aab6dd448c851d445fc70d42ac0d8d4000b47d3d01655d3ba7b44d3806238d34e1230d3308d6bd32be2dfd322265fd3080b26d2c5a08ed23fe7c0d205bed3d1cd36f1d14d6e1ed122f59bd11b23bdd1031aafd0eaf6edd0d5cbf4d0b5e15fd071de20d0593c0acfe2b0facfd13db3cfa32553cf5f9bd6cec87eabceba941ece7d3e72ce1772e5cde5185ccddc9ff2cd584618cd3761bacd0127e4cce45c91cc7d14fdcc286e7ccc17f295
  | 6, 23 => 0xe047a2c9df984150df4f67d6df29244ddee2576bded523a7de8c60f7de6afb34de401f50de1e2226ddb7def7dd9898acdd7ab17cdd1e0fa6dd0dfdfcdcce0f38dccb1691dcab91a3dc9cc4dedc33cf5adc10eff0dbfc1fecdbfaeb30dbfa20bddbf0b46ddb9230abdb9018d5db7d91c0db6b7f7adb6390fadb38a8c2db2e4a80db1b73dfdb035482dad8dbffdad2ea61dac4321fda8a4d34da5a90b3da224ee1d9f00b22d9abd05bd99d9163d95ed546d9590bb7d9389a88d923f0cdd908778ad8f9f269d8f798ded8b03735d86d1c1ad8606724d85546c5d815588dd8108609d7d31f0fd7b14979d7abe5d8d796471ad78e7509d78be3cbd742a6e6d70844bd
  | 6, 24 => 0xeaa6d617eaa6bd03ea9d81b5ea750777ea68ececea5da88bea541b25ea4fe0e1ea359206ea238d1ee9d907e1e9a5e9c5e96d8581e95bb484e9594b01e91e897be901b829e8be53a2e8880e68e869ec45e865353ee84cce71e816cfbae8123d99e80e2744e7a0fbeae7a0d233e793b512e7878000e728a23ce689b7f7e679e1e4e652ab42e5e6d50be5dabc61e5da9ff9e5b34bb0e5a13e82e55b1352e4d440d0e4ca511fe3bfb9aae3be3b3be3a3bce3e3731cbce32f2c2be31d2a35e2ec55e1e2ddcbc9e292d218e27a1f42e2756debe271450be271411ae1efed59e1eacb31e1ac51e1e164cdb0e13c346ae1343e19e0e79b51e0ba0062e0954f79e0531c1b
  | 6, 25 => 0xf24ce74cf23c6a10f22072bdf2122ebff1ec6c7df1cdb88af1a92903f1906fa4f14c8b2cf14a9113f141aa86f104f168f0ed9ce9f0e9b9acf0b616d9f0afd4c1f052778ceffd3db4eff69d78efd6fd99efb90d7aefa416e1ef8ffd31ef35ce9aef1368c2eed1ad70eecefbf4ee988e96ee851033ee7cf87fee29514aede69525edd59c4aeda75cbced86e39ded8141e0ed4066d2ed2c3a85ed28b84bed28655fecf79b0decd54ad9ecb00bb1ecad9808eca0ae6dec9ee339ec9b56b9ec93ffb2ec8fddf3ec3005a6ec0c8570ec09aa0debdabbe4ebcb2c98ebb96c76ebabc705eba15f6beb8c2726eb71f381eb6e3707eb6ca39feb540362eb3e33b2eb30f2b3
  | 6, 26 => 0xfab4a6aefaa6640efa846335fa68353dfa647429f9fa93e5f9e33ab1f9e00b0ff9aae456f97e5facf96e662cf8faeb9ff8d4b08ff8c743faf88ba743f86d4c00f8505459f8265a24f8138db8f80ebf75f804dedaf7f2cfdff7ddcfc7f7c18625f7ba2963f7b63b50f7a5e6e7f77ee9b5f7492addf72e65a5f6d1e09bf6b07824f685dc36f66fc329f662f113f6275e87f6188efdf5ecb87df584a729f56480c1f558e162f55745cff551a598f50fea1df4ee1cc4f4ee13def4c72bf4f4c6081ff4c285dcf4ac277ef4236d3ef40b9d29f3d18cc9f3a5d57ef38f200af37d6d1af3773ab0f3341342f332952df2ce1ae3f2873919f2828d34f26f1bb9f24f0352
  | 6, 27 => 0xfffe8025fff39d8fffec8cf6ffe88e4effce7561ffaec873ff813c11ff793b59ff59d8fdff3ea369ff368ec1ff341994feaaa1ecfea998f5fe877c97fe31964dfe30621ffe25f23cfe1aea14fdeeec1dfde13ff6fdd953a2fdc3ecf8fdb93c9ffd9ef60afd3c7bcefd2d2114fcd1ef96fcc4ba1dfcb98c0bfca3f7fefc84b646fc5b15d9fc5995e8fc3a23a1fc39995ffc0c5c98fbd29d69fbb0ef91fbaad590fb839eeefb6f36f7fb36659efb295814fac60ed2fac05d3c
  | 7, 0 => 0x3270de8f31e215773135faf82e91394b2ce3c5992bff91442b5888332b02e9f02932dee3288ab1cb27e3a8ba27486ede26f831bc2659db2825dd97ca251c74f3246f6b23246780ac2352f7d62249aae021a2a1cf2086d36520430dda1f19360c1d3ac5341c0f70781bda94ab1afb6b1319f1da7f19986204194ad16e176dd38514872d8c12c9bc9612c3ee3b12bc9db91249c6e810aca41e10710c50105f56e30ffabc5e0effc4170ed4e76f0e50dca60dfc60010cea776a0c9f2b6c0c21f22c0ba228d00b063f8a0a5f367909fa3b3c0893e0840728131f0713c31a06a9707f046f0bf603f2196302c8ced0029d40ce02524f200231b28e003c102300340466
  | 7, 1 => 0x67d0cec2671b86ab6718dd2265d3afb56553873963bdeb6463a6a73262ed09bc60490beb5f214d135f12804e5e165a3e5d65a0475d0008a45c49ea615a4d75225a2704e95a0805005970e6a658abad4b588575b057227ddb56d895a9551d2ee9532044f95246f92352442b2e50978ebe4fa2ce184e90445f4e181c254ba99e664973cb5a47cf14f8462234f1459eca234560d26644608fe242e8a93f42c499aa42b854e842761fdd4263661941ebf2ed400fa5843fb932903e3416ee3d7dfc4c3d08c2323c61b9213c031f573baaec023abf37753aa4f8913a2dca3e3954236837f33d3e37b848e4362910ed347e308a3352dbce3348c15e3312632532abd2bd
  | 7, 2 => 0x90cdd5ea90aa02728ffb421a8fd40b788fce1e258f4bdbac8d4a33348d251d198c5f2bff8bf2a1508be3d87c8a68fb878a42b5d3890ad4c187d74cd186d8d5ca869f6fdc868bd03b863cd907861e251485a2471884c6a36984690da0826c9fde8186991e8175d60680df900d804ac929802b286e80055dc77df95a5e7dac210e7c1bec2b7be4219c7afb57727a847ae57a374195791a63dc77779b6075a9ceb274a06d26744373fa732590317306982a71c7696b704b57ba704adfe86f8996196f149ea96edab9be6e2182756e01e2966de3f2776cbd7d796ca2f0206c3712706c329d1d6c14b6a06adaf0ae6a06ef5d697a2523692e10a768c866b2685077d1
  | 7, 3 => 0xc6d401cbc5933e73c4d7841fc3e65e6cc391b47ec2f34238c229f7fac222b1f1c1975700c12d841fbfb70f65bf98b147bef1a836beadd278ba2e0454ba154586b98f10b8b86ccb8db86a317bb843944fb62530afb33e5d05b2d3e0beb14e5d99b0c76fdfb0102358aeadde77ae40d0d0ad529066ad371f9dab79de2dab525bfcab3c078daaad0c3caa817e3aa9a9d320a96ded2ca912d827a7c72814a711897ba5e2e6eba39305d2a26fc25aa22b8d0ea1eeac36a1862129a13b8999a1388df3a1296037a0c687f29eda41989a0bd27b99ecf514997e9dea996aad23970843d3965447d79599bee0941ee1eb93a6e75392c0bb259224df6792096e9e91225c20
  | 7, 4 => 0xff53ef57ff2f633bff286155ff1c5b1cfe67ac77fbe6740bfa846335f912e86cf8e75a6af4fec6eaf4397aebf39b4fb2f365db08f341857af3078017f1717a6df150752eef660529eeae1299ee9876b2ee700a6bed450fd2ed2c5104ec090fb3ebfa7e6aebea078feafb2af2e80e2744e618545ae540dfade4ba2407e25e28a0e1cf7d16e1a3ef14e114841ce0185ce6df4f67d6df0d205bdf0bf20ddd52d087dbfaeb30da886272d9d115ebd8a77292d71382f9d6f81230d437aebfd3e3ceb0d33cc59fd0d27c0ed0c2cf46d071de20cfb3a3efcd76b8b1ca8d85faca81c85bc8eec21bc8be71d0c8b8b8ddc874e255c7b087da
  | 8, 0 => 0xf150752eba2e04541249c6e80ed4e76f0893e084
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x204062020032081202000180a202002400e20200300082020041080202000100e2020030002202000000e10000314c4202000400e20200410c92020004085202000000210000314c8202000100a20200304c02020040085202000000000200210802020000006100000000a100002000a202000280e202003200a2020032480202002100220200000000010000000003040400e3020000000000d101002302
  | 1 => 0x2140620200214c8202002100a2020021484202003440220200204802020034081202003440a20200048c02020000806202001048020200300062020034005202001000e202003408520200240022020004808202001440a202001000a202000080a20200300042020041009202000440a2020021402202002000e20200324c8202001244820200048c8202002040e202000180e20200410812020010440202
  | 2 => 0x2148020200028062020032002202000000e102003140e20200204842020004840202002040a202000488420200410c120200204022020002004202000400620200010022020020006202002140e202003208020200314c0202001400e2020034041202001040820200104c02020000002102003400a2020030081202003000a20200400c9202003208420200324842020010406202002100e2020034080202
  | 3 => 0x204c8202001040a2020002802202001400a202003040420200018022020034009202000200e202004000a202000200a202003240e202000480420200204c0202003240a20200104042020002006202003208520200204082020032406202002440e202000080e2020001404202004100e202002040420200144022020004880202003200620200420022020032402202003404920200240062020002408202
  | 4 => 0x85102003400220200000c510200000c1102000004010200000c010200000c8102000008110200000841020000041102000000510200000061020000080102003100a20200324042020040049202001040220200420c0202004100a202003140a2020031002202001440e2020031406202001408120200410022020010002202000000a102002140a202000440e20200424c0202001040e2020031402202
  | 5 => 0x91020020002202003100e202003040e202003040a20200000491020030406202000400a20200340062020030402202003200e2020030080202000000810200320c020200140022020024402202000000410200000c91020000048102003000e20200000c4102
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1040403010102010100
  | 5, 0 => 0x1a19011817010f0316150e14131211100f0e0d0c0b0a09080307040604030105
  | 5, 1 => 0x1728272625041701220e030b200a24042322012115200d0b0a031f1e1d1c071b
  | 5, 2 => 0x33312170d323130030d0418122f051405170d2e0a2d17292c2b120301042a29
  | 5, 3 => 0x3a3c0d0d0d3b3a030438012601390b230b0a082e2e3808370401360435041534
  | 5, 4 => 0x360c03030144431d070d030d420c12410340243a26010e3f3e04303904083d01
  | 5, 5 => 0x2101013a01393a0d044e394d01034c4b374a4939482c0d2947010d3443044645
  | 5, 6 => 0x3080d214603520101193d3045241c0d04050151504f032c450d030d01100d01
  | 5, 7 => 0x590d1658390357560d0101031704550303141d03011238013941014104055453
  | 5, 8 => 0x51030b0a5d0b0b0a015c015b033904012b0d040b03210d393c033b011204145a
  | 5, 9 => 0x3b0c03031f5d046160030322042421155f44010d0d5e03170327013f441d043c
  | 5, 10 => 0x10c39046503645d56210f013a630b011d093a0103040404036201043a01170d
  | 5, 11 => 0x26040a190629691c1904510440554f413a370f0868672166611f143a1022273a
  | 5, 12 => 0xd29296b07010117043431610331450314230b0b040a1701653903205841206a
  | 5, 13 => 0x36161f5d263c263145233a0104016b3117050f010365042b6e5839080b0d6d6c
  | 5, 14 => 0x72181a043a17170d46714403120104383801047024070117011c266f63012704
  | 5, 15 => 0xc650104040158221644014e3a0d6701750d0d0d1c22742407017317150d030d
  | 5, 16 => 0x347a080d6b047940550157450b123c0d530d26013978030f216d77266b230d76
  | 5, 17 => 0x13a6b0726044c3914175a033b0d030d3003080801013d7b3a0b67450b0a0d42
  | 5, 18 => 0x7d3c0403667c04043921120b0e35140d2239260145042601560b41011b411c40
  | 5, 19 => 0x303120d267b010b3a0304010b5581406b360d8022290103011f017f7e01464a
  | 5, 20 => 0x3450303850f393c2e10038401010d12030b2e030b0412033926042201398382
  | 5, 21 => 0x458803172c0101011253080451683d4f2e193a4c874e4a4a39261886380a6637
  | 5, 22 => 0x10385012b3a0b518b0d045851614f4508160366043a8a30216b013a3a892356
  | 5, 23 => 0x21030445393a276b018c3a015d260b1c610404093a3a0c032c17010b0a200103
  | 5, 24 => 0x5c8d041227173a27890b0a56152055365d04093a3a21390a0901543a01010f17
  | 5, 25 => 0x40b0a0465328f043c034901012d293a403a0412678e5503853a031227127003
  | 5, 26 => 0x11f0165766e120d0492010f2c03310d010191170d530d210d90128601261239
  | 5, 27 => 0x5f71516e01030352014f781112146e04126b110d6b0401
  | 6, 0 => 0x10312040401010d030451960d030101010d0193930d03959404039393010d14
  | 6, 1 => 0xa040103940d081293030d970101990d01011298040d013449010499982e9704
  | 6, 2 => 0x1089a0d03179a85040d0101970103039a049b21859a01040a9a01989401140b
  | 6, 3 => 0x3049c99040149018001010149010399010b0a03035c010d010303580d990104
  | 6, 4 => 0x1d9d019a9e019d09495c0101178503985c010d2397980d9496350301035c0801
  | 6, 5 => 0x10d3001a0940d56990d030d049c0427150d9a0d04460101979f490d490d4904
  | 6, 6 => 0x1015c03961701380da42d8f0b0a036703045304a3a3010b03010a0da20da117
  | 6, 7 => 0xd979b856b0d010401a59489010d999a4e4a01040d04490401040d320d010117
  | 6, 8 => 0xd0d0d93045c9408450196990399010b9a0a94973c9999010101013c0199495c
  | 6, 9 => 0x3360d0303013c0401a45c9f120101930417150b0a0d03010b040a1204014d01
  | 6, 10 => 0x9c01120d9a854961990401420d3c9649a40d0d17049304360401010d1701045c
  | 6, 11 => 0x9a010304399d9a49a0374904490d0d01015c0d98858c499d0d8549039b97030d
  | 6, 12 => 0x9985049b1285040104031201850d04018504989801225ca35c5b490da15c9994
  | 6, 13 => 0x1a29b2c94a4494985040d930e5c5c01015c035c970d970301040d0403858501
  | 6, 14 => 0x104010d4901a704856b9301930da0a47e16160d01a301047c010301a40da604
  | 6, 15 => 0x9a03930d01940d08019440939a01120d03498101939a0397499f5c040101129a
  | 6, 16 => 0x401010b0a939901040d265c019d04015c010d12949383850d9a989f0104040d
  | 6, 17 => 0x179a930d013a99940d0f0d0b0a0d9a9b49019d01129c04045c490d930401999a
  | 6, 18 => 0x9903a4850117934904a001611201010403243c01930d1d5c0321014901039912
  | 6, 19 => 0x10d0d012104490d0496019a03859a93a03a03012203012812a00d019603030a
  | 6, 20 => 0x5c010d9a0d9f93042139015c8501450401a3040197991704120d03129c048504
  | 6, 21 => 0x490d0499991193040d04035c9b9f01491293040104040d0b0a01499303930d01
  | 6, 22 => 0x19d850301a3158503039801949704990493040403a804942017859b49a04901
  | 6, 23 => 0x1853b01993c2901a098015c010d85a9499b0d0d01040d01010301045c010d04
  | 6, 24 => 0xa894030d0104990403031731019d5c01033f030149560b0a0d63010448010397
  | 6, 25 => 0x1200d0d0399010d0f490b0a9fa301041712033b0498010d0494035c299c0193
  | 6, 26 => 0x120385983617a8010194182e0d040403300194a80499019649a0450404200138
  | 6, 27 => 0x101a30104a00b450aa2125c9804019baa04949494039394a88501992c960301
  | 6, 28 => 0x99038401170104971745040198a4a004030399015c03850d120b0a033a9a9a5c
  | 6, 29 => 0x5004049b019b8ba46d0b0da4010d1201170d01010d5c9b85011704ac0101ab04
  | 6, 30 => 0x2c030b124985990d030345490b868501179f0d9b015c04a349260d960d0149a4
  | 6, 31 => 0x9d9d9d035c01019b04010d033903345c048585a09a0301018549010194990501
  | 6, 32 => 0xd014cad0d040d01040304045c5c16015c01034904990494490d0b1d0d6b9804
  | 6, 33 => 0x9901040d019b011c01129a1601ae99390d850f0d017201019a03980b030d010d
  | 6, 34 => 0x850103010301120349030394019a040194041697045c990b0a759a0b04035312
  | 6, 35 => 0xb94a80101030d5699015c034901010b1d0b0138469a0d011717040101012601
  | 6, 36 => 0x170326030303970d04930d010d04086b940b0a96af179401149f012299672693
  | 6, 37 => 0x98045c040303030f9d920104939d0d30045d019a0d041703b0040d0d01040104
  | 6, 38 => 0x610149032d973601019b9ab2990d97010185391c01030185019a0105049cb185
  | 6, 39 => 0xa485a0419498085c2001b30403033a9f32390404170199493d045c9a015c265c
  | 6, 40 => 0x490d975c225c969f0104031601010485999aa39a9f0d030d398a855c01a00d0d
  | 6, 41 => 0x97016520040301850da70b040b97850303010d010d03200d015c5d0da30b960d
  | 6, 42 => 0xb0a36010f1704019a9b01492c0449858512970112035193a0976c0d010b010a
  | 6, 43 => 0x4030304850d049403369b04030426216b019901a4940d0d17010d1703999f3b
  | 6, 44 => 0x9a99939aa201a4a00d36049b490d0f04083a0db49a9a0d9d049c03040f851204
  | 6, 45 => 0xd1294a80d093a011701030401040103070d3693539b0103496501049401045c
  | 6, 46 => 0x3a4a03a361d2704949385493a01a30401aa03a3990185019c3d5c0ba4010304
  | 6, 47 => 0x3970104032203030103019c0d12010303852c975c41943c0101850497010301
  | 6, 48 => 0x2c9407930303850da0040b49a4a998032c0149049412210403019a046b049901
  | 6, 49 => 0xd936b030d859d039f010d5c019401850103129685170d0301550394936b2049
  | 6, 50 => 0x1d01b3939903660d03935c010f2c01010449a4010149040b9f0b0a0b010a0499
  | 6, 51 => 0x3982204011d039404030104036b01089318171717032604010d0d0498970304
  | 6, 52 => 0x103149922010d97129f03985c8503019814560d9a94010d970b019d290d0d01
  | 6, 53 => 0x40301035604049c0b5c85049498458601179a1d1c040385129a011701030b01
  | 6, 54 => 0x30d0d0101672e560d5ca00d971fa203140d972299a05c930d941d018501019a
  | 6, 55 => 0x96012c0422935c99041285940304
  | 7, 0 => 0xd010d0d0d4901960d490d01019601039c0d0d010d0d04960d01859801930d01
  | 7, 1 => 0x9a030d0d0d0d0d01010d0d018501949a019d0d0d0d0301019f0d0d030d010da3
  | 7, 2 => 0x14949019d01019c0401039d01019f940d0d5c9d9f9704930d850d9f0d999f0d
  | 7, 3 => 0xd4901a3499c490d9c0d490149940193979c01a0930d93019a5c019303a30d0d
  | 7, 4 => 0xd0d01940da3010194945c04970d01a30d85010101010d0104a30d5c010d4999
  | 7, 5 => 0x15c0d85a097010d8501945c9a970104010101850101019b0d980d5c019c940d
  | 7, 6 => 0x9a8598010d019aa00d01010d9b9a01015c030101850d010d99945c049794010d
  | 7, 7 => 0x9649014904040d5c01010d0d0d5c0d0d9b5c9796040d0301a0010d04a0010101
  | 7, 8 => 0xd990d85980d0301049303949b010d9b010d0d0d9b0d0da099040d010d010401
  | 7, 9 => 0x8504980d9b010185980103940d0101010d960301999d9d0d040399019f
  | 8, 0 => 0xd0d0d0d0d
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_53 roots_53 6 s ws hint
  | 1 => checkCutEntry dom_54 roots_54 5 s ws hint
  | 2 => checkCutEntry dom_39 roots_39 7 s ws hint
  | 3 => checkCutEntry dom_23 roots_23 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 78 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 64 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 78 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64)))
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
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_272 : ∀ i, 272 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 304 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_304 : ∀ i, 304 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_352 : ∀ i, 352 ≤ i → i < 368 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_368 : ∀ i, 368 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 400 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_400 : ∀ i, 400 ≤ i → i < 416 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_416 : ∀ i, 416 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_448 : ∀ i, 448 ≤ i → i < 464 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_464 : ∀ i, 464 ≤ i → i < 480 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_480 : ∀ i, 480 ≤ i → i < 496 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_496 : ∀ i, 496 ≤ i → i < 512 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_512 : ∀ i, 512 ≤ i → i < 528 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_528 : ∀ i, 528 ≤ i → i < 544 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_544 : ∀ i, 544 ≤ i → i < 560 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_560 : ∀ i, 560 ≤ i → i < 576 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_576 : ∀ i, 576 ≤ i → i < 592 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_592 : ∀ i, 592 ≤ i → i < 608 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_608 : ∀ i, 608 ≤ i → i < 624 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_624 : ∀ i, 624 ≤ i → i < 640 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_640 : ∀ i, 640 ≤ i → i < 656 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_656 : ∀ i, 656 ≤ i → i < 672 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_672 : ∀ i, 672 ≤ i → i < 688 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_688 : ∀ i, 688 ≤ i → i < 704 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_704 : ∀ i, 704 ≤ i → i < 720 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_720 : ∀ i, 720 ≤ i → i < 736 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_736 : ∀ i, 736 ≤ i → i < 752 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_752 : ∀ i, 752 ≤ i → i < 768 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_768 : ∀ i, 768 ≤ i → i < 784 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_784 : ∀ i, 784 ≤ i → i < 800 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_800 : ∀ i, 800 ≤ i → i < 816 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_816 : ∀ i, 816 ≤ i → i < 832 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_832 : ∀ i, 832 ≤ i → i < 848 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_848 : ∀ i, 848 ≤ i → i < 864 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_864 : ∀ i, 864 ≤ i → i < 880 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_880 : ∀ i, 880 ≤ i → i < 896 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_896 : ∀ i, 896 ≤ i → i < 912 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_912 : ∀ i, 912 ≤ i → i < 928 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_928 : ∀ i, 928 ≤ i → i < 944 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_944 : ∀ i, 944 ≤ i → i < 960 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_960 : ∀ i, 960 ≤ i → i < 976 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_976 : ∀ i, 976 ≤ i → i < 992 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_992 : ∀ i, 992 ≤ i → i < 1008 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1120 : ∀ i, 1120 ≤ i → i < 1121 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 1120 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1121 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112))) (range_split (range_split (range_split z5_128 z5_144) (range_split z5_160 z5_176)) (range_split (range_split z5_192 z5_208) (range_split z5_224 (range_split z5_240 z5_256))))) (range_split (range_split (range_split (range_split z5_272 z5_288) (range_split z5_304 z5_320)) (range_split (range_split z5_336 z5_352) (range_split z5_368 (range_split z5_384 z5_400)))) (range_split (range_split (range_split z5_416 z5_432) (range_split z5_448 z5_464)) (range_split (range_split z5_480 z5_496) (range_split z5_512 (range_split z5_528 z5_544)))))) (range_split (range_split (range_split (range_split (range_split z5_560 z5_576) (range_split z5_592 z5_608)) (range_split (range_split z5_624 z5_640) (range_split z5_656 (range_split z5_672 z5_688)))) (range_split (range_split (range_split z5_704 z5_720) (range_split z5_736 z5_752)) (range_split (range_split z5_768 z5_784) (range_split z5_800 (range_split z5_816 z5_832))))) (range_split (range_split (range_split (range_split z5_848 z5_864) (range_split z5_880 z5_896)) (range_split (range_split z5_912 z5_928) (range_split z5_944 (range_split z5_960 z5_976)))) (range_split (range_split (range_split z5_992 z5_1008) (range_split z5_1024 z5_1040)) (range_split (range_split z5_1056 z5_1072) (range_split z5_1088 (range_split z5_1104 z5_1120)))))))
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
private theorem z6_864 : ∀ i, 864 ≤ i → i < 880 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_880 : ∀ i, 880 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_896 : ∀ i, 896 ≤ i → i < 912 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_912 : ∀ i, 912 ≤ i → i < 928 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_928 : ∀ i, 928 ≤ i → i < 944 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_944 : ∀ i, 944 ≤ i → i < 960 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_960 : ∀ i, 960 ≤ i → i < 976 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_976 : ∀ i, 976 ≤ i → i < 992 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_992 : ∀ i, 992 ≤ i → i < 1008 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1840 : ∀ i, 1840 ≤ i → i < 1856 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1872 : ∀ i, 1872 ≤ i → i < 1888 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1872 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1888 : ∀ i, 1888 ≤ i → i < 1904 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1904 : ∀ i, 1904 ≤ i → i < 1920 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1904 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1920 : ∀ i, 1920 ≤ i → i < 1936 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1920 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1936 : ∀ i, 1936 ≤ i → i < 1952 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1952 : ∀ i, 1952 ≤ i → i < 1968 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1952 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1968 : ∀ i, 1968 ≤ i → i < 1984 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1968 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1984 : ∀ i, 1984 ≤ i → i < 2000 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2000 : ∀ i, 2000 ≤ i → i < 2016 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2000 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2016 : ∀ i, 2016 ≤ i → i < 2032 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2016 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2032 : ∀ i, 2032 ≤ i → i < 2048 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2032 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2048 : ∀ i, 2048 ≤ i → i < 2064 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2048 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2064 : ∀ i, 2064 ≤ i → i < 2080 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2064 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2080 : ∀ i, 2080 ≤ i → i < 2096 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2080 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2096 : ∀ i, 2096 ≤ i → i < 2112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2096 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2112 : ∀ i, 2112 ≤ i → i < 2114 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 2112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 2114 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 z6_240)))) (range_split (range_split (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304)) (range_split (range_split z6_320 z6_336) (range_split z6_352 z6_368))) (range_split (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432)) (range_split (range_split z6_448 z6_464) (range_split z6_480 (range_split z6_496 z6_512)))))) (range_split (range_split (range_split (range_split (range_split z6_528 z6_544) (range_split z6_560 z6_576)) (range_split (range_split z6_592 z6_608) (range_split z6_624 z6_640))) (range_split (range_split (range_split z6_656 z6_672) (range_split z6_688 z6_704)) (range_split (range_split z6_720 z6_736) (range_split z6_752 z6_768)))) (range_split (range_split (range_split (range_split z6_784 z6_800) (range_split z6_816 z6_832)) (range_split (range_split z6_848 z6_864) (range_split z6_880 z6_896))) (range_split (range_split (range_split z6_912 z6_928) (range_split z6_944 z6_960)) (range_split (range_split z6_976 z6_992) (range_split z6_1008 (range_split z6_1024 z6_1040))))))) (range_split (range_split (range_split (range_split (range_split (range_split z6_1056 z6_1072) (range_split z6_1088 z6_1104)) (range_split (range_split z6_1120 z6_1136) (range_split z6_1152 z6_1168))) (range_split (range_split (range_split z6_1184 z6_1200) (range_split z6_1216 z6_1232)) (range_split (range_split z6_1248 z6_1264) (range_split z6_1280 z6_1296)))) (range_split (range_split (range_split (range_split z6_1312 z6_1328) (range_split z6_1344 z6_1360)) (range_split (range_split z6_1376 z6_1392) (range_split z6_1408 z6_1424))) (range_split (range_split (range_split z6_1440 z6_1456) (range_split z6_1472 z6_1488)) (range_split (range_split z6_1504 z6_1520) (range_split z6_1536 (range_split z6_1552 z6_1568)))))) (range_split (range_split (range_split (range_split (range_split z6_1584 z6_1600) (range_split z6_1616 z6_1632)) (range_split (range_split z6_1648 z6_1664) (range_split z6_1680 z6_1696))) (range_split (range_split (range_split z6_1712 z6_1728) (range_split z6_1744 z6_1760)) (range_split (range_split z6_1776 z6_1792) (range_split z6_1808 (range_split z6_1824 z6_1840))))) (range_split (range_split (range_split (range_split z6_1856 z6_1872) (range_split z6_1888 z6_1904)) (range_split (range_split z6_1920 z6_1936) (range_split z6_1952 z6_1968))) (range_split (range_split (range_split z6_1984 z6_2000) (range_split z6_2016 z6_2032)) (range_split (range_split z6_2048 z6_2064) (range_split z6_2080 (range_split z6_2096 z6_2112))))))))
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
private theorem z7_496 : ∀ i, 496 ≤ i → i < 507 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 496 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 507 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 z7_496)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 26 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 10 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 26 → Z 8 i = true := (range_split z8_0 z8_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_55 goal_55 := by
    have h0 : isConstB dom_55 goal_55 = false := by decide +kernel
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

end S_55

theorem low_55 : Lower dom_55 roots_55 goal_55 10 := S_55.noCircuit

def isoMv_59 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_59 : Lower dom_59 roots_59 goal_59 10 :=
  lower_iso isoMv_59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0f0f0f0f0, 0, 4)] (by decide +kernel) (by decide +kernel) low_59

def target (x : Fin 6 → Bool) : Bool := (3689142367689956816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [8, 4]⟩, ⟨.not, [10]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [11, 9]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [14, 12]⟩, ⟨.and, [13, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_129475__k11_aux

theorem PEqualNP.Outside.V_meta_129475__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689142367689956816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689142367689956816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129475__k11_aux.upper, PEqualNP.Outside.V_meta_129475__k11_aux.lower⟩
