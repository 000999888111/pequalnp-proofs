import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_110631__k11_aux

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

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffa0a0a000000000f000000000000000ffa0a0a000000000f000000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffc00000cc000000f000000000000000ffc00000cc000000f000000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffe0a0a0cc000000f000000000000000ffe0a0a0cc000000f000000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_125
def pairsG : List (Nat × Nat) := [(28, 60), (29, 61), (37, 101), (44, 60), (45, 61), (45, 109), (52, 60), (53, 61), (53, 117), (56, 60), (56, 120), (57, 61), (57, 121), (69, 101), (77, 109), (85, 117), (88, 120), (89, 121), (92, 124), (93, 125), (97, 101), (100, 101), (104, 120), (105, 109), (105, 121), (108, 109), (108, 124), (112, 120), (113, 117), (113, 121), (116, 117), (116, 124)]
def r1sG : List Nat := [28, 29, 37, 44, 45, 45, 52, 53, 53, 56, 56, 57, 57, 69, 77, 85, 88, 89, 92, 93, 97, 100, 104, 105, 105, 108, 108, 112, 113, 113, 116, 116]
def r2sG : List Nat := [60, 61, 101, 60, 61, 109, 60, 61, 117, 60, 120, 61, 121, 101, 109, 117, 120, 121, 124, 125, 101, 101, 120, 109, 121, 109, 124, 120, 117, 121, 117, 124]
def mpG : Nat := 0xffffffff
def pool6G : List Nat := [62867205809468, 115694295661688, 62901699765564]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xc29dbc89
  | 6, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x33330000333300003333000033330000cc00cc00cc00cc00cc00cc00cc00cc033333333000000003333333300000000cc000000cc000000cc000000cc00000303030303030303030303030303030308888888888888888888888888888888b3333333333333330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x26a886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf80f9fc307cf5e3bfff01ffc000f1e03c62ce1ff319af9b6ffffe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfd4f9fdbafcf5efbffffffffad4f1edbd6bcebff73baf9b6fffff524
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_125 goal_125 := by
    have h0 : isConstB dom_125 goal_125 = false := by decide +kernel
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

end S_125

theorem low_125 : Lower dom_125 roots_125 goal_125 7 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(26, 90), (28, 60), (30, 62), (30, 94), (44, 60), (46, 62), (52, 60), (54, 62), (54, 118), (56, 60), (56, 120), (58, 62), (58, 122), (74, 90), (78, 94), (82, 90), (86, 94), (86, 118), (88, 90), (88, 120), (92, 94), (92, 124), (102, 118), (104, 120), (106, 122), (108, 124), (110, 126), (112, 120), (114, 118), (114, 122), (116, 118), (116, 124)]
def r1sG : List Nat := [26, 28, 30, 30, 44, 46, 52, 54, 54, 56, 56, 58, 58, 74, 78, 82, 86, 86, 88, 88, 92, 92, 102, 104, 106, 108, 110, 112, 114, 114, 116, 116]
def r2sG : List Nat := [90, 60, 62, 94, 60, 62, 60, 62, 118, 60, 120, 62, 122, 90, 94, 90, 94, 118, 90, 120, 94, 124, 118, 120, 122, 124, 126, 120, 118, 122, 118, 124]
def mpG : Nat := 0xffffffff
def pool6G : List Nat := [64005523011644, 127914265427062, 94687762725978, 125577232792694]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 4
  | 6 => 9
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfbc3a2d63ff1200331b9a40909fb1ed0
  | 6, 0 => 0xfb022fceef1d8f74c9dcc0d174fd958254c670e04900c2cb3134806922fd046f14e06d24
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa000000aa000000aa000000aa00000111111111111111111111111111111112aaa80002aaa8000000000000000000055550000000000005555000000000000aa00aa00aa00aa00aa00aa00aa00aa0141414141414141414141414141414142222000022220000222200002222000055555555555555550000000000000000
  | 0, 1 => 0x15401540154015401540154015401540002aaa80002aaa80002aaa80002aaa85050505050505050505050505050505a0a0a0a000000000a0a0a0a00000000000000000000000015555555555555556aaa80002aaa80002aaa80002aaa800055555555000000005555555500000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432655872105872655432105
  | 6, 0, 0 => 0x8926e068326d068936c068972606893b606a893266893210689326568932606
  | 7, 0, 0 => 0x8932606
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3c1e0f3543f9adf83f8000f8001fc007bc7e3fc67341fe3003998dffffe000
  | 0, 1 => 0xf84381c007c06030398cbe01c64001f000001ffff83f9fcfffc01ff0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xafbdfeff7557f9adfffff509ffea1ff6afbdfeffd6734bfe7557f9adfffff509
  | 0, 1 => 0x5042010000000000298cb401d6620bf600000af6ffffffffffea1ff6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 15 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 15 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 15 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 15 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 9 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 0 = true)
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_126 goal_126 := by
    have h0 : isConstB dom_126 goal_126 = false := by decide +kernel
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

end S_126

theorem low_126 : Lower dom_126 roots_126 goal_126 8 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(26, 90), (27, 91), (28, 60), (29, 61), (30, 62), (30, 94), (31, 63), (31, 95), (37, 101), (39, 103), (44, 60), (45, 61), (45, 109), (46, 62), (47, 63), (47, 111), (52, 60), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 60), (56, 120), (57, 61), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (69, 101), (71, 103), (74, 90), (75, 91), (77, 109), (78, 94), (79, 95), (79, 111), (82, 90), (83, 91), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (88, 90), (88, 120), (89, 91), (89, 121), (92, 94), (92, 124), (93, 95), (93, 125), (97, 101), (99, 103), (100, 101), (102, 103), (102, 118), (104, 120), (105, 109), (105, 121), (106, 122), (107, 111), (107, 123), (108, 109), (108, 124), (110, 111), (110, 126), (112, 120), (113, 117), (113, 121), (114, 118), (114, 122), (115, 119), (115, 123), (116, 117), (116, 118), (116, 124)]
def r1sG : List Nat := [26, 27, 28, 29, 30, 30, 31, 31, 37, 39, 44, 45, 45, 46, 47, 47, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 69, 71, 74, 75, 77, 78, 79, 79, 82, 83, 85, 86, 86, 87, 87, 88, 88, 89, 89, 92, 92, 93, 93, 97, 99, 100, 102, 102, 104, 105, 105, 106, 107, 107, 108, 108, 110, 110, 112, 113, 113, 114, 114, 115, 115, 116, 116, 116]
def r2sG : List Nat := [90, 91, 60, 61, 62, 94, 63, 95, 101, 103, 60, 61, 109, 62, 63, 111, 60, 61, 117, 62, 118, 63, 119, 60, 120, 61, 121, 62, 122, 63, 123, 101, 103, 90, 91, 109, 94, 95, 111, 90, 91, 117, 94, 118, 95, 119, 90, 120, 91, 121, 94, 124, 95, 125, 101, 103, 101, 103, 118, 120, 109, 121, 122, 111, 123, 109, 124, 111, 126, 120, 117, 121, 118, 122, 119, 123, 117, 118, 124]
def mpG : Nat := 0x7fffffffffffffffffff
def pool6G : List Nat := [102630197459034, 117850605370469, 60607750823484, 126681056164982, 127918577900150, 64245921965372, 117901942406264, 64005538014524, 121183297420406, 102508510461048, 65074852554044, 119143724964668, 95791584984154, 127918577171574, 65109346510140, 128038836255862, 62867238246972, 58675015604796, 128017363393142, 87063808130405, 127781138946678, 59503942788412, 127797681273976, 118048508172920, 128038836984438, 65109211044412, 126917279366262, 128017361419382, 102630197443674, 51811523059260, 33458587788634, 49878787382844, 49878787906108, 49612499278396]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 3 => 3
  | 4 => 12
  | 5 => 98
  | 6 => 971
  | 7 => 2904
  | 8 => 1262
  | 9 => 57
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc92cf6d660c754bd05a061dd
  | 4, 0 => 0xe4b17183dff0e3f8ae690965741ff10265a88f144d17139c4c4de42e2f6e0f912eb014c42c8563122935240d067e80ff
  | 5, 0 => 0xb57c15d5b3582c57b29a318ab17ac84cad1f40d3ace4e8daac561165a3e9ca61a125c95c9b20a5779ae35a8b9a202c4699f3a829925bf7d88f763cc88e21a0048dcecd538db836b48cf80f348c8d904986c58186847ea0558078b4d17e384afd7cc66c89784b5e84769c3463739b5d337396f30372ae947871ee9881708477456ce4cb5d671e63236586a2ef63db00be5e79ee235c4d0c9059feac8d57a4211753f8070b4fff97904f0d0f044dd3245a4cf0bff0477f04344497ea894379bcf5394773ea3253262b2fdc90bc2e22b533290fdbc128ef01b72679a0b8215384012073dcd42002c5381f0d4aa91a3e2f430fbabd570e8af496048707d8039a3f1d
  | 5, 1 => 0xfccef33efb660be6f80a0dc8f4202e05f0e59509ef3220e8ee81af48ed00632de9617f9fe8169189e653f1ede5b089bee2ab485ee1a7e3cae0691f84dff8b9a9de177c8cdddc6a95d8a44b6dd0b3ba32ce9f36edce8587e8ccee249bcbe248b0c6501b83c54a94d5c4cecf68c2dd8b26c2a5713fbf22ccd1b9daac5cb970bbdfb90e3305b6dc550d
  | 6, 0 => 0xd342cc50cfe3da50cf29b780cdef9430cd7b27f0c7c13100c524d760c4ba6c60bfc75700b9e7ac00b8248d40ae0a36a0ab6fe310a993e910a336b660a2f024c0a0e611b0a025bc109df992209d210e409a901a909a6826d08d6063608b32b87089058cc0868bd1b0827447f081eb31607a1fd7e079a016a0782753b075a15f806fd25fd067903de0639899705cdd9770557491404d38400047c4d100461677a0453b61d0430b5c10425aabe041cb5240413ea6d03eb20ac03db60e6038971e203787ab3035f6a47029db8830269efb801e21a6a01d15c3501c6b55201b2dd8601b1e652014e0163012cd39a00eeac4f00ba61a1008e1edd003fdc580025a6db
  | 6, 1 => 0x1d49efe21ce117df1cca3c8c1c866cca1c7f7e491c5dc9691bc898e31b96c3df1b65ecc01b56664e1a9458241a7343021a6936611a06502e19e3636419ad6dcc197c51d4192e0ced18e8d3af18ddd26b18a12d6d1889c7d017f6bf5a1712816316cef6ae16c4b6ed16acae38164fd0c116294bc414eae92314a16de7149a981914904833148a05c41486977c14820ea5140170be13dd6ef313d2d9e813b5c90213abb6651364d5031360598e133958aa12f62ab612bc0e0f121c7c2511cc76e711b8ea1911a2537a1127472c111b822710bd9fb31063bff30f78576d0f6eb2f50f1af4d90f16fb550e1b86440e0ccdaa0dfdc9e40db140450d4946070d38d487
  | 6, 2 => 0x2c14dabd2bff45f22bf15cb22be746942bdc3c432b628c232b391a362b1910e72a9be54b2a286c3b2a0d106829f3e25d29e6342c29cf49fa29a77f2f292dce8e289d38dd287c928627d3e72727d0ead3274de05627219b93270d9af6270776a426d6620426b25dc426ac2c2a260a11052554cb7b250fe622249cf1e92495a00a241555042411389c23ef9b3e2385dfde237e8f152331b64e232f8d6f2321f02c2319360f230de6e322f6c6b521fe232b21dc6a5221b7d72220cdc2132039200b202af72b200331371fbcc3f11fb82d731f8e1c2a1f5256e11f2a9ac91ecd77511e4b88a71e0a490c1dfe42be1df3d75e1dddc4ef1da893cd1d92dff71d7b666a
  | 6, 3 => 0x3f53da1e3ee76fb53e8164863e7eb8b43e67d4783e0f3ed03de5acac3ddbb5d13dd55a553c6d37a63c3f3fdb3b9962513b49bbed3ac671d33aa615583aa4eca93a833f093a7b6a573a0f56053966329b3925c74f386e5ce6383c0aeb383a897237ea9a4a37e1ea7f37dbcef537c2cdb137aecd143794270f379253b9374489433701c371367da9ec366fd6a2364602ee353b3ae2351f1eb53436694833a84f053382d4ae33019c0032de056a32abe6ee32929f4a32836c813203e59e31c3226a3125b9993101187d30cf05a030c62144309ef894305046db302f142f2ec2f4722e71df732e6a66262e14d65c2dbbb41b2d99b7342d6f445b2d36ddc22d341ee4
  | 6, 4 => 0x4f624fcb4e8343f54e5d17a64e50a32c4e3ccd774e3ca28f4e16e13b4dbb29cc4d45f8c74d1bba1d4d0e69c44ce904d24ce779a24c861e9f4c5ebc094c1573b74bf38a434bb8ec8c4b90a4104b8c54634b849efb4b22e12a4a96d9d44a722e714a219f004a03939149e9a4b14934b19b49106f1148f42a22487d0113486bc34147be6dbb47bdd9e44773b77a46db0e0f46d9b8fa46c7a7ec465c68cb4648437e4583a2c144ff6e6244a62daa442f1a904416949943e52763439a51bf435a6b014339d788430e694442e3ecf742bca44b4268dc25420df0fc41d63d44415d665b40bb42dc406b1781400170b14000cd713fda365d3fbb225e3fba22c13f73f343
  | 6, 5 => 0x66e57bd366c0178465c0bd2a6592009065296ace6425a81963f582ff63c23867639c3f3f638ea1b2637f57816376ddbb62ced510628b6c5f61f71ba261efff0161b1ac7961a6ee4c611988ae5f0ad68e5ec66c005dec8e925dc37fc75dbe5cb95d8c6fa05d7424db5d3febd55d265a655d1ed61c5c8e68335bbe0abb5b98ae1f5b8249685b288d8d5ab6fbef5979636c5960bc74595fecd9594311d4591270ca589395a9585d18a5581fcdba5795df4757141ab55693639b566e542855f7757a55e3668d5511504a54e61ebc54e4eb8f5439c86f5422f077528afa8b5286840d526fa4ae522f30925142437651371e345105bc2e505c547c4fcc65764fc10e20
  | 6, 6 => 0x77672ddd774f1a72773308717718ef5676e0827276bf3d95769c346375e2df49756cf263752cd8757526b2bf752128087486054873dd708d731c3dae726bcc0e722fbcab71fb1f4671ec04df715c998971543d5f70ea7ff370df193e70c1576d706e2e007009635a6ffd165c6fcbdcde6f8715ef6f6609b36f40b3bf6f248d156f1ab43c6e86297b6e6321526decebb66d609c6e6d5400086cdac8c06cb2075a6ca27dc36c3ac7f16c3164726be5c1d76bac12ee6ba6a15b6b1da55b6ab0a81c6a321dbd6a2167896a01ee9269efa3fe69b18abe6995adb4690cf39468bc102f6860374a67daf66267d53a0b67d056d06791225c676bc1a2672082c966ea29f7
  | 6, 7 => 0x88f453db88c4b2de88864e97887d42da88528dfe87d8fa37874ac22a86bfae6b86b4123186adeda386a308238698c791866c5eaa8666e3e186166edc85961563858214c6851f8768850b4e9e8435e2c0836b2d9e833fe8aa82c3d7f78272089e81fee29a8130d180812efffb80c5e76e80a21bf2808fc40d803e318b800b7c407fc6f6717f54d1e87f1601b17f06f4957e8833e67e09186f7de437d37d841aad7d44675f7d3228027cbf41307c6c7ca37bea158a7ba544237b60eee57b44eb377b3473677a3c504d7a18d3df7a13624c79d1356a79cd74b179cac38c7957d30d789afcba787a733e78774a4c784b5e84784495017834c3c7782628df77d5a3fa
  | 6, 8 => 0x984ee85797df2ec69771b0cc97701c4996e83c82967f79949679035b96785fb7965048c59582e528956d277095614f7e9538c189952fc5509505888294b7b85c946ec9809444500c94384f2a93ce00cd93a4da1d9383b22893258df791bb466191a07a3891767a1d915a94a6914129c3912426c790ca25c890bb3b1a90952a70904baf34900c1c408f1e3bb48ed6a7a98e8c71488e3bd6d58de1ccac8d28827b8d1e9e678d1c4c9c8cf978fa8cf0d11d8cdb9e198c9852738c6869e68c35292c8c0406fe8befd71f8b51ee1f8b407c218af9847f8aef07ec8ab1f0138a8531b28a5ca7748a4ae1f88a2d2f768962e89589553ce1892a8609890e09fe88f7b8bf
  | 6, 9 => 0xadf4fb33ad90c75fad761784ad73e1baad050684ad035645acf9f887acf537c7aced3afaacd91e7dacd771dfaca7f892ac79994bab32c28aaa63bd7ea9f3d39ba9b0943da9aa585fa8df8915a87b7224a7b291d6a76556e8a6a64385a67d5d85a513e883a4a69190a4a64133a447695aa4416bbaa38273fda359ab5da2c2fea7a22f2a2da186f455a169a27da15280b4a0c7e4d0a05a5d9aa049fd27a038174b9fb031a29f9026549f649c369e6ab0ee9e284c099d588c439d37516b9d0b7e099cf6ac8f9bbb8cbe9ba2a8d69b58a68b9b525c839b119e5d9b0223519afdd9929aef140a9ae1b1769a6ad2109a3e98f299fb7dda9939a03999259f9c98f8396b
  | 6, 10 => 0xbd1ebae4bd12c9d2bcd2f139bca3127abc46b902bbdce0babb2d2455ba8b4b9eba1a5619b9ef5774b993056db96108cfb8e0c9ccb8bcffa8b798594bb78190aab722fae5b6f44cc4b6eff753b6e83315b5db9014b588bfa5b576a7b9b528f8a2b4a0b5d6b49fcf30b484353cb45c9cd5b44879b4b402af8fb3d276a7b37d4853b373e3d8b36cc8c7b35d0ba9b322f903b2ec5e5fb2e54d4eb2536edab2307e51b21a17efb20cd1f9b1f8874db1d32704b1d22397b1d0f9a6b1c02771b18baf0db17d3180b169cf96b15546e5b14341cfb093c135b05f30e0b03e0186af918876af38dd97af2a40baaeff87bcaedcbdd2aebf6d90ae853c4cae723925ae3fb19a
  | 6, 11 => 0xcf8c2981ceec9887cec49cddce2b89f5cdebf26bcd1abe30cb78c11acb075d15cab14746ca1b608aca185873c9ea05a5c9bd8188c9aad6a3c9a55bdac9439cb4c91303dcc8eb8343c899007bc88db8c7c882074fc75b8147c6f4f36dc6d2baefc6287010c5d11767c5cf0c20c53009ffc405e489c4009e3ec34f7e96c349f439c31dc0d4c2e9d613c29098a9c23c05efc1f39758c1f01aefc18e893ec14d4ac5c14745bec11ed75ac0a1405bc07870e6c04af9e9bf5f408abf557c39bf446e33bf2e0c2ebf267e6cbf191d62bee3bc1cbe90e0ffbe89cc09be74658dbe1749a2bdffc402bdf8c20abdd9188dbd9d034ebd922334bd821013bd6ee8dcbd3c3391
  | 6, 12 => 0xe08dbd31e072f5e5e06711b4e0646929e05d2cebe0548261e050451bdf6eee9adf4548b4decb2d2fdeb46dbede7f9658de2f0997ddb96640dd9a7ed6dd5f1ebfdcecd902dc8ea2ebdc0b9eb4dbf6ff43dbcd7b5cdbcbd794db8e3ddddb57de1ddb564832dadd3e9bdad50944dab028c5da99f2a2da613f44da2763e0d9dd9ad6d9ae14b5d97ab649d9100edad864823bd7d9f294d769e0c8d755e02bd6a84ca0d6a4eb6bd63d5dcfd5f30e69d5a8caf8d59a1703d542cd18d4c30969d4a51f1dd44d5289d363ba75d2d8af2ad2d3d4f1d26ab654d1e86fadd1df8b0ed1bd4120d17df4cbd12d4ba0d0236fbbcff8a863cff5ec56cfaa1310cfa2f989cf8ef8ec
  | 6, 13 => 0xef069d33eea976f8ee67d3e4edf48bd6eda968e4ed9c8941ed156de7ed0ad447ecf4126decb57cdbecae675aec261583ea946691ea8bbe00e9680186e95a7e73e950a5a8e92396c8e8dffbfae8857db3e87286f7e84ea288e83c8054e839ab62e824142ae7c80494e7ac0757e74f12ace704dad0e6e12b12e6d62080e6c0ebf6e6b38365e692b15be65e05c3e630eb4ce62fe16ce5fc3eaae5f2eacce5b089bee5643b87e55e0131e546c071e508611de4f32b28e4ee959ce4b04cc2e3c18bd5e3bad233e34217c4e3157cc8e2f4c0f1e2b3ffe4e2640ae9e2538373e22e7fdee1f7783be1afe99ee17163b2e133f643e0b8a0f8e0b32b4ee0a272b6e0971e74
  | 6, 14 => 0xfc74ac1afc668dd8fc357b4afbf21102fb8af428fb8a9c1afb497e87facd380efa9a7e07fa811ebafa805e35fa49496efa17c060fa0dd9daf9b2fe89f9a917dbf9871a24f90f81d0f8b9c4d5f8a87676f74b0d6af724f3eff6f23ea4f6df2d6cf68dd124f646d690f6216fb9f5fcc415f5d78a13f58be432f55f083df510a545f4dddfabf490ecd5f46e940bf4219b91f41cddedf40cd23cf3bbc866f3a6e848f39ac5c8f39a72b6f3284a41f2f5eef8f2c574c6f2a24c2ff29aba81f2543e05f248ef08f1dd7e59f1d43140f1a38a6ff19972a6f185ecf7f184b3aef1142803f0cee823f0a39f4af08d96bbf0036793f00271dfefcf1f75ef72f422ef51980f
  | 6, 15 => 0xffde7b23ffb3482eff20719bfeb0d464fdd7f2ecfdd1b0f1fd7c8126fd58ce12fd4f9978fd0a8ec6fc8ff7db
  | 7, 0 => 0x6cb4f900693111506702c4b061fa53006088b0005f79f4605f64e7405f3e1be05d95f5205d5d5b505c0efa005bbb0bd05a2884c059368410587632c0562d82e055d923e05566afd0538722e051aee4604e05b2604d04f7504c8ed3704c274a204999e05045ad5920453a71604532787044cb4b0044817e3043c606d042cac6f03d1490503ac647f03ab2eb50354285d031333420308928503037fac02ff5ee202fecccd02f6ee5302f1115b02d6b59702c3a51a02af43b602a8b1740268c7ad02225ac90218019b0209e45301fe7fba01db182601d9bbc601c0a2e701adefc0016e3773014e016301337034012e842500e3454100ddd24000bd337000569969
  | 7, 1 => 0xc51f0e90c49e7480c451f2e0be626c50bda75390bb16cc90b802fe30b54e87e0b5267ab0b4e86960b4507a70b39e2650b37ca880b36d09d0b27aa5a0b1c73410b0790860ad5a8130a9bb57a0a91bd830a6cb8d80a5779500a54bc5a0a3ba75e0a35e04f0a16031a0a15f3e70a03363809f56c9e09e8b8d709a901a909928d3a098f4acd0983d0930975d7d2092ba00008ff05a508fed20308f56b6408b6721c08b4f0a308b20ca8089a90f10891d3ec0864dcda0858b50d083f91a80819a56c0802870e07fc343f07dca6b807c502a807b3f6a5076ca8b5075c916d0754c3170752c675072f7f9a072b8fbc0706b2c407053bda06eb86ba06e6a5af06d3b6a9
  | 7, 2 => 0x139202bd137d159a1354b8f513525e141335302c129659da12456c1d12373fbc122f385d12244500122291eb1217d218120d0f3e120bfa3c11dd249b11af082f11a581a21198a3781184775f115b86231129b4bb1116dee6110d86001101aadf10ffcc9c10e7aa0c10daede310c2f5051092fa651090d49310820ec2107bd7e210711859106e8c78105286ac103489f2101631ce0ffd77280fc744db0facef040fa5401f0f4dab8f0f14147b0f00e9b30efe9d130eb96b4c0eb4685e0e9bbe830e34febe0e150fb00dbc6a100d8014360d69f8b30d4d055b0d3044cc0d2a74c50d1cb5990ce1d5850cde70a10cd5dd230cd582ae0cd142340c965ca70c52c671
  | 7, 3 => 0x195324bb193ad3a71931313f1919e216190ee44f190d62d619011df918e4ea4e18c96e7718a9740018a1d522188ddd571874ded0184d54f6183573b7182592c01815c0da1806591117f731ec17f3691517bf34b417b81d93179f56e01776e90c176dceee175808f0173e0bcc17291e9617219a4d171b46a817115e6916f4d72516db87d51685948f16672ff0166030cc165ad6cc163d2d17162398e1160187df15e7beba15e1007b15c9631715a56327156c1f631566f70e1557faf4153e33c315383566152fb4ee152e33751525feb914e9bf2214a557e014a2713214994579146ac20b145506421443a9331403919013f3707213db80c413d5a2bc13cca60e
  | 7, 4 => 0x1f3c79491f3b29621ec9a6f71eb734a81e8a09ba1e8773b91e54eed61e4bb9171e2ef8a01e26eaf61df8bd821df847301df150721db97ebd1d821bb21d47c8c21cfffb461cfbd5e31cf51ab41cbc460c1caf01861cadccc41c8e841f1c81d0e21c71e4881c5e9a9f1c355ec21c1b4f211c135e181c0f84c21bf9dfd31bf5e1041be5404a1bd7173a1bbca6341bb5f8361bb470aa1b77b3c31b688d7e1b5a390f1b56186d1ae869901ad7126d1ad32a771abab8251aba81ea1aa030a61a8af6b41a82b8fc1a7a907b1a62c6ea1a565cc819f6988819edad7f19e3636419db075d19a4fbc219a3b79719a37236199cc2f1198d37cb198ad642195bc1fb19574436
  | 7, 5 => 0x252c5761252993fe251ff9a024c6e28524b2019624a7126b249ed592249c838b246cacb8245979bf2457c9732434e1ee23f4142323daaaca238c1e28234eb8fc233bb58923283cb8231f235d231151c2230fb7c52304fb0d22f80cc922ee679722de9fba22c8616a22bed46022bcc22e22b6f438227764612273fc402271615e226e5fe42262fb7b224177ba2233433e22290fc921fc1be721b89a8621af3d442192358f2174f911216f511920e0c95520d44a1520c57e8d20b16fa020ae5540209f5c862095c482208cfc252086e9f0207c9ad7206a9523205b4efb204a2fe5203127332014f6c6200418631ff036351fb9757b1fb1783f1f5c86281f546afd
  | 7, 6 => 0x2a4653372a23f4e029ffda8d29e3487529e0b7ed29cea10f296ceded29689b07294ccd72293cc1c12936220b2931c029291d786d29118cb729018c1128e9e73f28e7344628cc5aa928c747de28b48a2f28a985ec28a5e6ce2899f5ac2888edac2879f2b528727a44284d8d95284616bb28124cda28025eef27f01d032799272d278b7ca5277d11c12773b8db2772f399277030e42763609f2757fe6827480c6d274327e326f3c01926a541f4267858ab26668a4326653d7e265d76572650a4c8264d6d51263ee7db263428a3261946f32604191425fbf88525e8860825d0e70c25c8bcd825a9658c259602d1258bb77b25621456256155802549b7ea25490c78
  | 7, 7 => 0x2ffdb8462fe11d9c2fce003c2fbed9f72fae21812fa77c282f996bda2f89bf642f8501c02f60310a2f4f3ae72f3c8f962f3605002f1cdf502f0fa6db2efc0c8a2ee22eff2ed47f692eb0408d2ea7b6542ea3725f2ea2529b2e7a9d432e5aef112e50538c2e44bd4a2e30869a2e2d98992e17c79a2dfeff862dcef4e22d9f33e42d993d4d2d8fa4172d6574822d458a992d36a8552d0bae422cd3970b2cc6e9a02cc663a72c76e7bc2c3280dc2c0bc31d2beec9102bdc3c432bbf38c12bb31bf82ba9d5592b895bc02b5f5dba2b57f9062b46e2812b4332852b41ce8e2b30777a2b2ee6b12ae907422adb17f52abb391d2a95d5372a90604b2a6230c02a5c92ff
  | 7, 8 => 0x3547af68354007b03535c065352c5bc1352a871634fd8f9434f621a834f5a8ff34ee810e34b1ebf2349c32e3347ab70e3442dad03441319e343f147e3435bb983416267d3407c4b833fed9d133d3f99b33cd87bd33a2557d33a0c5fd339a8ba2335a973e33534b4133488212332092d73315346132d8423c32bdc41632b82aad328181fc327dfa05327d376f326242f3325fc724323ecc8f3233e70f3204fa4d31cb1f32318250eb31812031317f65343164e7e83151dea3311bb38730f9a46630f8a76830ed730b30ea050630e893b330d78cf930c1874830be633530b353c130b1fb2c309ef8943068dcd83056d5993052aa5d302f2def3029bc5c2ffe6520
  | 7, 9 => 0x3af7f12a3ae77a163aa4eca93a73dc373a6dfa2b3a292a323a15bdcf3a12801f39f0b0df39db945139d4aad939c5acda39bd81ad398866643975eaa03960c47f395d73d2395642ba3927368d3918c5e239170b0e390150a338e602e4388af8173878e26b38620156386169bc3832967a38153caa380bdca037f5fb6e37e6fc0437e6f41937e546ce377e35a0377d4003377d3bda37472b90373c43c53734ec3337235dc3370cfcf836fdd85436fab80b36c87d1936c2c61036b8760236ae235836a54b32367e3a47365a7f0e3652973f364a85543621d650361b784d35e429ae35dbc0e435d2ac5935cc9a9f35bd43ca35bc405d3582d5673575812335541c58
  | 7, 10 => 0x417c3ffa4173eeaf416c2cd94168482f413e9ec74128b858410fde8f40f22e6a40cb0ceb40c2729c40b38b2340af3918409b8bc24080d437406ff8b6406732c9404389864019330d400170b13fd7371e3faf4df33f66c3a93f61959f3f4384b93f1eecde3f1d89ce3f0e12cf3f0ca2f23f0028873ed3e4373e87621b3e86b4693e7ea2cb3e59480b3e43a00d3e02b9c43df1af803dbcd7213dab0aa53d6d90453d6446dd3d42acdb3d3953f53d3515db3d0b30453cd6087b3ccbed2f3cb5178d3cabcc2d3ca71c6e3c763adf3c74cccf3c5ebc873c58ab683c2cc8ec3c26095c3c1464d73c01a6cb3bdd40a63bd1a9983b8dcaae3b6bad703b49bbed3b0369a7
  | 7, 11 => 0x488fdcb7485aadf048471d16483e998a481161ba47c2e0ae47a7ff0847690df247555d4e473a80d7472c79c2472b46ac46e07fd846c41dad468b8dc14637ed5d46343317462622b546250cd24615535e45cf858c45cebaee4598f8e74567e38b455f45b645570b5645553f88454df6fc45434052452fd3f8450872be44fc48b044b4b444449786b14482dbe7446036eb443ebf0244376a15441b4f5a44046dfa44000e4543ed5e4243c390384365acc643595ccb434e2aa44345535f432d4a3a43288c96431a005943028fb842e5da0542aa23dc428bfec1427afdc5424ae69e4246cc51421a610e41e127b141dca50e41d63d4441d1236f41ba6c90418468ec
  | 7, 12 => 0x4d849ff84d5727714d3320ad4d25200d4d00fea84d005ddb4cdeec904cd089404cbf4ce24cbe08404cb89b3b4cb0d6d94cafc42b4ca055284c83a5fa4c5cf5284c574a4d4c44d5cc4c37c6724c33e35d4c30b8a94be803844bd606374bd466e34bcddd2b4bc22b444bbd02394bb054c54ba9c4c84b96cca04b79d37e4b5bdbda4b49022a4b33ffe24b1be2924b0b215c4afbefe14ad8304c4acce9f94ac391134abd17144ab3b23d4a9e88914a8dc97d4a8523904a77870c4a6df7934a4e73654a128cd64a122ea24a0ee07149dd75b749bb342d49a2a269498c6bec496638ed494dc8ea4920ffe5491614e1491384b748e36a4a48d96bda48a6f85548a0f85a
  | 7, 13 => 0x53b17c57535ac81e5359c2aa5336fdd7532dee845302960f52f635d452e70f8f52bede4352b0354c529eb812527949cb525f7f13522f72ed5205269551d60f3151d1e6ce519112a2518db77e5143c95d5127f86d51187d61510e3f3a510595cf50ffbcde5091884c507963dd506dc031505711a450460de85025c54b50216f3b50204d7e50163bdf50145d9c500991ba4fdc9dd44fd24aa64fbc61ec4f9b58fd4f85a9594f5902df4f3b85ba4f3155844f2366ae4f084cb34ef179db4edfaee24e8b04ec4e5aeb3a4e50438c4e4f973e4e3b135b4e0b11554e04f6154deb8f024dd4226b4dd0c4fe4dac8f334da79e4e4d9b1f0e4d964a314d8badcf4d867659
  | 7, 14 => 0x582e95fb5821f3d6581dde975801c42a57e3cfd957beda3057896fd0575a3980573a159c572ffa50572a36625725f4dd571ac8f057105f8757070c4f56fee7b256cf2e8f56be6d8f56b52cfd56b5173b56b3e7e056b38935569d4a9c5690d60d568b7174567d76b85670b7aa56650c9956522feb563011c75627727b560077d455eca32755e5f96d55d28c7355d15a3455cf124055be50ef55a56d075584b287556ef3b35568119155662b08555b6abc554b87375540c7ae5504e78254ff352254fe576954c5c3a154a85da1549851f05497707f549072755476faa35462dc165442c4755422d80d5410e65d54101a5e53fe502253e2c52953da855c53b74a9a
  | 7, 15 => 0x5d343a3d5d2a089a5d2039a05cf146355cdb3aea5cc5c2d85cbea7345cb7b4485c8581a55c74f67a5c6f7e7f5c6f44e05c6f06355c5f392f5c5942e85c4483305c4423e25c09abb45bf9ce315bf24a2e5beaa7ec5be9bf4c5be04d1b5bd7019d5bc1c96e5b73dee65b72c7095b4625215b2f385c5b255c2c5b0f29b15af9d14a5ae670115ae63bb05acaf7bb5a9e3d925a9d9cf05a9269665a6aa0d55a6a83db5a659f515a5d21cb5a5679105a4cc1585a3f1ea55a38e5075a25d20559fde2ca59f8d97259e7324659df87b459d3124059cbb91359b96e7759b2f5d359b0721d5998ce0d5971588e595a8fb5593f69f9593190ac58ad262f588f44ed585f81d5
  | 7, 16 => 0x62edcbef62e8ab4962d1bbfe629bae85628ff35b627e3655625000bf6236c44d621c3cdc6219265d61f799d661f330ba61c56d4a61c4ca0961c4648d61b5560761a38306617c700661779a3b61534d43614187b86129cfc561282ace612176f461125dfa610723526105ed1760d4b51860b4ef9f60afac8760ad96c660927ba8608021b6607aee0f6078bfb1603392ad602730d0601628c45ffdce635fe8db155fd6473d5fbd65735f80e1005f722f0b5f57bf115f0410315ef5e3255ef28c9d5ee1b02f5ec75b615ea905645e7a70745e21f32a5e1180a65e0501665dfd2e695ddd122b5dd98a345dc8ebe65dbf7c615dbe5cb95d85382e5d81b6995d448e25
  | 7, 17 => 0x6974e50a697306c7694e584d693ba1c86937a9b768ef120d68e6710468c9207468c8a28a68c831296884795d687693c6686eb7e9684275cb6810f87c6810395f68055a7e67f50e0767ed2e8267e87da767ba188f67ae4f0f679e9220679d2e7c67938b90679287cf67886c8367719d05675f9fad673f4c28672ca3926714e3fa66fb95ac66efff2b66e9484066bb576e667c5d7c66545b966602c52a66028f3c65f834e665e1950165a3f96a65a37ef765a2e46865a07173657fefb36571bb376566451d653b971b651e9df964e7d4c564e4a61b64a7e10a647e4f746477d9f7645d12ab641f414e6412c20e63d7187c63b3586e63ad1c90630a18df6303950a
  | 7, 18 => 0x6ed9ebf36ed4b0a46ec677196eabb4126ea37a076e93a4626e6c0d696e4b3de56e3170506e295eb96e1219f96dee6d9f6de910696de78ef06dc9ac696dbdcfcb6da4f2636d6e40fc6d5cf94d6d3ac26e6cfe8d256cfe579d6cf2dada6cf2899a6cec92016ce793366cd839ce6cba44456c8e4d4f6c8a5b1b6c8448876c3955c36c38bf4e6c35f3ef6c3342826c269d1a6c0ef7276bdbbe3f6bd4e7c86bcc5de36bc734426ba53ddb6b9f19b56b9178b06b7f01cc6b7c8a826b47c2456b34f9f16b12ba756af5956d6af397156ac05b686ab70fe66aab08bc6aa272886a9685666a5ed3c46a5d6d8d6a40c5b76a19099f69d17f0b69944ca76989a0f669840b4f
  | 7, 19 => 0x7567283f754723c5753cd87c74ffc07c74fe44c9748abf9d7480cfe8747e9d507477b381746f70fc746f14e6743ee0ce74371f617431651f73fcdb2e73f21ba573ed845973ec8ea573b93c3b73a42ebe73a2ad4573803e2a73728860736600f473528da1731e70dd7318b35072fb49e772e38dfd72dc285772d028f172cc7d5d72b66a12727fd650725d13127251f0aa722e46e571f93285719cff2c718fe5f47186a60771809d01717341e4715f0c547154dd3a7126117f710157bd70ff8aad70eaf74670e818fb70d4c4cb70ce1c1070b1481870abd6ca70988420709007b3708c04e07063380a70509656703d20ac70303bef6feafa706fc74e8e6f0d3104
  | 7, 20 => 0x7b1c64b67af6e92c7ae5581c7aa4048c7a9af9cf79f31e1879a807f8799459167991e5e679604e49795538f879478440792b006d7911f3f07900302378fac20b78c7fc7178b9629278af36c178975718788e60a0788830f1787729be786ac26e785591a8783c078d782cf907781831677806fab37802883377f6ef0277f5cd5477a84a1477a64452779190027791050e7784e28e77848f7c776d562d7759e183771892687713c9a1770022c676f2570576d5b56a76b79a6b768628ac7684d7477654765276497d33763e5acb760eb67b75f169c575eb62dc75d861e675cfaff675be4e0675b65fd375ae762f75a999bc759e330e7591086a758df98c756ed074
  | 7, 21 => 0x8141899c8139b63e812d36fe81123de180b868b780b0623380761e00803e318b800b7c407fefb15a7fdc2dc87f9565377f6643967f1601b17f0d5c5f7f01dd537edf79a77ebd748f7eb5203d7e36f1407e25f20f7e1d1b7f7e1641fe7e09bf007e0913087e01dd267ded75287dd0fff87dbea5f77dba790d7d9d1b4f7d96e0037d7f39fa7d71db577d58310d7d4e079d7d475ee27d3ddfc77d2177ed7cfd474b7cf4007c7cc503b47cb06cc97caee35a7c935cda7c8e66227c674eb07c4de4f57c3eca207c049b887bf5e21c7bf2df207be6b32d7bd4fcb57bce67de7bc7bc8f7bbd82d77bb75a647b92d5907b87862a7b6994847b4e07a07b2246947b205a2c
  | 7, 22 => 0x86bc3c3b8698f625868ac88b8687d54986815118865fa3068645f255864107b185fcbcd385d9911b85c8c0fd85ad787d85ab29b3857a9b808550838c8539a407851fcf6e851b1d07850b4e9e8502f29784e4168c84b70d6c84b54a5f84b16c7584a63bd98494ef1284931988848f9194847892e484554d61842f58ea842ce847841b1ca483ecc9d683e9d2f583d8973a83d5cc5e83c897e983bdb7d783b3d10983af9dc38395fa12836a57f883631c42836042e583420aeb83134f6282ee4774829a64a38285c6918266625e82649a2082483f678247229d82125c3081ab1ba08191f8fd81834a0a817774a2816145a2815e45788159c9f08158cd258142ead8
  | 7, 23 => 0x8d44168d8d32f1478d31ab898d2739828d1a424e8cf3e6278ce575f98cd964bb8cbb457b8cafb00e8c9d484d8c53b7df8c3351a28c1c911a8c0fcc978bee0bd78bbbbc3d8bb8ea5b8ba885288b8c1a448b7186288b4ec28a8b41456d8b313f378af201d28abe55c88aa6c8a88a9f34e18a89fb078a61e86c8a4cadd08a0e8f9289fc154189fbe1cc89e0e4fd89a4f14a898eedb2898c180c8973e9a4896d434e89260e28890870db88f7b8bf88ef5cb888dc4f8288db1f0e88bb8eed88b0944588856b3a886a1e11884a06e788100a5d880cee8687ef607b87bd0df287bc1b0787629a46875bae168754db4c8747b9948746381b872c744a871d826186cc72ee
  | 7, 24 => 0x92a4fcfb929de29c928f3749927c3e88926ace639267466c9254013c9248a43492165aca91e1bce691d10b0191c97ce591c827d0919a97cf91945fd99181ceca91748ace9172b72491519451913c23b7913362cd912d4e19912ca47d911ba78c9113a2ba9110fd659110daea90faa97290eb635490dcb83e90c20f4b90bb3b1a9079741d907799549041d0df904022009035c38c9021a2cd8f8897868f4736618f212ce38f1c361b8f0d1f5a8eeeccbe8ed7b53c8ec5d16a8ec5cd9a8ebddac68e8f31768e7adc4b8e51afca8e5016ba8e2833808e2367cb8e1d882c8e1bccad8e112fb38df3f5888de891008de4625f8dc931fe8dc0145e8d6a1a8a8d4c72af
  | 7, 25 => 0x997b641d9971b2cb9965ea74993a630599283a1e991a769d9907b8ee98d1cf5498c5d5839886f9ef9885e98e98825a89987a64f9981c1dba9805368397fff7a597d5e87897c78bb997bb0c79979656a29787bdc2974ef1c997457b0a97332a1496ec295d96c9855e96b6da3896a4174196908a20967ac339966adc7196272f0395f9c37495ef1abf958548aa957ed42b9575994b95738f3a955aa24e95567c7d953d68bf951b531894d7cd7594cd206b94b7b85c94b5fc8c949cb6d394640375944ae957941a97b6940b350f93eac5e893e2e94093dbdd1893da54a193b4f31693b0d8e69386c385937bc7e49347b7de931b15cd9305119f92cbdb9a92addc80
  | 7, 26 => 0x9e1e2fe69e18a1319e0b91d79dede79d9de3871c9ddcb58b9dc450069dbfc3e49dbd96649db3b2ca9da4174a9d978a929d94ea5e9d65f69e9d56dcac9d487c209d1992669d1829b39cfd524f9cf785229cf6ac8f9cd746069cc7ef319cbc98229ca0039b9c8b4a339c89bee69c8253ef9c4501d19c1267809c115c8e9c0cd8479bada4e99bab27c59ba2ed9c9b69b2ca9b680f909b4066ff9b33c62d9b14c1819b0e5f319b0985389aff38ec9abd2e659ab5ef7f9a9081629a8db0ae9a82171b9a74c3bf9a71029c9a63a1d99a5d01ff9a5746929a552cae9a53094c9a1ae87b99ecc49a99d39a8b99acd63c99a96ef699a7df6a999ffc31999572f6998ff080
  | 7, 27 => 0xa2754b28a267a09ca23c6f93a235a56da23591f7a225c38ea2202828a20951b7a1ff49c0a1dd55d5a1d567b1a1c4a359a1be52efa1bba7cca1b8e86da18c6aafa17cfcbda17419bfa1732308a16ff403a1519496a14e09a6a13bc272a1340ca8a1237ddaa10bcbd8a0d1c293a0c97d86a0c3b027a0ba5741a0b45952a0a21810a08313dca060c9f4a03607f4a02cd5eda02b5c09a00816c69fdc60179fadbcd99fa9bde39f9db1289f97bae19f7e5b969f73db939f66ffb89f473ef19f4083149f2dd7079f2cd1209f2837459f1579969ef5ef599ef5815a9ecbd49d9e9ddfd89e88e1079e7e74ea9e7462ac9e5a14da9e57715f9e522e459e4b06549e32ebb9
  | 7, 28 => 0xa82e5aaba825fb50a7df69cca7dcc229a7b9e47fa7ac2d15a7a34756a74de5aaa736751fa735b7bfa71f529ca71bd314a6d67604a6c50856a6c37a86a6b9f95aa6a2b598a699e0a7a67bea5ba638dc61a61fc95ea616e4bfa6122dafa610798ba5f12649a5e57985a5df2d46a5a74b17a5894e32a586cc79a51066fda5034202a4d55030a4d02f53a4cde5cda4b7ded9a4a9a228a48eb513a476667ba46d194ba45feeeda458f83ba454e127a450d5f3a450281ba44f2b4aa443ff5ca41cfef3a40dcb03a401d783a3d3bf86a3c6529da3bfc2f4a385af78a38273fda378b4b9a357bc29a32828f2a31f8dcaa3120dc9a2d71065a2d4b0bba2d128c4a296e37f
  | 7, 29 => 0xadc0bf04adbefb81adb20ffaad97e07ead5428b2ad49e388ad3a037dad17eb54ad0898b4ad04f133acf8b329acc838f7acc4bd5cac9d4b7eac8755a3ac65e7a8ac5bd2c7ac564c50ac2c6002ac2a84c5ac262f19ac16f3faac131e25abe451f8abe0428aabb50bbfaba64ea0aba17a17ab983b43ab8d39dcab88b128ab4f7075ab392a54ab2b35feab0af419aafa63baaae0ee32aaa6637baa858678aa5056b2aa37f5a1aa3337fdaa1d5a1caa0b4670a9f833afa9ee4d4ea9c9db72a9be5ca7a999d69aa9862eeba975b853a964a337a95088d8a93de178a92d13a9a8e27163a8dbced6a8d35f4ba8d2b317a89a937aa8870eafa86a9815a8564541a830697d
  | 7, 30 => 0xb32718a8b2df2d80b2bc8906b2b73e45b29a8a07b2789a5bb25f9167b25bfc39b2115aa0b1e2dbb3b1d6f7a8b1ce3c7ab1bb3335b1a695b8b17be717b16681aab12d927fb12b8a76b11e3baab11c225ab10fec96b0e1f19db0cee992b0b93c27b0a26912b099e289b09778cab096b845b0909555b05ddf64b032b5edb02433eab0121dedb0062f0cafff8846aff6235bafddf874afc067caafbf71ebafbc9eafafa095e0af7c2f46af6debc9af67e2a1af5fa4cfaf5c0aa0af4ca8e9af44ccefaf2ac814af153b88af032dadaef18a41aee3f1d5aec80526aeb1f0d4ae996afaae68b58cae322b3fae27a039ae245fc2ae1fa21eae1cc239adfad35cadf88a58
  | 7, 31 => 0xb9f1baf6b9821a74b966b376b951b987b94cd0e8b9375b9fb9113bbdb9012b50b8f24769b8c36772b89a4bd5b86b2b50b84bc6d0b846c6edb82e4e91b8160f6db7f81430b7e78a32b7c93796b7c8b347b7ae08a2b7abe818b7a2d396b7a1f54db78e6097b789a7bfb777c4cfb7774a5cb754e947b739b4d9b72c1aa2b72bfc52b720f2d4b7103733b710088cb6b87180b6a478edb6a0808bb6783b91b63c00ebb5f4d533b5f18713b5ecfbc9b5cf45d4b5baa69bb5a4d64fb5a47420b57b861fb56d9259b55bb435b5582c3eb552ebcbb54488cab5422f97b532e75fb50fd65fb50cda0bb4f05d68b4b86120b4b03e0ab4973695b4098ec8b3ce7facb33107d2
  | 7, 32 => 0xbf16cc31bf127549bed35d5dbec98597bebb03bdbea80c7dbe898476be7db39cbe74658dbe65871dbe642babbe0edd4dbdf972cbbdde2517bdc054e3bdbbc94abdb112e4bdb05b7abdaed146bda6d551bd91d824bd8c3613bd816734bd7b3ee4bd67066dbd4fa6e4bd482c64bd166e26bcf52ed7bcf25bdabce877c6bcc831c9bcb82618bc8f75a7bc8f5deebc85fc39bc6cb3e9bc6486b8bc62989dbc53f60abc42ac35bc36cac4bc2fee86bc1030f8bbe8538dbbc864ccbbc3745abba7e2a8bb8b5491bb700a64bb3418a8bb267045bb1884c3bb0557aabaf17080bace1b3bbabe8c3aba7e2584ba30f5b6ba2a447dba286b0cba21ccb0ba1a5619b9f2fbb9
  | 7, 33 => 0xc3a53f24c34f2e97c33fdbf7c33df6e4c3246cf4c31dbbbfc31497b5c2f55353c2d18c7bc2b5efb8c2931cfdc285137dc26c7280c26b814cc25b691bc25b0dedc25696b2c251f13ec24e5a2fc22a08b0c227d23ec2217747c21db6f2c1ef4465c1e6d52bc19e8ce4c18604b2c17e92afc17a63ddc16f202fc1609695c155e733c13b6b54c1322c55c1275bc5c11e067bc1141562c112eb68c0f7b388c0c99b53c07bc80fc0684832c05b6139c04f9ca4c04af9e9c047c27ec041c7fec0295ca1bfeee4c2bfee87bcbfed5b53bfe422abbf9f4a40bf96f89dbf83f7c1bf82158cbf7ad17dbf74741ebf6134c6bf5f408abf5a0d45bf3fd4d6bf3f0888bf3a9d18
  | 7, 34 => 0xc871f6cbc86f33eac861f688c83e3575c832d635c825cba5c81c2891c800b15fc7f61b65c7dde41ec7d6f5bac7cf4429c7adb006c793c55ac7846e85c77d6521c75ac698c73b98b8c731dc37c719b769c6f4f36dc6e1bd74c6ce09bdc67ed741c661a852c65ac91bc639282cc61e73d1c5ff39a1c5fce653c5fc4864c5f95e5cc5d9fc4ec5cbca26c5c6048cc5c05a0ac5bbbe75c5afee9bc59b4121c5850d05c577fa23c571c750c56630fac55a2346c5464492c537b917c53386e3c5321e52c506b13dc4e94653c4a55fa2c4a27a40c4a048c2c49c02c2c4843f77c463f80ac4552337c4497720c4427a68c42598aac4198dc8c3e25d53c3b495f9c3a9469e
  | 7, 35 => 0xce0d0bd6cdea06cecde4a846cdd53e1bcdb88d33cd97494dcd8b25c9cd88a925cd886acdcd679067cd3d5fe9cd37f8cbcd3421fbcd2dcdf1cd203388ccfe52cecced2969ccd5d24dccc662e4ccb0237dcc9c318dcc88d239cc669e25cc6544b9cc63f5ddcc493475cc478247cc3dd6abcc32499bcc1f4056cc15e770cc057ca9cbedf5bbcbeaf9c7cba5110dcb82671bcb8040fecb7e32e3cb761153cb6c6a60cb214f4fcb1e4658cac52ad5cac063e4cab7c7f7cab28e00ca9d12e7ca8bab1eca468591ca3f92b3c97b2f13c9783d58c952a32ec951df9bc947fef6c945605bc92704a9c91f10f5c8d67235c8cf80afc8c84686c8bc9a67c8a3761ac89fa145
  | 7, 36 => 0xd275bea4d24b9753d240b5b8d202a09cd1fb5ae4d1d9204fd1d3190cd1ad1defd1a91410d1a54692d19027c3d17678aed174ff90d16d7dc2d168923cd15acd80d14c61b5d140a754d130158dd1154594d11087f0d10a9143d0f9b3c2d0e8f49cd0e5aa67d0d19668d0c77b1ed0af28cfd0aaf3fad0a00e0cd09a947fd0942b99d0836bb2d07f9071d07db22ed06dac55d045cd86d02833bad008803ecff9bd74cff89383cff31f13cfeefdebcfcce651cfb91ec9cfa4cb5dcf5d67b2cf407144cf135dd6cf1008b0cf0cfdf0cf007eb0cefcf6b9cede042ccea43218ce973472ce860bb7ce85770ace7c4248ce6fb730ce2d735ace229952ce21b05ace143b7d
  | 7, 37 => 0xd6f36b0fd6ecf6dfd6cf9d79d6cee20ad6a4eb6bd682427ad67fb7add6751751d670a0d3d66a4724d654ba97d64c5e49d633f60ad63069a2d6076318d600ba5dd5fe0f03d5fb933cd5e7c505d5d2f3f6d5cb5d14d5c87293d5998810d57bc186d568b0f1d5669d3bd56132d8d5221d85d4fca1f7d4f474f5d4efb751d4e71ac7d4ac1907d4a41cafd46bfa92d46a1c4fd455c817d4467142d43ee6d4d42cda16d4149cced40d082cd409145fd3f0c7d1d3e62795d3dcceafd3beedddd3b1d570d3b13f3bd39c51fed3984e2ad38f9ee1d3628168d3560744d34c6c91d345fb93d31fd210d2f06e18d2e0969cd2d081b0d2c617f7d2bf91f9d2bdc401d27663d3
  | 7, 38 => 0xdbef145fdbdf2e83dbc2816ddbbbd8b2dbb49797dba99926db8b9fa6db8828b0db78bcafdb6325dcdb57c61adb5596eadb3e4505db3988a3db2656a1daf1cd85dae8fa02dae355f5dad63e3adaa84752da7d8061da706628da05f54eda053328d9ec8cf9d9c529f5d9c128d3d9bf8822d9bf5e17d9baf25ad9a07129d969bdaed9616ea0d9541a87d9384a3cd92f797bd90d20c5d8f9e9eed8d03b82d8c49050d8c02ba6d8b3a6c1d8ab8c6dd8a943e7d8540ed5d823e535d80d0d3dd8083958d7f3cddbd7f2c462d7e44d6ad7b762f6d7a57b10d79fc674d786c149d769e0c8d755e02bd74b9fccd739dc77d72631afd7244ef1d723b091d71d3c72d719afd9
  | 7, 39 => 0xe214a690e1e899f6e1d6ab58e1d46842e1b1ba0ee182e072e13de105e10476d7e0f8803fe0e9f8b1e0d92635e0cf0ae9e062fcdbe05786c3e02fe6a6e02ea024e0277a65e01c9ac7dfd5d471dfc332e7dfc005fcdf7e4a35df5d562adf386690df358e02df12aa53deea97d0dedfcd84de9d6802de92ec96de83f0e0de6f68a2de50faa1de181935de13fccdde096a95ddf25f6fdde744e3dde397fcddb33bb8dda7b50cdd8dea65dd749ccbdd6ea5dadd6a2629dd5f9754dd596074dd4a099fdd455094dd1950dedcd3cf97dcc2863adca5f28adc9f5b07dc8ee90edc8abbcedc8733d7dc77b289dc730046dc56c7bfdc3e8f5edc198727dc185a64dc14a0fe
  | 7, 40 => 0xe7da98eee7bf7392e776ca17e74bdd42e744fa7de73c13c8e712377fe6cb2dc4e6b8f1d6e696a1f6e668c321e619fd63e603d098e6036a68e5eb0704e5d3c32de5b49553e5abbc3ae5a6d58ae592816be57f5db4e575d4bfe53bde67e53031e4e51bd518e512fc49e4d7559fe4d3fea7e4b06ecde4ae3a4ae49b19a4e485ba91e4687303e44e0aebe441dd62e43e99c8e43165f4e42b306ce411372be3fe676ce3f6a68ee3d9d697e3d20e2be3ae8bf7e3aa4360e3a2571ce37f4679e37b7936e36cade1e358905ce3384c8ce32eda9ee329c42fe31ab5a9e316bd54e3006fe2e2e37376e2e25028e2b088c6e2a5312be2a40986e293de15e2279065e2269ec9
  | 7, 41 => 0xed853575ed7fca7aed3a476aed37ed8ded11cee2ed10be9eed046031ecb57cdbecb50d1aecb0f16ceca7257eec953893ec951fcaec8630b2ec581153ec48cf8fec44e646ec1a5c24ec1a55b1ec112b10ebcdba36eba62559eb8a2c20eb7388ebeb50b2f4eb477ce2eb3578c5eb31f22aeb1ba777eaf3ab7deae39d92eae1bf4fead661acead446bdeac73b67eab89a10eab5526beaa59ab9ea9f905bea993233ea91e0d6ea5ac554ea530b0cea4dbb54ea4cc358ea2c7e8aea0dd1fae9d2a346e9c6fc6ce98604ebe9615dc4e95de944e8d49d57e8bdf12de8b96856e888135ce8555ecde84dec09e83bfeede825346ae824142ae81a3faee7f9ecdfe7e1bd1e
  | 7, 42 => 0xf256d183f25599ebf25253aef25056e8f24d3e18f248e629f2467e6df23ecf1cf23d4da3f234ecb7f1ee5b8bf1cc1a80f1a46b17f19ff405f19517eaf1814993f16413b5f1474d74f13e1ccef0eb88a8f0ca90eaf0c4e586f0b3f493f0999919f0980234f08c9a89f0771b39f05a6807f02e46a4f024e4b7f008d9a9f0036793effe0a6fefd50b66efb6ebeeefb09d87ef660c43ef5f6388ef2bee39ef1f004cef102628ef005496eefdf988eecbb1d5eeab2706eeaa9cb3ee9f484bee9ac4e2ee5ea42fee5c41c7ee587d50ee5264fbee50e382ee42a838ee0f2c2aee0badebede0a3acedcfb3f3edbe51e7edb1d2a7edaa811feda63b9ded8889f2ed8598df
  | 7, 43 => 0xf7c53387f7c4f1aef7aedcd5f7ae3510f7a652a3f771dbe4f76bee8ef766e720f7610cd8f75ce064f75b0221f7481018f7454094f6fc1b32f6d70d67f6cd4f05f6be407ff6be1b59f6bc1152f6b2d1c5f6a6a6fdf6819ca5f64e45d9f64807a8f617cac1f5ef30d3f5d07cd1f5c732fdf5c63c0bf5a78aebf59c2682f574474bf55cc17ef523895df51b9b1bf4d1d519f4c93604f4b52652f494a606f48dc47df486033af47e2e88f4628877f43424c9f4216b0bf40ddffff3ebb465f3e928d1f3d3eb8bf3b3e885f3a93316f38b7a51f3730772f3667e36f33ec79ef32ad085f31cbe89f2ef5589f2db4fabf2c866d9f28e22a6f2840f3ff26eee40f264f621
  | 7, 44 => 0xfdfcc605fdd433f4fdac0e7dfd9c6aa0fd90dc53fd3b8b21fd0886c5fcead502fcc0926dfcbf687cfcb73987fc7bcbd9fc792c06fc72c2dbfc6ba056fc699d43fc5978d2fc357b4afc09642efbf8e9a3fbb3eaeffbb19da8fbaa49f4fb9fd784fb99fcd1fb8547f4fb7b65c8fb4c1dc1fb44f4a7fb3c0fc5fb3a3182facdb0a8fab63cc8faab7d3ffaa06856fa7ade33fa73d564fa72eb9afa6d2ca9fa6b5027fa0eb0fffa0434e2fa009b7ef9ff19d6f9edf692f9dc8960f9bce6f2f9a492cff9a47232f98f5992f960a7fbf9573119f95093e6f926833ff906bdb1f905cab7f8adcb76f88a6de2f87f3635f870220ef85763bff83f8f89f80b89c9f7f195c1
  | 7, 45 => 0xfffeb9c9ffef333fffe8da52ffe836c7ff8e117aff68985bff56714eff4ba005ff4b0babff49b02fff3fcb85ff3a73d5ff27f417ff26c921ff0e5f39ff0ccf6aff0ad47afedb5971fed01455fec7887bfeb05e48fe9888c1fe84579efe3e28e3
  | 8, 0 => 0xb0609310adca4e30abeb7b10ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a7084620a6e173a0a4627ff0a39349c0a332f510a2c15650a1fa6d609de22d109d68ccf09c00ece09bf261d09b19a3509362f25092d7b59090539cd08f56b6408acfdab084ce464082f42f207db97c807d6e69c07a4118e078e720007783f85072f7f9a072b44210706b2c406f8520306d3b6a906a7e25c0636a78e06313f6305dedabf05c70dc80542e9eb04f8aa7204c06354048b09aa0449746d03b7b65303a207df039fa6b50335e21d030b9f2e02c61e3b02b2e7c0029f3d03021425eb0207384501dbcf080151f42a012c952501203cb5011ae94c0028e6e600274461
  | 8, 1 => 0x194af0fa191da05119056fde18f6971718d249fc18a1d522188bc8eb183573b717d0b1b817beeb92179e9253168f19c1165c071915ecdf7b15d1728715c9f8f41526407d14e4c63814a557e0143b447a13fb9da313f1825713e03d4013d5d67113b9b2991398ef5013741cbf13525e1413172ba712afea6012859ef0127e084312125046120d0f3e1203cd3d12034bf411f2fca411bfdf7011aa665d11a74fbc1134d98b10fb98ac10cf47f7107bd7e21046f544100673930fd78a7a0f5b4b4d0f011b9a0ebf39420e0815b50dcb36fc0dadfa5a0d82bce40ce9471e0ce1d5850c995b070c96cc030c5d09e50c51f0e90c3965cf0bfe0a830bec28f30b907baf
  | 8, 2 => 0x24c6e28524bbdf5924adcced248ae71724582c84242898c823d66c0123d4433c23c8f7f1237cdf7523771c9923511c7e22cbe4a522a83ace227957f722628db6224ab559224177ba22081eaf21b113402197367121746136216a7a5e213adaef211ed878210bef7d20fe59dd20e76f1520e0c95520d53b2f20d44a1520c162cc209f67772073dbac20413c611f6c42e51f598dcd1f233dd11f1de2f31e7a9e281e1f0c7f1e0615001dedaf2f1de9b2d51dc4a91f1d6cc1251d29cf891cf51ab41cb620801bfa5e071b7a5e6c1b5837d81b5611741b2c93f61b23c1681afe2ed51ac0a6871ab270b81a8e34071a8a871e1a69146e19d9378519cec22119adf713
  | 8, 3 => 0x31caa44b31a90883316461b03157935130f8a76830ef0df930be63352fa0f73f2f407caf2efb36e42efa42272ee480802ecb0af82eaf12402e8161812e5e87332e5ad0f42e1d54c32de250752dc2dfc42d9c2f0a2d964cd22d8fa4172d85324f2d616a342c76797b2c75d4d22c54b4db2c07c3d52be60a062b7606152b6edaf12b6276682b61d0852b1fd4852adb030f2a92cbe42a7f57d22a4383fa2a23fcd82a134ad92a03bd0c29cf964b29bd37e2299e18fb2946da27292cd5a028f77bf628e43b1e28d33cda28c93b4a283e128927b71d742770017727335ae826e82b012651bd62263c19f42629e4ba2617efd52603f20d25c7729b25b09a1425050bbd
  | 8, 4 => 0x3e70b6583e26646d3db6d5af3d6e44253d5b38783d421e443ceb48163cc69ad73c82caf53c5548163c1a0eb13bef7fd43b860e3b3b7a38d33b6409d33b6203c23b256fed3ae77a163acd677c3ac240543ab903833a5d6d8d3a292a3239def1f93958a0f3394fb8b4392c4c5d3918c5e238e1339038b598033878e26b3828b640379bce513799a41a37839df337599ab23758d8c13740a3f836c21e2336b8da2f36703f8936650291362d840b3621d650360b263135d682b235a63ddb357b3705352c5bc1351f28e73517af4534fd8f9434f2412834ee810e3415ef49340a2dc333fa8a6f3380ffa7335439d7326090e2321af5983211bcff3209bee431e4c1ee
  | 8, 5 => 0x49f943504982a83a48c49ed0488161e448812873487a7262485d335648262bfc47b97a1f47aa8650479eb2bf475dbbe84747e7a84729fcca4719203d46a00c7e467d24f34674aa7a465f8381462e36a1460f732745c4a49d4553225e455186bb454ab35b451c491b44fac76444a1f912446b0d1e4464ac9d4424224d43ef3faf43ce3f714328eb01431145a443007ac442b3a25d4273a13c426ce2424210a9cf41dca50e41bedf3841a5e610418468ec416b83fa41579f7d4129e34b40fbaa5140bb7374404bf1993ff68f7c3fb6052e3f96d4a93f6bf1183f4c73e93f3c68383f22939f3f0e12cf3eeef4383ed3e4373eb9d19d3ea9d6383e95daab3e8e344a
  | 8, 6 => 0x5998ce0d58d9d41758afec955843cc14583fe4dd57d4acff57897d185759a0dd5709eed656f6dacc56e4d51856cab36256bc14ea5627727b55c416e955b5695755b0691a55802c59555817c9554b873755432b305531749d54faa4b654e22ead54b439e85497707f544945c953af9a6d536d36bc52f4ce4052d9dbb352c743405288adbf528778155259d3f65214412e520cb61851fdb13b51e8ca4851b693ab5169f3c24fd860234fd5168d4fb656414f47666b4f402cf04f3dc68f4f23b3f54ef8d9b44ea4dd984e8b04ec4db846f84d8b8bdc4d654bd94d625a1e4d1f0d0a4c976bcf4c3413564c197ce34beff0934bb054c54b7de2204b53c2cf4a3e1242
  | 8, 7 => 0x648b31c7640b0b2163c0dad36388f31c63794d0762e4a82462e15165629d57ab6256236e623d59bb61cbcfb861c4ca0961aab76f619d587e615fcb7161437d3a612176f460de9ed760c7cc876068b1075ffebdc45fe8db155faa0f485f9c88fb5f42f66a5ee1b02f5ed814615ec4e5225e9179445e7a70745e76f40d5e6fdd7c5e46c38d5e10b92b5dfdfb1f5df314645d85382e5d2251fb5d220a4f5d17cb925d17af7e5cf92bd15cd9d4965ccd19515c99a7b05c6f44e05c5f392f5c2887bf5c09abb45c0969285be9bf4c5bd7019d5bc117205b75e7395b104e755b03cc9f5abc8ed05ab1743c5aa50f235a85d80d5a659f515a3189ca59e10fc7599a7f12
  | 8, 8 => 0x6efb5b9c6ecdba586ecbe70b6e9f6f316e99fac66e6019a66def1a866ddf9bf86ddf391b6dd143dd6dc9ac696db13d6a6d7021b16ce1db266ccba2d86caaddd26c9dac1a6c7230226c6fb5386c53776b6c3fb0cc6c2af9786c21c35c6c0355d96be59fe46bdfc9916bd100ab6ba28d866b6945db6ad2bbe86aad1ab56a9ca6ba6a08f33d69a020e96992b6f76990f250698745fb6905f1de68ef120d68cac957689a8b93687693c6686b79bd6810f87c67fd978d67faecc967c38335679d2e7c672269526718f76466b03c9966a00faf66963696668492776633c4bb661c891c65b7cff065a9e55465a3f96a65a07173659bd6d46589e6d0657e3cb1650d0185
  | 8, 9 => 0x7a00961c79eed83c79eac4a4796de2c77947844078bbf1df789c2ad678684b4e781bbe88777bd8b37761408c775fe21d7703944876f5200b76ce82737665f6b47656ba3b763fb6b1763302ef7610422375df2cbd75ae762f75a33844757c98e9757993917546e97a75091c447506df3b75001a6b748abf9d74755ecb744b2fc67433b9e77432ac4a742490e174202eff73fcdb2e73f2d57473effae773ed845973d6544573c806ee739aba4d736600f472f0848b72de8bd972973ea37265fc27724be98d7238ba20723112c271ed8a39716e180b712eded371246430709f29e0709007b3706ee542703826c06ffb47d66fefbffa6fe334a96f18262b6f08a179
  | 8, 10 => 0x85096e7584f45e3c84cb225e84c7ef0684a4eb09848e733984554d618379858d8338b34d8335bccb8335077582d244e082bdd06b82912c53826e7464825ef9ea8245fc6c81a96b4a81825f1681609163815d8ac98158cd25811449ba80f8674380bf2f298080963d80761e00805cdfa18059a2527fe33ba27f4e6f717edf79a77eb1fcf27e66cd0b7e439ce07e3282a17e29b6107e29734e7e22d36f7dbe67387caee35a7c5139427c35fc257c29ac4f7bf5a68f7be7163e7be224367be06ce07ba151157b71e4607b6994847b560a617b4f81ea7b34b1e67b0410d47ae5581c7a915ed17a7d51517a73dcc57a72d5957a5260d57a4dbe1a7a4a86af7a32246e
  | 8, 11 => 0x913ca0a89117501e90f3b9b090e1f93d90ca03d590bff9e990bb5efa90a7af9c904481bd9016997d8fd5b8278f7e85b78f532f108f0d1f5a8f07ff298ebfc4d98e51afca8d9263128d8d8c8c8d7050208cf9d90f8cf5db518cbb457b8ca08ee28bfe1f158bf9ac1f8bd5dd3d8b46ae338b44b64e8b313f378af104c38aebb8cd8abc432d8a80765f8a59084f8a4cadd08a31c075898adeb0896c6154891d8b7389162207890870db88f3d1a288e0c85d88d9bf08887fc317887d9a7e8836d17687eccaff87d44ae6878f7c00873e4523873abcfc873a781286b0ee8f869920c38679d8ee866762fa863e8dca860986fd85e9baae85a5fba685618e778529b7e6
  | 8, 12 => 0x9f8dc5079f796eda9f7083209f665d639f586b5d9ed6f20d9e7fde839e6b37349e57715f9ddc40279d9b0b2d9d99e6009d7dd3be9d74f3089d5b548d9d4346a79c975c789c702a6a9c0081ff9b2729919af4a6149ac5a49b9a74c3bf9a6fb1559a24df759a1ae87b99f3538199e605dd99601a5b99563c299953801d98a02c33988a940b9856c76d980b9786978a38e5976cea5a973ed5bb971d1063971b78fa971b0b0c971576b396bfd52d96598bf095f6170295ef1abf9575775e94964da39462b9ff943c37c09422854893ef512a93b4f31693808039936e5d7d92e0a5cc92b76c1d926d21cf925f47ca924c0e4492271bc392251e7692239134916cbbed
  | 8, 13 => 0xac905a35ac857047ac0707d9abd1ae2faba938e9aba72f48ab8d39dcab8343f3ab5143c1ab24231eaaab0016aa913bfaaa8f5ebaaa83b7faa9dcb0daa9167427a8d2b317a8b166afa8adeb37a87d0737a7c9a9c0a7b6a8d1a7b45779a7a52599a7a34756a787170ba7451c10a7325707a71f529ca7149313a6c36e48a69ea38aa641cd3da6132c8fa5e1048ba5979a20a595d4a4a54897d8a4c972f6a4c18116a4219285a3d3bf86a3bc95ada381d7eaa34e479da2dc573ea2bcd0bba2856c09a2816e63a250b03aa22ad984a1f93924a1dd5d1fa1798e48a1227608a0cdf1f5a0996627a0580e3aa02f27bea01ea3699fe86e8d9fdffdca9fb759849f9d36f5
  | 8, 14 => 0xbd0b56b6bceb6dddbca76cc7bc61b383bc493651bbec2fc5bb73ec4ebb314856baf6b536bac7e909ba84f501ba7e2584ba6412eaba5dd02cba193071ba0fad65b9b6b765b9821a74b94a71c2b91eec95b917cd8fb91526ddb8a6039ab873dd03b7f3667ab777c4cfb7304f88b6e81122b6b9fdb8b6b87180b6ad522db6074455b5f3d32ab54ee1f2b428e0a8b3a73663b398956eb38388a0b36f1e86b359fd8cb3491b5db3294770b2eae545b2b08fa7b288bb04b270e6dfb1c7f7b8b1b9b89cb1835a13b12b8a76b0ba412eafe6373aafb0dd90afb0ccd5af22ab5caec42586ae42d19aae13f666adeac070ade48d5aade478c5adb40031ada8e087acd12ef0
  | 8, 15 => 0xcdfdc547cdd866edcd94c6eecd8669b3cd75390ecd3d5fe9ccaea0ebcc498e70cb9ed109cb56f0a8cb0bf4d2caea6e3dcaada87dcaa8a944ca6f605dca247a61c9ebfcccc9eba3e0c95ae30ec93813c2c92832a7c88e04d1c87dfbd2c8056c20c7bf2e41c78ef939c74fc98cc749d4ecc712a95cc665ab70c5d12534c5c05a0ac5abd254c57e8c6bc577fa23c57678aac56e85b2c541960cc4fea445c4c3a943c4724e40c3c94e1ec397ce49c35c2706c31a71ffc2f82f95c267a10bc25b793ec24a4dcbc2054b3fc1c7c6d9c1162fb5c0b1d38bc01f313fbffa6377bf258e37bf043721be91cc00be9151c1be447e4cbe3cff8dbdadf2e6bda79e73bd29a123
  | 8, 16 => 0xdb78bcafdb22e5a3db1011a3da67937eda3bba91d980a4dad9572f2ed92f797bd909a4cbd8bf007fd8a058a1d76b586dd7575791d74a8cf3d744e4e4d7244ef1d7202886d702bf77d6a4eb6bd64c5e49d6069045d5a17579d57b2f68d5785759d56e1b5dd56ac50dd54d50f2d513ef94d4f48d21d4e71ac7d4950c5cd46d5c29d4555e61d4289873d4029aa7d3e62795d3dcceafd3c2bc15d382f9b6d3770f2dd35e22d2d3261dd9d303e22ad2f20251d2ef3c3dd2e7ae7fd220727dd2093797d1bae1c4d18f0176d170931fd134612bd0a58c92d0a04b2cd08ef8b3cff9bd74cfe6e6c3cfa4cb5dcf7e006acf1e1ca8cee4c0d7ce88a557ce2f4783ce21b05a
  | 8, 17 => 0xe9ece1f0e9c11186e9b0e5b2e98d012ee955a311e93f53c7e90c618ae7b46f4be7ab06f8e7a23e5ee7919837e7484ecae6ede709e6c9add1e6b6c017e646e807e642a797e61bc707e60659a2e5df0074e5b3348ae548998ee5439b84e4fa4eb6e4ee52bee4c69a9de48b24f7e45009ede4491768e43e99c8e3e7eb29e3db6be9e39c45fae3006fe2e2699555e24d3f82e1c2d238e1b418c1e11b01c6e079795be02ff8c6dffc3c88dff6d8e6dfdc66f4dfdbee33df7e4a35df632782df4c7c1bdf333469df3041e7deea97d0ded08536dec9a6b6de2301cdddcd7784dd836026dd2676c2dcdb46dbdcae7700dc73032bdc730046dc400327dba8f6f6db9cc1d4
  | 8, 18 => 0xf617cac1f6028035f5fca222f5e2e823f5d284e5f5a78aebf589f083f54c801ef50052a3f4ea3e47f4e5aef1f4a87c20f49d0e79f43ab31cf412b20ef3e99500f39a63bcf2d80fa1f2cdd8a2f2becd6af29d48ebf28e22a6f2355aabf2301733f1c13b9ff1b3c92ff16dda4df1585dc2f1551f9cf1009c85f0fd7c3cf0fa02bdf0cb414af0ca0198f0c94cbff09d6ea6f09436cef07ed1b1f02010b5f014d348efced22eefbf048eef8f5aa1ef56e089ef463ff4ee9ef714ee48f08aee43f5cfee40ed3bedc22ff3ed560f72ed529dd5ed4cb68ced235708ed143264ec628b55ec49cb77ec02065cebd29a6deb9a0147eb6e52dfeb693e5beada512aea5ac554
  | 8, 19 => 0xffa59132ff87ae4aff6babe3ff59cf87ff42f187ff27f417ff1600c5ff11ddb5fea82cddfe9888c1fe27bbcafe1aa226fe02d276fdcbb131fdae81a5fd7c02acfcfd74c7fcd07d12fc481500fc1715cdfbdf11d5fbd7cab9fbc218b3fbb7c077fbb254fcfba678c4fb8c9ad2fb6d6566faea3f8cfab63cc8fa551912fa3b72c5fa15893bfa0434e2f9ebca26f9305a69f921b10ff891dd94f889789af8213c27f7e6f7f4f7c4f1aef7705476f6d70d67f6ba45b7f65a6128
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784dac79d07d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c439c78cc2f82f95be137c31b777c4cfb398956eac905a35aa83b7faaa179779a71f529ca11191f490a7af9c904481bd8cbb457b85e9baae7be7163e6aa615616992b6f763e0daa35c4f4d0e5c19f3644d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe425b09a14227957f719d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xeeeeaaaa00000000eeeeaaaa00000000ffeeaaaaeeeeaaaa0000000000000000ff000000ff000000ff000000ff000000f0f0f0f000000000f0f0f0f000000000ffeeaaaacccc00000000000000000000ff000000cc000000ff000000cc000000f0e0a0a000000000f0e0a0a000000000ffffffffffffffff0000000000000000
  | 0, 1 => 0xffeeaaaa00000000ffeeaaaa00000000ffeeaaaaeeeeaaaaffeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffffffff00000000ffffffff00000000f0e0a0a0e0e0a0a0f0e0a0a0e0e0a0a0ffcc0000cccc0000ffcc0000cccc0000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 0, 2 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffff000000000000ffff000000000000eeeeaaaacccc0000eeeeaaaacccc0000ececa0a0cccc0000ececa0a0cccc0000111155553333ffff111155553333ffffffffffffcccccccc0000000000000000ffeeaaaacccc0000ffeeaaaacccc0000ffffffffcccc00000000000000000000
  | 0, 3 => 0xeeeeaaaacccc8888eeeeaaaacccc8888cc00cc00cc00cc00cc00cc00cc00cc00ffeeaaaaffeeaaaa000000000000000000ffffff00ffffff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffcc0000ffcc0000ffcc0000ffcc0000ff00ff00cc00cc00ff00ff00cc00cc00cccc0000cccc0000cccc0000cccc0000
  | 0, 4 => 0xeeeeaaaacccc0000aaaaaaaa00000000cceeaaaacceeaaaacceeaaaacceeaaaaffeeffeecccccccc000000000000000000000000ffffffff00000000ffffffff00ff00ff00ff00ff00ff00ff00ff00ffff000000ff000000ff00000000000000ffffffff000000000000000000000000ffff0000ffff0000ffff0000ffff0000
  | 0, 5 => 0xffffffffccccccccffffffffccccccccffee0000cccc0000ffee0000cccc0000fff0f0f000000000f0f0f0f000000000f0e0a0a0f0e0a0a0f0e0a0a0f0e0a0a0cccccccccccccccccccccccccccccccc0000000000000000ffffffffffffffffffccffcccccccccc0000000000000000aaaaaaaaaaaaaaaa0000000000000000
  | 0, 6 => 0xff000000ff000000f0000000f0000000f0f0f0f0f0f0f0f00000000000000000ff00ff0000000000ff00ff0000000000ffffffffff00ff000000000000000000ffcc0000cccc0000ff00000000000000eeeeaaaacccc00000000000000000000ffffffffcccc0000ffffffffcccc00000033ffff3333ffff0033ffff3333ffff
  | 0, 7 => 0xfff0f0f0ff000000f0f0f0f000000000ffccff00cccc0000ffccff00cccc000055555555555555555555555555555555f0f0f0f0f0f0f0f0f0000000f0000000ff000000ff00000000000000000000000000ffffffffffff0000ffffffffffffcccc0000cccc00000000000000000000ff00cc00cc00cc00ff00cc00cc00cc00
  | 0, 8 => 0xf0f0f0f0000000000000000000000000eeeeaaaaeeeeaaaa0000000000000000a0a0a0a000000000a0a0a0a000000000ff00ff00cc000000ff00ff00cc000000ffaaaaaa00000000ffaaaaaa00000000ffff0000cccc0000ffff0000cccc0000cccc0000cccc0000c0c00000c0c00000ffffffff00000000ff00000000000000
  | 0, 9 => 0xfff0f0f0fff0f0f00000000000000000ffaaaaaaffaaaaaa0000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a00f0f0f0fffffffff0f0f0f0fffffffffcccc0000cccc0000cccc000000000000ff00000000000000ff00000000000000ffffffffff0000000000000000000000aaaaaaaa00000000aaaaaaaa00000000
  | 0, 10 => 0xcccccccccccccccc0000000000000000f0f0000000000000f0f0000000000000fffff0f0ffff00000000000000000000ff00cc00ff00cc00ff00cc00ff00cc0000000000ffffffffffffffffffffffffffff0000ffff0000ffff000000000000aaaaaaaaaaaaaaaaaaaa0000aaaa0000f0000000f0000000f0000000f0000000
  | 0, 11 => 0xff00ff00ff00ff00ff00ff0000000000ffaaaaaaffaaaaaaffaaaaaaffaaaaaaff00ff00ff000000ff00ff00ff000000ffffffffffff00000000000000000000ffff0000ffff0000f0f00000f0f00000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0fffff0f0fffff0f00000000000000000f0f00000f0f00000f0f00000f0f00000
  | 0, 12 => 0xf0f0f0f0f0f0f0f0f0f00000f0f00000ff00ff00ff00ff00f000f000f000f000ffffffff00000000ff00ff0000000000ff00ff00ff00ff000000000000000000cc33cc33cc33cc33cc33cc33cc33cc33cccccc00cccccc00cccccc00cccccc00ffffffff00000000ffff000000000000ffff0000ffff00000000000000000000
  | 0, 13 => 0xf0f00000f0fffffffffffffffffffaaaaaaff000000ffaaaaaaff000000ffffaaaa00000000ffffaaaa00000000ffffaaaaffffaaaa0000000000000000cccccccccccccccccccccccc00000000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0cccc8888cccc8888cccc8888cccc8888ff00ff00ff00ff00ff000000ff000000
  | 0, 14 => 0x33333333333333333333333333333333cccc0000cccc0000fffffffffffffffff0f0f0f0f0f0f0f0f000f000f000f000aaaaaaaaaaaaaaaaaa00aa00aa00aa00ffffffaa00000000ffffffaa000000003333ffff3333ffff3333ffff3333ffffffffffffff000000ffffffffff000000aaaaaaaa000000000000000000000000
  | 0, 15 => 0xfff0fff000000000fff0fff000000000f000f000f000f000f000f000f000f000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0aaaaaaaaaa000000aaaaaaaaaa000000cccccccc00000000cccccccc00000000cccccccccccc0000cccccccccccc0000aaaaaaaaaaaa0000aaaaaaaaaaaa000000000000ffffffff0000ffffffffffff
  | 1, 0 => 0xafafafafafafafaf0000000000000000ffff0000ff000000ffff0000ff000000f0f0f0f0f0f0f0f0f0f0f0f000000000fffff0f000000000ffff000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a0a0a00000a0a00000ffff0000fcfc0000ffff0000fcfc0000ffffffff00000000f0f0f0f000000000
  | 1, 1 => 0xff00ff00ff00ffffffffffffffffffff00ff0000ff00ffff00ff0000ff00ffffaaffaaffaaffaaffaaffaaffaaffaafff0fff000000000ff00ff0000000000f0a0a0a0f0a0a0a0f0a0a0a0f0a0a0a0cccc0000cccc0000cc000000cc000000f0f0a0a0a0a0a0a0f0f0a0a0a0a0a0a00ff00ff00ff00ff00ff00ff00ff00ff0
  | 1, 2 => 0xffffffffffffffffff000000ff000000ff00ff00ff00ff00f0000000f000000000ff00ff33ff33ff00ff00ff33ff33ffcccccccccc00cc00cccccccccc00cc00aaaaaaaaaa00aa00aaaaaaaaaa00aa00a0a0a0a0a0a0a0a00000000000000000cccc0000cccc0000cccccccccccccccc0f0f0f0f0f0f0f0f0fff0fff0fff0fff
  | 1, 3 => 0xfff0f0f0fff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0f0f0f0f000000000aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ffff0000cc000000ffff0000cc000000ccccccccccccccccc0c0c0c0c0c0c0c0ff00f000ff00f000f000f000f000f000ececa0a0ececa0a0ececa0a0ececa0a0f0f0f0f0f0000000f0f0f0f0f0000000
  | 1, 4 => 0xfff0fff0fff0fff00000000000000000f0f0f0f000000000f0f0000000000000aaaaaaaa88880000aaaaaaaa88880000fffffffffffffffff0f0f0f0f0f0f0f0ffffffffff00ff00ffffffffff00ff00ffff0000ffff0000f0000000f0000000ffffffffcc00cc000000000000000000aaaaaaaaaaaaaaaaaaaaaaaa00000000
  | 1, 5 => 0xffff0000ffff0000ffff0000ffff333333ff333333ff333333ff333333ffffff0000cccc0000ffff00000000000000005555ffffffff00005555fffffffffffff0f000000000fffff0f000000000ffccffcc00000000ffccffcc00000000ffeeffeeccccccccffeeffeecccccccc0fff0fff0fff0fff0fff0fff0fff0fff
  | 1, 6 => 0xc0c0c0c000000000c0c0c0c0000000000f0f0f0f0f0f0f0fffffffffffffffffaaaaaaaa88888888aaaaaaaa88888888cccccc00cccccc000000000000000000ffaaaaaaffaaaaaaff000000ff000000f0f0f0f0f0f00000f0f00000f0f00000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee0000ffff0000ffffffffffffffffffff
  | 1, 7 => 0x33ffff0033ffff0033ffff0033ffffffccffccccccccccffccffcccccccccceeeeeeee00000000eeeeeeee000000000f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0aaaaaaaaaa00aa00000000000000000000ff33ff00ff33ff00ff33ff00ff33ffffff0000ffff00000000ffff0000ffffccc00000ccc00000ccc00000ccc00000
  | 1, 8 => 0xf000f000f000ffffffffffffffffff0f0f0f0c0c00000f0f0f0f0c0c00000f0f0f0f0f0f00000f0f0f0f0f0f00000ffccccccccccccccffccccccccccccccf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ffa0a0a0ffa0a0a0ffa0a0a0ffa0a0a000aaaaaa00aaaaaa00aaaaaa00aaaaaaeeeeaaaaeeeeaaaacccc0000cccc0000
  | 1, 9 => 0xcfcfcfcfcccccccccfcfcfcfccccccccaaaaaaaaaaaaaaaaaa000000aa000000f0f0f0f0f000f000f000f000f000f000ffffcccc00000000ffffcccc00000000ffaaaaaaaaaaaaaaffaaaaaaaaaaaaaaff00ff00ff00ff00f000f00000000000cccccccccccccccccc00cc00cc00cc00fffffffff0f0f0f00000000000000000
  | 1, 10 => 0xffff0000ffff0000f0f0000000000000afafafaf00000000afafafaf00000000fffffffffcfcfcfc0000000000000000f0f0f0f0f000f000f0f0f0f0f000f000ffffffaaffffffaa000000000000000000ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffffffffffffffffffffffff00000000
  | 1, 11 => 0xffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00fcccc0000cccc0000ffff0000ffff00000f0fffff0f0fffff0f0fffff0f0fffffffccffccffccffccffccffccffccffcc50505050505050505050505050505050ffff0000ffff0000ff0000000000000011115555111155551111555511115555
  | 1, 12 => 0xcccc0000cccc00008888000088880000cccc0000cc000000cccc0000cc000000ff00ff00cc00cc00ff00ff0000000000f0f0f000f0f0f000f0f0f000f0f0f0003333ffff3333ffff0000000000000000ccc0cc00ccc0cc00ccc0cc00ccc0cc00fff00000fff00000fff00000fff00000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
  | 1, 13 => 0xafafafafafafafafafafafafafafafaf0f0f0f0f0f0f0f0f0f0fffff0f0fffff0000ffffffff00000000ffffffff00000000000033333333ffffffffffffffffaaaaaaaa888888880000000000000000ffff0000000000000000000000000000ffeeaaaaffeeaaaaffeeaaaaffeeaaaafff0f0f000000000fff0f0f000000000
  | 1, 14 => 0xcccc0c0ccccc0c0ccccc0c0ccccc0c0c00000000ffffffff00ff00fffffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0cccc3333cccc3333cccc3333cccc3333cccccccccc00cc00000000000000000055555555000000005555555500000000ff00f000ff00f000ff00f000ff00f000
  | 1, 15 => 0xaaaaa0a0aaaaa0a00000000000000000e0e0a0a0e0e0a0a0e0e0a0a0e0e0a0a0aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ccccc000ccccc000ccccc000ccccc000fff0f0f0fff0f0f0fff0f0f0fff0f0f0cccccccccccccccccccc0000cccc0000aaaaaaaaaaaaaaaa8888000088880000a0a0a0a0ffffffffa0a0a0a0ffffffff
  | 2, 0 => 0xffff00000000ffffffff00000000ffffaaaaaaaaaaaa00000000000000000000ff000000ff00ff00ff000000ff00ff00ffffff0000000000ffffff00000000000000ffff0000ffff0f0fffff0f0fffffccccc0c0ccccc0c0ccccc0c0ccccc0c0fff00000ff000000fff00000ff000000aaaaaaaaaaaaaaaaffffffffffffffff
  | 2, 1 => 0xaaa0a0a0aaa0a0a0aaa0a0a0aaa0a0a0ffffffffcccccccccccccccccccccccc55555555555555550000000000000000fff0fff0ff00ff000000000000000000ccc0ccc0cc00cc00ccc0ccc0cc00cc00ffff0000f0f00000ffff0000f0f00000f0f0a0a000000000f0f0a0a000000000f0f00f0ff0f00f0ff0f00f0ff0f00f0f
  | 2, 2 => 0xfaaaaaaafaaaaaaafaaaaaaafaaaaaaaaaaaaaaaffffffffaaaaaaaaffffffffcccc8888cccc888800000000000000000000000000ff00ffffffffffffffffffffccffccccccccccff00ff0000000000cccccccccccc0000000000000000000000ff00ff00ff00ff00ff00ffffffffff0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5f
  | 2, 3 => 0xff00ff00ff00ff00ff00000000000000a0a0a0a0a0a0a0a0a000a000a000a000cccc0000cccccccccccc0000ccccccccffffffff00000000f0f0000000000000ccccc0c0cccc0000ccccc0c0cccc0000a8a8a0a0a8a8a0a0a8a8a0a0a8a8a0a0c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3fff00000fff00000f0f00000f0f00000
  | 2, 4 => 0xffaa0000ffaa0000ffaa0000ffaa0000ffff0000ff000000ffff000000000000f0f0f0f0f0f0f0f0f0f00000000000000f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f00000000000cccccc00cccc0000cccccc00cccc0000cccccccccccccccc333333333333333300ff00ffffffffff00ff00ffffffffff
  | 2, 5 => 0xaaaaaaaaaaaaaaaa88888888888888880000ffff0000ffff0000ffffffffffffffccffccccccccccccccccccccccccccaaa0aaa0aaa0aaa00000000000000000000000000000ffffffffffffffffffffff00ff00ff00ff0000ff00ff00ff00ff0000555500005555ffffffffffffffff3333333333333333ffffffffffffffff
  | 2, 6 => 0xffff0000ffff0000ffff0000ffff00cccccc00cc00cc00cccccc00cc00cc00ffffffff00000000f000f00000000000cccccccc33333333cccccccc3333333300555555005555550055555500555555ffff0000ffff0000ff000000ff000000aaaaaaaa00000000aaaa000000000000ccc0ccc0ccc0ccc00000000000000000
  | 2, 7 => 0xccccccccccccccccc0c0c0c000000000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0cccccc00cccccc00cccc0000cccc0000ff00ff00ff000000ff00ff0000000000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0faaaaaaaa00000000aa00aa0000000000ff00ff00fc00fc00ff00ff00fc00fc00fff0fff000000000f0f0f0f000000000
  | 2, 8 => 0xff00ff00ff00ff0fff0fff0fff0fff0f0ff0f00f0ff0f00f0ff0f00f0ff0f0fffffffff0f0f0f0fffffffff0f0f0f0ffffffff0000000000000000ffffffff33337777333377773333777733337777ccccc0c0ccccc0c00000000000000000cccc8888cccc88888888888888888888f0f0f0f000000000f000f00000000000
  | 2, 9 => 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8ffffccccccccccccffffcccccccccccc0000ffff3333ffff0000ffff3333ffff00ff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000ffcccccc88cccccc88cccccc88cccccc88ff00f000ff000000ff00f000ff000000eeee0000eeee0000eeee0000eeee0000
  | 2, 10 => 0xffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaf000f00000000000f000f00000000000cccccc00cccccc00cc00cc00cc00cc000000ffff0000ffffffff0000ffff000000330033333333330033003333333333ffffffff00000000cccccccc000000000f0f0f0f000000000f0f0f0f00000000ffffff00ffffff000000000000000000
  | 2, 11 => 0xff00ffffff00ffffff00ffffff00ffffffffcc00ffffcc00ffffcc00ffffcc00ffffffffffffffffff00ff00ff00ff00a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0ffffffffaaaaaaaa0000000000000000ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ccccffffccccffffccccffffccccffff
  | 2, 12 => 0x3333333333333333222222222222222200000000ffff000000000000ffff00000f0f0f0f0f0fffff0f0f0f0f0f0fffff0000ff000000ff000000ff000000ff00afaaafaaafaaafaaafaaafaaafaaafaaffffffffcc00cc00ffffffffcc00cc0033333333333333330000000000000000fcfcfcfcccccccccfcfcfcfccccccccc
  | 2, 13 => 0xffffffffffffffffffff0000ffff0000ffff0000ffff0000ffffffffffffffffccccffccccccffccccccffccccccffcca0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaffffffff00000000ffffffff0000fffffff0fff0fff0fff0fff0fff0fff0fff0cccccccccccccccc8888888888888888ffff0f0fffff0f0fffff0f0fffff0f0f
  | 2, 14 => 0xfff00000fff00000ff000000ff000000ccccccccccccccccffffffffccccccccaaaaaaaaffaaffaaaaaaaaaaffaaffaaccccccccccccccccffffffffffffffff33333333333300003333333333330000f0f0f0f0f0f0f000f0f0f0f0f0f0f000aaaaaaaaafafafafaaaaaaaaafafafafffffaaaaffffaaaaffffaaaaffffaaaa
  | 2, 15 => 0xfffffffff000f000fffffffff000f000ffffffffff00ff00ff00ff00ff00ff0055505550555055505550555055505550ff00ff00ff000000ff000000ff0000000000ffff0000cccc0000ffff0000ccccccccccccccccccccccccccccfffffffffff0fff0ff00ff00fff0fff0ff00ff00ffffffffffff0000ffffffffffff0000
  | 3, 0 => 0xffffffff00ff00ffffffffff00ff00ffffffffffffffffff000000000000fffffffff0f0fffff0f0fffff0f0fffff0f0ff00cc00ff00cc00ff000000ff000000ccccffffccccffff0000000000000000aaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0a0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3ff0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5
  | 3, 1 => 0xf000f000f000f000f000f000f000f033330000333300003333000033330000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ffccff00ffccff00ffccff00ffccff00ffffffff00000000ffffffffffffffffa0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0
  | 3, 2 => 0xcccc0000cccc0000cccc0000ccccccccffffccccffffffffffffffffffff00ff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000ffffffff0000000000000000afafafafffffffffafafafafffffffff50505050505050500000000000000000f0fff0fff0fff0fff0fff0fff0fff0ff
  | 3, 3 => 0xffaaffaaffaaffaa0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f00000ffffff00ffffff00ffffff00ffffff00ffffffffffffffffffff000000000000ff00ff0fff00ff0fff00ff0fff00ff0fffffffffffffffffccccccccccccccccff00ffffff00ffffff00ff00ff00ff00fffffffff0f00000fffffffff0f00000
  | 3, 4 => 0xffff0000ffff00ffffff0000ffff00ff00ff0fff00ff0fff00ff0fff00ff0ffffffffffffffff0f00000000000000000cccc00cccccc00cccccc00cccccc00cccfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cfffff0f0ffff0000fffff0f0ffff0000ff00aa00ff00aa00ff00aa00ff00aa00
  | 3, 5 => 0xf0f00000f0f00000f0f00000f0f050505050000000005050505000000000fffffffffffffffff0f00000f0f00000ff00ff00ff00ff00ff00cc00ff00cc00ffffffff00000000ffffff0000000000ffffccccffffccccffffccccffffcccc0000ffff00ffffff0000ffff00ffffffffffffffccccccccffffffff00000000
  | 3, 6 => 0xaaaaaaaaaaaaaaaafafafafafafafafaffffffff0000ffffffffffff0000ffffaaaaaaaaaaaaaaaaffffffffaaaaaaaaafafaaaaafafaaaaafafaaaaafafaaaaf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0000f000fffffffff000f000ffffffffffffff0f0fffff0f0f0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f0fffff0f0ffff
  | 3, 7 => 0xf0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0ff00ff00f000f000ff00ff00f000f0000000ffff0000ff000000ffff0000ff00a0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaa3333000033330000ffff0000ffff0000aaaaaaaafffffffffffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0
  | 3, 8 => 0x5555555550505050555555555050505000ff00ff00ffffff00ff00ff00ffffffffff0000ffffffffffff0000ffffffffaaaaaaaa00000000ffffffff000000000f0f0f0f0f0f0f0f0f0f00000f0f0000ffff0000ffff0000fff00000fff00000ffffffff0c0c0c0cffffffff0c0c0c0c33333030333330303333303033333030
  | 3, 9 => 0xfff0ff00fff0ff00fff0ff00fff0ff000000ffff0000ffff0000000000000000cccccccccccccccccc000000cc000000ccccccccccccccccffffccccffffcccc000000000000000000ff00ff00ff00ff33333333333333333030303030303030ff00ffccff00ffccff00ffccff00ffcca0a0a0a0a0a0a0a0ffffffffffffffff
  | 3, 10 => 0xeeaaaaaaeeaaaaaaeeaaaaaaeeaaaaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaafffffffffffffffff0f0f0f000000000fffff0f0fffff0f0ffff0000ffff0000fafaaaaafafaaaaafafaaaaafafaaaaaf0f00000f0f0000000000000000000005555555555555555550055005500550055555555550055005555555555005500
  | 3, 11 => 0xfffffafa00000000fffffafa000000000f0f0f0f0f0f00000f0f0f0f0f0f0000fffffcfc00000000fffffcfc0000000000ff00f000ff00f000ff00f000ff00f003030303030303030303030303030303ff00fa00ff00fa00ff00fa00ff00fa00ccccccccccccccccccccffffccccffffccccccccccccccccfcfcfcfcfcfcfcfc
  | 3, 12 => 0xaaaaaaaa00000000ffffffffffffffffffffaaaaffffaaaaaaaaaaaaaaaaaaaaccccccccccccccccffccffccffccffccaaaaaaaaaaaaaaaaaaffaaffaaffaaffffff0000ffaa0000ffff0000ffaa000000000000ffffffff00000000ffff0000ff00ff00ff00ffffff00ff00ff00ffffaaaaaaaaaaaaaaaaa0a0a0a000000000
  | 3, 13 => 0xccccffffccccffff0000ffff0000ffffffff0000ffff0000ffff0000aaaa0000ffff0000fff00000ffff0000fff00000aaa0aaa0aa00aa00aaa0aaa0aa00aa0055555555000000000000000000000000cccccfcfcccccfcfcccccfcfcccccfcfffffffffffffffffaaaaaaaaaaaaaaaaf0f0f0f0f000f000f0f0f0f000000000
  | 3, 14 => 0xaaaaaaaaaaaaaaaaffaaffaaffaaffaaffff0000ffff0000fcfc0000fcfc0000f0f0f0f00000f0f0f0f0f0f00000f0f0ffccffccffccffcc00000000000000000000ffff000000000000ffff00000000ccccccccccffccffccccccccccffccffffcc0000ff000000ffcc0000ff000000ffffffffffaaffaa0000000000000000
  | 3, 15 => 0xfff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffffffffffffff0000ffff0000ffffffff0000ffff0000ffff0000f0f00000ff00ff00ff00f000ff00ff00ff00f000ffffffffffffffff000f000f000f000f00003333000033330000333300003333ccccffffccccffffccccccccccccccccfffffff000000000fffffff000000000
  | 4, 0 => 0xfffc0000fffc0000fffc0000fffc000033333300333333003333330033333300aaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeffcc0000ffcc0000ff000000ff000000fffffffffcfcfcfcfffffffffcfcfcfcffee0000ffee0000ffee0000ffee0000ccccffffccccccccccccffffccccccccffff0000ffff0000cccc0000cccc0000
  | 4, 1 => 0xf0f0f0f000f000f0f0f0f0f000f000f0aaa0aaa000000000aaa0aaa000000000aaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffff0000ffff0000ffff0000cccc0000ccccfcfcccccfcfcccccfcfcccccfcfcafafafafafafafafaaaaaaaaaaaaaaaaffffffffffff0000ffffffff00000000aaaaafafaaaaafafaaaaafafaaaaafaf
  | 4, 2 => 0xffffaaaaffffaaaaa0a0a0a0a000a000a0a0a0a0a000a000ffeeffee00000000ffeeffee00000000ffffffff00000000aaaaaaaa00000000f0f0f0f0fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0c000c000f0f0f0f0c000c000ffffffff000f000fffffffff000f000faaaaaaaaaaaaaaaaffffaaaaffffaaaa
  | 4, 3 => 0xfffffffffffffffff000f000f000f000fffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffeeeeffffeeee0000000000000000cc000000cc000000cc000000cc000000ffffffffeeeeeeee0000000000000000ffccccccffccccccffccccccffccccccff00ff0000000000000000000000000000000000000000003333333333333333
  | 4, 4 => 0xffff0000eeee0000ffff0000eeee0000aaaaaaaa0000aaaaaaaaaaaa0000aaaaf0f0f0f0f0f0f0f0f0f0f000f0f0f00055555555555555554444444444444444afafafafaaaaaaaaafafafafaaaaaaaaafafafaf0f0f0f0fafafafaf0f0f0f0ff0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ffffffff00000000ffccffcc00000000
  | 4, 5 => 0xfffff000fffff000fffff000fffff000aaaaaaaaaaaaaaaa00aa00aa00aa00aaf0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0ffffffffc0c0c0c0ffffffffc0c0c0c0ffff0000ffff0000ffff0000ff000000ff00ff55ff00ff55ff00ff55ff00ff55ccccccccccccccccccffccffccffccfff0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3
  | 4, 6 => 0xccccccffccccccffccccccffccccccfffffafffa00000000fffafffa00000000ffaaffaa00000000ffaaffaa00000000aaaaaaaaeeeeeeeeaaaaaaaaeeeeeeeeff00ff00ff00ff00ff00aa00ff00aa00000000000000000000000000ffffffffcccccccccccccccc00000000cccccccc00000000fff0fff000000000fff0fff0
  | 4, 7 => 0xffffffaaffffffaaffffffaaffffffaafffffffff0f0f0f0ffffffff000000000f0f0f0f0f0f0f0f0f000f000f000f00ffffccccffffcccc000000000000000000ff00aa00ff00aa00ff00aa00ff00aa0000ffff0000ffff0000ff000000ff00fcfc0000fcfc0000fcfc0000fcfc0000aaaaaaaaaaaaaaaaaaaaffffaaaaffff
  | 4, 8 => 0xffffffff00000000ffffaaaa00000000aaaaa0a000000000aaaaa0a00000000055555555555500005555555555550000f0f0f0f000000000f0f0f0f0f0f0f0f0f0f0f0f0fffffffff0f0f0f0f0f0f0f000000f0f00000f0f00000f0f00000f0f00000000ff00ff0000000000ff00ff00ff00fff0ff00fff0ff00fff0ff00fff0
  | 4, 9 => 0xff00ee00ff00ee00ff00ee00ff00ee0033333333333333333300330033003300ff00ff00ff00ff00fc00fc00fc00fc00f0f0f0f0f0fff0fff0f0f0f0f0fff0ff333322223333222233332222333322220000fff00000fff00000fff00000fff0ffffffffffffffff0000000000ff00ff33333333333333333333000033330000
  | 4, 10 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f000f000ccccccccffffffffccccccccffffffffffffffffffffffffff00ff0000000000fffafffafffafffa0000000000000000afafafafafafafaffffffffffffffffffcccfcccccccccccfcccfcccccccccccffff0000ffff3333ffff0000ffff3333ff00f000ff00f000ff000000ff000000
  | 4, 11 => 0xffffffff0f0f0f0fffffffffffffffffffffaaaa0000000000000000ccffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00cc00ff00ff00cc00cc00ff00ff00cc00ccaaaaaaaa00aa00aaaaaaaaaa00aa00aa0000000000000000ffff0000ffff0000ffffff00ffff0000ffffff00ffff0000
  | 4, 12 => 0xf0f0f0f0fffff0f0f0f0f0f0fffff0f0ffff0000ffff0000ffff0f0fffff0f0fffff0000ffff0000ffff00ffffff00ffff00ff00ee00ee00ff00ff00ee00ee00aaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ff0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cffffffffffff0000ffff0000ffff0000
  | 4, 13 => 0xf0f0f0f000000000f0f0f0fa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaff00ffffff00ff00ff00ffffff00ff00ff00fc00ff00fc00ff00fc00ff00fc00f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0ffc00000ffc00000ffc00000ffc00000ffff0000ffff0000ffaa0000ffaa00000f0f0f0f0f000f000f0f0f0f0f000f00
  | 4, 14 => 0xff00c000ff00c000ff00c000ff00c000ff000f00ff000f00ff000f00ff000f000000000000000000ffffffffcccccccc0f0f0f0f0f0f0f0f0f0f0f0ffffffffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffffffffffffffff0000000033333333ffff0000ffff0000ffff0000ffffffffffff0000ff000000ff000000ff000000
  | 4, 15 => 0xafafafafafafafaf0f0f0f0f0f0f0f0f33333333330033003333333333003300aaaaffffaaaaffffaaaaffffaaaafffffffffffffff0fff00000000000000000ffffffffff00ff00ffffffff00000000ffeeffeeffeeffee0000000000000000fffa0000fffa0000fffa0000fffa0000ff000000ff000000ff00ff00ff00ff00
  | 5, 0 => 0xffffffff00000000f0f0f0f0aaaaaaaaffffaaaaaaaaaaaaffffaaaa00330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc00a0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaffffeeee00000000ffffeeee000000003333333300000000333333330000000000000000ffffffff00000000ff00ff00
  | 5, 1 => 0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0affff0033ffff0033ffff0033ffff0033ffffaaaaaaaaaaaaffffaaaaaaaaaaaa0f0f00000f0f00000f0f00000f0f0000ffffffff00000000fffff0f000000000aeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaefffff0f000000000f0f0f0f000000000a0a0a0a0a0a00000a0a0a0a0a0a00000
  | 5, 2 => 0xffff0000ffff0000f0f00000f0f0a0a0a0a080808080a0a0a0a080808080ffff000fffff000fffff000fffff000ffcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f000000000333333330000000033333333fffcfffc00000000fffcfffc00000000f0f0f0f0fff0fff0f0f0f0f0fff0fff0ffffff00ffffff00ff00ff00ff00ff00
  | 5, 3 => 0xffffffffaaaaaaaaffffffffaaaaaaaaffffffff00005555ffffffff0000555555555555555555555050505050505050ccccddddccccddddccccddddccccdddd0000000000000000fff0fff0fff0fff0aaaaaaaafafafafaaaaaaaaafafafafa000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff
  | 5, 4 => 0xffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f000fffffff0fffffff00000000000000000cccccccccccccccccfcfcfcfcfcfcfcfffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000fff0fff0f0f0f0f0fff0fff0f0f0f0f0ccccccccccccccccdddddddddddddddd
  | 5, 5 => 0xf0fffffffff00000f0fffffffffffffffff00000000ffffcccc00000000a0a0a0a0a0a0a0a0a0a0a0a0000000000000000000000000ffffffff00000000ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ff00ff00ff00ff00ff00ffffff00ffffcccccccccccccccc0000cccc0000cccc
  | 5, 6 => 0xfafa0000fafa0000fafa0000fafa0000fffffffff0f0f0f0f0f0f0f0f0f0f0f0ff00ff00ff00ff00ff00ff00ffffffffffffffff00000000fafafafa00000000ffffffff00000000ffaaffaa00000000aaaaaaaaffffffff0000000000000000f0f0f0f0f0f00000f0f0f0f000000000cccccccccccccccc00cc00cc00cc00cc
  | 5, 7 => 0xaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffff00000000fcfcfcfc00000000fff0fff0fff0fff0ff00ff00ff00ff00aaaaaaaaffffffff00000000ffffffffaaaaaaaaffffffffaaaaaaaaaaaaaaaaff00ff33ff00ff33ff00ff33ff00ff33aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb000f000f000f000f000f000f000f000f
  | 5, 8 => 0xffffffffffffffff00000f0f00000f0fc0c0c0c0ccccccccc0c0c0c0ccccccccaaaaa0a0aaaa0000aaaaa0a0aaaa0000ffffffff0f0f0f0fffffffff0f0f0f0faaaaaaaa00000000a0a0a0a00000000000000000cccccccc00000000cccccccc0000ffcc0000ffcc0000ffcc0000ffccffffffff00000000fff0fff000000000
  | 5, 9 => 0xff0fff0fff0fff0fff0fff0fff0fff0f0f000f000f000f000f000f000f000f00ffffffffffccffcc0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffff00000f0fffffffff00000f0fa8a8a8a888888888a8a8a8a888888888ff00ff00ff00ff00ff0fff0fff0fff0f55555555555555555555555500000000
  | 5, 10 => 0xffff0000ffcc0000ffff0000ffcc000033330000333300000000000000000000ffffffff00000000ffffffff0f0f0f0ffafafafafafafafafafafafafafafafaf0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0ffff0000ffff0000ffcc0000ffcc0000ffffffffffffffff0000555500005555ff00ff00ff00aa00ff00ff00ff00aa00
  | 5, 11 => 0x5555000055550000555500005555fffcfffcfffcfffc0000000000000000ffffffffffffff000000000000000000aaaaaaaa88888888aaaaaaaa000000005555555544444444555555554444444400ff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccffffffff0000aaaa0000ffff0000aaaa0000
  | 5, 12 => 0xff00ff00ff00ff00ff00ff00ff00000000000000ffffaaaa00000000ffffaaaa00ff00ff00ff000000ff00ff00ff000000000000000000000f0f0f0f0f0f0f0fccc0c0c0ccc0c0c0ccc0c0c0ccc0c0c0ff00ff00ff00ff00ff00ff00aa00aa00ffffff00ffffff00ffff0000ffff0000cccccccccc000000cccccccccc000000
  | 5, 13 => 0xcccccccccccccccc00000000f0f0f0f000000000f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaaffffffff55555050555550505555505055555050f0f0f0f0f0f0f0f0f0f0fffff0f0fffffffffafafffffafa00000000000000005454545454545454545454545454545433333333333333333333333300000000
  | 5, 14 => 0xff00ff00ff00ff00fa00fa00fa00fa000000000000ff00ff0000000000ff00ffabababababababababababababababab0f0f0f0f0fff0fff0f0f0f0f0fff0ffff0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c00000ffff0000ffff00ffffff00ffffff00ff00cc00ff00cc00ff00cc00ff00ccff00ff00ff00cc00ff00ff00ff00cc00
  | 5, 15 => 0xffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000aaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0a0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5f00000000000000000000ffff0000ffffffffffffffffffffcccc0000cccc0000aaaaaaaaaaaaaaaaafafafafafafafaf000fffff000fffff000fffff000fffff
  | 6, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ff00ff00ff00ff00ff00ff00f000f000aaaaaaaaaaaaaaaa00000000aaaaaaaa00ff00ff0000000000ff00ff0000000033303330333033303330333033303330ffffffffffffcccc0000000000000000ffff0000ffff0000fafa0000fafa00000000000000000000ffffffffff00ff00
  | 6, 1 => 0xcccccccccccccccc0c0c0c0c0c0c0c0ca8a8a8a8a8a8a8a8a0a0a0a0a0a0a0a00000000000000000ffffffffffff00000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0af0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5ff00ff00ff33ff33ff00ff00ff33ff33cccfcccfcccfcccfcccfcccfcccfcccf00ff55ff00ff55ff00ff55ff00ff55ff
  | 6, 2 => 0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ffffff00ff00ff00ffffff00ff00ff00aaaaaaaa00000000aaaaaaaaaaaaaaaaffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000ff00ff00ffffffffff00ff00ffffffff0000000000000000fffff0f0fffff0f0f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0
  | 6, 3 => 0xf0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a055555555555555555555000055550000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0ffff0000ffff0000aaaa0000aaaa0000ff00cc00ff000000ff00cc00ff00000000000000fffff0f000000000fffff0f0f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0aaaaaaaaaaffaaffaaaaaaaaaaffaaff
  | 6, 4 => 0xfcccfcccfcccfcccfcccfcccfcccfccce0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ffffccccffffccccffff0000ffff0000eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaafafafafaaaaaaaaafafafafaaaaaaaaa00ff00ff00ff00ff00f000f000f000f0fffffcfcfffffcfc0000000000000000000000000000ffff000000000000ffff
  | 6, 5 => 0x55555555000000005555555500000000000000005555555555555555ffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffeeeeeeeeffffffffeeeeeeeeffffffffffffffffcccccccc00000000fffcfffcfffcfffcfffcfffcfffcfffceeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaa
  | 6, 6 => 0xff00ff00ff00ff00aa00aa00aa00aa00ffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeeeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaffffccccffffccccccccccccccccccccffffffffffffffffc0c0c0c0c0c0c0c0faaafaaafaaafaaafaaafaaafaaafaaaffccffccff00ff00ffccffccff00ff00
  | 6, 7 => 0xffccffccffccffccff00ff00ff00ff00fffffffffffffffffafafafafafafafaf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0f000f000f000f0000000000000000000ffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff0ffeeffeeffeeffeeffeeffeeffeeffeef0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0
  | 6, 8 => 0xee00ee00ee00ee00ee00ee00ee00ee00ffffffffffffccccffffffffffffccccffffffffffffaaaaffffffffffffaaaafffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff0005050505050505050505050505050505fefefefefefefefefefefefefefefefeffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
  | 6, 9 => 0xffffffffffffffffffaaffaaffaaffaaff00ff00aa00aa00ff00ff00aa00aa00fafafafa00000000fafafafa00000000eeeeeeeeeeeeeeee0000000000000000fcfcccccfcfcccccfcfcccccfcfcccccffaaffaaaaaaaaaaffaaffaaaaaaaaaafffffcfcfffffcfcfffffcfcfffffcfcff00ff00ff00ff00cc00cc00cc00cc00
  | 6, 10 => 0xfffffafafffffafafffffafafffffafaffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffccccfffffffffffffffffcfcfcfcfcfcfcfc00550055005500550055005500550055fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafa
  | 6, 11 => 0xffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00aaffaaffaaffaaffaaffaaffaaffaaffffccffccffccffccccccccccccccccccffffc0c0ffffc0c0ffffc0c0ffffc0c0fafafafafafafafa0000000000000000fcfcfcfc00000000fcfcfcfc00000000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
  | 6, 12 => 0x30303030303030303030303030303030ffffccccffff0000ffffccccffff0000fafafafafafafafaaaaaaaaaaaaaaaaaffffffffffffffffcc00cc00cc00cc0033003300330033003300330033003300fffffff0fffffff0fffffff0fffffff0fa00fa00fa00fa00fa00fa00fa00fa00fcfcfcfcfcfcfcfccccccccccccccccc
  | 6, 13 => 0xffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeef0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0fffffffffffffffffffff0f0fffff0f011111111111111111111111111111111
  | 6, 14 => 0xffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0fffafffafffafffafffafffafffafffafc00fc00fc00fc00fc00fc00fc00fc00fcfcfcfcfcfcfcfc0000000000000000fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20100630140400cc02004003
  | 4, 0, 0 => 0x3005020034014040341240440501000401404034104028090040040300202006403c0202000403802010004008040340040300202c004028090100640080801c004
  | 5, 0, 0 => 0x160201508c0050000c04405020005000220201805c21500020024040341050000a0640405c00500016024040540050001a0240405c1250000c0140807c0050000c068080781d50000c020150700050000c0141506c0050001a0640405c005000050101805c12500016014080540050000c014040500050000c0140804c005
  | 5, 0, 1 => 0x9010170c00050001602408034105000200640801c0050000c01408034125000020101805c0050002f0140801c0050000f014080ac0050002e0240405c005000050b41805c0050000c0142c0ac0050002a0580902015500020024040a4285000160240809c0050000c01408098005000200240405c2550000502015090005
  | 5, 0, 2 => 0x380101805c00500020064040340050000c0dc1805c3650000c0280902c0050000f014080600050002f014040340050000a0d40805c345000090cc0805c2150000c0142c0600050000a0240405c0050000c0140805400500016024040500050000c01408000325000160240804c005000310140801c0050000a02404000285
  | 5, 0, 3 => 0xa024040f40050000c038020200050000c008080340050000c0f01805c3b50000c028090200650000a0080405c0050000f02809020005000050101805c1050000a0140405c00500009020150e80050000501017084395000310140403400500020024040341250000c014080ac1d50000e02809010005000160241506c005
  | 5, 0, 4 => 0xa024041200050280901017000476030050202b0ec466000090cc0405c0050000a024041140050000a0101708c005000201100801c0050004301404060005000420240801c0050000a0101e05c0050000c0dc4105c3650000c014080601d50000c01404054005000400201805c3b5030050fc1805c0060003e0140405c005
  | 5, 0, 5 => 0xc014080341050000c014081383950000c020260700050000a02404134005000201100403400500042024040340050000a024171300050000f06808078005000220204b05c215000160240805400500016024080003250002a028090101750004a0201805c4950002a030050201550000c0682c0780050000c0140809c005
  | 5, 0, 6 => 0xc1401805c4f503005020180ec466
  | 6, 0, 0 => 0xc0140818848001800030080ac1c18028600061024040ac17181800030050ac1b18028600016024080ac5c0a1800080190ac171300060005217c080ac170858000305e0140406000600016174080ac171718000300916c2b05c3660000c024580ac5a165800030051604d0005760000c024560ac17155800030540101805c00600053148090202b05d8000300502018144006
  | 6, 0, 1 => 0x6f030091602b05d800030050201805c346000161b8050202b0018000800905c4c0845760006d014080ac171b1800068080781709000600052024081ac17085800030051a86905c0060000c1a0670ac17181800030201981805c36600020194080ac3d1918000805f0201805c2160000c0880806017001800030200206305c006000050201812024001800030050100d0ac006
  | 6, 0, 2 => 0x200142d0ac17001800030200242c0ac0060002a030050206905d80014809020171dc21600016024080ac171718001d82a030050201760000c080750ac74191800014040601700021600073014080ac170018000bc0c0140803400600005020171c824001800030050200706000600020064040ac4d0018001c44a0201805c0060000919c2b05c24181800148090202b084706
  | 6, 0, 3 => 0x201fc7e1f41700180003005020181f000600020064041ec170018000a8050201805c2460000c024580ac171558000a80c014081881760000c0140810417001800058090102b180286000051602b13424001800080090104d0845760002a058050202b121800058090207a1e4006000160240812072001800030050102b05c6c600020194040ac17191800024080ac171e0606
  | 6, 0, 4 => 0xc0e008060170018000302006408034006000860d4080ac48001800030052141805c0060000c014560ac45001800148220202b05c21600084024080ac171818000a81602408060486000200640420c1700180018409020171dc6060000c024670ac82181800080090ac1713012600020200660ac170d9800148080ac1708c21600081024040ac17001800014082001805c006
  | 6, 0, 5 => 0x20008040ac17001800030051608b0ac0060002017c080ac3d085800080092146b05c2160002003c090202b001800080090102b1341260000c0140822817001800030052242b05c0060000c17805020000e58000244a0101805c0060000c0380a02408001800030200ac17220006000610202b05c23181800030200240815c8760000c01404060000a18000805f2142b05c216
  | 6, 0, 6 => 0xc0807506017191800080090107b05c1260008f030201d42b05d800108050102b05c006000200240405c000a5800028090200405c00600020238080ac1700180003005020171dc6c60000c080050204e15d8000308d014080ac6c6000201940805c771918000bc200240801c00600020230080ac17191800080350201805c3460006d0140806017001800030201982b0f4366
  | 6, 0, 7 => 0x20024041ac17085800080350209424c0060004202404060170018000300916c2b0d89260002a030050209105d800030200ac172406460000c01408180570a18001fc050201805c00600016014080ac79001800080090108305c1260002017c040ac17085800148090202b12021600005020181342400180003005020621340060000c0140406017001800028090d40405c006
  | 6, 0, 8 => 0xc0245b26c170d9800030202682b05c3660000c0140826418001800184090202b1206060000c0245805c5915d80005809020181e400600016014980ac1700180003005020170843960002011004060170018000c40c014080340060000c25c08060170ed800030202582b05c3660000c080090200d0498000305402018120006000200102b05c9500180014c2017c080ac176
  | 6, 0, 9 => 0xc01408000390a180003005020182940060000c014a4060170d980028c0a0d40805c0060000c024a20ac170d9800080090102b05ca1600052024080aca00858000300527c1805c0060000c178050207200180008009278170845760000c0140822c18001800058090207a05c5c60000c014080609d0018000805f0206b05c2160009c024040ac17001800030080dc4105c006
  | 6, 0, 10 => 0x202a409010170018000301805c1b0700060000c01408060170418000a80c1780502018600020194080ac4819180003020198171dc3660002017c0805c77085800030200ac172a0a76000050202b090600a1800030051602b05c4f60002a030540201805d800184092982b05c606000200d4080ac3d0d18000300a0140805c00600042008040ac170018000805f0202b084706
  | 6, 0, 11 => 0xc1a0080ac51181800030200206615c28600031080090200700180005809020150600060000c0140805c000e5800080350102b05c3460000c0146a0ac171b18001b4050102b05c006000091602b05c241658000300516c2b05c36600020064081ec48001800014080ac172b00060000c080750ac3d1918002ac051602b05c0060002a030050200d0ad800080aa0101e05c006
  | 6, 0, 12 => 0x20024040ac17041800148090202b1342160000c028020201700180010809010b105c0060000c0800902015001800030050100d0600060000c06808078000a18002c00c024670ac176000160102b05c1c0018000307e0ac172bca760000c0245b060170d98002ac091601805c0060000c08009020000c980003005020172b8006000ad024080ac17085800108090102b0f4006
  | 6, 0, 13 => 0xc024080ac172e580003005020b805c006000160240806017171800184090202b13460600042024042dc17001800030050201805c4f60000c150080604d0018002d80c080660ac1760000c014081c8000a1800030051582b1340060000c024670ac600a1800108090207b2d40060000c0140805c002d1800058050202b05c5c60000c2cc0502018001800030092c82b05c606
  | 6, 0, 14 => 0xc0146a06017001800014040ac170e8006000202f809010000a18000300a024080f400600042024082f417001800080090ac172f0006000ab01408060170018000a80c01408060286000200d4080ac342ed8000248016c2b05c366000200d40805c770d1800030201982b1203660002017c080ac4808580003008060172e80060006d0140805c770018001b48d014080ac006
  | 6, 0, 15 => 0xad0240405c0015d800064040ac172bc0060002f080090100d0018000300916c2b0f4366000090101805c3a0018000305b0dc2b05c3660000c308091602b001800080650202b1346460000c02018070c1001800030201d4171dc646000051280406017001800030050202b3000060000c0140805c720018000303e0140805c0060000c0201e05cbf0018000300919c2b05c606
  | 6, 1, 0 => 0xc7030201f82b05d800030200dc2b05c36600009010172bc2115d800030053181805c0060000c014c506017001800030201f81729c576000202f8090101700180018409020171803960002031009010170018000805f0202b2802160002a030050201805d8001080930c7b05c0060000c0807e1f41729d80010809010171dc0060000c01408060a00018000300a0240405c006
  | 6, 1, 1 => 0x20024cf05c4c00180003005020183380060000c080cd0ac17191800058050101700057600016024080ac3d1718000300a0201e05c006000cc0240406017001800080aa0201e1200060000c32c0502018001800030203282b05c47600042024040ac4500180008065020c905c646000200240405cc815d800080380102b05c006000420102b05c2300180003005020b11a4006
  | 6, 1, 2 => 0x50601706c240018001b4051a82b05c0060000c0146205c1b001800058080ac480700060000c014080ac1734d800024040ac172bc126000160142b1201b00180003020348080ac17600020024d10ac17001800080be0d40805c3460000c0206905c1c0018000304301408060006000d00140806017085800030051a41706c006000200d4080ac480d1842024040ac17000477
  | 6, 1, 3 => 0x20024040acd6001800058090604806c006000200d4080ac17125800030201982b1343660000c014080601729d8000805f0202b134216000b0030050202b0a1800080190102b05c12600020024040ac173558000807e0ac17090a760000c080750ac481918000201805c1c09000600016024040ac1717180003008188170700060000c080090202b075800218353502b05c006
  | 6, 1, 4 => 0xc0240816c570a18000300502018368006000200240405c210e58000305b0ac1708c36600016174040ac170018000c42002404034006000200640405c0015d80008043024040ac0060000c0243302017001800024d90202b05c2160000c014080acd80018000a86d014080ac1760000c0245b05c770d9800108090102b1200060000c0280805c230018000300935c2b05c476
  | 6, 1, 5 => 0x9020181203a0018000800a0240405c0060000c3847e0ace00018000302001408054006000160240805c771718000a842024040ac176000df080090202b05d800030203782b05c0060000c3740502017001800080aa0240805c1260000c0142b134dc001800014080ac480e80060000c014040603d001800080db0640405c0060002a030050200d061800030091602b164286
  | 6, 1, 6 => 0xc0140805c0038d8000300916c2b120366000420242b05c4c001800080350202b134346000200240405c1215d800080090101805c1060000c0140838817001800030091602b05c596000b60300916c2b05d800030051a8171dc006000160202b05c231718000308d0146a0ac0060006101408060170018000300a02408120006000200248026c170d9800030050f01805c006
  | 6, 1, 7 => 0xc178050601b001800030c2014580ac0060000c1501805c1b0018000a80c02809020176000203940805c2115d8000300919c2b14460600016014081200015d8000300916c4105c3660000c080750ac4d191800014400201805c0060000c014670ac1718180033009020181200060002036c0901017049800148090ac1706c2160000c014e40ac4d00180003005020180004e6
  | 6, 1, 8 => 0xc014082c42b1b1800058090202b05c10600016024080ac48171800030201d4c905c6460000c0200d0ac1c001800080c40140405c0060000c014080f4000e5800030050342b06c0060000c01408300180018000305e020180700060000c0140839817001800184090ac1706c6060000c0803c0ac170ed8000300919c1805c6060000c0807e0ac1713d800108090102b134006
  | 6, 1, 9 => 0xc0140405c000e58000300501018114006000420240420c17001800030200f02b05c646000050206905c24001800080090102b048eb600016178050102b001800030050201805c496000050102b05c003a9800108090107b05c0060000c3a4050202b0018000300516018134006000e8014580ac17001800030051602b1680060000c0140805ce7001800080be0140405c006
  | 6, 1, 10 => 0xc01408060f10018002acf01602b05c0060000c014d40601700180003005060ef06c00600016174080ac480018000304202408034006000200f80901017001800030080ac170706c60000c0242b05cee181800024080ac173b4006000050206205c24001800030050ac1706c6c600020100080ac170ed800080650ac1706c646000ec080090102b05d80c080050fc2b05c007
  | 6, 1, 11 => 0x200d40805c343c9800030050601b000286000160240801c180018000a80c0146a0ac176000200d408250170d1800030090ac17370596000000300502015001400080400202b05c64600016024c50ac17171800030c2014080600060000c068080783d001800194080ac172bc64600016024041e81700180003020024040540060000c028090204d0018000302011008034006
  | 6, 1, 12 => 0xc06804078170018000300501018120006000e8014080601700180003005020181680060d405010560ac17001c00080080ac173d8646000053d41805c24001800030053d02b05c0060000c024083cc17001800030050203d1c80060000c0807e0aca70a18000000a0240405c0050000c02018070000a18000300916c2b13436600016014080ac7c0018000300919c2b0f4606
  | 6, 1, 13 => 0x2017c2b05c1b08580018409020fa05c6060000c0141805c1b001800080be024040f40060000c0140405c7200180003005020183600060000c01408060f90018002b4090102b05c00600016014040ac000a18000a80c014080603d600016174c50ac17001800080090102b3e0006000520240805c2115d800080083282b05c2160002010c050102b001800030053dc1706c006
  | 6, 1, 14 => 0x5f0202b05caf085800030091602b164ff600016014040ac17001800030200201508c006000200d4d40ac170d18000a80c014040601760000c080660acfd0d980003005020fe0ac0060000c01408060fd0018000580901018000286000610240805c6015d80003005020fc05c0060000c3ec5006017001800058090202b1345c60000c0807e0ac1729d8000300806017070006
  | 6, 1, 15 => 0x20064040ac000a180008065020171905760000c0242b05d030d98002ac091610205c0060000c178050206900180c014080342b0003b70000c3c0580ac4d001800030050201818028600020064081ec17049800404350102b05c006000860d4080ac93001800030051602b05c59600016024080ac171558000240835c2b05c216001000300502018001800030660ac172bc366
  | 6, 2, 0 => 0x1050201805c2400180008009214170845760005e0140806024001800030050202b1446060000c0141805c4c0018000305e014081880060006d014082c42b001800030091601805c5960000c0246705c77181800080350109405c006000540201805c24001800410050102b05c00600042024081ec4800180003005020171b0576000611a0080ac17181800058090101805c006
  | 6, 2, 1 => 0x6d0142b05c1b00180003005020150ac0060000c015090ac17001800030051604d1dc0060000c0807e0ace029d800030670ac1708c606000160240805c210e5800014080342b09000600031058090200d001800030050204b05c0060000c025080ac17001800080090102115c28600107024080ac17001800058090202b171066000202f804078170018000300502048000396
  | 6, 2, 2 => 0xc01408060c1001800030092cc080ac606000050202b05c241b1800014040ac170846060000c0140806017049800428050102b05c0060001602408060a5001800028090102b05c00600016024081e848001800080090208015c2860007f3847e0ac170018001b4080ac17070006030050201805c210edc00030050101813400600020064040ac17001800080350ac1706c346
  | 6, 2, 3 => 0xc0680807848001800030200240809c006000200d4080ac17431800428090101805c0060001602408060170418000804a0202b05c496000202f809010450018000300803418070006000350202b05caf0d1800030050341806c006000202f80405c23001800080350110b05c0060002a03005020170e5800080090102b0482860000c01408060171658000800901017084576
  | 6, 2, 4 => 0x20024040ac1704980001408060240002860000c0140812072001800030050206200028600020024044381715d8000306e014080600060000c01408060004358000300919c2b1206060000c024580ac3d165800030750ac172bc64600020064040acb50018202f809010170004770002a030200240805580003020198170d85760002017c0805c2115d800030e901408060006
  | 6, 2, 5 => 0x202f809010480018000800944c0805c216000160240805c5c4498000a80c0680807817600042064040ac170018000a80c01408060486000760300502017001800080080ac174442160000c0142b05d10001800030092982b05c606000160240403418001800030051602b43c0060000c0681902017001800148090204b05c2160000c014040ac600a1800058093147a05c006
  | 6, 2, 6 => 0xc014081dc600a18001b405020170005760000c01517020180018000a80c014580ac4d6000050201845824001800080350209412000600020024040acb5049800410050202b1200060000c0140805c004558000300a0241706c0060002a03005020171c9800080660ac1709036600114080350202b05d800014080601709000600020394080ac17085800030050204d000396
  | 6, 2, 7 => 0xc0800946417001800058053142b05c0060000c0245805c77165800030094602b05c3660000c0807e0601729d800108090102b05c1260000c02819020170018000301a0242c0ac0060000c014f50601700180003016024080540060000c014080610f0018000300916c2b3f43660000c01408060930018000a8202f8090101760000c068090201704980008035020170d0576
  | 6, 2, 8 => 0x16024c506017001800080080ac174803460000c1602b05c231658000811f0202b05c2160000c0146a2c42b001800030201d42b4786460000c014080607900180001408474170900060000c014083f8180018000305e014080ac6c600016024080ac171258000301a0201e134006000090211c0ac17181800030201d417190576000160240446c170018000300502018468006
  | 6, 2, 9 => 0xc025250ac1718180003020025240ac1760000c081230ac17191800030050209105c006000202f80905c4c001800030201402b05c4f600052024080ac210a1800030050204d1c8006000160242b05c1b17180003020024080341060000c01408488170018001080901017000576000160140406017001800058093181805c0060000c08009020174858000300919c2b134606
  | 6, 2, 10 => 0xc1a82b05c1c00180003c1a024080ac0060000c01408034690018000a80c014080604d60004236c09010170018000305402018000286000203940405c0015d80003127024080ac6c600065014080601700180c01408034180003b700126024080ac1708580005843014080ac0060002f0140406017001800030052601805c0060000c3c0580ac5a0018002c061024080ac176
  | 6, 2, 11 => 0xc2cc050202b181800030201f82b29d2c60000c01408054180018000300919c171803960000c014180f41b0018004ac16024080ac1760000c0800906c5721d800030220204b05c00600052024080ac170858000140803418090006000201d42b05c24191800030200202b05d2a600129030050202b05d800080be0240413400600061024080ac600a18004a0200240405c216
  | 6, 2, 12 => 0x20194080ac640a1800031050201805c006000090202b05c3a171800080043282b05c21600020024044b41700180003020024040500060000c1780502018001800030091602b1205960000c014081a4171b1800080350202b24c3460000c0243c0ac17181800030200240804c006000200140405c2115d800080190101805c0060000c0807e0ac3d29d800030080603d070006
  | 6, 2, 13 => 0xc0245b05c3615d80003005020184cc0060000c0140805c6c455800058050102b0f40060144a010560ac17001c000a80c37405020176000654c8080ac17191800184090202b4c46060000c0807e05ca74c18001840919c2b05c6060000c014080612f001800080090acd61300060000c014080342b001800184090202b05c606000ab024580ac17165800024080ac174b8216
  | 6, 2, 14 => 0xa0240805c2400180003005020183bc0060000c014084d81700180008016024080540060000c0800902017095800030050201805c5c600020194080ac17191800080084d42b05c64600016024040603d001800080050102b05c12600009100080ac171818000807f1f82b05ca7600020024084d017001800030e11f82b05ca760000c3847e0ac4d0018000300406017070006
  | 6, 2, 15 => 0xc0146a05c0015d80005805020181200060000c3c0580ac171658000245b0ac1709036600020064040ac3d0018001b4054242b05c006000160240805c5c15d8000bc1a0240405c00600020194750ac17191800080094e02b1340060000c014080ac001198000c4050101805c006000200240406017049800058090102b05c55600009010d70ac17085800030080ac174dc006
  | 6, 3, 0 => 0xc0141706c000e5800080190207b2d40060000c014080acce18180003005020f705c0060000c16c660ac170d9800080090103d084576000204f0080ac1708580003020024080a428600020064042c417001800030200242b05d3b600020194080ad3a191800081390102b05c0060000c0807e05c7729d8001b45e014080ac0060000c080660ac360a18000805f0202b084286
  | 6, 3, 1 => 0x16014040ac45001800080090113f05c2160000c080090541b0018000300519c1805c00600016014080ac17125800030201982b05c3660002017c080ac1708580008009010cf05c0060000c0140806017001800030054f81805c00600020064042dc170018001b527024080ac0060000c014084f4170018000300805c1c000396000160140405c77001800030091602b134596
  | 6, 3, 2 => 0xc0245805c59509800058040601708c0060000c0140805d4100180003005020600e428600020195400ac17191800031320202b1902860000c0b8090201700180003005020070ac0060000c080090201f00180014c200240405c5760000c0140806116001800080350102b05d0c6000051a82b05c24001800030051d41805c00600020024040ac3d04980008019020bd05c006
  | 6, 3, 3 => 0x145014040601700180008019010171dc0060000c0681e05c1b0018000300806048070006000200d4080ac340a180003005020182d40060000c014081883d001800030050604806c00600020024080ac1751180003009020152bc0060000c0140805d430018001b4050206905c006000160240405c000e580008009010b105c1260001602404060450018000586e024080ac006
  | 6, 3, 4 => 0xc014171c81b001800058090202b1e45c600020194080ac74191800148050202b05c2160000c0140847417001800030020201805c006000200d4d42501700180008009010b705c1260002002404084571c1800030094602b134006030050101805c000edc00080090b42b05c00600020064c31ec17001800014080603d090006000860d4080ac170d1800030201f82b120a76
  | 6, 3, 5 => 0xc0143c0ac17181800059490102b05c0060000c01404188170018001b409021480ac0060000c0802b05d470d9800108090207b05c12600020088080ac17085800000160240805400500016014040ac48001800080190102b1140060000c0245840817165800030090ac175180060000c01408060e0001800030201d42b1902860000c020171c81c001800030050106905c006
  | 6, 3, 6 => 0x160240406048001820064040ac1700047700061024080ac51181800030580ac4d0700060002a030050601706d8000800405c2308457600042024040ac000a1800184050202b05c606000200d4080ac170d1800030201f82b05d0c6000200202b05d4c001800031321d42b05c6460000c52c080ac17001800148090201805c2160000c01408528170018000140406017090006
  | 6, 3, 7 => 0xad0240805c2115d800014400202b05c6060002a058050102b05d80003020024081385760000c014c30601700180005809010171c8006000090102b05d4d001800030050202b1804e600020024c31ec17049800030201d42b05c646000200240405c77049800184090201805c60600016174080ac79001800030080dc1805c0060002a03008060170718000800901045084576
  | 6, 3, 8 => 0xc080ca0ac170d980005805020481dc006000200251301017001800030050601754400600020024040ac45049800030050202b54028600020110040ac17001800080190102b1200060000c0240805c30001800030050201853c006000200102b05c23049800108090102b05c006000be0240405caf001800538090101805c006001000a80c014080618000301a024080ac1d6
  | 6, 3, 9 => 0x200240405d53001800148092142b05c2160000c02809020000a1800030050201805c6c6000350140406017001800218350102b05c006000201940806017191800080e50102b05c006000be0280901017001800080090115205c5760008f080650202b05d80003005020990ac0060000c0140806074001800030201982b0d8926000202f819010170018000a81602404060176
  | 6, 3, 10 => 0xc0245b0ac360a1800030205582b05d0c60000502017090000e5800030050215505c00600052024080ac3d085800030201f82b134a760000c020181341c0018000300502018000466000160140805c2115d800030201989b05c366000160142b05c4c001800030050604d06c0060000c550090202b05d8000305e0146a0ac006080090102b05c1211dc000800901048084576
  | 6, 3, 11 => 0xc0246705c6015d80003009014080540060000c0280902017001800058050102b134006000200d4080ac17285800031270246a0ac0060001602408120000e5800030680202b1802860000c024673e817181800030050201855c0060000c150080603d001800030e9068080780060002a080190102b05d800058090601713000600042024040acb5001800058080604808c006
  | 6, 3, 12 => 0x5809010181340060000c4c8080ac7419180005809020150ac006000200248005c3615d800030091602b05c4f60000c081400ac17191800080090201509000600052024040ac17085800080090102b1201260000c024d70ac170d9800184090202b0f4606
  | 7, 0, 0 => 0x2a03020024085702b7000a3080350202b134007000200142b05c1b0900070000c080090201756c57700020020660ac170900070000c080081ac1708c0070000c568080ac175640070000c080f00201805c0070000c2b4090202b05c007000000300916c2b05c3660000c08009021581340070000c058050202b0002870000c08009290171dc367000200580901017000577000d0148090202b05c2170000c080090202b3e0007
  | 7, 0, 1 => 0x2a08009020800ac1770002002465020170005770000c578050202b05c0070002f0800901017000577000d0080090201805c2170002a030050201805c0070000c0800933c1706c007000200202b05c1c0900070000c568080601708c0070000c080091a41706c0070000c080be024080f40070000c0815d0ac1706c6470000c024080ac172bc5c70000c080080ac9d08c007000ab080090202b0f40070000c080c2024080ac007
  | 7, 0, 2 => 0xc0240806017590007000090215805caf0900070000c148090202b1340070000c05809020180002870000c024050601706c0070000c218090ac1706c0070000c080090202b58c0070000c080a40ac1708c36700020058090ac4806c0070000c0805d0ac1706c0070000c024080acef2bc0070000c080050202b05ca7700162080090102b05c0070000c0800905c1b0016170000c08009580b705c0070000c57c080ac482bc007
  | 7, 0, 3 => 0x12b03020024080ac17700020024080ac930900070000c0816a1f8171dc0070000c0800805d6908c0070000c080091f82b05ca770000c5a0050202b05c007000200241805c1b0900070002a03020024081345770000c080090201759c0070000c02408060170700070000c080092900815c2870006d080091a82b05c00700020024080ac485980070000c080091881706c0070000c080090202b05cd370000c080090ac17594007
  | 7, 0, 4 => 0x16e030050202b05c0070000c384090202b1200070000c024085b4172bc007000050202b05caf0900070002a03020024850ac1770000c080092142b2800070002f080db0240405c007000203a0090202b05c0070000c0245b0ac1706c0070000c0800805c7708c0070000c024080ad6c2bc00700020024f50ac17090007000200242b05c4c0002170000c025320ac1706c0070016b080090202b05c0070000c068090202b05c007
  | 7, 0, 5 => 0xc08009020175cc0070000c024080ac172fc0070000c080095c82b05c007000201fc090202b1200070000c5bc090202b1446070000c080be0240405c0070000c058050202b05c007000ab080090102b05c0070002a03020024040ac2870000c024081a4172bc0070000c080090202b5c40070000c574080ac172bc6470000c5c0050206905c0070000c5bc050202b05c6070000c080090201805ca77000b003020024080ac287
  | 7, 0, 6 => 0xc024084602b05c00700016024050102b05c0070000c080090202b13434700178058090202b1e40070000c025770202b05c00700020024080ac7909000700016024080ac482bc0070000c0240816c2b3f40070000c024171dc1b2bc00700176030200240805c0070000c174080ac172bc0070000c0240805caf0016170000c08005020c905c00700020024080ad7509000700000058090202b05c5c6001740a80c0800905c1b7
  | 7, 0, 7 => 0xc080090ac1706c007000200242b05c4c5440070000c5bc090201805c6070000c0805f0202b1200070000c080090202b5f4007000090201805caf0900070000c0817c0202b05c0070000c024080ac175ec0070000c080090f41b0005770000c02408188172bc0070000c080090202b3600070002a1b420024080ac1770000c080090217a05c00700020024f50ad160900070000c080050202b368007000205e4350202b05c007
  | 7, 0, 8 => 0xc080350209405c0070000c0ac1706c232bc00700000030051a82b05c0060000c0805e02408000577000b603020024a40ac1770000c410050202b05c0070002a0315f0202b05caf70000c080050102b0f40070000c080096002b05c0070000c058090201805c0070000c080190202b00028700020024040ac4d0002170000c080093142b0f40070017f080090102b05c0070000c178050202b0006070000c0817e0202b05c647
  | 7, 0, 9 => 0x2a03020024080341870000c080090ac4c0002870000c080be0201e05c0070000c080090102b2800070000c5c009021480ac00700174030200240805c5770000c08008060175640070000c080090212f0005770000c081840202b05c007001740a80c0240805caf70000c08009020183680070000c0240805caf0018370000c080090ad8206c0070000c08005020170003970000c080090ac176040070000c080090206b120007
  | 7, 0, 10 => 0xc0253e0ac172bc00700020024080ac480e80070000c080092902b12036700020024082002b1340070000c080090202b05d8670000c08009010180f40070000c024080f4af0005770002a080090202b1342470002a030e1024080ac1770000c014580ac1706c0070000c080090202115c287000d0080092142b05c217001744002a030200240870000c614091610205c0070000c080090ad1606c0070002a03020024040ac177
  | 7, 0, 11 => 0xc630050201805c007000d0080090202b0f42170018b0a820024040ac1770010003020024080ac00700020184050202b05c0070000c080dd0240805c00700020024080ad8a0900070000c0258920c172bc0070002a0807f024080ac1770000c080096202b05c0070000c080090ac4d3700070000c080f00202b0f40070000c024080ac172bc00700187080090102b05c0070000c020580ac170700070000c080050f02b05c007
  | 7, 0, 12 => 0xc080090202b001917000ab08009020171dc0070002a03020024081dc287000202a8090202b1200070002a0302017c080ac1770000c080190202b05c0070000c0805f0202b2800070000c080090102b05c5570000c081900ac1763c0070000c080090203d6380070000c080050210205c0070000c080096342b1340070000c080090202b00087700020184090202b1440070000003005020180f40060000c024670ac172bc007
  | 7, 0, 13 => 0x198080090102b05c00700020024190102b05c0070000c0800902017170577000200242b0f41b0900070000c024085601765c0070000c024080ad162bc00700196030200240805c0070000c080090acb506c0070000c080080ac176540070000c080090ac176500070000c024750ac172bc0070000c028090202b05c00700020024040ac170019370000c080090ad921300070012808009020170900070000c080092142b134007
  | 7, 0, 14 => 0xc670090202b05c6070000c080050202b0004e70000c08009020ef0005770000c0819b0202b05c0070000c080090219a4bc5770000c014080ac170846070002a03020024081ac1770000c080091a8171dc0070000c428050202b05c0070000c080090206b2800070000c36c1a0201e05c0070000c0808d0246a0ac00700020184090201805c0070000c0240405caf0005770000c0816a1f82b1200070000c664080ac172bc007
  | 7, 0, 15 => 0xc080090201767c5770000c0807e0ac171903670000c080096782b05c0070000c080090202b048287000ab080080ac1708c0070002a030200202b08c2870000c674050ac1706c007000b0030050202b05c0070000c014080ac1765c0070000c080090202b0f4a770000c080090201708457700020178090202b0900070002a03020024080ac9d70000c080090202b29d2c70000c080090ac171300070000c080f00102b05c007
  | 7, 1, 0 => 0xc080086901708c0070000c080090202b1642870000c08009010176380070000c21809020e605c0070000c674080ac17070007000a3080350209405c00700000030050101805c0060000c080050201812000700020014400202b05c0070000c080050203d1dc0070000c0800968c17688007001a1058090202b05c007000cc080090202b120007000d0080090102b05c2170000c081a00202b05c6c70000c080be0201708c007
  | 7, 1, 1 => 0x2a030200240805d6970000c080540ac1706c0070000c024080acb52bc0070000c080090207d0002870000c0800902017000e370000c080050209405c007000200140805c240005770000c428090201805c0070000c0806a0ac1708c0070000c080080ac176980070000c0242b1201b2bc0070000c0801a0201e05c00700020024080ad2f0900070000c57c080ac4d2bc0070000c080090ace006c0070000c080090202b05da57
  | 7, 1, 2 => 0xc014080ac001802870000c0805e0142b06c0070002a030200240805c7770000c080db0781706c0070000c5bc090202b0f46070000c08009020a01dc0070000c69c090202b05c0070000c080090201729d3070005334020024080ac1770000c108090ac1706c0070000c0815d02017190577000090202b0f4af0900070000c0815f0215805c0070000c08009020fa0002870000c080093902b13400700145024040ac172bc007
  | 7, 1, 3 => 0xc080090210e05c5770000c384090202b05ca770000c024080ac176a40070000c080090102b05ca770000c384090202b134007001a808009020170845770000c080190202b2d40070000c08009020c90f40070000c21809020170005770000c08005020171c8007000d00805f0202b05c2170002005809020480005770000c0805e0202b0700070000c0805d020170005770000c0800919c2b05c607000d0030050201805c007
  | 7, 1, 4 => 0x174030200140805c0070000c080096b42b05c3670000c080080aca008c0070000c081ac0202b05c0070000c080081f82b05ca77000201fc090202b05ca770000c024080ace02bc0070000c02532020170005770000c080080ac3d5640070002a030205a87e0ac177001ab080090202b05c0070000c6a80902018000287000201fc090202b1340070000c08005010171dc0070000c08009314171dc0070000c014080601706c007
  | 7, 1, 5 => 0xc0815f0201805c0070000c08009020c00600070000c080090202b05c5970000c080090202b6b8007000090102b05caf0900070000c080051602b1340070000c0801706c2300057700178058090202b05c5c70000c150080ac172bc00700020024080ac170905c70000c080080603d08c0070000c080090202b05c1270002a030200202b05c2370000c024580ac170005970000c0240816c17000577000d0080090206b05c217
  | 7, 1, 6 => 0xc080c50ac1708c00700020024080ac176c80070000c025b11602b05c0070000c025b00ac176bc0070000c080090203d00039700020024080acef0900070000c08009020170d0f270002f080091ec1706c0070002a03020014080601770000c080050202b05c4970000c080090342b06c0070000c5bc090102b05c6070000c178050202b2bc0070000c36c08078172bc0070000c0805f0202b1340070000c080090209405c347
  | 7, 1, 7 => 0x1b6024040ac172bc0070000c080090206b134007001000a80c080090ac1b70000c014080ac170006070000c108190202b05c0070000c080091e81706c0070000c080f0020171dc0070000c080050102b114007001b503020024080ac0070000c08009010c905c0070000c080090adb406c0070000c08009020b10ac6c70000c080096cc2b05c0070002a030090ac1706caf7000d0080090202b0847070000c058090200d060007
  | 7, 1, 8 => 0xc024050206905c0070000c080040ac175640070000c080e9024080ac0070000c080be02408120007000d008009020171dc2170000c080090219a15c2870000c0800916018134007000ab080090202b1200070000c080680202b0002870000c080091602b1680070000c0800919cfa05c0070000c080090102b36800703009014041582b05c0080000c080096dc080ac00700016014080102b05c0070000c080094f817000577
  | 7, 1, 9 => 0x20184090202b0f40070000c080040601708c0070000c0201708caf0005770000c080050acef06c0070000c0800919c1700057700020024081a4170900070000c024080ac176f400700020024f50adbc09000700020574080ac170906470000c081bb0240805c00700020024040ac17000ea7000a3080353502b05c0070000c024d90202b05c007001ba03020024080ac007001b903020025b80ac1770000c080090ad4f06c007
  | 7, 1, 10 => 0x20024171dc1b0900070000c080090206415c28700020174080ac17090007000200240805c240016170002f024081ec172bc0070000c081a00201805c0070000c08009021020f40070000c08009010181140070000c024080342b2bc0070000c080090ac7406c0070000c0806e024080ac0070000c080050202b3c40070000c080092902b1343670000c080053502b05c00700016024050202b12000700020025be0102b05c007
  | 7, 1, 11 => 0xc01408160170005770000c0800902017700007000200240818817090007000d0080080ac1708c2170000c08009021160005770000c080090ac1706c6c70000c080091d4170005770000c080096fc2b05c00700009014080601709000700086024080ac1709000700016024080101805c00700178058090202b0002870000c08009010170003970000c024c30ac172bc007001780585d0202b05c0070000c024050206205c007
  | 7, 1, 12 => 0xc0801930c2b05c0070000c080090ac1770c0070000c08009060ef06c007000094c8080ac170900070000c080091d42b4780070000c080c2014080ac0070002f080190207b05c0070000c08009020171dca770000c0800926c1706c0070000c708090202b05c007001000a80c024080acaf70000c0800805d8e08c007001c1080090ac1706c0070000c080090202b2d41270000c024081e8172bc0070000c024970202b05c607
  | 7, 1, 13 => 0x20184090102b05c0070000c080680202b05c0070000c080050ac1b0002870000c014080ac180f40070000c080081982b0002870000c0242b05d512bc0070000c080080ac177180070000c714050202b05c007000200ac1706c230900070000c614091602b1680070000c08009020183c40070000c024080ad4f2bc0070000c080093501805c007000000300502017000396000090205b0ac170900070002a031c4080090202b7
  | 7, 1, 14 => 0xc724080ac172bc0070002a2ac20024080ac1770000c01408060170700070000c080090110205c007001c803020024080ac00700009020171dcaf0900070000c080091201b0005770000c080080ac1c0002870000c0816a1f82b05ca770000c0800948c2b05c0070000c080090202b1e45c70000c024080ac742bc0070000c080090209b3f4007001740a8200240805c2470000c080090202b71c0070000c0816a1f82b134007
  | 7, 1, 15 => 0xc080093142b12000700020014f50ac170900070000c08009020940f400700020024080f4240005770000c068050202b05c0070000c08009020177280070014508009010170005770000c024080ac172bc6c7000090d4040ac172bc0070000c08009020b50005770000c0806819c2b05c0070000c5c0050202b05c6c70000c5bc09020171dc6070002a030202f8090201770000c080080ac1708ca770000c080093502b05c347
  | 7, 2, 0 => 0x178058090202b05c0070000c108090202b05c1270000c0240826c172bc007000200258920c170900070000c014082c41805c0070000c080080ac1772c64700020024080ac170900070000c714090201805c0070000c02408560af0002870000003020024080540060000c0800502018134007000200253e0ac170900070000c080050102b120007000203a0050202b05c0070000c080050202b1680070000c0205b1982b05c007
  | 7, 2, 1 => 0x80ac1708caf09000700020024670ac170900070000c080090203d1c80070000c080093d42b0002870000c67405020170005770000c404090102b05c0070000c218090202b24c0070000c08009020da1dc0070000c080090207d3800070002a031cc080090201770000c081490102b05c00703009014041602b05c0080000c0242b1341b2bc0070000c080090601b0002870002a030200246a0ac17700020064080102b05c007
  | 7, 2, 2 => 0xc08009020181680070000c080090103d1dc0070000c08009020e0000577080090d4041582b05c00800020024f506017090007000a3080350ac1706c0070000c08005021cd05c0070000c068090201805c0070000c080093d02b05c0070000c014040ac1805c0070002a03020014080ac3d70000c014080acaf0002870000c5bc080ac1708c6070000c0815f0202b0f40070000c080095601706c0070000c0800805c77564007
  | 7, 2, 3 => 0xc080093dc1706c0070000c080f00202b1200070000c08054020170005770000c080050ac1706c00700020024080ac171e00070000c080081982b05c0070002002408010170845770017403020024080f400700020024080ad160900070000c080083241708c0070000c73c050202b05c00700020024750ac170900070000c38409020b805c0070000c014080ac17001ce70000c08009010181200070000c02408120af000577
  | 7, 2, 4 => 0xd0080090202b120217000ab080f00202b05c0070000c0805e014080005770002a03020024080aca070000c080090202b7400070000c080080ac170700070000c0800945c080ac0070000c080080acda08c0070000c080090109405c0070000c080090ac5106c007000200240405c240005770000c10809020170005770000c058050201805c0070000c0805d0202b1e40070000c080092782b05c00700005020580ac17090007
  | 7, 2, 5 => 0xc080040ac3d08c0070000c0800930c2b05c1270002a030200241706c5770002f080090207b05c1270000c080090204863800700020058090102b0002870000c6a8540201805c0070002a03020024080603d70000c750091602b05c0070000c02408060af0002870000003005020181200060000c015d30202b05c0070000c014080ac17001d270000c148090ac1706c0070000c080fb1402b05c0070000c080090202b744007
  | 7, 2, 6 => 0xa30d4080ac172bc0070002a03020014040ac1770000c024080acaf7580070000c080090601706c0070000c0800919c2b2080070002a03020024c50ac1770000c0815f0102b05c0070000c08009010171c80070000c02408560172bc00700020025d50102b05c21700020574650202b05c6470002f030050201805c0070000c080050202b3f40070000c0800902018360007000000301a0201e05c0060000c08009020183e4007
  | 7, 2, 7 => 0xc08009021d905c0070000c014080ac172bc007000000300919c2b05c60600020210090202b05c00700020024080acb50900070000c080093d42b05c00700020024650202b0002870002018409020171dc0070002a03020025d80201770006d081a00202b05c0070000c08005021d70ac0070000c108db0240805c0070002f080090102b000287000200242b1201b0900070000c0800805c230003970000c080e502017000577
  | 7, 2, 8 => 0xc080080ac177700070000c080be0240813400700009195320202b05c0070000c08009020fe0ac007000ab080090202b1340070000c080093502b0f40070010003020014080ac0070000c080090ac1706c3470000c0800920c1776c0070000c08009020183f40070000c081da0202b05c0070000c080090202b120a770000c024080ac512bc00700128030200240805c2170000003005020171c800600174030200240405c007
  | 7, 2, 9 => 0x1000a80c080090205770000c080093d42b4580070002a030203c0080ac177001df080090202b05c00700020184080ac1708c0070000c080090ac17778007001dd080090202b05c0070019d014080ac170900070000c080095808305c0070002a03020024040601770002a03009020172bc57700020024080102b05c1270000c080090202b5d40070000c080050202b1802870000c08005020481dc0070000c0800930c17000577
  | 7, 2, 10 => 0x20150080ac17090007001000302002408060007000000a80c014080601760000c5bc090202b1206070000c080090214f0005770000c081e10202b05c007000d0080090202b280217000090202b120af09000700000030051602b1340060000c081a00102b05c00700020058090102b05c00700020024080ace00900070000c080084081708c0070000c02408060172bc0070000c080090102b7800070000c5c0050201805c007
  | 7, 2, 11 => 0xc08005020170845770000c08009020c91200070000c080190201805c00700020178050202b0900070000c080092602b05c0070002036c08078170900070000c080050ac171300070000c080090110b05c00700042024080ac170900070000c08009020181802870012803020024080002870000c0800905d510005770000c080091602b05c5970002a030200240805d8e70000c78c090202b05c00700020024080ac17788007
  | 7, 2, 12 => 0x2002435010170005770000c024540201805c0070000c080090202b05d0c700020024800ac1706c0070000c080090102b3c40070002a080090ac1706c2470000c080090212d05c0070000c080096c02b134007001b6024080ac482bc00700020414080ac170900070000c024080ac172bc34700020024650202b05c00700000080be0240405c0060000c080090207400057700020024084d42b05c0070002f080090102b05c007
  | 7, 2, 13 => 0x6d08009020b10ac0070000c080080604808c007001e70a80c080090202b70000c080080f47708c0070000c178090140806000700020024f50ac3d090007000090102b05caf0002170000c068090202b0f40070000c014080ade605c0070000c081e50240805c0070000c080080ac1751c00700104080090102b05c0070000c080080ac485640070000c080090202b7900070000c0807e0ac17000a770000c08009020171b0577
  | 7, 2, 14 => 0xc080082501708c0070000c058050202b0f4007000200201708c240005770000c024050200d0ac0070002a030200140805c77700020024082002b3f400700020024651d42b05c0070000c080090202b6280070000c0815f020171dc0070000c01408061e905c007001c5024080ac1759800700020024040ac17000c870000c080090202b1446070000c080097a02b05c0070000c080091341b0005770000c0800906017130007
  | 7, 2, 15 => 0xc08009020177bc0070000c7b8090202b05c0070002a024080ac172bc2470000c7b4090202b05c0070000c574050201805c00700020024c30ac170900070000c080090102b7b00070000c614091602b05c5970000c080090202b001eb703020014080ac170843b80000c08009021ea05c00700020024080342b0900070000c080050102b1340070000c080050200015c2870000c080093142b1340070000c0800902048000397
  | 7, 3, 0 => 0xc05809020180f40070000c068090102b05c0070000c08009020150ac007001b6024080ac177cc0070000c080050202b05c1270000c080090202b164ff7001000a820024080ac2470000c08009021f205c00700178058090207a05c0070000c080094242b05c0070000c7c4090202b05c00700020024081e8170900070000c0800805c7208c0070000c080091604d1dc0070000c080090202b05df0700009020800ac172bc007
  | 7, 3, 1 => 0xc0808d680080ac0070002f080090102b2d40070000c080050202b05c59700020024650202b4e80070000c080090202b7d02870000c61409160170005770000c08009010181340070000c02408134af00057700020024080ad4f09000700020184090202b12000700020024040ac174800070000c080090102b1680070000c080050202b3040070002a03020024083241770000c0800405c7708c0070006d080090ac1706c007
  | 7, 3, 2 => 0xc080050207d05c0070000c57c2b05c1b2bc0070000c024087e4172bc0070000c058050102b05c007001f8080090202b05c0070000c081f7024080ac0070000c025f60202b05c0070000c080097d42b05c0070000c080f00202b1340070000c0800902102120007000200242b05d510900070000c0805e024080ac0070002a03020024080acda70000c081a0020171dc0070000c08009010451dc00700174030200201708c007
  | 7, 3, 3 => 0xc024040acaf0002870000c08009020fa144007000d0080090202b1342170000c024050202b05c6c7000a30803502017000577000ab080090210205c00700020024080ac740900070000c080090202b17028700020024650202b05c6470000c080090202b05dfb70000c080580ac4d08c0070000c08005020fa05c0070000c02408060177e80070000c0805d0202b05c5c70000c024850ac172bc0070002a030200202b05d597
  | 7, 3, 4 => 0xc0800502017000577000205e4350102b05c0070000c080093bc7706c0070000c080090202b7f828700020024080ac170906c70000c080090204d6380070000c7f4090202b05c0070000c081fc0202b05c00700031030050201805c00700020024040ac170846070002a03020024040ac3d70000c080090201805c1270002a030200201805c23703020014080ac1708464800000030050201813400600020428090102b05c007
  | 7, 3, 5 => 0xc058090101805c007000200242b1341b0900070000c384090ac1706c0070006d024080ac172bc0070000c080083282b05c0070011403020024080ac177001701b4050202b05c007000200240826c170900070000c080090341806c0070000c080040ac4508c0070002a030200240805c3970000c08009020510005770000c08009020f11dc0070000c080090201805c5970002f0301a0240805c0070000c08009350171dc007
  | 7, 3, 6 => 0x20014080ac240002870002f108090102b05c0070000c0140806017000607000201fc090ac1706c0070000c0806e014080ac0070000c080050202b0010d70000c080090220105c00700020184092982b05c00700020024080adbc0900070000c6a8050201805c0070000c014080ae0005c0070000c014080ac181200070000c080097fc2b05c3670000c17805020580ac0070000c080090202b4cc0070000c1480902017000577
  | 7, 3, 7 => 0xc026040201700057700203080090102b05c0070000c080050204d1dc0070000c25c050202b05c6070000c024086b42b05c6070000c080080acf108c0070000c08009020941200070002002408120240005770000c080d40ac1708c0070000c081ff1f82b05c0070000c0815d0202b1902870000c080090102b3f40070000c080090202b134a770000c0802b3bc1b08c0070000c808090202b05c0070000c080190202b0f4007
  | 7, 3, 8 => 0xc5c0050102b05c0070002a03020024084081770000c02405020180002870000c218090202b0002870000c080090202b05c5c70000c81c090202b05c007000a3080080ac174800070000c08009020178180070000c080091dc1b0002870000c0805d0202b0002870002a03020024088142b70000c08009020000a16170000c0805f0ac1706c0070000c081390202b05c0070000c080081989b05c0070002a08061024080ac177
  | 7, 3, 9 => 0x209080090202b05c21700185024580ac170900070000c080090203d084577000090202b134af0900070000c080090207a1e40070002002408060240002870000c08009020481c80070000c08009020170d05770000c080090202b8200070000c08019020b105c0070000c080090ac3d1300070000c08009020620002870000c024040ac172bc0070000c02408034182bc0070000c08009020180010d70000c575320202b05c647
  | 7, 3, 10 => 0xc080090202b83400700020024f505c7709000700020024655002b05c0070000c830090202b05c0070000c080091ac1706c0070000c025320202b0002870000c080050219a05c5770010003020024040ac0070000c06809020171dc00700020024f50102b05c0070002a03020014080ac4870000c5bc090202b1346070000c0240882c172bc0070000c080090ae0a06c0070000c080090202b3bc0070000c0815f0202b120007
  | 7, 3, 11 => 0xc0202b05c1c5640070000c0802b06c230002870017403020024081200070000c08009020c91340070000c080190102b05c007000200240405c000845770000c080090ac9d06c007000201fc090202b8380070000c080090102b1802870000c08009010481dc00700020024085601709000700031080090102b05c0070000c0240816c2b0002870000c080680202b1440070000c080090205a1dc0070007f024080ac172bc007
  | 7, 3, 12 => 0x30050202b1802860000c080080ac4d56400700020026130ac1709000700178058050202b05c0070000c080098482b05c0070000c17c080ac172bc0070000c080090ac174400070000c080090216d05c00700020014080ac170900070002a030050202b060177001740a80c0800902028700211080090202b05c0070002a03210080090202b70000c05805020171dc0070000c0800983c2b05c0070000c6745e014080ac007
  | 7, 3, 13 => 0xc080093502b8580070000c080080ac5a08c00700020854090202b05c0070000c0240835c2b05c007000203d42b05c230900070000c08009020cf05c0070000c068080ac1708c0070000c080093d42b6f00070000c0815d0202b05c6470002a03020024080604870000c080680201805c00700076030200240805c00700020024080ac5109000700020024040ac178500070002a03020024080f47770000c024081dcaf000287
  | 7, 3, 14 => 0xc08009624830002870000c0800905c7706c0070002a030200240825017700020024040ac170021970002a08009020170905770000c0805d0202b05c0070000c08009010170845770000c08009020170016170000c08009020178605770000c85c20024080ac1770000c081791f82b05c007000202f8090102b05c00700052024080ac170900070000c080080604d08c0070000c080040ac4808c0070000c0800905d6906c007
  | 7, 3, 15 => 0xc080091982b05c3670000c0821a0201e05c007000200245f0202b05c2170000c024580ac17180367001a1058090102b05c0070000c080090204d0003970000c080092c82b05c007001a8080090202b05c2170000c080092902b3f43670000c068050201805c0070000c080f00210205c0070000c024050201805c0070000c024081ac172bc0070000c218090202b05c0070000c014081582b05c007000200240820017000577
  | 7, 4, 0 => 0xc0240816c2b05c00700053030200240805c5770002a030200240805c7270000c025320202b05c0070000c0815d1d42b05c6470000c080090202b0f41270002a030200202b0f423700020024650202b1d00070000c0202b08caf0002870000c0800919c2b00028700020014080ad1609000700178058090201805c00700000030091602b05c5960002002408060170900070000c0816a0ac172a00070000c024080ac9d2bc007
  | 7, 4, 1 => 0x104080090202b1200070000c0821a0221c05c0070000c058080601708c0070002a030200240405c7770000c08009214170005770000c080090202b05e1b700020024040ac170001270000c0802b05c1b08c0070000c080091d42b0002870000c081a01a82b05c0070000c080093502b1200070000c080090202b0f45970000c024a40ac172bc3670002a0302057c080ac1770000c0800545c080ac0070000c08009020fd1dc007
  | 7, 4, 2 => 0xc08009020b105c1270000c5bc09020171803970000c5c005020171dc0070000c01408560172bc00700020184090202b1340070000c5c08d014080ac0070000c080090100015c287001740a80c080090201770000c080090202b6480070000c08009020fa0f4007000a3080350202b24c0070000c08009020170018370000c0240805d692bc0070000c014081602b0002870000c080090207d0f400700020024080ac17090347
  | 7, 4, 3 => 0xc080050202b43c0070000c08008060170700070000c080080acfd08c0070000c0800887c2b05c6470000c080050202b24c0070002a03020024580ac4d70000c08009021021340070000c025321d42b05c0070021e080090102b05c0070000c05809020170003970000c014080ac3d0006070000c080050601706c0070000c080090202b05e1d70000c0240805c772bc0070000c080081981805c007000200240806116090007
  | 7, 4, 4 => 0xc080090ae2306c0070002a03020680080ac1770002a03020024040ac4570000c6a809020180f40070000c5a87e0ac172bc0070000c080090ae2206c0070000c080098842b05c00700145030050201805c0070000c08019020171dc0070000c080090102b05c1270002a030200102b05c23700020880090202b05c0070000c08009020771802870006d08009020170005770010003020024081dc0070000c080053d42b05c007
  | 7, 4, 5 => 0xc014080ac181340070000c080093d41805c00700100030200202b08c0070000c080090107d05c0070000c080090201824c0070000c080050202b1e400700145080090102b0002870000c080090202b8900070016f184090202b05c6070000c080090202115c7070000c0202b05c232bc0070000c57c0805caf00057700187080040ac1708c0070000c0800919c2b05c0070000c080090102b05c5970000c080090102b6b8007
  | 7, 4, 6 => 0xc014040ac170006070002a030200242b3bc1b70000c0800905c7713000700020058050102b05c0070000c024080ae262bc0070000c01408060172bc0070000c080098942b05c0070000c080091d42b05c00700020058093142b05c0070000c080080ac231802870000c080081207708c0070000c014080ac1718036700020024f50ac480900070000c384090207d05c0070000c068090202b1200070000c08009010fa05c007
  | 7, 4, 7 => 0x2002408134240005770000c38409020170005770000c058050202b1200070000c08009020fe0600070000c080098a02b05c0070000c0800901017000577000ab080090202b1680070000c674050202b0002870000c081990202b05c0070002a03020024080acf170002a03020024d40ac1770000c014081602b05c007000201fc090207d05c0070000c08009020184680070000c080090202b4580070000c89c090202b05c007
  | 7, 4, 8 => 0xc080090222905c0070000c6a8090101805c0070000c080090219a0f45770000c080680202b0f400700020194050202b05c0070000c0140806017090007000201fc09020170005770000c080091a8b10ac0070002f080050102b05c0070000c57c080ac175900070000c08009020181e40070000c080052602b05c0070000c674050206205c0070002002408474170900070000c080090202b24c3470000c0800902094134007
  | 7, 4, 9 => 0xc0800805c2308457700020024040ac240002870000c080090204d1c80070000c108090202b0002870000c080080ac238b80070000c080098b42b05c00700020058090101805c0070000c0802b05c4c08c0070000c080097542b05c3670022c080090102b05c0070000c080540202b00028700020020801982b05c0070000c8ac090202b05c0070000c080090102b0010d70000c0822a0202b05c00700020024850ac17090007
  | 7, 4, 10 => 0x6d024050202b05c007000208d4090102b05c0070000c0805f020170005770000c05809020181200070002a03020014080ac4d700020024080ae340900070000c082330202b05c00700020024080ac178c82170000c080090207a05c5c7000200240805c248c40070000c080090ac451300070000c081795582b05c0070000c0815f0202b13400700020024080ac178c00070000c080db0201e0002870000c8bc050202b05c007
  | 7, 4, 11 => 0x20670090202b05c217001a808009010170005770000c016390202b05c00700174030200240813400700020024650201805c0070000c080090202b8e00070000c080090223705c0070002f080090101805c0070000c080be0241706c00700178058090202b0f4007000208d8090202b05c00700020024350202b05c347000ab080090ac1706c0070002a030200242b06c28700145080090102b05c0070000c080090104d1dc007
  | 7, 4, 12 => 0x2a03020024080604d70000c080090209d0005770002a03020024040ac4870000c080680102b05c0070015f0202b05caf0900070002a03020024080ac5a70000c08009020171dc1270000c674050202b05c0070002a03020020171dc2370002a080093d42b05c2470023e080090102b05c0070000c080090ac178f40070002a0301a024080ac1770000c080090202b8f02870000c080080ac178ec0070000c024080ac178e8007
  | 7, 4, 13 => 0x2f080090207b0002870000c080091d42b05c6470000c080050ac3d06c0070002a03016014080ac1770000c080081982b0f40070000c08009020171dc5970000c080040ac4d08c0070000c148090204b05c0070000c05809020171c80070000c0800808c0015c2870000c8fc050202b05c0070016e0a80c014080ac17700128030200140805c0070000c080090acef5440070000c080090119a05c5770000c024080ac17534007
  | 7, 4, 14 => 0xc108090202b05c0070000c2f809020172bc0070000c538090201805c007000ab024080ac172bc0070002a030090202b2bc28700020026430ac170900070002a5d80c080090201770000c080540202b05c0070000c080080ac3d0700070000c0800930c2b0002870000c024580ac179080070000c08009290170d85770012903020024080ac1770000c024050200d06000700020024040ac179040070000c900080ac172bc007
  | 7, 4, 15 => 0xc080090aca006c007000ab080090202b9180070000c081050202b05c0070000c080090202b9140070000c080190202b1200070000c0805e014080ac007000e1024080ac170900070000c0140805c770006070000c080080ac1708c1270000c080080ac174440070000c080090207a0002870000c0805d0207a05c00700178058090102b05c0070000c080099102b05c00700020024040ac17090007000200240803418090007
  | 7, 5, 0 => 0xc0816a1f87d05c0070000c080090603d06c0070002a03016024080601770000c080093502b1340070000c868090201805c0070000c0246a0ac172bc0070000c080080ac1708c5970000c178050201805c0070000c0800944c0805c00700247080090202b05c0070002a030200242b05c1b70000c024085603d2bc0070000c5c0051a82b05c0070000c0800933c1754400700071080350202b05c0070000c080440202b05c007
  | 7, 5, 1 => 0xc080081982b05c3670000c014080342b05c0070000c080090202b05e4970000c080e50202b05c0070000c2f80a0240805c0070000c080090215205c5770000c080083e81708c0070000c080093d42b0f40070000c080090ad510002870000c080081f41708c007001b6080090102b05c0070000c08009020179200070000c08009020150600070000c080050202b4bc0070000c0815d0202b1d06470000c080be0640805c007
  | 7, 5, 2 => 0xc080090201754c0070000c080095002b05c00700020024081dc240002870002a03020024080acfd70000c080090ac481300070000c0816a1f8170005770000c0805e024080600070002017c080ac170900070000c080f00202b1680070000c080041982b05c00700020024040ad160900070000c014080ac3d2bc0070000c0d4050201805c0070000c080090206905c6c70000c218350202b05c0070000c08009020770010d7
  | 7, 5, 3 => 0x2a03170014080ac1770000c080090209b0002870000c0800930c2b05c0070000c08009020184bc0070000c025320202b1d00070000c08009020179380070000c0824d0202b05c0070000c080099302b05c00700020024350102b0002870000c080040ac170700070000c080090201792c0070000c0800805c23000577000200d4080ac170846470000c024080ac179280070000c080050202b4cc0070000c0800902048084577
  | 7, 5, 4 => 0x20058090102b0f40070000c024080603d2bc00700020024080ac9d0900070002a03020374090201770000c080090202b6d00070000c080080ac230010d70000c49c090201805c0070000c082500202b05c0070000c080090acd606c0070000c02404560172bc0070000c0824f0202b05c0070000c080082582b05c0070002a030090202b05caf70000c6a8080601708c0070000c024080aca02bc00700020024081ac17090007
  | 7, 5, 5 => 0x20026550202b05c2170000c080050202b05c5c70000c080f00ac1706c0070002a03020024081207770000c08068020171dc0070000c5bc050201805c00700052024080ac170002170000c080090202b05e5470000c080090102b24c0070025303020024080ac0070000c080099480805c007001000a80c080090202b70000c08009020171b1157000200202b08c240002870000c944090202b05c0070000c0241706caf000577
  | 7, 5, 6 => 0xc080090ac17544007000d0080090ac1706c2170002f080090102b0f40070000c0800995c2b05c0070000c014040ac172bc00700020024049582b05c0070000c080081347708c0070000c080096248353c00700020024a40ac170903670002a03020064080ac17700020024f50ac4d0900070000c024c50ac172bc0070000c0240816c9b05c0070000c068090202b1340070000c108090202b2d40070000c080082682b05c007
  | 7, 5, 7 => 0xc614091602b0002870000c080090202b1201270002a030200202b1202370000c024082882b05c0070000c080090102b1e40070017805809020171dc007000200240805c7709000700000030201f82b05ca760000003008060170700060000c0800987c2b05c3670000c058050202b1340070000c0800905d8e06c007000200240805d6909000700000030050601706c00600020024650202b0f40070000c080050202b3bc007
  | 7, 5, 8 => 0xc080090202b1205970000c080090215800028700061024080ac170006070016e03259024080ac1770000c080a41982b05c3670002f08009010b105c0070000c02404060172bc0070000c3ec091602b05c0070002a030200242b05c4c70000c014a40201805c0070000c014080ac173700070000c960050202b05c0070000c080090201805c5c70000c080086681708c57700020024350102b05c0070000c148090202b05c217
  | 7, 5, 9 => 0xc080090202b00046700031080090101805c0070000c080090ac1706ca77000ab080090202b05c5970000c080090207d1200070000c05809020181340070000c080091d42b1d00070000c0800897417970007000a3218350202b05c007000205a87e0ac17090007000a3080350202b0002870000c080080ac1796c0070000c080050206905c0070000c080080ae5a08c0070000c3c0080ac172bc0070000c08009020183bc007
  | 7, 5, 10 => 0xc014080ac4800060700020024650102b05c00700000058050102b05c00600020058050202b1200070000c0800505c7706c0070000c5a8050201805c0070000c08008198171dc0070000c08005020170016170002002408458770900070000c0800930c2b2d40070000c080097fc2b13400700178058080ac1708c007000d0024080ac172bc217000200202b05c230900070000c08009020fa1200070002f080090207b2d4007
  | 7, 5, 11 => 0x2f08009010b705c0070008f03020574080ac1770000c148090202b0002870000c184090202b05c6070000c080090ac1798400700020014080601709000700260058090202b05c0070000c080090102b05d0c70000c080050206205c0070000c0800805c7707000700020024080ac1797c0070000c080090202b05e5e70012803020024080f40070000c0811f0202b05c0070000c0240805d8e2bc0070000c218050202b05c007
  | 7, 5, 12 => 0x200202b458230900070000c014085202b05c0070000c080090202b98c0070000c6a809020181200070000c080099882b05c0070000c5bc090ac1706c6070000c080090202b55c0070000c0140816c2b05c0070002a03020024040ac4d7000090ac1706caf0900070000c4c8050202b05c007000ab08009020170005770002a030200240815c2870000c0815d0201805c6470006d080094242b05c00700016024080ac17084607
  | 7, 5, 13 => 0x20194080ac17000647001740a80c080050201770000c080093d4171dc0070000c024080ac172bca770000c080091a8170005770000c080093241706c0070000c998090202b05c0070000c08009020931dc0070000c218090201805c0070000c614091602b05c00700000058090101805c0060002005809020181200070000c994090202b05c0070000c082640202b05c0070000c498090202b05c0070000c0805d0201805c007
  | 7, 5, 14 => 0xc080050203d00057700128030200240405c0070000c0240816c1805c0070000c080190202b1340070000c0802b05c1b5640070000c014083902b05c0070000c025320201805c007000a3080350202b05c0070000c1080930c2b05c0070000c080090acda06c0070002f08009020bd05c0070000c0140805c772bc0070002f108090207b05c0070000c014080ac170006c70000c080090215805c0070000c080096c42b05c367
  | 7, 5, 15 => 0xc9a4090202b05c0070002a03020024083e81770000c08009020791dc00700020024850ac170002170000c080090ac179a00070000c080081d42b05c6470000c080056248305c0070002a03020024081f41770000c080050202b05c0070000c0801805c1b08c0070000c01408060170002170000c080054f82b05c0070000c218090202b05c34700020026670ac170900070000c0215805c232bc0070000c080090202b0d0287
  | 7, 6, 0 => 0xc9b4080ac172bc0070000c0800519c2b05c0070000c148090202b05c0070000c0800905c1b00039700020024040ac000842870002a030050202b05c6070000c080650202b05c6470000c080090219a1205770000c0826c0202b05c0070000c080099ac2b05c0070000c080680202b1200070000c080093509405c0070002a6d40c080090202b70000c080f50ac1708c0070000c9a8090202b05c0070000c080080ac9308c007
  | 7, 6, 1 => 0xc024080acda2bc0070000c080051d42b05c00700042024080102b05c0070000c080094f81805c0070000c058090202b18028700031058090202b05c0070000c080090204d0845770000c02408324172bc0070000c0800919c2b1440070000c080090ac4d1300070002a030200240805c5770000c0805e024040ac0070000c08009021021680070000c08009020a00005770002005809010171dc0070002a03020025b70202b7
  | 7, 6, 2 => 0xc08009314170005770000c026700202b05c00700178058090202b1200070002f08009010171dc0070000c204090202b05c0070000c024580ac4d0006070000c0202b05d592bc0070000c080090102b4bc0070002a031aa02408060177000200248c0202b05c0070000c080080ac7908c00700020024040ac179bc0070000c080050202b4580070000c080190207b05c0070002a03020024080ae6e700000080190102b05c006
  | 7, 6, 3 => 0x20058040ac1708c007000202f809020170900070000c080090ac179d00070000c024040ac3d2bc0070000c0201805c232bc0070000c0800919c1805c0070002a080090202b0902870000c080099cc2b05c0070000c080090202b05e7270000c026040202b05c0070000c9c4090202b05c0070000c08005010170005770000c080090202b0f45c70002a03020024080ad0d70002002465020171dc0070002f0800930c7b05c007
  | 7, 6, 4 => 0x27503020024080ac177001b6080090202b1200070000c0240805caf0003970000c684091582b05c00700071030050201805c0070002a03020024081347770000c080094081706c0070000c080090202b05c34700020058090102b1140070000c024051a82b05c0070000c024080ac174b80070000c080f00202b05c5970000c080043282b05c0070000c080190208305c00700020184090ac1706c00700020024082002b000287
  | 7, 6, 5 => 0xc08009020600e428700020024040ac170002170000c080050ac4806c0070000c082780202b05c007000090208016c2b05c00700020194080ac1708c0070000c08009020070ac0070000c080081982b1200070000c014081601805c0070002f080040ac1708c0070000c08009020184580070000c082770202b05c0070000008009010170845760000c082760ac1706c007000200246a0ac170900070000c080091d41805c007
  | 7, 6, 6 => 0xc080090102b05c5c70000c080090202b1341270002a030200202b1342370000c0815d0202b0f464703020014040ac170003b80000c0244a0201805c0070000c080090ac172400070000c9e4090202b05c0070002a030201a0080ac17700020014080ac3d0900070000c080f00201700057700145080050102b05c0070000c080092142b0002870000c080080ac480700070000c080050202b2d40070002f080090102b114007
  | 7, 6, 7 => 0xc0202b060170700070000c080090604806c0070000c080090102b3bc0070000c080090f47706c0070000c080090202b1345970000c0805d0202b0f40070000c080090203d0016170000c02408560482bc0070000c080090215c0ac00700061024080ac172bc0070000c0142b0601706c0070006d080090206905c0070000c080020202b05c007000d008009020170845770000c080090202b05e7a7001c80a80c080090202b7
  | 7, 6, 8 => 0x20024082002b05c0070000c080660ac170003670000c080090207d1340070002017c080ac170002170000c08009020182d40070002a5e016024080ac1770000c08009020620f40070002a080090202b05c2470bc20024040ac1700047800020024080aca00900070000c014080ae7d05c0070000c080090202b05e7c70027b080090202b05c2170000c02405020180f40070000c02408408172bc0070000c218090202b0f4007
  | 7, 6, 9 => 0xc014080ac4d0006070000c025320202b0f40070000c0205b0dc2b05c0070000c080090ac173b80070000c0805e024081dc0070000c014080ac482bc00700020024040ac175440070000c080090207d05ca770000c080092501706c0070000c080050202b380007000200241706c240005770000c08009020fa13400700020024080603d09000700145080090101805c0070000c08009020179f80070000c080093d42b120007
  | 7, 6, 10 => 0xc0802b0f41b08c0070000c080090207b05c12700020024040ac17a0400700020148090202b05c21700000080090102b05c12600020014040ac170900070000c108050202b05c00700178058093142b05c00700020024080ac17a000070000c080090201700029700020024044382b05c00700020024c50ac170900070000c080090ae7f06c0070000c0240816c2b0f400700128030200201708c0070000c57c080acaf000287
  | 7, 6, 11 => 0x20024080ae860900070000c0815f0ac1706c0070000c08009021f905c0070000c0800807817a1400703020014040ac170006480000c0240435c2b05c0070000c080090106905c0070000c082840202b05c0070000c0800905c7206c0070000c080080ae8308c0070000c0815d0102b05c6470000c028090d40805c0070000c080090212f1dc00700282080090202b05c0070000c674050201805c0070000c080090201729c577
  | 7, 6, 12 => 0x20024080ac17a1c0070000c02408060482bc0070000c0805d0102b05c0070000c08009010170016170000c08009020183800070000c024080f4772bc0070000c868050201805c0070000c6a809020181340070002a030200142b05c1b70000c0805f0202b05c217000c703020024080ac1770002a03020020660ac1770000c080092142b05c007001740a80c080090203d70002a080090202b4582470000c01408060170003b7
  | 7, 6, 13 => 0x30050206905c0060000c080090106205c00700174030200241706c0070000c080540201805c0070002002408a242b05c0070000c684091602b05c0070000c384090202b0002870000c024050101805c0070000c080093142ba200070000c218090102b05c0070000c014041582b05c0070002a030200202b05c1c70000c5bc09020fa05c60700020058090102b1200070000c0805e0202b08c0070000c080090208305c127
  | 7, 6, 14 => 0xc080080ac172540070000c080080ad2f08c0070000c014081f81805c0070000c08009020171654270000c0805e014080600070000c5bc09020171805770000c08009624830f40070000c080090206b05c2170000c080090ae8a06c007000201fc090202b00028700020024040ac170846470000c02408250172bc00700020024040601709000700009020172bc240005770000c108090201805c0070000c080080dc2b05c007
  | 7, 6, 15 => 0x2a030200241805c1b700016024040ac1805c00700020184090202b05c6070000c080440201805c00700020024650202b12000700000058050202b1200060000c0240416c2b05c0070000c614090ac173700070000c080090ac4da300070002f080090102b1200070002a030090215805caf7000203c0080ac170900070000c014086681805c0070028b080090202b05c0070000c025320102b05c0070000c0240816c2b05c367
  | 7, 7, 0 => 0xca38090202b05c007000200240805d8e0900070000c57c080ac172bc0070000c0805f0202b0002870000c0800530c2b05c0070002a03020024f50ac1770000001408060170900060000c0240805c722bc0070002f080050207b05c0070000c080050200d0ac00700000030050206205c0060002a03020024080ac9370000c014080ac177cc0070000c0202b0f4232bc0070000c0800919c2b0f40070000ca34050202b05c007
  | 7, 7, 1 => 0xca40050202b05c0070000c0800805d590005770000c080091d42b0f40070000c270090202b05c0070000c080090219a1345770000c01408060170006470000c080680202b1340070000c014080341805c007001740a80c080090101770000c080090ac17a3c0070000c5a0090ac17a300070000c080090102b6480070000c081a00ac1706c0070000c08009020171dc5c70002a030050202b05caf70000c08009020da000577
  | 7, 7, 2 => 0xc0800990c2b05c0070000c4c8080ac170006470000c080090206b0002870000c980090202b05c6070000c080090103d0005770000c0813c0202b05c00700000058090201812000600020a48090202b05c0070017403009020172bc0070014e080090102b05c0070000c08009020ef1dc0070000c014081602b0f4007001000a80c080050202b700020026910ac170900070000c080050207a05c0070000c0240405c772bc007
  | 7, 7, 3 => 0xc080080ac1708c5c70000c080090220b05c00700178058090202b1340070000c080090acf106c0070000c080050ac175440070000c0800930c1805c0070000c384090202b05c0070000c024580ac4d2bc007001744000c0800902000700020024040ac17a4c0070000c080090102b05c0070000c080090202b05ca170002a03020024080ac7970000c0140805c001803970000c02408060177cc0070000c080050202b53c007
  | 7, 7, 4 => 0xca54090202b05c007000a3030050201805c007001000a80c080090201870000c080092902b0d8287000200140805c770900070000c080093142b1e40070000c5bc680202b05c6070000c0102b05c232bc0070000c080050202b1d0007001280302002408120007000201fc090202b05c0070000c016940201805c0070000c108020202b05c0070002a08016024040ac17700020024080ac17090a770002a030090201805caf7
  | 7, 7, 5 => 0x2a08009194080ac177000200d4080ac170003470000c0800930c2ba5800700145080090102b0f40070002a0bc20024040ac1770000c080090201853c0070000c3ec051602b05c0070002018409020fa05c0070000c080050202b05c6c7000200d4050102b05c0070000c0815d020171dc6470000c680080ac172bc0070018b080090102b05c0070000c024040ac452bc0070000c080090210205c5970000c080080acef08c007
  | 7, 7, 6 => 0x16f024080ac170906070000c024080ac17a5c0070000c024a416c2b05c3670002018409020170005770000c0820f0ac1708c0070000c21809020171dc0070000c080050ac4d06c0070000c080081982b1340070002005809020481dc0070000c014041602b05c0070000c08009060175440070000c0805d020171dc0070000c080050209b05c0070000c0805f0202b05c0070000c080090202b5402870000c080090102b458007
  | 7, 7, 7 => 0xc674050202b0f40070000c080090202b8280070000c080090113f05c0070000c024080acf12bc0070000c024d40ac172bc0070002a03020794090201770000c080090ad6306c0070000c080aa0201e05c0070000c080080ac4d070007001a8080090102b05c0070000c08009020990ac0070000c08009020181d00070000c0242b3bc1b2bc0070000c014080ac17a640070000c080a90240805c00700020024080ac17a61937
  | 7, 7, 8 => 0x20024080acda0900070000c0829b024080ac1770000c1b4050202b05c0070000c0816a1f82b0002870000c08005020480005770000c014080ac1756400700020024080ae9a0900070000c0240816c171dc0070000c5a0050ac1706c0070000c02532020171dc00700020024040ac170845770000c080090201805c6c700020024350101805c0070000c080081a41708c0070000c014081a82b05c007000200240832417090007
  | 7, 7, 9 => 0x29e080090202b05c0070000c014080601708c0070000c080090604d06c0070000c218080ac1708c007000200202b05d590900070000c080090ac5a06c00700020058080ac4808c0070000c080750ac170006470000c080171dc1b08c0070000c080090202ba740070000c0800805c230016170000c568090201805c0070000c024085604d2bc0070000c080090229c05c0070000c080350202b05c3470000c068090ac1706c007
  | 7, 7, 10 => 0x20024040ac3d0900070000c080092902b05c3670000c108090202b0f4007000200201805c230900070000c080093d42b1340070000c08009020180004670000c080090102b2d40070000c080081881708c0070000c3c0081602b05c0070029f030050201805c0070000c080050202b55c0070000c080540202b0f40070002005809020170845770000c0800927c2b05c0070000c080090208b0ac00700020058090ac17130007
  | 7, 7, 11 => 0xc080050215805c0070002a030200242b0f41b7000200240805c240003970000c0242b06caf0002870002f080090ac171300070000c0205b0ac1708c0070000c08009022a005c0070000c058080ac170700070000c4c8080ac1708c0070000c614051602b05c007001280a80c080090201770000c014080ac4d2bc0070000c08005020180002870000c02405020170003970000c080db0201e0f40070000c058050ac1706c007
  | 7, 7, 12 => 0xc080090102b3800070000c020171dc232bc0070000c0800919c171dc0070000c058090601706c0070002a030207dc090202b700020a84090102b05c007000093d42b05caf0900070000c080090202b05c1070002a03020178090202b70000c080090202b1205c7001740a80c0800805c2370000c10809020b105c0070000c5c005020b10ac00700020184680202b05c0070000c674050102b05c0070000c080094f8171dc007
  | 7, 7, 13 => 0x201fc090202b3800070000c0813e0ac1708c0070000c080090202b05ea570000c0816a1f82b05c0070000c080540102b05c0070000c08009022a405c0070000c080080f4230005770000c080050202b14400700020058090102b1340070000c384090202b3800070000c36c050201805c0070000c614091601805c0070000c024080604d2bc0070000c080080ac17a8ea270000c024040ac482bc0070000c024080ac5a2bc007
  | 7, 7, 14 => 0xa3080350201805c0070002a030200140805c5770000c0805e014040ac0070000c08009021161dc0070002f080090207b0f40070000c080090acfd06c007030050202b060170003b80000c0818920c1708c0070000c082a60202b05c0070000c080db0101e05c0070000c080080ac1708c0070000c0815f020170005770000c080091d4171dc0070002a03020024080ad2f70000c148050202b05c0070000c108090102b05c007
  | 7, 7, 15 => 0x20014080ac480900070000c080050201805c0070000c080090207a0f400700020024082009b05c0070000c082a90202b05c0070000c080670ac1708c0070000c0240805cafaa000700145080090102b2740070000c3ec050201805c00700020024650202b1340070002a030090202b0f4af70002f080090102b134007002a7080090202b05c0070002002408408170900070000c01408160171dc0070000c0800930c2b0f4007
  | 7, 8, 0 => 0xc080092142bab40070000cab0200240805c5770000c080750ac1708c0070000c5c0080ac170700070000c148090201805c007000a3080350202b05c3470000c080091604d000577002ab03020aa8080ac1770000c0815d0202b1206470000c0242b05c1b2bc0070000c5c0050ac1706c0070000c080220202b05c0070000c08009020181440070000c014080101805c00700000148090202b05c2160000c014080ac6905c007
  | 7, 8, 1 => 0xc218090202b1200070000c014080ac6205c0070000c080050202b05c3470000c0800405c230005770000c080090ac1b1802870000c080090ac1b0008770000c080091207706c0070000c014080ac170015070000c0805d0202b1200070000c080090202b8880070000c08009020480016170000c080090ac3d54400700020024080ac17abc007002ae080090202b05c00700100030200242b06c0070000c080080ad1608c007
  | 7, 8, 2 => 0xab080090202b000287000710804a0202b05c0070000c081a00201700057700020024080f4770900070000c08009010450005770000c080090100d0ac0070014508009010171dc0070000c08009020621200070000c024080acfd2bc00700000030540201805c0060000c08009020b51dc0070000c080190ac1706c0070000c080090202b88c007000050202b0601709000700031058090201805c0070000c0240502018120007
  | 7, 8, 3 => 0x2002465020c905c00700020024080ac24002b270000c025320202b12000700020014040ac170002170000c08009ac42b05c0070002a030090102b05caf700020024350102b0f40070000c080097542b05c477000000305e014080600060000c014080ac170e80070000c080091a86905c0070000c0800805c23ac00070000c080be024080002870002002408060480900070000c068090201e05c0070002f080090107b05c007
  | 7, 8, 4 => 0xc080099480405c0070000c080090209b0f4007001000a80c080090102b70002f080090108305c00700020026b40202b05c00700020acc090202b05c0070002a03020024080acef700016024080ac181200070002002408250170900070000c080090107a05c00700128030200240813400700000184090202b05c6060006d080090202b05c6c70000c080092cc080ac0070000c0800999c2b05c0070000c0240816c2b120007
  | 7, 8, 5 => 0xc08009020f100057700020026b60102b05c0070000c080080acb508c0070000c080090102b53c0070000c02405020171c80070000c0800905c1b0845770000c08009350170005770000c082b50202b05c0070000c080090201805c3470000c080093bc1b0005770000c080093142b05c5c70000c614050201805c00700000030050200d0ac0060000c67405020171dc0070000c0802b1201b08c0070000c0144a0201805c007
  | 7, 8, 6 => 0xc71020024080ac0070000c02408060170e80070027b080350202b05c007000200240805c720900070000c024080acaf1802870000c08009020070600070000c02408120772bc0070000c0807e0ac17ae00070000c08009020e01dc0070000c016b70202b05c007000200202b0f42309000700100030090202b2bc007001740a80c080090204870000c57c050202b05c00700145080040ac1708c0070000c0240816c4105c007
  | 7, 8, 7 => 0xc10809020171dc00700020014082002b05c0070000c080090102b1d00070000c2b409020170005770000c080090202bae40070000c08054020171dc0070000c080050202b1f00070002a080050202b05c2470000c064080ac172bc00700020024040601700021700073080090202b05c0070002057c080ac1709000700145080090102b1140070002f03020024080340070000c080093342b05c0070000c080090202b05c4f7
  | 7, 8, 8 => 0xc0816a1f82b3800070000c024051602b1340070000c080c40240805c0070017408009020170900070000c082400202b05c0070000c080090102b05c6c70000c082bd0202b05c6470000c08009624831200070000c0245b0ac1700036700020024080aebc0900070000c0805e014081dc00700020024080aebb0900070000c082ba0202b05c0070002a03020024081a4177000200240405c77090007000760a80c08009020177
  | 7, 8, 9 => 0xc024080ac17b040070002a03009014080601770000c080080ace008c0070000c080be0240805c0070002a03086024080ac1770000c080090202b1685970000c1a0080ac170006070002a08016024080ac487000ab080090202b05c0070000c080050204d0005770002a03020024171dc1b700020b00090202b05c0070002a03020174080ac1770000c080090202bafc0070002a030200240805d61700020026be0202b05c007
  | 7, 8, 10 => 0x30050202b05c6c600020024082001805c0070000c080052142b05c00700020024082002bb0c00700000080650202b05c6460002a080090201805c2470000c0240805caf0845770002a03020024081881770000c0242b05c4c2bc0070000c0800906c0015c2870000c614091602b0f4007000200240895817b0800700020024580ac4d0900070000c0202b120232bc0070000c080090109b05c0070000c0800919c2b120007
  | 7, 8, 11 => 0xc080090209424c0070000c025320208a05c007000a3080350202b0f40070002a030090205b0ac1770000c080050102b0002870000c730200240805c0070000c25c050201805c0070000c08009020173205770000c080091d42b1200070000c080093142b0002870002a030094c8080ac1770000c080380202b05c0070000c0805d3142b05c007000200102b05c230900070000c108080ac1708c0070000c08009021580f4007
  | 7, 8, 12 => 0xc330090201805c0070000c57c08560172bc007000200244a0102b05c007000200d4040ac17000647002c4080090ac175440070000c080090ac1706c1270000c08009010480005770002a030200ac1706c2370000c3a41a024080ac0070000c080090205a00057700020024f505c240005770000c014081602b1200070000c148092142b05c00700020680080ac170900070000c068090201700057700020024040ac45090007
  | 7, 8, 13 => 0xc080091f41706c007000200d4040ac1e05c00700020024f5b18170900070000c148090202b0f40070006f03020024080ac1770000c080090202b1345c7000200242b3bc1b0900070000c080090102bb140070002a03009020171dcaf70000c080092141805c0070000c05805020170005770000c080091582b1140070006d080050202b05c0070000c080090ac1706c5970000c0800930c171dc0070000c080092982b05c007
  | 7, 8, 14 => 0xc080090102bb280070002a030200253e0ac177000200240805e9809057700016024080ac170005c70000c082c90202b05c0070000c080090202bb20007001000a80c080090207770000c080090202b05ec770000c080092902b0d892700020024080acf10900070000c080093e81706c0070002a03020024080f45770000c024040ac4d2bc0070000c08009010180002870000c024082bc0015c28700020024d40ac17090007
  | 7, 8, 15 => 0xc080090202b05ed170000c014580ac170003670000c080080342b08c0070000c082d00202b05c0070000c080092242b05c0070000c080090214f1dc0070000c080090115805c0070000c082cf0ac17b380070000c080090202b05ecd70002a030200258920c1770002a03020024080ac1770000c0142b05c1b00060700020024080acf80900070000c08009b302b05c0070000c080f00202b000287002cb080090202b05c007
  | 7, 9, 0 => 0xc016d40201805c0070000c08009b4c2b05c0070000c024080ac172bc1270002a030080ac1708caf70002a03020024670ac1770000003005020180002860006d080090201805c0070000c0800905c775440070000cb48090202b05c007000d0080090202b0842870000c080c30ac1708c007000a3080350102b05c0070000c0202b05c1c00060700145080090102b1200070000c0800905c1b0005770002f080081ec1708c007
  | 7, 9, 1 => 0x3016014080ac170003b800020014080ac4d0900070000c384050202b05c0070000c024080ac172bc597001000a80c080080ac2370000c6a8090601706c0070000c080092909b05c3670000c080050102b05c0070000c080093182b05c0070000c0800902017002d670000c080050200d0600070000c080081e81708c0070000c08009020741dc0070000c080093142b05c0070000c080090218e000287002d5080090202b05c007
  | 7, 9, 2 => 0xc0815d0202b1346470000c080090202ba180070000c080090202b05cd570000c08009020171dc6c70002002435010171dc0070000c08009020fd0005770002a03020024750ac1770000c674050202b1200070000c080090202b0f43470000c058090202b05c5c70000c0808d024080ac6c70000c080090ac1b0010d70000c750090202b05c6070000c080090102b1440070000c57c08060172bc0070000c080097600805c007
  | 7, 9, 3 => 0xc080080ac17b680070002a030200240405c5770000c08009022d905c0070000c024083e8172bc0070000cb60050202b05c0070000cb5c090202b05c0070002a03005020580ac177000201fc050202b05c0070000c024081f4172bc0070000c080190202b05c1270000c148090102b05c0070000c080080ad4f08c0070000c08184020170005770002a03020024080ad167000200242b06c240002870000c080090202b05c557
  | 7, 9, 4 => 0x1a024080ac17090007000b00316f024080ac1770000c080080ac7408c0070000c5c00502017000577000201fc091f82b05c0070000c02405020181340070000c080090202b3580070000c218090202b13400700020024040ac3d0002170000c080091347706c00700020108090102b05c0070000c0805d0202b1340070000c080090202bb6c0070000c080cb024080ac0070000c080090204d0016170000c0802b05d5108c007
  | 7, 9, 5 => 0xc08005020770002870000c080db0201e12000700020024080604d0900070000c384090201805c00700020024040ac480900070000c108090202b1200070000c080090202b05edd700020024080ac5a0900070000c080970202b05c3b700020020171dc230900070000c08009020621340070000c08009022dc0005770000c080090101805c0070000c0240805caf0005770000c080540202b1200070000c080090202b29c287
  | 7, 9, 6 => 0xc1485f0202b05c00700020024350102b1140070000cb60090201805c00700016014080ac170900070000c080090206015c2870000c0240816c2b134007000201fc090201805c0070000c014080ac17b7c00700020058090202b1e40070000c080090202b05ede70000c025320202b1340070010003020024080005770000c080093502b24c0070000c080080ac1708c6c7000200d4040ac1708c0070000c080f00202b05c007
  | 7, 9, 7 => 0xc080090102b05c3470002a03020024080acb570000c0802b1341b08c0070000c082550202b05c64700000030050201805c0060002a03020024082441770000c08005022e005c0070000c08019020170005770000c08043024080ac0070000c024080acaf0010d70000c0800826c1708c007000d0080090202b05c2170000c080096681706c57700071058090202b05c0070002a030200242b1201b70000c080680ac1706c007
  | 7, 9, 8 => 0xc080090ae235440070000c080050202b2740070000c178050202b0600070000c5bc090202b18028700020024082002b0f40070000c0815d020c905c6470000c080090202b17106700000030201982b05c366000000805f0202b05c2160002a080090202b0f42470000cb84050202b05c0070002a51420024040ac1770000c0800902017638007000090202b2bc240002870000c080050206b05c00700016024040ac17000607
  | 7, 9, 9 => 0x20024353502b05c0070000c08009020c90002870000c0800527c2b05c007000200242b05c1b0900070000c080050208b0ac0070000c08005022e305c0070000c08009020170843970000c082e20202b05c0070000c61409160171dc0070000c148090206b05c0070000c02408134772bc0070000c08009a442b05c0070000c0805f0201805c0070000c0585d0202b05c007000310302002408034007001740a80c080090204d7
  | 7, 9, 10 => 0xa308035020171dc0070000c0240819c2b05c6070002f080090207b1200070000c080080ac17b940070000c080db0640805c0070000c080970202b05c6470000c080052902b05c3670000c0800905c4c0005770002a0319d014080ac1770000c080090ac17b90367080090d4040ac170004780000c080090209906000700016024080601709000700020024084702b05c0070000c080081202300057700178058090ac1706c007
  | 7, 9, 11 => 0xc02408668172bc5770000c08009020182740070002a030090202b120af70000c1a0080ac172bc0070000c02532020c905c007000205f8350202b05c0070002a03020024080ace070000c080092142b0f40070000c080090202b05ca770000c08005020175a40070000c082e70202b05c00700020024080ac17b980070000c0800930c2b1200070000c080080ad59000287001e703020024080ac0070000c0800962483134007
  | 7, 9, 12 => 0xc08009bac2b05c0070000c08009020511dc0070000c080090202b05eea70002a03020150080ac17700162080350202b05c0070000c614580ac1708c0070000c080090207a1200070000c0202b134232bc0070000c0800919c2b1340070000c08008060230002870000c08005020171dc0070000c01408060170003670000c080090202bba40070000c0800902017ba000700020024080acfd09000700053080090102b05c007
  | 7, 9, 13 => 0xc080090202bbb40070000c08009020000e42870000c08009020182940070000c14809020171dc0070000c080092901805c3670002a03020178050202b70000c080085601708c00700020024800102b05c0070002a0302036c080781770002a03020026440ac1770000c080090202bbb00070000c080660ac1706c0070000c234050201805c007000200242b4581b0900070002a080090102b05c2470002a03042024080ac177
  | 7, 9, 14 => 0xc082f00202b05c007001740302002408bbc1770000c080090104d0005770000c024050202b18028700020024f50ac17bb80070000c5bc090202b05c6070000c014081602b1340070000c080090ac4854400700209058090202b05c0070000c0800a0240805c007000090202b05caf09000700145080090ac1713000700170014080ac170900070000c0802b05c1b0700070000c080091d42b1340070000c080094942b05c007
  | 7, 9, 15 => 0x202f8090200405c0070000c148080ac1708c0070000c080090201805c1070000c080090202ba6800700020024350102b12000700020064080ac170900070000c5bc0919c2b05c6070000c57c080ac3d2bc0070000c080080ac5108c0070000c0255805c1b2bc00700020024080ac241802870002002408120770900070000c0826d0202b05c0070000c080081982b3f400700100080090202b09000700020024081ec17a4c007
  | 7, 10, 0 => 0xc08009020171dc3470000c0142b05c1b2bc007000202f8090d40405c00700020024040ac000847070000c020660ac172bc007000090202b458af0900070000c080090209b1200070000c080080ac175640070000c080090ac17bd00070000c08009bcc2b05c0070000c08009020170485770000c024080ac17bc80070002a030200201708c57700020184090202b0002870000c080080ac17bc40070000c080090ac9306c007
  | 7, 10, 1 => 0xc014080ac176bc0070000c0202b05c1c2bc0070002a03020024c30ac1770000c080080601708c0070000c082bd1f82b05c0070000c0800916c2b05c3670000c08009020171645770000c080090202bbd400700020024080ac172b00070002a0bc20024081ec177000ab080091602b05c0070000c0805e680080ac0070002a03020024080342b70000c08009021020002870000c0816a1f81805c0070000c080090202b0d0bb7
  | 7, 10, 2 => 0xc01408be81805c0070000c080090202bbe4007000200240405c770002170002a03020024081e8177000200240805c240845770000c024080ac17be00070000c080091a82b05c6c70000c082f70202b05c0070006d080090102b05c007000200242b05c4c0900070000c080091d4c905c0070000c384090202b0f400700145080090102b134007000200202b120230900070000c148220202b05c007000200d4080ac17bd8007
  | 7, 10, 3 => 0x1b4050202b05c00600020024a42002b05c3670000c674050202b1340070000c080080ac1708c3470000c0241805c1b2bc0070002a03020024080ad4f70000c57c040ac172bc0070000c630050202b05c0070000c080db0240805c1270000c0140805c0018057700178024080ac170e80070000c024080ac1740c0070000c0805f2142b05c007000201fc090202b0f40070000c080090ac7906c0070000c024080ac17bec607
  | 7, 10, 4 => 0xc080090202b380a77000200102b05c230002170000c614091602b1200070002a03020024080ac7470000c080090f02b05c0070000c0805f0202b0f40070000c080092146b05c00700020024040ac175980070000c024f50ac172bc0070000c014080ac180002870002a030200242b05d5170000c080090ac17bf000700000080350202b05c3460000c080b3014080ac0070000c080093147a05c0070000c024080ac932bc007
  | 7, 10, 5 => 0xc08009020940002870000c108090202b13400700020024080900015c2870000c080080ac17bf80070002a080090d4040ac1770000c0800902158120007001852ac091602b05c0070000c080090ac1bbf400700020024040ac4500021700020184090202b05c0070000c080090100d06000700020024650ac1706c0070000c080540202b1340070002002408200171dc0070000c080090200015d0d70002a08009020171dc247
  | 7, 10, 6 => 0xc082760202b05c007000201840919c2b05c0070002a030200240826c177000201fc090102b05c0070000c027010202b05c0070000c024080ac792bc007000a3080350202b1200070000c080090206b0f40070030003020024080ac1770000c024080ac17bfc0070000c080050202b05c4f70000c080db0201e1340070000c218090209405c0070000c080fb1f82b05c00700020024040ac4d0900070000c384090102b05c007
  | 7, 10, 7 => 0xc08068020fa05c0070000c080c40140805c00700016024040ac172bc0070000c014081401805c00700000030050200d060006000a3080be0d40805c0070000c080091582b13400700000030201d42b05c646000200240405c77a040070000c080090202b05f0270000c384081f82b05c0070002a030200242b1341b70007f384090202b05c00700020058090202b05c5c70000c080090201717112700020184090202b4c4007
  | 7, 10, 8 => 0x20024080ac24c140070000c080092902b0f436700187080080ac17c10007000ab080050202b05c0070002a03020014080ac2870000c081490202b05c0070000c08009214171dc00700020020800ac1708c0070000c0815f0202b00028703009014040ac1700060800020024080ac170901270002a080080ac1708c2470000c080080ac172e80070000c024085601805c0070000c0800902017c0c0070000c0800902072000287
  | 7, 10, 9 => 0x17403020024080002870000c84020024080ac0070000c024081602b1802870002f024040ac172bc0070002a03020024081205770000c08068020170005770000c080090202b0004e700020024080ac170905970000c08009010770002870000c404090202b05c0070000c08009c1c2b05c0070000c0805f0102b05c00700178030050201805c0070000c148090202b1200070000c083060202b05c0070000c080be0140805c007
  | 7, 10, 10 => 0x2f080090207b1340070006d0808d024080ac0070000c080090202b048eb700128030200241706c00700020024400202b05c0070000c0585e014080ac00700020024083e8170900070000c080051a82b05c0070000c080080ac17c200070000c014080ac17000ea70000c025b00ac4d2bc00700020024081f4170900070000c08008134230005770000c108090207b05c00700009194080ac172bc00700000108090102b05c006
  | 7, 10, 11 => 0xc080090102b274007000200144a0102b05c0070000c08009c2c2b05c0070002a030090202b134af70000c108090208305c0070002f080190102b05c0070000c0830a0202b05c007000ab080090201805c0070002a03020024080602870000c080090202b002b270000c080850ac1708c0070000c0800930c2b134007000050202b05c240006070000c080090230905c0070006d08009020171dc0070000c080090106b05c007
  | 7, 10, 12 => 0xc080090202b9fc0070000c080090230e0005770002a03020024085601770000c57c0805c772bc00700020024084e02b05c0070030d03020024080ac1770000c080090ac17c30007000ec03020024080ac1770000c080090207a1340070000c080040ac23000287000200243502017084577001780580902017000577000200240805c240005770000c081a00206905c00700020024350ac171300070002a03185024580ac177
  | 7, 10, 13 => 0x2002408b181709000700020024087542b05c21700020024080ac240010d700020024040ad5205c0070000c0803e0240805c00700020024080ac173d8007001aa02408060170900070002a28c200d4080ac1770000c080091a81805c00700020024040ac170e80070000c0800905c1bc3c00700016024080ac480006070000c0805e0242b06c0070000c080090202b1203470000c080080ac1c3040070000c0816a1f82b0f4007
  | 7, 10, 14 => 0x2002408458240005770002a03020024080ac5170000c0240805def2bc0070000c08005020180f40070012803009020172bc0070000c08009c402b05c0070000c080090ad2f06c00700020024040ac480002170002a03020014080ac1770000c0805f0206b05c0070000c080050202b2800070000c08009010175a40070000c080090ac4d5440070000c0815f0202b05c0070000c080090202b3000070006d080080ac1708c007
  | 7, 10, 15 => 0x16014080ac1700021700174030200240805c0070000c0242b0f41b2bc0070002a03052024080ac1770000c218093502b05c0070000cc4420024080ac1770000c080090202baf00070000c148090202b2800070000c080093502b0002870002002408134770900070000c38409020171dc0070000c080090202baec0070000c08009278170005770000c0800505c1b0005770000c08009010171dc0070000c0800819817000577
  | 7, 11, 0 => 0x1c5014080ac170900070000c5c05e014080ac0070000c080090111b05c0070000c080090202bc600070000c08009c5c2b1340070000cc58050202b05c0070002a03020024080af1570000c080090ac17c531370000c015890201805c007000201fc09020171dc0070000c080053142b05c0070000c058090207a05c00700020c48080ac1790400700020024350102b134007000202a8090102b05c0070000c0800805c1c000577
  | 7, 11, 1 => 0xc080040ac1708c0070000c080080341808c0070002002408668170905770000c5a8e11f82b05c0070002a080090202b1202470000c0831b0202b05c007000201a0080ac1709000700020024080ac17c680070000c614f01602b05c0070002a03020024080601770000c025f50ac172bc0070000c08009c642b05c0070000c080090202b05c4970000c178090202b2bc0070000c08009020182800070000c080090209b134007
  | 7, 11, 2 => 0x16024080ac17c80007000000300a0240805c0060000c024080ad2f2bc0070000c080093d4170005770000c08009c7c2b05c007000160240806017000217000205a87f1f82b05c0070000c080090202bc780070000c080cb014080ac0070000c08009020930005770000c08009c742b05c0070000c014080ac17c700070000c0805f020171dc007000200202b134230900070000c384080ac1708c00700020024082002b120007
  | 7, 11, 3 => 0xc024081602b05c5970000c080050202b3380070000c024670ac170006070000c024080ac177f9ce7001c502408060170900070000c08009020c91d00070000c080090ac1706c5c70002f080aa0240805c0070000c080050101805c0070000c080093181805c0070000c0140805caf0005770000c024080adfe2bc2870018bab020024080ac177000cc080090102b05c0070000c080093141805c007000201fc080ac1708c007
  | 7, 11, 4 => 0xc08043014080ac0070000c080090207900057700020024f50ac240002870000c02408804172bc0070000c080093502b05c007000d0080050202b05c2170000c080080ac17c880070000c068090202b00028700071058050202b05c0070002a030209e0080ac1770000c080090209d1dc0070000c080093d6c605c0070000c080092142b1200070000c080090acef06c0070002f080090102b05c1270000c080090202b05f217
  | 7, 11, 5 => 0xc08005020176380070000c614091602b1340070000c0800902017a6057700020024800ac170003670000c5c127024080ac0070000c080081dc230002870000c08259024080ac2870002a080090102b05c217
  | 8, 0, 0 => 0x3020014080ac4d001c0028c20024080ac170900080000c080090202b05c0056e00003020178090202b05c0080000c080090202b05dfa0020000316f080090202b0002880002f03020024080ac3d00200003020574090201805c0080000c08009022560ac17002000030090202b9f4172bc0080000c08009010b10ac1700200003020027230202b05c0080000c080090202b05e98002000080090202b078170900080000c08016024080ac3d002000030200202b05c1b08c008
  | 8, 0, 1 => 0x3020020171dc23001c000a80c080090202b13400800000080093d42b05c24001c0003020024a40202b000288000000301a024080ac17001c00031aa080050202b05c0080000c08016024040ac170020000bc0c08009020b105c0080000c08009020670ac1700200003020024040acb705c0080000c080090d4080ac170020000302036c09020170005780000c08009b502b05c1b0020000000c080090ac1b0002870000c080096240820c1700200003020024084f82b05c008
  | 8, 0, 2 => 0xc08009023260ac17002000030092900816c2b05c008001701b420024080ac1700200003020024082f42b05c0080000c080090202b05f040020000302002408010170005780000c08009194080ac170020000000c058050202b05c0070002f03020024040ac170020000332508009020170005780000c080090232405c0015e00003020024081d42b05c0080003103020024080601700200003020014080ac170006080000003020024080604d001c000000c080090102b120007
  | 8, 0, 3 => 0xc024080ac172bdf30020003400c080090202b1200080000c08009014080ac000a2000a7c20024080ac170900080000c6a820024080601700200003020024080ae0005c0080000c026d40202b05caf0020000316f080090202b05c0080000c080090202b060480020000002a03020024080ac3d700000030090202b2bc000a1c0003020024080ac3d1dc0080000c08009023280ac17002000030205a8090202b00028800020024080ac1708c2400200003020027270202b05c008
  | 8, 0, 4 => 0xc5c020024040ac1700200003020024a40202b05c0080014508009020040ac1700200003020024082c4171dc0080000c080090202bca81700200003020024080acef05c0080000c080090202b1201b0020000000c058090201805c0070000c08009754040ac1700200028c0c080090202b24c0080000c08329024080ac170020000000c080090ac1706c0070000c5bc20024670ac17002000080090202b05c240005780000c61420024080ac17166000030200240806017000608
  | 8, 0, 5 => 0xc080090202b000210a20000000c024080ac172bc0070000c080090ac1706c000da0000332d080090202b05c0080000c0816a024080ac170020000000c5c0050202b05c0070000c080082c42b05c23002000030200272c0202b05c0080017403020024080ac1700200028c20024350202b05c0080000c080090202b05efb0020000002a03020024040ac1770000c080090102b05c77002000080db024080ac170900080032b03020024080ac17002000031850800902017000578
  | 8, 0, 6 => 0x2f030200240805c7700200003020024080ac179bc0080000003020064080ac17001c0008009020040ac170900080000003020024080ac600a1c000000c08009020481dc0070002a3400c080090202b05e0005e020058090202b05c0080000c080090202b05f2e0020003400c080090202b2800080002a03020024080ac1805e0000010003020024080ac0070000c0808d0242b05c1b0020000302005809020171dc0080000c08009014080ac1700200003020574090202b0f4008
  | 8, 0, 7 => 0xc08009640080ac1700200003020024080ac177f80080002f030200202b05c2300200003020024086682b4bc0080000c234090202b05caf0020000000c08009020170845770000c0815d024040ac170020000000c080090ac1713000700000030200202b12023001c00030090202b05caf0003680000c080090202b05c0017200003020058080ac1708c0080000c08009020560ac170020000a80c080090202b05c1b80000c080090102b7a41700200003020024080ac17001f48
  | 8, 0, 8 => 0xc08009cc4080ac1700200003020024080ac3d0006080000c5c0200240805c7700200003020b3c090202b05c0080000c080090215805caf002000031700808d024080ac0080000c08009020c30ac17002000031aa080090202b0f40080000c08330024080ac1700200003020024081602b0002880014503020014080ac1700200003020024080ac170019f800185080090202b05c2400200003020024080ac170002180000c025b00202b05caf00200003020024080ac17cbc008
  | 8, 0, 9 => 0xc080080ac171dc2300200003020024084382b05c0080000c0816a024080ace000200003020024080ad1605c0080000c5c0200202b05c2300200003020026aa0202b05c0080000c080090202b05d510020005140c080090201805c0080000c08009b500805c0015e0000000c080090102b134007002c4030200242b05c1b0020000000c080090200015c2870000c080050202b05caf00200003020574080ac170006480000c080090202b05eb80020000002a030200240805c777
  | 8, 0, 10 => 0xc08009021e905c770020000000c080090202b05c5970000c080090102b05c001820000302002408060172bc0080002002435020040ac1700200003020024080ac17180368000d003020024080ac4d00200003020024087a4175a40080007103020024080ac17002000031aa080090102b05c0080000c080090202b0604d00200003020024080ac17a040080000003020024080ac17049c006e40c080090202b05c008000000a80c080080ac1708dc0003020014080ac17090008
  | 8, 0, 11 => 0x30050202b05c00181c0003020024080ac170846480000c080090201805c2400200003020014080ac8305c00800178030200242b05c1b0020005d02a030200240805c0080000003020024083e817001c000319d080090206205c0080000c080090202b05ea30020000000c080090207d05c0070000c080090202b1341b00200003020058090202b1200080000c67420024080ac000a20000302002408c5c2b05c0080000c08009020580ac1700200003020014080ac7b05c008
  | 8, 0, 12 => 0xc0815d0202b05c230020000302002408ccc2b05c0080000c080098e4080ac170020000000c080090202b0010d700000031aa0240806017001c000a80c08009020b10ac1780000c080090219a0ac000a200003020024081f82b0002880000c058090202b060170020000322f080090202b05c0080000c080080ade905c2300200003020024080af3205c0080002a032ac080090202b05e0000bc0c080090202b12000800000030200240805c0015dc000302057409020171dc008
  | 8, 0, 13 => 0xc08009020170003615e0005b82a03020024080ac1780000c080090202b05e9300200003336080090202b05c0080000c67420024080ac170020000000c080090204d1dc0070000c08009023350ac170020008240c080090202b05c00800178030090202b05caf00200003020024080ac001902880000c53820024080ac170020000302002408cd02b05c0080000c57c090202b05caf00200003185024081602b05c00800020026d40202b05c2400200000020024080ac24000287
  | 8, 0, 14 => 0xc080096242b05c1b002000030200d4050202b05c0080018b03020024080ac170020000000c080090219a05c5770000c080092900826c170020000002a03020024080ac48700000030201a0080ac17001c00031aa08009020171dc0080000c080090202b1207700200003020024080ac1e0002880000c0808d0240805c0015e0000a80c08016024080ac1780000c0821a024080ac1700200003020178050202b05c0080000c8fc20024080ac1700200003020024080ac170003b8
  | 8, 0, 15 => 0xc080090202b05c0019200003020024080342b05c0080000c6a8200202b05c23002000030200245f0202b05c008000005e016024080ac17001c006a00c080090202b05c00800000080090202b05c24001c0003170080091a82b05c008000a303086024080ac1700200028c0c080090202b0002880000c080090219a0ac170020005140c080090202b0f40080002a0bc0c080090202b05e00003020024081f82b05c0080000c08009020171dc001820000000c080080ac4d08c007
  | 8, 1, 0 => 0x30200142b05c1b001c000a80c5c020024080ac1780000c080090202b0f4240020000000c080081982b05c0070014503020024040ac1700200000020024080ad160900070000c025890202b05caf0020004002a03020024080ac1780000c5bc20024080ac510020000a80c08259024080ac1780000c5bc20014080ac17002000030200202b05c230006080000c080090202b0f4af00200003020024080ac170845780000c080090d408060170020000302049c090202b05c008
  | 8, 1, 1 => 0xc080090202b05e4200200003020014a40202b05c00800020234090202b05c2400200003020024080ac0015c2880000c080090202b05ee40020000316f080090201805c008000a303020024080ac1700200003020024080ac7b0f400800020024080ac17090000da0000a80c080090202b05c77800020024080102b05c000860000000c080080ac170700070002a03020024086e02b05e00003020026940202b05c0080000c0815d024080ac4800200003020024080ac23000288
  | 8, 1, 2 => 0xc080090102b05c240020000000c014080ac172bc0070000c0816a014080ac1700200003020ce4090202b05c0080000c080090202b05c008f200003020024080af3805c0080000003020024f50ac17001c0003020058090202b1340080000c080090202b05f37002000080090202b05c245980080000c082a1024080ac170020000000c080090601706c0070000c080090202b20c3d0020000a80c080090ac1706c00800000030090215805caf001c0003020024040ac172bc008
  | 8, 1, 3 => 0x2a030090202b05caf002000031aa080090202b12000800178030200240805c0015e000a7c0c080094f82b05c0080000c080090218d0ac1700200003020024080ac1708c0080014503020024080ac9d00200003020024040ac7b05c0080000c0816a0247e0ac170020000bc0c080090202b1340080000c080090202b05ece0020000a80c080090202b7a41780000c08009290080601700200003020024080ac173700080000c96020024080ac170020000302036c090202b000288
  | 8, 1, 4 => 0x33a03020024080ac17002000030200240805c776380080000c08009021560ac170020004002a03020024080ac0080000c08009020040ac000a200003020af4090202b05c0080000c08009014080601700200003020218090202b05c0080000c080090202b1200018200000020058090102b05c0070000c080090102b20c170020000000c02408060172bc0070000c0816a02408060170020000a80c0815d024080ac1780000c08009020850ac1700200003020024080ac17002a28
  | 8, 1, 5 => 0x2f030200240820c170020000302036c090202b05c0080000c0819c024080ac1700200003020024080ac170033c80000c080050202b05c0008600003020024350202b0f40080000c08009021480ac17002000cec0c080090202b05c0080000008009194080ac17001c00030200240816c2b05c0080002f03020024081ec170020000002f080090102b05c00700145030200240805c7700200003020025320202b05c0080000c080090202b05e3200200003020025a30ac1706c008
  | 8, 1, 6 => 0xcc9420024080ac1700200003020cfc09020170005780000c080090202bc9017002000030203ec090202b05c0080000c08009cf8080ac1700200003185080090202b00028800020024a4020800ac1700200003020024083902b05c00800145030200202b05c2300200003020026b60202b05c0080000c080090202b05f3d002000030200240805c772bc0080000c08009c8c040ac1700200003020024080ac170006c8000000a80c080090202b135c0003020024080ac4d1dc008
  | 8, 1, 7 => 0x7103020014080ac170020000000c080090ac3d06c00700178080090202b05c2400200003020024350102b05c0080000c080080ac1708caf00200000128030200240805c007002ab03020024080ac170020000a80c080090202b05c6080000c080096240805c0015e0000316f080090202b0f40080000c08009020171dc2400200003020024080102b05c0080000c080090202b05f200020000a80c6a820024080ac1780000c080090ac1706da2002000030200240806017000218
  | 8, 1, 8 => 0x34303020024080ac1700200003020024080ac17d0800800000030200140805c0015dc000316f080090102b05c0080000c61420024080ac17002000030200244a0202b05c0080000c080350202b05c00192000030200202b1ec1708c0080000c024080ac172bdaf00200003020574090202b1340080000c08009d04080ac1700200003020024a40202b0f40080000003020178090202b001c00030200202b05c230900080000c08005020580ac1700200003020d00090202b05c008
  | 8, 1, 9 => 0xc080090ac1805c1b0020000302057409020c905c008000a3030200d4080ac170020000a80c08009020170005780014503020024080ac4800200003020024a40102b05c0080000c024085602b05caf00200003020026550202b05c0080000c08009290080ac170da000d100c080090202b05c0080000c080350202b0781700200003020024050202b0f40080000c080080ac8305c2300200003020024081601805c00800000030090202b0f4af001c00030205a8090202b0f4008
  | 8, 1, 10 => 0xc080090202b134001820005e00c080090202b1e40080000c0800925c080ac170020000000c024040ac172bc0070000c080090202b120af002000030205a8090102b05c0080000c080090d40805c7700200003020868050202b05c0080000c6a820024080ac4d0020000000c080090202b05c5c70000c080050202b05c000ee00003020024080ae7d05c0080000c67420014080ac170020003400c080090ac1706c0080000c080089742b05c2300200008009624080ac17090008
  | 8, 1, 11 => 0x80050202b05c24001c00030200d4080ac1708c008000d0030090202b05caf002000030090202b060172bc0080000c080090202b1202400200003020014086682b05c0080000c080050207e0ac170020000319d080090201805c0080000c080090202b0f400086000030205a8081f82b05c008000205a87f024080ac1700200003020108090202b05c0080000c080090202b05c000d20000000c080090202b3bc0070000c08009014040ac170020000316a384090202b05c008
  | 8, 1, 12 => 0x3020024171dc1b001c0003020024080ac831200080000003020174080ac17001c000000c08009020170016170000c080090219a0601700200003020024081f81805c0080002a5140c080090202b05e00003016024080ac170006080000c024080ac1706caf00200003020024f00202b05c0080000c080050202b05c001920000000c080090206905c0070000003020574080ac17191c000316f08009020171dc0080000c080090202b1ec4800200003020024041582b05c008
  | 8, 1, 13 => 0x2a03020024080ac172be0000316f080080ac1708c0080008f03020024080ac1700200003020024080ac1776c00800000080090201805c24001c000000c080090206205c0070002a080090202b05c2400200003020014080ac1e05c0080000c080090102b05c0008600003020024080ac178600080000c080090202b05df3002000030200202b05c23c100080000ca3420024080ac170020000000c024050201805c0070000003086024080ac17001c0000020058090202b120007
  | 8, 1, 14 => 0x5d02a030200240805dc00d180c080090202b05c0080000c0800902017000600e600003020014080ae1c05c0080005303020024080ac170020000000c0802b05c1b08c0070000c08009020580ac3d00200028c0c080050202b05c0080000c08009580080ac170020000000c0240816c2b05c0070000c08290024080ac17002000d140c080090202b05c0080000c080090201805c001920000000c025320202b05c0070000c080092900805c7700200003020024080341805c008
  | 8, 1, 15 => 0xc68420024080ac170020000000c080096248305c0070000c5c020680080ac1700200028c0c080090201805c00800000030200253e0ac17001c000a80c080090202b1ec1780000003020024080f40015dc0003020026940201805c0080000c080a40202b05c230020000302002405020171dc0080000c080090202b000360a20000000c0240805c772bc0070000c0816a0240805c7700200003020024082002b05c0080000c08009023470ac170020000a80c080090202b05c248
  | 8, 2, 0 => 0xc080be024350201700200003020024080ac000847080029f03020014080ac1700200003020024080ac17a64008000a303020024080ac170d200003020024b10ac1706c00800020024080ac170900064e00003020014080ac1708c0080000c08009010580ac1700200003020024080af4805c00800000030080ac1708caf001c000000c0800919c2b05c0070000c080090d4080ac48002000030205a8080ac1708c0080000c56820024080ac170020000a80c080090202b20c178
  | 8, 2, 1 => 0xc080090201805c23002000030090202b05caf5900080000c080090202b05c000da000030200240805c770002180000c080090ac1706c00c4e0000306d080090202b05c00800000030200240405c0015dc0003020024080ac175640080014503020024080ac4d0020000000c014081602b05c0070000c5a0200242b05c1b0020000000c080090202b4580070000c080090206a0ac1700200003020014080ac170005780000c67420024080ac3d0020000000c080091d42b05c007
  | 8, 2, 2 => 0x17803020024080ac1717200003020024080ac175980080000c08009d2c080ac170020003400c08009020170005780000c024082c42b05caf00200003020024086682b0f40080000c0834a024080ac170020000302036c050202b05c0080000c61420024580ac1700200003020024081f82b0f40080000c080090202b134af00200003020025b00202b05c0080000c080160242b05c1b0020000316f080090202b1200080000cd2420024080ac17002000a7c0c080090201805c008
  | 8, 2, 3 => 0xc080090202b0f40019200003020024080ac4d0900080000c08009d34080ac170020000a80c080090d4080ac1780000c5c020024082c42b002000030200240805c1b00057800000080090202b0f424001c000bc0c080090ac1706c0080027b03020024080ac170020000319d080090102b05c0080000051420024040ac17001c0003020024080ac170034c80000c080080ac1708c0008600003020640080ac1708c0080000c080090202b05e850020000000c080090ac4806c007
  | 8, 2, 4 => 0xc0816a024080ac4800200003020024046682b05c0080000c080090205805c7700200003020024041f82b05c0080000c080090202b0783d00200003020148090202b05c0080000c058090202b05caf002000030200240805c77a04008000000319d014080ac17001c0003020024080ac7b1340080000c08005020040ac17002000030201fc090202b05c0080000c080db024080601700200003020024083142b05c0080000c08009290080ac48002000030203ec050202b05c008
  | 8, 2, 5 => 0xc5c0200242b05c1b00200003020024a40ac170003680000c0800902004060170020005e00c080090202b00028800000080090102b05c24001c0028c0c080090202b0f40080017803020174080ac170020000000c108090202b05c0070002a0316f080090202b05e000030200242b05c1ba300080002f030090202b05caf0020000000c080540202b05c0070000c080090202bbe81700200003020024050202b1200080000c080090202b20c4d0020000000c024080ac482bc007
  | 8, 2, 6 => 0xc080090202b05c00542000030200144a0202b05c0080002f03020064080ac1700200003020020580ac1708c0080000c024050202b060170020000002a030200242b05c1b70000c0834f024080ac17002000b100c080090202b05c0080000c080090ac171dc1b00200003020024080ac170016180000c080090102b05c00192000030200274e0202b05c0080000c08009020b1078170020000000c0805e014080ac0070000c080090202b05c640da0000000c080db0201e05c007
  | 8, 2, 7 => 0xa303020024040ac1700200003170024080ac172bc0080035103020024080ac17002000080090202b05c1b09000800000030200201708c0015dc0003020024080ad5205c0080002a03020024080aeef05e00003020024080ac170e80080002a03020024a40202b05e00003020024040ac1e05c008000d0080090202b05c24002000030200202b05ea308c0080035003020024080ac17002000080090202b060170900080000c080081f82b05c0019200003185080050202b05c008
  | 8, 2, 8 => 0xc08009adc080ac170020000302057c090202b05c008000000a80c024080ac172bdc0003020027520202b05c0080002a030205a8090202b05e000030090202b05c772bc0080000c080090ade905c1b0020000000c0800930c2b05c007001740a80c080090202b05e0000002f080090207b05c0070000c08009020500ac1700200003020024080ac3d08c0080000c6142002408060170020000000c080090200d0ac0070000c674200240805c7700200003020024080ac48000218
  | 8, 2, 9 => 0xc080090219a05c7700200003020024081f8171dc0080000c08009d50080ac170020000302025c050202b05c0080000c674200202b05c2300200003020024086b42b05c0080000c08009624080ac000a200003020574090ac1706c008000004002a03020024080adc0003020024080ac3d0005780000003020024081e817001c0003020024350202b1340080000c080aa024080ac170020005e00c080090202b05c0080002a03020024050202b05e00003020024080ac17d4c008
  | 8, 2, 10 => 0xc080081f82b05c2300200003020025a00202b05c0080000c08009020171dc001920000316f080090202b1340080000003020024080ac171b1c0000020024350102b05c0070029f03020024040ac17002000030090202b05caf65c0080000c024080ade905caf00200003020024040ac1708c0080000008009020171dc24001c00030cc080090202b05c0080000c080db024080ac3d00200003020024082c41700057800020c48090202b05c240020000000c080090ac17544007
  | 8, 2, 11 => 0xc080090202b05d8f0020000000c080050202b0002870000c080090202b0003624a0000302005809020170005780000c0833f024080ac1700200003020024080102b0f400800000080080ac1708c24001c000315d024080ac172bc00800000030200242b1341b001c000a80c080090202b05c2180000c08009011560ac1700200003020024081602b12000800000030200240826c17001c00030200219a0ac1708c0080002f03020024080ac1704a00003020024040ac17000578
  | 8, 2, 12 => 0xc080091602b05c000da000030200202b0781708c0080035603020024080ac170020000bc0c08009020170005780000c080090ac1706c00182000030205f8090202b05c0080000c0815f0202b05caf00200003355080090202b05c008000a3030200240805c770020000302036c090102b05c0080000c6a8200242b05c1b0020000000c08009020480005770000c08009624080ac1700200003020024a40202b1340080000c080080ac1708c0019200003020016d40202b05c008
  | 8, 2, 13 => 0xc61420024080ac3d00200003020384090202b05c008000a3030200202b05c230020000000c080090215805c007001b90a80c080090202b05e000030205a8090202b05ca780000c08009014080ac4d00200003357080090202b05c0080000c08009b5008060170020000000c614091602b05c00700000030090202b134af001c000000c08009020180002870000c0816a024080ac4d0020000a80c08009aa8080ac1780002a03020024080ac000a20005880c080090202b05c008
  | 8, 2, 14 => 0x3052024080ac17001c000317008009020170005780029f030200240805c7700200003020027590202b05c0080000c08009020171dc23002000030090202b05caf0006080000003020014080ac17001c00030ab080090202b05c0080000c082d8024080ac17002000031aa024080ac172bc0080002a03020024081602b05e0000bc0c080db0240805c0080000c08009023580ac17002000000a3080350202b05c00700020024082c42b05c240020000319d080090202b120008
  | 8, 2, 15 => 0xcb8420024080ac1700200000020024080ac480900070016f08061024080ac1700200c08016024080ac170006490000c61420024040ac1700200003020024080ac4d0002180017f03020024080ac170020000000c080090201805c0070002a03020024080ac1700200003020024080ac17bd800800020058090202b05c2400200003020024080ac17b7c0080000c080090219a0ac480020000002a030200240805c5770000c080090207e0ac4800200003016024050202b05c008
  | 8, 3, 0 => 0xc08009021e905c0015e0005e00c080090207a05c0080000c080091f82b05c000da0000a80c67420024080ac1780000003020024080ac170d1c0003020234050202b05c0080000c080090235c0ac170020000302036c09020171dc0080000c080080ac1708c0015e00003020014080ac170003680000cd6c20024080ac170020000bc20024080ac170900080000c080090202b05c00d6a000030200202b05c23002a280000c080090202b12000192000a7c0c080080ac1708c008
  | 8, 3, 1 => 0xc08009021a30ac170020000a80c080090219a0ac1780002a03020024081f82b05e00003170024050202b05c0080000c0808d024080601700200062c2a03020024080ac1780000c0815d0240805c0015e000d780c080090202b05c008000a303020024080ac480020000302002408010171dc0080000c080db0202b05c230020000302002408060170003680018703020024080ac1700200000020024040ac170002170000c080090202bd741700200003020024080ac1e120008
  | 8, 3, 2 => 0x3020024081340015dc00030090202b05caf001ce80000c08009020040ac450020000a80c080090202b05c6480000c080080102b05c230020006600c080090202b05c0080000008009020800ac17001c0003020024190202b05c00800145030200242b05c1b0020000002a080090202b05c2470000c0835f024080ac17002000080090202b05c770900080000c08009020580ac4d00200003020024080ac17001938000d0080090202b05c000860005c020024080ac17090008
  | 8, 3, 3 => 0xc08009b50040ac1700200003020024080ac4800057800020024080ade905c2400200003020024083502b05c0080000003020024040ac000a1c0003020024080acef06c0080000c080090202b05c0029e00003020024080ac176bc0080000003020024850ac17001c000302002408d802b05c0080000c080090202b120230020000a80c080090202b07817800020024080ac17092ee0020003400c080090202b05c2180000c080090ac1706caf0020000318508009020171dc008
  | 8, 3, 4 => 0xc08009580040ac1700200003020024080ac1800028800020574090202b05c24002000030200242b1ec1706c008000001b420024080ac17001c000319d080090202b1340080000c614200202b05c2300200003020630090202b05c0080000c08009020170006015e000030200242b05c1b0900080000c08009d84080ac170020000a8a303020024080ac1780000c08009624080ad4f0020005140c024080ac172bc0080000c08009022fa06017002000031aa0800902017000578
  | 8, 3, 5 => 0xc080090202bd9417002000030090202b05caf0900080000c080090219a0ac4d00200003020024080af6405c0080000c080090207e0ac4d00200003020024080ac17d8c0080000c080090202b06c000a20005e00c080050202b05c0080000c080090ac8305c1b0020000000c57c080ac172bc0070000c08009021580ac170020000302036c090202b1200080000c08005020500ac1700200003362080090202b05c008000d003020024080ac000a20000316f024080ac17000608
  | 8, 3, 6 => 0x807f024080ac17001c0003020024080ac4d000648001780302002408060170020000a80c080090202b05c5780000c68420024040ac1700200003020024080102b1200080000c024080ac7b05caf00200000020024080ac4d09000700000030e1024080ac17001c00030200242b05f1406c00800020024f50202b05c240020000aa9f03020024080ac1780000003020024040ac17001c000000c080090200d0600070000c080090202b0f4000da0000a80c080090202b05c238
  | 8, 3, 7 => 0xc080090202b05c1b0020000a80c080db024080ac1780000c08009b500805c770020000000c08009020770002870000c080090202b05dcb002000080090202b05c24000608000000302017c080ac17001c0003020025be0202b05c0080000cd9820024080ac1700200003020024080ac1e134008001aa080090202b05c2400200003009014080ac170006080000c080090202b05c003aa0003400c080090202b05c0080000c024080ac8305caf0020006d80c024080ac172bc008
  | 8, 3, 8 => 0xc08061024080ac170020000000c080092902b05c3670002a03020024080102b05e00003020b50080ac1708c00800000030200202b08c000a1c0003020024080ac17da0008001852ac20024080ac1700200003020015890202b05c0080000003020024081ac17001c0003020024080ac17d9c0080000c080097fc080ac1700200003020234090102b05c0080000c61420024080ac4800200003020024350ac1706c008000a303020024080ac4d00200003020024040ac17000368
  | 8, 3, 9 => 0xc080090acef05c1b00200003020024080ac17c700080000c080090202b1342300200071420024080ac1709000800000030200240805c77001c005140c08009020170005780000c024350202b05caf00200003020024680202b05c0080002057409194080ac1700200003316080090202b05c0080000c5bc200242b05c1b00200003020025890201805c00800000030200240805d69001c0003020c48090202b05c00800020058090202b05c00086000aac2a03020024080ac178
  | 8, 3, 10 => 0xc08009020170900015e0000000c080050201805c0070000c08009020171dc000da0000a80c080050202b05c0080017803020024080ac3d0020000315a080080ac1708c0080000c5bc090202b05caf00200003020024080ac171300080000cda420024080ac170020000000c080080ac1708c0070000c080092902b05c1b0020000a80c61420024080ac1780000c08009020172bc0015e0000000c0816a1f82b05c0070000c08179024080ac1700200003020024080ac4d000578
  | 8, 3, 11 => 0x2a03020024080601700200003009290080ac172bc0080000cab020024080ac17002000030200202b05c235640080000c080090202b05c0011e00003020024080ac170700080000c080090202b05d6400200003020058090202b0002880000c080090142b05c1b00200003020024081982b05c0080000c024081602b05c001820000000c0242b05c1b2bc0070000c0816a0242b05c1b0020000302023409020171dc0080000c08009290080acfd0020000302036c090202b134008
  | 8, 3, 12 => 0xc080090ac1706c000860005b80c080090202b05c00800020024080ac172bc2400200003020024080ac170031380000c024050202b05caf0020000316a024080ac172bc0080000c5a020024080ac170020005e00c080090102b05c0080000c080090236a0ac1700200003185080f00202b05c00800145080090202b05c2400200003020024080102b1340080000c0808d0202b05c230020000315e080090202b05c0080002f03020024080ac000a2000030200202b05c23000368
  | 8, 3, 13 => 0x2a03020026d40202b05e00028c0c080090209405c008000002ac20024080ac17001c000002a03020024080ac2870002f03020024080ac1700200003020024080ac770002880000c08009020171dc00586000db00c080090202b05c0080000c61420024080ac4d00200003020b3c090ac1706c00800020024080ac17092410020000336b080090202b05c0080000c08009624080ac3d00200003020058090202b05c0080000c5c020024081a4170020000316f080090202b05c608
  | 8, 3, 14 => 0x3020014080ac3d001c0003020024080ac480003680000c08009021d50ac1700200003020024080ac17000c880000c08009624040ac17002000080090202b20c1709000803020024050202b05c00086400030090202b05caf00021800000030200246a0ac17001c00030200242b05c1b5440080000c41020024080ac17002000030090202b05dfe2bc0080000c080090d40805c0015e000080090202b1ec17090008000b603020024080ac170020000000c080be0240805c007
  | 8, 3, 15 => 0x20024080ac17a60240020000000c08009020180f40070000c0818c024080601700200003020574090202b0002880002a03020024080ac3d0020000002a03020024080ac1770000c08009021b80ac170020000316f080090201700057800178030200240805c7700200003020024080ac17a300080000c080090202bdb81700200003020024580ac1706c0080010003020024080ac1700200003020db4090202b05c0080000c5bc20024083e81700200003020964090202b05c008
  | 8, 4, 0 => 0xc080090202b05c21182000030205a8090207d05c0080000c0810a024080ac1700200003260080090202b05c0080000c024081602b05caf00200003020024080ac17bb80080000c080092900805c0015e0000000c080050102b05c0070000c574094c8080ac170020000000c080093142b05c00700178030200202b05c230020000bc0c080090202b2d400800020024089582b05c2400200003020024080ac174800080000c080093d42b05c240020000000c0800905c1b000577
  | 8, 4, 1 => 0xc080090140805c0015e0000316f080680202b05c0080002a03020234090202b05e0000000c080090101805c0070000003009020172bc0015dc00030205a809020170005780002a03020024040ac17002000030200272c02017000578000d003020014080ac1700200003020024080af6f05c0080000c674200242b05c1b00200003020014080ac1805c0080002a03020024080ac170da0002c00c080090202b05c00800020024350202b05c2400200028c0c080093502b05c008
  | 8, 4, 2 => 0xc080091f82b05c1b00200003020024080ac00180288000000000c0140806017001800000d0080090202b05c2170000c6a820024080ac000a20000302002589020171dc0080002f03042024080ac1700200003020024080ac172a000800020024080ac17092c200200003020014080ac1706c0080000c0815d024080ac1700200003185080090210205c008000d003052024080ac170020000000c080f00202b05c0070000c080090202b05c00dc600003020027700202b05c008
  | 8, 4, 3 => 0x3020024080ac1729dc00030200202b05c239700080003103020024080ac1700200003020024f50202b05c0080000c080090ac1706c0019200003020624080ac1708c0080000c080090201805c1b002000000200242b05c1b0900070000c0815d024750ac170020000319d024080ac172bc0080000c080080ac1708d8f002000030200259a0ac1706c0080016f080090202b05c240020003400c080090201805c0080020303020024080ac170020000000c0800902017638007
  | 8, 4, 4 => 0xa3030200242b05c1b002000030202f8090202b05c00800000024080ac172bc24001c000816a024080ac170900080000c080090202b05c0018200003020024080ac178500080000c6a820024080ac17002000030200240887c2b05c0080000c024086682b05caf002000030090207e0ac172bc0080000c080090ac1e05c1b0020000bc0c0800930c2b05c00800000030200140805c77001c005e00c080090202b1200080000c08009020170002115e00008009290080ac17090008
  | 8, 4, 5 => 0xc08009dc8080ac170020000000c080080ac175640070000c024080ac1e05caf0020000000c080090202b3680070002f08009020040ac17002000030200245d0202b05c00800000030200240832417001c0003020024080ac4d0003680000c0815d024080ac171920000a80c08009020171dc0080000c024080ac172bc0019200003020024080ac170021980000c080a4020660ac170020000000c5bc090202b05c60700020024050202b05c2400200008016024080102b05c008
  | 8, 4, 6 => 0xc08009624080ac48002000030db068090202b05c0080000c87820024080ac170020000000c08009020170003970000c080090ac1706c2300200003020024080ac170005980002a5e00c080090202b05e0003400c080092142b05c008000a3030090202b05caf00200003020014080ac170700080000c080090ac1706ece0020000000c080090102b0f40070000c080090205805c0015e0000000c080080601708c0070000c080090202b05c0004a0000a80c080080ac1708c008
  | 8, 4, 7 => 0x14503020024080ac000a200003020024080ac3d06c0080000c0801a024080ac1700200061c0c080080ac1708c0080000c08373024080ac1700200003170080090202b05c6c80000c080080af5d05c230020003400c080090202b0f40080017803020024c50ac1700200003020025b10202b05c0080000c080090ac1706c0015e00003020024080ac180f40080000c08005020b10ac17002000031c5080090202b05c00800020024080ac1709000086000a7c0c080090ac1706c008
  | 8, 4, 8 => 0xc02405020580ac170020003400c080090102b05c0080000c080090102b06017002000031aa080540202b05c0080000c024080ac172bc0015e00003020024080acaf0002880000003020014080ac48001c000319d080090201700057800020024080ad1605c24002000a7c0c024080ac172bc0080000c08016014080ac170020000302036c090ac1706c0080000c024080ac1708caf0020000000c080090210205c0070000c08009020b10601700200000020184090202b05c007
  | 8, 4, 9 => 0xc080090202b05c0074a0000302002408668170005780000003020024080f477001c000a80c080090202b1200080000c080090202b05d8e00200003020024081f8170005780000c080090202b090000a20000000c014080ac1805c0070000c080090102b05c1b00200003020058090201805c0080022c03020024080ac1700200008009020580ac170900080002a03020025890202b05e0000302073c090202b05c0080002f03020014080ac1700200003020024080ac17001ce8
  | 8, 4, 10 => 0xc08009020170006415e000dd00c080090202b05c0080017803020024080ac4d0020006a00c080090201700057800000030200240825017001c00000200240805c240005770002f0302002408060170020003400c0805f0202b05c0080000c080090202b1ec000a20005140c080090202b05c0080000c0815d024080ac74002000030208d4090202b05c0080000c36c090202b05caf0020000000c08009020181200070000c0800974c080ac1700200003185080090202b168008
  | 8, 4, 11 => 0xa80c080050202b05dc0c08009014080102b05c0090000c614200242b05c1b00200003020014080ac171dc0080000cdd420024080ac170020000000c0815f0202b05c0070000c024080102b05caf0020000000c08009020171c80070000c08009020171df6300200003020024080ac172bc008000d003020024081ac170020000000c080080ac3d08c0070000c5c020014080ac170020008f80c080090202b05c00800020024350202b05c0008600003020024080ac83000288
  | 8, 4, 12 => 0xc0805e024050202b0020003400c08009020171dc0080000c080db02408078170020000002a03020024080601770000c08179024040ac1700200003020024540202b05c0080000003020024580ac4d001c0028c0c08009020170005780000c5c02002408060170020005e00c058090202b05c0080000c080090202b05c2400200000174030200240805c0070019d080090202b05c240020000000c08009010171dc0070000c080090202b05e410020000319d024050202b05c008
  | 8, 4, 13 => 0xc080080ac1805c2300200003020024350202b0002880037603020024080ac1700200003020025890202b1340080000c08009020171dc1b00200003020024080ad160900080000003020680080ac17001c00080090219a0ac170900080000003020024040ac45001c0003185024080ac172bc0080000c080090102b05c4c002000031d4080090202b05c00800020024081f82b05c2400200003020014080ade905c008001b603020024080ac170020000000c080040ac1708c007
  | 8, 4, 14 => 0x29f030200240805c0015e00003020024040ac170004780000003020024080acf1001c000302002408061e905c0080000c080090225d0ac170020000000c080093502b05c0070000c080090202b05f14002000030200240805c2300057800020024080ac17090001920000000c080090acef06c0070000c0815d014080ac170020003400c080080ac1708c0080000c080090202b79817002000030200240805c77d9c008
  | 9, 0, 0 => 0x3020024080ac1e05c00803020024080ac1700064800020024080ac1709000703020024086682b05c00803020024081f82b05c0080319d080090202b05c0080000c080090201700057703020024081602b05c00803020024080ac1700021803020024050202b05c0080000c024080ac172bc007030205a8090202b05c00803020024a40202b05c0080000c080090ac1706c0070316f080090202b05c00803020024350202b05c008
  | 9, 0, 1 => 0xa80c080090202b05c0080000c080050202b05c00703020025890202b05c0085e00c080090202b05c00803020234090202b05c00803020024080ac170003680000c080090202b05c00703020026d40202b05c0080000c080090202b00028703185080090202b05c00803020024080102b05c0080302036c090202b05c00803020024080ac17000578a7c0c080090202b05c00803020024080ac1708c00828c0c080090202b05c008
  | 9, 0, 2 => 0x3020024080ade905c0080002a03020024080ac17703020024080ac171dc00803170080090202b05c0080bc0c080090202b05c0080000c080090202b12000703020058090202b05c00803020024082c42b05c0080000c080080ac1708c0070000c08009020171dc00703020024080ac1706c0083400c080090202b05c00803020024080ac1805c0080000c080090102b05c0070000c080090202b0f40070000c080090201805c007
  | 9, 0, 3 => 0x3020024080ac8305c00803020024080ac7b05c00803020024080ac1709000803020024080ac172bc0085140c080090202b05c00803020024080ac17000608031aa080090202b05c0080000c080090202b13400703020574090202b05c008
  | 10, 0, 0 => 0xc080090202b05c007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 34
  | 4 => 44
  | 5 => 64
  | 6 => 74
  | 7 => 84
  | 8 => 94
  | 9 => 84
  | 10 => 74
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1f8361800000fcfdb6003f06c3ccffb600000000000001fe0003fc0007ff01e07000000007fff001f8361807b0000000000000000000001fe0003cc00000000000003f6d807fffffffffff80000000
  | 0, 1 => 0x1f8361800000fffdb6003f06c3ccffb7fffb6fec7e0d8799ff6ff3f6dfdffffffc000007fffff00000000607cd300fdb7f03c000000f601ffe003cc00ffc1fe03f3fc07e7ff01e073c3e79807ffffc
  | 0, 2 => 0x198361e666dbcccdb795ff8000000001fffc00007e0d8601ec03f3f6df98f0000003d80787edbf3e07c9e7f84ff03024819ffffff00f7dc000000007e0d8601ec03fff6df9ffffffc03d8000000000
  | 0, 3 => 0x1f8361807bcafcfdb7e60067000001d9e00383cc7e0d87ffff6c00000007fffffc03fff807fff001fc3f187830cff0000063c0000fff601ffe003fc00ffc00003b3fc07e798f0000003d80787800f3
  | 0, 4 => 0x1f8361807b00cccdb6003f06c300ffb7e1fb6fcc7efff601efb800000000000003fffff800000ffffc00f807f0300fe0600000000ff0001fe000003fffffe00000000000007fe0003fff807fff00ff
  | 0, 5 => 0xffffff807beeffffffe63f000000f601fff803cf80f03800000003fff800000003c3e69807edbfc1e338d007beef0f1c5e6000000000001fffffffc78fff401efb800000000cc1b0f3336d80000000
  | 0, 6 => 0x7f8000000001f9c0781cf0f9e60000000000ffc0000003fc07e007fffffffc07e000000001e0000007b00ff0000003f06c300f60000000003fffffe01ec03ffffff9f0ffffffc27f8007ff0c
  | 0, 7 => 0xe03c0e7f800000fffe003c7fe000f601ffe3f3cf99f278666490ccc921af01e073c3e79800000fc0000007f800000000000007ffffffffe0003fffc78000001ec0000000000019c00000767f80e0f3
  | 0, 8 => 0xe03c0e000000000000003f06c3ccffb6000000000000000000000336d80001ff80000007f80fcf3198361800000ffcdb601ff800000f601fffc03cc78000001ec0003c00787fffffc000007f800000
  | 0, 9 => 0xe03c0e7ffcf3000000003306c3ffcdb60000000000000181934c0336de40fe1f8ffffffff8000ff1e0000007b00f0f00000000000000001fe000003fffffffe000000000000cc1b0c000006666db00
  | 0, 10 => 0x1e338d007bee00000001c0000000000001fc0003fff039fffc0000000000019c03fc0767f80e0ff0000007fffffffffffffff8000fffe01fffc0000660d87999b6f33300650000003c0000000000fc
  | 0, 11 => 0x3ff07f80fcff01f8003306c3ffcdb7ff9b6ffc00ffc1fe0003fc07e7fffffffffff8000000000ffc0007fff0000fe01f8330000cccda7999b6f2bfff039ffffcc00000007000003c3e00007f00fc
  | 0, 12 => 0xe03c0e787cf300fe01f8007fe0ff01f80003f3f3fffffe000003fc07e00001ff83fc07e00000000e1f3828004edf00fc3e63c670000f7d9e1e383cffffffe000003fff80007fe0003fff8000000000
  | 0, 13 => 0x3f180000cfffffffe3306c3ff0001ff9b6fffff0d86000003fffed807fe1b0ffffed800000001e338d007beef0f1c401c00000f0f9a601ff6ff0780c0401ef2bc3c6179801ff83fc07e7f8000ff
  | 0, 14 => 0xe1cc72ff84110f0e3a183c000000f601ffffffff80f039e1f3cc0007e7e0cc1b0f3336de600d8cafffff1800000fffffe01c3ffffff09fe1e1ffc33fffffffe0003fffffff8cc1b0c0000000000000
  | 0, 15 => 0xe03ffe000000fffffe00007800f001e00003f3f000ce3001e3bbc3c71798cc1b0f300006666dbca1e338d000000f0f1c4003c671a00f601e1e38bcc660d879998033336de50000003fffff8000ffff
  | 1, 0 => 0x1fc3f1e7e7df00000001ff8000ff0001fffc03ff80f039e1f3cc03fff807ffe070000007fff000000300c0078e200f1c5e0000000c0c9a601980323ff0001e1fc03fff807fffffffc00000007fff00
  | 1, 1 => 0xffc00f807f03fffffffe007fe000fe07fe03f00066ffc7ff9bffff37ffff01fff0000007f80fc000000007864d300cdb7f83c000000f601e00003cf80000181934c03fede47001ff03fe07ffff0303
  | 1, 2 => 0xffffffffffffff0001fe007fe0ff01f8000003f3ff003ffffc4c03f81860f19c68000767878e2f3198361e600d8cccdb794000000c0c9a60000000078000001ec03c3c71798fe1f8c3c1867fff0303
  | 1, 3 => 0xe03c0e7ffcf300fffff9c0781c00f1c401fffc00660d8781934f3336de47fe0000000007fff00f31e338d007bee00f1c5e0007800ff01e00003f3f078000181ff4fc3f6dfdf01e073c0000007ffffc
  | 1, 4 => 0xe03ffe7ffcff00000001c0781c00000001fc0000660d860188033336de17fffffffffff807ffffcffffffff80fcffffffffff8000fffe00000003f3fffffe0003b000000000cc1b0f3336de666db00
  | 1, 5 => 0x3fff8000ff0001fe01c398ffff08261e1c7c33ff000001ec03fff8000001e4f3fffff800024fffffc0e000000fffffe003c7ffa000001ffe3f8007efff601efbbfff7ff9ffe1ffc3ff87ffff0303
  | 1, 6 => 0x300c00000000f1c4003f87e30f0619fffffffc660d86018b2b3336de10f19c0003df600000000198361ffe6dbff0001ffc0781cf0f80001fc03f07ecfb799fffff3f7dfd801fffc0007fffffffff
  | 1, 7 => 0xe1ffff8004ff000ffe003c7ffa00f7ddffe3fbcc7ecfb6000003f3f7d800fe1f8fc3e79ff8000fc198361e600d800000001ff98ff00fe2601fc7c03ff0001fffc000007f80000000003c00787800f3
  | 1, 8 => 0x1fc001800300ffffffffc0781c00f00001ffffc380f039e1f00003ffffe0f19c6803df77ff8e2f3e03c0e0078e200ffffe0000000ffc9a7ff9b6ffc660d86019b6c0336d800fc1b0f33fedf87800f3
  | 1, 9 => 0x1ff3fd807beefff1c5e63306c3cccdb79800032b80f039e003c00007e7e7ff9c68000007fffe200198361e666dbffcdb794007fe0ff01f80003f00078ce3401efbbc007079fffffffc3e7980000000
  | 1, 10 => 0xffc0007fff0000fe00003f87e3000001ff9b6c03ffffffe1fffc0000000701e073c0078007ffffcfffff1ffffff00000001ff801f00fe07fe03f3ff80f0381e0c3003fff81ffffffffffffffffff00
  | 1, 11 => 0x7ffffffffffe003ff803f007e00003f3f078000001ec03fff807f8fffffc3c1ffff80ff031e3ffd7ffbfefff1fdffc0781c303040006490d3ff0001fffc03fc00000703e4f0cc01201812404
  | 1, 12 => 0x1e0000007b00c0c001843c0000000001e1e003cc00ffc00003b3fc07e00701e003c3e78007ffcfce1ffffff84ff0000000000670000f1d9e1e383cf800001fff003fff807f8001b033326de666dbca
  | 1, 13 => 0x1fc3f1e7e7dfffcdb7963f87e30f0619fe03fc0c00fffffffc000007fff8000003fc208ffffffff1983618062ca00000001ff8000000000000000007e0d87ffff6ffff6dfff01e070000007fffff00
  | 1, 14 => 0x1e0381007b0cf0f001e6000000fffffe01fc0fff80f039fffffc03ffffff01e003c3e79807ffffc1e0c72807b11f0f03be63c671a0001d80000000399f278000000ccc9200001e003fc0787f80fcff
  | 1, 15 => 0x1980006666d300000000000000c0f9a601fb6fe0660d87999b6c0336de40f1800003df07878e0f3e03c0e7ffcf3fffffffe3c671a00f7dde1e003cc660d87999b6f03000610000003fffff8066dbff
  | 2, 0 => 0xffc0000000fffffe00003306c3cccc0000000000000001fe03f3fc0007ffffff80000007ffffc00003fff8000ffff01fe063c601800f7c5e1e38bcf800001fe0003fff807f8cc1b0f3336dffffffff
  | 2, 1 => 0x6664d3cccdb795ffffff00f7dde1e38bcf99f2786664900000000701fff3fc07e0000000000338c0000ecf0f1c5e7ff8000f0f801fffc03f380000000000003fed807001f8fc3e06007f00fc
  | 2, 2 => 0x198361fe66dbcccdb7fc3306c3ffffff999b6ffc780c0401ef280000000000000003f81ffffffff1e3ffd007beeff01f8003c671a00f60000000003ff003e01fc0c03f81ff8fffffc3c1967f802403
  | 2, 3 => 0x3ff07f80fcff000000000000c0c9a60003632078000001efbbc3c0079ffffffc00000007f00001e300c007b00f0f1c5e6300000c0cda7819b6f2807c1f21fe3883fc71787000003ffe00007f00fc
  | 2, 4 => 0x1980007fe600ffcc01ffff8000ff0001fffc000380f039e1f3cc03f80000fe1f8c3c186007ffffce03c0e787cf30001f8003c670000f601e1e383cc78ce3401efb83c38e867fe007ffffff807f03ff
  | 2, 5 => 0x198361e666dbc0c18584007fff0001fe0003fffc78fff401efbbc3c71798001b033326d800000000000000000fffffffffe007fe0ff01f801fc0c0000f278000093ffffffff0e6397fc208ffffffff
  | 2, 6 => 0xfffff0007ffc00fff8003c67000001d9e1e383cffffffe0000000007e000f19c6bfc208f878e20ce67c9e00192400324801ff8000fffe01fe0003fc660d8600000333300000019c6003c7700000000
  | 2, 7 => 0x1e338d007bee00f1c401c0781cc0c9a601ffff2078ce0001efb3c3c0079801ff83fc0007f80fc00e03c0e787cf3ff0000063306c30000019803600000ffc1e003f3fc07e7ff01fff000000007fff00
  | 2, 8 => 0xffc00f807f03fffe06063ff81c0f07e7fe03fc0fffffffe1f3cfffffffe7fffffc00000000000ffe1fcfeff84350f0e7a183c601800f7c400000000780c0401ef2b0306161701e070000000000fc00
  | 2, 9 => 0x1803016066dbc0cdb795ffe71a00f7ddffff8bcc00fffffe13fc0007f867fe007ffc07e007f03ff00000fff8003ff0007fe3c670200f7dde1e38bcc00f001fe0003fc07e7f8fc000333f807e7e00fb
  | 2, 10 => 0x198361ffe6dbcccdb7940078000000000003f00078ce0001efb3c007079801fffc0007fffff00ffe1c002ff8411000e0219ffffff000001e1e388007f0fc6000003fc000007ffff83ffffe00000000
  | 2, 11 => 0x3fffff80ffff01ffffffe700ffffd9ffff83fffffffffffffffc07e7f800000303269807ffffcffffffe666db00000001ff801ffffe07fffc0fffff000001fc0003f80000f1fffc03dfff878fff3
  | 2, 12 => 0xe1cc72ff84110c0c3210000000fffe00000003fc7f0fc61e0ffffc00001801ff800007e0000fc001983f1e7e6dfffcdb797ffffff0001d9ffffffcf8731cbfe104400000007f1fc7803df7787ffff3
  | 2, 13 => 0xfffffffffffffffe01ffff8000fffe01fffffffc78fff401effbc3c7f798001b0f0326d8066dbc8ffffff800000fffffe01c07ffcfff9fffffffffc78ce3401efbb03061617fe1f8ffff867fff00ff
  | 2, 14 => 0xe000007ffc00ff0001fe3c671a00f7ddffffffcc660d87ff9bff3336dff8f19c6803df77fffffffe1cc72ff84000f0e3a19c0781cf0f9e001fffff0660d879f9f7f3336de5ffe1b0ffffedffffdbff
  | 2, 15 => 0xfffffff800f0fffffff9ffffffff01f9fe03f3ff80f278666090ccc921a801ff83fc0007f8000ff003fff8000ee0001fe003c671a00f7dde1e38bff80fff9fe03f3fffffffffffffffff807fffffff
  | 3, 0 => 0xffffff807f03fffffe01fffffffffffe00000003fff039ffffcffffffff8019c03fc0767f8000ff1e3fff807bff000000003306c30c0411999b6c087f0fc7fe1c77fc00007f01e4f3c3e7b807ffffc
  | 3, 1 => 0xe0000e007c0300fe0601c38000ff08001e1c003000f031e1e3c803c7f7e0f1ff83ffdfe7ff8fcffffffff800000fffffffe000000f0f9e6019b6ff3f8fe3de1ffffc3ffffff01e073c3e79807fdbfc
  | 3, 2 => 0x338d0000ee0001c4003c7fff00f7ffffffffffff003e01fc0c03fff800fe1f8c3c1867f8000000000007fffff000000003f87e3ffffffff9b6fff80f03860608000000007ffe07fc3ff9807ffffc
  | 3, 3 => 0x19bff1ffe6ff00000001c0781cf0f9e601fffff3ffffc1fffff3ffffe7fffffffffffffffff0000003ff1ff80fcff01f9ffffffffffffffe1e38bcc00fffffe03fffc07e7ffffffffc3e007ffffffc
  | 3, 4 => 0xffc0007fff03fffe01ffff87ff00fe1e01fc0c03ffffffffffcc00000000f0006803d81787802f31ff3fd87fbeefff1c5e63c0702000619e000000ffff039fffc03fffffff8001b03fc06c7f80d8ff
  | 3, 5 => 0x3c0e0000f30001fe01c0781c00000000649003fffffffffffc03f807e001ff83fc07e7f80e0ffffffff800000fffff801ffe71affffddffff8bfc00fffe01fffc0007f807fffffc03df77fffff00
  | 3, 6 => 0x198361e666dbccfffffdffffff0001fffffffc00660d87999b6ffffffe50fe1b0f3f3edffe6dbcbe03c0e787ce200fffff83f8003fffffe000003fffff039ffffcc03ffffe701ffffc3e7f807ffffc
  | 3, 7 => 0xe03c0e607cf300fffff0007fe0f001e1fe03f3f000fffe0003f00007f8000000033336d8066dbcae1c0007f8400fffe01fe3306c3ffffffffffffff80f039e1f3cffffffff800000000000007ffffc
  | 3, 8 => 0xe67c9e18182033324869ff801f00fffe01fc0c03ff0001fffffffff807f8cc1b0c000007fffff001fc3f187830cff000007ff8000fffe01fffc03fffffffe000c33fffff81f0e6013fc20887871d0c
  | 3, 9 => 0xe03ff07ffcfcfffff9fe007fff0001fe0000000078ce3401efbbc0000798f19c6803df77fffe2ff00000000000000fe0601c398e5ff0822001c743000fff5fe03fbfc07f7f800000303269ffffffff
  | 3, 10 => 0x198361e666dbfccdb7f63306c3cccdb600036c03fffffffffffc03fff807ffe073ffff9ffff00fff98361fe7edbccffb7fdc00000f0f8000000000399f278666490cc0121af33e4f0cc01219992435
  | 3, 11 => 0xffff6f800000fffffe003f87e30f0601fe00000ffffe3c000003fffff807fe007003f81807f030001c0708780000f000000007ec0ff01f1fe03f3fc78ce3401efbbc3c7ff98f19c6803df7787fffff
  | 3, 12 => 0x198361800000ffffffffff86c3ffffb7999b6f2878ce3401efbbffc7f7f8cc1b0f3336de67fdbcaffc0007fe600fffe01fe000000fffffe000003fc00ffc1fe03fffc07e7f8cc1b0f3336d8066db00
  | 3, 13 => 0x1e3fff807bff0001fe01ff8000fffe01fffc032bff0001fff003fff807f8001b033006c6666dbcae67c9e000000000000003c67fb00f7dde1e38bcfffffffffffff3336de5701e073c0078007fff00
  | 3, 14 => 0x198361e666dbffcdffffff8000fffe01e1fc03ff80f0380003cc03fff800f1ffebffdff00000000003fff8000000001fe003c671a00ffdfe1e38bcc780001fe0003ffc007ffffffffff37f80000000
  | 3, 15 => 0xe03ffe7ffcff00fffff9fffffffffffe0003fc03ff0001fffc03fff807e001ff83fc0787f80fcffffffffffffff000000000018e50000220000740078fffe01efffc3c7179ffffff0000007fffff00
  | 4, 0 => 0xfe00007fff00fffe01ffc398e0ff08201e1c7030660d87999b6ff3f7dfd8f00003ffd807f8000fffffffff87ffffffffffe3f0000fffe01fff803fc78fffe01efbbc3c7ff9ffe0003fff80787800f3
  | 4, 1 => 0xe03c0e007c0300fffe000006c0000001999b6c00660d87ff9b6f3336de77fe0003fff807fff00f31e3f8f007bfff0f1ffe63f87e3cfcfbf999b6f2bfffffffffc03fffff800cc1f8f3336fe666dbca
  | 4, 2 => 0xffffb7fe000000c001a0019b6f207efff6000003fff7f807fffffc000006666db00e03c0e787fff00ffffffc0781c0001c001ffffc3fffffe000c03fffff800cc1b0f3336dffffdbff
  | 4, 3 => 0xffffffffffff0001f9f9fff81cf0f9e7fffffff3ffcfb7fffffc0000000000000000000780000f3ffffffe67fff000000003c671afff7ddffe38bfc00ffc0000000000000000000000000007871d0c
  | 4, 4 => 0xffc000667f00fffe01f63306c30001b7999b6c0380f039e1f3cc03ffe7e733e4f0ccc92181820311fc3f1e666dbffcdb7943f87e30f0619ff9b6c0c00f031e1f3cc03f7ffe7fffffc000007ff8fe00
  | 4, 5 => 0xfffc007ffff0fffff9fe3306c3cccdb601980c0380f039e193cc03ffffe7fffffc03c717ffffff0ffc0007fff00fffe01fe007ffcff01f9fe03f3fc78ce3401efbbc3ff1f9f01e073ffe79807ffffc
  | 4, 6 => 0x1e338f807beff0f1c7e7f37fff000001fffffc0066ffc6000003ff37f800cc1b0f33fffe666dbfb003ff07f80fcff01b1fe000000000000000003fc78ce3401efb800000798000003ffe7f800000ff
  | 4, 7 => 0xfffff1fffffffffffffffffffff0f9e7fffffc007f0fc61e0c33fc00001fff9c6bffff700000000ffc001807f0300fe0600007fff0001fe0003f003f80001e1fc03c3f807f8cc1b0f3336de666ffca
  | 4, 8 => 0xffffff800000ffffb600330000000001999b6c0399f278666400ccc921af01e07000000007ffffce03c0e7fffff00fffff80007e300001800000000000001fe03f0000007f801fff3fc07fff80ffff
  | 4, 9 => 0x33e07f80fcff01f1ffc398e5ff08221e00703000ffc1fe03f3c007e7ff01e073c3ff9807ffffce1c060ff84110f0e3218007ffc0001fe0003fc03fffffffffffc000000070e6397fc2088787000c
  | 4, 10 => 0xe03c0e787cf300fffff83c671affffffe1e38bfffffffffffffffc07e007cdfffffff7f800000001fc3f1e7e7dffffffffe3c7f1a00f7dde1e3fbcfff0001fffc47fff807f801e003fc0787f8000ff
  | 4, 11 => 0x7fffffff0001ffffffffffffb600000003ffce3e01ffbfc3ff1f98f0006803d8100780200ffc00f807b0200fe06003306c300cc07999b6c00000000000003fff807ffffff83fff807ffffcff
  | 4, 12 => 0xe03c0e7ffff300ffffffff8000fffe01fffc03ffff0001fffc03fff81ff801ff833007e7f80fcfb1fc361e667dbcccdb795c0781cf0f9e601fffff07f0fc6000c33fc00001ffffffffff807fff00ff
  | 4, 13 => 0x7830c00000006000000c0c9a7999b6f2800fffffe03f3fc07fff801fc03fc07e7f80fcffe0300c787cf300fff7f8000000fff001ffe003ffff0001fffc03ff3007f8fe1f8c3c0067f800003
  | 4, 14 => 0x30007f80e0ff01c1fe0007e0ff0019fe0003fc000000000003ffffff98fe1f8c3c1867f8000ffe03c0e787cff00fffff9fffffffffffe00000033ff0001fffc03fff807fffe0003fc0007f8000ff
  | 4, 15 => 0x1fc3f1e7e7dfff000007c398e5ff00201e1c743066ffff999bff3337fe57ffffffffe7f80000000ffffffff80fcfffffe003f7ffbfffffe00000003e60001fff803fff807f8000003fc0007f80fcff
  | 5, 0 => 0x7fffff000001f83306c3ffffb7999b6fff87000a0010040038080001ff83fc07e7f80fcf3198001e066d300cdb791ffe7db000001ffffec038731ca0000003c38e800000003fffff800000ff
  | 5, 1 => 0x1fc3f1860208ff000005ff8005fffe03fffc07ffff0d87999b6ffffede50fe00003c1807f800003ffffff800000fffffe003f07c3cccfbff99b6f2ffff03800000003fff800000003032000066dbc8
  | 5, 2 => 0x3fff8000ff0001fe0000000000c184019b6f03ff0007fffc03fff807fff1e073c3ff9f87fffff0000007f841100000019fc7ffe000001fffffc0380f039fff3fc03ffffffffff83ffffe7f80fcff
  | 5, 3 => 0xffffffe666dbffffff95ffffff000049fffffc0399f27866649000c921a0f1fcf803df77878e6f3000000000000fffffffe3306c3fcfdf7999b6ff800003e00000c00001807fffffffffff800000ff
  | 5, 4 => 0xffffff800000fffffe00007fe0ff01f9fe03f3fffffff9fffffc00000000f19c6803df77ff8e2f3ffffffffffff00fe0601ff801f00fe060000000380fff9e1f3cfffffffe0f19c6803df779f9e6f7
  | 5, 5 => 0x3f1ffffff000001ffffffff000001ffff880000000181934c0336d800000000000007fffff00003ff07f80fcfffffffe000000000001fe03f3fc00ffc1fe03f3fc07fff8f19c6803df70000e200
  | 5, 6 => 0xf980007e7e00ccfe01fdfffffff0f9e601fffff000ffc1fe03f3fc07e7fffffffc00000667fff00ffffff800000ffcdfe003306c3fffffe0000000380f039e1f00003fff800f19c6803df700780200
  | 5, 7 => 0x198361e666ffcccdb795ffffff000001e1fffc0380fff9fff3fffc07e7f8cc1b0ffffff800000ff198361ffffffcccdb794007fe5ff01fbfe03f7fc660d87999b6f3f3efe70fe000c0018000000000
  | 5, 8 => 0xffffffffffff0000000000601800f7dc01e38bcc6600019998033336de57fffffc3c1867fffff0319836180000000cdb60000000000f7dc000003cc00fff40003f80007f007fffffc000007fffff00
  | 5, 9 => 0x1ffff1ff83fcff01f9fe0007e00f0019fe00000fffffffffeff80000000701e073c3e79807fffffffffff80000cfffffe0030060200c595819b6f0800ffc1fe03f3fc07e7ff33e4f0ccc9219992400
  | 5, 10 => 0xffc0007ffb00fffe01ffc38000ff080000000003fffffe000003fffff81fcdfb7ff3f7de67ffffee03c0e787cf300ffc5f9ff8000fffe01ffe003fffffffffffffc0001200001ff83fc06c7f80fcff
  | 5, 11 => 0x3c9e00002400004801fc7ffefffffe00000003fffffffffff000000000cc1b0c031656666db00e67c9e00192433324863ff801f00fe0601fc000078ce3401efffc3c7179ffe0003333007fff00ca
  | 5, 12 => 0x3ff07f80fcff01f9fe000000ffffb6000003ffff003e01fc0003f81800000000000007f80000300300c0078e2f0f1c5e6007fe0ff01f9fe03f32bffffc1fffff3fff807f8f19c68000007878e2f3
  | 5, 13 => 0xf0f1c5e6000000f0f9e6000003f0660d87999b6f3336dfff33e070ccc9019992435e03c0e787cf300fffff9fffedffffff60000000398f238606490c0c921af0e6397fc20887871d00
  | 5, 14 => 0x3ff07f80fccc01f9fc00000000fe0600000000670dc79f9b6f3f36de50fe1f8c3ff87ff800003e03c0e7878f200fffff8007fff0001fe01fffc03ff003401fc0803f8100001ff83fc0767f80fcff
  | 5, 15 => 0x3fff8000ff0001fe01ff801f00fe0601fc0c00660d87999b6f30000010fe1f8cfcd967f8000370000000000000001fe01ffffffffffffe1e003cc660d87999b6fff36de58fffffc001ff8000ff00
  | 6, 0 => 0xe03c0e787cf300ffffe0007fe0ff01f9fe03f3f0660d87999b6c00000657fe007c00000007f0300e00c727f84110f0e3a19ffffffffffdc00000003ff0001fffc0333f807f0000000000007fffffff
  | 6, 1 => 0x1e338d007beef0000006300602c0cdb6019b6f20000000000003fffffff8fe1b0c3c1847f800003e03c0e79fdf700fffffa007fe0ff09fbfe03f3fc7fce3601efbbc3c7179fffe4fc03f93807f2700
  | 6, 2 => 0xe0300c787ce200ffc5f9ffffe0ff01f9fffff3fc660d860000033336de57fffffffffffff8000031fc3f187830c00000000007fe0fffffffe03f3fc000000000003ffffffff01e073c3e798078fefc
  | 6, 3 => 0xe03c0e787cf300cdfff9ccf93c333248666400d780f039e1f3cc03fffe47fe0003fff80666600ca0033807f8000ff01c1fe000000ffffe6000003ff80f039e1f34c03ffffe0cc1b0f33fede666dbca
  | 6, 4 => 0x1e3f8d787bfef0f1fdfe006018c0f9e601fbefe3ffce35ffffbbfff807f8fd9f6f33fffe666dbcaf9bf6fe666dbccffff95ff801f00fe0601fc0c03fffe3dfffffc000000000000000007f80000000
  | 6, 5 => 0x1999240000006a000000000000666490d7fffff5fffffbfffff7fff1fc7bc3fff807ffffcffffffe67ffffffffff7ffffffffffffe1e38803f8fffdfffffffffffff8fd9f6f3336dfe7efbca
  | 6, 6 => 0x3ff07f80fccc01b195ffffffffffffffff6ffffffffffffffff3f7dfd8cd9b6f33f7de67efbfafff38d7fffeef0f1c5e7fffffffffffe01e38bc066fd87f99bef3337fff0f1ffebfc07e7ff8feff
  | 6, 7 => 0x1e3ffd7ffbfeff01f9ffffffffffffff99fffffb80f039e1f3cc0336de4001e003c007800000000fffffffffbfefffffffffffffffff9fffffffffc7efff7fffffffff7ffff01e073c3e798078e2f0
  | 6, 8 => 0x33e06600fcfc01f1f7ffffffffffddffffffffffffffffff6fffffffffffffffffffffffffffcfffffffffffffffffffe0c812003020866000007feffbff9fffff3fffff801ffe3ffc7f7ff8feff
  | 6, 9 => 0xffffffffffffffcdfffe007fe0cc01b1fe03f32be6fdbe00000333fff800fd9f6f33fff80000000fe338d787feef0ffc5fe337fe3cccdb7ff9bff2bfffe3dfffffffffffff801ff83fc07e7800e0f3
  | 6, 10 => 0xffff6ffffffbffffffffffffffffffffffffff2bffffffffffffffff17ffffffffffffff87fffffe6400e00190000320001c07f1cf0f9ffe1ffffffffffffff9bfffffffffffffffff3f7dfffffffe
  | 6, 11 => 0xfffffffffffffff1fdfffffffffffff9ffffffffff0dbf99ff6f33fede50f1ffebffdff7878e2f3fff00c7fffe2ffffc5fff37edffcfdf600000003f8fe3c000003c3fff800cd9f0f3337ffe66fbfb
  | 6, 12 => 0xe00c02780411000e3a19ffe71afffe01ffff8bffe6fdbff9fbef3336de57ffffffffffff800e0f3000c707f80100f003819fffffcfffffffffffffc00fd81f803e33007e7f7f1fc7bc3ffff878e2f3
  | 6, 13 => 0x19bff1ffe6ffcccdb795ffffffcccdb7999b6f2bffffffffffffffffffffffffffffffffffffffffff3edfffffffffff7fe007800f0c9e6019bfff3ffffffffffffffffffff026090cc00001810404
  | 6, 14 => 0x1ffffffffffffffffffcfffffffffffffffffe7ffffffffffff9fffffffff9bffffffefffffffffe007f00f001f9e003f3fff8fe3de1fffc00000007f1fc7bc3e79f87ffffc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7fb7efc45493fcfdf6b1ffffffffffff55524e8e55ab41feadb3fd5b67ff55e97e82a49aaffff5cffffffffffffaaa927472ad5a0ff56d9feadb3ffaaf4bf41524d57fffae7fffffffffffd55493a3
  | 0, 1 => 0xffffffd55493fffffeb9fffffffffffffffffffdfedfbfbbfffff3f7dfdffffffeaaa49ffffff5ceabd2ff87cf355fffff9bed5b0fff6d9ffedb3fe55ffc1feaff3fd5fe7ff55e97fc3e79aafffffc
  | 0, 2 => 0x399767e666dbcccdb795ffd5b0aaa801fffdb171fedfbfbbfffff3f7dfdbf5bd7f57ffffa7efbfb80481011000003020809ffffffffffff55524e8ffffffffffffffffffffffffffffffffd55493a3
  | 0, 3 => 0x7fb7efeefffffcfdf7f62867005557d9e0a383cffffffffffffeaaa49d1b54a97c02a49805493001542d007830caa000007bed5b0fff6d9ffedb3fe55ffc1feaff3fd5fe7faf1144157db6787860f3
  | 0, 4 => 0x7fb7efeeffffecedb7d6fd6f5f55ffffe1f3cfcffffffffffffeaaa49d18000001555b6000000a36a800f80540300a806012ad5a0ff56d9feadb3ffffffff55524eaaa49807ff56c3fffb67fff6cff
  | 0, 5 => 0xffffffffffffffffffffffd5b0fffed9fffdb3ffffffff55524ffffffae755e97fc3e79aafffffc5e338d2afbeef0f1c5e6000000000000aaadb1737dfff5ffeffaaa849519ccbb3f3336dc4449382
  | 0, 6 => 0x956ad07fab6cff56d9ffd57a5ff0f9e601524e8255ffc1540243fd5fe2e7fffffffffffd55493a3df6ad87ffb6cfff6d9feff6fdfddffff51524e8ffffffffffffffffffff904a93c0024980049300
  | 0, 7 => 0xffffffffffffffffffffbefff0fff7f9ffeff3ff19a260666490ccc921af55e97fc3e79aafffffc956ad07fab6caa000146002a4f5557fe00024e8d788a20abedb28280051cabde83fd5f67fabecff
  | 0, 8 => 0xeabd2fd0549300a92600ff6fdfddffff51524e8ca2549f01124d1336da44abff83fd5fe7fabfcffbdfff7d54493ffdffeb9ffd5b0fffed9fffdb3fd788a20abedb3c3c3079ffffffeaaa49ffffff5c
  | 0, 9 => 0xffffffffffffaaa927477bffefffdfff55124e8ca2549f81934d1336de40aa16817d5b6550000a35e22882afb6cf0f0c1e72ad5a0aa0001feadb173fffffffffffeaaa49d19ccbb3e22249e666db48
  | 0, 10 => 0x5e338d2afbeea0a10547d55010a0a800abfdb173fffffffffffeaaa49d1cabde83fd5f67fabecff0000002aab6c5556d9ffffd5b0fffed9fffdb3fce65d9f999b6f3336de54014003c14302aab6cfc
  | 0, 11 => 0x957ff07fabfcff57f9ff7bffefffdfffffbffffe55ffc1feaff3fd5fe7fffffffffffffd55493a3ffead87fff6cfffed9fe732ecfcccdb7999b6f2bfffffffffffeaaa49d1f554043c3e302aff6cfc
  | 0, 12 => 0xeabd2ff87cf355fffff92affe0ff57f9feaff3ffffffff55524ffffffae4abff83fd5fe550090a334b382aaafedf059c3e6bc671055f7d9e1e383cfffffff55524ffffffae7ff56c3fffb6555400a3
  | 0, 13 => 0x5556d8b97bffefffdfffffbfffffffffff55524ffffffae7fffffffffffd55493a35e338d2afbeef0f1c5e7d57a5ff0f9e6abfffff178ce34abefbbc3c7179cabff83fd5fe7fabfcff
  | 0, 14 => 0xa1cc72d504110f0e3a18bc451055f6d9ebedb3ffaaf4bfe1f3cd57ffffe1ccbb3f3336de666dbcaffffffd55493fffffeb943baefaa09261e1e7c33fffffffffffffffffff9ccbb3e22249c4449300
  | 0, 15 => 0xffffffd55493fffffeb9007a40f051e0aaaff3f178ce34abefbbc3c71799ccbb3f3336de666dbca5e338d005082f0f1c4a0bc671a55f7dde1e38bcce65d9f999b6f3336de50000001555b6000000a3
  | 1, 0 => 0x3dd7f7e7e7dfaa892707ffd5b0fffed9fffdb3ffaaf4bfe1f3cd57ffffe7fffffeaaa49ffffff5c4a310d2878e250f1c5e0512a4fc0c9a6899b6f23ffab61fffdb3fffb67fffffffeaaa49ffffff5c
  | 1, 1 => 0x6a800f80540355fedeb92affe0aa0121feaff172f7ffdfffbfffff7ffffffffffeaaa49ffffff5ca8bd27f86cf355dffff8bc451055f6d9e1e183cfaaf4bfc1d34d57fffee3fe16fc3eb87d5540303
  | 1, 2 => 0xffffffffffffffffffff2affe0ff57f9feaff3fdaa003e01500c02a01802f19c6957df77878e2f3399767e666dbcccdb794512a4fc0c9a601124e01788a20abedb3c3c30798aa16803c18655000003
  | 1, 3 => 0xffffffffffffffffffffd57a5ff0f9e6abfffff0e65d9f91934f3336de47ff56c3fffb67fff6cff5e338d2afbeef0f1c5e72affe0ff57f9feaff3fdfadebfabffffd3f7dfdf55e97fc3e79aafffffc
  | 1, 4 => 0xffffffffffffaaa92747d57a5fa0a926abfffd70e65d9f999b6f3336de57fffffffffffffffffffffffffffffffffffffffffd5b0fffed9fffdb3fffffffffffffeaaa49d19ccbb3f3336de666dbca
  | 1, 5 => 0x1527800093000126014398efaa08261e1c7c33ffab61fffdb3fffb67f8000001555b6000000a3ffffffd55493fffffeb9befffaaaa125ffeff973fffffffffffffffffffbfe16fc3eb87d5540303
  | 1, 6 => 0x4a310d00508250f1c4a02a85a00f0619feadb17ce65d9f999b6f3336de52f19c4157df6505080a3bdfff7ffefffffdfffffd57a5ff0f9e6abfffff1fedfbfbbfffff3f7dfd800a93c00049aaabff5c
  | 1, 7 => 0x20952780049300092601befffafff7fdffeffbfdfedfbf11524ff3f7dac0aa168169430550000a0399767e666db88892704d5085f00a82601504c03ffab61fffdb2aaa0051af1144157db6787860f3
  | 1, 8 => 0x5556d8b9d57a5ff0f9e6abfffff3aaf4bfe1f3cd57ffffe6fbdeebffdf77ffbeeffeabd2ff87cf355fffff97bffefffdfffffbffffca2549e01124c02249803fdbf7f77ffffc7cf3f3
  | 1, 9 => 0x5f73dd2ffbeefaf1c5e6732ecfcccdb7999b6f2baaf4bfe1f3cd57ffffe7ffdeeaaaa417fffee5cbdfff7f766dbffdfffbd2affe0ff57f9feaff3fd78ce34abefbbc3c7179fffffffebe79d55493a0
  | 1, 10 => 0xffead87fff6cfffed9fe7bafef8a8927dd9b6d23fffffffffffeaaa49d1f55e97fc3e79aafffffcffffffffffffaaa92746d5001f00a806abfdbd73aaf4bf4b5e7d57fffafffffffffffffffffffff
  | 1, 11 => 0x2aab6c5556d9ff007a40f051e0aaaff3f1788a20abedb3d7db67f8aabfbc3c1cfd5009303df7ffd7ffbfefff7fdff845010303040226490d3ffab61fffdb3fffb67fc0240808800001810404
  | 1, 12 => 0x5e22882afb6ce0e081c6bc451055f6d9e1e183ce55ffc1feaff3fd5fe7ff55e943c3e782afffcfca1dd77d504930a092600bc671055f7d9e1e383cfffab61fffdb3fffb67f9ccbb3f3336de666dbca
  | 1, 13 => 0x3dd7f7e7e7dfeecdb7962a85a00f06195400000c00549eaaaffc00049d18000000000002aab6c5c399767e666db88892705ffd5b0aaa80155500003fffffffffffffffffffffffffeaaa49ffffff5c
  | 1, 14 => 0x5e22882afb6cf0f0c1e60000005556d80000028faaf4bfebfffd57ffffff55e97fc3e79aafffffc5e26aaaafb7df0f0e3e6bc671a55f7dd41420a8f19a260444000ccc920a4abff83fd5fe7fabfcff
  | 1, 15 => 0x399767e666db88892704d56a5fd0f9e6a9fbefe0e65d9f999b6f3336de52f19c4157df67878e0f3fffffffffffffffffffebc671a55f7dde1e38bcce65d9f999b6f23269e1144a93f577ffa266dbeb
  | 2, 0 => 0xffead8555400fffed8b8732ecfcccdb711124e0a55ab41feadb3fd5b67ffffffc2aaa487ffffc5c00152780009300012600bc671a55f7dde1e38bcfffab61fffdb3fffb67f9ccbb3f3336deeefffde
  | 2, 1 => 0x399767e666dbcccdb795fffffffffffff5f3cfcf19a2606664908880010ffffffffffffd55493a35e338d2afbeef0f1c5e7ffd5b0faf8c1fffdb3f3aaf4bf41524d57fffae7554043c3e302aff6cfc
  | 2, 2 => 0xb9bf67fe6efbdddffffc732ecfdddfff999b6fad78ce34abefba82841518000000000002aab6c5cdf7ffd7ffbfefff7fdfebc671a55f7dd41420a8daa003e01500c02a01800aa16803c18655000003
  | 2, 3 => 0x957ff07fabfcff57f9fe512a4fc0c9a6899b6f21788a20abedb3c3c3079ffffffeaaa49ffffff5c5e338d2afbeef0f1c5e6712e4fc4cdb7899b6f292dc574b5e3896bc71787ff56c3fffb67fff6cff
  | 2, 4 => 0xbdead07fef6cffded9ffffd5b0fffed9fffdb3ffaaf4bfe1f3cd57ffffe0aa16803c1867fab6c5feabd2ff87cf355fffff8bc671055f7d9e1e383cd78ce34abefba969c757b54007d57fb7805403a3
  | 2, 5 => 0x399767e666dbc8c9a784002a4f00012600024c037dfff5ffeffbebc79799ccbb3f3336dc44493820000000000005556d8b92affe0ff57f95402428c000000000001555b62e50e6396a8208afaf7d5c
  | 2, 6 => 0x6a952800549000a92000bc671055f7d9e1e383cfffffff55524ffffffae2f19c68028417878e25042000800100000200001ffd5b0fffed9fffdb3fce65d9f11124f3336da42f19c6957df7505082a3
  | 2, 7 => 0x5e338d2afbeef0f1c5e7d57a5fe0e9a6abffff7178ce20abefb3c3c7079cabff83fd5fe7fabfcffeabd2ff87cf300a92740732ecf888927999b6d2255ffc1feaff3fd5fe7fffffffeaaa49ffffff5c
  | 2, 8 => 0x6a800f80540300a806002aafef0f073f54024c0ffffffff5f3cfffffffe7fffffeaaa49d5549300a1cc72d504110f0e3a18bc671a55f7dd41420a8d78ce34abefbb8386171f55e97e82a49aaffff5c
  | 2, 9 => 0x389727e266dbc4cdb795fff7baffffddffffbbfc00549e00024c0004980354007d57fb7805403a3956ad7ffab6fff56dffebc671a55f7dde1e38bce55ffc1feaff3fd5fe7fbfd164377fb67e7e68fb
  | 2, 10 => 0xbdfff7ffefffeecdb7d7007a40a00120aaaff17178ce20abefb3c3c7079800a93c00049aaabff5c20800280040100080201ffffffaaa927f5f3cd40550b40140002a8000007ffffc3ffffe555490a3
  | 2, 11 => 0x957ff7ffabffff57fffffff7b0ffffd9ffffb3fffffffffffffffffffff944a93f03269aaefffdcfffffff776dbaaa92705ffd5bffffedffffdbffdaa002001500002a00002f1bd7d57dfff878f3f3
  | 2, 12 => 0xa1cc72d504110e0c32100000005556d80000028c550b401e0c32a800001800a90000048000090003dd7f7e7e7dfeecdb797fffffffffffffffffffe8731cb54104428208807f5fd7fd7ffffaffffff
  | 2, 13 => 0xffffffffffffffffffffffd5b0fffed9fffdb3fd78deb4abeffbc3c7979944a93f03269a266dbc8ffffffd55493fffffeb9fffffffffffffffffffd78ce34abefbb8386171fff56c3fffb67fff6cff
  | 2, 14 => 0xffead87fff6cfffed9febc671a55f7ddebefbbfce65d9fbbbfff3336df5af19c6957df77afbeeffa1cc72d504110f0e3a19d57a5ff0f9e6abfffff0e65d9f9b9f7f3336de5ffffffffffffffffffff
  | 2, 15 => 0xfffffffd7cf3fffffff9ffffffffffffffffffff19a260666490ccc921acabff83fd5fe7fabfcff00152780009300012600bc671a55f7dde1e38bcffffffffffffffffffffffffffffffffffffffff
  | 3, 0 => 0xffffffd55493fffffeb9ffffffffffff55524e8ffffffffffffffffffffcabde83fd5f67fabecff5e37afaafbffa0a12746732ecf8c8d37999b6d28550b401e0c32a800001f55e97fc3e79aafffffc
  | 3, 1 => 0x6a800f80540300a806014390a0aa08001e1c303328f4b5e1e3c957dff7e6fbffc3ffdfe7ffbfcffffffffd55493fffffeb8512a4fd0d9e6899b6fa3fafebfebffffd7ffffff55e97fc3e79aafffffc
  | 3, 2 => 0x110500008200010400bc6f5f55f7ffebeffffdaa003e01500c02a01800aa16803c186550000030000002aab6c000001467bafefdfdfffdd9b6faf08a0206060800080010755e97fc3e79aafffffc
  | 3, 3 => 0xbdfff7ffefffaa892747d57a5ff0f9e6abfffff3ffffe1fffff3ffffe7fffffffffffffffffffff957ff07fabfcff57f9fffffffffffffff5f3cfce55ffdffeaffffd5fffffffffffebe79fffffffc
  | 3, 4 => 0xffead87fff6cfffed9fed5001f00a80601500c03fffffffffffeaaa49d1af1146957db7787862f35f73dd2ffbeefaf1c5e62805000506194000000ffffffffffffffffffffcabff83fd5fe7fabfcff
  | 3, 5 => 0x15278000930001260184501020200022649053fffffffffffffffffffcabff83fd5fe7fabfcffffffffd55493fffffeb9fff7baffffddffffbbfc00549e00024c00049807fffffffffffffffffff
  | 3, 6 => 0x399767e666dbdddfffbdffffffaaa927fffffd70e65d9f999b6f777ffef1eebfbf3f3eff766dbcbeabd2ff87cf355fffff80000005556d80000028fffffffffffffffffffff55e97fc3e79aafffffc
  | 3, 7 => 0xeabd2ff87cf355fffff92affe0fa51e1feaff3f000549e00024c0004980144a93f1336da266dbcaa1c8505504005f5ed8b8732ecfdddfffbbbfffffaaf4bfe1f3cd57ffffe0000000000002aab6c5c
  | 3, 8 => 0xc6689819182033324868d5001f00a80601500c03ffab61fffdb3fffb67f9ccbb3e22249eeefff5c1542d007830caa000007ffd5b0fffed9fffdb3ffffffff5f5e7ffffffafd0e6396a820887871d0c
  | 3, 9 => 0xfffff87ffffcfffff9fe002a4f00012600024c0178ce34abefbbc3c7179af19c6957df77afbeeff000000000000000000014398e5aa08221e1c743255ffd5feaffbfd5ff7f944a93f03269aaefffdc
  | 3, 10 => 0x3db7e7eeeffffcddf7f6732ecfcccdb711124e0bffffffffffffffffffffffffffffffffffffffffbbf6ffe7efbddfffffdd55010f0f8c00150028319a260666490ccc921ae3344c0ccc9219992435
  | 3, 11 => 0xffffffd55493fffffeb82a85a00f06195400000fffffff55524ffffffae354007c02a01805403000140500500000a0000012affe0ff57f9feaff3fd78ce34abefbbc3c7179af19c6957df77afbeeff
  | 3, 12 => 0x399767c44493dddffeb9ffffffffffffdddb6fad78ce34abefbbd7df77f9ccbb3f3336de666dbcaffead87fff6cfffed9fe0000005556d80000028e55ffc1feaff3fd5fe7f9ccbb3f3336de666dbca
  | 3, 13 => 0x5e37afaafbffa0a12747ffd5b0fffed9fffdb3ffffab61fffdb3fffb67f9ccbb3f3336de666dbcac6689811100022200000bc671a55f7dde1e38bcfffffffffffffbbb6df5f55e97fc3e79aafffffc
  | 3, 14 => 0x399767e666dbdddfffbdffd5b0fffed9fffdb3ffaaf4bf41524d57fffae6fbffebffdff555092a300152780009300012600bc671a55f7dde1e38bcf7dab61ffedb3ffdb67fffffffffffffd55493a3
  | 3, 15 => 0xffffffffffffffffffffffffffffffff55524e8fffab61fffdb3fffb67fcabff83fd5fe7fabfcffffffffffffffaaa927460008450000220000440178debeabefffc3c79f9ffffffeaaa49ffffff5c
  | 4, 0 => 0xffead87fff6cfffed9ff4398e0aa08201e1c7030e65d9f999b6f7377ded6fb56c3ffdb67ffb6cffffffffffffffffffffffffd5b0fffed9fffdb3fd78debeabefffc3c79f9fff56c3fffb67d7c60f3
  | 4, 1 => 0xeabd2fd0549355fffeb8732ecf888927999b6d20e65d9f999b6f3336de57ff56c3fffb67fff6cff5e37afaafbfff0f1e7e67bafefcfcfbfdd9b6f2ffffffffffffffffffff9ccbb3f3336de666dbca
  | 4, 2 => 0x5556d8b8512a4fc0c9a6899b6f23ffffff55524ffffffae7fffffeaaa49f776db48eabd2ffaffff55ffffffd57a5ff0f9e6abfffff3ffffff55524ffffffae1ccbb3f3336deeefffde
  | 4, 3 => 0xfffffffffffffffffffffffffffaf9e7fffffff3fffffffffffeaaa49d18a11401555b6782860f3ffffffffffffaaa92747bef7bafff7ddffefbbfe55ffc1540242a80480000000000000002830c0c
  | 4, 4 => 0xffead87fff6cfffed9fe732ecf888927999b6d23aaf4bfe1f3cd57ffffe63344c0ccc92191820313dd7f7e766dbeecdb7947bafef8f8f3fdd9b6d2faaf4bfe1f3cd57ffffe7fffffeaaa49ffffff5c
  | 4, 5 => 0xfffff87ffffcfffff9fe732ecfcccdb711124e0baaf4bfe1f3cd57ffffe7ffffffebe79fffffffcffead87fff6cfffed9ff2affe0ff57f9feaff3fd78ce34abefbbc3c7179f55e97fc3e79aafffffc
  | 4, 6 => 0x5e338faafbeff0f1c7e7ffffffaaa927fffffd72f7ffdf55124fff7ffae1ccbb3f777ffe666dbeb957ff07fabfcff57f9fe0000000000000000000178ce34abefba82841518000001555b6000000a3
  | 4, 7 => 0xfffffffffffffffffffffffffffaf9e7fffffff0550b401e0c32a800001fffdeebffff7555482a36a800f80540300a80600002a4f00012600024c03faaa21ebfdb3d7fb67f9ccbb3f3336de666dbca
  | 4, 8 => 0xffffffd55493fffffeb8732ecf888927999b6d2319a260666490ccc921af55e97e82a49aaffff5ceabd2ffaffff55fffffe00000000000000000000000000aaadb00000051cabffbffd5ffffabffff
  | 4, 9 => 0x957ff07fabfcff57f9ff4398e5aa08221e1c743255ffc1feaff3fd5fe7ff55e97fc3e79aafffffca1cc72d504110f0e3a18002a4f00012600024c03fffffffffffeaaa49d1d0e6396a820887871d0c
  | 4, 10 => 0xeabd2ff87cf355fffff8bc671a55f7dde1e38bcffffffffffffffffffffffffffffffffd55493a33dd7f7e7e7dfffdfffbfbc7f5af5f7fdebeffbffffab61fffdb3fffb67fcabff83fd5fe7fabfcff
  | 4, 11 => 0x2aab6c00000147ffffffffffff55524e8dface3eabffbfc3e71f9a50006802801005002006a800f80540300a80600732ecf888927999b6d20000000000001555b62e7ffffc3ffffe7ffffcff
  | 4, 12 => 0xeabd2ffaffff55ffffffffd5b0fffed9fffdb3ffffab61fffdb3fffb67fcabff83fd5fe7fabfcff399767e666dbcccdb795d57a5ff0f9e6abfffff0550b401e0c32a800001ffffffffffffffffffff
  | 4, 13 => 0x2830c00000006512a4fc0c9a6899b6f2255ffdffeaffffd5ffffcabff83fd5fe7fabfcffeabd2ff87cf355fffff9bed5b0fff6d9ffedb3ffffab61fffdb3fffb67f8aa16803c18655000003
  | 4, 14 => 0x957bd07fabecff57d9ff2ad5a0ff56d9feadb3fc000000000001555b62e0aa16803c18655000003eabd2ff87cf355fffff9ffffffffffff55524e8fffab61fffdb3fffb67ffff56c3fffb67fff6cff
  | 4, 15 => 0x3dd7f7e7e7dfaa8927074398e5aa08221e1c7430e65d9f999b6f3336de57fffffffffffd55493a3ffffffffffffffffffffffffffffffff55524e8fffab61fffdb3fffb67fcab5683fd5b67fab6cff
  | 5, 0 => 0x2aab6c00000146732ecfdddfff999b6fac82000a00100400200804abff83fd5fe7fabfcff289527e064d344cdb791ffffffaaa927fffffd728731cb5410443c38e860000001555b6000000a3
  | 5, 1 => 0x1542d0070208aa000005ffd5b5fffedbfffdb7ffffffffdddb6ffffffef0aa16803c18655000003ffffffd55493fffffeb87b2fcfcdcfbfd99b6f2fffffff55524ffffffae144a93f03269a266dbc8
  | 5, 2 => 0x152780009300012600512a4fc0c9a6899b6f23ffab61fffdb3fffb67fff5fd7fd7ffffaffffff00000000000000000001ffffffaaa927fffffd73aaf4bfebfffd57ffffffffffc3ffffe7ffffcff
  | 5, 3 => 0xfffffff776dbffffffbdffffffaaa927fffffd7319a260666490ccc921aaf19c6957df77878e2f30000000000005556d8b8732ecfdcddf7999b6fa800001e00000c00001807fffffffffffd55493a3
  | 5, 4 => 0xffffffd55493fffffeb92affe0ff57f9feaff3fffffffffffffeaaa49d1af19c6957df77878e2f3ffffffffffffaaa92746d5001f00a80601500c03fffffff5f3cfffffffe2f19c6957df778f9e6f7
  | 5, 5 => 0x2aab6c00000147ffffffaaa927fffffd70a2549f81934d1336de40000000000002aab6c5c957ff07fabfcff57f9fe000000000000aaadb17255ffc1feaff3fd5fe7faf19c6957df7505082a3
  | 5, 6 => 0xfbaa487e7e68ddfed9fdfffffffaf9e7fffffff255ffc1feaff3fd5fe7fffffffeaaa49ffffff5cffffffd55493fffffeb8732ecfdddfff11124e8faaf4bfe1f3cd57ffffe2f19c6957df7505082a3
  | 5, 7 => 0x399767e666dbcccdb795ffffffaaa927fffffd73fffffffffffffffffff9ccbb3f777ffc44493a3399767eeefffcccdb7d72affe5ff57fbfeaff7fce65d9f999b6f373efe700000000000000000000
  | 5, 8 => 0xffffffffffffaaa9274694621a55f7dca1e38bcce65d9f999b6f3336de57fffffebebcfffffff5f399767c44493cccdb6900000005556d80000028c00549400024800049007fffffeaaa49ffffff5c
  | 5, 9 => 0x957ff07fabfcff57f9fe2a85a00f06195400000ffffffffffffeaaa49d1f55e97fc3e79aafffffcffffffd55493fffffeb8712e4fc4cdb7899b6f2a55ffc1feaff3fd5fe7fe3344c0ccc9219992435
  | 5, 10 => 0xffead87fff6cfffed9ff4390a0aa080014100003ffffff55524ffffffae7ddfb7ff3f7deefffffeeabd2ff87cf355fffff9ffd5b0fffed9fffdb3fffffffffffffeaaa49d1cabff83fd5fe7fabfcff
  | 5, 11 => 0x1ffffffffffff55524e8ffffffffffffeaaa49d19ccbb3f3336de666dbcac668981999243332486ad5001f00a80601500c0178ce34abefbbc3c7179fff56c3bbb247fff6cde
  | 5, 12 => 0x957ff07fabfcff57f9fe0000005556d80000028daa003e01500c02a0180000000000000000000005e338d2afbeef0f1c5e72affe0ff57f9feaff3ffffffe1fffff3ffffe7faf19c6957df77878e2f3
  | 5, 13 => 0x5050c0a00000005050c000000280e65d9f999b6f3336de563344c0ccc9219992435eabd2ff87cf355fffff9ffffffffffff55524e8f18a220626490c4c921ad0e6396a820887871d0c
  | 5, 14 => 0x957ff07fabfcff57f9fe00000000000000000000e75ddf9d9b6f3b36de50aa16803c18655000003eabd2ff87cf355fffff8002a4f00012600024c01aa003401500802a01004abff83fd5fe7fabfcff
  | 5, 15 => 0x152780009300012600d5001f00a80601500c00e65d9f999b6e22249c10aa16807c5965500002300000000000000000001fffffffffffff5f3cfcce65d9f999b6f3336de5000a93c0004980009300
  | 6, 0 => 0xeabd2ff87cf355fffff92affe0ff57f9feaff3fce65d9f999b6e22249c1354007c02a0180540300a1cc72d504110f0e3a19ffffffffffff55524e8fffab61fffdb3fffb67f8000000000002aab6c5c
  | 6, 1 => 0x5e338d2afbeea0a10546712e4fc4cdb7899b6f28000000000001555b62e0aa16803c18655000003eabd2ff8fdf755fffffb2affe0ff57f9feaff3fd78ce34abefbbc3c7179b54007c02a0180540300
  | 6, 2 => 0xeab90d787ce255ffddf9fffff0fffff9fffff3fce65d9f11124f3336da47fffffffffffd55493a31542d007830caa0000072affe0ff57f9feaff3fc000000000001555b62e755e97fc3e79aafffffc
  | 6, 3 => 0xeabd2ff87cf355fffff98cd130333248666490d7aaf4bfe1f3cd57ffffe7ff56c3fffb6777648eb957bd07fabecff57d9fe0000005556d80000028faaf4bfe1f3cd57ffffe1ccbb3f3336de666dbca
  | 6, 4 => 0xde3fad7afbfef5f7fdfed56a5fd0f9e6a9fbefe3ffef75ffffbbffff77fbfdbf7f77ffff676dbebfbbf6ff676dbddffffbcd5001f00a80601500c03fffffffffffeaaa49d180000000000000000000
  | 6, 5 => 0x889240000004200000000000022249053fffff5fffffbfffff7fff5fd7fd7ffffafffffffffffffffffffffffffffffffffffffff5f3cfcffffffffffffffffffffbfdbf7f33b6dfe7efbda
  | 6, 6 => 0x957ff07fabfcee45b1d7fffffffffffffffffffffffffffffffffbf7dfdbddbb7f73f7dee7efbfafffbdd7fffeefaf9c5e7fffffffffffff5f3cfcee6fd9ff9bbef777ffff6fbffebffdff7ffbfeff
  | 6, 7 => 0xdf7ffd7ffbfefff7fdffffffffffffffffffffffaaf4bfe1f3cd13b6df4401e903c1478000090a0ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff55e97fc3e79a87cf3f0
  | 6, 8 => 0x1537e06eabfcfc55f1f7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe08812003020844000007feffbffbfffff7fffffefbffebffdff7ffbfeff
  | 6, 9 => 0xffffffffffffffffffff2affe0ee45b1feaff37beefdbf51524f77fffae3fdbf7f77fffd45493a3febb8d7affeef5ffddff7bffefeecdb7ffbfff7bfffffffffffffffffffcabff83fd5fe7d28f0f3
  | 6, 10 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff42000800100000200001fd7f5ff5ffffebfffffffffffffffffffffffffffffffffbf7dfffffffe
  | 6, 11 => 0xfffffffffffffffffffffffffffffffffffffffdee5dbf99db6f33b6de56fbffebffdff7d78f2f3fffbdd7fffeeffffddfff77edffcfdf711524e8bfafebf41524fd7fffae1edbf3f777fffe6efbfb
  | 6, 12 => 0xa08c22d00411050e3a19fff7baffffddffffbbffeefdbff9fbef33b6df57ffffffffffffd7cf3f3814c705500100f063819fffffffffffffffffffe44fd81f8abe3755fe7f7f5fd7fd7ffff87cf3f3
  | 6, 13 => 0xbdfff7ffefffeecdb7d7ffffffeeedb7dddb6f2bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffff517a4ff0d9e6abbffff3fffffffffffffffffffc0240808800001810404
  | 6, 14 => 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff287f40f557f9eaaff3fffafebfebfffe82a49d1ff5fd7fc3e79fafffffc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 79 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 79 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 887 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 887 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 887 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 887 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 10 0) :: stateWiresD n (ids >>> 10)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 10 0) :: stateWiresS n (ids >>> 10)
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
  | 6 => 105
  | 7 => 579
  | 8 => 323
  | 9 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0x8f0c96848e506bb58d3def278b29982e8a3d4492895185068812c7b084a32c7484903f5f83be50c9821ab95a7cf82c187a8902437a887d987a3859a67932053277e4c4577737982373a598437277d5486fb92e226f181d2f6e1556f96b2bb30e645b73705ec15b5259f8d972598ee60f51b69f644f395bcc4e59c1634d8badcf4aed216149ca3ab3483385d7445c918a42491fba3f1eecde3e4188fc3d83c0b43bc73ba93b46e0e337f5fb6e36fdd85430eebbd8307e14ae2f7127be2b47b18227b3b381250b503f23e4ab4a21f477661e2999cc1e13d5eb1cdaf0911769d64013d5a2bc1002b4b40dbc6a100da3112305f582d104becb9e048b7de900dc00c5
  | 6, 1 => 0xfd64c110f5ed4f63f1dd56d2ef4c1a07ed11cee2e7da98eee37095e1e013b1afdedcfa7cdeca413fdeb6c65bddb3cb2dd9efb407d6349bb5d3bc8a5bd3b41ce2d1cefe1acede042cc75ac698c3623d29c30401abbf93df59be8c5f4fbe5d2826bd4fa6e4aeff8090aec636e7a6122dafa5d3e692a5bbb6eea31f8dcaa225c38ea08313dc9a5c06dd98bc2c9d9846e5fc9763877b966f9cbc959aff4494c45a7d92f900a5
  | 7, 0 => 0x1935201218c41f8318780cfb17d0b1b817c643f81729d0d816d9da4615decb0814c20e4a13fb9da313f7d32513f1825713b0044512e1a7ed1268610c12344f221221086011ed677b11bfdf70115423db10b3a9d90fd0eae90f3ad1d20d3721ed0c7697f70c3bfefa0c1a8ae60bb963950b20270b0ae507220ac65b250a6e173a0a4627ff0a05ad6409f8f831093c1ffd09380fd408c240fe083b5b85079798d6078e7200077c039807783f85074f5184071be391069f90bd0681b6bf05adbcb60508f76c04efe59204e6f83804bc783904b784ae048b09aa0469870f03ccfee403a207df039d8bc802df34f902dd72760285c8da02364a0800ddacaa00d8554d
  | 7, 1 => 0x330fd5ca3293c93d32607e9c31e7888831e42914313a5c5430cc821c309f5c5330166e862fab20bf2f2ce4cc2e5e87332e51cea52df7d7e62dc2dfc42dc2b55f2d964cd22d457aa52d3c4e342be875e42ba14e5f2b6264c42a9d14172a7f57d229d8b8d129bbf253296f7d6828f77bf6287f38ec283e128928181b2a27b71d74278a8ea8278a5c5027658a0526cf67d326bde4b625b728c225b09a14254d36b0252e773f2520698c24e08d72249f76b323d66c01237cdf7522b3a1fa220049b521e0260021d7fe3c21aab8b821811b9d20e5525020daacc31f88a60e1ea28bb81e0615001de9b2d51dd37b561d5ce7251c9b82401a7d1fc81a44a1e4197d745f
  | 7, 2 => 0x4ef096c14ddd2f934d44255d4c76b6584bf6ce9c4bf172314be2eb4c4b65898a4b0369744adab48d4a1cc89e4982a83a495f0b0c490f5ab548eba98648d1af47487a726248532fe6483386db471f10cd45744023454c2420452c5c5f4424224d43f0a5d143c02be1437dc4424354493742281bed42158be1411cef8640e9057b4062af313fcc8e133fa462ac3ea5f0a53e87bd2c3e2400eb3e06d4c33da1925e3d7fd1de3d79f0be3d459d153c1d7d8b3b7ba0d23ac8ab9f3aa6996f3a7ddcbe3a13611739b58883390fc926390698d9386f56873757743e36faf04936e9b4de348bc674348b41c9347febe2343e2e1c341521d833e5cd2933d354383334c963
  | 7, 3 => 0x6bfb4b7e6a77f3216a7398016a061bbb69352f2a690244c16889e0736770f1946769073666afd555668d86cd65cee4de6534f21a653473be640b0b2163e67dd563e0daa363794d0762e1516562ccf2c460f4b7005fd6aac35fc444005fbe7b1f5f4ccf1d5f24a6265f16acb45f0aed525d8b50955d6d78185d2738d75d2251fb5c37febe5c2887bf5c19f3645bea40a25bd210fe5bb265c85b5bdba75ab41cee5aa9b1995a85d80d5991bd9f5991b0c859810df759775ad458ff5b21577cac46566cd1dc54b9a3ca53f4d42853d69f4a53877f1852bef0ce5249aa2d51b27c0b51664bac5165e34b508cb812507260ed4f9dc3754f794c924f3dc68f4f29e0d1
  | 7, 4 => 0x87e5582a86a6bff6868e905286394e95860986fd8561294c85325e8684f45e3c846045eb8422344c83d55b4e83b5fb248338b34d82c7909582bdd06b82af60f1829bc4ac818078c3815d8ac98114bdd58031dae5800163fe7f98ff3b7f7740317f34ac6f7f19460a7f16c98d7dfe23147ddf8e827d65015a7c35fc257b694c667b6057077a7d51517a53602b7a4dbe1a79f6d0847996a38a7843119678273e6277dab3ce779c153b764e4dc37542fefd74fa5bd4744b2fc6740f871772f059f372c5d4397265fc27722f1a607218cc597212f91971b9222870f2bb846e748d076def1a866d9071996d3548756d25bd346d0f56f16cd6c8606caaddd26c4c33a6
  | 7, 5 => 0xa1dd5d1fa144e972a11191f4a0d8e4b1a0b572eaa0aa0458a00a0aa49f586b5d9f22ad409ee8402f9e3937269d8adec59d735a129d693aad9cb6c4159c975c789c6c5b109c542b6c9a9a9c9d9a3a2cdd9a1675e0999e74a498d5e95c98cd057098b731ef97b68f5e97acbdb1973c9ebe96d95f65960e62e5956f33f7940676a093f278389117501e90c31ddf90a7af9c9085ce4d9066cae390375fe6901edd428ff1716e8faa386b8f9cdb348e40b9f28e2cdb3d8e1b7a948db6e1138da15e9c8d6196138cd699228c5bedf68bd1c24b8b4205528afb01f28a6c67b389aeb17089a815928955c37588f3d1a288e0c85d88a6a1d48899a3e9882df26787e64047
  | 7, 6 => 0xc257be03c1816788c11c134cc07bc497c03691f8bff84702bf9f569dbe8e421abd0f724abbacd4a2badec4f6ba28122bb98de3f4b89c9b0fb883a0bab7dca10fb7599c14b678c9cab6223002b5f12616b5c738d6b5c72fceb5a40fa5b590f1f0b40281c5b3a760c3b398956eb2de4f3db2ab3aa7b2a1d77eb288bb04b1e492b9b14d27d4b1209a82b0471829b03607c1b01f7f16aff01394afb0dd90af18598aaec2a81daec08c48ae532b4aae42d19aada54cd5ac52b293abe01b03abd1ae2fab658904aac1d3c5aa5256f7a9430d46a84c7657a7f3b0e2a7d3d57ba7a52599a7149313a7017182a5b70c88a4e9eed6a46037bda3f4557ba2e7a993a249654b
  | 7, 7 => 0xe3d1af63e30f56ece24d3f82e1b677b2e15e0b92e13c0a65e123dac1e11b01c6df5e8ecfdf0e1470dde76f7bdc48edbadc3ecb7bdc2f9540dc1e7956db89aee9db80ec10db640746db126aabdb125583dafedc54dac79d07da600f6bda208f12d9fb055ad82c5dfdd7eff94dd7d4ee3dd7c9d0fdd6ddb4c2d6bf8ec1d69e9c4fd5411c2fd53a5323d4f9c91cd4a27a0dd4a25d6ad43ff3dcd2b03036d1f036bad16c9a71ced100d5cdd866edcdd59e19ccf611f9cc76e58bcb30ed25ca0578e5ca00c76cc9ebfcccc9c41893c994b0ecc8677298c7bf2e41c7a5d554c6ebced0c65511a7c62dc337c57678aac4a68e92c45af3f8c439c78cc3d239f0c2a5a972
  | 7, 8 => 0xffd52eb8ffa51c9eff6babe3fefc7330fdb3b671fd5d2f32fcef2995fcd4e632fc4be3ebfbdf11d5fbc218b3fba17b77fb762a92fb48ea22fb1d43cff921b10ff8444d2df72cb833f67a3747f5c9ffdaf5aa601df55246cef54c801ef53ae9b1f4df953bf4c76597f4a87c20f45f127bf4182a96f323f456f29d48ebf1009c85f0efa983f0c94cbff0af8180f0806e1df014d348efc8a02fefb97255eea400fdee5922bdee232b98ed143264ec95637bec3446d8ebf8487beb693e5beb5b6847eaf18009eab87239ea86bbddea80d8dfe973ebefe875cb50e804970ae772088ce6d02b6de5fdd998e5df0074e59e1bbbe54a75b3e4cb9d88e45009ede42b15fc
  | 7, 9 => 0xffed5e5cffe094c3ffdf9f6a
  | 8, 0 => 0x330fd5ca32f7a62632ebe77731cd2cc22efd20052eada9342e4d59812dbc729b2c1b908a2c15bd4a2a709c1529c14690298a64c928775138281f5435264ef7d7254a64ef24ebbc022406283b23ba19b02337f35b1f3737ef1e6c691a1cca14431c4f9d401aea0a4d1a3c9bce1795e89715d593211383d22813753dcd12dcf80211f56dd8113370610fccaf800fc3b1df0f3fa5900f3ad1d20f3808bd0f1efb710f0eb80d0ebc67fb0dd52f760c773f860c0d30c809cffd8208f35af2089092cb0833f08107c4f17b074f616d074f5184069910f8068a02260611f02b060e4837053879fc04d9263802aad2c502364b0c017be39a00e490f200e34df100ddf2a3
  | 8, 1 => 0x632cf89862df2e2261ea5a3f611f4c95610435b360e2837260b4fdac606bdc575f0aed525f0070025efc72495d9313835c4f4d0e5c19f3645b642e4059140b1a586cdc5d582c6ced57071c3856b3b5c655ca6f1f548865cf547a381d53f2a6e153a138d55146eedb4ddd2f934b8bd0864b68370a4979bcf2493fdda948729a874732c7a146710d204518904744bce07c42a96605429c681a4127055141063c87404f1c0b403c12c63f2081f13ef803273eaffdf93dd5d1c13d79f0be3d64d1663d4653de3cecc7523c5a87423c4fa8a53b833cf43a93fdb639b58883378e462f375cae6736749073360eea8235758c3a353ad8eb351a71ab34fa3e95343d60ba
  | 8, 2 => 0x9bab54569a2e810c9980045f96d0746a9676bde995cf9faa95a5e4029501a08593ed392e92e93b1e9222e77090bdf7528ed83cbc8e6174548dbb17a38d6196138d4cfa1f8c564a1f878bfb7786ca8c498533b156847d64f584515c6283f51b858162dfe381474735800163fe7fd0a08c7f3218677f19460a7df89e587ddf8e827d7af2fe7cd1c3137b9511f57b42f7367b06891277cb5356769239d87583527674c2d76b74b531aa73f5bfea73d84285722f1a6071df654070c409cc6ff842d26fdeeb236dbc6b376d9071996be756ea6aa61561696c7d4d687be4eb6820446d670c27f96673a3f3658d4dec653f837664fe0ced64ea79b164551b2863e0daa3
  | 8, 3 => 0xcb56e80ccb4cccc0caff024acad798a1cacc134fc8d4d1d4c7b2b977c6961c3bc439c78cc401c7bcc3fbbc62c319c056c28895cfc2838668c23db30dc1c961a3c1a17268c11ea7c2c0847af0bf932072bf203be4bee9bc69bed389eebeaa9bedbe46a967be137c31bd803bb0bca839f7bbe65413bb57e24fbafd5248b8d96746b893fc46b883a0bab87c35b6b64c94f2b4bc9425b31d631cb2f317fab29d1a79b1c03c6db1209a82b07cfb78b074c118af18598aaec60e88ad5b52d7ad2b887fac03c689ab658904aa179779a85be6eea854886da8249728a7d6ccb2a46f7ccda390573ea31aba40a11191f49f1e214a9ea809f79e2ebeaa9d88b8ae9c2db848
  | 8, 4 => 0xfb7f6cb6fb443382fad91c3efa8ae9a3f9cf5244f98822def6b1a46cf6318ff3f6288c93f60d202bf5c820e0f4d53b27f3f7ad9df3b5d1abf3481209f2d2750bf2721ab8f110d2ecedd61869ed407379eb937f53ea52f08fe79942e3e6c5ad87e682d354e6593239e5b9d19ce4f1973be2b31bb3e2a438f4e1daa23be18cd7c5e052c65fdfb9ecf3df752a01dd4e61d9dbe4cf51dbcd82d2dac79d07da3e4308d9ce1a0cd8a178c2d85ec19bd7a55292d70629ebd6d9413cd5615f69d544fd3ed3803890d3360f72d2ef6187d2cc32a8d292fa8ed20732cdd12c9509d037d80ccfe18f39cfa4eee7cf2bfc21cd087d4bccf611f9cbf8a2e1cbf52518cbc2a3a1
  | 8, 5 => 0xff4ee851fdf36a02fbb07c3f
  | 9, 0 => 0xb2f317faa31aba409222e7707b9511f5586cdc5d15d5932113753dcd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x584000007080000d41000002420000410400000a080000c410000014200000184000060080000c81000000000200430400000000000002100621a84010c3008021864100430d420000190202c8310801906a100320c0200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x100a31882628c6008460094030104000c4210820
  | 6, 1 => 0x280c33940200c6100c6118cc7298452142318460
  | 6, 2 => 0x18c0318ca00044308c2308cc000ca03004028806
  | 6, 3 => 0x600063288a5
  | 7, 0 => 0xaa5949b10b6ba491c46b5c0097b92d62d2b5a928
  | 7, 1 => 0x7292f58d60b51684c5294ad814a5355b5eb4ad76
  | 7, 2 => 0x4b9294016e52d695ae49b2d294c62c945295da43
  | 7, 3 => 0x4c56b4ad6c5a50f4a169b55735d9e85aa335a60b
  | 7, 4 => 0xb0d705ad734a56b4ad8b4a592626896aea95a594
  | 7, 5 => 0x626499ad609312e7aad65b46b90d761ad6a4b571
  | 7, 6 => 0x6292c649f05b6ae2ad2888d2e5b60b68d6a82eab
  | 7, 7 => 0x5ad741d12b6d5296316b4ca297352dad9695992b
  | 7, 8 => 0x5ae2b5d26b62e481ad716552c1ad639a62b4a5c3
  | 7, 9 => 0x63de08ceac4a5cb7216858e895a64e5a5734c16b
  | 7, 10 => 0x5cd2b4ad6b7a5744ad554ad6d4a5294a6ad6012e
  | 7, 11 => 0x5452b4c9725a5cd82571b5a695322b5b5295ad29
  | 7, 12 => 0x4a64e5b5e94292b5cda84c46b5b17358ecb5d552
  | 7, 13 => 0x925684c1344a5a94cd204d5755ad72925735be23
  | 7, 14 => 0x5ad33831eb6a1ab4ac0b93171b420b5a6d17a653
  | 7, 15 => 0x4ad34656ab5a9ab4ad297253262656635724c072
  | 7, 16 => 0x4a1eb1ae3202d8b4c569a2eb45d92b4ad6b6ba4e
  | 7, 17 => 0x9a52f5ad295b24b4a510a2c4a5bd6b8c5f262d6d
  | 7, 18 => 0x4d96
  | 8, 0 => 0x5ad695a529aad365a52b5a569abd294ad0b6252e
  | 8, 1 => 0x4a5295a5294ae754ad2b9a5cb5a529b262b4a929
  | 8, 2 => 0x5ad294b569ab569625315ad2c5b92b4a5294a52b
  | 8, 3 => 0x425755a5294cd294a5d24a5724a5f14d52e5a573
  | 8, 4 => 0x5d9294a5698ad694b5334a52b4bd297a5094c569
  | 8, 5 => 0x92d294a5695a5285a5694a5696a52b5b133b2529
  | 8, 6 => 0x4a5694c92b4a60b4a5297a56db212c5a52b5a56b
  | 8, 7 => 0xa21294a5694d5295a576aad6b4b6497256972d8b
  | 8, 8 => 0x9b52b4b12e4a5714a6515a52b4a5696c5eb4ad89
  | 8, 9 => 0xb256b5adf24ad294a5684a52b5a5295c9f69a509
  | 8, 10 => 0x2d6b
  | 9, 0 => 0x25294a529
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 12 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 0 = true)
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 98 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 98 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96)))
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
private theorem z6_960 : ∀ i, 960 ≤ i → i < 971 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 960 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 971 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224)))) (range_split (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split (range_split z6_288 z6_304) (range_split z6_320 z6_336))) (range_split (range_split (range_split z6_352 z6_368) (range_split z6_384 z6_400)) (range_split (range_split z6_416 z6_432) (range_split z6_448 z6_464))))) (range_split (range_split (range_split (range_split z6_480 (range_split z6_496 z6_512)) (range_split (range_split z6_528 z6_544) (range_split z6_560 z6_576))) (range_split (range_split (range_split z6_592 z6_608) (range_split z6_624 z6_640)) (range_split (range_split z6_656 z6_672) (range_split z6_688 z6_704)))) (range_split (range_split (range_split (range_split z6_720 z6_736) (range_split z6_752 z6_768)) (range_split (range_split z6_784 z6_800) (range_split z6_816 z6_832))) (range_split (range_split (range_split z6_848 z6_864) (range_split z6_880 z6_896)) (range_split (range_split z6_912 z6_928) (range_split z6_944 z6_960))))))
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
private theorem z7_944 : ∀ i, 944 ≤ i → i < 960 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_960 : ∀ i, 960 ≤ i → i < 976 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_976 : ∀ i, 976 ≤ i → i < 992 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_992 : ∀ i, 992 ≤ i → i < 1008 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1840 : ∀ i, 1840 ≤ i → i < 1856 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1872 : ∀ i, 1872 ≤ i → i < 1888 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1872 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1888 : ∀ i, 1888 ≤ i → i < 1904 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1904 : ∀ i, 1904 ≤ i → i < 1920 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1904 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1920 : ∀ i, 1920 ≤ i → i < 1936 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1920 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1936 : ∀ i, 1936 ≤ i → i < 1952 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1952 : ∀ i, 1952 ≤ i → i < 1968 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1952 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1968 : ∀ i, 1968 ≤ i → i < 1984 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1968 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1984 : ∀ i, 1984 ≤ i → i < 2000 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2000 : ∀ i, 2000 ≤ i → i < 2016 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2000 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2016 : ∀ i, 2016 ≤ i → i < 2032 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2016 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2032 : ∀ i, 2032 ≤ i → i < 2048 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2032 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2048 : ∀ i, 2048 ≤ i → i < 2064 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2048 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2064 : ∀ i, 2064 ≤ i → i < 2080 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2064 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2080 : ∀ i, 2080 ≤ i → i < 2096 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2080 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2096 : ∀ i, 2096 ≤ i → i < 2112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2096 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2112 : ∀ i, 2112 ≤ i → i < 2128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2128 : ∀ i, 2128 ≤ i → i < 2144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2144 : ∀ i, 2144 ≤ i → i < 2160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2160 : ∀ i, 2160 ≤ i → i < 2176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2176 : ∀ i, 2176 ≤ i → i < 2192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2192 : ∀ i, 2192 ≤ i → i < 2208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2208 : ∀ i, 2208 ≤ i → i < 2224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2224 : ∀ i, 2224 ≤ i → i < 2240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2240 : ∀ i, 2240 ≤ i → i < 2256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2256 : ∀ i, 2256 ≤ i → i < 2272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2272 : ∀ i, 2272 ≤ i → i < 2288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2288 : ∀ i, 2288 ≤ i → i < 2304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2304 : ∀ i, 2304 ≤ i → i < 2320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2320 : ∀ i, 2320 ≤ i → i < 2336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2336 : ∀ i, 2336 ≤ i → i < 2352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2352 : ∀ i, 2352 ≤ i → i < 2368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2368 : ∀ i, 2368 ≤ i → i < 2384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2384 : ∀ i, 2384 ≤ i → i < 2400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2400 : ∀ i, 2400 ≤ i → i < 2416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2416 : ∀ i, 2416 ≤ i → i < 2432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2432 : ∀ i, 2432 ≤ i → i < 2448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2448 : ∀ i, 2448 ≤ i → i < 2464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2464 : ∀ i, 2464 ≤ i → i < 2480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2480 : ∀ i, 2480 ≤ i → i < 2496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2496 : ∀ i, 2496 ≤ i → i < 2512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2512 : ∀ i, 2512 ≤ i → i < 2528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2528 : ∀ i, 2528 ≤ i → i < 2544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2544 : ∀ i, 2544 ≤ i → i < 2560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2560 : ∀ i, 2560 ≤ i → i < 2576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2576 : ∀ i, 2576 ≤ i → i < 2592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2592 : ∀ i, 2592 ≤ i → i < 2608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2608 : ∀ i, 2608 ≤ i → i < 2624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2624 : ∀ i, 2624 ≤ i → i < 2640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2640 : ∀ i, 2640 ≤ i → i < 2656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2656 : ∀ i, 2656 ≤ i → i < 2672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2672 : ∀ i, 2672 ≤ i → i < 2688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2688 : ∀ i, 2688 ≤ i → i < 2704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2704 : ∀ i, 2704 ≤ i → i < 2720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2720 : ∀ i, 2720 ≤ i → i < 2736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2736 : ∀ i, 2736 ≤ i → i < 2752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2752 : ∀ i, 2752 ≤ i → i < 2768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2768 : ∀ i, 2768 ≤ i → i < 2784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2784 : ∀ i, 2784 ≤ i → i < 2800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2800 : ∀ i, 2800 ≤ i → i < 2816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2816 : ∀ i, 2816 ≤ i → i < 2832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2832 : ∀ i, 2832 ≤ i → i < 2848 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2848 : ∀ i, 2848 ≤ i → i < 2864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2864 : ∀ i, 2864 ≤ i → i < 2880 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2880 : ∀ i, 2880 ≤ i → i < 2896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2896 : ∀ i, 2896 ≤ i → i < 2904 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 2896 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2904 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 z7_192) (range_split z7_208 (range_split z7_224 z7_240))) (range_split (range_split z7_256 (range_split z7_272 z7_288)) (range_split z7_304 (range_split z7_320 z7_336))))) (range_split (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416))) (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split z7_480 (range_split z7_496 z7_512)))) (range_split (range_split (range_split z7_528 (range_split z7_544 z7_560)) (range_split z7_576 (range_split z7_592 z7_608))) (range_split (range_split z7_624 (range_split z7_640 z7_656)) (range_split z7_672 (range_split z7_688 z7_704)))))) (range_split (range_split (range_split (range_split (range_split z7_720 z7_736) (range_split z7_752 (range_split z7_768 z7_784))) (range_split (range_split z7_800 (range_split z7_816 z7_832)) (range_split z7_848 (range_split z7_864 z7_880)))) (range_split (range_split (range_split z7_896 (range_split z7_912 z7_928)) (range_split z7_944 (range_split z7_960 z7_976))) (range_split (range_split z7_992 (range_split z7_1008 z7_1024)) (range_split z7_1040 (range_split z7_1056 z7_1072))))) (range_split (range_split (range_split (range_split z7_1088 z7_1104) (range_split z7_1120 (range_split z7_1136 z7_1152))) (range_split (range_split z7_1168 (range_split z7_1184 z7_1200)) (range_split z7_1216 (range_split z7_1232 z7_1248)))) (range_split (range_split (range_split z7_1264 (range_split z7_1280 z7_1296)) (range_split z7_1312 (range_split z7_1328 z7_1344))) (range_split (range_split z7_1360 (range_split z7_1376 z7_1392)) (range_split z7_1408 (range_split z7_1424 z7_1440))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1456 z7_1472) (range_split z7_1488 (range_split z7_1504 z7_1520))) (range_split (range_split z7_1536 (range_split z7_1552 z7_1568)) (range_split z7_1584 (range_split z7_1600 z7_1616)))) (range_split (range_split (range_split z7_1632 z7_1648) (range_split z7_1664 (range_split z7_1680 z7_1696))) (range_split (range_split z7_1712 (range_split z7_1728 z7_1744)) (range_split z7_1760 (range_split z7_1776 z7_1792))))) (range_split (range_split (range_split (range_split z7_1808 z7_1824) (range_split z7_1840 (range_split z7_1856 z7_1872))) (range_split (range_split z7_1888 (range_split z7_1904 z7_1920)) (range_split z7_1936 (range_split z7_1952 z7_1968)))) (range_split (range_split (range_split z7_1984 (range_split z7_2000 z7_2016)) (range_split z7_2032 (range_split z7_2048 z7_2064))) (range_split (range_split z7_2080 (range_split z7_2096 z7_2112)) (range_split z7_2128 (range_split z7_2144 z7_2160)))))) (range_split (range_split (range_split (range_split (range_split z7_2176 z7_2192) (range_split z7_2208 (range_split z7_2224 z7_2240))) (range_split (range_split z7_2256 (range_split z7_2272 z7_2288)) (range_split z7_2304 (range_split z7_2320 z7_2336)))) (range_split (range_split (range_split z7_2352 (range_split z7_2368 z7_2384)) (range_split z7_2400 (range_split z7_2416 z7_2432))) (range_split (range_split z7_2448 (range_split z7_2464 z7_2480)) (range_split z7_2496 (range_split z7_2512 z7_2528))))) (range_split (range_split (range_split (range_split z7_2544 z7_2560) (range_split z7_2576 (range_split z7_2592 z7_2608))) (range_split (range_split z7_2624 (range_split z7_2640 z7_2656)) (range_split z7_2672 (range_split z7_2688 z7_2704)))) (range_split (range_split (range_split z7_2720 (range_split z7_2736 z7_2752)) (range_split z7_2768 (range_split z7_2784 z7_2800))) (range_split (range_split z7_2816 (range_split z7_2832 z7_2848)) (range_split z7_2864 (range_split z7_2880 z7_2896))))))))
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
private theorem z8_256 : ∀ i, 256 ≤ i → i < 272 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_272 : ∀ i, 272 ≤ i → i < 288 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_288 : ∀ i, 288 ≤ i → i < 304 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_304 : ∀ i, 304 ≤ i → i < 320 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_320 : ∀ i, 320 ≤ i → i < 336 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_336 : ∀ i, 336 ≤ i → i < 352 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_352 : ∀ i, 352 ≤ i → i < 368 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_368 : ∀ i, 368 ≤ i → i < 384 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_384 : ∀ i, 384 ≤ i → i < 400 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_400 : ∀ i, 400 ≤ i → i < 416 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_416 : ∀ i, 416 ≤ i → i < 432 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_432 : ∀ i, 432 ≤ i → i < 448 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_448 : ∀ i, 448 ≤ i → i < 464 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_464 : ∀ i, 464 ≤ i → i < 480 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_480 : ∀ i, 480 ≤ i → i < 496 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_496 : ∀ i, 496 ≤ i → i < 512 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_512 : ∀ i, 512 ≤ i → i < 528 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_528 : ∀ i, 528 ≤ i → i < 544 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_544 : ∀ i, 544 ≤ i → i < 560 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_560 : ∀ i, 560 ≤ i → i < 576 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_576 : ∀ i, 576 ≤ i → i < 592 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_592 : ∀ i, 592 ≤ i → i < 608 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_608 : ∀ i, 608 ≤ i → i < 624 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_624 : ∀ i, 624 ≤ i → i < 640 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_640 : ∀ i, 640 ≤ i → i < 656 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_656 : ∀ i, 656 ≤ i → i < 672 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_672 : ∀ i, 672 ≤ i → i < 688 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_688 : ∀ i, 688 ≤ i → i < 704 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_704 : ∀ i, 704 ≤ i → i < 720 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_720 : ∀ i, 720 ≤ i → i < 736 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_736 : ∀ i, 736 ≤ i → i < 752 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_752 : ∀ i, 752 ≤ i → i < 768 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_768 : ∀ i, 768 ≤ i → i < 784 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_784 : ∀ i, 784 ≤ i → i < 800 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_800 : ∀ i, 800 ≤ i → i < 816 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_816 : ∀ i, 816 ≤ i → i < 832 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_832 : ∀ i, 832 ≤ i → i < 848 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_848 : ∀ i, 848 ≤ i → i < 864 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_864 : ∀ i, 864 ≤ i → i < 880 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_880 : ∀ i, 880 ≤ i → i < 896 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_896 : ∀ i, 896 ≤ i → i < 912 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_912 : ∀ i, 912 ≤ i → i < 928 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_928 : ∀ i, 928 ≤ i → i < 944 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_944 : ∀ i, 944 ≤ i → i < 960 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_960 : ∀ i, 960 ≤ i → i < 976 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_976 : ∀ i, 976 ≤ i → i < 992 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_992 : ∀ i, 992 ≤ i → i < 1008 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1248 : ∀ i, 1248 ≤ i → i < 1262 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 1248 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1262 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 (range_split z8_192 z8_208))) (range_split (range_split z8_224 z8_240) (range_split z8_256 (range_split z8_272 z8_288))))) (range_split (range_split (range_split (range_split z8_304 z8_320) (range_split z8_336 (range_split z8_352 z8_368))) (range_split (range_split z8_384 z8_400) (range_split z8_416 (range_split z8_432 z8_448)))) (range_split (range_split (range_split z8_464 z8_480) (range_split z8_496 (range_split z8_512 z8_528))) (range_split (range_split z8_544 z8_560) (range_split z8_576 (range_split z8_592 z8_608)))))) (range_split (range_split (range_split (range_split (range_split z8_624 z8_640) (range_split z8_656 (range_split z8_672 z8_688))) (range_split (range_split z8_704 z8_720) (range_split z8_736 (range_split z8_752 z8_768)))) (range_split (range_split (range_split z8_784 z8_800) (range_split z8_816 (range_split z8_832 z8_848))) (range_split (range_split z8_864 z8_880) (range_split z8_896 (range_split z8_912 z8_928))))) (range_split (range_split (range_split (range_split z8_944 z8_960) (range_split z8_976 (range_split z8_992 z8_1008))) (range_split (range_split z8_1024 z8_1040) (range_split z8_1056 (range_split z8_1072 z8_1088)))) (range_split (range_split (range_split z8_1104 z8_1120) (range_split z8_1136 (range_split z8_1152 z8_1168))) (range_split (range_split z8_1184 z8_1200) (range_split z8_1216 (range_split z8_1232 z8_1248)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 48 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_48 : ∀ i, 48 ≤ i → i < 57 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 9 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 57 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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
  scr dom_127 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_127 roots_127 goal_127 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_127 goal_127 := by
    have h0 : isConstB dom_127 goal_127 = false := by decide +kernel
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

end S_127

theorem low_127 : Lower dom_127 roots_127 goal_127 11 := S_127.noCircuit

def target (x : Fin 7 → Bool) : Bool := (340119471346642877549671694665429024768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [11, 6]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [8, 12]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [16, 15]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_127.testBit r.val = true →
    roots_127.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_127.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_127, Avail mask256 roots_127 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_127 hfan 0 roots_127 roots_127 rfl hsup0
  set out := (execN C.gates roots_127).getD C.output 0
  have hout : out &&& dom_127 = goal_127 &&& dom_127 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_127.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 128 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_127 < 2 ^ 128)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_127 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_127).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_127)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_127).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_127 &&& mask256 = dom_127 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_127 = goal_127 &&& dom_127 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63, hout]
  have hncT : ¬ IsConst dom_127 goal_127 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_127 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_127 roots_127 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_127 roots_127 0 roots_127 from rfl) hwsD
  have hL := low_127 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_110631__k11_aux

theorem PEqualNP.Outside.V_meta_110631__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340119471346642877549671694665429024768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340119471346642877549671694665429024768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_110631__k11_aux.upper, PEqualNP.Outside.V_meta_110631__k11_aux.lower⟩
