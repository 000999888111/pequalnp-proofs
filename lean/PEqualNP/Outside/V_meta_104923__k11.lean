import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_104923__k11_aux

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

def dom_117 : Nat := 0x330033003300330033003300330033
def goal_117 : Nat := 0xfffff0f0fffff0f0a0a0000000000000fffff0f0fffff0f0a0a0000000000000
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xfef0fef0fcf0fcf0ee00ee0000000000fef0fef0fcf0fcf0ee00ee0000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfffff0f0fffff0f0ecec000000000000fffff0f0fffff0f0ecec000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffee00ffffcc00eeccee0000000000ffffee00ffffcc00eeccee0000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffaf0fffff0f0aaa0aa0000000000fffffaf0fffff0f0aaa0aa0000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffcf0fffffcf0cccccc0000000000fffffcf0fffffcf0cccccc0000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffef0fffffcf0eeecee0000000000fffffef0fffffcf0eeecee0000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_117
def pairsG : List (Nat × Nat) := [(4, 68), (5, 69), (16, 80), (17, 81), (20, 84), (21, 53), (21, 85), (36, 100), (37, 53), (37, 101), (48, 112), (49, 53), (49, 113), (52, 53), (52, 116), (64, 68), (64, 80), (65, 69), (65, 81), (96, 100), (96, 112), (97, 101), (97, 113)]
def r1sG : List Nat := [4, 5, 16, 17, 20, 21, 21, 36, 37, 37, 48, 49, 49, 52, 52, 64, 64, 65, 65, 96, 96, 97, 97]
def r2sG : List Nat := [68, 69, 80, 81, 84, 53, 85, 100, 53, 101, 112, 53, 113, 53, 116, 68, 80, 69, 81, 100, 112, 101, 113]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [106812367261764, 106743446455376]
def xsM : List Nat := roots_117.map (· &&& dom_117)
def goalM : Nat := goal_117 &&& dom_117
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x5c488910
  | 5, 0 => 0xb71c3dee
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc0000000000cc00cc0000000220022002200220022002200220022cc000000cc000000cc000000cc00030003000300030003000300030003088008800000000008800880000000330033003300330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x56a05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 118 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3c3fc0661b6a00f8f8018fcf00d807f8000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c3fd0663b6aaafaf8abafcf01d907fd6df
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_117 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_117 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_117 == dom_117) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_117 goalM u ys) : RunD dom_117 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_117 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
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
  scr dom_117 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_117 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_117 roots_117 goal_117 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_117 goal_117 := by
    have h0 : isConstB dom_117 goal_117 = false := by decide +kernel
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

end S_117

theorem low_117 : Lower dom_117 roots_117 goal_117 6 := S_117.noCircuit

namespace S_111
def pairsG : List (Nat × Nat) := [(4, 68), (5, 69), (6, 70), (7, 71), (9, 41), (10, 42), (10, 74), (11, 43), (11, 75), (12, 76), (13, 45), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (33, 41), (34, 42), (35, 43), (36, 100), (37, 45), (37, 101), (38, 46), (38, 102), (39, 47), (39, 103), (40, 41), (40, 42), (44, 45), (44, 46), (44, 108), (64, 68), (65, 69), (66, 70), (66, 74), (67, 71), (67, 75), (72, 74), (72, 76), (73, 75), (73, 77), (73, 105), (96, 100), (97, 101), (97, 105), (98, 102), (98, 106), (99, 103), (99, 107), (104, 105), (104, 106), (104, 108)]
def r1sG : List Nat := [4, 5, 6, 7, 9, 10, 10, 11, 11, 12, 13, 13, 14, 14, 15, 15, 33, 34, 35, 36, 37, 37, 38, 38, 39, 39, 40, 40, 44, 44, 44, 64, 65, 66, 66, 67, 67, 72, 72, 73, 73, 73, 96, 97, 97, 98, 98, 99, 99, 104, 104, 104]
def r2sG : List Nat := [68, 69, 70, 71, 41, 42, 74, 43, 75, 76, 45, 77, 46, 78, 47, 79, 41, 42, 43, 100, 45, 101, 46, 102, 47, 103, 41, 42, 45, 46, 108, 68, 69, 70, 74, 71, 75, 74, 76, 75, 77, 105, 100, 101, 105, 102, 106, 103, 107, 105, 106, 108]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [48444165728554, 108916732675146]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff00000000ff000000ff000000ff000000ff00f0f00000f0f00000f0f00000f0f0cccc0000cccc0000cccc0000ccccaaaa0000aaaa0000aaaa0000aaaaffff0000ffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc007fff0000e03e07c00fff00000073f8fe0f1e01e03c6f1ec19b990335cd9afffff80000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffe007fff54b0f53f47d57fff08ad4bf3f8fe0f5e0be2bc6f1ec39b991735cd9afffffc2a8ab4f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_111 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
  scr dom_111 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_111 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_111 roots_111 goal_111 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_111 goal_111 := by
    have h0 : isConstB dom_111 goal_111 = false := by decide +kernel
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

end S_111

theorem low_111 : Lower dom_111 roots_111 goal_111 7 := S_111.noCircuit

theorem low_119 : Lower dom_119 roots_119 goal_119 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc00cc00cc00cc00cc00cc00cc, 48, 50)] (by decide +kernel) (by decide +kernel) low_117

namespace S_123
def pairsG : List (Nat × Nat) := [(9, 41), (10, 42), (10, 74), (11, 43), (11, 75), (16, 80), (17, 81), (18, 50), (18, 82), (19, 51), (19, 83), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (33, 41), (34, 42), (34, 50), (35, 43), (35, 51), (40, 41), (40, 42), (48, 50), (48, 112), (49, 51), (49, 57), (49, 113), (56, 57), (56, 58), (56, 120), (64, 80), (65, 81), (66, 74), (66, 82), (67, 75), (67, 83), (72, 74), (72, 88), (73, 75), (73, 89), (73, 105), (96, 112), (97, 105), (97, 113), (98, 106), (98, 114), (99, 107), (99, 115), (104, 105), (104, 106), (104, 120)]
def r1sG : List Nat := [9, 10, 10, 11, 11, 16, 17, 18, 18, 19, 19, 24, 25, 25, 26, 26, 27, 27, 33, 34, 34, 35, 35, 40, 40, 48, 48, 49, 49, 49, 56, 56, 56, 64, 65, 66, 66, 67, 67, 72, 72, 73, 73, 73, 96, 97, 97, 98, 98, 99, 99, 104, 104, 104]
def r2sG : List Nat := [41, 42, 74, 43, 75, 80, 81, 50, 82, 51, 83, 88, 57, 89, 58, 90, 59, 91, 41, 42, 50, 43, 51, 41, 42, 50, 112, 51, 57, 113, 57, 58, 120, 80, 81, 74, 82, 75, 83, 74, 88, 75, 89, 105, 112, 105, 113, 106, 114, 107, 115, 105, 106, 120]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [54302501130290, 108968440057930, 114466403002666, 107993483127082, 108968842711090]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 5 => 1
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x2708bf40
  | 6, 0 => 0xcd1a069192263c097dacd9be60d528e841e4e9c02020335500801e3f
  | 7, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3030303030303030303030303030303f0f0f0f000000000f0f0f0f00000000a0a0a0a000000000a0a0a0a00000000f0f00000f0f00000f0f00000f0f0000f000f000f000f000f000f000f000f00e0e0e0e000000000e0e0e0e00000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cf0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0xf0f00000f0f00000f0f00000f0fe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e505050505050505050505050505050500f000f000f000f000f000f000f000fa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x6318c06643b1066431a066431806641890664387066431506
  | 7, 0, 0 => 0x6431806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe1fe1ffe10e187ff001fffc0000198000e190000000001fe03ffe0e03e07060fe07c7e000387c00001e01e001ef1e7bffffe00000000
  | 0, 1 => 0x3ffffe01fc001f1fb9f0e1ffdf7f9919bc798c9a61fc1f8f9f01f8066e6438673659
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa1f41dd210e187ff801fffd528b39a001e394482655557fe53ffe0eabea746bfe07dfe800fbfd528b5e0be22def1e7bfffff2402ad74
  | 0, 1 => 0x1aaaa801ac001f7fbbf3efffdf7f1919b8718c9a6154158b9401f80e6e6478e73659
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 13 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_123 == dom_123) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6 : ∀ i, 0 ≤ i → i < 7 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 0 = true)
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_123 goal_123 := by
    have h0 : isConstB dom_123 goal_123 = false := by decide +kernel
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

end S_123

theorem low_123 : Lower dom_123 roots_123 goal_123 8 := S_123.noCircuit

theorem low_125 : Lower dom_125 roots_125 goal_125 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x33003300330033003300330033003300, 33, 41)] (by decide +kernel) (by decide +kernel) low_117

namespace S_126
def pairsG : List (Nat × Nat) := [(4, 68), (6, 70), (10, 42), (10, 74), (12, 76), (14, 46), (14, 78), (16, 80), (18, 50), (18, 82), (20, 84), (22, 54), (22, 86), (24, 88), (26, 58), (26, 90), (28, 92), (30, 62), (30, 94), (34, 42), (34, 50), (36, 100), (38, 46), (38, 54), (38, 102), (40, 42), (44, 46), (44, 108), (48, 50), (48, 112), (52, 54), (52, 116), (56, 58), (56, 120), (60, 62), (60, 124), (64, 68), (64, 80), (66, 70), (66, 74), (66, 82), (72, 74), (72, 76), (72, 88), (96, 100), (96, 112), (98, 102), (98, 106), (98, 114), (104, 106), (104, 108), (104, 120)]
def r1sG : List Nat := [4, 6, 10, 10, 12, 14, 14, 16, 18, 18, 20, 22, 22, 24, 26, 26, 28, 30, 30, 34, 34, 36, 38, 38, 38, 40, 44, 44, 48, 48, 52, 52, 56, 56, 60, 60, 64, 64, 66, 66, 66, 72, 72, 72, 96, 96, 98, 98, 98, 104, 104, 104]
def r2sG : List Nat := [68, 70, 42, 74, 76, 46, 78, 80, 50, 82, 84, 54, 86, 88, 58, 90, 92, 62, 94, 42, 50, 100, 46, 54, 102, 42, 46, 108, 50, 112, 54, 116, 58, 120, 62, 124, 68, 80, 70, 74, 82, 74, 76, 88, 100, 112, 102, 106, 114, 106, 108, 120]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [107881628845130, 42040887496754]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2aaaaaaa800000002aaaaaaa8000000055550000555500005555000055550000aa00aa00aa00aa00aa00aa00aa00aa0141414141414141414141414141414142222222222222222222222222222222255555555555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff00ffff800000000ff007ff80e0e0f0e07e07c0000ccde71c731c1c001dedb6effff000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff00ffffa49249292ff097ff80e8e8f0e4fe07c4545ccde71c733c3c557dedb6effffaa925b6db
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 7 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 7 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(4, 68), (5, 69), (6, 70), (7, 71), (9, 41), (10, 42), (10, 74), (11, 43), (11, 75), (12, 76), (13, 45), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (16, 80), (17, 81), (18, 50), (18, 82), (19, 51), (19, 83), (20, 84), (21, 53), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (33, 41), (34, 42), (34, 50), (35, 43), (35, 51), (36, 100), (37, 45), (37, 53), (37, 101), (38, 46), (38, 54), (38, 102), (39, 47), (39, 55), (39, 103), (40, 41), (40, 42), (44, 45), (44, 46), (44, 108), (48, 50), (48, 112), (49, 51), (49, 53), (49, 57), (49, 113), (52, 53), (52, 54), (52, 116), (56, 57), (56, 58), (56, 120), (60, 61), (60, 62), (60, 124), (64, 68), (64, 80), (65, 69), (65, 81), (66, 70), (66, 74), (66, 82), (67, 71), (67, 75), (67, 83), (72, 74), (72, 76), (72, 88), (73, 75), (73, 77), (73, 89), (73, 105), (96, 100), (96, 112), (97, 101), (97, 105), (97, 113), (98, 102), (98, 106), (98, 114), (99, 103), (99, 107), (99, 115), (104, 105), (104, 106), (104, 108), (104, 120)]
def r1sG : List Nat := [4, 5, 6, 7, 9, 10, 10, 11, 11, 12, 13, 13, 14, 14, 15, 15, 16, 17, 18, 18, 19, 19, 20, 21, 21, 22, 22, 23, 23, 24, 25, 25, 26, 26, 27, 27, 28, 29, 29, 30, 30, 31, 31, 33, 34, 34, 35, 35, 36, 37, 37, 37, 38, 38, 38, 39, 39, 39, 40, 40, 44, 44, 44, 48, 48, 49, 49, 49, 49, 52, 52, 52, 56, 56, 56, 60, 60, 60, 64, 64, 65, 65, 66, 66, 66, 67, 67, 67, 72, 72, 72, 73, 73, 73, 73, 96, 96, 97, 97, 97, 98, 98, 98, 99, 99, 99, 104, 104, 104, 104]
def r2sG : List Nat := [68, 69, 70, 71, 41, 42, 74, 43, 75, 76, 45, 77, 46, 78, 47, 79, 80, 81, 50, 82, 51, 83, 84, 53, 85, 54, 86, 55, 87, 88, 57, 89, 58, 90, 59, 91, 92, 61, 93, 62, 94, 63, 95, 41, 42, 50, 43, 51, 100, 45, 53, 101, 46, 54, 102, 47, 55, 103, 41, 42, 45, 46, 108, 50, 112, 51, 53, 57, 113, 53, 54, 116, 57, 58, 120, 61, 62, 124, 68, 80, 69, 81, 70, 74, 82, 71, 75, 83, 74, 76, 88, 75, 77, 89, 105, 100, 112, 101, 105, 113, 102, 106, 114, 103, 107, 115, 105, 106, 108, 120]
def mpG : Nat := 0x3fffffffffffffffffffffffffff
def pool6G : List Nat := [109019980451908, 108986022580274, 80398502216779, 108985452151882, 42039965329706, 54010441188405, 107864466474320, 54302501130290, 108985619927114, 41911520930098, 66105071249714, 54045239690293, 109019979665508, 108010667062628, 109110006793296, 107847454380356, 43015324913717, 114607732904260, 66100776347946, 108985452741712, 80372380878416, 61998678288682, 108985452938320, 73766892811588]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 136
  | 7 => 808
  | 8 => 723
  | 9 => 52
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x961e0c5d
  | 5, 0 => 0xe0b68dbec107bd60b498166694e9460874f008da2f8ef37911a88318
  | 6, 0 => 0x81c62de67abd33a37a4e66547a2774da789afcba766f36f3763757cb72ce9b8771e3feeb715c71f96f2e672d6eb0b57c6d56bb5e6c3ed7ac6bd00cf1662b3baa6515ab0864532301632e70bb61e0a5765e0cd01e5c4104795abed1a55a78a47c594311d458ad2e7e5503b35053abbddc538e23914e08fd824b234c6b48212a7f4441fb1e41f2e7d6412aed69407aca4c400779e33c92341b3959efa83701c37136b03567339ed15330d6b87e2f5074562e9eeb3c2e5a2d242e50d4392c8eb7262c7bb38c2bc66c0b283260ee26b77c281e339d4619a5cb1017f6bf5a15ef22500fcb28510c9579f80b7b4a940aba4bbf0852b5c206cb2a9f00cd0033005a9b56
  | 6, 1 => 0xefe4400aeae2d435e8b9c160e75d9d67e704dad0e558b309e3a82dcae1cb05eedf4548b4dd32fb28d9d59b6ed58fb204d4e3b0c3d2da1a46d0d7beaacfd27778cf28926ecc093e82c5a451c9c405e489c0b87486c001035dba81b70bb96108cfb7a7f1e9b59e9034b1c02771b10e8701b0cfaf0ab027ff78ab6bc6b1ab5368acab1dbfa5ab196a34aa4dad34a4b8d968a2dfb5faa2b674eea19a6bf0a04090429e6c13819cfb56999b0a13f0973ab3ff9536a76b93c6b33b90db2d6390312f149014016e8f1f88fd8efe163d8cf0d9d48ced51dd8cdb9e198b72df238b2dbb0d8911aa73884113d08735bb7f8637fde683f4f61283568c1e82ac24fb81e9c080
  | 6, 2 => 0xfed3f6a6fd233881f5cdbda8f59f5e5ff48a4053f0e8f218f0c9d3d1f07a7f95
  | 7, 0 => 0x10c2f50510820ec20f4c529b0eff823a0e9bbe830e18e35e0e150fb00cd661dd0cd2d6e20be626c50bda75390bbba5cf0b9faaee0b6c7e5f0b4e86960b4507a70b37ca880b1f9a650aef37990a91bd830a6e173a0a5779500a35e04f09e8b8d709380fd408ae8b74089a90f10891d3ec087b508f0877c898085b41480853a23f07b3f6a507afb53307986884076ca8b5070f914506f4b6fd06ae680b069311150648ba3e0616872005d2bf3e0593684105856809051a57ee05154b0104e6c9e2049c212e03fa361803d63cb303652a7202e2526602d6b59702c62f3202c0323a02af43b60127e6140104198300ee7a9a00bd337000828467002734cd001cc999
  | 7, 1 => 0x244aa66423daaaca23af8cc4234d752522ee679722bed4602277646121b1faec20d44a1520bfd42a20ae5540208cfc25205b4efb200418631fb56d7a1f33d85e1e54eed61e40eba91df8bd821d24e2ab1cf51ab41cbc460c1caf01861cadccc41c71e4881c371eb11c1b4f211be5d1a21bbca6341baa94c31b02b2151ad7126d1a609bfb198d37cb1935201219011df91900a99918c6294d1885cd541874ded0184858661806a6f718017b2e17f2add517e67a6017d0b1b8179f56e0175808f01720c066166030cc163e723d163d2d17160187df15e1007b14e9bf2214c20e4a14a2713214415da413f1825713cca60e1385109f137d159a12378f8011ec4a09
  | 7, 2 => 0x37d726b937754f5e37246ae4372418d336c2c61036b1bf2b36a54b323652973f364a8554360c2dc6360c19ac3518176634ee810e347febe233a2557d339ed153335465c833153461328181fc327dfa05321c086431c6af6931800fbb312906ef30e4f3ac30c187482fce003c2f3605002ea2529b2e93880f2e92a2222e2a65232df7d7e62dcef4e22d964cd22ce16d0d2cc663a72c98fdbc2c46766c2c381aa62b895bc02b6264c42b38974a2adfd19c2a9d141729ffda8d29e34875295b615628fb3b4428e7344628c575b728a985ec286efd59274327e3272ca48626dddf6726bde4b626b77c2826a0a84a268b5817262dec042604191425c134f624e7dcec
  | 7, 3 => 0x4b526d134b4a51b34b21fda44b1abb974af7ca634adc1a264a1875a24a0ee071496638ed48eba98648d1af4748a074f048471d16480d3d374793b53d477329c4473b8c36472b46ac45553f8844f1f7424474265b446036eb442d492343b4102442bf322f428bfec142890576426a403241775476412ec8844128b858412617ef40e4afa3406abf2a4062af31405a00c3403d4dc33fd7371e3f61959f3f4384b93f0ca2f23da1925e3d6d90453d57ec1e3d45f12b3d306db33cf23fa03c766e513bee5ee53b708dfe3b29b0c63b29914e3ac21e373aafa0d53a6dfa2b3a0bff52398866643966a7d5395d73d23959efa8393fdd0e38f746c738b4604b38087fa7
  | 7, 4 => 0x620f20be6200f11861c4ca0961b207b26105ed1760e311a160e056b16092142f608021b65f24d4995f1c13215e0efe8d5e0501665d557ca95d448e255d14f3f45c6f06355bfa40e15bf9ce315be1c1aa5bc1c96e5b70dd165b5bdba75b56835f5b2f385c5aef47fa5acaf7bb5a25d20559b96e775991bd9f58bd71e358344fd1577cac4656cf2e8f56b3e7e056887ab05647229155e3890655d7c4f1554ca5bc5462dc165410e65d53fe502253d69f4a53be1ef9530f619e5302960f52f635d452e892b352564fcc51dfac4e51d60f31519064645066d3f14fdeef984f3dc68f4f2366ae4ebce1e14ddc67e94cafc42b4c940c4e4c83a5fa4c30b8a94bec6c98
  | 7, 5 => 0x7ddc08ac7d4e079d7c5a822b7c0960437c06d0a07bf5e21c7be512117b6994847b5c85697b2246947b205a2c79e43c807923b56e78bfda4378adaf3c786ac26e78431196783dceec775bb92976fe1a03762f5c287567283f74ffc07c74fe44c974d86c4673bb31c9737a60f973665d4d72cd55e77265fc277199e6aa713c407e708c04e0706e71057014b70e700a19c56fbc41e66e6c0d696e295eb96e24e54b6def1a866cfe579d6cf2899a6cc31f496b34f9f16af3971569b9c2ac6983ba136983752668e44eaa68c83129688b2a536810f87c67886c836713104d65a3f96a6522b22b64e7d4c56444381b63ede7736374073062fa3f2962e814226275a1f8
  | 7, 6 => 0x9117501e9113a2ba9110daea8f235d358e1bccad8e16071b8dd172e18da15e9c8d4c72af8d31ab898ce6217b8cc120bc8c7a43848c1c911a8b606f5d8b2dbb0d8ac96ee189c8f56189c1a697896d434e8943d5b088856b3a884a06e7881ff0b388100a5d87ef607b87e64047878ee184875bae168705c14f8676cf718644c27a85ab3a8685325e8684a63bd984948c63848f9194847892e484601dc6845c7a5c84554d61842ce8478406884283ad5b25839c2d7883631c428341da2382649a208255a15a8215a08081d3c32f81c1eef5817ed132812d36fe80ea1db680b0623380761e007fb9bcc77fb32b7e7f7740317ebd748f7e738c597e2aa6e07e01dd26
  | 7, 7 => 0xa5ed39f8a5eb437ea5b70c88a5b00606a5aa0983a4389f64a363877ba333f6a8a3120dc9a2fe8bf2a2e1f25fa2d4b0bba2d128c4a20e0a97a1c0eaf5a0c97d86a0c6f477a0c698b2a05b11eda02c1f6aa00d29289ff826e09ff4e7b19f55cc2d9ef5815a9ef1b5419ea443139e4b06549e1e2fe69d65f69e9d1992669b5173369b0e5f319afabf3e9ae779929a9a9c9d9a8db0ae9a552cae9a53094c9a5094df9a3e72399a1ae87b99d39a8b993a63059832d1d7979656a2974afa5097258909971b8fdd965f42d8961fefa2955aa24e94fe1dd494b35c5a944781f6941fa07893c6b33b938c9136936bcaef92ec477e9240c04191f2f5cb91d10b0191519451
  | 7, 8 => 0xbace1b3bbabe8c3aba3d9ccfb9f8178bb9b17a84b969ad54b9375b9fb89c9b0fb89a4bd5b7d46b43b7c8b347b7ae08a2b7916227b710088cb6925245b5f12616b55bb435b5582c3eb4e46663b3d61c99b32ac4d3b316b22cb2df2d80b2de4f3db2b322e4b2894c5cb2754e97b23aac22b2050e1db1e61b05b17be717b11cd10cb0c05a58b03607c1b0040d53afa095e0ae536968adc0bf04ad97e07ead369b18ad10956aac9d4b7eac929d0aac65e7a8ac5bd2c7ac52b293abe58abcaa3e2e3aa9db4af4a93692e9a92d5112a8984b13a872fa8ea7f529a7a7dcc229a7bcc1fba7ae4c6fa6f7308ba6de5284a6d67604a681b707a640357ba62644baa610798b
  | 7, 9 => 0xcc883bbacc57ed5fcc493475cb82671bcb214f4fca679aaaca1f6623ca0ae725c98542edc945605bc8c84686c871f6cbc861f688c813aa97c7b61291c71ad989c67ed741c61e73d1c5fce653c5f95e5cc5c6048cc56630fac537b917c5330afec522a6e1c49e94e4c47b7516c46159fdc45af3f8c454b06bc446d45cc42598aac3aba13ac374aec6c3545502c3376a2fc3082fd8c2d18c7bc2931cfdc21db6f2c1e6d52bc18604b2c1275bc5c0c99b53c0b3447cc07bc497c041c7febfcc71d9bf7ad17dbf344a37be844f39bda6d551bd7d5e91bd7b3ee4bd5bf9ecbd482c64bd166e26bcf43956bc62989dbc346a2ebbb2d512bba7e2a8bb9b624dbb68980e
  | 7, 10 => 0xe22be860e2269ec9e1f6455ae1ed1569e1e899f6e182e072e13de105e0cf0ae9e02ea024e01c9ac7deea97d0dec4a539de50faa1de12c691de096a95dda7b50cdd5f9754dd455094dc40dd8fdc2eb288dc198727dbef145fdbc2816ddb8b9fa6db8828b0dae575d8dad63e3ada5a3b75da208f12d9ec8cf9d969bdaed8b3a6c1d7f60505d74b9fccd6fdad3fd6ecf6dfd64c5e49d633f60ad62bfc3ed6076318d6031b37d5fe0f03d4a41cafd4a27a0dd437a539d411b917d40d082cd3cffe8dd395ba5ad322fe80d2c8d0b7d2c617f7d1d09864d1b12bfdd16d7dc2d16adf34d0e8f49cd0298d22d02833bacf007eb0cefcf6b9cdd1fc9ccd2dcdf1cc88d239
  | 7, 11 => 0xf4a87c20f494a606f48dc47df48a4053f47418e3f3381735f335300cf30f840bf3077764f2467e6df1ee5b8bf1e044bff1a6c6a7f0c94cbff0b53a11f0af8180f0759afdef189e53eedf4630eeaa9cb3ee0f2c2aedf954c9ede010e7edbdd211edb1d2a7ed0aba31ecbb661cec25266aeba62559eb8a2c20eb7388ebeb477ce2eafa1bbcead19e9beab89a10eaa90770ea9cd0eaea86bbddea450fffea3b2c37e9d2a346e8bdf12de8b96856e83f33b2e7e1bd1ee7e12112e7c94e67e776c717e75a83ace6f19e3ce603d098e5fd3d0de5eb0704e5d574bbe5d3c32de5605c9be4cb9d88e4ae3a4ae485ba91e3d9d697e3aa4360e36d6b55e32084a6e31ab5a9
  | 7, 12 => 0xff6babe3fefc7330fef49eacfee102d9fed01455fece742dfeb05e48fe3e28e3fe369bb6fda24ee0fd58f673fcd36892fc9a315cfc792c06fc5978d2fc15004efb9b0fd5fb48fb2efb1d43cffb0291e7fac76612faa06856fa73d564f9dfdaf8f968ac25f9573119f906bdb1f8718d19f860be5ef85763bff855826cf8534844f7bb82e7f7aedcd5f7ae3510f783d16bf766e720f7481018f5f1064ff5b1eb95
  | 8, 0 => 0x1398ef50137f559c13741cbf136e7e0313172ba712dcf80212afea60127e0843120d0f3e12034bf411aa665d11a74fbc1147512f1134d98b10cf47f71088948f100673930fd78a7a0fc3b1df0f6354fd0f5129f60f3808bd0f0eb80d0dcb36fc0dadfa5a0d7d6c860d3268a60c96cc030c773f860c5d09e50c3965cf0bfe0a830b0609310adca4e30ab35a530a7b81a90a79ceff0a7084620a6e173a0a39349c0a332f510a1fa6d609b19a3509362f25090539cd08f35af207c4f17b072f7f9a06b831c8069910f80611f02b039fa6b50335e21d030b9f2e02c61e3b029f3d0302211b0c0207384501203cb5011ae94c00ddf2a300cfb35b0028e6e6002734cd
  | 8, 1 => 0x2b61d0852b1fd4852adb030f2a92cbe42a709c152a4383fa2a23fcd82a134ad929cf964b29c14690292cd5a028e43b1e28d33cda28c111d327b71d74277001772629e4ba2603f20d25c7729b254a64ef25050bbd24582c842406283b23d4433c23511c7e224ab559211ed87820e76f1520d53b2f20d44a152073dbac20413c611f6c42e51f598dcd1ebe6d631e6c691a1de811f31d6cc1251d29cf891cf51ab41cca14431c4f9d401c429a3b1bfa5e071b7a5e6c1b0398801afe2ed51a8a871e1a69146e19d9378519adf71319056fde18d249fc17d0b1b8179e9253168f19c11634e8be1526407d14e4c63814a557e013f1825713e03d4013b9b29913a62290
  | 8, 2 => 0x4273a13c4210a9cf41a5e610416b83fa4129e34b40bb7374404bf1993f22939f3ea9d6383e8e344a3e70b6583e26646d3dd5d1c13d79f0be3ceb48163c5a87423bef7fd43b6409d33ac240543ab9038339b58883394fb8b4392c4c5d38b59803379bce5137933a5537839df33758d8c136c21e2336b8da2f3665029135d682b235c8138a35a63ddb351f28e73517af4534ee810e3415ef49340a2dc33380ffa7331bd8e232ebe777326090e2321af59831a90883316461b031604e1430f8a76830ef0df930be63352efa42272ee480802ecb0af82e8161812e4d59812de250752dc2dfc42d964cd22d8ab2772d85324f2d616a342c54b4db2c1b908a2b760615
  | 8, 3 => 0x5a04d7e259e10fc758afec95583fe4dd582b812f5709eed656bd2aed56bc14ea566fec9355802c59555817c955432b30547a381d52f4ce4052da947052d7e4e852c743405288adbf528823fa5259d3f652564fcc520cb61851b693ab4fd860234fb656414f3dc68f4f23b3f54ef8d9b44ea4dd984d5b0f1f4c9babef4c197ce34beff0934b8bd0864b7de2204a13c5714982a83a48c49ed04881287348729a87485d335648262bfc47aa8650479eb2bf4763d5124747e7a84729fcca46a7880d467d24f3466ebc01465f8381462e36a1462a81b7460f732745f21165454ab35b451c491b44e8ce4a44cc331244a1f9124464ac9d43b41024431145a442890576
  | 8, 4 => 0x6ecbe70b6e9f6f316e99fac66def1a866ddf9bf86ddf391b6db13d6a6d9071996d7021b16caaddd26c3fb0cc6c2af9786c21c35c6b6945db6ad2bbe86aad1ab56aa6156169c6793a69a020e96990f2506905f1de6845dcd76810f87c67c38335670c27f966a00faf668492776633c4bb66337e2b65cf86ba65a3f96a659bd6d46589e6d0632cf89862fb681962e4a8246256236e61c4ca0961aab76f619d587e61437d3a611f4c9560de9ed75ffebdc45fe8db155ed814615ec4e5225e76f40d5e46c38d5e10b92b5df314645d2251fb5d220a4f5cf92bd15cd9d4965ccd19515c99a7b05c09abb45b642e405b5f44915b104e755a659f515a4f1bf45a3189ca
  | 8, 5 => 0x7f4e6f717f3218677f07cb617eb1fcf27e6cc9217e439ce07e29b6107e1a41d17dbe67387cd1c3137c5139427be7163e7be224367be06ce07b6994847b560a617b4f81ea7b34b1e67b0689127b0410d47a915ed17a7d51517a72d5957a4dbe1a7a4a86af7a32246e79eed83c79eac4a478bbf1df789c2ad67824a817781bbe887761408c7703944876f5200b7656ba3b763302ef75ae762f75a3384475799391756a51b37546e97a744b2fc67433b9e773f2d57473d8428573d65445739aba4d72f0848b72de8bd97265fc27724be98d722f1a60716e180b712e11c770c409cc709f29e0709007b37014b70e6ffb47d66ff842d26fe72bac6f18262b6efb5b9c
  | 8, 6 => 0x971b78fa971b0b0c9598196694964da3948b205493ef512a93bd736392b87b08924c0e44923e8a8f92271bc392251e7692239134916cbbed913ca0a89117501e90bdf752904481bd9016997d8fd5b8278f7e85b78f76f72b8f532f108f0439188e51afca8d8d8c8c8d7d2b808d7050208ca08ee28bf9ac1f8b44b64e8b313f378b2dbb0d8af104c38aebb8cd8abc432d8a59084f8a31c07589aaf21e891d8b73887fc3178836d176878f7c00873abcfc873a7812869920c38679d8ee863e8dca84bd328384833e2e84554d61841082cd8379858d8335bccb8319792382912c5381a0fddb80f8674380bf2f2980a4cea980761e00805cdfa18059a2527fd0a08c
  | 8, 7 => 0xadb40031ad512624ad3efc7bac88f15aac857047ac0707d9ac040c56ac03c689aba938e9aba72f48ab8d39dcab658904ab623f55ab5143c1aaab0016aa83b7faa87d0737a854886da8249728a7d6ccb2a7b45779a7451c10a7325707a69ea38aa6132c8fa5efcd55a5b90342a5979a20a381d7eaa2dc573ea2856c09a22ad984a1f93924a1227608a11191f4a0580e3aa01ea3699fdffdca9f796eda9f7083209e7fde839e3da5289e2ebeaa9d9b0b2d9d99e6009d74f3089d5b548d9d4346a79d31aa1e9cc887c49cbba7049c702a6a9b2729919abe4f199a1ae87b99f3538199e605dd9980045f99563c299953801d98a02c339856c76d97c1956c973ed5bb
  | 8, 8 => 0xc6d9260ec6ac745fc665ab70c5abd254c57e8c6bc56e85b2c4fea445c4c3a943c439c78cc401c7bcc397ce49c35c2706c31a71ffc29e68eec24a4dcbc2054b3fc1c961a3c1c7c6d9c1a239bcc1a17268c05ae385c01f313fbe9151c1be46a967be3cff8dbe137c31bdadf2e6bceb6dddbcb08eaabca839f7bca76cc7bc61b383bbe65413baf6b536ba7e2584ba5dd02cb917cd8fb8a6039ab7f3667ab777c4cfb6e81122b6c6f64cb64c94f2b4e46663b4ca53c9b3a73663b398956eb36f1e86b3294770b2eae545b2aee19fb2840b19b270e6dfb1b9b89cb1969067b1835a13afe6373aafb0ccd5af29480eaf18598aaedf1bd4ae42d19aadeac070ade478c5
  | 8, 9 => 0xdd999779dd2676c2dcae7700dc400327db9cc1d4db9571fcdb1f1e4fdb17a115db1011a3dad0c3ddda67937eda3bba91d9997548d980a4dad962ace9d92f797bd90dbaecd8bf007fd76b586dd7575791d744e4e4d70629ebd64c5e49d5a17579d56e1b5dd54d50f2d4f48d21d4950c5cd46d5c29d4029aa7d3e96be5d395ba5ad3261dd9d303e22ad2ef6187d292fa8ed220727dd1d1994cd134612bd0cad57ccf7e006acf56029bcf2bfc21cf1e1ca8cee4c0d7cdfdc547cd75390ecd6a2309cd3d5fe9cd2c68a3cd1adb1fccf611f9cbc2a3a1cb9ed109cb4cccc0cb0bf4d2caff024acacc134fcaada87dcaa8a944c9c5b1c5c93813c2c8056c20c74fc98c
  | 8, 10 => 0xf783d16bf7705476f6b1a46cf5d284e5f4e5aef1f4a87c20f3f7ad9df2d80fa1f2d2750bf29d48ebf2721ab8f2301733f1585dc2f1551f9cf0ca0198f0c94cbff09d6ea6f062e301ef602a22ef463ff4eef0d408ee43f5cfedd61869ed4cb68cec49cb77ec02065ceb9a0147eb6e52dfe955a311e7b46f4be7a23e5ee7919837e7484ecae6c9add1e6b6c017e646e807e642a797e60659a2e5e6e061e5b3348ae5605c9be548998ee5443967e5439b84e4fa4eb6e4f1973be4ee52bee3e7eb29e3db6be9e2b31bb3e2699555e0ad28e6e052c65fdffc3c88dff6d8e6df995cf2df7e4a35df752a01df632782df333469deea97d0ded08536de2301cdddcd7784
  | 8, 11 => 0xff6babe3ff26a433fea82cddfe1aa226fe02d276fd95197efcfd74c7fc959272fc1715cdfbd7cab9fbb7c077fb615ed6fb443382fb0f5a8dfa3b72c5f886cad6f855826cf8213c27f7e6f7f4
  | 9, 0 => 0xf98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c439c78cc2f82f95be137c31b777c4cfb398956eb2f317faaa83b7faaa179779a31aba40a11191f4904481bd85e9baae7be7163e7b9511f56aa6156163e0daa35c4f4d0e586cdc5d4d8b8bdc4328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272a92cbe419d9378515d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff06b831c80542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffff00000000ffffffff00000000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeefffff0f0fffff0f0fffff0f0fffff0f0ff00ff00ff00ff00ff00ff00ff00ff00fcfcfc00fcfcfc00fcfcfc00fcfcfc00eeeeeeee00000000eeeeeeee00000000ffffffffffffffff0000000000000000
  | 0, 1 => 0xffffff00ffffff00ff00ff00ff00ff00ffffff00ffffff00ffffff00ffffff00fff0fff0fff0fff0fff0fff0fff0fff0cccccccccccccccccccccccccccccccceeeeee00eeeeee00eeeeee00eeeeee00fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfffff0f0fffff0f00000000000000000ffff0000ffff0000ffff0000ffff0000
  | 0, 2 => 0xee00ee00ee00ee00ee00ee00ee00ee0000ee00ee00ee00ee00ee00ee00ee00eeeee0eee0eee0eee0eee0eee0eee0eee0ffffffffffffffffffff0000ffff0000ffff0000ffff00000000000000000000ffffff0000000000ffffff0000000000fffff0f0fffff0f0f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 3 => 0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0aaaaaa00aaaaaa00aaaaaa00aaaaaa00aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ff00ff0000ff00ffff00ff0000ff00ff0000000000000000ffffffffffffffffcccccccc00000000cccccccc00000000fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0eeeeeeeecccccccceeeeeeeecccccccc
  | 0, 4 => 0xaa55aa55aa55aa55aa55aa55aa55aa55cccccccccccccccccccccccc0000000055555555ffffffff55555555ffffffffffffffffcccccccccccccccccccccccceeeeeeeeeeee0000eeeeeeee00000000ffffffff00000000cccccccc00000000ffffeeeeffff0000eeeeeeee0000000011111111ffffffff11111111ffffffff
  | 0, 5 => 0x3333333333333333333333333333333355555555555555555555555555555555fcfcfcfc00000000fcfcfcfc00000000000000ff000000ff000000ff000000ff0000ffff0000ffff0000ffff0000ffffffff0000ffff00000000ffff0000ffffffffccccffffcccccccccccccccccccc0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  | 0, 6 => 0xeeeceeec00000000eeeceeec00000000000f0f0f000f0f0f000f0f0f000f0f0faaaaaaaa55555555aaaaaaaa5555555500000000ffffffffffffffff00000000fe00fe00fe00fe00fe00fe00fe00fe00ffff0000ffff0000eeee0000eeee0000cccccccccccccccccccc0000cccc000000ff00ff00ff00ff00ff00ff00ff00ff
  | 0, 7 => 0xffffffff00000000eeeeeeee00000000eeeeee0000000000eeeeee0000000000ffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff000000000003030303030303030303030303030303f0f0f0f0f0f0f0f0e0e0e0e000000000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0aaaaaaaa00000000aaaaaaaa00000000
  | 0, 8 => 0xffff00000000ffffffff00000000ffffaaaaaaaaaaaaaaaa5555555555555555eeeeeecc00000000eeeeeecc00000000ff00ff00ff00ff00ee00ee00ee00ee00f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0cccc3333cccc3333cccc3333cccc3333aaaaaaaa00000000eeeeeeee00000000
  | 0, 9 => 0xffffeeeeffff0000ffffeeeeffff0000eeee000000000000eeee000000000000ff00ee00ff00ee00ff00ee00ff00ee0011111111333333331111111133333333ffccff00ffccff00ffccff00ffccff00ffffeeee00000000eeeeeeee00000000ff11ff11ff11ff11ff11ff11ff11ff11f0f0f0f0f0f0f0f0f0f00000f0f00000
  | 0, 10 => 0xff00ff00ff00ff0000ff00ff00ff00ffff00ff00ff00ff00ee00ee0000000000cccccccccccccccc3333333333333333ff00ff00ee00ee00ff00ff00ee00ee00eeeeeeeecccccccceeeeeeee00000000333333333333333333333333ffffffffffffcc00ffffcc00ffffcc00ffffcc00fffffcf0fffffcf00000000000000000
  | 0, 11 => 0xeeeeeeeeccccccccccccccccccccccccffffffff0000000000000000ffffffffcccccccccccccccc888888888888888800000000ffffffff00000000ffffffffffff0000ffff0000eeee000000000000cccccccc33333333cccccccc33333333ffffffffffffffffcccccccc0000000099999999999999999999999999999999
  | 0, 12 => 0xffffffffffffffffffffffff00000000ffffffff000000000000000000000000aaaa5555aaaa5555aaaa5555aaaa5555ffffffffffffffffeeeeeeee00000000eeeeeeee000000000000000000000000aaaaaaaa88888888aaaaaaaa88888888cccccccccccccccccccccccc88888888ff0000ffff0000ffff0000ffff0000ff
  | 0, 13 => 0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0affffffffffffffffff00ff00ff00ff00ff00ff00ff00ff000000000000000000eeee0000eeee0000eeee0000eeee0000aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0000000003333333300000000ffffffffeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaa11111111111111111111111111111111
  | 0, 14 => 0xaaaaaaaaaaaaaaaaaaaaaaaa00000000ffffffffff00ff00ffffffff00000000aaaaaaaaaa00aa00aaaaaaaaaa00aa00ffffffffffff0000ffffffff00000000cccccc00cccccc00cccccc00cccccc00fffffafafffffafaaaaaaaaaaaaaaaaaffffccccffffccccffffccccffffccccffffffff55555555ffffffff00000000
  | 0, 15 => 0x88888888888888888888888888888888fffffff0fffffff0ff00ff00ff00ff00aaaaaaaaafafafafaaaaaaaaafafafafeeeeeeeeccccccccaaaaaaaa00000000ffffeeeeffffeeeeeeeeeeeeeeeeeeeeffffeeeeffffeeeeffffeeeeffffeeeeffffff00ff00ff00ffffff00ff00ff00ff00ff0000000000ff00ff0000000000
  | 1, 0 => 0xccccccccffffccccccccccccffffcccc11115555111155551111555511115555ccccccccccccccccccccccccffffffffffffaaaa00000000aaaaaaaa00000000ffffffffffff0000ffffffffffff0000ffff000000000000ffff000000000000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaffaaffaaaaaaaaaaffaaffaa
  | 1, 1 => 0xf0f0f0f0f0f0f0f0f0f0f0f00000000ffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffccccccccffffffff00000000aaaaaaaaffffffffaaaaaaaaffffffffffffffff00ff00ffffffffff00000000ff000000ff000000ff000000ff000000ff00ff0000000000ffffffff0000000055505550555055505550555055505550
  | 1, 2 => 0xffffcccc00000000ffffcccc00000000ffffaaaaffffaaaaffffaaaaffffaaaaaaaa0000aaaa0000aaaa0000aaaa0000fffffffff0f0f0f0fffffffff0f0f0f0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0aaaaaaaa88888888aaaaaaaa00000000ffffffcc00000000ffffffcc00000000fefefefe00000000fefefefe00000000
  | 1, 3 => 0xffffffffffffffffffffffffaaaaaaaaffffffff00000000ffffff0000000000ff00ff00cc00cc00ff00ff00cc00cc00ffccffccffccffccffccffccffccffcccc00cc00cc00cc00cc00cc00cc00cc0000000000ffffffffffffffffffffffffaaaaaaaa00000000ffffffff00000000aaffaaffaaffaaffaaaaaaaaaaaaaaaa
  | 1, 4 => 0xaa00aa00aa00aa00aaaaaaaaaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaeeeceeeceeeceeeceeeceeeceeeceeecfefefefef0f0f0f0fefefefef0f0f0f0cccc0000cccc0000cccc0000cccc0000f0f0f0f0f0f0f0f0a0a0a0a000000000ffffffffccccccccffffffffcccccccceeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa
  | 1, 5 => 0x55555555505050505555555550505050fffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffccccffffffff000000000f0f0f0f0f0f0f0f0f0f00000f0f0000aaaaaaaaaaaaaaaaffffffffffffffff0000000000000000aaaaaaaaaaaaaaaaffffffffffffffffccccccccccccccccffffccccffffcccc0000000000000000
  | 1, 6 => 0xffffffffff00ff00ffffffffff00ff00000033ff000033ff000033ff000033ff22222222222222222222222222222222fffffffffffff0f0ffffffff00000000000000000000000000ff00ff00ff00ffcccccccccc00cc00cccccccccc00cc00ffffffff11111111ffffffff11111111eeeeeecceeeeeecceeeeeecceeeeeecc
  | 1, 7 => 0xffffaaaaffffaaaa0000000000000000000000000000ffff00000000ffffffffeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaffffffffeeeeeeeeffffffffeeeeeeee030f030f030f030f030f030f030f030f115511551155115511551155115511555555555555005500555555555500550000005555000055550000555500005555
  | 1, 8 => 0xeeeeeeeeeeee0000eeeeeeeeeeee0000ffffeeee00000000ffffeeee00000000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa00005555000055555555555555555555aaaaaaaaaaaaaaaa0000000000000000ddddddddddddddddddddddddddddddddff55ff00ff55ff00ff55ff00ff55ff00ffffffffffffffffaaaaaaaaaaaaaaaa
  | 1, 9 => 0xeeeeaaaacccc0000eeeeaaaacccc0000ccccccccccffccffccccccccccffccff00000000000000005555555555555555ffaaffaaffaaffaaffaaffaaffaaffaaaa00aa00aa00aa00aa00aa00aa00aa00ffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000eeeeeeeeeeeecccceeeeeeeeeeeecccc
  | 1, 10 => 0xeeeeeeeeeeeeeeeeeeeeeeeecccccccc55555555000000005555555500000000eeeeeeeeeecceecceeeeeeeeeecceecc00003333000033330000333300003333fffffff000000000fffffff000000000ccffccffccffccffccccccccccccccccfffffcf0fffffcf0fffffcf0fffffcf0ffeeffeeff00ff00ffeeffeeff00ff00
  | 1, 11 => 0xffeeffee00000000ffeeffee00000000aaaaaaaabbbbbbbbaaaaaaaabbbbbbbbaaaaaa0000000000aaaaaa00000000000000000000000000ffffffff0000000033333300333333003333330033333300aaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeaaaaaaaaaaaa0000aaaaaaaa00000000ffffffffffffffffeeeeeeeeeeeeeeee
  | 1, 12 => 0xf0f0f0f0f0f0f0f0fff0fff0fff0fff0ffeeffeeffeeffeeffeeffeeffeeffeeeeeeeeeeeeeeeeee0000000000000000ffff0000ffff0000ffffff00ffffff00eeeeeeeeee00ee00eeeeeeeeee00ee0000000000000000003333333333333333cccccccccccccccc0000000000000000eeaaeeaa00000000eeaaeeaa00000000
  | 1, 13 => 0xccccccccffffffff00000000fffffffffefefefefefefefefefefefefefefefeaaaaaaffaaaaaaffaaaaaaffaaaaaaff11111111111111115555555555555555ccccccffccccccffccccccffccccccffaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee000000000000000000000000ffffffffee00ee00cc00cc00ee00ee00cc00cc00
  | 1, 14 => 0xffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000cccccccc88888888cccccccc88888888ffffffff000000ffffffffff000000ffeeeeeeee00000000aaaaaaaa00000000000033330000333333333333333333331111111155555555111111115555555555555555555500005555555555550000
  | 1, 15 => 0xf0f0f0f0fffff0f0f0f0f0f0fffff0f000000000eeeeeeee00000000eeeeeeeeaaafaaafaaafaaafaaafaaafaaafaaaffafafafafafafafa0000000000000000fffffffff0f0f0f00000000000000000fffffcfcfffffcfcccccccccccccccccfafafafafafafafafafafafafafafafa00ff00ff00cc00cc00ff00ff00cc00cc
  | 2, 0 => 0xffffffffffffffff00000000ffffffff00000f0f00000f0f0f0f0f0f0f0f0f0feeeeaaaa00000000eeeeaaaa00000000f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f503030f0f03030f0f03030f0f03030f0fffff0000ffff0000ffff0000ffffffffeeaaeeaacc00cc00eeaaeeaacc00cc00eeeeeeeeeeeeeeeeeeeeeeee00000000
  | 2, 1 => 0xcccccccc00000000ccccccccffffffffcccccccc0000000000000000ffffff00ffffff000000000000000000ffffaaaaffff0000aaaaaaaa00000000aaaaaaaaffffaaaaaaaaaaaaffffaaaaf5f5f0f0f5f5f0f0f5f5f0f0f5f5f0f000000000aaaaaaaa00000000aaaaaaaa33333333330033003333333333003300
  | 2, 2 => 0xaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeee00000000ffffff0000000000ffffff0000000000ffffffff0000000000000000dddddddd00000000dddddddd00000000fffffffffcfcfcfcffffffff00000000eeeeeeeee0e0e0e0eeeeeeeee0e0e0e0fffcfffc00000000fffcfffc00000000f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
  | 2, 3 => 0xffffffaa00000000ffffffaa00000000ff00ff00ff00ff00ff00ff00ffffffffcc00cc00cc00cc00cccccccccccccccceeeeeeeeffffffffeeeeeeeeffffffffff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00fffffff0fffffff0000000000000000000000000555555550000000055555555
  | 2, 4 => 0x11111111000000001111111100000000fff0fff0fff0fff00000000000000000ccccccccffffffffccccccccffffffffaaaaaaaaaaaaffffaaaaaaaaaaaaffff000000ffffffffff000000ffffffffff22222222000000002222222200000000aaaaaaaaffffffffaaaaaaaaaaaaaaaafcfcfcfcfcfcfcfc0000000000000000
  | 2, 5 => 0xf0f0f0f0f0f0f0f0f0f0fffff0f0ffff33333333333333333333333300000000ddddddddccccccccddddddddccccccccffffffffffff0000000000000000000055555555444444445555555544444444000000ff000000ff00ff00ff00ff00fff0f0f0f0f0f0f0f0f0f0f0f0ffffffff55555555555555555555555500000000
  | 2, 6 => 0xff00ff00ff00ff00ff00ff00000000f0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfc00000000000000000000ffff0000ffff0000000000ff00ff0000000000ff00ff00000000333333330000000033333333ccccccccccccccccffffffffffffffff0000000000000000ccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaffffffff
  | 2, 7 => 0xff00ff0000000000ff00ff00ff00ff00ff33ff33ff00ff00ff33ff3300550055005500550055005500550055ffffff00ffff0000ffffff00ffff0000eeeeeeeeececececeeeeeeeeececececfefefefefefefefeaaaaaaaaaaaaaaaa0000ffff0000ffff0000ffff00000000ff00ff00ffffff00ff00ff00ffffff00
  | 2, 8 => 0xffffeeeeffffeeeeaaaaaaaaaaaaaaaaffffffff00000000ffffffffffffffff000000000000ffff000000000000ffff55555500555555005555550055555500aaaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaa00000000aaaaaaaaaaaaaaaaffff0000ffffffff00000000ffffffffff00ff00ffffffffff00ff00ffffffff
  | 2, 9 => 0xffff000000000000ffff0000000000ff00ff0000000000ff00ff00000000ffffffff00000000ff00ff0000000000ffffffffffffffffaaaaaaaa00000000ffffffffaaaaaaaa0000000000000000ffaaaaaaffaaaaaaffaaaaaaffaaaaaaffffaa00ffffaa00ffffaa00ffffaa00fffffcfcfffffcfc0000000000000000
  | 2, 10 => 0xf0f0f0f000000000f0f0f0ffafafafaf0f0f0f0fafafafaf0f0f0f0ffaaffaaff00ff00ffaaffaaff00ff00ffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f00000aaaa0000aaaa0000aaaa0000aaaaeeeecccceeeecccceeeecccceeeeccccfffcfffcfffcfffcfffcfffcfffcfffc
  | 2, 11 => 0xffffffffffffffffffffaaaaffffaaaaffffccccccccccccffffccccccccccccffffffffff000000ffffffffff00000033333333000000003333333300000000f0f0f0f0f0f0f0f0ffffffffffffffff000f000f000f000f000f000f000f000f55555555555555550000000000000000ffaaffaaffaaffaa0000000000000000
  | 2, 12 => 0xfffffffffff0fff0fffffffffff0fff03333000033330000333300003333000000ff00ff00ff00ff0000000000000000fff0fff0f0f0f0f0fff0fff0f0f0f0f000000f0f00000f0f00000f0f00000f0f00000000000000000f0f0f0f0f0f0f0f44444444444444444444444444444444ffffffaaffffffaaffffffaaffffffaa
  | 2, 13 => 0xffffffffffffffffffffffffff00ff0005050505050505050505050505050505ffffccccffffccccffff0000ffff0000ffffffffaa00aa00ffffffffaa00aa00fffffffffffffffffafafafafafafafafffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffffff000000000000ffffffffffccffccffffffffffccffcc
  | 2, 14 => 0xffffffffffffccccffffffffffffccccffffffffffffaaaaffffffffffffaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffff00ff000000000000000000ffffffffffffffffff000000ff00000000aa00aa00aa00aa00aa00aa00aa00aaffffffffffffffffff00ff0000000000fffffffffffffffffffffffff0f0f0f0
  | 2, 15 => 0xfff0fff000000000fff0fff000000000ffffffffaaaaaaaaffffffff00000000fafafafa00000000fafafafa00000000ffaaffaaaaaaaaaaffaaffaaaaaaaaaafffffcfcfffffcfcfffffcfcfffffcfc0000ff000000ff000000ff000000ff00ffffaaaa00000000ffffaaaa00000000ffffffff00000000f0f0f0f000000000
  | 3, 0 => 0xcccc0000cccc0000cccc0000ccccffffffff88888888ffffffff88888888fffffffffffffffffcfcfcfcfcfcfcfcffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaa33333333333333330000000000000000ffffffffffffffffcccc0000cccc0000
  | 3, 1 => 0xffffff00ffffff00ffff0000ffff0000ffffaaaaffff0000ffffaaaaffff0000fffff0f000000000fffff0f000000000fffffafafffffafafffffafafffffafaffffffffcc00cc00ffffffffcc00cc00ffffffffff00ff00ff00ff00ff00ff00ffffffffffffffffffffccccffffccccfafaf0f0fafaf0f0fafaf0f0fafaf0f0
  | 3, 2 => 0xf0f0f0f0fffffffff0f0f0f0ffffffffffffffffffffffffcc00cc00cc00cc00fffffff0fffffff0fffffff0fffffff0ffaaffaaffaaffaaff00ff00ff00ff00ffffaaaaffffaaaaffff0000ffff00000000ffff0000ffff0000000000000000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00
  | 3, 3 => 0xff000000ff000000ff000000ff0000fffffffffffffffffffff0f0fffff0f0ffffffff00000000ffff000000000000fff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffffffffffffffaa00aa00aa00aa00ffff8888ffff8888ffff8888ffff8888ffffffffffffffff8888888888888888ffffccccffff0000ffffccccffff0000
  | 3, 4 => 0xffaaffaaffaaffaaaaaaaaaaaaaaaaaa55005500550055005500550055005500ffffffffffff0000ffff0000ffff0000faf0faf0faf0faf0faf0faf0faf0faf0ffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000fafafafafafafafaf0f0f0f0f0f0f0f0
  | 3, 5 => 0xeeeeeeeeeeeeeeeeccccccccccccccccfffafffafffafffafffafffafffafffafffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff00000000aaaaaaaa00000000ffaaff00ffaaff00ffaaff00ffaaff00ffffffffcccc0000ffffffffcccc0000fffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0
  | 3, 6 => 0xffffffffffffffffffffffffccccccccffffffffaaaa0000ffffffffaaaa0000ffffffffffffffffaaaa0000aaaa0000ffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f055550000555500005555000055550000ffaaffaa00000000ffaaffaa00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x40180802005
  | 5, 0, 0 => 0x1c04068041800607010060a0080180c040682c1800603010060a058018100305004000960400c04070080180c04018080a006
  | 6, 0, 0 => 0x2006071183000c000400c0e1811001800080181c420c00300010030383040006000181c1f0607800c0003038080c0e801800080e01c181000300036080181c301a60001810030c86000c080181c020c00025c00080501c02170030001007008302c0060001810030505400c000a00c0e010604d80012018441810003000100f0380418006
  | 6, 0, 1 => 0x6c1003038045ec00018280e0115801800060707c182e00300010031681c30006000183e0c080b000c0607010060a02801c000303804182b0030000c0303830202a6000200607008a400c000400c020c14001800060401c182700300010030501c400060002006071309400c060400c140705801c00080181c022400301808030382c18007
  | 6, 0, 2 => 0x181017060e400c00030383e0c1c001800080181c6e0c0030000c0e060406c006000200607060d400c06070101a0506001c000303860342b00303810030501c02007000d010030383020c0e0200c0e0106001c000801860342800300010330380418006000180e320b83000c06040340e0b06001c00080181c023100300036080380418306
  | 6, 0, 3 => 0x1810172103000c000400c0e181300180008038304030003038100d03804180070001806072084000c000400c0e2f100018001b0400c0e4006300010071f85c18006000f40607130e000c000400c0e3e060018003d1e01c1838003000100308804180060006c0c0e0f83020c000d8200e010b831800080181c023b0030001003008e818006
  | 6, 0, 4 => 0x6c10030383040c00040f00e261c001800120203418100030000e01060c0560060002006480083000c002380c0e0c08001800060400c0e0c233000100303804180060000c0e01178ac00c060200c040c08001c000800830503000300010030391418006000200e012203000c000400c022f14001808080680c020c00380010032189870006
  | 6, 0, 5 => 0x2006071c14800c060400c040702801c0c510181c18102838009e030393818006000209a070083000c000d80c0e01060ad800080680c14010030001c120f83020006000200e170608000c000d8200601060a1800080389870300030001003038689800600018104b0386000c000400c140700801800080181c942900300010490380418006
  | 6, 0, 6 => 0x20060c100a000c000400c020c1c801800080190c020c003000100303968200060002006070c16400c000302006072c0018000303804640c0030000c080383020576000200e012b03000c001e80c0e0106001800060400c0e102ab0000e010b830560060006c10030389870c00041500e0106001800080181ca60c00300010010b83050006
  | 6, 0, 7 => 0x2006261c0a000c000400c0e611c0018000801804840c003000100a038046000600018c0070604000c000400c0e4a06001800080181c025f0030000601060a05600600020060706040bcc0002020060a00801800080181c025d0030001003038044c0060000c0e0c100ac00c00040f00e01060018000e0f830205c00300006070096c18006
  | 6, 0, 8 => 0x1806070619400c000d820060a03805800080181ca6260030000607130e0560060006c10030380418c000400c0e640618d800080181c4c6200301810030501400097
  | 7, 0, 0 => 0x180607028bc56007000000c0e0f83020006000181003060406c00700018100306040de0070000010070085c1800600018106e06040506d70001810073605c18007000181005060a060007000181007061ac6000700020060706040d400700018060734830560070001810030501cd00070019c7a030383020667000180607008305600700048100303830200070001810030501c30007
  | 7, 0, 1 => 0x6c0c080190c1810700018f403039b018007001e41078038302000700018100321830ee007001d81003038307000700048080303830200070013c10030380418007000200607061d4b800700018101f01830700070002006070083000137001d010030381418007000181003398405000700018100303830e4007001c410030380418007000181003060e072007001c01003038305c007
  | 7, 0, 2 => 0x18100303a1420007000182803088302000700018100303831080070020d040303831020070006c0c080181c182e700020060706204b8007000180610178a05600700020060706200b8007000200607029fcb800700018107e038302000700018100303830fa00700018dc0706040566d7000180e05060c056007000181003240141800700018100303830f8007000181003039ec18007
  | 7, 0, 3 => 0x19c1003218302066700018100306230500070006c0c080f80c181070022c1007060406000700018100303898700070006c0c080183020397000181810140c05600700038248a0383020007002241003038302000700018103c03830700070001810030383110007000181049038141800700020060743840b8007001d0100306040500070001806073984056007000181003038310c007
  | 7, 0, 4 => 0x200690038302000700020060c170a0b800700018100f038305c00700018060706230560070001810030618850007000181003060411e0070006c0c081e01c181070006c0c080181c1825700018103c03830ee00700020061106040b8007000181003038e05e007000180648060405600700020060706238b80070019c1003038305c66700234100306040500070002006070608870007
  | 7, 0, 5 => 0x481003038303c0070025c10030383070007000192c030625450007000181c8a060405000700250100303804180070001810070b8305c0070006c0c0801814182870006c0c080181c186b7000181003498305c007002341003038312400700018a203038305c00700234060706040560070024410030383020007000181007060e0600070006c0c080181c4c10700018100303898ee007
  | 7, 0, 6 => 0x18109d03830c40070006c0c0303814182b70019c103c038302066700018100d018280a0070006c0c080181c202f700018109c4d84050007000182803038305c137000181003039dc5e00700268ce080181c1810700020060700830560070000c0e0c170acb80070006d32080181c181070001806070618856007000181007062606000700020060702804fe00700018060c1c0a056007
  | 7, 0, 7 => 0x18100303861460070006c0c0306040502b7000181003060e144007000200607028bcb80070028410030d0405000700018100350030500070001938074d8405600703020060203830200080006c0c0803830203070027c100303830700070019c10030389820667000181007061dc600070001806070607456007002781003038302000700020060734830b800700020060700830b8007
  | 7, 0, 8 => 0x6c0c080181c18a77000200610178a0b800700018100f038405e0070028406070d0405600700048100d038302000700020dc0706040b86d7000200e05060c0b80070001810050b83050007002981003038e05e007000001003038304000600020062d0383070007000181003060785000700018100303a94180070019c1003038405e6670001810030382c180070002006a40380418007
  | 7, 0, 9 => 0x181003039fcd0007000181003038315e0070006c0c080181c183870001810035703020097000201810140c0b8007000180e050b830560070001806070607856007002b4100303830200070001810030604158007002ac0c080181c18aa7000181c0308830200070019c1003038304a007002981007060e06000700020060739840b80070019c1007060406066700018100303aa420a87
  | 7, 0, 10 => 0x180607060416c00700018280706040601370001c1810180acb800700020064806040b8007000181003062d45000700050100303804180070002006073480418007000187a030381418007002d01003038302000700018100706041666d700018100303ac85c007000182803038405e1370000c0e10178acb8007002c4100303830200070019c100303830d600700018100303ac018007
  | 7, 0, 11 => 0x180607062d456007000181003062f450007002f0100303804180070001810030604176007000187a03060405000700018100303831740070019c100303830706670006c0c080181c187770001810030383172007000180607028c8180070002006ae0380418007000200607028045e00700020060706230b80070001806070625570007002dc107806040500070000010030083050006
  | 7, 0, 12 => 0x1810070b83070007000181003498307000700018a203038307000700020060c0d0e0500070002006070083000c37000181003610305000700020060706188b80070001810c1038305c00700020060c1c0a0b800700018100f0383070007002dcf00706040560070000006070083056006000201a030380418007000200e0500830600070001810030383180bf7000200607060417c007
  | 7, 0, 13 => 0xc0e0c0d0e05600700018060761030560070006d4c080181c1838700018100303b1c18007003181003038141800700018280303830701370019c100303830ee6670000c0e0c1c0acb800700020060706074b800700258060706254b800700039140706040b8007000481003038305c0070006c0c080181d8a0c7000180607062f4560070006c100303814185c70001810030383188007
  | 7, 0, 14 => 0x181003038605e00700020060750030b800700328060706041920070006c0c080385c181070006c0c0801a4c18107000181007170bc600070006c0c510181c181070019c100303830700070006c0c080181c5eb570006c100306040505c700020060700830200070006c0c080781c1810700018100303b201800700018100321814180070002138074d840b80070002006070083000667
  | 7, 0, 15 => 0x1810076904060007000200e050b830b800700020060a03804200070001810070c0306000700020060706078b800703344a203038302000800021a003038041800700018100303b3c1800700018100303b3820007000181003038319ac370006c0c086601c18cb70001810030630072c370006c060706040565c7000181003038bcd000700018100302830720070000010030389870006
  | 7, 1, 0 => 0x18060c080e4560070001810030380418007000381003038041800700018109d038305c0070002006076c0041800700018100303b5c18007000481003038405e007000180607060b85600700018100303b585e0070006c100303814020c700018100303b541800700018060751841a8007000181003038a45c00700018064306040560070034c10030383020007000181007061a060007
  | 7, 1, 1 => 0x18100303b005ec3700018100303831bc0070001810031304050007000200607062d4b800700020060700aa41800700048100303831ba0070037010030383070007000200607028fc1800700018100303841b60070006c0c080181db40c700018103c060405000700018100306094500070004810070604060007001d0100303831b2007000181007063586000700018100303ac870007
  | 7, 1, 2 => 0x180607130405600700018100303b8c180070006c0c080181d64107000200607062f4b800700018100303841c4e170001810030501cd20070001810070630060c3700018100303b8018007000f4060706040b80070001810030501c0200700021be0303830200070006c0c080181c5c2f700018780706040560070001806070609456007000180808018280a00700018104b038305c007
  | 7, 1, 3 => 0x21cc0303804180070001810030383180e57000180607080bc560070006c0c080181c18687002dc107803830ea00700020060706098700070006c0c080181c300c7000200607320041800700048100303830700070006c0ce40181c1810700020060761030b8007002dc100303804180070006c0c08038305c307000180605060a056007000180607061ac56007000200e050085c18007
  | 7, 1, 4 => 0x6c0c087380c1810700018104903830200070006c0c080181c18d67000f40678038302000700018100303831180070001810071c0bc6000703020060a0604000098000180e0c080c056007002981003038041800700018e20303a8c5c00700018100302908180070002006070c068200070001810070b8312a007000181007148406000700018100a038146000700020061906040b8007
  | 7, 1, 5 => 0x6c0c08038405e30700018100303831d80070006c0c080181c0a0c70001810070b830d0007000181003038a47000700018100303bac200070020d0403038305c0070019c7a030383070007000200607060b8b8007000200607063a8b800700020060706041d2667000181007740307000700020064306040b800700018100303aa45ce17000200607009b0180070006c24080181c18107
  | 7, 1, 6 => 0x20060706094b800700018100303831e2007000181003039cc3c0070019c100303860180070006d12080181c18107000181003061dc5000700018100303831e000700018109d03830700070001010030380418007000181003038603400700020060706041de0070002006ee0380418007000203e0306040b8007000180607060e05600700020060c080e4b800700018100303831da007
  | 7, 1, 7 => 0x18100303831e60070006c0c080181c702f7000181003628305000700018100303841e4007000200605060a0b8007000200607061acb800700018100f03814180070006c0c0303830202b700018104b0383070007000180607061dc5600700020060713040b8007000200607060684a0070019c100303814186670006c0c080181c521070006c0c08018280e05700020780706040b8007
  | 7, 1, 8 => 0x1828030381418137000180607628305600700018100317ad4500070000c0e05060acb800700018100f06040500070006c0c08038307030700020060702830400070020d0403038405e007000200607080bcb8007000200607008305c007000200607063d470007002981003060e0500070019c10030604050667003d0100303830200070019c100321830700070006c0c084e81c18107
  | 7, 1, 9 => 0x19c10030383020fb7002980607060e056007000200607460bcb8007000181003088305c0070020d040706040600070019c060706040566670006c0c082581c181070002006070083000637000200e0c080c0b800700284100303868c4007000181017060405000700018100303be8200070002006f9038041800700018100706041f000700018a2030604050007003dc0cf60181c18107
  | 7, 1, 10 => 0x181c8a038303c00700020060702831fc007000180e170604056007000181003039d45e0070001806930604056007000200e0c460c0b800700018100303831fa007030200607028300009800018e20303a8c7000700018280306040501370001810cc0632c5000700018060717ad4560070000c1810140acb800700018100a038142e0070001810030383180fc7000181007028302c007
  | 7, 1, 11 => 0x200607060e0b80070006c0c710181d46107000181007062046000700018100303c041800700018100303aa470e170019c1003038987000700020060500830500070001998070632c56007000181007061d46000700018100303a045e00700018100303c001800700018100349aa42000700018a20303aa4200070002006ff06040b80070019c103c03830700070000010030380418006
  | 7, 1, 12 => 0x181003088405e00700018100303a385e007000200e01060406000700018100303c14180070002006070083000e57000181003820302000700018100306042060070019c109d03830200070000010030501c020060000c0e0500830560070019c1003038e05e0070001810070b83180007000200607008405e00700021980303804180070001a040303830200070020d04030383070007
  | 7, 1, 13 => 0x18100359040500070001810110604060007000181003850305c007000200607062321200700018100303842100070006d06820181c18107000181003039cc5c007000200607060e20e00700018100706238600070006c100303830205c7000200607061dcb8007000181003170bc50007000480607060400013700018106e038305c6d70019c1007060e060007000181003060420c007
  | 7, 1, 14 => 0x20060762830b8007000181003061a0500070019c100303830210e7001d01003038305c0070001810070c3a01800700018100303854180070001810030c030500070001810030632c72007000180607170bc5600700018106e03830210d700018100303832180070006c100303831185c70002006070642cb8007003181003038302000700018100c170a06000700020060a0386870007
  | 7, 1, 15 => 0x1810070083060007000201e0706040b80070006c0c080181c0a7f70001806070c030560070001810038801c0a007000181c1f038302000700020060734830700070020c100303804180070006c0c080181c1875700048100303814180070002006070083070007000180e0c170c056007000181003240305c007000181003038045e007000200607060e21e0070001806075904056007
  | 7, 2, 0 => 0x18100303814480070044c1003038302000700018100303861520070004810030604050007000200e1706040b800700020069306040b80070001810030635850007000181003088307000700144060706040b8007002341003038305c00700020060706164700070006c0c080181c18817000180607061a05600700020060717ad4b800700018100303c48180070002222030383020007
  | 7, 2, 1 => 0x6c0c0801844181070001810030630050c370006c0c080181c188e7000181010178a0600070004806070604056007000181c8a038305c007000180607063585600700020060a03804180070006cce080181c1838700019140706040580070000010030386034006000200607060420f15700050060706040b81370002198070632cb80070006c1003038041810700018100303c5018007
  | 7, 2, 2 => 0x180e10178c056007000181003240405e0070001806070283056007000181003039ec520070303808030503020008000181c08038303a0070006c0c08018305c287000200607060e230007001d01003038405e00700264100303830200070002006071f8302000700018100303814520070001806070645c56007000200607009381800700018109c03a6c5c007000200607060422c007
  | 7, 2, 3 => 0x46c0c088d01c1810700018106e03830706d7000200e010b83020007000200690038141800700018100303b6018e57000181c040683020007000181048060406000700020060706230700070006c0c03038305c2b7000181003148405000700018100303a305e007002841003038685c0070006c100303804180070001810030383021197001d0100706040600070001806070630056c37
  | 7, 2, 4 => 0x20060759040b80070006db8080181c183870002006078e030b8007000200607170bcb800700018060a0381456007000181003039cc7000700018109c0181c30007000181003039885e00700018109d06040500070019c100303831020070001810031c0bc500070006c0c080181cd20c70006c0c080181c020c70001810070623060007000180808018303a0070022c10030383020007
  | 7, 2, 5 => 0x6c0c08038141830700018104b0604050007001d01003038307000700018100303aa421207002c4100303830d0007000193a0706040560070047c100303830200070001806071c0bc56007000181003038745e007000200e0c170c0b8007000181007061886000700018111e03830200070006c0c080181e3a107000192c0303a545e00700018100c1c0a0600070006c0c080181c0a2f7
  | 7, 2, 6 => 0x6c0c080181ce6107000200607928421e007000180e0c1c0c056007000181003240307000700018100706074600070006c0c08018405e2870001810030383248007000200607061a0b8007000200607060424600700018100303b08d000703010a20303830200080002006070c030b8007000192c070625460007000181003038be440070002006070c0687000700020060706484b8007
  | 7, 2, 7 => 0x20060700830400070006ce8080181c1810700020060706358b8007000187a03038305c0070006c0c03038405e2b7000200607008312a00700234100303830700070001810070085c18007000181003038324e0070006c0c080604050307000187a03218302000700018100303ac8ea007002dc1078038305c0070001810030383130007001c01003038302000700018106e0383021267
  | 7, 2, 8 => 0x20060702830b80070006d1a080181c181070001810030c8305c00700018100303832560070019c1003038041800700018100706078600070006c0c080181c188c7002c410030381418007000181c8a0383070007000181007060425400700018e20351840500070006c0c0706040602b70006c0c080192018107000181003038785e00700018100394830200070001810030383250007
  | 7, 2, 9 => 0x18100303cb4180070006c1003038305c5c700020060700830d00070006c0c080181c186270019c100303830206670001810035484050e170002006070c004180070006c0c0801830702870303810030501c0a008000187a3c038302000700018109c03a6c7000700020060706300b8c3703038080303814180080019c100303830212c7000200e10178c0b80070020d04030381418007
  | 7, 2, 10 => 0x20060c460a0b8007000181003978302000700020060714840b800700020060a03814b8007000181003038425c0070001806075484056e170006c0c0303830702b70006c0c080181c181d7000181003218305c007000001003038045e0060028410030386870007000200607060e1d20070006c0c960181c189570006c0c0e4501c181070020d04030604050007000187a030389820007
  | 7, 2, 11 => 0x1810030383098007000181003061d45000700018100303b085e007000181003060e45c007000187a070604060007000213a0706040b800700018280324030201370002006071c0bcb80070002006070d04266007004c80c080181e621070000c0e0c080acb8007000001007008306000600018100303832600070002006070604040007000187a03038405e0070006c0c084e01d36107
  | 7, 2, 12 => 0x181003038147600700020060706041fc00700018103c2183020007000182803038302009700018100306204500070001810076103060007000180607060426a1370002006070280418007000181003029fc50007000200e0c1c0c0b800700020f00706042680070006d42080181c341070006c0c080181d400c7000181007060402c00700018101f018305c0070000c0e0c460acb8007
  | 7, 2, 13 => 0x200601060405000700022700706040b8007000181007060426e007001e8100303804180070001810076c05c18007000180607029fc56007000210403038041800700018100308814180070006c1003038405e5c700018103c038305c00700018100321898200070006c0c0801cd818107000180607061d45600700020960706040b80070006c0c08038142e0c70006c0c080181c181e7
  | 7, 2, 14 => 0x4f104030383020007000181003062385000700018100303cec18007000187a030383070007000181003218405e00700020060a0381402007000181003038304000700018100303832740070006c100706040605c70019c100303830c400700284100303804180070019c1003060e0500070001806070620456007002dc10780383070007000181003038985c0070001806070604272007
  | 7, 2, 15 => 0x181007060b860007001c4060751840b80070006d6e083c01c181070000036080181c020c6000181003080e45e007000181c03038a420007001c41003038687000700258100303804180070006c0c080181c18b5700018113e038302000700018104306040600070019c0607060e05600700018100303c7018007000181003038b85e0070000c0e0106040560070001810070632e7a007
  | 7, 3, 0 => 0x481003039cc2000700018100303832860070006c0c080181c1942700020060706042820070006c0c080181c18bd7000228007060427e00700018100303830d000700018100c080e46000700018100303b482000700018060c170a0560070006c0c3d0181c181070001810030386018007000187a0303830ee00700018100303832420070001810030c8307000703038100d0381418008
  | 7, 3, 1 => 0x3010100d018141800800021be03038141800700018104903830d0007000181003038328e00700020dc03038041800700519b8080181c18107002080607060428a0070006c100303830343870006c0c080181d840c70001810033483050007000181003038945e0070001810030383288007000181003008305000700020060754840b8e170006c100303830705c70002006070083180007
  | 7, 3, 2 => 0x18100303831ac00700018100706094600070006c0c080186418107000181003028bc50007000181003039ac5e007000200607130407000700018100321830700070001810030383021487
  | 8, 0, 0 => 0xc080181c0a0c0038000c0303830202e15802000060400c0e0ca60e0010005b820060706040b8008000181003038302000a5c0000c08a500c0e0c08002000060400c0e0c0835001000508181003038305c0080001810030501c34100040000c080181e4a0c08002000060400c0e0c0841c010000400c0e0c4d840b8008000181003060405c280040000d490400c0e0c0800200006042080607060b8010000004810030383020007
  | 8, 0, 1 => 0x18060706040574f004000ce060400c0e0c1c002000a60400c0e0c08170010000300df20706040560080001828080181c18100040000c080181c18a31c002000000d8181003038305ce00030200607060b85e008000181003039a4181000400010030383020302e002000060400c0e010604001000030200607060429c008000181003a681c18100040000c960400c0e0c17002000000302006070630186e00000181007080bc60007
  | 8, 0, 2 => 0x21380303830205c00400178060400c0e0c08002000060400c0e0c600b801000000181003038a420007000000c08018280e050038000c080181c300c1c002000060181c181015d4801000030200607028405e00800018100303830b2100040000c086600c0e0506002000060400c0f5106040010005b818100303830ea0080006c0c080181c18104ac0000c08a800c0e0c08002000060a020064806040010000400c0e0c0817000e18
  | 8, 0, 3 => 0x19c0c080181c18770040000c0801d580e0c080020001b0302006070628c2100003020060c60040720080001810cc0183020280040000c08aa80c0e0c1c00200006042080607080bc0100003020dc03038305c008000000c0303830202b0038000d540400c0e0c08002000060401c0a0c080c00100003020075303830200080001808140181c181000400264060400c0e0c08002000060400c0e0c084d4010000302006070283000e58
  | 8, 0, 4 => 0x10100303830205c0040000c080181c18100019a000060400c0e0c0846001000508181007060406000800019980303830202b00400000060401c183818001c00060400c0e0c08002590000302104070604060008000181c083701c181000400142060400c0e1017802000060400c0e0c0855c0100000018109d0383020007000000c080181c702f003800366703020060706042000060400c0e0c08334010000302006f90383180008
  | 8, 0, 5 => 0x1810030383118100040000c960401c18101800200083030200607028300100003020060702830700080301010030383136100048000c083701c1810001b6000060400c0e0c08568010000006c0c080181c202f7000181003038305c00acc00036060400c0e0c081fe000060400e20070604001000030200607060b800138000192c080181c202f00400000060412c0e0c08001c0006388200607060b8010000302006070604001588
  | 8, 0, 6 => 0x18100706300203000400036066e020060706042000a1030200607060e0010000400c0e0c080b8b800800018106e0181c202f00400106060400c181014002000060400c18101c0a001000030381003039cc200080001810820181c18380040000c080181d8010178020015d030200607060400100003020060706042b80080056c0c080181c1810004000001b030200e0c080c1c00060400c0e240604001000030201a03038303a008
  | 8, 0, 7 => 0x3dc36060400c0e0c0840000c080181c18109980200006af82006070604001000030381003038302000800020060706040b9090040000c080181db00c0800200074030200607060400100041818060706040560080001abc080181c18100040000c03038302038158020000801be40e0c081700100003020dc070604060008000181003038a418100040000c08018280e050600200000031c406075184000e000d81810030381418108
  | 8, 0, 8 => 0x2340c080181c181000400000080181c18102e001c00060400c0ea906040010004a0181003038305c0080006d42060400c0e0c0840000c080181c202f0004e000060400c0e0c1758401000a301810030383020008000000c080181d521070b800001b030200607060e1c000604034f0070604001000031c41003038405e00800018100303830702f004000360604208060706042000064b0200607060e0010000358010030383020008
  | 8, 0, 9 => 0x1810070285c18100040000c083700c0e0c1c0020001b0325810030383021000030200607060b8b800800000100303831185c0038000c030501c181015802000ab0d818100303830210000d81810f60181c181080006c0c080181c0a0c0040000c080181c18c01c002000060401c18101800027000030200607060b85600800018100303a8018100040000c710401c1810180020000607010060706040010000020d04030383020007
  | 8, 0, 10 => 0x6c0c080181c18c00840000d3c0400c0e0c080020000604398060706040010000302006070604000a88000000c080181c1875003800100303830205c648020000604590060706040010000d818100306040500080001810030383021630040000c08018280ea908002000086600c0e0c081700100003020060706042c4008002dc0c080181c18100040000c080181c181a170020001b030200607060405f0000302006190383020008
  | 8, 0, 11 => 0x1810033c01c182e004002d0060400c0e0c08002000a10302006070d040010004a0181003038405e0080001810030383020e9004002ce060400c0e0c08002000060400c0e1017d9801000030200607060e0001380006c0c083700c0e0c0840000c080181c1810005960001b0300c0e0c080ac01000031c410030383070008002980c080181c181000400000060400c0e0c40801c0094030200607061ac0100000018100303814fe007
  | 8, 0, 12 => 0x1ada080181c1810004002d8060400c0e0c08002000060400c0e0c5e84001000030203e030383020008000181c083c01c18100040000c0801dac0e0c08002000060400c0e0506254010004a01810070604060008000181003b501c181000400142670400c0e0c08002000060702006070607801000030200607080bc560080001810030383020005fc00000670400c0e0c1c001c0006045a4060706040010000002006070083020007
  | 8, 0, 13 => 0x1810035701c182e0040000c0801830209514002000060401c181018170010000400c0e0c0d04070008000000c08018305c2800380106080181c18102e002000060401c1810180ac010000400c0e0c080e0b80080046c0c080181c181000400036060400c0e0c0804e000060a0200607060b801000030200607080bcb8008000000c080184418100038000c080181c1810a28020001b031c410030383021000000181003038311c007
  | 8, 0, 14 => 0x20060a03830205c0040000c0801831461014002000060400c0e05061a0010005b81810780383020008000000c080181c020c00380128060400c0e0c1c002000060400ee2070604001000b8018100303830200080001810034501c182e00400000060181c182e15801c0006040340607060b801000b78181003038302000800018100303830216e004000ce060400c0e050600200c0e0400c140706040012000302006ee0383020008
  | 8, 0, 15 => 0x18e2080181c34100040000c080181c181a1c002000670300c0e0c080ac01000030200607060e0b800800018080801ab818100040000c080181c182e0019a00006070200e0c0832c010000302006070604001748000000c080181c0a2f00380106060400c0e0c40802000060400ee6070604001000030200607060e056008000181007060406172004000ce060400c18101400200006070201a070604001000000181003039a418007
  | 8, 1, 0 => 0x6c0c080181c181015c0000c140401c181018002000060400c0e0c080ec01000000181003039cc200070006c100303830205c0040000c080181c181071002000060400c0e0c0853c01000030200e0c080c29c0080001aea080181c181000400000060400c202f14001c00060400c18103f8a00100003010100d01830200080006d28060400c0e0c0840000006041b80e0c081b5c0000030200e05060c000e00030501003038405e008
  | 8, 1, 1 => 0x18100d0383020300040000c080181c202f0030e000003a02006070604000e000d818100303830341080001810ae03830203000400000060181c202f15801c0006040340607080bc01000030200607bc030200080006c0c080181c18102e40000c0303830207f158020017703020060706040010004d01810030383020008000000c080604050300038000c080780c0e0c080020017603020060706040010000302006ae038405e008
  | 8, 1, 2 => 0x1810cc0181c1810004000008d0400c0e0c08001c00060181c181015de801000030200607080bc006680001af2080181c181000400142060400c0e0506002000000302006070623000e00030381003038305c00800018100706040600061c0000c080181c181016002000060400c0a0c080a0010000400c0e0c081700115800018f4080181c0a0c0040000c084100c0e0506002000000301c1810180ac00e000302006780383070008
  | 8, 1, 3 => 0x181003be81c181000400036060400cf00706042000064b02006070283001000000200607060b8b8007002840c08018302028004000ec060400c0e0c08002000060400c0e0c08001cb00000018100303830c400700018100706040600033400000060400c183814001c00060181c0a0c080ac01000030200607548305c00800018117c0181c18100040000c084100c181014002000060a0200607060e001000035ec10030383020008
  | 8, 1, 4 => 0x1810030383300100040000c0801a280e0c1c002000000300c0e0c1c0ac00e00030201a030383070008000000c080181c181d0038000c080181c189b17002000943382006070604001000000192c03038312a007000181003038405f5c0040000006072280e0c08001c00000d81810030381418e0003022fe030383020008000200607060412a5c004002fc060400c0e0c08002000060400d5c07060e001000030200607060b8006d8
  | 8, 1, 5 => 0x19c100303830205c00400306060400c0e0c08002000080181c18a3081700100003020060706040010d8002840c084e81c1810004000001b03020060c080a1c0006046080607060400100003020060c080bc500080001810030381418c00040000c080181c181000606000000302138074d84000e000325810030604050008002dc0c080181c182e0040000c0801d580e0c1c0020001b03050100303830210005081806070604056008
  | 8, 1, 6 => 0x6c0c080680c0e0c0840000c0303830202f15802000a6030200607060b80100003020060c6004050008004c836060400c0e0c08400000a10400c0e1a08001c00060400c0e0c170c00100000018100303a8018007000181c080181c202f0040000c080181c18380019a000064b00c0e0c080ac01000c20181003038302000800018100303830441000400036060400c0e0c9884200006041b8060702830010000d81810035701c18108
  | 8, 1, 7 => 0x22800303830205c00400036060400c0e0c0832e001860302006070604001000030200607548405e008000000c08038142e0c0038000c0801e140e0c0800200006070200e0c080c001000000181003038303c00700018106e01830202800400036060400c0e0c0830e000060400c0e0c17001c300041818100303830200080006c0c0801a280e0c0840000c080181c18109e802000000d81806070604056e000302006930383020008
  | 8, 1, 8 => 0x19c10033c01c18100040000c0801e200e0c08002000000401c18101817000e0003038109c038302000800018dc0303830202b00400036060400c0e0c0819a000064b02006070630001000030200ea9060406000800018100303814180009c0000c0303830202bc3802000060181c18c0080ac01000031c410030381418008000001003038405e5c0038000c970400c0e0c0800200006042700607060b8010000400c0e0c081fcb8008
  | 8, 1, 9 => 0x80181c020c00300010030381418102e00200006070200607060e001000030101003038305c008002dc0c08038302030004002b61b0302006070604200000030200607062d400e0003630100303830200080006c0c0801c680e0c08400316060400c0e0c080020009f030200607060400100003020060c080a00013800018118a0181c18100040000d890400c0e0c08002000b7030200607080bc01000031c410030604050008
  | 8, 1, 10 => 0x181003038405eb500400036060400c0e0c08002000060400c0e0c084d00100004208060706040b80080001810030383020b80040000c710400c0ea908002000060400c0ea9060e001000000181003038317a007000000c3d0181c18100038014c060400c0e101780200006c70200607060400100003020062d03830200080001b1a080181c18100040000c710181c181015802000060400c0ec50604001000002dc10780383020007
  | 8, 1, 11 => 0x6400c080181c18100040016e060400c0e0c1c002000000302006190604000e000302006070626c70008002500c080181c0a0c0040003606070200607060420000604034060a0604001000000200607060687000700284100303830205c00400000060400c0ec206001c00060400c0e0c08001f9000030200e0c080c00165800018100303830700036c0014c060401c18101800200006c782006070604001000000200607060e0b8007
  | 8, 1, 12 => 0x2104033c01c18100040000d930400c0e0c08002000080181c0a0106040010000300c0e0c080ac019280006c0c080181c181036c0000c080181c0a0c2e002000000d820060706040b8e000302322030383020008000200607060405e5c0040000c0801be40e0c17002000060400c0e0c080022b000338200607060400066800258100303830205c00400036060400c0ea906042000060400c0e05060ac01000a306c0c080181c18108
  | 8, 1, 13 => 0x1810030606820280040000c040401c18101800200000030200607060b800e0003020060c080a0b80080006d6e060400c0e0c08400128060181c181015802000060400c0e0c1c001c30000400c0e0c60040b80080001810030383020009340000c08ca00c0e0c08002000a6030200607060e001000030200607060e0600080006c0c080181c189b084000ce060400c0e0c0819a000060400c1810140ac01000030101003038405e008
  | 8, 1, 14 => 0x6c0c080181c181070c00036060400c0e0c082aa000060400c0e10170bc01000030219803038305c00800018060706068202b0040001003cb81c18102e0020001b53018100303830210000d8181003038302030800018060706040565c00400000060407c060c08001c00060400c0e0c0853001000030200607066582000800018109c0181c18380040000d950400c0e0c08002000060a00c0e0c0800027000041b8060706040b8008
  | 8, 1, 15 => 0x1810033c03020280040000c140400c0e0506002000060400c0e0c0866c0100003020060702804180080006c0c084e00c0e0c0840000c0801be40e101780200006cd02006070604001000030200e0c080b8600080001810030383020b3004000100303830205c0004e000000302078070604000e00000181003038304a0070001810030383021990040000d980400c0e0c08002000710400c0e0c08170010003381810030383020008
  | 8, 2, 0 => 0x18f2080181c18100040000c140400c181014002000bc030200607028300100003022aa0303830200080001811400181c1810004002361b03020060706042000060400d5c070283001000030233a0303830200080001810f90383020300040000c080181c18103400200000030200605060a000e0000018100303830d600700018100303860181000400000060400c0e2608001c00060400f380706040010000301010030383070008
  | 8, 2, 1 => 0x18100306040500061c0000c0801a28181014002000000300c1810140ac00e00030219803038405e0080020c0c080181c182e0040000c140181c18101580200006cf0200607060400100000018100706040600070006c0c040400c0e0c0840000c080181c18106b002000060400c0e050600187000000180607028305600700018100d0181c0a0c00400194080181c18102e00200000030200607080bc00e000300cf0070604056008
  | 8, 2, 2 => 0x6c0c080181c1810174000100303830202b2e00200006071c4060706040010000300c0e0c080ac00c38000181003d001c18100040000c0d0181c181015802000940400c0e0c081700100003020060c0832c500080001810cc0383020300040000c080181c0a0c080020000628820060706040010000300d5c0706040560080001810030381418003340000c0801be40e0c1c002000066e02006070604001000030200e0c080c33e008
  | 8, 2, 3 => 0x3824080181c18100040000c08018280e0508002000080181c181a08170010000d81810037c81c18108002dc0c080181d641000400142060400c0e0c08002000060400c0e101780303000d081810030383020008000000c080181c18380038000c030383020cb15802000080181c18102e4fc01000031e8100303830200080001810030501c182e0040000c0e0181c18100004e000060400c181014000cd0007b81810030383020008
  | 8, 2, 4 => 0x36060400c0e0c0838000c080181c18c065802000060400c0ed8028300100000018100303830ee007000192c080181c181000400106060400c0e1017802000060400c0e101c0bc010000302006070668c200080001810cc0181c18380040000c080181c18c00030e000ab030200607060400100003023440303830200080001808820181c18100040000c080181c1810003ee000060181c181015800cd0000304810030383020008
  | 8, 2, 5 => 0x181003038334e100040000c0e0400c181014002000060400c0e0c1769801000030200607063002000800020067803830205c0040000c080181c0aa90600200006d2820060706040010000302007a403830200080020c0c080383020300040000c040400c140c08002000060401c18101c0c00100050818100303830c400800020060792830205c00400010030383021072e0020001b030200607060b8010000303810030381418008
  | 8, 2, 6 => 0xc080781c18100038000c0e0181c181015802000060400d520c080a0010000a020060706040b8008006a40c080181c181000400000a60400c0e0c1c001c000033820060706040cce0003020060a038405e00800020060706040b90f0040000c083700c0e0c0800200067030f4060706040010000302006070604001208000181003d401c1810004000360604330060706042000000302006076283000e0000020060702830b8007
  | 8, 2, 7 => 0x1810e60181c0a0c0040000c0303aa4181015802000060400c189b080a00100041818100303830700080002006ae03830205c00400000060401c2e0c08001c0006046ac060706040010000001810034983020007006a80c080181c181000400000062880c0e0c08001c00060400f2e07060400100003020060c080a0006d8002dc0c080181c0a0c0040000c080501c1810180020000003020060717ad400e0000020060c080a0b8007
  | 8, 2, 8 => 0x6c0c0803830203000400010030383020cb2e002000060181c189b080ac01000530181003038141800800020060706040b80061c00036060400c0e1017802000060181c181015800db0000302006070604001598000000c140181c181009b8000006043300e0c65801c000801a280e0c08170010005b8181003060405000800000060706040565c003800100d0181c18102e002000060400c0e0c086b001000031c410030383020008
  | 8, 2, 9 => 0x18100303831462e0040000cca0400c0e0c08002000080181c18102e000cd00053018100306040500080001810030501c18380040000dad0400c0e0c08002000060400c0ea94d8400100003020060c080a06000800000100303814020c0038000c080181c181000026000060400c0e0536030010000da0c0c080181c181080019c0c080190c181000400036060400c0e0c080e2000b70300c0e0c080ac0100003020060706040010e8
  | 8, 2, 10 => 0x6c0c080181c18380040000c040400c0e0506002000060400c0faf06040010000d81810030501c181080001810037701c0a0c0040000c080181c18100064a00006c70200607060e0010000300c0e0c080ac00e1800020060706230205c0040014c060181c1810158020000604270060c080a0010000300c0e0c080c0560080001811ae0181c1810004000ce060400c0e0c17002000060400c2207060400100003020060c080a000e18
  | 8, 2, 11 => 0xc080181c300c0038001c080181c18102e002000060401c18104a8c001000036cc100303830200080019c0c080181c4c1000400000060401c182e18001c00060400c0e0c1735801000d901810030383020008000181003038412a2f00400000060400c0eb208001c00060400c0e0c176c40100033818103c03830200080001811b00181c18100040000c9c0181c181015802000060400c0ea908001c3000000181003038b85e007
  | 8, 2, 12 => 0x19c0c080383020300040000c080181c188e080020000604034dc070604001000db01810030383020008006d40c080181c18100040000c080181c188c2e002000080181d520c081700100003010060706040560080020cce080181c18100040000c080181c0a0c17002000670400c0e0c080e001000338181003038405e0080001810030383021b400400000060400c0e0c34001c0083032080607060400100003020060706040b8008
  | 8, 2, 13 => 0x60400c0e0c6b001c00060400df20702830010000400c0e0c08170006d8
  | 9, 0, 0 => 0x302006070626c2000803020060706040006d800020060706040b800703020060754830200080303810030383020008030200607060400066803020060706041960080302006070604000c3803020068a03830200080001806070604056007030201a0303830200080302006ae03830200080001810030604050007030501003038302000800018100303814180070302006780383020008
  | 9, 0, 1 => 0x30200607060412a008000181003038305c0070d8181003038302000803020060a038302000841818100303830200080302006070604070008030219803038302000800018100303830200070302006f90383020008030200607060405c008030101003038302000803021380303830200080302006070604000e18530181003038302000803020060706040600085b81810030383020008
  | 9, 0, 2 => 0x302006070604000138031c41003038302000803020dc03038302000803020060706300200080006c0c080181c18107030200607060405e008032581003038302000850818100303830200080001810030383070007030210403038302000803020060702830200080001810070604060007000181003038405e00703020060706040fe00833818100303830200080302006070628c20008
  | 9, 0, 3 => 0x30200607060682000803020060706040b800803020060706040560084a01810030383020008
  | 10, 0, 0 => 0x1810030383020007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 49
  | 5 => 58
  | 6 => 67
  | 7 => 76
  | 8 => 85
  | 9 => 76
  | 10 => 67
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe381cffc1fc07f03f83ffff80003ffffffff800000000000ff9e3fc00780ffbffbf7efbf7f800000003ffff3ff07fffffffe0ff001fc00fc01f0001fff8003ffc0000000038e0700007ff1ffcffe00ff8000000780ffbe00000000003fffffffc0000000000000000000
  | 0, 1 => 0xf001fc00fc01f0001fff8003ffc3c007f003ffffc0007fffffffff0f001fc00ff81fffc1fffff03fffc3f000fc000003f0f78f1e3cf1ec0001e000007800001fbf7efbf7c03f000fc38e073fff7ff1ffcffef000000000000000000000000000000000003fff800007ffffff0000
  | 0, 2 => 0x1e000000000001fbf0003f7c03fe00ff001e03fef8001fbe000e0001e00000000ff81fbf7e03f7fbfffffffffff800007ffffff00000000000000000000000000000003c0000003ffffc0000000000000000000000e381cffc1fc07f03f83c38e78e3001e038ece6cd9b2cd9a
  | 0, 3 => 0xff81cffc1fffff03f83c0007800001e0000066cd9b2cd900001e00000000e3819b36603366bc0000ffff007c0000001fff000f00000000fffffffffffffffffffc3f00000000003f0f0000000000000000000e381cffc1ffc7ff3f83c3fe00fc001e03feff8f1e3cf1ec
  | 0, 4 => 0x1c7e073038601c4d9b3193736543f000fc000003f0f00000000000f1c7ffffff87f1c4dffffffffffffff80fc000003f0f78f1e3cf1ec0ff8000000780ffbe00000000003fff8000000003f0f000000000000ff8000000780ffbe00000000003c01ffffffe1fc0107ffffffffff
  | 0, 5 => 0xf03ffc0ffffff03c21c3870c384fc71871cffe1fc713193264d32650fc00000e381cfffc000000000003ff80ffc00003fff8000000000fffffffff0001ffffe0000003fffc000000000007ffff8000000ffff0fc003f000000fc3de3c78f3c7b3fffffffc71f8c00f80fe03f01f0
  | 0, 6 => 0xfc0000000000ffbc00000000003fffffffc01f8c00f800003f01f00e381c7300780e3b264c9934c9940007ffffffffffff800000000000001e000e001c0001fff0003ffc00000000001e000007efdfbe00000fc003f0000000001e3c78f000003ff80ffc0ff83fff8001fff000f
  | 0, 7 => 0xfffe000000780ffbe000000000000000000001e000000000000000000000000fffe0000000000000003c007f003f007c00000000000000f03ffc0f1c7e30002003800c00400000000000003fe0000000000000000000000000e3819806603302838e0000001e038ec80000000000
  | 0, 8 => 0x1fffffffe000000000003fffc38e78e33fe1fc713193264d32650fc0000000780fc3c00000000003c007f000000000007efc000fdf000000000e381cffc0000000000000000000000003fe07e01f80fc0ef03ffc0f0001f03c3e3c78f0384c38e0000001e03fef80000000000
  | 0, 9 => 0xff80000fffe0ffbfffffffc00000000000001e00000000000000000001e000fc0000001fff8003f7c3c01ff03ffe1fc010070e1c30e13f001fc00fc01f0001ffff8f3ffc03fe0000001e03fef80000000000f007fc03ff87f0041fff8107ffc4000000038e0000007f01fc00000
  | 0, 10 => 0xf001fc0003fe0fffe0007ffc003fc007f00000000000000000000000fc003f0fffff03c21c3870c384fc0078003f007c0007efc000fdf00ff803f000780ffbe00000000003c0fff03fffffc0f0fffffffffff00000000fffe00001fffffffc780000000000000000000000000000
  | 0, 11 => 0xff803f000000fc3de3c78f3c7b3fff80000000000007ffffffffff0fc003f000000e03183060c306200007fffc000000007ffffffffff00000000007800000000000000003f07f03c00003f0f070e1c30e13ffffffff00000fc3c00000000003f8187e0ffe1ff81c61c3871c389
  | 0, 12 => 0xffffffffffffffffe00000000003fff800000000000000000000000f1c61c730079f1c4d9b366c8c997fffffffc01e03fef800000000000ff800000000000000000000000038e00e0001e038ece0c1830c1880fc003f000000fc3d83060c306203ff80ffff0003ffffffe000000f
  | 0, 13 => 0xffffffff00780003203300c80643fffffffff007c0007ffe000fff0f001fc00000000000000000000000000000001e000007efdfbe00000e38000000780e3b3980660330280007f03c000000007ffffffffff0ff9e38c00780ffbf9b366cb366bc018700ffe1fc01001020410201
  | 0, 14 => 0xe39e38c00780e3b200000000003fffff003ffffffff800000000000e39e00000780e3b39b300033643fff80003ffffffff8000000000000000000000000001e3c78f3c78038e78e3001e038ece6cd9b2cd9a0fc003f0fffe0fc3dfffffffc7b3fff871cfffffffff80000000000
  | 0, 15 => 0xe00038000000e03183060c30623c007f003f007c0007ffe000fff00e39ffff00780e3b39bfe6ff37e83fe00fc001e038ec800000000000ff9e3fc00780ffbffbf7efbf7f83fe78ff3fff83fefffffffffdfef001fc00fffff0001fff8003ffc3c0000003f007c00000000000000
  | 1, 0 => 0xfc003f000000fc3dfffffffc7b3c71871cffe1fc713010204132650fc003f000000fc3dffffffffffc38e0000001e038ec80000000000fffe0000fffffffffffffffc000000000003fff80000000000000000e38000000780e3b39b366c8000038e7fe3001e038ecffff9b2fffa
  | 1, 1 => 0xffffffff1c7e3003e0000000000038e78e3001e038ece6cd9b2cd9afffe03f0ffffffffe0000000000038e7fffc01e038ecffffffffffffffe03ffffffffffe0000000000000000003f00000007ffe0000000f0000000ffffffffe00000000003c0007003fe07c71019326403265
  | 1, 2 => 0xfc00000fffe0fc3c0000000000038e78e33fff838ecfffffffcd9a000000000078000019b366c80003fff80003ffffffffff01fc0fe0f00000000e381cffc1ffc7f03ffbc38e00e0001e038ec80000000000ffc00000ffffffc3c000000000003fe000038fe73fff80000000000
  | 1, 3 => 0xfffffffffffffffff9b366cb366bfff80003ffffc00000000000000f0000000fc01f0001e3c0003c783ff07ffc3f007ff0f7fffe3cfffc00000000000000001e3c0003c7800007fffffffffffffffffffffff0e380000ffffffffe000000000003fff8ffc01e038ece6cd9b2cd9a
  | 1, 4 => 0x1e00000780e3b39b366cb366bffff8e33ffffffffe6cd9b2cd9a0fc1e3f000000ffbdfbf7ef3f7f83fe000038fe73fffff01fc0fe0f00000000000000001e3c78f0000000000000000038e000000000000fffe03f0fffffffffe3c78f3c7b038e78e3001e038ecfefdfbecd9a
  | 1, 5 => 0xf1c60000ff87f1c4c6401900c817ffffffff8e073ff07f01fc0fe0ffffe03f0ffffffffe00000000003fffffffc71f8000000fe03f00000e39e38cfffffffffffffffffffc0000000001e038ece6cd9b2cd9affffffff00000fc3de3c78f3c7b03f000fc00000000000000000000
  | 1, 6 => 0xfffffc00ffffffffffff8003ffc3fffffffc0007ffff80000000e1f0039e00c0078003821830608304bfff80003ffffffff800000000000000000003fe0fffe0007ffc003c3f00000000003f0f78f0000f1e0fffe1c03ffffffffe040810408043f078fc001e03f0f7efdfbefdfc
  | 1, 7 => 0xe39e38c000000000000000000000007fffc000000007ffffffffff0ff9e3fc00780e3b39b366cb366bffff8ff3fffffffffefdfbefdfeffffffff1c7e3003e00380fc0043c71871cffe1fc713010264d0205f1c61c00ff87f1c4c64c8000c983c71871cc0007c71300000003265
  | 1, 8 => 0xff8000000780ffbffbf7ef800003fe00003fff83fef800000000000e39e38c00780e3b3fbf66cbf7ebc71871cffe1fc713193264d32650e39e38c00000000000000000003ff187fcffe1fff1f79f3e7df3edf001fc00ff87f0001fff9937ffc3fffffffc01e038ece6cd9b2cd9a
  | 1, 9 => 0xe38000000780e3b3e3c78f000003f000ffc00003f0f78f1ffff1ef00000000ff87f1c4c64c9934c997f8e7fe33f1e7f8ecffff9b2fffa0001e0000000000019b3000336400007fffffff800007ffffffffff00000000000000001ffffffc00003fe00fc001e03feffefdfbef1ec
  | 1, 10 => 0xff9e3fc00780ffbfe3c78f3c7b3c7180003fe1fc713000000000000ff9e3f000780ffbffbf78f3f7f3c0fff03c0007c0f080000000e13f0000000fffffffc0000000000003ff80ffc00003f0f78f1e3cf1ec00000000ffffcffc1fffffffffbfffe7f003f1e7ffeffffe000fff0
  | 1, 11 => 0xfff80000fc79fffbe0000000000038e7fe3c01e038ece7cf9f3cf9b000000000078000000000000000000000003ffffffff80000000000f001fc00fffff00001c3870c384038e78e3001e03feffefdfbefdfe0e38000000780e3b200000000003fffffffc01e03feffefdfbefdfe
  | 1, 12 => 0xff81fffc1fffff03ffffffe7fff3f1e7ffeffffffbefffe0ff9e3fc0000000000000000000000000003ffffc0007fffffffff00ff9e00000780ffbffbf0003f7c000000003ffffc0f0870e1c30e130fc003f00000000000000000000038e0000001e038ec80000000000
  | 1, 13 => 0xfc1ffff000000001ffffffffffc3fe78ff38fe73ffffffdffeffff0fffe3ff00780ffff9b366cb367fc018700ffe1fc713193264d32650ffe03ff00000ffffe3c78f3c7bc38e78ff001e038ecfefdfbefdfe00000000000000001ffffffffffc000000000000000078f0000f1e0
  | 1, 14 => 0xfffffffffffffffffffc00000003fff800007ffffff00000fc0038000000fc3d83060c30623fff80fffffffffff8000000000f0ff8000000780e3b200000000003c0fff03fffffc0f0870e1c30e13f0061c73ff87f004064c9934c997c7180003fe1fc713193264d0000
  | 1, 15 => 0xe381cffc1ffffffff83c00078ff0000000007efdfbefdfe0fffe3ff007e0e3bf9b366ff366838e78e300000000000000000000fffe0000000000000000000000003f000fc000003f0f78f1e3cf1ec0e39e38ce3f9cfff3ff37fcbfe7c3ff80fc00ff83fff8001e3c000c
  | 2, 0 => 0xffffffff000000001ffffffffffffffffffc71f8c00f80fe03f01f00e38000000780e3b20000000000000000003fe1ffff37f33fcdfe6fffffffff1c7e3003e003800c07c000000003fff800007ffffffffff0e38000000780e3b3e3c0003c7803fe78ff001e03fef80000000000
  | 2, 1 => 0x3f0000000001e3c78f3c7b3fff80fc00000000000000000000f001fc000000000000000000000038e0000001e038ec800000000000e39e38c00780e3b3fffffff366800000003fe1f3ff07f33fcdfe0f0001e38c0000000019b366cb366bc0fff003ffffc0f0870e0000e10
  | 2, 2 => 0xff9e3fc00780ffbf9b366cbf7f80007f000000000007fffffffff00001ffff00000000000000000003ff180003fe1fff1f00000000000fffe03f0ffffffffe000000000003fe0000001e03feffe01f80fc0effc00000ff81ffffc0000000000038000e038e073ffc7fc1ff0ff8f
  | 2, 3 => 0xfe380000fffffe3b200000000003c007f003f007c0007ffffffffff0000000000000fc3de3c78f3c7b03fe7fffc01e03fefffffffffffff001fc00fffffffffffffffffffc00000003f007c0007ffe000fff0f001fc0000000000000000000000000071cc00000000193264d3265
  | 2, 4 => 0xf0060000ff87f004000000000003c007f00000000000000000000000fc1ffff00000fc3dffffffffffc38e7fffc01e038ece6cd9b2ffff0fffffff00000ffffffffffffffc00e0000001e000e0800000000000e39ffff00780e3b39b366cb36683f000fc00000000000000000000
  | 2, 5 => 0xe381ffffffc07f03ffffc0fff03fffffc0f080000000000ffc603f0ff87ffc7de3c78f3c7b3fff800000000000000000000000f1c60070ff87f1c4c60c1830c1903ff80ffc0ff83fff8001fff000f00000000e381cffc1fffffffffffc71871cffe1fc71300000000000
  | 2, 6 => 0xffe03ff03fe0fffe00000000000000000038e073fff7ff1ffcffef000000000001ffffe0000003fffc00000ffc000000000001fff000f0001fc0f0000000001c3870c384c3f000fc3fffffffffffffffffff0000000000000fc3de3c78f3c7b038e78e3001e038ecfffffffffff
  | 2, 7 => 0x1fc00000000001fff8003ffc3c007f03ff007c0007ffe1c3fff301c60073038601c4c00019340017c0000003ffffc0007ffffff00000ff803f000780ffbffbc7ef3f7b83fe78ff001e038ece6cd9b2cd9affffffff0001ffffe00000000003c007f003f007c0007fffffffff0
  | 2, 8 => 0xff9e3fc00780e3b39b366cb366bfff80003fffffffffffffffffff0001ffff0000000000000003ffffc0007003fe1fc000193264d32600e39e3ff00780e3b39b37fff367c38e0000001e038ece6cd9b2cd9a0001ffff000000001fffffffffffc007fffff007c0007ffffffffff
  | 2, 9 => 0xfffe00000001ffffe000000000003ff800000ff83fff80000000000fffe0000fc01f000000000000003fffffffc01e038ec80000000000ffffe38c0000000000000000000038e78e33f1e038ecffff9b2cd9a0001e000fffe00001fffffff36403f000fc00000000000000000000
  | 2, 10 => 0x1ffff00000000003f80fc07c038e000038fe73ffcff01fc0fe0ffe39fc00fc79fe3b3fff8003ffc3ff07ffc3ffffff0f7fffffffffc0fc003f0e381cffc1fc07f03f83c38e78e30000038ec8000000cd9a0fc003f000780fc3dfbf7efbc7b3ff07ffc3fe07ffff7fffffcffff
  | 2, 11 => 0xfffffffffffe0e3b3fffffff36683f000fc3fff83f0f78f1e3cf1ecfffe0000ffffffffffff80000003c0f80003ffffc0f08000000000000000000fffffffffffffffffffc3ff80ffc01f8000f800003f0000f1c61c7300000000000000000003f8e7fe300000000000000000000
  | 2, 12 => 0xfffffc00ffffffffffffff03fffc00000003fff80000070e1c300000ffe03ff00000000000000000003c0000003fe07fff07f01fc0fe0fffffffff00003003e000000007c00000000071f8c00f80fe03f01f001c00070000001c0c60c1830c193f8e7fe33fffff8ecffffffffffa
  | 2, 13 => 0xffffffffffffffffffff8003ffc3c71871cc7018c003003200d00600fc003f0fffe00001ffffffc0003ffff8003ffffffffe6cc000cd90ffffffffe3f9cfff3ff37fcbfe7ffff800038e073ff07f01fc0fe0ffffffffffffe0000000000000003ffffffc3ffffffffffffe3cfffc
  | 2, 14 => 0xfffe03f0ffffffffffffffffc7b3ffff8e33fffffffffffffffcd9a0e39e38cfffe0e3b39b366cb366bfffff0000000000000000000000fffffffffc0000001fff8000000038e00e3001e038ec80019b2000afffffffffc01f000000000000003ffffffffffffffffff01fc0fe0f
  | 2, 15 => 0xf0000000ff81fffc000000000003ffff8e33ffffffff800000000000e380000e3f9cfff200000000003f8e78e33f1e7f8ece6cd9b2cd9a0fc003f0ffffcfffdfffffffffbfc007f0000007c0000000000fff00e380000fffe0e3b200000000003fff800038e073ff000000000000
  | 3, 0 => 0xfc003f000000fc3c0000003c7b3fff80e03ffffffffe0c1830c188ffffffffe381cfffdffc7ff3ffbffffffe33ffffffffffff9b2fffaffffe38cfffffffffff37fcbfe7ffffffffff1e7f8ecffff9b2fffaf03ffc0f00000000000000000003fffffffc0000000078f1e3c0000
  | 3, 1 => 0xf001fc00fffe00001ffffffc000038e00003fff838ecfffffff000000000000ffffcffc00000000000038e78e33ffff3ffcfffffffff9ffffe0000fffffffffe3c0003c783fffff003f007c0007ffe000fff0fffffffffffe0fc3dfffffffc7b0000000038fe73ff07fcdff2fe0f
  | 3, 2 => 0x1ffffe381cffc1ffffffffffffffffffc0000000078f0000f1e0f001fc00fffffffc1ffffffffffff8e7fe33f007c0007ffe000fff00e39e38cfffe00001ffffffc0003fffffffc0000000000000000000fffffffffc01ffc3dffff8f3fff3fffff003ffffffffffffffffff0
  | 3, 3 => 0x3fe000000007ffc0003ffffffffffff3ff07fffffffe0ffffe0000fffe0000000000000003c007f0038e073ff07f01fc0fe0fffffffff0000000019b30003364038000e03fff8380c7ffffffc188ffffffff00000e03183060c306203f000003fff83f0f7ffffff0000
  | 3, 4 => 0xfe39ff8c00780e3b39b366cb366bc0007003f007c00019320003260fffe0000fffe00001ffffffc0000000780038e073ff07fcdfc0ff9fffffe38c00780e3b39b366cb366bfffffffffe07fff07ffffc0fffffffffffffffffffffffffffc000038e78e338e073ff07f01fc0fe0f
  | 3, 5 => 0xff9e3fc00000fc3de3c78f3c7b3f8e7fe33ffe7fffcffffff2ffff00000000ffffcffc1fc07f03f83ffff8000001e038ec80000000000f001fc00fc79f0001fffe6cbffc3fff80003fffffffff8f1e3c0000fffe03f0fffffffffffc7ff3ffbc3f0000038e073fff7f01fc0fe0f
  | 3, 6 => 0x3fffffffffffffffff8f1e3cf1ecfffe0000fffffffff9b366c80003fffffffc01e0000066cd9b20000fffffffffffff0001fffffffffc3fff80003ffffffffffffffffe0f00000000ff860000064c99340003f8e00003f1e7f8ec80000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x424a4895e391cffc1fc07f03f83ffffc0003ffffffffaa54a9454b03ff9e7fc6dfafffbffbf7efbf7fb2dbb6b7fffff3ffa7fffffffe0ff491fd20fc21f2497fff8003ffc1b601bd83ae6f9b6f7ff1ffcffe03ff900006dfafffbea952a5152c3fffffffe4914249055ab56bab4f
  | 0, 1 => 0xfdb5ff6afe65f2497fffd5afffc3f6d7fdabffffdb6fffffffffff0f6dbfdb5ffb1fffd7fffff03fffcbf009fc1242abf0f78f1e3cf1ec3db1e7686dfaf6dbffbf7efbf7c1bf29bfd7ae6fbfff7ff1ffcffefcb6edadf92450924156ad5aea83e2492492bfff8124a7ffffff0000
  | 0, 2 => 0x3491e5206c20f2497fbf0003f7c02da00b70076836ca0001fbe000e36d9e5b46db0fff97fbf7e03f7fbfffffffffffc36da7ffffffab4f8924924a92440000156ad5ac0003f6d40003ffffdb6faa54a9454b0cb6edadff3d5cffc1feaffaff83c78e78e3093e178ece6cd9b2cd9a
  | 0, 3 => 0xc24ad895ffb1cffc1fffff03f83c70c78c2093e1586ce6cd9b2cd901619e18424b05e3939b36603366bd2440b7ff087c925aa5556b54bf000000006dbaf6dbea952a5152c0bf000001242abf0f2850a1450a04b4a4ad5eb9bcffe9ffc7ff3f83cffe49fc1b7ebffeffaf5ebcf5fc
  | 0, 4 => 0x1557e1532726538db9b319373654bf009fc1242abf0f78f1e3cf1ece1c6ffffdb07a1c4d76eddbeedbffffc9fc36d3ebf9f78f1e3cf1ec3ff982486dfafffbffbf7ef952c3fffc00036d3ebf9f2850a1450a0bffd924afffefffbfffffffd52c3001bfffe4814001055ab56bab4f
  | 0, 5 => 0xd03fd80fb6f5503c21c3870c384f871871cf6c1e8713193264d32656fca0000eb9befffca942a51528009280254000024900000000000f76db6db50001fb6d60000003fffe2492492a4913c925d5ab56b54b0afe4b7fadb4eafc3df7efdffc7b2f6d6dda871b8c00f80fe03f01f0
  | 0, 6 => 0x3fd900006dbafffbea952a5152c0f6d49da80138c00f800003f01f01e391c7324f85e3b2cd9b3659b540003fffdb6ebdb6ffffffffffff7491ed20ec21f2497fff0003ffc22492492bfff8124a7ffffff00002fc027f0490a0d829e3c78f285302db80b7c0f7836da0001fff000f
  | 0, 7 => 0xffff0000ffffffffea952a5152c0f6c40001b7ebdb6faa54a9454b08924924afffe04929ffffffc0003d247f483f087c925fffe000fff09035900a146410002003800c0041092922578e473ff07f01fc0fe0f424a4895a2914f3c1dc07703b83c78e4000093e178eca2448904490
  | 0, 8 => 0x89246db5fffe04928a952a52ad3c78e78e31250aa3834c99326992a3ff100006dfaffdbea952a5152c3d247f483f087c925fffe000fff0424a4895e391cffc1fc07f03f83d092922578e473ff07f01fc0fe0f591b4a45490b54aebe3c78f0384c78e40001b7ebfbefaa54a9454b0
  | 0, 9 => 0xbffd924afffefffbfffffffd52c024800001b7e8124a2a54a940000b491f520fc20f2497fff8003f7c3001b603e48140010050a1430a03fd91ff60fd2bf6cbfffff8f3ffc2fff40003fffbffefaa54a9454b0f497fd23fe25f24d7fff8107ffc5092922578e4436d07f01fc0aa0f
  | 0, 10 => 0xf491fd20919b0492956aaa52ad03d247f483f087c925fffe000fff02fc027f024b0591834a952a29573d2479483f087c925fefc000fdf03ff927f06dfafffbfebd7af3d7f340ff603edbd540f0870e1c30e13ada4b76afffea6d3dfffffffc783bfbbfffe4914249055ab56bab4f
  | 0, 11 => 0x3ff927f0494aafe3de3c78f3c7b3fffc000249142490000000000002fc027f000080f031c3870e387300003fffc0000000055ab56bab4f8924924afffe04929ffffffc0000bf03603d242abf0f2d5ab575aa3ffffffffdb4fafe7df7efdffefbf3818ee0e4834381c61c3871c389
  | 0, 12 => 0xfffffffffffffffffffffffffffffffc0002491424900000000000068e28e3924f9a55659b366c8c997fffffffffffffffffffffffffff3ff900000040092000000000000078e48e0093e178ece2c58b0c5982fc027f0490aafc3de3c78f3c7b2092a4257f08024907ffe000000f
  | 0, 13 => 0xbdb5b76a146c1003203b80ec0743fffffffff997edb5ffff56bfffff491fd2090010000156a8002ad0024820921b7e8124a7efdfbe00001e39408424f85e3b3991664332680003603c00000000050a1430a033ff9e38c6dfafffbfbb76edb76eb0018600e4814001001020410201
  | 0, 14 => 0x1e39e38c24f85e3b39b366cb366bfffff483fffffffffffea94fff01e39e10024f85e3b39b322433643fffe492bfffffffffffffff54b02d802760490aa6c3de3c78f3c7837dffef7edbf57cfcf7efdfbef9fafe4b7fafffeafd3dfffffffc7b3fffc71cfffffffffbb76edd76f5
  | 0, 15 => 0xe00238000080e03183060c30623fffffffff997edb5ffff56bffff1e39f7ee24f85e3b39bbe6ef3768ffe49fc093e17cecf2e5cb8e5dcbffdf7fefffefffbfffffffff7fafff7dffbfffbffefffffffffdfefdb5fd20fffff6dbffffaa53ffc3d2440003f087c925aa5400054b0
  | 1, 0 => 0x2fc0b7fa490aafc3df7efdffc7b3831870ce48168511010204132652fc027f0490aafc3de3c78f3c7b27cf40002dbf178eca2448904490ffff924afffffffffffffffd52c224900003fff8124a2a54a9400001e39820824f85e3b39b366c9124078e7feb093e178ecf7ef9b2efda
  | 1, 1 => 0xbdb5b76a1c6e3003e03f80fc07c27cf7cf3adbf178ecf7efdfbcd9affff27f0fffffffffebd7af3d7f078e7fffc93e178ecf7efdfbefdfffff02dfffffffffea957ffd52fe00024003f08000007ffe0000000f4910000fdbbf6dbea952a5152c3830870c76c06871119326403265
  | 1, 2 => 0xafe40000fffeafd3ca952a5142827cf7cf3bfff97aeefffffffcd9a0820820824f8041219b366c80003fffd2257ffffffffff55fd4febf66ca6db5eb91effd5ffc7f03ffbc78e48e0093e178ece2c58b0c598fff50000ffffffdbea952a5152c1ffec0003bfefffffaa54a9454b0
  | 1, 3 => 0xfffffffffffffffffffffffffffffffc0003ffffffffaa54a9454b0f4912520fc21f2497ebd0003d7c3ff47ffc3f4afff2fffffe3cfffc248025204800a2415e3c0003c7800003fffdb6ebdb6ffffffffffff1e3900006dfafefbea952a5152c07dff8f7c9bf17cfce6cddfbcd9f
  | 1, 4 => 0x1411e10024b8561b39b322433643ffff8e33ffffffffeeddbb6ddba3fd9e7f46dbafffbffbf7ef3f7f9ffed2257bfefffffff55fd4febf09000240490a04829e3c78f00001092922568a453cf07701dc0ee0fffff27f0fffffffffebd7af3d7f07ce78f31b7e97aeefefdfbecd9a
  | 1, 5 => 0xe1c60811db07a1c4c6441910c897ffffffffcf573ff07fabfebff4fffffb7faffffffffffffffffd7f2f6d6dda871b8000a00fe03f01401e39e38c6dfafefbfbb76edb76e80000000092e1586ca2448904490ffffffffdb4fafe7df7efdffefbebf92dfea4910240055ab56ba14c
  | 1, 6 => 0xfffffd20ffffffffffffaa53ffc1496d2254000564b080000000e1f1039c00c24f0503821830608304bffff6b7fffffffffffffffffebf00000000019a049280002a500000bf009481242abf0f78f0a14f1e0ffff1803ffffffffead5ab555ac4ffc79fe1b7ebff6ffefdfbefdfc
  | 1, 7 => 0x9f3df3ce92440820156ad5ae24280001b6d4000000000000000ab4f3ff9e7fc24f85f3b3dbb76ebb77bffff9ff3fffffffffefdfbefdfe9935924a146e1002a00380fc00430518614e4c1c0612010264d0205e1c61c20db07a1c4c64c8810c981830830c40006851100000003265
  | 1, 8 => 0x3ff982486dfafffbffbf7ef952c2fff40003fffbffefaa54a9454b03eb9e7ac6cf8fe7b7fbf66cbf7e9830830c5240e8713081020432651e39e38c004008201122448a242bbf18ffcf6c3ebf1f79f3e7df3edf595fd62ff27f2c9ffff9937ffc3fffffffedbf57cfcf7efdfbefdf
  | 1, 9 => 0x1f3902406dfa5ebbbebd7af11240bf009ffd242abf0f78f1f7ff1ef000000004902a0c0c20408104083fae7feb3f3e7f9edffff9b2fffa1411e1002420520939b3000336422493fffffff8124a7ffffffab4f0000924a00000000156ad5ac0000ffe69fe1b7ebffeffefdfbef5fc
  | 1, 10 => 0x3ff9e7fc6dfafffbffbf7efbf7fb871800036c1e8713081020410203ff9e7f06dfafffbffbf7af3f7f1406d2014000540b080000000e13ffff0000ffffffffea952a5152c0bfb89ffd2d3abf9f78f1f7ff1efefeeffffffffefffdfffffffffbfffe7f483f7efffeffffea94fff0
  | 1, 11 => 0xfff90000fdfbfffbea952a5152c078e7ee3c93e178ece7cf9f3cf9b1c31000024f8561b28912241124000000001b6ebdb6faa54a9454b0d035d80ab6f5501821c3870c384078e78e31b7ebfbefeeddbb6ddba1e39820824f85e3b39b366c91243fffffffffffffffffffffffffff
  | 1, 12 => 0x424a4895efb1fffd7fd57f03faffffe7fff3f7efffeffffffbefffe3ff9e7fc00400920152a54aaa53a2492492bfffbdb6ffffffff54b03ff9e5206dfafffbffbf2a53f7c00000000092c14060820408004102fc027f000000900142850a28530fae40001b3e3f9edaa5489054b0
  | 1, 13 => 0x2fc0ffff00000900156ad5aead3dffefbff7bfeffffffffdffeffff1e7be39d24f85f3f39b366cb367f0018600f6c1e8313091224512212fca27f5490aafe7de3c78f3c7bc78e79ff093e178ecf6eddbaedde0000000000000000000000000000d2449481b083c925faf4000f5f0
  | 1, 14 => 0x8924924afffef6dbfffffffd52c000000001b6e8124a2a54a9400002fc02380490aafc3da3468d346a3fffc0257ffffffffaa54a9454bf3ff9000024f85f3b289122411241406d201492c540f082040800e13c0061c73920500040448912489178718410b6c1e8713193264d1020
  | 1, 15 => 0x424adadfe391cffc1feaffaff83c00039ff00000000054a952aa94e1f3de3ce24fe5e3bb9b366ff366979efae76090424905589562ab0fffff48959245092415405502a83fbfbbffff6d3ebf9f7dfbf7ffbef5e7beb9de7f9dfff3ff37fcbfe7c2db80b400f7836da0001ebc000c
  | 2, 0 => 0xffffffff92450924156ad5aead3cd244948030a8c00f805401401f01f3900006dfa5ebbaa952a51124109292257ae4fbff37f11fc4fe2fb4b5b52a146430016003800c07c22492492bfff8124a7ffffff00003eb925206cf8fe7b7ebd2243d7c0ffe79ff1b7ebffeffefdfbefdfe
  | 2, 1 => 0x27f000000000142850a28533fffc9fc24914249050a1428a14cfdb5ff6a92450000156ad5aead027cf6492adbf178ecf7efdfb44901e39f3ce24f85e3b3dfbf7ef366b0d39635fee5f3ff27f33fcdfe0f0000e38c000000001122448a242b40ff6002dbd540f0870e0800e10
  | 2, 2 => 0x3ef9e7bc24f8ff7b79b366cbf7f80003fda80000000055ab56bab400000ffff00000000156ad5aead3fbf1800036c3ebf1f2850a1450a0ffff6ff5fffffffffffd7ff3fffcffe50251b7ebffeffe55f94fcbeffdb0000ffbbffffea952a5152c13929ae578e673ffc7fc1ff0ff8f
  | 2, 3 => 0xffbd0000fffffefbea952a5152c3d247f483f087c925fffe000fff024802520490aa6c3de3c2853c780ffe7fffdb7ebffefffffffffffff491fd20fdbbf6dbffffaa53ffc000000001b083c925aa5400054b0ffffffff92450924156ad5aead3c000071cc0000000011224492245
  | 2, 4 => 0xc006000092050004000000000003db6ff6d64804249055ab540ab4f2fc0ffff490aafc3df7efdffefbc78e7bef493e178ece6cd9b2efdf024affff00000924156ad5aead3c40e4000093c140e0820408004101e39ffff24f85e3b3dfbf7efbf7dbf29bfd60804249055a1568ab4f
  | 2, 5 => 0x424a4895e391fffd7fc07f03faff40ff603edbd540f0870e1c30e13efc627f0db0fafc7de3c78f3c7b3fffe492a4914249055ab56b0000e1c60470db07a1c4c60c1830c19009280254066836da0000a94000f424a4895e391cffc1fc07f03f83f871871cf6c1e8713193264d3265
  | 2, 6 => 0xb6e02df03de0db680007ffc003d09292257ae6fbfff7f51fd4feaf000000000000f2496000000152c000000b7c00000000000156b000f0000d80f000000000142850c280cbf009fc1b6ebff6ffaf5ebcf5fc00000000490aa6c3ca142851428078e78e3093e178ece6cd9b2cd9a
  | 2, 7 => 0xfd2000000000156a8002ad03d247f4bff087c925fffe143fff30146005303060184800019340017f6d6492bffffdb6ffffffff54b03ff967f46dfafffbffbd7ef3f7f9ffefbff69be57cfcf7eddfaefdf76db6db50001fb6d60000003ffffd247fdabf087c925ffff56bfff0
  | 2, 8 => 0xbffdf7feb6fc5f3b3dfbf7efb77bfffc0003ffffffffaa54a9454b000006db50000000000000002ad3f8610718b6c1e8303193264d32601e39e3df24f85e3b39b377ef367c78e4000093e178eca24489044908924ffff92440000156ad5aead3fd247fffff087c925ffff56bffff
  | 2, 9 => 0x76db00000001fb6d6000000152c02db800000f7836da0000a940000ffff0000fe65fb6d6a95000152c3fffffffedbf57cfcf7efdfbefdfffffe38c924509241122448a242a78e7ce33f3e178ecffff9b2cd9a9d35f34afffe569bbfffffff3643bfbbfffe4914249055ab56bab4f
  | 2, 10 => 0xb76a00000000002a80ac050179ed22579fe77ffcff45fd0fe9ffeb9fd20fcf9fe7b7fffa243ffc3ffd7ffebffffff6fffffffffffc6fca6ff5e391cffc1fe87fa3fd3c58658610000168a48000000cd9a2fe0a7f86dfaafd3dfbf7efbc7b3ff6fffd7feefffffffffffcffff
  | 2, 11 => 0xffffffffffff5fbfbfffffffbf7ebf909fc3fffabf4f7af5ebcf1ecffff9000ffffffffffffaa5152c340fc0002dbd540f082040800410424a4895efbbffffffd57f53fafc249009280138000a000003f0000e1c61c7392050104044891248917fae7feb24104208055ab122ab4a
  | 2, 12 => 0xfffffdb5ffffffffffffff53fffe0092402adbd00040070e1c300000b6e02df02440924000055ac003fdb6d2257fec7fff5ff55fc0febf34912520000030016000000007c00000000030a8c00f805401400b021c004704902a1c0c60c1830c193fef7ffbbfffffbefffffffffffa
  | 2, 13 => 0xfffffffffffffffffffffffffffe8610518860188003003200d0060afe4b7fafffe0d929ffffffe8533ffff8403ffffffffeedca94ddb0fffffffff7fddfff3ffbffefff7ffffd2257cf573ff07f01fc0fe0fffffffffffff0db69ffffffead3fffffffc3ffffffffffffebcfffc
  | 2, 14 => 0xffffb7faffffffffffffffffd7f3ffffcf3bfffffffffffffffddba9f3de38cfffe5ebbbbb76edb366bfffff4824914249055aa000ab40fffffffffe6509241fffd5aead3c28a00a30036030c800019b2000afffffffffe65fb6d7fffd5affffffffffffffffffffffffffffffff
  | 2, 15 => 0xf6db0000ffb1fffd6a952a0152c3ffff8e33ffffffffeeddbb6ddba5e7b0000e7f9dfff2a912a415243fae78e33f3e7f9edeedd9b2ddbaefeeffffffffefffdfffffffffbdd245b4800007c9258000000fff09f3d0000fffe5ebbaa952a511243fffc0003cf573ff02a00a805400
  | 3, 0 => 0x26c025b00000ab4140000003c7b3fffc8e03ffffffffead5ab4d5b8fffffffffbdfefffdffeffffffbffffffeb3ffffffffffffbb6fffaffffeb9dfffffffffff77fdbfefffffffffffbf7fdfdffffdfbffffd03fd80f924500240142850c280fffffffff6d3c369a7dfbf7fab4f
  | 3, 1 => 0xfdb5ff6affff04929ffffffead027cf6492bfff97aeefffffff4490cb6e0000ffffcffe8a952a5150037dffef7fffff7ffefffffffff9fffff2520fffffffffebd2a53d7c3fffff483f997edb5fffe000fff0ffffffffffffaff7dfffffffefbd29ab2a779fe73ff87fcdff2fe0f
  | 3, 2 => 0x424affffe391cffc1feaffaffd3fffffffff6916ad957dfb56bfbeffffffffffffffffffffffffffffffae7feb3f187e9a5ffff122fffa9f3df3cefffe0cb29ffffffe2429db6db6d4000424900000000ab4fffffffffff6fffeffffffdfffffffffffdabffffffffffffffffff0
  | 3, 3 => 0x924024a03de049280007ffc0003ffffffffffff3ffa7ffffffff4fffff0000ffff0db68a952a500003db6ff6d7ce473ff07fabfc0ff4fffffffffb6655b2d3dfbd5afbf7e3c92cf2bfff83a4e7ffffffc188ffffffff924d0f271d7af5efaf3ebf92492bfffabf4f7ffffff50a0
  | 3, 4 => 0xfeb9ffacb4f95e3b3dfbe6cbbf6b820070836006810119320003260ffff924affff0db69ffffffc0001596fa6579ec77ff4ffcdfc0ff9fffffe38cb6fd5f3f39b366cb366bffffffffffd7fff5fffffebfffffffffffffffffffffffffffffffd79efae778f473ff07f89fe2ff0f
  | 3, 5 => 0x3ff9e7fc494aafe3df3e7cfbe7bbfbeffef7ffe7fffdffffff2ffffcb6e4895ffffcffe9fd57f53f83ffffc0002dbf57cfca2448904490fcb1ff28fcf9f65b7fffe6cbffc3fffc0903fffffffffaf5ebc54b0ffff6ff5fffffffffffd7ff3fffdbf292257ae6fbfff7f51fd4feaf
  | 3, 6 => 0x3fffffffffffffffffffffffffffffff8208fffffffffbb76ed952c3fffffffedbf434d877efdfbab4fffffffffffffffffffffffffffffffff6b7fffffffffffffffffebf81041042db060080864c99340003fae40003f3e7f9edaa5489054b0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 110 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 110 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 439 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 439 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 439 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 439 then wireAt i else 0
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
  | 6 => 57
  | 7 => 493
  | 8 => 450
  | 9 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfd3bad70f93a2643f07f599df0387c65dec4a539de0551eadae575d8d8786ae0d363ba75cf63b683cc10a7d4cb684a2bca8ebde1bd6a0ce7b16d4fcbb06961f5b0555145ac929d0aa76556e8a6d18d3da5a6f021997dfc1b97dce81d955a6a988b57eb8b846f326581b27fbb755fed6a651d145a551bf4c7550fc02e54f618ca544e05ad53b1f0e3529a0d314f03fdde477329c44648437e443228d43c37c9813bf2384a3884a7e033b712ca328a68a12f0020bb2e7c60042a0d106829ad6fc027bfabd625726ebb21d1eae81ce117df1b2444ab19ea295503fa361802e2526600298736
  | 7, 0 => 0x20cdd0012014f6c61f545e271f3d62c71e6a2cb51d54a8761bf5e1041b0398801aa030a619f6988819edad7f1931313f18c949bb1838238b1815c0da17115e69165ad6cc1525feb9150872d614a557e014450fd813a9910b13675ed81268610c12373fbc12344f221224450012210860120d0f3e11ed677b11cd52651184775f11279cb410a1038e101631ce1002ae950f6354fd0f5129f60e34febe0de589d40c9dd05f0c7697f70c6a32600c51f0e9091783d607c4f17b079798d6072f7f9a06fb22e606e2624606b831c806702c4b060a6a3f04f27c6e04c274a20285c8da02608f5601d9bbc601c0a2e700e3454100ddacaa009cca1d002bd6910013caee
  | 7, 1 => 0x435eeaeb421dfd193fa462ac3e29e5f33e2400eb3d79f0be3d459d153d22738b3c5a87423c1464d73c0f251539d27f5a39b58883386f708b373f1c5337230fee36fff84636e9b4de36b910d8344e7ac633a87e5b327e91ab32607e9c31236d3930f8a76830e893b330be633530166e862ff1a14d2f2ce4cc2eae8b412e67ae092e08965c2dc2dfc42d2626e52d121e5d2cf997152cf7c6862c8fca552c6796e52c5edd722bdfc8002bb7946e2bb276332ba14e5f2b4d2cc72b41ce8e2aff62512acf5be02a887ea82a52b6292879f2b527b71d742780561127531fb9265d765726256a52254d36b0249f76b323a126b02398168022fd5ca920e5525020d50348
  | 7, 2 => 0x64e4a61b64b2fce3648efeae645d12ab63e67dd563e0daa362fb68195fe8db155f57bf115d2738d75d2251fb5ca815a85c09abb45b8a41245a659f515a4f1bf459b50b98598fc8a5596e5c37591784b558e63e39588dd5fc57896fd05756bf36574f0173573ac32c5708243b56b5173b566fec9355fbf2aa55e5f96d5560122954ab2a7e54883a795476faa3541c01f05402e19b53f4d42853e2c52952d7e4e8527c346051b27c0b511a28bf508cb8124ff74e764fee32ef4e6491014e04f6154bd606374b9e033e49dd75b749c6386149a519424982a83a48c7247a48a7e7ea485aadf047bb4e75479b1e8f4763d51246a7880d46343317449cab7f43c44e01
  | 7, 3 => 0x88acabdb881bae098739ef878698f625868e90528670cba3846c584a846045eb84408b868395fa1282f8317e82af60f1829bc4ac8159c9f07f16c98d7e6cc9217e36f1407e1a41d17e0913087deef83a7da81b027d76a3a57d6d98b07ceb1ffd7b92d5907b4e07a07b2df68d7a7d51517a4dbe1a7a36134c79f6d08478ba07ce7791050e75ae762f74c49cfe749cf5a0746f70fc7318b3507261ed7972311bb1722f1a6070c409cc709007b36fea429c6eaa9c526d9071996d33b51a6caaddd26c6df3a36ba5a53a6b7f01cc6abb534b6a75cb6b6a5d6d8d69d17f0b69c6793a69745b9668d49d9f679e92206770f194666d625b665459e065a071736501cb2c
  | 7, 4 => 0xab658904aafa63baaaab4b85aa1d5a1caa06d6bfa890d603a84df81ca84c7657a7732e94a728727da66ecf14a5efcd55a5d11986a5475634a537e67ba4c3c76aa4bc5e18a2b7fc6fa28f9fb3a17cfcbda13bc272a11191f4a0d8e4b19f6208409ee8402f9ec525f09e57715f9dede79d9ddb5bdd9dbfc3e49d693aad9c542b6c9a757b5a9a3a2cdd95c5ea9c959819669574a010949f996d937bc7e49334d6a192b87b08923e8a8f90faa97290df976190dcb83e8ff1716e8fe4f7088faa386b8f58542e8f0439188e51afca8e2be50c8d6c3d408d003f0a8c5bedf68b313f378b00c48f8a6c67b38a122c9889c48f8d89aaf21e89a81592894cb10488db1f0e
  | 7, 5 => 0xcd3d5fe9ccf611f9cbc0b069ca8e7499ca6dabcfca2fd9bfca0578e5c92fcd1bc7e3b267c6adc326c639282cc60284e7c506b13dc463f80ac439c78cc39dfafbc3569fdbc30144a4c24e5a2fc244f79fc219e298c1ef4465c16ce0f6c1609695c047c27ec03691f8bf9eb5febea24833be31eb63bddaefa5bd8f8998bd816734bd5d6366bbacd4a2ba7e2584b9a197a3b99d2edcb97e3405b96fc7dab9012b50b8bbdcffb7c2403cb7a1f54db77caf05b777c4cfb7551651b6a008e4b678c9cab5c738d6b5a4d64fb4287031b40f1e9bb398956eb29efa65b2130658b1bad7c1b14d27d4b0b93c27af29480eaf18598aae42d19aad17eb54abe09f9fab8d39dc
  | 7, 6 => 0xe64f6534e5fdd998e5cf861ae54fd431e453c108e2bad37ce29b2344e2989782e27035d3e123dac1e0277a65dfc005fcdf9f142bdf7e4a35df752a01df358e02df2f56a6ded9db51debbf3e3debad3e1de98d7abde6f68a2dd41dc4adca5f28adc9f5b07dc2f9540dc1e7956db9571fcdb57c61adb2c0f0edb17a115db126aabdaeafa2fdae8fa02dad0c3ddda3ff864d9c529f5d962ace9d92f797bd90dbaecd8c49050d8c02ba6d7a28d68d72631afd70629ebd6cee20ad4123b35d3e96be5d3dd3a9fd39c51fed3014440d1c775bad16477e3d09a36e9d0808f85cfd87c68cf363497cf1008b0ce2483ecce229952ce143b7dcde4a846cd679067cd5ae5fb
  | 7, 7 => 0xfff9a920ffd52eb8ff7f6ccdfd9c6aa0fd5d2f32fd3cf676fbb3eaeffb7b65c8fb762a92fb44f4a7fb1b8d44f986b781f72cb833f6af56e8f66879b0f5ef30d3f5aa601df5a78820f59009adf55246cef4d3bca8f4555db5f431bfd3f3e928d1f29d48ebf264f621f10f8f43f0efa983eefdf988eee682d4ee9f484bee5c41c7ee587d50eb81f638eb5b6847eb3b1900eab87239ea27aeb4e9615dc4e9605b10e92f0392e88adf22e772088ce6d76521e668c321
  | 8, 0 => 0x281f543524ebbc0223c8f7f12337f35b22a83ace227957f7209f67771f233dd11dedaf2f1b23c1681aea0a4d1ac0a68719cec221194af0fa191da05117beeb921795e897165c071915ecdf7b15d5932115c9f8f4143b447a13d5d67113753dcd134c04e312859ef011f56dd811f2fca41133706110fb98ac0f3fa5900f1efb710ebf39420ebc67fb0e0815b50dd52f760ce9471e0c6a0e1c0c51f0e90c0d30c80a944c7d0a7c280e09d68ccf089092cb0833f08107db97c8078c2302074f616d068a022605dedabf0542e9eb053879fc04d9263804c063540449746d0437229603b7b6530373a72902aad2c502364b0c01dbcf0800e490f200e34df100274461
  | 8, 1 => 0x4d8b8bdc4d654bd94d625a1e4d1f0d0a4ceeee9e4c976bcf4b68370a4999d4f8493fdda9475dbbe84732c7a14719203d46710d20455186bb451890474506208844fac76444bce07c4328eb0143007ac4426ce24241bedf3841579f7d4127055141063c8740fbaa5140c7e707404f1c0b3ff68f7c3f3c68383f2081f13ef803273e95daab3d5b38783d4653de3d421e443cecc7523c82caf53a5d6d8d3958a0f338e13390378e462f375cae673674907336703f89360b263135758c3a353ad8eb34fa3e9534f24128343d60ba32f7a62631e4c1ee31caa44b315793512eaf12402e5ad0f42dbc729b2c07c3d52b6edaf1299e18fb298a64c92946da2728c93b4a
  | 8, 2 => 0x6c7230226be59fe46bdfc9916ba28d866a43e0666992b6f7698745fb696c7d4d68cac957687be4eb686b79bd67fd978d6673a3f3661c891c65a9e55465a07173658d4dec657e3cb1653f8376650d018564fe0ced640b0b2163edca6b63e0daa362c0d36d623d59bb61ea5a3f615fcb71613a5556610435b360e283726067bfc35faa0f485f0070025dfdfb1f5d9313835c4f4d0e5c0969285b03cc9f5abc8ed05ab1743c58d9d417586cdc5d5843cc1457071c3856f6dacc56cab36255eec6f455ca6f1f54faa4b6549491a253f686ff53af9a6d53a138d5536d36bc53064a7252d9dbb351e8ca485169f3c25146eedb50a5f51e4fd5168d4f67b15a4f47666b
  | 8, 3 => 0x90ca03d58f07ff298ed83cbc8e6174548dbb17a38cf9d90f8cf5db518cbc55858c564a1f8bfe1f158bd5dd3d8a80765f8a4c2110890870db87d44ae6878bfb7786ca8c4985e9baae85618e778552cf1785096e7584a4eb09848e7339847d64f584515c6283f51b8582d244e08245fc6c81a96b4a81825f167e66cd0b7df89e587d7af2fe7bf5a68f7ba151157b9511f57b71e4607b42f7367a73dcc5796de2c778684b4e77666fac775fe21d769239d8762e800a76104223758352767506df3b74b531aa748f851c7432ac4a73f5bfea73ce2ab673c806ee723112c2712eded3712464306ffad12e6fe334a96fdfd4706fdeeb236dc9ac696ce1db266ccba2d8
  | 8, 4 => 0xb7304f88b6b87180b5f3d32ab55cf615b54ee1f2b5416367b359fd8cb2f317fab1c03c6db12b8a76b0ba412eb074c118aec60e88ae13f666ad2b887facade3f4ac905a35ab8343f3ab74272cab2d49f4aa8f5ebaaa179779a9dcb0daa9167427a81a4110a7b6a8d1a787170ba6c36e48a54897d8a4bc5e18a445f1fca3bc95ada390573ea31aba40a0cdf1f5a02f27be9f665d639e87d3649e6b37349e57715f9db428559d88b8ae9d7dd3be9c5f7a039c2db8489af4a6149a6fb1559a24df7599a889eb980b9786971576b396d0746a96bfd52d95f6170295cf9faa95beaa3695a5e4029575775e93ed392e936e5d7d92e93b1e92e0a5cc92b76c1d9222e770
  | 8, 5 => 0xdb8f2f5ddb22e5a3da3e4308d9ce1a0cd8a178c2d8a058a1d85ec19bd714b7dfd6d9413cd4a1fb70d3803890d3360f72d2ef3c3dd2e7ae7fd2cc32a8d1866965d170931fd12c9509d0a58c92d0a04b2cd037d80ccf539ec1ce88a557cd087d4bccaea0ebcbf8a2e1cad798a1ca247a61c9eba3e0c8d4d1d4c88e04d1c7b2b977c78ef939c749d4ecc6961c3bc550af1cc3c94e1ec319c056c2f82f95c28895cfc2838668c25b793ec24ca125c23db30dc1905420c0b1d38bc0847af0bf932072bf203be4bf043721beaa9bedbd29a123bc493651bbec2fc5bb73ec4ebb57e24fbac7e909ba6412eab94a71c2b91526ddb8d96746b8c5c946b8acea46b87c35b6
  | 8, 6 => 0xfdcbb131fdae81a5fc481500fbb07c3ffb8c9ad2fb7f6cb6faea3f8cfad91c3efa8ae9a3fa15893bf9cf5244f98822def9305a69f6ba45b7f65a6128f6288c93f5fca222f589f083f50052a3f4ea3e47f4d53b27f4062968f3b5d1abf3481209f2d294c6f27bd459f1b3c92ff11ca230f110d2ecf0cb414af09436cef08bbb4af023cf4bef56e089ed407379eb937f53eb5d2db6ea6b2033ea52f08fea35130de9c11186e9b0e5b2e98d012ee90c618ae87f2d23e682d354e6004226e5b9d19ce48b24f7e39c45fae1f7d916e1daa23be1b418c1e04b7191e02ff8c6e0197569dfdc66f4df3041e7def13f23dec9a6b6dde4342cdd4e61d9dcdb46dbdbced63c
  | 8, 7 => 0xff4ee851ff42f187
  | 9, 0 => 0xfbb07c3fac905a359222e7706992b6f7475dbbe82eaf1240227957f7
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x180202003004040060080a604120200180202004004023020901000c0101000000020030040400800800010010000180202004004023020901000c010100180202003004053020901000c010100180202003004040060080801001008c082404003004040060080800c0101001802020000000c0060080800c0101
  | 6, 1 => 0x18c082404004004000080080000c01018c082404004004023020901000c010100000005181048080000001000c010100200200004004000060080c604120200200200003004040000000801001008c08240400300404008008046041202
  | 7, 0 => 0xa001044080000002800000040000000a00104408000000080100100000000000000000000000018000000200000008000000100000000000000010000000600104408000000000006102000000080000001000050810000000000000006000000040000001800061020000000800000000000000200000003
  | 7, 1 => 0x8000584080000001000000020000000200000000000708100000000001002040000000c00000008000000200000004000000100000002801001020000000a0030040400208810000000300000000000000000000000800000040001c204000000100000001000000040000000a00000000000000200100102
  | 7, 2 => 0x2000000000000002000000020000000200000000006008080000004000000060010440800000020000000100000000000000040000000800000030000000000000000000000200000005000000000000000c00000020001610200000008000084080000002000000000000000918104808000000200100100
  | 7, 3 => 0x40000001000000000000000400000000000000100000000000c010100000008000184080080080000c01010000000800000000006008080000004000000080000001000800800000000000000000000000100000000460412020000000a000484080009081000000000000000800000004000000180000003
  | 7, 4 => 0xa0040040000000018000000500082204000000100000001800000004c0824040000000000000000000000000000008000000100000000800000050000000a0000000c0000002c604120200200200000084080000000800000000000000a000000140020881000000050000000a00000004000000200000005
  | 7, 5 => 0x1c20400000010006008080000001000000000000000800000028000a1020001c204000000100000000000000030000c2040040040000000018000000100000008001044080000000000c01010000000000000010008008100000000000000000000000c0000000000000050000000118104808000908100000000
  | 7, 6 => 0x600058408002088100000004000000060003840800000010000000200100204000000100000001800000008c08240400000010000000000100102000000040000000c00000028000000000180202000000140000000800000000000000000000008000000100000000002002000000000c000000100000002
  | 7, 7 => 0x180202000000140000002800000030001420400400400000000100000004000000000004840800000028000610200000000000000040000000000000010000000400000010000908100000000000000000000000400000020000000200000006000000040000002000000000000000000000000000000000000001
  | 7, 8 => 0x82204000000100000002000000000000000000000008000000280000005002002000000001000090814604120200000002000000040000001000000040000000a000000000000002800000000000000a000000040000000000000030000000a000000100000000800000030000000800000010000000080000003
  | 7, 9 => 0x800008408000000100000001000000020000001000000028000000000100204000000100000000800000030000000800000000000000080000002000000040000000800000000000000300004204000000100000000000000050000000800000010000000100000001000000000000000c000000200016102
  | 7, 10 => 0x200000010000708100000002000000080000000230209010010010200000006001044080005081000000010000000600000008000000000000005000000000000000c0000000000000010000c2040000000c00000000000000400000008000000040020881001001020000000000000004000000100000003
  | 7, 11 => 0x2c204000000100000002000000000000000898104808000000000000005002002040000000000010810010010000100204004004080000002000000050000000400000014000000180000005000000000002840800000010000a10200000002000000100000002000000040000000800000000000000280006102
  | 7, 12 => 0x8000000040000000001001000002c204000000000009081000000050000000600018408004008100016102000000080000000c0000000000000008c08240400000014000000246041202002002000000000000208810000000000000002000000080000000801001020000000200000004000b08100000002
  | 7, 13 => 0x18020200000000000000100000000000000000000000c000000080000004002002000003840800000018001210200000008000000140000002000000050000000a000000000000000000000040000000a0000000800000008000000300014204000000000000002000000030000000600000008000000000000004
  | 7, 14 => 0x60000000c000000080000000000000020000001400000018000000500200200000000000001081000000000002c20400000014000000200000002000000040000000c000108100000003000000000000001000000000000000000200204004004080000002800000010000000a00000000000000280000005
  | 7, 15 => 0x242040000000400000028000000000000002000000080000001000000040000000200000004000000180000000
  | 8, 0 => 0x40000000000000010000000400200204001044080000001000000000000000a0000001400000010000000000000000000000080000000800000000000000200000008000000180000004000000000000000800000010000000100000004000000100000000000000000000000a0000000800000020000a102
  | 8, 1 => 0x800000010000000180000000000000040000000800000008000000300000004000000080000002000000010000000a0000000c00000028000e1020000000000000008000b081000000040000000200048408000000280000004000000080000000c000000000000002000000000000000c000000000000004
  | 8, 2 => 0x40000000800000000000000300000000000000080000001000000030000420400000000000000200000002000242040005840800000020000000400082204000000080000000000000020000000a0000000c00000018000000200000004000000100000000800000030000000a00000010000000100000005
  | 8, 3 => 0x40000000c00000018000000100000000000384080003081000000040000000000000008000000000000002000000000000000800000020000000000000004000000100000000800000020000000a00000014000000280000000000000080000000800000020000e1020000000400000014000000000000004
  | 8, 4 => 0x420400048408000000180000004000000040040040800000028000e102000000060000000c000000200000005000000000000000800000028000000400000000000000040000001800000050000000a000000140000002800000040000000600000014000000100000005000000080000000c00208810000a102
  | 8, 5 => 0xa0000000800010810000000500000000000000080000001000000030000000a00000010000000100000002000000080000000c000000180000002000000020000000c000000180016102000000040000000800000008000000200000008000000040000000000000030000000000000000000000200000003
  | 8, 6 => 0x4000000040000002800000040000000a000000100000001000121020000000a000000080000001800000000000000800028408000000200000003000000000000001000000010000000000000008000000080003081000000050000000a000000100000001000000000000000400000008000000180000001
  | 8, 7 => 0x40040040800000000000000400000000000000040000002800801020000000800000014000b081000000050000000a0000000800000018000000000000008000000080000001800000040000000400000004000108100000004000000080000000000800810000a1020000000600000004000308100000004
  | 8, 8 => 0x100000000800000030000000400104408000000100000002000000080000000000090810000000000000000000284080000001800000020000000400058408000308100000004000000020000000c000000200000003000000000000000c0000000000000010000000400000004000000080000002
  | 8, 9 => 0x4000000080000001000000010000000a000000140000001800000040000000800000008000b081000000000000000800000008000000200041102000000040000000c0000000000000000000000a0000000000070810000000500000002004004080000001000021020000000600000008000000000000005
  | 8, 10 => 0x400000014000000200041102000000040000001000000028000000200000008000000140000002800000000000000a00000014000000000000000000000080000000800000020000a102000000040000000c00000018000000000000006000000080003081000000030000000400000010000000080000000
  | 8, 11 => 0x400000004000000100000004000000080002840800000010000000000004204000000040000000000000020002c204000000140000000000411020000000a00000008000708100000002002002040000840800000018000000000000004000000000000002000000050020020400000010000908100000000
  | 8, 12 => 0x80004840800000000000000000000004000000100000001000411020000420400000014000000180000003000000000000000000000008000a102000000040000000c000000000006102000000060000001000000018000000100000006000000040000002000000050000000a00000000000708100000000
  | 8, 13 => 0xc204000000040003081000000020002420400058408000000280000000000000000000000c000000000000000000000060000000c0000001800000040000000400038408000000080000005000000080000001000000020000000000000000004004080000001000000000000000800000008000000280000004
  | 8, 14 => 0x3
  | 9, 0 => 0x80000001000000020000000400000008000000100000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 1 => checkCutEntry dom_117 roots_117 6 s ws hint
  | 2 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 3 => checkCutEntry dom_119 roots_119 7 s ws hint
  | 4 => checkCutEntry dom_126 roots_126 7 s ws hint
  | 5 => checkCutEntry dom_111 roots_111 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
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
private theorem z6_128 : ∀ i, 128 ≤ i → i < 136 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 128 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 136 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128))))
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
private theorem z7_800 : ∀ i, 800 ≤ i → i < 808 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 800 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 808 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384))))) (range_split (range_split (range_split (range_split z7_400 (range_split z7_416 z7_432)) (range_split z7_448 (range_split z7_464 z7_480))) (range_split (range_split z7_496 (range_split z7_512 z7_528)) (range_split (range_split z7_544 z7_560) (range_split z7_576 z7_592)))) (range_split (range_split (range_split z7_608 (range_split z7_624 z7_640)) (range_split z7_656 (range_split z7_672 z7_688))) (range_split (range_split z7_704 (range_split z7_720 z7_736)) (range_split (range_split z7_752 z7_768) (range_split z7_784 z7_800))))))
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
private theorem z8_720 : ∀ i, 720 ≤ i → i < 723 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 3 720 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 723 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 (range_split z8_192 z8_208)) (range_split z8_224 (range_split z8_240 z8_256))) (range_split (range_split z8_272 (range_split z8_288 z8_304)) (range_split z8_320 (range_split z8_336 z8_352))))) (range_split (range_split (range_split (range_split z8_368 z8_384) (range_split z8_400 (range_split z8_416 z8_432))) (range_split (range_split z8_448 (range_split z8_464 z8_480)) (range_split z8_496 (range_split z8_512 z8_528)))) (range_split (range_split (range_split z8_544 (range_split z8_560 z8_576)) (range_split z8_592 (range_split z8_608 z8_624))) (range_split (range_split z8_640 (range_split z8_656 z8_672)) (range_split z8_688 (range_split z8_704 z8_720))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 52 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 4 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 52 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340282345450106407652708162952367177728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [5, 0]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [13, 1]⟩, ⟨.and, [11, 14]⟩, ⟨.and, [15, 9]⟩, ⟨.or, [8, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_104923__k11_aux

theorem PEqualNP.Outside.V_meta_104923__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282345450106407652708162952367177728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282345450106407652708162952367177728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_104923__k11_aux.upper, PEqualNP.Outside.V_meta_104923__k11_aux.lower⟩
