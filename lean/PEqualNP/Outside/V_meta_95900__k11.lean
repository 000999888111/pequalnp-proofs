import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_95900__k11_aux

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

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x777577707775777077757770777577707775777077757770777577707775777
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_93 : Nat := 0x333333330000000033333333
def goal_93 : Nat := 0xf5f5fff0f5f5fff0fff5fff0fff5fff0f5f5fff0f5f5fff0fff5fff0fff5fff
def roots_93 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0x357577703575777077757770777577703575777035757770777577707775777
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x357575703575777035757570777577703575757035757770357575707775777
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_31
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (13, 5), (7, 6), (11, 9), (13, 9), (11, 10), (13, 12), (28, 12), (15, 14), (30, 14), (19, 17), (19, 18), (28, 20), (23, 21), (29, 21), (23, 22), (30, 22), (28, 24), (27, 25), (29, 25), (27, 26), (30, 26)]
def r1sG : List Nat := [3, 3, 7, 13, 7, 11, 13, 11, 13, 28, 15, 30, 19, 19, 28, 23, 29, 23, 30, 28, 27, 29, 27, 30]
def r2sG : List Nat := [1, 2, 5, 5, 6, 9, 9, 10, 12, 12, 14, 14, 17, 18, 20, 21, 21, 22, 22, 24, 25, 25, 26, 26]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [16557350650113]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x758cecc8
  | 5, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00f0f0f0f0ffff0000f000f000ccccccccaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3b085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfd4fe8afcf5cfffa00ad4f48d6bcb773b5ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf80fe007cf1cfff000000f00c62c9231906d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_31 goal_31 := by
    have h0 : isConstB dom_31 goal_31 = false := by decide +kernel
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

end S_31

theorem low_31 : Lower dom_31 roots_31 goal_31 6 := S_31.noCircuit

namespace S_93
def pairsG : List (Nat × Nat) := [(13, 5), (13, 9), (13, 12), (28, 12), (28, 20), (29, 21), (85, 21), (28, 24), (29, 25), (77, 69), (85, 69), (77, 73), (77, 76), (92, 76), (85, 81), (85, 84), (92, 84), (92, 88), (93, 89)]
def r1sG : List Nat := [13, 13, 13, 28, 28, 29, 85, 28, 29, 77, 85, 77, 77, 92, 85, 85, 92, 92, 93]
def r2sG : List Nat := [5, 9, 12, 12, 20, 21, 21, 24, 25, 69, 69, 73, 76, 76, 81, 84, 84, 88, 89]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [102655573951749]
def xsM : List Nat := roots_93.map (· &&& dom_93)
def goalM : Nat := goal_93 &&& dom_93
def NN : Nat → Nat
  | 4 => 5
  | 5 => 10
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd76217b16ae6e46069675ca13c168f63165b3b6b
  | 5, 0 => 0xdcc6ccf1b7c6edaf9ee29c3b827520845d05abd837852ff73711957c244221001e233b2e0e553cb9
  | 6, 0 => 0xdcc6ccf1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x80808080000000008080808333333330000000000000000c0c0c0c000000000c000c00222222220000000022222222cccc000000000000cccc000330033000000000033003300c0c0c0c000000000c0c0c0c222222220000000022002200
  | 0, 1 => 0xccccccce2222222000000000000000044444444000000004444444403300330000000000330033cccccccc00000000cc00cc0300030000000000030003000c0c0c0c0000000000000000303000000000000030300000
  | 0, 2 => 0x30303030000000003030303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1a8e641a8894120e64188a44188204
  | 5, 0, 0 => 0x62090ca310489518544328c448195e31048a31048e51882d328c41399461230ca3588245
  | 6, 0, 0 => 0x3104865
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 94 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x9becfff903ffffcdf67fcbf1ceeffffffcdf67
  | 0, 1 => 0x37f37901904c0c440fffffceeffff207e5f8
  | 0, 2 => 0x0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcc3ff800db0644f63f83e18e638db3ec4f02
  | 0, 1 => 0x3ff13801d84e1c671fff1c0c030db0018070
  | 0, 2 => 0x64982
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 19 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 19 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 17 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 17 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 17 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 17 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_93 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_93 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_93 == dom_93) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_93 goalM u ys) : RunD dom_93 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_93 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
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
  scr dom_93 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_93 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_93 roots_93 goal_93 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_93 goal_93 := by
    have h0 : isConstB dom_93 goal_93 = false := by decide +kernel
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

end S_93

theorem low_93 : Lower dom_93 roots_93 goal_93 7 := S_93.noCircuit

namespace S_95
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (13, 5), (7, 6), (11, 9), (13, 9), (11, 10), (13, 12), (28, 12), (15, 14), (30, 14), (19, 17), (19, 18), (28, 20), (23, 21), (29, 21), (85, 21), (23, 22), (30, 22), (28, 24), (27, 25), (29, 25), (27, 26), (30, 26), (90, 26), (67, 65), (67, 66), (71, 69), (77, 69), (85, 69), (71, 70), (75, 73), (77, 73), (75, 74), (90, 74), (77, 76), (92, 76), (79, 78), (94, 78), (83, 81), (85, 81), (83, 82), (90, 82), (85, 84), (92, 84), (87, 86), (94, 86), (90, 88), (92, 88), (91, 89), (93, 89)]
def r1sG : List Nat := [3, 3, 7, 13, 7, 11, 13, 11, 13, 28, 15, 30, 19, 19, 28, 23, 29, 85, 23, 30, 28, 27, 29, 27, 30, 90, 67, 67, 71, 77, 85, 71, 75, 77, 75, 90, 77, 92, 79, 94, 83, 85, 83, 90, 85, 92, 87, 94, 90, 92, 91, 93]
def r2sG : List Nat := [1, 2, 5, 5, 6, 9, 9, 10, 12, 12, 14, 14, 17, 18, 20, 21, 21, 21, 22, 22, 24, 25, 25, 26, 26, 26, 65, 66, 69, 69, 69, 70, 73, 73, 74, 74, 76, 76, 78, 78, 81, 81, 82, 82, 84, 84, 86, 86, 88, 88, 89, 89]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [87202046476545]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 4 => 2
  | 5 => 150
  | 6 => 705
  | 7 => 561
  | 8 => 38
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd3981a458d49f5d8
  | 5, 0 => 0x702f1b456fc1e9496c7fc97a6bc343976b1d8a1269fe251669ba261669606c5e68980d9b67e8efff63a1aaea635cafa962ae067b60ff16755e63fd035c46f64b5afa0d8a59be02b857835f075708658c53392ea04ff4fe034fa0a1e54ea6701f4c62b61c4ad181d047cd2568477be0e845d5a2974598a87443e4e32b42c6a20640cd6def4021988b3f5270f83e35f8933ba56d39384d919637ed028935917793356946ee340b2f1c32c43a533295c83c3094acc42fa1723a2d20be9b2c5817b72baeb8d6293abdc828f416a8253de3ae20f703581810db4914a1ab72140ed5491240ab7b0f29501f0be27c780b098c2c0ac153af0a917ce10635275a04a7cc97
  | 5, 1 => 0xce5eeb0bcc13f883c951548ec6ac6071c69098b3c5789dc8c4d85b2dc4a0e7acc408df0ec35001f8c1d34f0ec17f081cc109a7a9be9a3774be5fb29fbc72e683bbc4f58cb9b45c5fb91d120db8a2dc6cb806d5c9b6cc3ae4b4d55e56b44e027ab2d71446b2652403b1107014b0afa7cbb0846e42afede4d5aeacc06baa80d77aa4952e02a24919739f5f8d5e9ec1efc09e9d2cb79b048a2e98aba53098527aaa97fe0b26962e826192cc75e19237453c90aa611090a8c02e8f79eff88e8a3bb98dff5b6c8c7046b48c3515b989b2b81a89b10b0c88c945788511e8fb83a5586d813282b17d7cfae8787af467783e36a2759bbd77754d8cf97135b1d9703d3427
  | 5, 2 => 0xfce8517ff67a1741f661490bf647bedaf49855bdf2d892b1f25db7f2ebbc55caeb3e15a9e81adde3e68d947fe525ca8ae293ff20e158c73edf1223ccddf939daddcc5209dc5a49b5dad1becad7b5398cd3eefd9ed3992a3d
  | 6, 0 => 0x1b5a45461ac5c5e219c0001219b459a818d3c4001819ae8b1801e665179fadf6169e1ce71635a70f162e195915a7a7f9158a36861589300e151506331393c25e1322d260130fd08612fe3cd412dc4bd111cdb67f11a7c2931182464710e3ebd40fdc171b0faf21710f95e0010f55cf140f310e940f290fd60f0c191a0e932d170e888be30e7639140dce4c490d9b170e0c7c6edb0c4e72860c0d08a90bfc40af0b57c8700b47cd740b4037a30a917ce10a74f9390a57518b081f2d1a0802faff07a99317074b8e6c072194ba0711dcb204d550b604374fef0405cf0503d0d98c035b8c5203169f3b02c261f601d3b6c301071013007e7b07004231ff0007b398
  | 6, 1 => 0x2f04f22b2e8fcf952e10a30a2dcf392d2d2d43792c94015f2bfac4692bbd928a2b9087202b8a060a2b7f1a3b2b7bed282ae559552ac7dc9f2ac18ac929784a0a292fcd2f28ee6352286b7a0327481113269510bf260bbfa525b8be9825833077253de3ae24cc95f024a7e88f2439108224235389241be5fc23985da12386d69d23213da022a3ac99229b8dba2296f55222955d9321a5884d219f84c1218723e22121ebe420f91bba20f0995f20da1cc520b87fcf20b766632045feb6201c68311fc670f41efd05f51ec42b311ebf63d41de87d871db656301dae40d11daaf7f61d784c6e1d698e191d317e921cc3cdd61cb2136d1c94c2991c7d9fc41c6b53ad
  | 6, 2 => 0x49a02d4b495ec36e48bcc8b248a3dea94855fe21484a4a114849d69547ffd2ce47a09f36476bddb746c9f26946ab27b64675bdbf45c84bca45423bd4444c2ea44370fa3742de277f429cbda2421becda41e9521b41dd2e3241db393941959c2741046a9d40f8aa3d40cd6def40a70d514080326540663ffe4053c5f640327f283ff00e5c3fc656a93fc0c04c3f8174f63e7907283aaba37b3a6a399e3a62fea53a4575563a34e5e63a0741f039cc99bd38d99f76387ad40837ecd45d37581ada36f247c536e2cd5f360e344e3601346535f3265935ce60503480507e3263468d32417a0731810f5c3178bb003143446c30e647e630c37ac730486669303d1a3d
  | 6, 3 => 0x60ac290b6008f66f5fd5ebf55fd338bf5f61e1475f1f542e5eaae2525e5643055e3fc0c25d24a3bd5d0405205cf0da685cad71695b6ce6bc5b28c6575b07a0395ab34534589d76085895ba2a57a017df5772967f5737c59e566527555634bc6a5613bef2556762b75539bafb5503942a54c61dc054bd5f9e548144285447ca69541fc46b5407fcba533aeb84530157a85231daf451b27b10517adbff517023eb50934036506be08f50338ef6503365574ff225194febd3434f4e9ad94ef40b2e4ea6701f4e7c22544e5a15a94e1947c44dd4e1c74d866c694d3a0ac24cca38414c573db14c3dcab74c04c33d4bccbf854b6cbefd4b51e4254a5f579d4a266cb6
  | 6, 4 => 0x72c2d0b072b0b4e3728166d3726045977234d187721ccf8c7204c12b70e9576370b761da703d34276fce81166fcc06d46f8b6cc56f40c37b6eca75c56ec57c2f6ea6a7396e9cb1af6deb9cba6db588ec6da784356d87aad46cf58c6d6cde06946c7574516c6729936c076a696ba1e1c16b9523a36b5b7dc16b158a3d6af1adca6ab89d546a461dca6a3bb3f469e4ddc369a373e66860610868086ff96801a2bb6800cb9e67fb2b4266b6902966b38b1a65c2186d64f234f864da7ca464831fc0647893d564773b57646b9da16441b5e36423f14663db34b463b3bc2a638e7f69634f3ed46334b2fa630afb47627f5016621b79506175f99e613ea6e861141969
  | 6, 5 => 0x85818e298575d76b85603f23855e5957854d2ae58506683c847cec63843b82868434896883d2a93383ab73198395509a8353e6bd8293255e82652daf81c69467813a240c80345e3c7ff8dc907fc73bcf7fc45dc07f6abef57f4d5e3b7f01a1ef7efb47347e428b467e3b3e7f7e08f4677c871dc67c4c1c387c32ae067c22f71d7bbed9167b7d6f397b68ed6e7b53b5867b1686197ae664077aa688717a9dab6e7a52af5a7a3349f679d738a979b37cc0797079a27926afd678ce89a677f6a47177e8576e777bef687750ed6a765e61047642cf757610f47475ff9daf75ca2d3e75bd360c755dd77075221b6674b690fa74b06c807442aa7374305d3572f21ec0
  | 6, 6 => 0x9ed18f369e4d6cfb9e458aa49e336ebf9d966e069d6ae7f59d6222cb9c42be7a9be1cb239b49496399abddc39964075e98cf843e984812c3981c673a96e73f649636c35e95f7e3c595f5598195e1aa549581607a955d76d6953ff69d94cfe62194780a029436a02593d7927f93d0efb39390dfe292613ec4925413f091fd543791e241c7916b88d99159b77f9158a5d49145eab19135e8f3912212cd90aa2c84908358cb9047d28c9044caa6902f90438f965f318f866c7d8f1f1aaa8f0f263d8dd2796a8db070698b7230ff8a97b1b38a137ea389ad683a89493672886bc97b87bb0a8e8765dd5586bb9f94867c0df58659dfa88620d6f385fe20a085f40960
  | 6, 7 => 0xb6d0909eb660316db64f6facb627ea56b6176c5eb5b2b864b4f0807eb44c96e6b3faca93b36d4485b34ae595b31e69b7b30ef0d1b2eb2245b2ab37feb1fa03f8b1ddaa74b1b1b395b1a89138b1a80f8cb19e67f7b16974afb14c7f3fb0944736b04c4603af65007aaf2f8a87aeca4502ae3ca642ac4ceb05ac3ca9f4abd92fbdabd74914ab2b97acaada6ef2aa591e7fa9ddf67aa8bf9914a8bcb06aa81eceeda7db5abaa7ab7dc8a729c37ca710f7b9a677fc3da63ab4d3a5c40166a5664aa5a536e1eba4f5780ea41a6701a3be25f3a34a94cfa30a4a51a2ef5d5ea2a0c685a28d7d29a26385c9a25921f0a24c134ca2491973a235a7f6a223e2a7a1e9978e
  | 6, 8 => 0xcf547898cf438cc7ceabe012ce7529c8cdf1e346cdf03e6acdea7aa7cdc82b96cd07e335cc9c8644cbef8d1ecb4edaceca612a65c9ce69b4c9324755c9019204c8d0a4cdc8871d95c819a5d8c7efee25c7cb0effc7b7c5a3c777b6b5c70e6bbec6f2a186c6af7915c6983906c5808df7c4e659d0c47b3660c42b8a37c3687817c33b0809c336407ec2901714c2261b30c1f042bdc06f8694c020b295bea05aedbdf7f7ccbd7839c2bc92f95cbc229728bc1b50f5bc1a7008bb9362e1bb65e0a8bb610bd8ba6d4e8aba59e9fdb9e29c99b9a5c9a2b9a2eb08b9a2527cb9942565b90a3dd8b8e53277b887e1c1b85549d6b73699ccb6f52fefb6dee5e2b6d73b30
  | 6, 9 => 0xe99e7042e8f21e8fe87a4a72e7b6696fe7b16435e7a4e99ae7507b89e6ef66c1e603dd9fe52d9c9ce522042ae4eef0c6e462fae6e3beaa7ce2541684e17fdb33e174438ce0e77980e036c98cdf74f519dedb868bdeb33266de2454f5ddf04d92dda73404dd83a235dd5b2ee3dd19c506dcfca4b0dcf102a2dcb4a0aedc60e246dc319436db911feddb45a5e1db38afadda9c0141da639218d9f1e1d4d9aa8b3ad94c6222d87ddf50d8156abfd7be7af9d6a5b9d0d6a04acbd64df4c2d648bd21d5b83f66d5b003e5d552a954d526e01fd50a43a2d4cedb8fd4607150d3c02d64d3a6d903d2d22450d283dffdd1c7ca8cd183a82cd057148dd02e5ed3cf6a8814
  | 6, 10 => 0xff43e268ff3c3638fef02400feb033a5fe0435abfdf73f77fd8aeb9efd87e50bfd456101fd074315fc6a3ed2fc225bd5fb9c5886fb84e708fb5bcf11fb2360eefb1bb63cfb0e92a6fada4c5ff9f73370f9bb783cf95eda95f8b2c402f8acb5caf8073618f7f5cb19f74e5c64f7017048f6c59d01f62dbccbf5e6e234f5b02357f4356bf3f372fe6af2ecee9df29def82f26575c0f22917def1e563fdf16d075ff02a631aefbc10feefa838bdef7c0ff2eec3b67dee8e422dedebafe9ed1c273decf06c1feca4fb6ceca1ccdaec973f4aec8cf97eec7c6d3dec63918fec03eb5debd13ddeeb575a3aeb15f05deb0fbc7feaefdb95eaa8e792ea376652e9bcf93d
  | 6, 11 => 0xffc2c654
  | 7, 0 => 0x1e376b501dd6fe441d9f61db1d317e921ce086db1cb732851c86d34e1c7324611b40aeae1a9ed4b01a3de146190cc45517fbcf3216a42e161684de2d164afb77163e89f7160eed0415a1f170157f099d148a45731448db961337def3131f0c0012f5508c1256497e122a023411cf43e61096be0810023e110f714b620e9a74930dfa10360d6233760cab34810c317dcb0bf013ee0b817cc60b7766c70b2e44050aee0a780ac96d6a0ab1a8840998f25108cd4ee1089909170867d8f5084ef3d50837428407d557050445c4f70405cf0503ad0bbb032711fa0211eb8001a3e0d9015ab502011093880106568700cf29ab00c88a750091e9c0006b69f70007b398
  | 7, 1 => 0x397b308b3912865b386d1a453821c4da37c4265637209aee371254d236d20b0d360e344e34d9166134aa89de345cc566341b5b89340b82d033ee395433cb7f3232b06b5f32a8bc73327d3e92323162b33178bb00315bc645307215ee305acc80304fade52fe0c5022ee77eef2e88f3c52e42afd62d7731b92d40ea3e2cdb0d5a2cad3b7b2bf01aa12b8a060a2b87f3742b2af3e02ac6843e2a82883328207c61281d78b0278417b12691771f26902afb26720a592661c30526569c10264ec11e25f2d2ef24ff472124675ead241be5fc22bb8fd92293095822472312222c3c2622172e602147b2fd20f270ef2045feb6202dbc6d1fe26bd31f7580731ec8a14c
  | 7, 2 => 0x577a95a0574253cc556762b754eff27d543796e853eb07ff53e30ad053b5c66e53a74003533aeb8452a6e01851b368b9518b7f9e50338ef64ff225194fda7b884f999d244f5c83374f1ef3ba4ef623904e5a15a94e41d3604c7bbd904c4c7ffa4c1223b34c03057d4ba55e744a7aa79a492052cf4812457b47a6344446b48073452feca744274e6f42d5407041e9521b41e17bd841dc5be741be3cfb4190ca34414ba75e40a8b60f3ff00e5c3fad44e53f6bdb083eb16dc33e6c6bd73e4b3d223e3054693e03ce1d3deeea8c3d43f7053d2e166a3d2617ac3caaa8623c809ff13c494b563bfc7fb33bcb541f3b981ee43b5260b639e59e3b39b48ded39a2473c
  | 7, 3 => 0x7472c595744e3c4c73aac67373695c9673558dd272f21ec072d5081872b0b4e371f85f95719a8c95718b0f3470f1eba86f0f66f46eca75c56ea6a7396e54711a6e13073d6dee302d6db588ec6d8cab316ca457a06c677dcb6c62edc36b8395d46a7f570e6945d5c3693ce3df68fcf8f5683f82c168341ff06824fd2968086ff967ee7c7167db26c56799bce86767c1cc673c37d1670d3da9646161ae63476b1e627d585462662c9d60ff679060bbc2bb606291bc5fd5ebf55ee34fbc5eaae2525dbcacd35da51c825d3a95795d06666d5c8a06e65c43cfa75bb31a575a8628155a44be385a24ebf2598824d559870de05978f4fe58c4e4755890b4b7588bd997
  | 7, 4 => 0x8dab35188d373c838d056f3f8cdbff108cdb68298c3cc8988c22f95d8bda6eb38adcc43d89ce2f2489c2629889ad683a89235b8a88c15f1d873c58ee86a950678667e68a864abbef8627751285d64f288590226a8567869f84db178a84d31cc8848c29c183d52acc83bce88383ab731982968a33828fb82e8244d23f81b6bb1f8085d470806fb2f18040fabf80257c257fb0708f7fa5dd3b7f9a60ed7f6d2bc17e98d0997e82f4ee7df908f97d4367107c164f9a7b83743f7b1409d17a5445877a44b46179b37cc077d36893775efc72775efbcc7737fcb876d25531765f8bb7764e04e57646de6b75a04151759da70c75656fe2755dd770754595277504c402
  | 7, 5 => 0xabc8c376aa03678ea9a734dda91c086ba8e970fea8bf9914a880da3aa8261669a79f17efa789cb4da6aaa7a9a6646c86a626c2dea4e6a7e2a4a77a57a41c08bfa40dfc4aa2e026baa2aa32e5a25a6e9ca258f0b7a23fb249a1fb97eda1c42cbb9dcb88ec9cc284059bcc592d9b53526c9af294439aa54d9b9a91f85d9a6431699a1d8b969a04723f99fcde58991e1b8198d50eed9839b5f4981c673a980424f197ed192a97d73f9a979aaee69707c62896c4d50f95feaa9195756ef694b6ef5f942043d893d0efb39384449192613ec491d83c8a91cea01a916b88d9914c46aa9119d44c910650fa90abafd6901bf6448ffeee818f9309678f0f263d8e6a3489
  | 7, 6 => 0xc84bd911c819a5d8c7b7c5a3c6e0ea5fc6cc8c14c5f3703ec5bb7a3cc4e4473ac4a31d34c4522614c3f4eb9bc2727bd2c113c4adc06078cebffa5c0dbf972fc8bf6890afbf42f287be8ae8f7be892f6dbc851d2ebc320ea2bbd60094bb6450a7bb610bd8bb4418e2bb198632baaba8f4b9f4a67bb9a2527cb99d88efb94ccc53b90b6276b8d85f8cb896f5afb8108679b7d8ef77b6d73b30b6bef8e7b695d153b67d8f0ab642d45bb51099dab50bed72b4aa0870b45de1d4b44eceddb3fb2876b371c355b3305978b2854fa6b1fd89f4b0b06958b00ae9a6afc39c3daf9a8edaaf94b0f9aea8c2a4ad67c6cbac80f262ac697835abe5e80eabe1eb54abd398e1
  | 7, 7 => 0xe5de32c4e587600ae545f62de53d6a9ee516c73be468019be30cfa0ae2cb902de255bf92e1f7d269e188350fe102880adfdbb9f7deb7cf7dde7714cdde494dd9de02a806dd45bceddd1989f9dcc1b1aadcb4a0aedc60e246dbe94161dbd9ce0cdb75ec66d9d450ead9667cead95a8b66d92f6d67d925130dd8b22d4ed89c0bcfd7c334a0d6b9b840d6131b26d606fc28d4fda851d4bc3e74d48f48f4d3621606d310e1b3d20849b8d1d2fc04d17bb78fcfc59700cfa0a52fcf703504ce62da9bce5562d0ce13f8f3ce0e8324cda249bfcd6949b4ccb413c7cca68c7bcb3bc658cb10debecafa5c7bcab81a0bca9cbf4aca612a65ca5b556dc98ab51bc9465139
  | 7, 8 => 0xffef714fff9279abfe78831bfe541c63fe33e125fd8f075efccecc19fcb6f0a9fbce96c6fb2b4d89fb26c824fb1bb63cfae1db0dfada4c5ffa8dadf9fa348c1cfa27f0cbfa194132f82cccb8f7bd8086f795e053f707720af629cd70f5e2a664f5cf717df5c2c6e4f5748c36f5332259f4e981c5f49540dcf487fdd5f38e1a97f37fab4af2e361a6f2af5709f08d1eeaf0660ed2f01813edefe662c2efc707c4ee4f40f7ee2e736eed76a9d5eca1ccdaec03eb5deab8c6a0ea97411be82d7fd7e7912d3b
  | 8, 0 => 0xfe90c564fa27f0cbf37fab4af0660ed2efc707c4ec0b32d9e63e0d27de7714cdde02a806dd0337f1dc0183aadbe94161d89c0bcfbf6890afb94a8c52b6d73b30b695d153abd398e198d50eed981c673a937eb99491cea01a8d056f3f83d52acc7fb0708f755dd77064d78d5f635a9ce359870de04bba737539b48ded315bc645263adc022045feb61a9ed4b00ab1a8840837428402700567
  | 9, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000f0c00000f000f00000000000f000f000fff0000000000000f0000000aaaaaaaa00000000aaaaaaaaffaaaaaa00000000ffaaaaaaf0f0f0f000000000f0f0f0f0cccccccc00000000ccccccccffffaa0000000000aa00aa00
  | 0, 1 => 0xff00000000000000ff000000f0f0f00000000000f0f0f000555555550000000055555555fff0000000000000fff00000ffffffff0000000000000000ffff000000000000ffff0000ffaaffaa00000000ffaaffaaff00ff0000000000ff00ff00
  | 0, 2 => 0xffff000000000000f0000000000f000f00000000ffffffffff00aa0000000000ff00aa00ffffaa000000000000000000fcfcfcfc00000000ccccccccff00ff0000000000f000f000333333330000000033333333f0f0f0f00000000000000000
  | 0, 3 => 0xaa00aa0000000000aa00aa00f0f0a0a000000000f0f0a0a00f0f5f5f000000000f0f5f5fffff000000000000000000000000000000000000ffffffffff00f00000000000ff00f000f0f0000000000000f0f00000f0f0f0f000000000f000f000
  | 0, 4 => 0xffff000000000ffffffffff000000000000000000000ffffffff00000000f000f000ffff000000000000f0f00000ffff000000000000505000005a5a5a5a000000005a5a5a5affaa000000000000ffaa0000cc88cc8800000000cc88cc88
  | 0, 5 => 0xfffff0f00000000000000000f0a0f0a000000000f0a0f0a0ff00f00000000000f000f00000ff00ff0000000000ff00fffff0fff00000000000000000ffff000000000000fa000000fcccfccc00000000fcccfccc0f0f0fff000000000f0f0fff
  | 0, 6 => 0xffff000000000000fffff0f0a00000000000f0f0a00000ff0fff0000000000ff0fffff00ff0000000000000000000fff0fff000000000fff0ffffff0000000000000f0f00000ffff000000000000ff000000ff00ff0000000000aa00aa00
  | 0, 7 => 0xaaaa555500000000aaaa5555f00ff00f00000000f00ff00faaaaaa8800000000aaaaaa8855aa55aa0000000055aa55aaffffaa0000000000ffffaa00ffffffff00000000aa00aa00cccc888800000000cccc8888fffff00000000000f000f000
  | 0, 8 => 0xff00ff0000000000ff00aa00f0f00f0f00000000f0f00f0fff00a00000000000ff00a000aaaaaaaa00000000aa00aa00cccccccc00000000888888880f0fffff000000000f0ffffffcfcfcfc00000000f000f0000f0ff0f0000000000f0ff0f0
  | 0, 9 => 0xfff0fff000000000fff0fff0ff0000ff00000000ff0000fffc00fc0000000000fc00fc00ffa0ffa00000000000000000a5a5a5a500000000a5a5a5a5fff0000000000000ff0000000f0f0f0f000000000f0f0f0faaaaaaaa0000000055555555
  | 0, 10 => 0xaa55aa5500000000aa55aa55f0f0f00000000000f000f00000ffff000000000000ffff00f0f0f0f000000000c0c0c0c0000fffff00000000000ffffffafaaaaa00000000fafaaaaaa0a0a0a000000000a0a0a0a0ffa0000000000000ffa00000
  | 0, 11 => 0xff55ff0000000000ff55ffaaaa888800000000aaaa8888ffffff000000000000000000fff0f0f00000000000000000aa88aa8800000000aa88aa88ffff0000000000000000ffff0000ffff00000000fffffffffff0fff000000000f000f000
  | 0, 12 => 0xf0f0f0f000000000f0f0a0a0fcfcfcfc0000000000000000f0a0a0a000000000f0a0a0a0f0f0f0f0000000000f0f0f0fffffcccc0000000000000000fcfcfcfc00000000fcfcfcfc0ff00ff0000000000ff00ff00f0f0f0f000000000fff0fff
  | 0, 13 => 0xfc88fc8800000000fc88fc88f0a0f00000000000f0a0f00000ffffff0000000000fffffffaaaaaaa00000000faaaaaaaaaaa000000000000aaaa0000fff0ff00000000000000000000ff00ff000000000fff0ffff0f0f0c000000000f0f0f0c0
  | 0, 14 => 0xfff0f0f000000000fff0f0f0abababab00000000ababababffaa000000000000ff000000aaaaaaaa00000000a8a8a8a8ffffaaaa00000000ffffaaaaa8a8a8a800000000a8a8a8a8ff00ff000000000000ff00ff5555aaaa000000005555aaaa
  | 0, 15 => 0x33303330000000003330333ffff55550000000000000000ffffffff000000000000ffffffffffff00000000000f000ffafafafa00000000fafafafa5f5f5f5f000000005f5f5f5ffffff00000000000fffff0000f0f0f00000000000f0f0f00
  | 1, 0 => 0xffff0000ffaa00000000000000000000ccffccff00000000000000000000f0f0000000000000f0f0aaaaa8a800000000aaaaa8a8ffffffff00000000ffff0000ff00ff0000000000ff000000ffffaaaa0000000000000000
  | 1, 1 => 0x333322220000000033332222fcfc000000000000fcfc0000fcfc00000000000000000000aaaaaaaa0000000000000000f0f0f0f000000000f0f00000ffffff0000000000ffffff000f0f0a0a000000000f0f0a0afffff0f000000000fffff0f0
  | 1, 2 => 0x3ff03ff0000000003ff03ffffaaffaa0000000000000000fccccccc00000000fcccccccffffffff000000000000aaaaeeeeeeee0000000000000000ffffffff00000000f0f0f0f0f0f0f0f000000000f0f0f000ffff000000000000ffffaaaa
  | 1, 3 => 0xfc00fc0000000000fc00fcffffffff00000000f0c0f0c0ffffff0000000000ff00ff00ffffffff00000000fa00fa00ffffffff00000000ff00ff000000ffff000000000000ff000000000000000000fcfcfcfcffffcccc00000000ffffcccc
  | 1, 4 => 0xffff000000000000f0f0ffff0f0f00000000ffff0f0fffffffff00000000aaaaaaaaaaaaaaaa0000000088888888ffff00000000000055550000fffff0f000000000f0f0f0f0ffff030300000000ffff0303ff00ff0000000000ff00f000
  | 1, 5 => 0xffffffff00000000f0000000ffffffff00000000ff000000f0f0f0f000000000f0a0f0a00000000000000000ffffff005555ffff000000005555ffff0000000000000000fffff0f0fff0fff000000000f0f0f0f0ff03ff0300000000ff03ff03
  | 1, 6 => 0xffffaaaa00000000000000000fff0ffff0f0f0ff00000000f0f0f0fff5f5000000000000f5f50000ccddccdd00000000ccddccdd332233220000000033223322ffffffff00000000aa000000f500f50000000000f500f500
  | 1, 7 => 0xf0f0f0f000000000f0c0f0c0ffff0a0a00000000ffff0a0affffffff0000000000003333ff00ff5500000000ff00ff55ffaaff0000000000ffaaff00ffffffff000000000f0f0f0f0f0f0f0f0000000000000000005500550000000000550055
  | 1, 8 => 0xf0e0f0e000000000f0e0f0e0ffffa00000000000ffffa000ff55ff5500000000ff55ff55550055000000000055005500ffffffcc00000000ffffffccccccdddd00000000ccccddddfafa000000000000fafa0000ffffffff00000000a000a000
  | 1, 9 => 0xfcfc000000000000fcfccccccccc00000000dddddddd000f000f00000000000f000fffffffff00000000aa88aa88ffff000000000000aa000000ffffaa8800000000ffffaa8800000f0f0000000000000f0fffff0f0f0000000000000000
  | 1, 10 => 0xafafafaf00000000afafafaf0a0a0a0a000000000a0a0a0a0f0a0f0a000000000f0a0f0afff0ff0000000000fff0ff00ffffffff0000000000ff00ff00ff00ff000000000000000055ff00000000000055ff0000ffff000000000000ffaa0000
  | 1, 11 => 0x55ff55ff0000000055ff55ff0000000000000000555555550000000000000000ffffccccff00ffff00000000ff00ffff0000ff00000000000000ff000000ffaa000000000000ffaa575757570000000057575757000055550000000000005555
  | 1, 12 => 0xffffffff00000000ccccccccafafafaf000000000000000000000000000000000f0f0f0fffffffff000000000000f0f0ffccffcc00000000ffccffccf000000000000000f0000000ffffffff0000000000550055555500000000000055550000
  | 1, 13 => 0xffff000000000000ffff0f0fffff000000000000fff00000000055ff00000000000055ffaaaaaa0000000000aaaaaa000000fff0000000000000fff0ffffffff0000000000005555ffff000f00000000ffff000ff0f0f0f000000000f0fff0ff
  | 1, 14 => 0xdcdcdcdc00000000dcdcdcdcffffffff0000000055555555555555550000000000000000ffff000000000000ffcc0000ffffffff00000000ffffaaaa0055ffff000000000055ffff000000000000000055ff55ffffff000000000000fcfc0000
  | 1, 15 => 0xff00ff0000000000ff0fff0f0000000000000000fff0fff0ffff000000000000ffff00ffffffffff0000000011111111000000ff00000000000000ffffcc000000000000ffcc00008c8c8c8c000000008c8c8c8cffff005500000000ffff0055
  | 2, 0 => 0xcccc88880000000088888888f0f0f5f500000000f0f0f5f5ffff00ff00000000ffff00ff0000000000000000eeeeeeeeaaaaffff00000000aaaaffff0000aaaa000000000000aaaa0000000000000000ffaaffaaffffa0a000000000ffffa0a0
  | 2, 1 => 0xaa00ffff00000000aa00ffff00ff00000000000000ff0000aaffaaff00000000aaffaaff00aa00aa0000000000aa00aaffffffff0000000050505050ffffffff000000000000ff00ffff00ff0000000000000000fefe000000000000fefe0000
  | 2, 2 => 0xffffffff0000000000000f0fff00ff0000000000fc00fc00050505050000000005050505f0fff0ff00000000f0fff0ff00f000f00000000000f000f0fffc000000000000fffc0000f0c0f0c000000000f0c0f0c00000ffff000000000f0fffff
  | 2, 3 => 0x303ffff000000000303ffff0000ffff0000000000000000f0f5f0f500000000f0f5f0f5f0f0ffff00000000f0f0ffffffffffff000000000a0a0a0aaaaaaaaa00000000aa88aa88ff0aff0a00000000ff0aff0af5f5f5f50000000000000000
  | 2, 4 => 0xffa0ffa000000000ffa0ffa00000ffff0000000000ffffff0f0f0f0f000000000f000f00f0f0f0a000000000f0f0f0a0ffffffff00000000f0f000000f5f0f5f000000000f5f0f5fff00fa0000000000ff00fa00ff00ff0f00000000ff00ff0f
  | 2, 5 => 0xeccceccc00000000ecccecccf5f5f5f500000000f5f5f5f5505050500000000050505050faaafaaa00000000faaafaaaff00ff0000000000fa00fa00000000000000000000ff00ffff0fff0f00000000ff0fff0f0f000f00000000000f000f00
  | 2, 6 => 0xffffffff00000000000000ffff00fc0000000000ff00fc0000ff00ff0000000000f000f0fffa000000000000fffa000054545454000000005454545400ff00aa0000000000ff00aa33333333000000002222222200ff00f00000000000ff00f0
  | 2, 7 => 0xffff000000000000fafa0000f0a0f0a000000000f000f000ffff555500000000ffff5555ffffffff0000000003030303ffee000000000000ffee000000000000000000000000ffffff00ee0000000000ff00ee00f0f0e0e000000000f0f0e0e0
  | 2, 8 => 0xffaaffaa00000000ff00ff00a000a00000000000a000a000aaa0aaa000000000aaa0aaa0eeeeeeee00000000eeeeeeeefff0fff000000000ff00ff000f0f0000000000000f0f0000aaa8aaa800000000aaa8aaa8fe00fe0000000000fe00fe00
  | 2, 9 => 0xaaaaaaaafffffafa00000000fffffafaf0f0c0c000000000f0f0c0c0ffeeffee00000000ffeeffeeffffffff00000000fcfcfcfca0a0000000000000a0a00000ffffffff00000000aaaa0000dddddddd00000000dddddddd
  | 2, 10 => 0xccffccff00000000ccffccfffaf0faf000000000faf0faf0000000000000000033333333ffffffff00000000ffffff00ff00cc0000000000ff00cc00ffffffff00000000fffff0f0fffffff000000000fffffff0ffccffcc00000000cccccccc
  | 2, 11 => 0xaaaaa0a000000000aaaaa0a0fa00fa0000000000fa00fa00eecceecc00000000eecceeccccccffff00000000ccccffffaaaaaaaa00000000a0a0a0a0ffffff0000000000ffff0000ffffeeee00000000ffffeeeeffffffff00000000ffffcccc
  | 2, 12 => 0xffffcccc00000000ccccccccffffffff00000000ffccffccee00ee0000000000ee00ee00aa00000000000000aa000000fffcfffc00000000fffcfffcfffff0f000000000ffff0000fafaf0f000000000fafaf0f0fffffcfc00000000fffffcfc
  | 2, 13 => 0xffffffff00000000eeeeeeeefefefefe00000000fefefefefafafafa00000000f0f0f0f0fffafffa00000000fffafffaaaaaaaaa00000000aaaa0000eeeecccc00000000eeeecccc0000000000000000ff00ff00ffcccccc00000000ffcccccc
  | 2, 14 => 0xe0e0e0e000000000e0e0e0e0ffffaaaa00000000ffff0000030303030000000003030303ecececec00000000ecececec1111111100000000111111110000000000000000f0f0f0f0eeeeeeee00000000cccccccccfcfcfcf00000000cfcfcfcf
  | 2, 15 => 0xff00ff0000000000cc00cc00eeee000000000000eeee0000003300330000000000330033ffffffaa00000000ffffffaaffff000000000000aaaa0000ffffffff00000000a0a0a0a0f0f0f0f000000000a0a0a0a0ffffaaaa00000000aaaaaaaa
  | 3, 0 => 0xfafafafa00000000aaaaaaaaffaaffaa00000000aaaaaaaaffff000000000000cccc0000ffffffff00000000fff0fff0ffffffff00000000ffaaffaaffffffff00000000fafafafa000033330000000000003333fcfccccc00000000fcfccccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x3014020440180802004
  | 5, 0, 0 => 0x5020022205a83c1c0102071442021007c16a080f004081c504004081d0e286c341900811410180b80408a160501802045078080204002854040102051414120980408a0a090102210507838020d05a8300c010202d414090100400a080101c02045
  | 5, 0, 1 => 0xa80802040e28683201020bd4142e1007c16a1916804081c50105c02041628280c01068ad4102a0100408a0f14808081c507804082805a82004010209d41406008104ca0c128180204512048020408282004010208d418060204416a1a0c8041a0b5
  | 5, 0, 2 => 0x1d82404011d28203c3902071410191c00408a06008106e2b50a8d8020405a80824170081143201020d416a0f07004080b505060020d1a28683201020714101e0204438a0c00810660b519018020405a8541c010202d462020081060a0c0300408265
  | 5, 0, 3 => 0xd004084205a828104100811410010210016a0f14864080b50c00408371a282004011f82d4143e0081016a081b0040814507808023d05a8285206020ad4322d0081016a1501010221c505008023c05a820481800811410020b8041aa0f1b004080b5
  | 5, 0, 4 => 0x40a40417022934320102071418060081056a0a03004084c505020024b05a9280c010202d42a010212438a0a04008024852380802040e28208c010202d48a020081038a31010480204505020044421a85404390207141e0e0204416a1a0c804080b5
  | 5, 0, 5 => 0x5048020d082820041700811414020095c16a0a03010222b50795802040e28206c0102071404010215416a0a09004a804503004085305a820a40128871434190204416a0a0c0040830528018020405a93c0c1700811410310101086a4e01004080b5
  | 5, 0, 6 => 0x500408601a280802042f87141401020cc56a1501004bc0b50a87802040e283c1c01021754140600810b8a310c004083450506008111a286c180600811442020096c16a0801004085a52c8203c01022828b0060081148a190081016a0814864081c5
  | 5, 0, 7 => 0xa80802042ea9642a0200811410670081038a0c030041a0b5050483001022828240102199410020b81022a0832804081c507958020405a84802041b8414140800810c8a03010043e1c50a808020431a878020416071410620b80408a0a00810c20b5
  | 5, 0, 8 => 0x4008027005a82004010688d442290101016a0a37808080b50405c020424a8300c010207141e021c00408a080f0041a1c5079b8020405a83802043682d414080c01086a0836008021c504078726b05a8280c01021a941401021a420a0f34004080b5
  | 5, 0, 9 => 0x2a020083438a1b07838020450a808726b05a83052060202d41019009c838a0a0100408715
  | 6, 0, 0 => 0xd82812020087d8144f00810660b6050200401021f18e602009ac580b605020f6013d02d8f20f01004080b6050200425008118140800810f00b63b82032010202d8101a0c804080b60502004013b02d8107501004080b60502004013a02d8e61501004d60b6050200401069758103101004080b6
  | 6, 0, 1 => 0x502004014182d8140901004b60b6410200401068718108101004081c61d85404010202d80401068b06e0b605008020d160718140814810920b605020ac010207181002008106e8060502004043f82d8000c03004080b50502030010682d8140836008020b6050200401069f980401020b0fa376
  | 6, 0, 2 => 0x50300c010202d8760200810580b64500802043682d8140800811120b6440203201020bd81002008106e6360521c1002008358100200810743760d82834020081184208010040886605008020416215814080f0041a0b6398200404088718100200811081c6050200c01020ad8180801010220b6
  | 6, 0, 3 => 0x502124180081183608010041a376050200401068ad8147703004080b605020020424a4d81092008106e1060502122010202d8369004008020460d8282a020081181221010043e0b60502004044782d8108e01004088d61d83c04010202d8367304008026b6040084801022318100245804081c6
  | 6, 0, 4 => 0x526c0401020c181002008106e5d60400802044d02d814084c80802046050080204161999301501004080b6108080c010202d81004089246e0b60500802044b82d8140802044921c60d8280401020b18140801010229662c8200401020dd814084a808080b64402032010207181002008106e946
  | 6, 0, 5 => 0x50203001020d18760801004081460528004010202d8103101010220b60502032013902d81402008113e0b605020049e008118363b0400802046398200439020718100f00810921c64e83c04010202d810020c804082f605020042002259814084e008020460502002042482d814083109402046
  | 6, 0, 6 => 0x406002041b82d814080c004081c6051ec02511602d8100219004080b60502004250204581002008114e0b65302002042487181408010054aa46000203c01020714100200811460b60428832010202d8180801004082660506804010682d8100212004080b65082004010202d8140807004085d6
  | 6, 0, 7 => 0x55028100200811814a903004080b60407802041b82d814080f004081c6050080204161f581409170043e0b6052a004010202d8420200810580b60423804013902d810020c804081c60da281e02008118100200810841c60505404010682d80401020b06e1c604008020d3e8dd8140200a94588c6
  | 6, 0, 8 => 0x502004af008118360a041ec02516050200401020e98140216804081c6050200c010219987608010041a0b6042b80401020718140856804080b6560281002008118360a010480204605008020d1602d8e60801005560b639820020424871814082b004080b60602002042482d90e080100408376
  | 6, 0, 9 => 0xd8281002008359140f010041a0b60d8280404088b1810b401004080b605020020424a59812020087c6e0b60502404010f87181408012cc080b60500808431602d8362104008020460423802042482d8140801011640b6050200401022c581002008106e2b6050680401020bd814b001004080b6
  | 6, 0, 10 => 0x5008021f5c02d83402008106e0b6050680401020718142e00810580b64402032010202d9363101004083464402002042102d8140801004089465b828100200811814080100408b660005404010207141408010041a666050216a010202d8149b010102234605020d0010202d8106212004080b6
  | 6, 0, 11 => 0xa80802041b82d8141501004081c60d82810020210d8140914808080b65d83c04010202d81408128040849639820040135871814080081174b960418832010207181402008106a0b60502040042482d8100212010220b60780802040f87181402090041a0b6050080204160bd8103100810920b6
  | 6, 0, 12 => 0x3c1c010202d44208010041a0b60502030010202d810020c810221c60531404016202d81002008346e1c66183c04010202d8140801308080b604304040102071814080100408c060513c0c01020ad8140837004080b6050217e010202d97c0801004080b6050200401022f5814bc01004080b6
  | 6, 0, 13 => 0x526c0412008118140206844580b6050203c010202d81408010102280605134040102199814080081092c860d8289a02008118060801004081c60d828102e008118140863804080b601004082c1b82d98c0801004080b60500802041607181408010041a7d60502004380081181408008103a0b6
  | 6, 0, 14 => 0x40780204058718140801010741160502004ce0202d81406008119a0b6050200401023318140f07004080b60502004010232d9940801004080b60502002722482d814870400802046050082401020418140801294868c60502072042482d8140e00810580b60406402046482d8760801004081c6
  | 6, 0, 15 => 0x50212413008118140800811aa0b60502404010f82d8140849010221060400802041b9998420817004080b60d8200401020dd9a80f01004080b64503c0401020718140200811a6d260502004430682d8100f01004086360400802046882d8140216804080b66802004010202d81002008119e0b6
  | 6, 1, 0 => 0x4402032040882d8e60801004bc0b62c8281002020458140209004081c60400802046d02d8e6080f004081c60502004016c82d8140f14808080b60400802046c0718360a04038020464503c1c010202d8360a040081a1160526c0204248d18360a00810922c60502002d76b02d8142901010580b6
  | 6, 1, 1 => 0x6e00802046d82d8100f01004085d60412804010202d8107b009446e0b605020f601288718102400810920b60506804010202d81e0203004081c6050200401068bd8b208078080204605020040408975876081b004080b60513404010682d81408010e408806050205c010682d80412008106e0b6
  | 6, 1, 2 => 0x400802043e8dd814080100408e160500802041624d8e60801004d60b6060200401020ad81408010054a446108200401020718e6080100408636050200404218418100200835c01c6040080204368718140901005be0b60502004016f2318149b04008084366e8281002008118100200a946e8c6
  | 6, 1, 3 => 0x1010222c1b82d81408010041a1c605008081116071810310c004080b60d8289e06008118a00801004080b605020020472841814080c010220b60400802041bb918001a0c804080b5040640204248719200801004080b60d8281029010119c62101004080b60505404010202d8100271004081c6
  | 6, 1, 4 => 0x2c9cc10020081181408070041a0b6060080c010202d8140812860020460a80802040587181e0200810581c60400848e700811814080f010220b6050041a491602d8140200810580b60500802043482d8140800810928060538c9a020202d9040801010221c605020020424b9981002008346e0b6
  | 6, 1, 5 => 0x400808431b82d8140801010861c6050084a01020d18140809004081060502002042498d8140874004080b6050082401022319141501004080b60502002041d1258e60801004085d60502002043002d8760801004080b60400802042982d8f2080c804080b60506832010202d814870400808116
  | 6, 1, 6 => 0xd8200404088dd8140801010222b60400802047902d814080100408f16043c004010202d8e61501004081c67782004010202d9dc0801004080b6050200401020018100200811da0b63982004017602d81409010043e9660400802047582d814080100408ea6000280c01020ad5d20801004080b6
  | 6, 1, 7 => 0x50080c0102259810020c8e4080b60600802041602d8109212004081060502004f70682d8140801005ecf562680802041b82d8144d01004081c60d82810010692581408148081a0b64503c04010202d8102e008106e0b6050205c01020719e80801004080b605024041f0882d9e60801004081c6
  | 6, 1, 8 => 0x50080c200202d814080100408fc60780802047d82d8141a01010220b67d0200401020718140209004080b60502008f92482d8140800810925d6050203c390202d81031010054a0460400802041b8bd8144f030041a0b60502404200f82d8b20a0400408496398080204160719f00801004080b6
  | 6, 1, 9 => 0x5020040421a3181002008106e1c60505404040882d815010400802046800200401020718100202044fa376053fc04010202d81408010041a936053f81002008118000a0c0040834539820046b0882d8149b0c004083465f02002042482d9fa0801004080b64700802041602d814083d804a20b6
  | 6, 1, 10 => 0x403802041b82d9040800810921c6050201c0102071814080100408e46040081a111b82d8142926808080b605020040d0887181408014100204600810922c1b82d8140102124581c60d8301002008118140801004087d6050080204162598420801004080b60400803038102d810020f004081c6
  | 6, 1, 11 => 0x50200404838718108e0100408666050220c010202d81e1903004080b60d8211c02008118180803004080b6050084a01020b18760801010220b60500840041602d8100200810fa1c60521c1001021258620200810580b60403c0401068718140812804081060502004010682da0a0200810581c6
  | 6, 1, 12 => 0x2781802041b82d8144f03004081c605024021f2482d8140200c36180b60505404390202d81408010041b0b60d8200204248dd81002008106f0a6040a404041b82d8140200810590960442004010202d8140814808081c6000200417008114e608010e4d60b60502002041402d8140800810922b6
  | 6, 1, 13 => 0x400803030207181402009c8580b6050200417008118360a04008400460500872041602d8140817004080b63982004010687181808010041a0b60d820620200811814080f00408806042380c010202d814083d804e40b60511404010202d9140f01010220b60518824010202d810020c80408806
  | 6, 1, 14 => 0x423804010682d8140212848020460545002048982d8140600810162b605020f6510882da240801004080b605020c5110202d8420801004089660400802047007181002008106e9360511c04010202d8100200812200b60400802048782d8141a00810920b60500824040882da0a02008121c0b6
  | 6, 1, 15 => 0x2c8200419008118140801010227d605020040106a598140801006340b60513c52060202d8151901004080b61082004040882d81408010041b1860400808111b8718140801004091760545804010202d81408009462a0b60505402042482d8100102124fa3760502004a508a318e608009ac920b6
  | 6, 2, 0 => 0x50201c010202d8144d0c804080b6050200401391998140901004741f60400802043ec798360a04008027260500408491602d9c60f01004081c6050223a010202d8420801080080b60447002044202d8360a0400872046040041a491b82d8140800834921c60502004010246d81002008106e0b6
  | 6, 2, 1 => 0x50540401022018140803004e40b60400a4601020718e60801004d68060502002049102d810020305c020460502004250083581408010801a0b61d82002042482d8042400810580b60548404010202d81031010041a0b60548004010202d81002008123e0b60a80802043582d81e0207004080b6
  | 6, 2, 2 => 0x50200204249998152900812500b60d8281001021259140f00810920b6050200401024298140814808080b68002032010202d8152703004080b6050205c010225981002008124c0b60602004010207181408008124a0b6010640204160718140892004080b605020a4012882d91c4d01004080b6
  | 6, 2, 3 => 0x50225c019682d8140817080080b60502258012882d8140801010222f60504802042482d9101a0c804080b6054ac04010202d814020081254346040c524020081181408010e41a0b60d8200424008118140817010220b60513c0c010202d8140200810588060502004f70202d814081b004080b6
  | 6, 2, 4 => 0x502030015281181001021246e1c60502004011e82d81e0200811d80b60400802041ba598103101004083460502002a524a318760801004083a6040540401020718140200812600b60182004013582d8042409004080b605020052f0202d8108e01004081c60500802041618d8140200810742c6
  | 6, 2, 5 => 0x501022491602d814020939c020464406402041602d8b20a01004082c6040c404010207189e0c03004080b60526c0401068d18140200812640b60d8280401068b18140814864080b6050200204249f5810020b804080b61082002042482d8149200810581060502004049882d8101900810a21c6
  | 6, 2, 6 => 0x530200401020718100200835460b60400848010682d8144d01004e40b6040084a01020dd81402008126a0b69a02004010202d8140807010220b60502004019982d8140200810585d60400840041b82d8140801080081c60d00832010202d8101903004081c60403c0401020718140800834920b6
  | 6, 2, 7 => 0x53500c010202d8140203004082b6000282401020414141800810580b60500802042f82d810020c8041a1c6050200401024dd8140801004090b6050543c010202d814080210c920b6041480401020718e6080f004d60b604008026b6c02d82a020c804080b6054d804010202d8100f07004080b6
  | 6, 2, 8 => 0x513c0c040882d81002009c86e0b6398200401020718141e00810580b605020040106a018153901004080b6050200401390718180801004080b64503c040102175810021c8106e0b6050200439020719040200810581c6052482401020418360a04010224960502270010202d836880406402046
  | 6, 2, 9 => 0x9d82004010202d814b0010041a0b60502004010698d8140832804080b60513c4a06008118140801004740d60400802049d0718e60807004080b6050200204248bd81408148084a0460400848010204181403010043e0b60521c0401020b19360801090020460513402042482d8140849004a8046
  | 6, 2, 10 => 0x400408491b82d8360a0407802046050200204248718151900810920b60550004010202d81408490041a106044fc04010202d93602008106e3460d8080204160dd8100200811b61c605020ce010202d8140200810582b6050227c010202d8360a04060020469e82004017002d8140801004093c6
  | 6, 2, 11 => 0x403c040408871810a20c804081c6050201a112482d8100212004081c64402032010682d8b20a04008020d68282004010207187609010043e0b60550c0c010202d814020c00408346530200204a102d84202008103e0b6042d004010682d93a0f01004081c6050200401a082d8140800810931b6
  | 6, 2, 12 => 0x10021285c02046
  | 7, 0, 0 => 0x50200401020b016e0a7182004010682dc14080c804085105b80014080109402046050200204248dc16e0a040080204a282dc140801004091505b828101501004080b70d82810020c80408e080151002041b82dc140849008081105b8281002a2004081c70400802041bb6c16e0a041ec04040882dc14080104c020405b800103101004080b6
  | 7, 0, 1 => 0x50241002008112ce0a04188040102199c360a0418804010238200401021ac6e0b7050200401021ac38e0a0400802043902dc140801520020d05b86c14080139c020470502032060081016e0aa382004010202dc140807808020405ba20140801004082f70502004040882c68e0a040c404010202dc14088a008020405b8281002008128c0b7
  | 7, 0, 2 => 0x5020c4060081016e0a0400808510882dc140801064020d05b828100217004080b7440200401020dc16e8805020040102071c14080100408e505b828105201004080b74502810020204416e0a0482004040882dc100f01004080b0e3800140801004e40b60502004010252416e0a042a404010202dd4c0a04008020405b828100202044161c7
  | 7, 0, 3 => 0x500802041644c16e000526c0401020d18140896008020405b800360a01004082c60502002040f92416e0a040080c040882dc140801048020405b82810a201004080b70553010020081016e730502004010202dc1408a5808020405ba08140200810580b70400802041ba1016e0a040080204a502dd140807808020405b828120801080080b7
  | 7, 0, 4 => 0x502004010236c16e0a04008081105a31e9c0a04008020405b800100212004080b60502124010212416e0a0400a9a010202dc14083d804084905b828100212818020473982004010202c38e0a04004084905841c140831008020d05b800140800810920b60526c10010212416e0a0400802049d02dc14080139c020d05b8281002a200408937
  | 7, 0, 5 => 0x502004240081016e0a0400aa0010202dc00080106402040e3414140801004080b7050080204068b016e0a0400808111602dc140800810920b1a3828100207004080b70502004010217816e1b41028100200811c109201090020405bb8c1002008106e0b7451cc10020081016e0a0100408491602dc360a040080204a7b829c60801004081c7
  | 7, 0, 6 => 0xd8290e080100408e0a0400802041d07dc146226808020405b828040152810580b7000280401068b016c0a0400802043582dc000a04008020440302810920139c020470502002042482c38e0a71820c4020202dc1408a9808020405bd48140801004080b7a882810020081016e0a278200401020adc140807808081105ba60140200810580b7
  | 7, 0, 7 => 0x502004250081016e0a0400802046682dc140897008020405b828100273804083470502002042892416e0a278080c010202dc140801004083305b800140801004086360002810020081074c1b05020040102125d140a04004084905b8200419008106e0b70502004190081038e0a0482002042482dea80a04008020405b828100200811880b7
  | 7, 0, 8 => 0x4009ce01020dc16e0a0100408d31602dc14080139c02040e3800140849004081063982810020204416e0a0400802044202dc140801004090c05b828104d01004080b70502004010255416e0a0400802049402dd040a04008020d05b828108101004080b70da6014080100408e0a0400a22010202dd100a04008020405b86c140801004080d7
  | 7, 0, 9 => 0x513c0401020b016e00050200401021758000a04010224905b00110080c804080b6050200401023b016e002c82810020081181408ab008020405b828100245804080b70502004010235816e1b05020040152811c001b05020040106b020c402008106e0b705020c4020081038e0a6282004010682dc140803004084905b828100200812840b7
  | 7, 0, 10 => 0x4c02810020083416e0a0400a90010202dce60a04008720405b828100f00810920b70002810180081016c0a4d82030010202dc140800810922c05b828100200811920b70502004010256c16f5a0502004010202deb20a04008020405ba2014080c804080b70502004010692416f580502004010202dc14080155c020405b828100102124168c7
  | 7, 0, 11 => 0x403c0401021ac16f600502004010202dc000a438200401023028100200a941a0b70502004010257c16e0a04008086b0882dc1408af008020405ba98140800810920b70d8289e080100408e00050203c010202d8360a01004082c05b801040801004081c605020055d0081016e0001004082c1b82d8000a01004082c0e3020055c008106e0b7
  | 7, 0, 12 => 0x502004a50210c16e00050200401020ad8144f04018020405b8281002b2804080b70502004010259016e880502004040882dc156304008020405ba081002008106e0b74102810020081038f620502004010202dc140901004081f05b82810020c804080b70502004010210816e0a01004082c1b82dc1408b0808020405ba28140801004085d7
  | 7, 0, 13 => 0x513c10020083416e080100408491b82dc14080100408490e39cc100200810d60b70d8281002008106ee0ab402004010202dc1408010054a040838293608010054a047050215c020081016e0a0400802d70202dc10020c804080b0e38281002b3804081c70559810020081016e000502404010f82d8e60a04004084905b80036080100408376
  | 7, 0, 14 => 0x4c02810020081038e0ab602004010202dc007304008026b05b028100200812d60b7040080204068dc16e0a040a404010202dc140801004080d0e3828100200810740b70502288010212416e0a0400802043d02dc1408015a8020405b828040186810580b70527410020081038e1b05022d20200811c152904008020405b800141a01004080b6
  | 7, 0, 15 => 0x503c04010207c16e0a0400802046f02dc100200a94083705b828100200a94081c705022dc020081016e0004008020d1b82d81408b6808020405b8001408010041a1c60500802040f8b016e080100408378102dc140203004080b1a39e4140801004080b73982810020081100e000505404010202d8000801004087d1bb2601002008106e0b7
  | 7, 1, 0 => 0x502005700081016e001d82004010202d8149201004082c05b828100200bd81a0b7051ec0401020b016e0a0400802043e8ddc1408015bc020405b8280401020b0161071d82004010207c16e730502004013582dc140800810d64905b82810620c804080b70d82810020083416e000500802041602d8149b01004082c05b8281002ae004080b7
  | 7, 1, 1 => 0xd8281002b900408e1b0502004010207dc140800810932805b8281002b8804080b74102810020081016e080780832010202dc140200810580b1a3828060801004080b7041891c020081016e0a040080204a782dd100a04004084905b82810010212416b970502004190204416e0a04008020d1b82dc140901018020405b82810c101004080b7
  | 7, 1, 2 => 0x513c10020081038e1b05021240200811c14080159c020405b86c14083d8080204705020020424b5816e0a01004082c05871c140801004091305b8281002ba004080b700028100200810ccc000d8281002008118360a4d8200401023801140f01004080b60531410020081016e0a040040849a102dc760a04008020405b828100200812e60b7
  | 7, 1, 3 => 0x527410020081016e0a0400802045d02dc140801004084905b828040102144580b70502004012a01016e8a0503c04010202dc149201048020405b828100200812540b70521c10020081016e0a0400802a502231d140a01004082c05b800140209004080b6050240401020b016e0a041ec02042882dc140801004085b05b93c1002008106e0b7
  | 7, 1, 4 => 0xd8200401020dc16e00050200401021f58140203004082c05b800420801004080b639828101e0081016e0a0400802040682dc00080100408370e3028100200811b00b70500802041643816e0a04008020d05bd5c140801004097505b8001408010054a8c60538c10010212416e730400832010202dc000a041ec025105b02810060081016107
  | 7, 1, 5 => 0x5020f6020083416e0a0400802043682dc14080100408370e3828100200834161070502004015281016e1b45028100200811c000a04008020d05b0293608010041a0b7000280404088b016c0a0400802045202dc360a048200401023b701002008106e0b70502004010240816e0a078080c010202dc1408010041b2d05b82810020087c1a0b7
  | 7, 1, 6 => 0x503c0401020b016e0a04008037802071c1408015dc020405bdd8140801004080b70502004010682c68e820502004040882dc360a040080c0102382a280200810580b70502032010212416e0a04009c4010202dc140200810580b46386c140801004085170508410020081016e0a0418804013902dc140849008020d05b828100200835c00b7
  | 7, 1, 7 => 0x50200401025e416e0a04248040102041c000a26808020405b028106200810920b70526c10920100408e00050205c010202d8152704008020405b828100200834161c705021ce010212416e088e00802041b82dc140800b5c084905b800360a04008081160488410020081016e0a0401802042882dc14080100408d305b8200401021f46e0b7
  | 7, 1, 8 => 0x400802040f8dc16e0a0400802040f871c360a0403c0401023cf41408010041a0b70526c10020081068e1b050200401020b1de60a04008020405b8281002009441a0b70502004040892416e880400832010202dce60a0a808020405ba281408010041a0b7054a410010212416e00050200401020bd8140904008020d05b8289e0801004080b7
  | 7, 1, 9 => 0x502124020081038e083d80802041b82dc14083d80802040e3829f40801004080b70400802041b82c20e000400802041b82d9360801004083705b800140801004081c60526c10020081038e0a040080c010682dc14bb04008020405b828100200812f60b7040080303020dc16e0a04008080d0882dc140801004097a05b9cc140200810580b7
  | 7, 1, 10 => 0x50200401020dc16f000502004010202dc1408010041a0b463828117000810920b705024102e0081016e0a6e02004010202dc9e0c04008020405b828100252810220b700028100e0081016c0a0400802047b02dc140801060020405b800140801034220b66182810020081016e000500408491602d9300807808020405b8212402008106e0b7
  | 7, 1, 11 => 0x50200401bc01016e000d8281001021258000a040a4040405b0200401020dc161c7050201e020083416e0a040080204be82dd100a0d008020405bc14140200810580b7be02810020081016e0a04008020d1602dd040a04004084905b86ce60a04008020470400802041b82c68e0a045a404010202dc140801078020405b828054400810580b7
  | 7, 1, 12 => 0x40080204288dc16e0a04008020428871c360a0400a8801023828100200dfc080b705020057e0081016e0a0447004010202dc14e304808020405ba281002008106e0b70535010020081016e8a05020040102071c140200810d62c05b8241002008106e0b7000289e060081016c0a04820040102071d307304008020405b828100200810fa0b7
  | 7, 1, 13 => 0x4c02810010212416e730502004010682dc1408008101a4905b8280401020b2180b7040080c01020dc16e0a040080c0102071c000a04008020449b028100200811700b7440280401020b016e0a040080204c082dc1408c0008020405b8281001022e8920b745028100e0081016e0a04008030d0202dc14084900802044638289e0801010220b7
  | 7, 1, 14 => 0x5020f6020081016e0801004083705a31c140800a94084905b82b060801004080b7000201e020081038c0005020020d2482d8149b04008020405b86c140801010220b70502304020081016e0a0400803030202dc000801010223705b0281002008125a0b70d828100200810d6e000502004040887181408015c8020405b8281002008103e0b7
  | 7, 1, 15 => 0x502052020301016e080780802041b82dc14080780802040e38200401020dc171e70538c0401020b016e0a0400802046f82dc100200810583705b828100200810581c70502005440083416e0a0400808111b82dc3688050200401023828055700810580b70502004010211016e0aa182004010202dc140849008020405b828100200811c00b7
  | 7, 2, 0 => 0x50083201020b016e0a0482004010f82dc14080148c020405ba28140801004080b70513c10010212416e0a04008020d6202dc140904008020405ba6014080100408637050200401c281016e0a04008026b0682dc00730400802040e3000180801004080b60502004e700a9408e0ac202004010202dc140801004083005b829c60f01004080b7
  | 7, 2, 1 => 0x5020c47b0081016e0a0400802047d82dc140801004090e05b828100200e18080b70502144020081038e0a01004082c05b49e7a0a04008020405ba201408010041a0b7000211c020081016c730400802041b82dce60a0400802040e3828100200811560b70503010020081016e0a044b804010682dc360a718200401023828100200810a20b7
  | 7, 2, 2 => 0x502004040882c20e0a4d82004040882dc140847008020405b828c40200810580b70d82810010212416e0a0400803870202dc140273804082c05b828107b01004a20b70502004040f84416e0a3b82004010202dc000800810923705b028101a01004080b70002810010212438c0a0418924010202dc000a0400802044b3028100203004080b7
  | 7, 2, 3 => 0x26c103101004080b7
  | 8, 0, 0 => 0x502004010212416e000d8281002008119040a04008020405b800140200810580b605020c4020081016e0a04009ce010202dc140801064020405b829c60801004080b74402810020081016e0a0400802043582dc140801510020405b800140800810920b63982810020081016e0a0403c04010202dc140801004082c05b828100200810168c7
  | 8, 0, 1 => 0x502004010202c68e0a0424804010202dc14083d808020405b828100200810161070002810020081016c0a4d82004010202dc140801004081f05b8281002008106e0b70d82810020081016e000400802041b82d8000a0400802040e30289e0801004080b70502004015281016e000502004010682d9300a04008020405b8281002008101a0b7
  | 8, 0, 2 => 0xa04008081105b028100203004080b70502004010214416e8a0502004010202dc140904008020405b828100200810161c7
  | 9, 0, 0 => 0x140801004080b6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 67
  | 9 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffa8435fca00aa0f221594f48ffaa8435b4a00c5757fce7b5fffffffffffffffaf2f2f15fcf5c5cdcd9facbcb7fffff62e305e8
  | 0, 1 => 0xfa8a803f94a00af2f2615fcf483a8a803184a00ffaa843ffca00ffffffe020000fffa843fffa00ffffffffffffffa8ff23f94fe8
  | 0, 2 => 0xfffa8435b4a00005000dfdfffffa8ff23f94fe8fffff62020000fffffffaebcb7fa8ff23594f48a323260534348af2f2f0020000
  | 0, 3 => 0xc005720e105e8af2f2f15fcf5c50d0d0ea030a3fffa8420200000000001fdfffffa8fa23f94f48af2a0415fca00af2f2f15b4f48
  | 0, 4 => 0x57bca4b5ffffaa842020000fffffff5b4f48fffa8435fca00fffa8431a4a006a5a50db87aa3fffa843fffa005cdcd9facbcb7
  | 0, 5 => 0xffffaf2020000af2f2f15fcf5cfa8fa23594f4805700dc06b017ffafff2020000fffa843fb4a00fedffbffdffff50d0d9ea030b7
  | 0, 6 => 0x57bc0005ffaf2f2615fcf4805705dc06b0b7fa8ff2200000055f0ddea6b0b7ffaa8435fca00fffa843fb4a00fa8ff22e105e8
  | 0, 7 => 0xc570040e7b000aa5f22d597f4bc5757fce7b5ff3ffa8df1efa17fffff63ffffe8ffffffee305e85cdcd9facbcb7ffffa635b4f48
  | 0, 8 => 0xfa8ff23f94fe8af2a54d5fcaa3fa8fa23f94f48c5757fce305e85cdcd9ea4b4b750d5fbea035fffffffff5b4f4850d5ab2a0355c
  | 0, 9 => 0xffafff3ffcffcfa8a89ff94a17fa8ff23f94fe8ffafff202000095a5af247855cffaa843fb4a0050d0d0ea030a3c5757fd1a4a00
  | 0, 10 => 0xc005720e105e8af2f2615b4f48057576006b5e8af2f2f10e8c1400557bc0035ffef7f7fdffffff85252f047855cffaa843ffca00
  | 0, 11 => 0x5700dc06b017c5745dce7b4b7fffff62020000ffafaf2020000c4557bce5b5fffffa8420205ff00057bdfdffffffafff35b4f48
  | 0, 12 => 0xaf2f2f15fcf5cffffffe020000af2f2f15fcf5caf2f2f0a230a3fffedde020000fffffffffffff55a0dd2a680b450d0d0ea4b0b7
  | 0, 13 => 0xfedffbffdffffaf2f2615fcf4805757fc06b5ffef7f7fdffffffc570040e7b000ffaff6202000005700dca6b0b7af2f2f15fcf5c
  | 0, 14 => 0xffafaf3ffcf5cc5757fce7b5fffffa843fb4a00c5757fce7b5fffffffffffffffc5757fce7b5fffa8ff2204b0173a8ffbf184fff
  | 0, 15 => 0x120040020000fffa842020000ffffffe0205ffffffffe023003ef7f7fdffffff7adad0fb87aa3ffffa63ffff4850d0d02a030a0
  | 1, 0 => 0x1fdfa00fffa8420200005dfcdde02000000052b000055cc5757fce7b5ffffffffffffa00fa8ff23f94a00ffffffe020000
  | 1, 1 => 0xa323260534348fffa843fffa00fffa842020000c5757fc020000af2f2f15fca00fffff63ffffe850d0d0ea030a3ffffaf3ffff5c
  | 1, 2 => 0x5700dc06b017ffffffe020000feded9ffdfeb7ffffffe0205ffddfdffe020000fffffff5fcf5caf2f2f15fcf48fffa843ffffff
  | 1, 3 => 0x5700dc06b017fffffff5fcf5cfffff63fb4fe8ffffffffb4fe8ffffffffb4fe800057bc0005e80000001fdfffffffeddffffeb7
  | 1, 4 => 0x57bc00055cfffad4ffffaa3ffffffee7b5ffc5757fca6b4b7fffa8431a4a00ffffaf35fcf5cfffa843fffa00fa8ff23f94f48
  | 1, 5 => 0xfffffff5b4a00ffffffffb4a00af2f2f15fcf5c0000001fdffe83a8ffbf184fff0000001fdff5cffafff35fcf5cfa8ff23f94fe8
  | 1, 6 => 0x1fdffff0000000a4b0b7af2f2fd5fcf5fbfaa8435fca005cdcd9facbcb7a323260534348ffffffee30000ba8fa23594f48
  | 1, 7 => 0xaf2f2f15fcf5cfffad4ffffaa3ffffffe020148fa8ff23f94fe8fffff63ffffe8ffffffea230a350d0d0e0000000000000000000
  | 1, 8 => 0xaf2f2f15fcf5cffffa63ffff48fa8ff23f94fe83a8a803184a00fffffffffffff5cdcd9facbcb7ef7a041fffa00ffffffe430548
  | 1, 9 => 0x57bc0005ff5cdcd9fbcfeb7005000c003003ffffffee7b5fffffa842e30000fffffffffffff000050c0000a3fffad4e020000
  | 1, 10 => 0xd5f5ffee7b5ff405050ca030a350d0d0ea030a3ffaff63ffcfe8ffffffe06b01705700dc0200003ffa8431efa00fffa843fffa00
  | 1, 11 => 0x3ffa8df1efa170000001184a000000001fdfeb7fa8ffbff94fff00057200005e800057bc0005ff3a8a803184a000000000000000
  | 1, 12 => 0xfffffffaebcb7d5f5ffe0200000000000a030a3ffffffe02055cfedffbffdffffaa0a001594a00ffffffe0200003a8a803184a00
  | 1, 13 => 0xfffa843fffaa3fffa843ffca00000009c000017c575760e7b5e800057b00005fcffffffe020000fffa84ffffa03af2f2f15fff5f
  | 1, 14 => 0x7eded9fbcfeb7fffffff1a4a003a8a802000000fffa843fffa00fffffffffffff00057bc0005ff00000011cfa17fffa843fffa00
  | 1, 15 => 0xfa8ff23f97feb0000001fdcffcfffa843fffa17ffffffe124200000009c000017feda803fdfa0054d4d9ea4b4b7fffa843fffa00
  | 2, 0 => 0x5cdcd9ea4b4b7af2f2f15fcf5cfffa8dffffa170000001edbdffc5757fce7b5ff00057bc0005ff0000001fdffffffffaf3ffff5c
  | 2, 1 => 0xc0057bce105ff057004006b000c5757fce7b5ff05700dc06b017fffffff1a4a00ffffffe0205e8fffa8de020000fffa843fffa00
  | 2, 2 => 0xffffffe0200a3fa8ff23f94fe81080802000000af7f2fd5fff5f05200d0068014fffa843fffa00ae0f2b15dcf5c00057bca035ff
  | 2, 3 => 0x57bc0005ff00057bc000000af2f2f15fcf5caf2f7fd5fcfffffffffea230a3c5757fce7b5fffadff2ff97febbfafaf2020000
  | 2, 4 => 0xffafff3ffcffc00057bc04b5ff50d0d0ea000a0af2f2f15fcf5cfffffff5fca0050d0d0ea030a3fa8ff23f94fe8fa8ff2ff94feb
  | 2, 5 => 0xdcddfbfedbdffbfafaf35fcf5c2a0a001184a00ef7f7fdfffffffa8ff23f94fe8000000004b017fadff2ff97feb5080d02a000a0
  | 2, 6 => 0xffffffe020017fa8ff23f94fe805700dc068014fffa843fffa003a8a803184a0005700dc06b017a32326043014805700d006b014
  | 2, 7 => 0xfffa843fffa00af2f2f15b4f48fffa843fffa00ffffffe020000fffa843fffa0000000000005fffa8ff23f94fe8af2f2f15fcf5c
  | 2, 8 => 0xffffffffb4fe88005220410548c5257f0e785fcddfdfffefbdffffafff3fb4fe850d0802a03000c5757fce7b5fffa8ff23f94fe8
  | 2, 9 => 0xe5b5fffffffffffffffaf2e0d15fce14ffffffffffffffffffffffffff8520040478000ffffffee7b0007eded9fbcfeb7
  | 2, 10 => 0x5dfcddfaebcb7ef2f7f1ffcffc0000000514348fffffffffffe8fa8ed03f94ea0fffffffffff5cffffff3fffffcfedffbfacbcb7
  | 2, 11 => 0xc5752f0e7b55cea0f721f94fe8dcddfbfedbdff5cddfbfacbdffc5757fc47855cfffff63fffa00fffffffffffffffffffffffeb7
  | 2, 12 => 0xfffeddfaebcb7fffffffffffffd88df23e90de8c000000e10000fffffffffffffffffaf3fffa00ef7f2f1ffff5cfffffffffffff
  | 2, 13 => 0xfffffffefbdfffffffffffffffef7f7fd5fcf5cfffffffffffffc5757fce7b000ddfcddfefbcb70000001f94fe8feded9ffdfeb7
  | 2, 14 => 0x8d2d2f14f8d5cffffffffffa000000000000000ddfdfffefbdff220200010420000000015dcf5cddfdfffaebcb75cdcd9facbcb7
  | 2, 15 => 0xfa8ff23a80ca0ddf8843efb8000120040020000ffffffffffffffffa842e7b000ffffffe47855caf2f2f047855cffffffee7b5ff
  | 3, 0 => 0xef7f7fce7b5ffffffffee7b5fffffa843aeb800fffffffffcffcffffffffffffffffffffffffff0001220000148fffeddffffeb7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff00000c0000000f000000f00ff00000000000c03037463906df030377f3906d0f0f0f00fcf1c0cccc8b8c2c92fff0300600060
  | 0, 1 => 0xf000003f000000f0f0000fcf003fcfc8b9c6f92ff00003ffc000ffffffc000000fff0003fff000f03ff77f39fedf00ff03f00fe0
  | 0, 2 => 0xfff000000000000f000ffffffff000303f00060fff03000000000fcfcfb8c2c92f00ff00000f00f33337473d36d0f0f0f0000000
  | 0, 3 => 0xc0003006000600f000700fc00cf0fff8ff03ff3fff00000000000000003fffffff00f003f00f000f000000fc0000f0f0f0000f00
  | 0, 4 => 0xffffffffffff00000000000ffffffc000f00fff00000fc000fff00000c4000cf3f3846c5f71f030003f39000000cc03800c80
  | 0, 5 => 0xffff0f0000000000f070038f0cf00f000000f000ff00fc0ff01fff0fff0000000fff00006000000ccfc8b8c2f92f0f0ffff030ff
  | 0, 6 => 0xfffc000fff0f000000fc0000ff0ffc0ff0fff00ff00000000fff0ffffff0ffff000000fc000fff0003f00000f00ff00600060
  | 0, 7 => 0xc03fc88639f9200ff00c003f03c030300639060303fc77939f8dfff0303fff060ffffffc6000600cc00038c2000ffff000000f00
  | 0, 8 => 0xf00ff03f000600f00f0c0fc0e3f000003f00000c0303746000600cccc88000000f0ffffff03fff0fcfcf8000f00f0ff0f3f03f1c
  | 0, 9 => 0xff0fff3ffcffcf0000fff0001f000fc03800f80f00ff7000000030c0c7b93a08eff00003f00000f0f0f0ff030e3c0303779c6f92
  | 0, 10 => 0xcfc03886c60720f0f000000f000ffff000fffe00f0f0f00c0c1000ffffc003fffcf303746fd06d000007003800cf000003f38000
  | 0, 11 => 0xfffcfc0fff9fc030000639000fffff00000000ff0f0f0000000c000300600060fff0000000fff000ffffffffffff0fff0000f00
  | 0, 12 => 0xf0f0f00fc00c0fcfcf8000000000007003800c0f0f0f3f030e3fffcc880000000fcfcfb8fef9eff00ff3ffc0fcf0f0f0ffff0ff
  | 0, 13 => 0xfc03800f80000f000038f000fffffc0fffffc03037463906dc030000639000ff0ff000000000ff00fffff0ff0f0f0800fcf10
  | 0, 14 => 0xff0f0f3ffcf1cf03037473906df030003f00000c03037403800cfff0377fff06d000007003800cf00ff000ff01f3fc03779c606d
  | 0, 15 => 0xf33037473d06dffffc88000000ffffffc000fffffffffc003003cf3f3f46fdf7dfffff8ffc7ff3ffff003ffff00f0f0f03f030e0
  | 1, 0 => 0x3fff000f0300000000000ffccfc000000000f0f0000f1cc03007063900cffffffffff000f00ff03f00000fff0374000000
  | 1, 1 => 0xf33037473d06d0fc00038fe0000fc0000000000c0303740000000f0f0f00fc000fffff03ffffe0f0f0307f03061ffff0f3ffff1c
  | 1, 2 => 0xfff03fc7ff07ff03ff740000000cccc8b8c2c92ffffffc00006dccfcffc000000ffffffc0fcf1c0f0f0f00fcf00fff0003fff06d
  | 1, 3 => 0xfc00f80fe01effffffc0c0f10fffff03f00fe0ffffffc600f60ffffffff00fe0000fffc000fe000000038fef9efffcc8bfffc92
  | 1, 4 => 0xfffc000f1cfff0f0ffff0e3ffffffc63906dc030374000000fff00039c6000ffff0f00fcf1cfff0307fff061f00ff03f00f00
  | 1, 5 => 0xffffffc000000ffffffff000000f0f0f0038f0c0000003ffffe03fcffff9c6fff0000003ffff1cff0fff00fcf1cf03ff07f01fe1
  | 1, 6 => 0x3fff06d0000003fff0ff0f0f0fc0fcf1f3fc00039fe0000fccc8b8c6c92f03337473936dffffffc600000300fc03900f80
  | 1, 7 => 0xf0f0f00c0f10fff0307fff061ffffffc00036df00ff8bf00ff2f03ff03f39fe0ffffffff030e3f0f0f0c0000000fc00880c6012
  | 1, 8 => 0xc0f0f00f8f1cfff0003fff000ffcff8bfc6ff2300fc03900f80fffff8bfffff20ccfc8b8c2f92cf300006fd000ffffffc000000
  | 1, 9 => 0xfcf8000f9e0cccc8b9c6f9200f000c003003ffffffc600060fff0000600000fff0303fff0600000f0c0000e3fff0f0c000000
  | 1, 10 => 0xf0f0f7ff3b0efc030304601061f030f07f010e1ff0ff03ffcfe0ffffffc0ff01f0ff00fc0000003ff00039ff000fff0003f39000
  | 1, 11 => 0x3fffcff9fff9f00000039c6f920000003fffc92f00fffff00fff000ff00000fe0000ff74000fedfffff8ffc7ff3000fc88000f92
  | 1, 12 => 0xfffffff8c2c92f0f0f7c0000000000003f030e3ffffffc000f1cfccff8bfc2ff20000000000000ffffffc0c60123fc00039c6000
  | 1, 13 => 0xfff0003fff0e3fff0003ffc000000fcfc000f9fc030300639060000fff0000ffcffffffc000f92fff000ffff0030f0f0f00fff1f
  | 1, 14 => 0xfcfc8b8c6f92fffffff9c6f923fcfc88000000fff0003fc2000ffffffffff06d0fcfffc0c6fff00000039fff9ffff00038fe000
  | 1, 15 => 0xf00ff03f03fe30000003ffcffcfff0003fff01fffffffc10430000000fc00001ffcc0003fc200000c0c0b802082fff008bfff012
  | 2, 0 => 0xcc00000000000f0fcf80fcf9efff00fffff01f0000003efbcffc03fffc639fff000037400006d0000003f39fedfff0073fff00c
  | 2, 1 => 0xc00fffc600fff0ff00000ff000cff03fc6ff07f003007403900dffffffc0c4f10ffffffc000fe0fff00fc000000cff0003eff000
  | 2, 2 => 0xffffffc0000e3f00ff03800f8030c0c0b9020820fff0fc0fff1f0f000f00fc01cffc0003ffe0000c0f0800c0f10000fffff03fff
  | 2, 3 => 0xf03fffc701fff000fffc0000000fcf0f80fef1e0f0fffc0fcfffffffffc601061c030374600060f03ff07f01fe13fcfcf8000000
  | 2, 4 => 0xf00ff73f38fec000fffc0ffffff0f0f0ff000e00f0f0700fcf0cffffffc0fc000fff0f8ffc70f3f00f303f00f60f00ff0ff00fe3
  | 2, 5 => 0xcccc8b8c2c923fcfcfb9fef9e0f0f0800c4f10c03f374639f6df00ff00600f6000000000ff01ff0fff0ff03fe3f000f03f000e0
  | 2, 6 => 0xffffffc00001ff00fc03f00f800ff00fc0fc01cff30003ffd0000fcfc8b8c6f920ff00740ff00df33337463906d0ff00f00ff01c
  | 2, 7 => 0xfff00006fd000000f070000f00ffffc8bffff92ffffffc701061fcf0003ffb0000000000000ffff00cf03f00ce00f0c0f00fcc1c
  | 2, 8 => 0xf03ff77f00fe00000000000000c00037063806cccfcfffefbcffff0fff3f00fe0f0f0003f03000c00037063806cc00ff03e00fe0
  | 2, 9 => 0x63906dffff3f7ffff7d0f0c0800fcc10fcfffffffbffffffffff8fef9e0000000038000ffffffc6390003fcfc8b9c6f92
  | 2, 10 => 0xffccff8ffc9fcf0f3f06fcf7c000000073d36dfffffffffffe0f00cc03f00c80fffffffffff1cffffff3fffffcfccff8b8c2c92
  | 2, 11 => 0xc03007063900cc00f300600f60ccccf8bec2cf20ccffff8c2fffc03037403800cfffff03fff000fffcffffffcffffffffffffc92
  | 2, 12 => 0xfffcc8b8c2c92ffffffffc2ff2c00cf03e00ce0c000000600000ffcfffbffeffeffff0f3fff000cf3f0f06fdf1cffffcfbffff9e
  | 2, 13 => 0xfffffffefbcffcffffffefffffcf3f3f40fcf1cff3fff7ffdffdc030374639000ccfcc8befbc920000003f00fe0fcccc8bfc2c92
  | 2, 14 => 0xc0c0f00f8c1cfff0377fff000f0303047010610ccccfb8fac9e330300010430000000000fcf1cccfcfff8c2c92fcfcf8ffc3cf3
  | 2, 15 => 0xf00ff03800c80ccf0003efb000033007403d00dfffff77ffffedfff0000639000ffffffc03800c0f0f0f003800cfff037463906d
  | 3, 0 => 0xcf3f3f463906df03ff7463906dfff00038c2000fffffffffcffcffffffff39fedffffffc6fdf7d000337400036d0fccc8b8fec92
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 392 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 392 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 392 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 392 then wireAt i else 0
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
  | 5 => 12
  | 6 => 184
  | 7 => 176
  | 8 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xed422ae6e87a4a72ba39c8f49bfe93a59047d28c83660bc57c32ae0672b137aa6e7b6f106d65d71e38b359e4225fdd09
  | 6, 0 => 0x5cee90aa5cdfbc675c01bfb55a978a1659614cc7594f66575836f9ce555beb3854cd3d9b51b368b950f21c7c504d1b664f961c714cb72a4d4c04498a4504bb6644274e6f42d5407041dc5be7411ec915401ac5c73d43f7053b65dd073b4f1a3d3a83845a38169ff036d20b0d360d3e6335e154fc345e85a0307215ee2febe2292dbb1c112c27e41c2af8e780298dbf5d23823642218a93992110af4b20a58c601e05fda71defabf81dd6fe441d5c35fd1bcfa8b11b9a5afd1a485b9f1a424a5b18e09bda1852089e17db0f471436a8cf13af132511cf43e61081a2b40d6e00040c80440c0a4b57080a23ab5b0907320307e28b4807cf9589064f26a90285775d
  | 6, 1 => 0xbbc625e4baaba8f4b927a808b87c84eeb7da6636b748b437b695d153b18a6c2bae48688badfbabaead4ed288abe5e80ea9a734dda72b7748a71b6b7ba6ccba66a6646c86a5918495a20cb053a0e92190a0cac179a05705b09aabdc8399aeab29996b0ffc9960fc1d98fd0b2b97ed192a9647ccd2914a48279111107d901bf6448cdb105d86faba858519bfaf84f1b383848c29c183d52acc838e027e83612bb28312c38482982cd58256c2f87f932c8b7b40069976a26c5376398c3b75682682745d66c673d67853728abf8871aa9b206f6e6cbb6f6e5ddf6ecf20496bf605616b2526966a3c13f463dd58df63af9dce60b37d085ed599bd5da51c825d8b8fbf
  | 6, 2 => 0xfed0752ffe90c564fbe664bffb7c33c1fb2d1950fab7b6d4fa348c1cf831b356f78c5034f71e8aaef68c41c9f5c2c6e4f58143c5f2ccd943eedcc7aaeec83648ee86cc6be82646fbe10be18edf64fc14ddc65de0dd90358bdd5a738fdd2ca284dd2501e0dcf9f34ddc9e4955dc0183aadbb8eccbd9667cead925130dd82fb858d7088674d6c089bad48f48f4d39697c6d18f16f5d183a31bd0799cbfd057f16ccf98f1fbcc367697ca4d916fc8445d43c7823c5bc5bd3412c55cb114c44c588bc43d418dc40aeeaec2a82ee4c183b889c11d5d39bf92c068bf6d831fbbf92494
  | 7, 0 => 0x702836726f8c1d706e5f80a26e49b52f6d61b8066d3410946c6644106c476c93681b177265e7777464d78d5f635a9ce35f5b611c5ccd79aa591a7b98534c5fca51e60b16518f7ded4c722d774c4168ff4bba73754b1424ae4aa3283c49fb344e48ca1dbc47fe25014598d9b843f0258642f0cef842af651b3d56bdcb3c9cd1523c93d68338feec04386a8eda352057f3305b944b2fa9eda22e63b11b28af9a5f2651b39b263adc02258025e12435fb021b105db8174e6b5615742f591481e5d813f27ec21081a2b4100b99e30feebe940da4b7a20d8c9dfd0c3db0a10b314bd10aefe1f40a67b3180a04aa7a06bfde4606bfb2000285775d0270056701776b38
  | 7, 1 => 0xb94a8c52b8a236eab797859ab60dfb4eb5315adcb1ca5fe8b1a19a32b1603055b146d476b03fe7b0b030e20eaddfa7d0ad9e3df3ac5f927eaaa2a43aaa43ac89a7c2754fa7352f85a72643bba62fb2c9a4a41a72a3407d8ca2e17a9ba258356da13e3edda0e92190a0c8261d98393037952d4d4c93ded9fb937eb994931a7e0892e6c63c8f24d3da8e26592d8e11b4498c1c8bfc8bf885018bdb221f8a07c285884e22da8766cf198728ca3f869009f985e9de9d85e7063284d6df1383ffe237826b274781f5d0b57e9f89ce7e1635127dd4cb357c500c197add976c799caff577eef9447751bd6d74a00f5773e7d5d772cd7de072b9588b724e37d1707f123a
  | 7, 2 => 0xfe90c564fcd07350f852e3b6f58b4f82f566d2a7f1f4ce40ed59a62aec7677dbec0b32d9ea9fe78ce976a105e784f898e63e0d27e5d76e0ce4776b9de15b4994e153ffa9e117a08be0f2ac9bdf1d8cc7de99ae29dd46188ddd045310dd0337f1dc0183aada978025d82f3b6dd7372d5ed6e48293d6cbe2acd640fc17d62fc9aad55b2a88d4eb6d6ad309f04ad0a5b099ca7a90afc9b7e811c8ab6b18c7f93595c7c502e3c59157cac2dac1d6c0d25ad0bb86fa44baa25494ba018b47b97543bd
  | 8, 0 => 0xd6cbe2acd309f04ab146d476a3407d8c681b1772305b944b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x190200003204000064080000c810000190200003204000064080000c81002018840200320400006408021040201
  | 6, 0 => 0xc202000000000000000000000000000000200018404002808080000000000000000032040000000000000a1010001c202003104040000000800000000000000000310404000000080000000a21224020010040400000008000000000020202000284040042080800000000000000000000000000000080000001
  | 6, 1 => 0x2420200000000000000080000000001a0202000000000003080800000000000c202000000000000000800501010002420200000000000000000000001000000000001840400000000000a101000042020000000000000000000000000000002003404040068080800000010000000000100404000000000000000
  | 6, 2 => 0x200000000000908080000000000a0202000000000000000800000000000000000038404006808080050101000000000002840400000000008410100000000000000040020080800000000000000000008404000000000050101000000000000000000010808000a1010000000000038404000000000000000
  | 6, 3 => 0x2420200008404000000000100101001a020200000000000000000000000000000000000000000050808000000000108202000000000028080800d010100024202000084040000000000000010002020200000000000000080000001000000000000840400000000000a1010000000000048404004208080000000
  | 6, 4 => 0x2000000000000000000000010000420200038404006808080000000000000020034040400080808000610100000000000000000020080800c810000000000002104040000000000061010000000000320401a8489008000e10100000002003404040000000800c41010001c20200000000000000080010101
  | 6, 5 => 0x200000004000000000000000000000000000000000000000000000000000000000404040000000000c4101000000000000000400000000000e101001a02020000000000000000000000100000002001004040000000800c4101
  | 7, 0 => 0x10820200000000000000080000001000000020000000000000000000000100000000000000040000000800021010000c202000184040000000800000010000000200000004000000000012101000000020000000400030808000e101001a020200000000000000000000001000000020000000400000000000a101
  | 7, 1 => 0x14202000284040000000800000010000420200000004000508080000000000000020000000000000008000000100004202000000000009080800000000000000000000004000000080000001000000020004840400050808000000100000002003104040000000800000010001c2020034040400000008000a101
  | 7, 2 => 0x4202000084040000000800000000001c2020000000000680808000000100000002000000040000000000000000000000200100404000000000000001000000000000000400090808000e101001a02020000000400090808000000000000000000000000003080800000010000000000000000000000000012101
  | 7, 3 => 0x400000000000000100000002000000000007080800d0101000000020000000400070808000e101001a0202000184040000000000000000000000200000004000000080000001000000000000000400000008005010100122202000000040000000800000000000000000000000000000080000000
  | 7, 4 => 0x1a0202000000040000000000000010000000200000004000000000000000000000020000000000090808000000000000002000000040000000800000010000000200000000000000080000001000000000002840400000008000000100020202000000000001080800000000000000000000000000000000000001
  | 7, 5 => 0x200000000000000080006101000000000000000000000000000210100000000000000000000000800061010000000000000004000000000000000
  | 8, 0 => 0x800000010000000200000004000000080000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 1 => checkCutEntry dom_93 roots_93 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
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
private theorem z5_144 : ∀ i, 144 ≤ i → i < 150 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 144 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 150 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 z5_96) (range_split z5_112 (range_split z5_128 z5_144))))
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
private theorem z6_704 : ∀ i, 704 ≤ i → i < 705 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 704 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 705 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160)))) (range_split (range_split (range_split z6_176 z6_192) (range_split z6_208 (range_split z6_224 z6_240))) (range_split (range_split z6_256 (range_split z6_272 z6_288)) (range_split z6_304 (range_split z6_320 z6_336))))) (range_split (range_split (range_split (range_split z6_352 z6_368) (range_split z6_384 (range_split z6_400 z6_416))) (range_split (range_split z6_432 (range_split z6_448 z6_464)) (range_split z6_480 (range_split z6_496 z6_512)))) (range_split (range_split (range_split z6_528 (range_split z6_544 z6_560)) (range_split z6_576 (range_split z6_592 z6_608))) (range_split (range_split z6_624 (range_split z6_640 z6_656)) (range_split z6_672 (range_split z6_688 z6_704))))))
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
private theorem z7_560 : ∀ i, 560 ≤ i → i < 561 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 560 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 561 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272))))) (range_split (range_split (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416)))) (range_split (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480)) (range_split (range_split z7_496 z7_512) (range_split z7_528 (range_split z7_544 z7_560))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 38 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 38 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_95 goal_95 := by
    have h0 : isConstB dom_95 goal_95 = false := by decide +kernel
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

end S_95

theorem low_95 : Lower dom_95 roots_95 goal_95 10 := S_95.noCircuit

theorem low_127 : Lower dom_127 roots_127 goal_127 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffffffff00000000ffffffff00000000, 5, 37)] (by decide +kernel) (by decide +kernel) low_95

def target (x : Fin 7 → Bool) : Bool := (4441185277566978675775647921999402871 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [6, 4]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [2, 10]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [14, 0]⟩, ⟨.and, [13, 15]⟩, ⟨.not, [16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_95900__k11_aux

theorem PEqualNP.Outside.V_meta_95900__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4441185277566978675775647921999402871 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4441185277566978675775647921999402871 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95900__k11_aux.upper, PEqualNP.Outside.V_meta_95900__k11_aux.lower⟩
