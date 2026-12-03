import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_132789__k11_aux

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

def dom_7 : Nat := 0xff
def goal_7 : Nat := 0x3535353535353535353535353535353535353535353535353535353535353535
def roots_7 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]

def dom_38 : Nat := 0x5500000055
def goal_38 : Nat := 0xf0f0f0f03f3f3f3ff0f0f0f03f3f3f3ff0f0f0f03f3f3f3ff0f0f0f03f3f3f3f
def roots_38 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_49 : Nat := 0x3000300030003
def goal_49 : Nat := 0xffff000055555555ffff000055555555ffff000055555555ffff000055555555
def roots_49 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_50 : Nat := 0x5000500050005
def goal_50 : Nat := 0xffff00003333ffffffff00003333ffffffff00003333ffffffff00003333ffff
def roots_50 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xf535f535f535f535f535f535f535f535f535f535f535f535f535f535f535f535
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0x3131353531313535313135353131353531313535313135353131353531313535
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0xdd115555dd115555dd115555dd115555dd115555dd115555dd115555dd115555
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0xf0f0f0f035353535f0f0f0f035353535f0f0f0f035353535f0f0f0f035353535
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0xf0f0f0f0ff3fff3ff0f0f0f0ff3fff3ff0f0f0f0ff3fff3ff0f0f0f0ff3fff3f
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0xffff000011115555ffff000011115555ffff000011115555ffff000011115555
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0xfffff0f0f5f5f5f5fffff0f0f5f5f5f5fffff0f0f5f5f5f5fffff0f0f5f5f5f5
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xfffff0f033333f3ffffff0f033333f3ffffff0f033333f3ffffff0f033333f3f
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xffff0000ff33ffffffff0000ff33ffffffff0000ff33ffffffff0000ff33ffff
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xfd31f535fd31f535fd31f535fd31f535fd31f535fd31f535fd31f535fd31f535
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xf0f0f0f0f535f535f0f0f0f0f535f535f0f0f0f0f535f535f0f0f0f0f535f535
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xfffff0f031313535fffff0f031313535fffff0f031313535fffff0f031313535
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xffff0000dd115555ffff0000dd115555ffff0000dd115555ffff0000dd115555
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xfffff0f0ff33ff3ffffff0f0ff33ff3ffffff0f0ff33ff3ffffff0f0ff33ff3f
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfffff0f0fd31f535fffff0f0fd31f535fffff0f0fd31f535fffff0f0fd31f535
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_7
def pairsG : List (Nat × Nat) := [(1, 0), (1, 5), (3, 2), (6, 2), (6, 4), (7, 5)]
def r1sG : List Nat := [1, 1, 3, 6, 6, 7]
def r2sG : List Nat := [0, 5, 2, 2, 4, 5]
def mpG : Nat := 0x3f
def pool6G : List Nat := [7726763606016]
def xsM : List Nat := roots_7.map (· &&& dom_7)
def goalM : Nat := goal_7 &&& dom_7
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd4bda944b9c4280c842da32b62907b872598fd711283130f
  | 4, 0 => 0xd4bda944
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5533faf0c0ccaa0f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2227173871d88e326883
  | 4, 0, 0 => 0x1113
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 8 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x603ff8e3c9c7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x773cb200c88d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 8 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 8 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 8 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_7 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_7 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_7 goalM u ys) : RunD dom_7 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_7 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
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
  scr dom_7 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_7 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_7 roots_7 goal_7 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_7 goal_7 := by
    have h0 : isConstB dom_7 goal_7 = false := by decide +kernel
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

end S_7

theorem low_7 : Lower dom_7 roots_7 goal_7 5 := S_7.noCircuit

namespace S_38
def pairsG : List (Nat × Nat) := [(32, 0), (6, 2), (34, 2), (6, 4), (6, 38), (32, 36), (34, 38)]
def r1sG : List Nat := [32, 6, 34, 6, 6, 32, 34]
def r2sG : List Nat := [0, 2, 2, 4, 38, 36, 38]
def mpG : Nat := 0x7f
def pool6G : List Nat := [6622940233728]
def xsM : List Nat := roots_38.map (· &&& dom_38)
def goalM : Nat := goal_38 &&& dom_38
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xa22c07f1
  | 3, 0 => 0xd913e385c98f37ffbea12614834a950169ecf1220aa7cb22
  | 4, 0 => 0x69ecf122
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xab0000000100880000008d00000005088000000881400000016a800000005000000040
  | 0, 1 => 0x5500000044
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x814343731463145314331323
  | 4, 0, 0 => 0x1433
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 39 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x346909abd9729a
  | 0, 1 => 0x7f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1f414f8ac1f870
  | 0, 1 => 0x76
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_38 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_38 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_38 goalM u ys) : RunD dom_38 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_38 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_38 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_38 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_38 roots_38 goal_38 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_38 goal_38 := by
    have h0 : isConstB dom_38 goal_38 = false := by decide +kernel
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

end S_38

theorem low_38 : Lower dom_38 roots_38 goal_38 5 := S_38.noCircuit

namespace S_49
def pairsG : List (Nat × Nat) := [(1, 0), (32, 0), (17, 16), (17, 49), (32, 48), (33, 49)]
def r1sG : List Nat := [1, 32, 17, 17, 32, 33]
def r2sG : List Nat := [0, 0, 16, 49, 48, 49]
def mpG : Nat := 0x3f
def pool6G : List Nat := [18764997328896]
def xsM : List Nat := roots_49.map (· &&& dom_49)
def goalM : Nat := goal_49 &&& dom_49
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xec0aa458
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3000300000000c0000000c0002000200020002
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 50 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3232d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x38f28
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_49 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_49 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_49 goalM u ys) : RunD dom_49 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_49 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_49 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_49 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_49 roots_49 goal_49 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_49 goal_49 := by
    have h0 : isConstB dom_49 goal_49 = false := by decide +kernel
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

end S_49

theorem low_49 : Lower dom_49 roots_49 goal_49 4 := S_49.noCircuit

def isoMv_50 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_50 : Lower dom_50 roots_50 goal_50 5 :=
  lower_iso isoMv_50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38

theorem low_15 : Lower dom_15 roots_15 goal_15 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00, 6, 14)] (by decide +kernel) (by decide +kernel) low_7

theorem low_23 : Lower dom_23 roots_23 goal_23 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff0000, 2, 18)] (by decide +kernel) (by decide +kernel) low_7

namespace S_27
def pairsG : List (Nat × Nat) := [(1, 0), (3, 2), (18, 2), (9, 8), (11, 10), (11, 27), (17, 16), (18, 16), (18, 26), (19, 27), (25, 24), (25, 27)]
def r1sG : List Nat := [1, 3, 18, 9, 11, 11, 17, 18, 18, 19, 25, 25]
def r2sG : List Nat := [0, 2, 2, 8, 10, 27, 16, 16, 26, 27, 24, 27]
def mpG : Nat := 0xfff
def pool6G : List Nat := [12142057095168]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x9844555f
  | 4, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000c0c0c0cf000f00c0c0000a0a0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8984
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc43b6c38384e7b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe0b36f38b20a20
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_27 == dom_27) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_27 goal_27 := by
    have h0 : isConstB dom_27 goal_27 = false := by decide +kernel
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

end S_27

theorem low_27 : Lower dom_27 roots_27 goal_27 5 := S_27.noCircuit

namespace S_39
def pairsG : List (Nat × Nat) := [(1, 0), (32, 0), (1, 5), (3, 2), (6, 2), (34, 2), (6, 4), (7, 5), (6, 38), (7, 39), (32, 36), (33, 37), (34, 38), (35, 39)]
def r1sG : List Nat := [1, 32, 1, 3, 6, 34, 6, 7, 6, 7, 32, 33, 34, 35]
def r2sG : List Nat := [0, 0, 5, 2, 2, 2, 4, 5, 38, 39, 36, 37, 38, 39]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [7726763606016]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 3 => 1
  | 4 => 14
  | 5 => 8
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x73351650
  | 4, 0 => 0xf9393048e7213d63e08831c1d0a42455b9298a1eb6fd1efd9f0277a16fa607716d592d1545b1378a45a9bd322f2ca42423a6000817d382da
  | 5, 0 => 0xc4a547d2ba6e77ceb6f5a4a5a7119739a0788b9792bf07eb661cc803059a1708
  | 6, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0000000c0cc000000cc0500000005ff000000003f0000003fff00000030f0000000f0aa000000aa
  | 0, 1 => 0x3300000033cf000000cfc8000000c83000000030fc000000fcea000000ea0f0000000ffa000000fa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x4e09440f9448694481f441e0441a64481d4410c44b70441a7447094481744165441034
  | 5, 0, 0 => 0x4167054b16050460940410f40481644160954160f5041704
  | 6, 0, 0 => 0x41604
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf433f8508bc22f0bfc220f42a8d
  | 0, 1 => 0x301ffff8f60000cfe2bddf0bebdd
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcc0333800eff0033fffc4ff12a84
  | 0, 1 => 0x331f33bcc00cc4fff3b8400effc4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 16 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 16 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 16 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 16 then wireAt i else 0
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
  | 4 => 18
  | 5 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf9695d3cdb6b3943ce294fa0cd4b4082cb872bd7cab0985eb9693a0b7ea6ce1f7c0c25fb76e5fe7b73b2a6f96ec2c0b36c28188f6829b5112a0faba6268db65e10109d500e38f5ca
  | 5, 0 => 0xe67e1034a7717904a58940fea25e47989b5b93198fe2317a8ac538fc76e5fe7b708f56695e2627a43e9727f53bfcf2ea3bfc7fd1385d57c42b6625b42b3eec7d195b4b5b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2101000018410006100401010a1008110006101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x406575122654413210
  | 5, 0 => 0x88866666868688686
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_7 roots_7 5 s ws hint
  | 1 => checkCutEntry dom_38 roots_38 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 14 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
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

theorem low_46 : Lower dom_46 roots_46 goal_46 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x550000005500, 6, 14)] (by decide +kernel) (by decide +kernel) low_38

theorem low_51 : Lower dom_51 roots_51 goal_51 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a, 0, 1)] (by decide +kernel) (by decide +kernel) low_50

theorem low_53 : Lower dom_53 roots_53 goal_53 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x30003000300030, 1, 5)] (by decide +kernel) (by decide +kernel) low_49

theorem low_54 : Lower dom_54 roots_54 goal_54 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x50005000500050, 2, 6)] (by decide +kernel) (by decide +kernel) low_50

def isoMv_58 : List (Nat × Nat) := [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]
theorem low_58 : Lower dom_58 roots_58 goal_58 6 :=
  lower_iso isoMv_58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46

namespace S_31
def pairsG : List (Nat × Nat) := [(1, 0), (1, 5), (3, 2), (6, 2), (18, 2), (6, 4), (7, 5), (6, 14), (7, 15), (9, 8), (9, 13), (11, 10), (11, 15), (11, 27), (17, 16), (18, 16), (17, 21), (18, 26), (19, 27), (22, 20), (23, 21), (22, 30), (23, 31), (25, 24), (25, 27), (25, 29)]
def r1sG : List Nat := [1, 1, 3, 6, 18, 6, 7, 6, 7, 9, 9, 11, 11, 11, 17, 18, 17, 18, 19, 22, 23, 22, 23, 25, 25, 25]
def r2sG : List Nat := [0, 5, 2, 2, 2, 4, 5, 14, 15, 8, 13, 10, 15, 27, 16, 16, 21, 26, 27, 20, 21, 30, 31, 24, 27, 29]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [25387937562624]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 3 => 1
  | 4 => 5
  | 5 => 18
  | 6 => 11
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb09533d8
  | 4, 0 => 0xfc2528c8ad2260eb766dd81a5d047ac728a66a9d
  | 5, 0 => 0xfd51d08bee7f0edfcd39c9f0b2d4feda9faf90668f7434a4887f5fa980a290bc7f482aa174365f8d6d4c782a6c51a7bf4f6731104bb984cd49cd86b02c11b028091b60c3031214e2
  | 6, 0 => 0xf8b3c781b762f0af974979bd92b4184b89b3f04d7f5dffb9599be9b22c356191202fbf5614e17f6b0d59fc0a
  | 7, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0aaaaaaaa33333f3ffffff0f0ccccccccff00ff00f5f5f5f5ccccc0c0
  | 0, 1 => 0x5050505ffff0000ff33ff33ffff333333333333fcfcfcfceeeeeaea55555555
  | 0, 2 => 0xfafafafa00000f0feeeeeeee888888880f0f0f0f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8203
  | 4, 0, 0 => 0x12806411d20411c08411cc54208234
  | 5, 0, 0 => 0x708cb8288e334d5cd3996ac11c665708e85a80470191c23ca2a412866511c6032904732d5c21a20ae104e35708e37ab9a7199482380cac11ccb5
  | 5, 0, 1 => 0x1c2a1d6a411c685
  | 6, 0, 0 => 0x411c665708e33219c251c6660384732d40e150e35708e332d80e10cd0570a871999c238cd16038471a15c23c8666
  | 7, 0, 0 => 0xe11c665
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1e007a3d57f47e05f81fffc1f81fae7f3803e001ea07e07e81f8
  | 0, 1 => 0xa0043ffc010e05f80fffc613e05180c7eb9fcffffffc2a80b8
  | 0, 2 => 0x3fd7fef000f81fffffff150e51387fe17
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x9e4578b553542a6739fffff5e2598e673e63f80bef7ffd663180
  | 0, 1 => 0x20b2877ffe000fffff8fffe663a67198f7f3dfeddcd708aacabd
  | 0, 2 => 0x37d35e20002877773dde510c40186ea1d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 21 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 21 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 21 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 21 then wireAt i else 0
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
  | 4 => 10
  | 5 => 33
  | 6 => 24
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xeb4048fce654399cd5eca05acdfb6c70c3d55ad5bb2842618fa035f9868411164c1c86a11afafc51
  | 5, 0 => 0xfe9547dbfc36fb60f3f45547eea19148e2ec858ae0c3f1ace05b7550d9ec5d8cc439a1f2c42dbd66af39eb00a9e72701a9d456f19acea376930c33168f9570a76519ecaa63517fc15e2e0e30584d6a3b552de63252b9fb6450e1ccfb466d415d460ca3353f47ba24333979262d0c83e027b9bfe12515df97240c5be21f16380d1eb997e3
  | 6, 0 => 0xea902df2e39fa026e269044ad5d7a2ceceef2316c3e14ac6b98e8086b96ea3a2b41bdfa3aacb8ff0a78f08149dcd98c68fd54a876f4ea54c62f72036569c8b90564c935634b0cb8f258c480e21a8620b1f16380d1e29e5df09e2bbbd090d6eb4
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x4200000084040005080800c9100000000040001840000030808000a100001022000000000000408808008410100000002d10188040062081410c9200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1430012100
  | 5, 0 => 0xb8d96f5bcfed6cbeba37bdbc3ba98765
  | 5, 1 => 0xb
  | 6, 0 => 0x63366b3636363336b66b6366
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_23 roots_23 6 s ws hint
  | 1 => checkCutEntry dom_15 roots_15 6 s ws hint
  | 2 => checkCutEntry dom_27 roots_27 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 8 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 8 := S_31.noCircuit

theorem low_47 : Lower dom_47 roots_47 goal_47 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff00, 6, 14)] (by decide +kernel) (by decide +kernel) low_39

namespace S_55
def pairsG : List (Nat × Nat) := [(1, 0), (32, 0), (1, 5), (3, 2), (6, 2), (18, 2), (34, 2), (6, 4), (7, 5), (6, 38), (7, 39), (17, 16), (18, 16), (17, 21), (17, 49), (18, 50), (19, 51), (22, 20), (23, 21), (22, 54), (23, 55), (32, 36), (32, 48), (33, 37), (33, 49), (34, 38), (34, 50), (35, 39), (35, 51)]
def r1sG : List Nat := [1, 32, 1, 3, 6, 18, 34, 6, 7, 6, 7, 17, 18, 17, 17, 18, 19, 22, 23, 22, 23, 32, 32, 33, 33, 34, 34, 35, 35]
def r2sG : List Nat := [0, 0, 5, 2, 2, 2, 2, 4, 5, 38, 39, 16, 16, 21, 49, 50, 51, 20, 21, 54, 55, 36, 48, 37, 49, 38, 50, 39, 51]
def mpG : Nat := 0x1fffffff
def pool6G : List Nat := [25387937562624]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 5
  | 5 => 48
  | 6 => 58
  | 7 => 14
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xab76431c6023b033413bd0f52079eddc02833d2e
  | 5, 0 => 0xff1998fdee3bc845ed966141e9e6352ee31fa095e23dc374dc116a55d6d92cdcd27d0778cfb2bf53c7a8f999c68abc7bbe59f090bd7f879dbd102d22af1c3f6ea9008152a4670cce9e77b4e09a240eea8ecb711d8bbaadf786c929148567ef5183a2437d800895367ca4bbfe6e2de41c682b9c81629c71cb620c769e612e150255e3ffba549a3c4c498db08041308a683e74b4bf3c86a8d23254d2472c9642df272fe93a25f5787325e625cc1ac9754910f1d9f40f0af0600ac580d50668d4d2
  | 6, 0 => 0xfc33dcaaf7f9108df7197b69ed43ddedec2d65d8ebd3e294eb718020eab1ea9ee8b0e5d9d40ee4b7d2c52149cafa4c56bf6f1de2ba45e4fdb359e7d4ab07f9e6a542467ea323282f9ab9415c936795648f1cbef188f065d287ac8133856379f17fb17ead7e36a1b87c53e366768e2ffe74ef882273c1d5c9700c1cb16ed2499268111a2b64b37ee463069edd568436f953f2752253a251f451cff42744a985df3ee3d2773d452a9b3baa6c9a355327d82f7892332bfc71b425cd91e924ee3b74231bdda721ce839f19b85bdb17d82db11085cab80fa80a5c0392d44e0311e4a2027e50a600d1709f
  | 7, 0 => 0xfc6186b5f903eb6ef7570b67d8f9f269d1cd36f1cffad924c1598de7a3f876e697e340d82932dee327b801ee236d2b7b11927a610322b61c
  | 8, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00cc00ccff00ff00fc00fcf000f000f000f000000f0033003fff00ff00000000ff00f000cc00c0fc00fc00fc00fcaa00aa00aa00aa
  | 0, 1 => 0xcc00cc0088008800000000ff00ffff00ff00fa00faff000000ff000033003300330033ff00fa00ee00eaff00f000ff00f0f000f000f500f5
  | 0, 2 => 0x550055cc00c000cc00c0ff00ff00f000f0ff00ff00aa00aa00000f0000000f000000000500050f000f000f000fff00ff00ee00ee
  | 0, 3 => 0x33003000330030ff00ff00cc00ccfa00fa00fa00faff00ff0033003355005500550055000000000f000fff000000ff003300000000330033
  | 0, 4 => 0xff00ff00ff00f0ff00fc00ff00fc11001100110011ee00ee00ee00eeff00ff00cc00c0cc00cf00cc00cf
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xca08540c9207418308040c500440c20404
  | 5, 0, 0 => 0x24558039451c04ce5003085011c0cc15b50c500b4d4324701a50d914061432451d7550324559550c900b55031474d433051d253002d139500cc14f52411c0394d0cc14b5
  | 5, 0, 1 => 0xcc2051d5e0c9040570c140614324501855032452d4304701350c91407d4c7452ce57836450143307457578308501433052d750d9147014324214050cc74561430851c05
  | 5, 0, 2 => 0x843245015e0c501350cc011614c15b2ce519e0c901540cc2d155032411d4315601350c58004d43245800518324701433056d8554325601491402ce55431c04d4d5432475
  | 6, 0, 0 => 0x324500b50cc14702367833051db619e0cc140630588700e650330114760140c914754033051c0600c7451ce501e0cc15b51833051c060cc16200b600331d14b57832451c060033051d750cc1470176
  | 6, 0, 1 => 0x5033051cb60140cc1d154140cc14760e42451c06003305018554330500b60033056cb50140cc14b550330500b678330701165033051d7630114700e600914700e578330500b601e0cc011541e0cc1406
  | 6, 0, 2 => 0x3147013578331d147678330588060150c91c0501e0cc74553051c02ce600c1c044e5783305018600d0cc147500c1402ce50033002d150032411c050cc14701860cc14701a60cc1476cb600c1476ce5
  | 6, 0, 3 => 0x5033051cf63550cc1476503305887678330114063540cc14760c9147013601e0c9140501c0cc14059432451c060032455805
  | 7, 0, 0 => 0x33051db50140cc14755033051c067833051c060cc0451c060032451c0501e0cc14050cc1621c0600331d14750cc14700b600c14700e5003307011500330500b55433051c06
  | 8, 0, 0 => 0x33051c05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 40
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf0fcbfc7ffe5fe803c0f21fe0684fff00021007e5ec3c3f2ff19956d0d
  | 0, 1 => 0xf0a82a4007ffef7ffedfbe01ff8200f03403e67ffef403fff6001e97b0
  | 0, 2 => 0x54958007e5ec3ffc0fa5ff56d4fff0002780024083fc3f0dffffffff
  | 0, 3 => 0x34007ffe5feb33edf3bfe0684733549790007e0b403ff04a0006805
  | 0, 4 => 0x3fffffe5e1ffff803000017e7ffff7fff2fe5fff97ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf0cc33c7fff9ff157c4f0800639ffffce3007fe71803d7f4ff99956504
  | 0, 1 => 0xf0cc3000018e7fffffcf0955ff8000f33cc3fff79c13fffff08abe3fff
  | 0, 2 => 0x10c7df8661803fffcf09ffde704000003d800061eea83b0f7ffde77c
  | 0, 3 => 0xf33cc27fe719e377ecf09fffff873354d7d800061eeabff30e0063987
  | 0, 4 => 0x3fffff09ffffffc0310c41fe779df3ff38c01e19867b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 29 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 29 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 38 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 38 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 38 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 38 then wireAt i else 0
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
  | 4 => 17
  | 5 => 177
  | 6 => 277
  | 7 => 21
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd11118aacd5d02d9cb62cb83c717f510a00c504a9caeb5038c01810a795864535632112e51421416498db0803b8e0a6d3abb6a3233d8bc591e9c9b6210826ba907d900be
  | 5, 0 => 0x61039b115ec720115beb59115a72ec245a1e036e543b2fd6537809a65199294750b5d1dd504f65d94f4154564c770c3149841e5748a8bb0443d04e1441f01fea3e9284a33dd2ef213d13bd3a3c67e7d83c1b00003b4bf6b53ad960f236ce09ea352f02d73484645d336e46d23326c0b230e42c6430c9f8bf2db755dd2daac6872abfbdee2a8d84812943c11327b801ee26dedf0925923813257d2161245cbb2f24496dc823d3c0c5236d2b7b22b25769219d163e219395b81df4f7a21c8e5c5f1ad007d719ede9c91894eab8184385ec1829524717bf4ef5156d984514c9dcd71480df2511927a6110d7a64f10c484c710b9577c0f6cb0860d66e9800c8ccfdc
  | 5, 1 => 0xb9d67dadb934b12ab8d2fa4db62fe858b4249f94af5dab68af589515ae68abd8a9fff9b7a91dcf99a84e93f1a7d40c2ba75ee79ba65d0e3ea5e2e6eba50fe053a4f0f8aaa3b0f620a1f6dceca1aa6abca0fc36c2a0a622379d2df7a29bb1d3f89ae2d86499ad48b497e340d89742a06b97286cc69562724195483e9c9547ac3a92290c649204d6fa9134e3a78e531a0b8e2b739e8d0471658c29244f8be8409f8b84e32f8b22672d89993957885206a284bd50d784536ba981ca48a18129a834811d18de8102e5397fee61917c7a420d7a62361e7a33802070b27d536d6cc1456d469b236c8705a16a62794768fbc4b0683c2f2e6821fb8964a1b12e641f6200
  | 5, 2 => 0xfc6186b5fbc0e648fba6b2a3f903eb6ef8634b01f797d415f59fbd91f49ff948f3fe40e9f1e137b4efc52616edcc8d0aed7c2d9ceab1ea9ee79e3ee7e6cba475e68899e7e59b5ebbe5812b16e2d5886fe2238fcfe085f5a2dffbf47bdf6f059cdd71da0ddcb2448bda6a67bfd895775dd8525380d818a8f8d5bc8bf9d4d85529d4199aaecffad924cfa1ef83cf5a38b7cc60d79dc60f3ea4c4d13395c4c57b36c3d381d6c32d2134c1598de7c0b8ed7ac0912a16c0806b02bf33c40cbd1ed061bc53e362
  | 6, 0 => 0x31d366d8301d59302e91394b2dc06de42d3aa8552c1af6ec2bb2598e2b4844bd2afc17e62aa13bac2a4b8e6b2932dee3284bd6bb26f831bc267978ee25dd97ca24cc98e7240a878022df36332182bb76216efda0216887d120430dda1fd54fb91e995d181bda94ab1bb2b71f1b3fc8261b3338d01a203ff1190dbd61185a3515183709d6180b7bd417fe875e162b4daa1617511115d352c815704800156d8568155351c3153da8bc14a6b234147a926a12cdb26312b9b5ca1212acb910aca41e1028c99f0ff292320d4f08d70ccf06a10cc71c2a09fa3b3c095d3c210728131f066ea6de044a20d5039f63a402524f200211824901e5f4470176ab7100513693
  | 6, 1 => 0x6edab9be6eb2bb816e78821b6e01e2966de3f2776ddf7d246d263ee76c5436476beba3996935e58e68ed19c968c866b266643a24656acb6b63f25c0d62457c0661f5ebf260769a71602887c15fd736de5f12804e5d0008a45bb4e5075acf0d6c5a4bce8c59d128af59a155e65996289b566a03545643ba9f56438df555bbd1f4551d18f75496adee535d14a6534ad11c5246f9235071cd614f577b814f3d47dc4dd5ab314d851db449a9e3904973cb5a47cf14f847bc2be1479e5ac5459eca23447179b1432ea8ea41d08224416dcc4a410799a840c6c3393ec99ed23e5066413d7cca673d22f5d73aa3c6ac39f23b44380162aa37b848e436a95e293660e9cf
  | 6, 2 => 0xa509c406a3bd1d10a2103d09a0dd3c669d7fd16a9adf2fac990c6155983974ae978194659661eed395f8d0d3941ee1eb92096e9e91f62c1390aa02728fd40b788f79c49e8f028b4c8dfb50e08cef5f288c5f2bff8bf2a1508be8409f8b0cbb428a68fb8789982971886248c087e8588e8544b8f784f7d11f84d010b8834775be8322b60d82112b2681b23dce811e803b80acfaac8092c7077fd3c42d7df95a5e7dc654b37cd87af27c89c1b17ad906717a847ae579ebcb4579d197a0797adfab792c266a783eeb3e77e734e47673fc5975a9ceb274e14ff774c71c52744373fa7409845b739c8f0d73259031731eda2872c2b7ec713278f0704b57ba6fbbb028
  | 6, 3 => 0xe55b1352e350cf1be0ba0062df4f67d6de1e2226dd1e0fa6dbfaeb30db0f5843da684f32d9d115ebd891550bd887ca38d70844bdd5a4ab50d58bec82d52a2ef1d3806238d3461684cf4fe8d5ce10691fcb1e7674ca21c25cc8be71d0c7af0354c5933e73c53e9485c5095a34c3cd90dec1fb3311c1ead472c16b656ac14286f8c079e10cc04e530abe98f3a0be4f6e8cbde63789bc5f6c20baf1d345ba154586b5e40242b437223bb3498c44b1d895cfb1ad07cdb1990b34b14e5d99b1452999b0f20223b0102358afbb20acac3a71beac2e5e41ac211ca7ab525bfcaa84bb06a93cb40fa912d827a8dcd677a82ef62ba6bd2373a6a2efcea5e2e6eba52812d9
  | 6, 4 => 0xfffe8025ff3c613efea998f5fe3581f2fbe5292afb295814fab4a6aefa943a71fa7716b0fa5cabccf5231009eff69d78edb8bde4ece08e9debaf4939ebabc705eac79de7e982f356e96d8581e9576554e6951d70
  | 7, 0 => 0xfab4a6aef150752eede69525bf98b147bef1a836ba2e0454a5e2e6eb9661eed3963660d182092a6e6e21827567d0cec255bbd1f444608fe23ed527902659db282352f7d61249c6e80ed4e76f0893e084003c1023
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x50808000031440c004098a4040000040105000000308280085038810000001c20600000000010001407101000c5008808000000c2020000002101000004088080000210408000018220600404c92020000000001800060388080042804408000000610300000648808000602880800000000000031081205001924210100108314808008418a4060000000002000a064900d40c1214c1000821924020000000005
  | 1 => 0x308100000204408000101c4040000806202001820310100085314810000001420600414c1202001824290200100214810000910a40800424c5202000000508280081038808000918a40400000000060010a2090200101314808000000420a003040a2020000001082000810188080009182404000000e104001a2031010000021040c0000000008000000a1020018a0510100000204414006280c40400000c1104
  | 2 => 0x3244080000004206000000610400000428810000003840800000822040000002102000004288200000304408000008220600000c5102
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x90c0c288061c08602042840608080
  | 5, 0 => 0x1670d973464598184cb972c54a132224911202478908387001a3058a
  | 5, 1 => 0x1e2459128051a64a91204328cca21654b0916885a12680f913c7458c
  | 5, 2 => 0x5a7d80b5e257255ab02145650c1f18a94a23044228165529e129d023
  | 5, 3 => 0x2e31413007d28918d99b5401023416284b30844c0f50519196488b31
  | 5, 4 => 0x5af08bb2a2c01e1278e93502cc2008accba4c45cb82ac4f996e78ea3
  | 5, 5 => 0x3d66f549f564c4ac2ac0cb12aad295
  | 6, 0 => 0x32ce1a0887a20f7c96018310a144010e14180fd0044af8c3018b4780
  | 6, 1 => 0x31002401e608bf8afe03f009003f870000001158003012018128128f
  | 6, 2 => 0x56961098c3c7c74a3e398884c7b08460f464b1a00f129078f4890c93
  | 6, 3 => 0x484c5b04a9460f7e2e1c457092a5843e11888fe11840f802b80612c6
  | 6, 4 => 0x7d1a1001f285bf49254187e0221131223c27e0213f1e623003060228
  | 6, 5 => 0x863e4243c500433090046189632430fc79848c12808c8078f1260c40
  | 6, 6 => 0x1e3e5448d2210430a211e44f980f7c54c147c3d82b94c0c1912fc246
  | 6, 7 => 0x48f928f3095fc080ac7c94b020117e7d280089420f891120f1e7caa5
  | 6, 8 => 0x451e9600f2b11f251e3d40c922643e2294040
  | 7, 0 => 0x25089420408107801e9421830947840810204
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_49 roots_49 4 s ws hint
  | 1 => checkCutEntry dom_23 roots_23 6 s ws hint
  | 2 => checkCutEntry dom_39 roots_39 7 s ws hint
  | 3 => checkCutEntry dom_51 roots_51 6 s ws hint
  | 4 => checkCutEntry dom_54 roots_54 6 s ws hint
  | 5 => checkCutEntry dom_50 roots_50 5 s ws hint
  | 6 => checkCutEntry dom_53 roots_53 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_50 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 48 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 58 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 58 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 14 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 0 = true)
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 9 := by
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

theorem low_55 : Lower dom_55 roots_55 goal_55 9 := S_55.noCircuit

namespace S_59
def pairsG : List (Nat × Nat) := [(1, 0), (32, 0), (3, 2), (18, 2), (34, 2), (9, 8), (40, 8), (11, 10), (42, 10), (11, 27), (17, 16), (18, 16), (17, 49), (18, 26), (18, 50), (19, 27), (19, 51), (25, 24), (25, 27), (25, 57), (32, 48), (33, 49), (34, 50), (35, 51), (40, 56), (41, 57), (42, 58), (43, 59)]
def r1sG : List Nat := [1, 32, 3, 18, 34, 9, 40, 11, 42, 11, 17, 18, 17, 18, 18, 19, 19, 25, 25, 25, 32, 33, 34, 35, 40, 41, 42, 43]
def r2sG : List Nat := [0, 0, 2, 2, 2, 8, 8, 10, 10, 27, 16, 16, 49, 26, 50, 27, 51, 24, 27, 57, 48, 49, 50, 51, 56, 57, 58, 59]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [47464405008384]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 26
  | 6 => 11
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xdc8d7143
  | 4, 0 => 0xa67563857de74ef32f9f52da2c032ee6
  | 5, 0 => 0xf65143a5f3410454f0e9bf22ef5a3071ef0b5d62c9f14586bb78fa15ba75676faf86099cadfc710691a63913801570617c8c19e3711f000367ff56d6629fc06a533c5b1549a5ccad47cf413544c40fa43956f5c431a80ded2e2ef2f71af15dc11912fc010fa0d84b
  | 6, 0 => 0xe4fac21bdf9b2bafd98da83bbbadd7b2a967b509a693b8829d544d897d43f9b46ecbae435bafac8c10478680
  | 7, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f03030f0ff0f0f0f00000000f0f0a0a0e0e0a0af0f00000c0c0000f000f000f000f00f0f0f0f0c0c0000f0f00000f000000a0a0a0a0a0a0a0a
  | 0, 1 => 0xf0f00000f0f000000003030303f000f0f0f000f0fc0c0c0c0c0c0c0cc0c0f0f0c0c0f0ff0f0f0f0f000f00f0f00000f0f0000c0c00000c0c0000
  | 0, 2 => 0xf0f0f0f0f0f0000000000005050505303000003030000f0f0f0f0c0c0c0c0000000000f000ff0f0f0f0a0a0a0a00000000f0f0f0f303030303030303
  | 0, 3 => 0xf0f0c0c0f0f0c0c
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8203
  | 4, 0, 0 => 0x50920430500430c074314834
  | 5, 0, 0 => 0xa18607a992c04d6461b1eb232468501883021924181546601ea620d80551928028d807c55234022a61820f53246072992d6014c91ac0a2324605
  | 5, 0, 1 => 0x28620c0b2324705335807a99236594c3581eaa32410548c108a99230554c3401ea6485805
  | 6, 0, 0 => 0x61b00f53246c03d80648d005050c91814d848d806048c91b168648d806028c96014091b0115019230416e648d806
  | 7, 0, 0 => 0x648d805
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffe17f7ff00152aaffead001e808f0e03e0ff1e95a00e0000aaf96a5
  | 0, 1 => 0xff003f700e1421ffe03f7cc1eb9cff1ebffffe03f200ffc08001e808
  | 0, 2 => 0xffffd5a000680800e1400ff1ebde001fc0dfff97f700ffead33e1463
  | 0, 3 => 0xccfff9c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x20dffff95000ffdf200ffdf200f0ea3e0ffdf200ffff200aad9200
  | 0, 1 => 0x1ff0020c63f0ea3ffcc5e39ccc5e3ffffff3e0ffffe00cc5e200
  | 0, 2 => 0xffffe000022dff33a1c00ffdf39c0000c1fffdd200006afff33a1c63
  | 0, 3 => 0xfffff9c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 25 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 25 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 25 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 25 then wireAt i else 0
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
  | 4 => 12
  | 5 => 48
  | 6 => 26
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xff90ae9eea10db5fd640efd0c7c8a45fa7822a5771b650c767ff56d664b2826161a278e23cc1b493287b3c2a0900520f
  | 5, 0 => 0xf9d48034f0dd32cce3c4be77e1adeda6de9de427ddc13115dd0d473dd330ca47c7074105c62be9b5b93be7d5b861033db550f9bea828d88ca576a76fa346e40da036da8e9a098d8f9070356f7c29bd06795292f67302874e6b7ed9ce686ed04f670f24d1670c46a45ffd09795b9f2cc45552ce98533f2f7a48dc0807413a1e743dbfdf083dbf5c3b3bbbf5103915742238c9eb162f4793972cc6bc0629ef70ac28a53d0b1c2b91e01b77253b14d5517c12a67e2d0f0260ba065d060b00c3a759
  | 6, 0 => 0xff8168a2ff13f26aebb17d13dd329d31cf7e460ebc640ccdbc5f363ebb341e12b5f0be629374a8b29113e54389a9dbc07d6da2187a230fa478f12a1a771306257407ca1a6cb2dc48638b81de4638bc0343cbfcf33d5622630f0260ba0d6ebd470bb58c4508a582c6
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x142040020040800608810000000000014200000184000062881000c510000000006000384080060880000021020001c2000000000800000008008410000098203083148021060901000c4101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x188630080210820
  | 5, 0 => 0x4c9915ace783d647140b6b1652a8a54a0a5398a4
  | 5, 1 => 0x81e0f7b8a452d6c61669
  | 6, 0 => 0x206818c632e06818d02c210294cb31a10
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_51 roots_51 6 s ws hint
  | 1 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 2 => checkCutEntry dom_58 roots_58 6 s ws hint
  | 3 => checkCutEntry dom_49 roots_49 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 26 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 26 → Z 5 i = true := (range_split z5_0 z5_16)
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_59 goal_59 := by
    have h0 : isConstB dom_59 goal_59 = false := by decide +kernel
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

end S_59

theorem low_59 : Lower dom_59 roots_59 goal_59 8 := S_59.noCircuit

theorem low_62 : Lower dom_62 roots_62 goal_62 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5050505050505050, 2, 6)] (by decide +kernel) (by decide +kernel) low_58

namespace S_63
def pairsG : List (Nat × Nat) := [(1, 0), (32, 0), (1, 5), (3, 2), (6, 2), (18, 2), (34, 2), (6, 4), (7, 5), (6, 14), (6, 38), (7, 15), (7, 39), (9, 8), (40, 8), (9, 13), (11, 10), (42, 10), (11, 15), (11, 27), (17, 16), (18, 16), (17, 21), (17, 49), (18, 26), (18, 50), (19, 27), (19, 51), (22, 20), (23, 21), (22, 30), (22, 54), (23, 31), (23, 55), (25, 24), (25, 27), (25, 29), (25, 57), (32, 36), (32, 48), (33, 37), (33, 49), (34, 38), (34, 50), (35, 39), (35, 51), (40, 44), (40, 56), (41, 45), (41, 57), (42, 46), (42, 58), (43, 47), (43, 59)]
def r1sG : List Nat := [1, 32, 1, 3, 6, 18, 34, 6, 7, 6, 6, 7, 7, 9, 40, 9, 11, 42, 11, 11, 17, 18, 17, 17, 18, 18, 19, 19, 22, 23, 22, 22, 23, 23, 25, 25, 25, 25, 32, 32, 33, 33, 34, 34, 35, 35, 40, 40, 41, 41, 42, 42, 43, 43]
def r2sG : List Nat := [0, 0, 5, 2, 2, 2, 2, 4, 5, 14, 38, 15, 39, 8, 8, 13, 10, 10, 15, 27, 16, 16, 21, 49, 26, 50, 27, 51, 20, 21, 30, 54, 31, 55, 24, 27, 29, 57, 36, 48, 37, 49, 38, 50, 39, 51, 44, 56, 45, 57, 46, 58, 47, 59]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [25387937562624]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 3
  | 4 => 39
  | 5 => 225
  | 6 => 837
  | 7 => 998
  | 8 => 257
  | 9 => 23
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xbf86b4a4af2a7cc527ee5286
  | 4, 0 => 0xfa64c868f9cc7851f9123f24d02b546ecda72be0bf65b82b9c435d07942d990a926c12008ca8fe5c86bc405e81a6dffd816f6b9b7b529441747bb9b57287d147708707576eb1ffcf67b917956775e92a65e4c3a86435156c62cf15465e8a6fd85730dc5f56a5312d53bee2ee41844c5141291288306ea5e02fb46cb32f615e8525a318f624e8dfc91fecad58162a74d90c1d0e550530555205251703
  | 5, 0 => 0x479c4c19463495d244c7e11944805eef4368f7144083bb743ece6ae23e29177b3d24d1333bfa3dcf3b4004a23b10ae9438cf5b8938b6d6a136891929337d1b66329e223930ba681d30ae0994306ea5e03068b46a2e3d91062c3a3e032aad70242a590e4a29e3e1e529ac6d832704558925b693f725a318f6244942ee23e9a1c723dfd66821c79fac1f5e67bb1ebb6a241e0f45a01bc9fd6e1b89af411ac4d32f1914497e1906410d18e6d14017e546d316ef01b71624710613f243b413901a540ff6197d0fb2eb120e21c5900d90e9e10d168d210cf95ade0c5713cf0b7b8b5e0a48c7ab08f7243105fe7a00042192cb037d53a002c4e346028cb15401815e86
  | 5, 1 => 0x943b8f659380d69e933954dc92bd2aa790cf2f6390b66d8c8e70df3e89d62ad5883b5c038764ca1186fb459585d8a1fd858faa71835e6d68834a1dae7ed20e517ddc674d7cdd58db7c8d59347b21ba3278d8874a78494f9377dc36df75e42dc87328bdff726ae73b7192f27670a10b626d0d7d2d6ba1b30b6a62a07b683ea1df67a2ba13659e276a651e9185651e3d0364efca4c64c32db7632245ab621952fd61e775cd6054a832601865fb5f35be4b5dbf94375cf099a05a9faf135a52b019596f4f0f585385d15843fb785702fc0f55891b48542bdb985336d5e3526ecafc5267d90351cc50fb4d901f924d05f03a4cb5a1894c4bb70d4a56fb3049a57939
  | 5, 2 => 0xd8a330f0d79e606dd751bb6ad51d0e26d4c13dd2d43d5712d39eaf52d1a36a19d101e3e3d074ef08d04e3a0fcf772faccf22da53ceec168ace12f36accb8fc89cc862e80cc434df7cac73939cab1f188c8944208c829af40c76c7d6bc6eec209c6d8c42ac662ba9dc63488dcc5bbf8e7c4ba1dc3c41d5cd8c4139b5cbe6776c1be2f3889ba98292eba842357b7895acbb743abe7b7392789b4f10888b4a0e1b6b436cf5bb3e3e3fcb2750616b137d228af26955eadd1ec3cad6218ebace5308bac74f235ab16a7d5a8d5ec87a803dbb4a800f973a6bc9d7da2cd66f4a179b0cb9ffc2c589f0fc9f99cc8294799bd4f9b993c6c2897e9de9b96091c4d95ea722d
  | 5, 3 => 0xffd949ddffc0d93bff22c145fe664e85fb06c567f96f7258f616b1e0f5e54a26f3a5d490f2a9dc3cf03b387deeeda3b4edc69953e946830ee8d71adee83bbaf5e749dd16e62b2b6be5d679bce535166be51c408fe438be75e38acd86e2fc6395e246a8afde0b2540dc1c7252dc05ff24dbcd70cddb9f767adb407bf2d8e01500d8bc13d4
  | 6, 0 => 0x139daefb13226f4412882da412870d631262edc71254efa31212da8d11b56056119e403c117532241052daa30ff91d660f9c72c90f4b7f560f3aec1d0ee45cd20e825f3e0e6c4d7f0e4b230e0e3ab4230e125a1c0e11f88e0dff31450d5b936d0d1efba40cf0b81f0cca6a680bd524a40bb8d2f00b9b427a0b949eca0b51c34e0b366d980a4d3fd809a29e0d094975ce08ce801a07cfacdf077a4967074c55dc073259ba070d3fff07033fe306b0eba3062a6ffb05ea83d905b16d1305a7dd0b055ca8c804ebb28c04a2a9c103633f1b03611cb602dcb0fb02a972fa023f79c1020682b8014dc10e014ae29b0147965d0113168000e27e570080fd60006244bc
  | 6, 1 => 0x27a136692659ecab264b2f2d259f0401253e0ff124ee352624e94d4a24b44d1024aa31312372b38c233d096d22d7495322c9ddee228374012204d48e21e580fe214f2f782149bce52136f642204bc6c11fa49a0f1f5aed031f44f5021e23eaf81dfc4fb01de82cca1ddf7c7b1dbeced01dbdd6c51d977d051d7b9c4b1d741ebe1d0710161aa4a61b1a8610df19c3a55a191e6df218cf039518c4190118b9e307187d35e11879fcc3180fe50317f5b9c017eb03f1179e0fc1174c390c17221abf170178f616f0680216ea2657168a94bb1669915c165c684c16261d13160f684f15d422ca15bc7c0e151c947c14feb48814bd96d31454be801402686a13c1b877
  | 6, 2 => 0x3d0c750e3cc8d18c3cbab92c3cb6c2103c969fc93bfdff4c3bbb587e3b814ab33afae56c3a5b34b73a26b4c83a112e383a056cc539fc798739e5c8903986481f3821159337e0f8f037dbc06937cd44e337b9694237979b7c3776c27436eb784c359d8b6735871839356b932d3533ae3835208f8f3462e0c63403fb2833b725433316cea8328aa66a3282c5fc323f9b6a3132726231136cea30efcb9430e6ab85306c83a430642a6d303c21c02fbceed82f9aacba2e81c5792e4bf3b12e1856432e0333d42d42f9ae2d33f12a2d299ff62c164d672ba3eb282b7b20ef2b6ddf872b1347772a9652ee2a59f01c28f848c128b3e1a928ae362d27c1a02a27ba764b
  | 6, 3 => 0x5248a9d35242a617522b3f0b521c67765203cf7e518a1b89516ec57150dd704c50a17daa502cf62a4fcafe5b4f8caf024f46cf964f21a59e4ee66b0e4ea440044dba42a64d76225e4d05f03a4cb7f1b74c73adc54bc10a6a4a6ab5ab49bcaae149ab395849a92538497327954972eb684931c4c848f980e648af37cd48a1894a486ebcc94842e63147f6c77347cc923c47c8429a47be95814765597b4735c36f46ecf6cd4682de41466f5408461f546144ff717144a14e2a4362a1ec4321c86142c79c23426a8277425852d5422ec186407720c2403720173f7628f53edbfd8e3ece6ae23eb62f803e1fbaa63dea1ec63d8f47e43d6089e83d5ad5b83d3360b4
  | 6, 4 => 0x5ffd698c5ff8d8935faacf4f5f9b177a5f932b0a5f77f5955f7629715f6eae205f44e9085ebb6bf45eab866d5e9f7df25e81ab015deba5f95de532d05da2abe05d84cd0e5d323f555cd140445c70e4e45c20e5e45bd41e125bb505eb5bb1e62c5b75a6865af326825a83f0a95a16325459e1d6fb598a443f5986e798597c1ae2595a62f25956b60159474440584d05f357ea3d4457e4aae957d4a680576a122a57639746575de4f15738c89656e140185693f44156918bf556846831562ba69c55c0a4855542fa175531dca2552641aa5522327354d932b654cdc4065495b54354761e8b5447734353f154d253ed5d7f53ca449d5353a9bd52f08b6d527e4c31
  | 6, 5 => 0x754b1683751d169f74ecfbd474baec3174b9379774804fdf747e53e1745170c374297a2b740f224873151f3672a8b88972333fec71e8b54971dba416716c2230715da6aa6fd0d8cb6fccdbe66fa4553c6f45db2e6f21a61a6f15c6126f0d190b6eff235d6db079396da2834b6d9723106d1cef6e6cddbbfe6cc7db5a6cb11a166c886e976c3639b66c34518f6c1f17816be933226bcc628d6a7addac698a25a6693d3306692050b968a1c5266817dfed678b71fa677d331c66bb0c3766a8ca4a659ff939656c212e6505bf4d64d3e87f64a5f41a64a3ac986463a59f63f2efec62ff266661eae90961505dcf611a421a61120e2d605a0803604fd37560224a9e
  | 6, 6 => 0x88d3447b88ce76bf88517ae78850a17c8814baf887f971ee86a6b4f7866f255786371c0b85ea534985af67a9859100a78520278984ca747884b64eda844fe7a0842bcc8883cdbe1983ccee0983b1cfaa832576de82cf27fa82027b8d81bd816981b5875d811b55f880d5a71480a20c57808545537f89280f7f37ad0c7edb9a9e7ec142bb7ea951d57cebf28c7cc86c177cabfdea7ca540a67c9ad5bc7bbafd567b81374e7b3e26377b3832d67b3424817aebd9d37ad1e41d7a5430417985d5f87962f6f27949ff51794264577902312f78a9345c779c04367718e95676f4141876df917676976145768b9f62768344cf766688e0760834ab7606ed62754b75e2
  | 6, 7 => 0x9d3ac1919d272a6c9d12b8e49d00d1169cffd6189cf72aa59cea41f39c68e97c9c34e03c9c0cf0cc9bcab7f79b9687a7996d302b996b756198b4d58098a5b2f097a4ee9797593531972cadd696f8d0a995668df794c75a8794ba19ce948613609443405f9415b32993fb6449937e462892d3498b92aba32c91e785b691bbaa6d91a1ed8b91948cec918ae434917f83fe91440b27913544a9911b0a1e90a84fce905c8d918ff4b5ca8f1704dd8ed7d6108da596898d9930818d9104d48d8d39128d4badfc8cb98f468c7d2e998c6d866f8c1f3b4e8beb0afe8bc3f0c88b6679ff8b3765c68ad3ead68a41272189ffacea89f9c54689e9cd7f8938c81c891e1227
  | 6, 8 => 0xb2399623b10e8820b0dbd843b0d39738b0c51bb2b0acc844b06e9943b008077faec02b60ae9f6478ae3b7be8ade314c7adb7cd23ad645590ad30e6a7ad1cc8b3ad0db73bacf70ca6ac95be9cac3dbc98ac146625abf65e57abefe411abb5ec17ab24e3aaaaebc596aa21ae79a9720baca96e8c2ca96b6c6da8d49670a7607c0aa74c44d9a6d0c4e3a68cb97ca65e707fa638adb0a62176c5a57bc8cfa55bca5da5120aa0a4a14780a46e32a0a3ed4405a387a021a330f454a32fc45ba27ec634a25cb3c2a24e0f01a193025fa183cadea1722faea1341d73a1305b9a9f6f8e069f43a1ca9f315d839d97f6379d954f729d92bdec9d88a3b59d8569fe9d75dfa5
  | 6, 9 => 0xc3493d2bc2f98adfc2f72293c2d67573c2747272c24c7bf2c2336e0dc1bf3d61c1a4ab1cc1755c8dc123d328c0ede7dcbf952a57bf774553bf56220bbf49543ebee50fd6be8b53ebbe4446ccbdf23c03bde6f891bde1bc39bdd81e3ebcbdc977bc3bd769bbc0a893bb65d231bb5c098cbb2a32beba97423fb9a9edfbb972fd60b94bddf4b91d8855b900b0e5b8fcfe65b8b6d760b889fe8ab8729aa7b86bfc65b8370590b812b626b7de9085b78c3a0cb76537cbb73dd4dcb71f7ea6b70d1ceeb6ebe63fb671b2b5b6680c8ab5d3b682b5d2ef8fb5d1662eb5cee40bb544f83bb5071fe8b4f10888b48a7b3eb470ce87b441f038b434601db3fb98bdb389f185
  | 6, 10 => 0xd7b3c0bdd7296a78d6ea3babd68ccabcd6721264d60998b1d56936b0d45e0334d4020088d3eafd51d2f4b9d4d2096de1d1898930d16b55ebd1156571d0cf4fd1d0bc9dfad04442f7d03a4fa0cfce50f4cfcdc564cf7c3f00cf76e5facf1bb415ce8462bcce767597cdfd02b4cdc1d16ccd5ec4aacd5b0785cd0a2ee1ccdcda13ccd400b0cc2d29c2cc1eac81cb6380c0ca932efaca81f258ca50882cca4b65bdca14e128c95181c8c9477c08c9212081c91e7a09c87c01dbc8550fc7c8357b33c7ac5a78c78a0d2ec6c3bc99c6a03533c61d2f5ec568e903c4ff0bb2c4dad1b2c4b29c91c4347c15c41d9437c4175bbdc3f233d3c3b2c710c397435cc37339ad
  | 6, 11 => 0xe7e1dca5e7c6ce44e772a3ede743c31ee730549de68a060ee6535bd2e605f0a8e5f41d1ae5d679bce5a7b50de586c01ee57212afe52e1085e5218b8fe4d70adae4aad511e456ce5ce419d618e3d22f46e38f7e51e3790b23e359dbf3e3128279e300e1dce2ffdcdae1e12679e1b4ea8ae0e5e326e0a17c0ee080fce4dfa0a119df751fe9df5b73ccdf59bb12df5026a6df299cfedeecd41aded6095fdd600e01dd518de6dd132aa1dcdd0aa7dcd9c022dcd28e14dca1e775db949da5db8b5d89dadc2823da0819e9d9f98073d9f8b49ed98814aad95ca3f9d947aa44d944e63fd92490a7d8cc9d2ad891a8ecd86e231cd8415a78d81ae453d80d27f8d8008c70
  | 6, 12 => 0xfe078429fdfde2c1fd453b76fd0f1693fce36e6efc539f13fbb96527fb7a99e9faab36e8fa1fc336f864bb27f827a456f824ba7cf7d7c64cf7d3716df7cc4088f78d594ef6c44b46f660afb3f597e275f5520bf3f548701df49ed759f458798bf454d821f42c7cf3f417f6c0f3eb99b1f3e905c4f3d29296f375dd12f33e68b0f33d9c6cf2bdff22f293fd18f221ca1bf21714b8f1ea13ecf1d08217f1a10b2bf0dbaee6f0bef888f0b98f0df0a4553df08c4742f05579d0f03ab68eefaec6f4ef8535e1eddb3e1bed35bfe1ed30c9aded2150faecfd0a8fecb3ad1beca8226aeb9d43aaeb401a4eea2d35cfe9624b92e8f062e8e86c62f3e85f6c6de851c4d2
  | 6, 13 => 0xfff0f620ffb60784ff748886ff38e029feecafd8
  | 7, 0 => 0x1227f09d11fe7cb511500d4611387630112ec5f510ae49b3108dfb001082e40b0fe9259f0eeac9300ecdcedf0eb75bb10e982c810e86cb510e7e84800e592e150e5684bd0e50d3070e3c2cda0e3349570e04134f0dffae9a0df46e470d8893c70d1f77070c3ee54d0bcd61570bb309740ae4e73e0a32a2b60a2b24a8099cb74d097f4255086df8bb085cf2a90801277907692435068363c805e066a505c6c8a2056705590537052c0535e85f0532d23705079cff04e90f2c04a25e940499e5ec049569ec0474d6a10462e135043d33b90408fbf9039059ac023eff67023de7c802288c390212a70a02095d0901c0e860015f401001189218009978f50097b65e
  | 7, 1 => 0x21770d2e2176a61620f592732059c65c202f59a9201006e31fde30151fc587ca1fbd0aa31f6acd811ed7b3701ecd9e481eb42da01eb1f0a11eae7dd01e4d154f1e4898df1e3de7a11e0943ad1dfc4fb01dbff0491daf8ff81d9ebe2f1c6686f61bf7df9b1be0e6681ba9074c1b65aa371b401b731b01564c1aed178219c2e9c4196c97d4194a9f68190b4e8818f5ed8f18086f5217e672f8171a623e1714a0de16c7550716c4ecbb169100ad1629dc571601e6a615ebf2fa15d9e6301579190915735cea15653d6814def03914bc04d6149a4ea1144ddb3d143162c81425a52613fda56313fd8af9138bc72e136e4b151357233a1346fd9c133bd65512dc1a02
  | 7, 2 => 0x331c20d332e8861632b96ca032b24be6328aa66a3276ea7c3271398d326f6bb3320f04dc31ef3c3131b7afd6311656bb30c0ac51309ddfbe307ef2762fd77b4b2fcef3112f68874c2f472c512f1e9b132f0a94012ee627102ee14f7b2e1f778a2dd5e4112dafee422d91509a2d7eac952d120dde2c8c119c2c20cee52c002f4b2b43cfbc2b1126e02ae3339f2ab2d9142a62b28429ec033029260b352908249e28ff35c2284d6721284b40b32830cf202813a62e27bed2c027b11bd22791efa1273375932718a76926f7b5b526723f67262d00e725b376bf24ec15a824c03f50249ccc6f242f2f08241eb84723efb98523a2e5872217b21a219f00412179757a
  | 7, 3 => 0x447f23434474626d43e5307043bdd24743635c404331705b4312d49642eec98d42dbfa7e42bb8ad942b50acd423d3c4e423b2f89422876e541dcf2c141c6f0a4419ab8da40e617e1407e9ace400d5dbe3ffbe7613ff162513f0009053eadf8b13e124b0c3d290aef3cc1254f3c4bf7ad3bb498143b4eb4bf3b12b3d33b00c11a3a9e17353a4b34ee39d0bb8639965848396fe223393591f53921e01d38d197fd38b3a147388804843830cd0838168c5937cf64fc3717522936d9930836d2ef5836c90eb036be0bec36b24fbe365ffa153570fd183560f3d8354c0f9d34ee4cf734b1b4a734a5df6934824e4b3430a10433d8322e33b3dc6c3334948a332feeab
  | 7, 4 => 0x55a0b5dc559af96255763e1a55734a17555e5e365539a68b54ba88d25478803b542a9fec53dc75bd53b36f7452f74cd952e515da5271f78f5250dfd1524e172751fae55a51d54e5151ccfdab514d599d5142489f50f4e59f50dee38250806d944f968dac4f7f24054f09552f4ee851ed4eabf50f4e7b59fb4dc1c48f4dbdc7b54d3df5344cfb74c74cc0f5cc4cba213e4cb3c44e4c7546d04c37cf7b4bd65d2f4b9c124d4b7d67564aee95694aac3dc34a993d91496019244904d46948fd1f5e48ebab6c48d8910148d5cd9348ae4b264887d5014819470e46da15bd46c6e887463b145d46367f274624ced945f94b6d45f3d85945c4616d45b2e18d44cd0392
  | 7, 5 => 0x63e8c977635f6621634d1c89631a10f7630b957162f7b9d062cc084362b51302624b2c8962387e786229c8da61d9161e61d739d561c7627361a59074616dfee360f8d64660d8af5e60808b51606e41205f2aa0ae5f0f6f2c5ef22cfa5e6399fe5dfe58955dd010335daf1a0e5dadbc415dac45105d6f4c635d2418025d0f65485d09429c5cce6a715c915dd25c876ec45c4051925c335d235c31f5785bd6d2185bc6de3d5bb1e62c5b791fcb5b4fc2595b1a6abd5ad8fd485aca5d735ab8a9c8598a443f593e24fa58c0af4e58a549a9589549a658814a3c5867f0845852a2d8580aba2258039e4a57ce496857a2441c57a0789d573f27d25626438a5617090f
  | 7, 6 => 0x75116e9d74fafb6f74b13bf6749472c57480d247747f65287425bf30739d8e0773944620736cfd0073351801730ae2ca72ab5f4f729002b07242890871c12ecf719c9bca71853a9771707d107104af0870cc7a70704f3fd16f987e2f6f309df76edf7c9c6e7474d76e27620a6d9722a26d70ac7d6d181a4a6d043ea96cb4bf456ca5bfe46c9139b16c873f416c7982e66c6248b56b9ca6a46b824ec16b7aa4ea6b5844706b408f3a6ac5e7666a9e81306a6356dd6a49c5086a1a4e1c695d39e968e9a1a368badc8d689eda76686c2bf768155dca6793dcd0671180f4670425a966ac99756691d145661857ac65dc67c3656aca3b654f7ec66524191e651ec6c0
  | 7, 7 => 0x8520278984f7cd5e847028248421ed8983e86164832ceba5832a835983010e6782b6236a8280c95f82771924823b7f5981c2b8bf81acfd118167be34813346f98130b740810eabd9803070bd7fea41f47fcb0c4b7fbcb9d87fa181447f7cb5047ee70c467e5eb0787e2a12b67e26fc767e151cff7d945c937d5e75387d5e01fc7d1becb27d00d2c87cec75c67cc86c177c94b3e67c6007d37c3f68397bdfce387bc642077adbcb397a7fc5a97a5716df79f15f8f79ca157179abc87179919d0f786dfc59786a66567852c9267837235677e158ac77d7b99877cd7715779b2522777d31567759b2227736eea376bcfd9d76b8e72d762cc55d75ddbd1b75885984
  | 7, 8 => 0x92c9c28892ac8b1092646ea391e71ad891e35b0091989b06917016bd91625a6290d49336902baca9902705c58fe1fd268fa1f62d8ee289118e9288ef8e9106df8e7fa0178e62c1308e29d7d78e063df48dfeff248dd2791f8d9225708d2939978c9f710a8c9b55918c839dfd8c759d818c3afb688b8e24038b3ffa088b33bd8c8b24f0d08b012f288af653848ae291308a9882dd8a53a1b78a1f222289e9d6fb89ae061d898f820a8923835e8922c97f88cc1d948820bba4881fc35987eb04ca87e29fff87a85dfc8778f3be8766ecea87618c5c8746a1cb8737715887126ea08700b65a86de27e086b3f71486b039ef85ae6d3f859c49c985983e958574e552
  | 7, 9 => 0xa4c7cedea4b7b929a4a14780a3e784eaa3b38f2ea35426d4a2e90f99a2e78caba26b8c33a214873fa1d5b1d3a1c1955da18ed7a9a1827db4a0b1fca3a0650873a0079d689fe4afa69f67cab99f4d72d69f2bf38e9f0e8e4d9edc811a9e99c5e79e014e379daa7bcd9d4c0c269d168f169c957b739c7ed9809c6d66999bd8d4009b8431b19b0f88e99aeb76b19a850e289a5416a09a43ff869a3b7aaf9a1dcd2a995fc09199016ebb98f1491d98ce462898c509b298a20661988665839865c5e99836ef269832dbef981d3ae398127808980954bf97d23c1e97748a449735be709618a90595e66fb9950c3c8094602690935d4c5393539955934f2dc4931de90c
  | 7, 10 => 0xb6786ee8b66361b7b639c7a5b5df2d63b5a9d5c7b58df277b50f7633b4734b87b4267005b3c9c30bb328f816b2c9073db275bc78b20837f8b1329a30b128a3d7b09a7092b002b521afb5e2bbaf90c016af196d51af001399aede2913ae43e66cae16ce58ad875726ad74bff1ad642a73ad40cc1bad2a5befacf3d7ebace04adbacbd047fac766231ac40f81cac2a5629abe05ce5ab6e4e8caac8eb89aac7789daa19eb2ca9ff9349a99cd265a9744f92a947f467a90ac505a8dbab8fa8a72972a880a6bba87ecf47a8037771a7e70519a77db8c7a76657b8a76199bca7352dc1a716169ba715e3d9a7049295a67c76c5a6768364a5ae4bd4a543a8c3a4cfed9d
  | 7, 11 => 0xc8d10e7ac8c6f443c895517ac8705616c8378845c8357b33c77fa827c756aa88c75463afc71e4066c69ee660c68d83fac678f19dc5b9a5c0c5913fd9c4f074e4c4cd8722c45b15b3c41f12c6c2b5a56dc1b11d10c172c3d7c0de16d9c058724dc03dbb26bfcde3fdbf66a834bf3fb643beab9042be9b9205be7be37ebe3ae4efbe30d286bddb1889bd1ab141bd1a911bbcc7e982bc878051bc2dfb18bc1ca523bbecc5edbbb9ddd8bb627d44bb330658bade97aebab5d615ba4894cfba2c99ccba16269eb9f6f76eb9b2340cb9af9df4b8fa157bb8dee00bb8b4c543b889fe8ab85f7b3db7aef41ab7aae3cab7542c07b720c8dcb711d461b6efceefb6c0a23c
  | 7, 12 => 0xd670e276d63c3d72d61beed1d5fe0fffd5a576d8d54ace1dd520732bd4f0f799d4e3be7bd466f399d44d6103d3eac63ed3df3b05d3ca8f6fd3bd86edd397e719d3833099d341540fd3208338d2b65212d22a902cd2117dbdd20f1571d1e91d2cd1d4b423d19e99b9d16be117d09a1aebd06fa9abd04ae095cfbac397cf6ae6fbcf0d3626cedefb63ce9d8bd5ce7e9b12ce6e14e9ce52237ece470eaece317d5ace2cf911cdc4830bcd7fbe86cd0f316cccfdcb2eccec4eedccbf29a0cca69450cc6eac28cc0a1f19cb931e84cb69ce5ecb5be57acb3ae2cbcb349801cb0a92c0ca12f88dc9f8ee7ac9f3d846c9a305dfc95db0b5c95b1a9dc90b667ac8d506f2
  | 7, 13 => 0xe62b425de61c5f1fe5bab4fce549cb3ae46a9c34e39ff5fae385f4c2e32d7cebe31997e4e2cbffe1e2af01e1e2a3a791e2385df5e232b543e231ba45e2036897e1f35799e1dd0466e16004fee116d294e09b68ede08348c9e081fa10e02f5916dff6760ddfe12f1bdfaf1f15de9849e3de914563de8ede08de4f952adde97157dd29ad5edcfc86ebdcc2d6ebdca68ff3dc9c0f52dc97cb96dc8e32f7dc797160dc1a28d1dbd8a66bdbb84a9eda8e8008da58f74bda3d7edcd9c23099d913719fd8ed43cdd84578c6d825c4b2d8145a6bd7e03b88d7bbce97d7aaa508d7903dd2d77f99d2d734aee5d71eb54fd71bb645d6faedf2d6e8c97fd6e71251d67fc5b4
  | 7, 14 => 0xf535e655f52540dbf5020498f4d2a7daf45bea4bf4375beef3dbc5eff3a28d70f390d9c5f380b427f33afafaf32c91a0f2ae8a2af261a728f240315af2318ac2f1fe0360f1de31ecf1da7bf0f1c34242f1af66a1f165d328f1232c5af122774df10e9bacefa703a7ef901e62ef8cabc4ef47935cef04ec8eeedcafc2ee903b48ee803053ee381535ee28865dedf34286edc45974ed8acc80ed663ec5ed592d92ed560e5eecb3ad1bec96075bec8479b5ec72c60aec3903c7eba52384eb63c747eb222eefea87a4cce9cd159ce9200cc7e88e6a2ee87f3dede7bf1e1fe784250ce77a27f7e77177a8e75621b1e71a4996e6e489dbe6d3c175e6ca31f8e6ac2b82
  | 7, 15 => 0xff3f4c87feca0541fe90b031fe48f19efe42fa38fe24198cfcb023d3fc6baf6cfc28594efc078ccbfc02cecffb88fb78fb50f6a5fb2e4632fab53688fa2b1dc8f9745501f9552142f94eea05f94ab239f9208f7cf90d6246f8e9349bf855aad0f82aba96f7d411bdf76b7a50f7568747f724e67df6b5bc52f66671a5f65743f7f606d993f5e595ebf59ef3f3f58a6bb6f55331b6f5373f08
  | 8, 0 => 0x34bd92e333dbc03533ac49493263f9b831c32ec32fdad6522f474c872f32ef852ea7d59d2ea681922c9d909e2c8995d12a7d9d1526c74c0626c5dee7268e2ccc25e407c624f1d90e248902c7220a9a9b21f40ce01ebffca51e794b881d42c60e1d0c61251cc1ea541c60c7db1c4cec3a1c1a73291ae554351acafc52179ba56817237154159b56a615128202147ef837141f8fdd140ddc3213b478a2128177ed11ea7c1010dfc44d0eccb7400de1f81f0d60e47c0d31a8270cda57470cd4669f0b1f7fa90af1fed60a5133e10a4a180909d69a71083ad77908012779075d3abb0716f6f907010291052b8f99025a06d3022dc36b01dd076b00f26ece002f4827
  | 8, 1 => 0x7db0481d7c3a520576abcfae73e927a173a4843a71e3fb2171631f676f0e63416d7b8cdc6d7980176c3cda7b6afb3f0267f04f866722ad0064ede01564d6e24c636f1d9661fc5c7a617b8c5a608a602b5faaa4325f938c875f037e3e5e26d6a45bfe6fce5be34c2458bcfd235619d07f55da7180552e066a53fb90b35390ad1952fd234e51726d4d4f5d08d54d5602a84bba97004accdf4249e52408497c382f4716cec646e757da467e6c0144aae8624488eff643a8d42142de074341e4c45341403734401d40c73fd89f2f3f6fb3563eca17bc3d3ccd433bd5fbc93bcc4b8e3a2919be38f6b3ae380b1a5e37fc88ca376a4f6936fa74a836aa157735736564
  | 8, 2 => 0xb141b29ab1107f00adf473f8adb8d1c0ad8c8e58ac719787ab9563c4ab2fae5aaaea7c7eaabb0592aa9c248fa99d0106a9536d8da8fc3611a8aceb64a89dbdb6a89cc5c6a831e22ca7e56db2a79e5861a77db8c7a558841ea3bd12ada3ac4ce7a2753f31a1f737bba1232981a0c6aa12a08ce91fa039bc459facb8849deb9d439bce994c9b8d905f99ca9ecb97e41072967edfc894ea21509244de839242763790dec3a290c13cd38faa1b9f8f0950aa8ed4acb68cac4f718c9dbddd8c83f89b8c27a7848c0b847c89d6b79188a3b6dc8862689087052ecb86ac8c48866463d68646d6de84fccbd183490ab082fc963682e094aa80b48ea88077f719807372d0
  | 8, 3 => 0xfdf4a2a0fd1304b1fc86a2c5fbadfa39fb32252bfb1f0ac0f84d81faf8350b36f2c5148df1dd36eef02ec572edfb11d3ec9f0221eb7c0bb4ea5d0618ea15debbe9196917e72b167be6f82e66e4386609e2182b15df0b1436de6748a4dd44ebefd79dcb49d6494dafd6363344d3e57a00d3bfef39d3bd1fd5cff609b7ce904c00ce276027cdef810bcddc3d11cd869532cd52d7cdc9d81675c9123a57c90dcec6c88a5cb4c7abb727c66c1ee5c629c73fc5825014c52d073fc52293c1c3753fb4c2d474bfc04a8d0ebd4946fdbb553d6fbab4727aba2b822db940c30cb7794bf6b67e4a96b5d6d36bb535655eb3c7f7b0b399a266b35ff266b35f0bd7b275c1e6
  | 8, 4 => 0xff8bb191
  | 9, 0 => 0xf92dd199f8c4e5c0ee12c54de5f2c308d43a869fc02871debc1d1430ba47a138b749d50ab4743d2ab1a2b464b03b1c5f8f8b65ae62a89ff75d017f515a785beb59e4d220448b58423ef2c9303e51fe3b358f846f242a74e0196926bf
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfffff0f0ccccc0c0ff00ff00ff00ff00fffffffffc30f030fffff0f0fcfcf0f0aaaaaaaaaaaaaaaaffffffffccccc0c0fffff0f0ff00f000f5f5f5f5f5f5f5f5
  | 0, 1 => 0x33333f3f00000f0f33333f3fffffffff00000000ff00ff00ff33ff335555555555555555fffffffff0f0f0f033333f3f33333f3fffffffff02020a0a
  | 0, 2 => 0xfffffafafefefafaff33f030fc30f030ff00ff0fff33ff3fff33ff33ff33ff3300000f0f03030f0feeeeeaeaeeeeeaeaccccc0c0ccccc0c0f0f0f0f0f0f0f0f0
  | 0, 3 => 0xcccccccccccccccc000000000f0f0f0fffffffffeeeeeaeaccccc8c8ccccc8c8f0f0f5f5f1f1f5f5fffffcfcff00fc00ffffffff30303030ffffffff22222a2a
  | 0, 4 => 0xffffffffccccc8c8ffffffffff00ff00ff00f000fc30f03000000a0a02020a0afcfcfcfcfcfcfcfcff33ff30ff30ff30fffffffffafafafafafafafafafafafa
  | 0, 5 => 0xdddddddd9999999900000a0a22222a2a3333333333333333cccccccccc00cc00cccccfcfcccccfcffffffafaeeeeeaeaffffffffccccccccfffff0f0fffff0f0
  | 0, 6 => 0x33333333ccccc3c3ccccc3c30000000000ff00fffffffafaccccc8c8ccccccccccccc0c0ccccccccccccccc0000000000a0a0a0affff0000ffff0000
  | 0, 7 => 0xfffff0f033333030fffff0f0ecece0e0ffffffff33333333f0f0f0f0f5f5f5f500000f0f00000f0f00000000fffffffffcfcf0f0fcfcf0f0fffffffffcfcfcfc
  | 0, 8 => 0xffff0000fcfc0000ffffffff888888881111111111111111ffffffff33333030ffffffffff00ff0fff00ff0fff03ff0ffffffcfcfcfcfcfc9999999999999999
  | 0, 9 => 0xff00f00505050505050505fffffcfcfffffcfc0000050511111515ff00ff0fff00ff0fffff0000cccc000000000000666666663333303033333030
  | 0, 10 => 0x5050505aaaaaaaa99999999ffffffff11111111f1f1f5f5f1f1f5f5fffff0f0ffccf0c08888888899999999fffffffffcfcf0f00000050501010505
  | 0, 11 => 0x303030303030303ffffffff99999999ff11ff11ff11ff11eeeeeeeeeeeeeeee3333333366666666fffffafafffffafa0000000003030303bbbbbbbb99999999
  | 0, 12 => 0xff33f030ff33f030ffffffffaaaaaaaa00000000777777770f0f0f0f0f0f0f0feeeeeeeeee00ee003333303030303030ff33ff30ff33ff30cccccccc99999999
  | 0, 13 => 0xffff0000ffffffffffffeeeeeeeef0f0f0f0e0e0e0e0ff00ff00ff22ff228888888888888888fcfcfcfca8a8a8a8f0f0f0f0f3f3f3f3ff00ff33ff00ff33
  | 0, 14 => 0xffffccccffffcccccccccccc88888888ffffffffffccffcccccccdcdcccccdcdffff0000ffff0303ffaaffaaff22ff22fffffffffffffafafffff0f0aaaaa0a0
  | 0, 15 => 0xff00ff00ff11ff11ff22ff22ff22ff220000ffff0000eeee3333323233333232ffffffff22222222bbbbbbbbbbbbbbbbffffffff55555555ffff0000ffff3333
  | 1, 0 => 0xff03ff03ff03ff03f0f0fffff0f0fcfc0000000055555555f0f0f0f0f1f1f1f1f3f3f3f3f3f3f3f3ffffffff00000f0fffffffffff33ff33ffff0000eeee0000
  | 1, 1 => 0xff00ff00ff03ff031111151511111515fffff0f0eeeee0e0ffffffffffffccccffff0000ffff2222fffff0f0fffff3f3fcfcfcfcfc00fc000000ffff0000cccc
  | 1, 2 => 0xffff0000fcfccccccccccccc88882222222222222222ff33ff33ff22ff22ccccccccccccc8c8ff00ff05ff00ff05ffffffffcccccfcf0000030300000303
  | 1, 3 => 0xfffffffffefefefeccccccccc8c8c8c8ff00ff11ff00ff11eeeeeeeeeaeaeaeaff00ff00ff00ff33ff00ff03ff00ff033333333333333030f1f1f1f1f1f1f1f1
  | 1, 4 => 0xffffffff00003333ff00ff00ff00ff0fffffffffff11ff11ffffaaaaffffaaaaf0f0f3f3f0f0f3f3ffff0000ffff111100000c0c00000c0caaaaaaaa22222222
  | 1, 5 => 0xf0f00000c0cfefefefefe00fe00fffffffffffff0f000000000111111111111111115151515ff00ff0cff00ff0c0000000000cc00ccfffffffffffffff0
  | 1, 6 => 0xaaaaaaaa88888888ff33ff33ff30ff30fffffffffffffcfccccccccccccccfcf3333333377777777ff01ff01ff01ff01ffffffffff22ff220f0f0f0f0e0e0e0e
  | 1, 7 => 0xee00ee0000000022222222cc00cc0ccc00cc0cfcfcfcfcf8f8f8f83333333330303030ffff0000fefe000000000000333330303333333322222222
  | 1, 8 => 0xeeeee0e0eeeee0e0ffffffffffffaaaaffffffff44444444bbbbbbbbbabababaffffffffff00ff33aaaaaaaabbbbbbbb0000333300003333ffffffffbbbbbbbb
  | 1, 9 => 0xfefefefefefefefeffffccccffffc0c00101010101010101ffff0000ffff0033f0f0fcfcf0f0fcfcffffffffffaaffaaccccccccdddddddd0000000044444444
  | 1, 10 => 0xffff3333ffff33330000050500000505ffffffffffff0000ffffccccffff8888fffffffffffafffacccccccccc88cc88ffffeeeeffffeeee4444444444444444
  | 1, 11 => 0x550055aaaaafafaaaaafaf0000000000003333fffffefefffffefeffffffffffffeeee0000000000005555ffffffffff88ff885555555544444444
  | 1, 12 => 0xfffffffffffcfffcffffffffffeeffeeffffccccaaaa88880000000000000f0faa22aa22aa22aa220000111100001111fffffffffff0fff0ccccccccc0c0c0c0
  | 1, 13 => 0xccccccccccc0ccc0000000000033003300000000000f000faaaabbbbaaaabbbbffff1111ffff1111ffff0000ffff5555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x80706305040330201003
  | 4, 0, 0 => 0xd17040c41904060341807061040d17041440d04160340d04150340d040c0340d0c031340201100b40d04140340d14031340a01121140110030f40d06000e40d040c0b40a0103094
  | 4, 0, 1 => 0x2621041f40d04250340d07062441806100e40a01110b40201230340d040c2040d0422034210a011140d04142040a01121f40111031e41d02011040a011c0340d07061b40a1a11034
  | 4, 0, 2 => 0xd04140b42908040642908061342602280040201101240d0100114270110034
  | 5, 0, 0 => 0x262811031e5261d0228105260a281c035290d170613528011f031e5260a28320350d2806113150d3006102f50d0706230b50d06100e2e50201101f035260d28002d50a2801110350a281f2c0b5260a282b0350d2a0407065
  | 5, 0, 1 => 0x290d040c0350d04060b375261d02301050d0414032d50d0610360350d28001f3550d34040603526210a28115290d04140350d280c230350d012311035210a28011f5260a28121f50d2806003350d1704062d50d06100b0e5
  | 5, 0, 2 => 0xd2807060050d0406202d50d280600095000d040c034260d001f3b5290d3e060350a3d06033b50d063c1f3b5290d0620135260a28110b5260228230350a28011f0b506001f3b3a5000d041403426022839035380d06030e5
  | 5, 0, 3 => 0xd0714100350a3f3006035430a1f033b526272810035260d30104050d28001f2c50d0610030e5290d2a040653d040603375290d0442035290d4203135263821281f50d410706035300610403a50a283f0603526281f0b1e5
  | 5, 0, 4 => 0xd300610495260a28034850a011f110350a28032d3550d47141003526273010035290d04061250d0600113b50d070c10035380d2a07065264630104550d0406033750a4428060350d0603133750d0110030950d173404065
  | 5, 0, 5 => 0x260d28001150d0623030e50d0110121150d4a0c100b5260a4d110350d2801001f50d0715100350d0706104c50d28063c1150d470c100350d2814001f50d4b001f3b5210d04061f5280600113a5000201100340d4a14100b5
  | 5, 0, 6 => 0xd300610525260210033b5260a2b033b50d170406375265102280350d0407060b5210a3d2806526022810125260a303c1f5290d04065050d30063c1150a281f034f53d2806031e5260a032d3b50d04061f4e502281003355
  | 5, 0, 7 => 0xd0406201150d2a07062350d1510030e5281423033a5465530061050d040c033750d0414100350d2806541150d1423033b50d0706001f50a3d28060b50d2806002b5260230101250d06392b0350a1f033b355260d5323035
  | 5, 0, 8 => 0x2628032d1e50d01101c0350d28062d3150a1f2c033b50d1a10110350d0706035950d0706031350d3006105850a2801032d5262730201050d2a06100e5020d28060050d040c100350d040620375260a281f5750d300610565
  | 5, 0, 9 => 0x260a531f0350d04060b2d50a2811033552651281103526210a282d502011011035290d04060b50d3006105b5290d060b1350d0110121f5290d04064e5022801100350a5a011f0350d2814002d5260a2803095000a0111034
  | 5, 0, 10 => 0x380d28140350a011f033b5430a281f0355e0d3006105380d07060b5260a28121150d305d10405290d04062450d0110110b5260a280b2d5290d06132454630105c3553d0d2806005281f031e355262147101f5262810030f5
  | 5, 0, 11 => 0xd286123035260228100b5380d280c0350d061f3b3150d3006106050d0706035f50d0406030e50d1704070650d04141f0350d4a1420105293d0406035290d0706005260a11033b5210a281f355263010030f50d074b10035
  | 5, 0, 12 => 0xd3e061f0350d0406032d50d284b001f50d06032d1350d04060362526210a1f3b50d2814230b50d06201f1350a281f0b3550d280600375000d07060040d040c1f0350d2806004850d4a0c201050d0706102e5261f033b1e5
  | 5, 0, 13 => 0xd286723035660d28142350d28063c2d50d4a0c036452806002d3a50d2a04061f52630105c655210a281f2c5260a1f0b3b50d4a14036450d06002d3b54630105c635290d06003b5281f2c031e50d4d0600115260230100b5
  | 5, 0, 14 => 0xd06002b3b5
  | 6, 0, 0 => 0x290d306c100360d3006105c40638210d28061f60d30105c6b356260d53101f036002602281003528061012113a6260d301003096660d28066a1f60d280639110b6305d101f033a63d3006691003638290d06033b62806100b2d3a6260a281f110363068101f033a6
  | 6, 0, 1 => 0x30142310033a6260a4d281f036061011033b3a6000a281f03355660d284b101f60d070610032d60d7306101f0360d06102b0b3b63d0d307210036710d7006101f606101f4e6f3a60d280623110b6290d040620036290d066d036f66e0d0706100360d4a066d1f036
  | 6, 0, 2 => 0x260a30101f57677061011033a600290d1704065000d281423035270d2806100363006102d4e3a60d06105c766f6260d28101211675260a281f0360d300610740360d14101f033b6660d4d0610116264630105c1f60d14100b2d6f6260d28100b2d6260a301033036
  | 6, 0, 3 => 0x7b0d3006107a6790d3014102d60026023010035660d06102d3b6290d4a06104e630061012113a666553006101f6260d101f4e6f60d286110034860d01101f033b6660d28061f5f6430d28101f036290d2a30061060d78061f036460d305d106b456660d300610486
  | 6, 0, 4 => 0xa82061f033b60d2830063c1f6810d30101f0b60d30032d643564b101f033b3a60d300623110b6660d8006102d6290d307f10036660d307e102d60d470610032d6290d0610037d6290d2806101263d0d3014100b6260d1011033b60d300620107c6380d28061f0b6
  | 6, 0, 5 => 0x260d301012116290d2806001f60d4a06100b2d6793006102d856260d771011036290d300684036260d30102d4e60d148310036f60a3d283006036660d304b101f60d2a0706101f61d0d2806101160d300c1f036460d4a0603643762814101f033a6460d300610456
  | 6, 0, 6 => 0xd3006102d3160d30611003486290d06100b8860d2806001f2d6430d30101f0360d3087101f0b6290d307e10036210d3006103360d3006100348600260a1f033b526101f036f1e6290d0406100b6270d3006100360d280610330b6290d068610036660d280639116
  | 6, 0, 7 => 0x1d0d300610116813d0d10036f60d301400102d68c0d0706100360d800610032d6263010032d1e60d8b061003376290d8a0610036290d300610126660d06102b3b60d28101f0b356660d2806231160d3089101f0b63d0d06100b6f60d305d105c6b60a0d280603486
  | 6, 0, 8 => 0xa281f2c0350d300610330b6290d80066d03606101f0b3b3a60d30066d033762630101f036560a0d284b1f0360d30105c636b600290d04062050d308f101f0360d2806101f8e6290d070623036290d8d061003626210a101f6f6660d14102d6f60d0406231f036
  | 6, 0, 9 => 0x660d80061f6460d06102b033b6660d300623116290d0610030e6290d1410036f60d061011039060d4a14101f036290d04065c0360d30101f4e356290d780c10036293d4a061003626210a30102d60d30140b2d6460a0d4d06110360d7806100b37638290d0406036
  | 6, 0, 10 => 0xd2806100b0960d34300620106260d101f0b3b6260a101f0b6f6290d060b646f6290d7806201060d4a061f0b6460d300c100b3760d28062303376000d070623035290d3014201060a0d06032d3b60d280623034860d30066d1f8560d1420101f6f6910d280610036
  | 6, 0, 11 => 0x2806102b033a6290d0406110360a0d30063c1f66e0d30061096630101f031e356290d0c10036f60d4a0c101f036660d3087101f630141003953a6660d3094101f6210d3006109360d280706100b60d3006101f8e6290d2806035960d06100b6f3760d2892101f036
  | 6, 0, 12 => 0x290d0623033b651020d28060360d280610039960d80061f03646290d040603376290d300c20106020d280610126260a30100b2d6000d0610030e50d284b231f0360d06101c033b60d2806231f8560d300620981f60d060b2d646f6290d0610039763d0d300600106
  | 6, 0, 13 => 0xd0623032d3b6290d0610031360d28101f2c0b60d3006100b0960d2a070610036260d28102b036210a30101f3560d281410034860d0610121f3b63d0d30060b646020d0610033b60a0d062b033b6380d30141003626210a281f036910d3006100360d4b1011033b6
  | 6, 0, 14 => 0x290d4a066d03666793006102d6000d0406033753006102b033a60d309b101f036660d30142d646380d2807060360d073006100b60d289a101f0363d780610033760d3094101f0363014100b2d3a60d3092101f0360d28063c1f8560d280110110362806101c033a6
  | 6, 0, 15 => 0x3d300c1003376000a28011f035260d2810320360d0610032d8860d300610039960d305d101f0b6280610121f3a60d06109c1f6f60d3068101f0b6660d700610116380d300c10036290d7306100360d0620101f886020d3006101260d0407061f0360d040610032d6
  | 6, 1, 0 => 0x660d2806109363d0610036f376290d3014036460d30101f2c4e600260a28110350d300c69100369f0d3006109e60d300600103760d309d101f036660d28061009675264630100363006107a953a60d141f03646f6260d28101c036280623032d3a60d280c1003376
  | 6, 1, 1 => 0xd06232b033b60d309a101f0360d06102b03a163006101c033a6810d301003a06260a2830032d60d30062010746260d30102b036260a5a281f036290d78060364606100b2d6f3a60d30141003486301410036b3a630148310033a60a30101f0b356810d301003956
  | 6, 1, 2 => 0xd2806a31f0360d2861101f036660da206101f6297b300610036260d2810121f638290d28060b6307e101f033a60d3006101f5760d301423100b60d3010631f0b60d1410032d3b6380d0730060360d0610110b3b60d78061003376660d062d646f63d30062010376
  | 6, 1, 3 => 0x290d300c03646290d284b100360d3014101f8560a0d28061f5760d3006101f406a50d30101f03626022810110360d0706105c0360d700610110360026281f031e50d770610110b6260d30107a956260a28a41f0366e0d2806107660d30060b64376260d2823032d6
  | 6, 1, 4 => 0xd284b10032d6660d300610936281410032d3a60d2806102d8560d28a6101f036810d30100b2d6280610110b3a6660d300610096260d30101c036260d100b2d6f630101f2c031e6300610121f3a6210d30063c1f600264630105c5290d04061f0b6290d2a0706106
  | 6, 1, 5 => 0x66a73006101f60d2801101f0b60d2868101f036210a30101f2c60da206101f036260d3010121f6290d8006201060026210a281f529553006100362602283010036270d300620106210d3014101f60d2814101f0b6290d2806035f61d0d2806101f60d4b101f0b3b6
  | 6, 1, 6 => 0xa3d0610036f60d063c101f6f6290d040623036290d304b1003600290d28060052602301011036260d2810110b60d061f03648860d07061003376660d305d101f614101f036f3a6a8260a281f0360d285d101f0360d3061101f036660d3068101f6000d2a0706105
  | 6, 1, 7 => 0xd28231f033560d4d070610036000d2806002d50d3014101f4e63d0d307e10036260a281f033b60d283014230360d30a6101f036061f0b646f3a6300610110b3a6290d410406036290d308f100360d306c1003376300600102d3a6301420101f3a63d0d0610033b6
  | 6, 1, 8 => 0xd7806101f0b6260a28771f0363d30060364376290d4a141003600260a281f0b5660d301423106290d1704061060a0d2806030960d30063c102d60d30101f0ba960d284b102b036293d3006100b61d0d3006101f6660d0610113b60d2806032d1e60d304b10032d6
  | 6, 1, 9 => 0x260d3010110b60d4a1410032d60d470610033760d305d101f036660d28063c1f60d30061076ac6260d3000102d60d283f0610036660d3014107660a30101f2c0b630060b2d643a66e0d30066d7660d3006101fab6660d77061011666822806101f60daa101f033b6
  | 6, 1, 10 => 0x260a301f033b6290d4a0c100360d2806001f116660d2814101f6ad0d2806001f6660d4b101f3b60d300c101f0b60d1420102d6f60d4a06100b376510d280611036210a0d28062d60d30100b2d3563006106b453a6290d4a060b64606231f033b3a6260d1f0b646f6
  | 6, 1, 11 => 0x810d101f036f60d0610033b3760d061003483b6b10d3010032d6660d3094102d60d280610030f63d0d1410036f60d5a7006101f60d304b102b036260d300b2d646660d30061fb06000d4a14100350d061011033b60d06101f03af60d30ae20101f60d2867101f036
  | 6, 1, 12 => 0xd2806102b0b6380d2806032d6b50d0706100360d800610033760d280706230360d280610b40360d28063c1f0360d3f300610036260d30106b456290d061f03136290d80060364666823006101f6430d101f033b6260d231f033b66e0d300610b360d30b2101f036
  | 6, 1, 13 => 0x30141f03643a60d30b610032d60d8a0610033760d300c23100360d87101f036f60d04061f032d60d06101f3b8560d4a0620102d6000d4a0c100350a0d28060b2d66e0d04061f0360d0706101f0b6210d4706101f60d4d2806001f60d30063c1f5760d70a406101f6
  | 6, 1, 14 => 0xd300610030f6290d0620108860d309410032d6290d0407060360d280610030e60d30061f03b060d8006101f856290d309b100360d3000101f3560d309220101f60d3067101f0360d300610b7ac628061003483a6290d308710036440d2806100360a0d280612116
  | 6, 1, 15 => 0xd780c1003376210d8006101f63d4a0610033760a8228061f036260a281f032d60d3006102b0b60d28061003b96284b101f033a60d2810032d356660d301410b860d073006230360d300610b4036210d3006101c60d061f035f3b60a0d0611033b63d0d0620106f6
  | 6, 2, 0 => 0xd06101f6f5760d061f033b1e6440d3006100360d14032d646f60d30141003b76000d06001f3b5020d2806100b64d061011033a60d305d100b2d6380d07061f036290dba06201060d280c101f0360d301f0b64356290d2806230b6260d2810034860d01101f11036
  | 6, 2, 1 => 0x660d2806bc1f60d301483100b60d063911033b60a0d28141f0360d2806032dbb60610032d3b3a60a0d4b1f033b60d30102c0b2d60d300610030e60d7806101f0360d7806201037628061f035f3a6000d040706035300620101c3a60d2806230b2d630061003483a6
  | 6, 2, 2 => 0xd300c20103760d101fbd033b60d30061003b960d300c1003b76304b101f033a62630101f0b1e60d062311033b6002806001f3a50d30141003b860d286110032d6260d4d1011036660d2806102b6307e10032d3a60d3006102d5760d0c10036f376660d301410956
  | 6, 2, 3 => 0xa3d280603528063911033a6020d3006100b6260d10032d3b6260a10032d6f6000d28063c1f50d4a06032d6460d0620106f376660d066d1f6f6260d281f035f6260228101f036260d3020101c6910d0610033b60d3014102d856260d301003486210a0d061f3b6
  | 6, 2, 4 => 0xd300c1003be628062311033a600260d28001f50d040610033760d28101f034f6210d3014102d6660d30066d2d60d2814100b2d6660d2806101c600290d04060b50d30061076456813d0d30100b66e0d0610766f6000d300610405290da2061003626382130101f6
  | 6, 2, 5 => 0xd06100388376660d3006102b6380d061f033b60d3000101f2c60d4b231f033b60d2806102b0360d06101103c163d0d0603646f60d30141003a06290d8b06100360d2a2806101f6c00d300610b860d307210032d60d30101f03bf6290d06036488606102b033b3a6
  | 6, 2, 6 => 0x660d307f101f60d06102b110360d2801231f036660d06101f7d6260230101f0360d14101f0b6f60d066d1f036f60d300610c2be60a0d061f0b3b6260d283911036260a2830110361410032d6f3a60d06102d6f8560d306110032d6290d1704061f60d280610037c6
  | 6, 2, 7 => 0xd2a280706106660d3014106b6660d3014831060d061033033b60d3014102d4e60d301f2c0b6460d5a070610036260d102b033b6660d3006841f6290d7806100b6260d282311036c30d30101f036301420102d3a60d3006105c656660d2806232d6290d3014100b6
  | 6, 2, 8 => 0xd305d20101f60d2a3006101f60d306820101f60d300610c42d630062311033a6790d3014101f62628301f031e6290d305d10036660d3006101c60d780603643760d3006106bac60d3006107ab86290d30681003629a7300610036210d06102d6f60d5d101f036f6
  | 6, 2, 9 => 0xd300c03643763d0d2806100b60a0d28062b0360d300610b7456290d06104e6f60d305d10032d60d4a06101f4e6c53006101f856290d300c100b60d07a406100367b300610033760d284b10110360d300610037c60d101f033b3560d280610118560d3006102b036
  | 6, 2, 10 => 0xd3006841f036210dba06101f60d06102d4e6f60d0603646f37626210a28301f60a3010032d3560d06231f0b3b63087101f033a66e0d3006109e6550d3006106b60d307f101f03675260d28230360d142310036f60620102d6f3a60d06101f037d6290d061003af6
  | 6, 2, 11 => 0xa0d28061c0366e290d0406036290d0706100b6810d10032d6f6290d0406201f6660d80066d1f60d0686101f036c60d7006101f60d30b220101f60d301063032d60d2a0730061060d286710032d6660d8d06101f6660d2814102d60d302010631f6260d302311036
  | 6, 2, 12 => 0x290d281410036660d14101f6f6290d4b10033b62806231f0b3a60d280611031e63d0d3006104e6290d0406032d61d020d28061060d06101f0b8860d304b10110360d301400101f6000d2806001156e0d3006766460d061f646f856260d20102d6f60d30061011856
  | 6, 2, 13 => 0x290d06031353014032d643a60d2806232b0360d070610033b60d30062d64856260a28301f0b60d5a0610c71f60d061003093b60d34280610036290d0406031360d300c10036b6290d300603b06293d7806100360d8a06101f0360d280610118e66e0d800610766
  | 6, 2, 14 => 0x260d28231f0b6210a0d28061160d0777061003626463010032d60d2806100b376000d0706100b53d3006100b3760d2806100b486000d0406201f50d2806981f0360d30141f0b6460d306710032d60d0706231f0360d8d06101f0360a0d2806121f60d4b10032d3b6
  | 6, 2, 15 => 0x28061003093a60d300610c9c860d305d1f0364638290d0706036813d3010033760d30681f036460d3006203c1f6380d04061f0360da40610c71f6000d0406032d5290d280c100363d300610031e6293d300c100360d280110032d60d80066d1f036290d4706100b6
  | 6, 3, 0 => 0xd780620101f6020d2806390360d101f2c033b6460d30141003606032d646f3a60d34300610036290d7806100360d284b101f0b6660d06231f3b60d300610118e60d06101f030e6290d1704060361d020d3006106293d0610036f6ca260a281f0360d780c101f036
  | 6, 3, 1 => 0xd06cb1f033b60d3006100b486260d2810030960d30061040456000d0110110350d28061f0359626380a281f03600260a28032d50d30631f036460d3006104e376290d06100b3b60d4a0c10033760d4b102b033b6210a3d3006106380d2806110360d4d0610110b6
  | 6, 3, 2 => 0x30061003093a60d3020102d3560d06100b2d3b60d070610030e60d06391f033b60d06101f03976260a285c1f0360d5a01101f036668206101f3b60d28061f0b5f60a0d2814032d60d0c101f036f6380d28060337600380d07060350a0d2806110b6020d280623036
  | 6, 3, 3 => 0x660d30141f64666c53006101f60d280610740360d28061f0b1e6260dcc101f0360d304b101f0b63014101f0b3a64630101f033567b0d3014100360d280407060360d04061f033760d061012113b60d300c20101f60d4a062010376260d032d646f60d2806001f3b6
  | 6, 3, 4 => 0x290d2a28061060d281011033560a3d3006100b6660d2806104863d28061003376
  | 7, 0, 0 => 0x210d773006101f70da430065c1f647000d06101f038860d30063c101f0370d287706101f0b7ad0d280610032d7290d28061003377290d3006105c6b700290d0706100360dce3006101f037293d300610033770d3006101f6b8570a0d06101f0b6f7260da43010032d70d3006101f03cd7260d28301011037
  | 7, 0, 1 => 0x6101f0b6f3a60a0d3006100b2d7290d4d2806100370d3006105c032d70d280610032d487660d3006101fd07260d3010032d9576e0d3006105c6b7660d28a406101f7002806231f033a6660d703006101f7380d300610032d7660d3006cf101f70d7806101f033770d287006101f037290d30066910037
  | 7, 0, 2 => 0x290d061f03646f7000d28061003486290d30061011037210a0d28061f0370d4d280610032d70d30101f030b357660d5a3006101f70d300c101f03377000d30141f036460d300610c91f85700660d061f646f600660d3006101160d783006101f037000d3006109c1f600260a28301f036660d3006101fb37
  | 7, 0, 3 => 0xd30061f0345647ca260d30101f0b70dd1300620101f70d773006101f4e777300610032d3a70d280706101f037003006100b2d3a60d06101f036f37700260d28231f0360d3006101f0b3b7000d2806100337600000d070610035003d30061003376660d3006101fb87290dd130061003777300620101f3a7
  | 7, 0, 4 => 0x6e0d30061003377290d3006032d64700290d4a06100b60d300620101f3770d0623101f0b6f70d703006101f03700260d101f0b6f60dd1300610032d70d061f032d646f7260d30101fd20373006105c1f0b3a78c290d300620107a430061f03643a76e290d300603647ad0d300610032d700660d30062d646
  | 7, 0, 5 => 0x283006101f0b3a70d300683101f0b7260d773020101f76e0d3006101f767290d4d300610037000d284b101f036000d2806101f8560d300610032d487300610036b2d3a730068310032d3a76e290d8006100370d30142010032d7290d300623100b7380d4706101f037660d30065c1f647260a30101f032d7
  | 7, 0, 6 => 0x290d062010036f7260d30105c1f0b7260da4301f03647000d300610034866e0d3006101f8570d4d300610032d70d3006101f03b873006101f035f3a700290d0610033b6260d773010032d70d300623100b2d7660d2806101f3b700260d30100b2d63006101f7a033a7000d4d061011036d3260d3020101f7
  | 7, 0, 7 => 0x260d308310032d70a0d283006032d70a0d5a28061f0370d073006101f037660d287706101f73014101f032d3a70d3006101f2d857660d3006bc101f7b5290d280610037000d28061f035f60a0d3014101f0370d283006102b037000a0d2806110360d300610032dbb7000d300620101c6a43006105c1f3a7
  | 7, 0, 8 => 0xd2806001f5260d30101f035f7003014101f033a6d50d06101f033b7216e0d3006101f7260d30101f7a037000d307e10032d6660dd43006101f70d06105c1f033b700300600101f3a6260d2830101f0b70d062010032d6f7210d3006101f9e7290d2806101f0b7000d0610032d3b6260d3010036b2d7
  | 7, 0, 9 => 0xd2806cf231f037660d3006101f3b70d06107a032d6f7000a3d3006100360d283006101c03700460d3006105c6000d30063c101f6020d28061011037260da430105c1f7000d28061f031e6210d3006101f2d7c60d3006101f8570a0d28a4061f0370d2806101f0b2d7660d3006101f577000d304b101f036
  | 7, 0, 10 => 0x6e0d3006101fb77b5290d300610037290d3006101f4e72806105c1f033a7290d283006230379f290d30061003700260d3000101f67730061f03643a706101f032d6f3a70d300620101fd67ca260d28101f0370030061f0b643a63d0d30062010037000d2806391103600280610032d3a63006101f03453a7
  | 7, 0, 11 => 0x210a0d28061f6000d30101f0b3560d30101f2c030b7020d28300610037000d06102b033b6d73006101f033a738290d28061f037290d3006100bd07300620101f2d3a7000d280623110369f0d300620101f70dd130061f03647660d0623101f6f7c6210d3006101f70d06101f11033b7ad0d06101f033b7
  | 7, 0, 12 => 0xd3006101f0357775260d30101f0b7260d30101f03457290d4a0620101f7660d300683101f78c0d300610033776e0d3006101f0b70d3006101f2d4e70d28300623032d7660d06101f766f70d30061f03643770d5a2806231f0370dd43006101f0370d3006101f0bd878c290d3006036470d28300610121f7
  | 7, 0, 13 => 0xc50d3006101f0b70d4d06101f033b7260d28105c1f0376e660d300610767660d06101f6f857290d4a0610032d70d30101f036b357260d77301f03647020d30061011037260d101f032d6f700260d301f0b6460d3006100bd02d7660d300623102d76e290d4a0610037000d1410032d6f600260d2810032d6
  | 7, 0, 14 => 0xd300623110360d3014105c032d7660d3006102d8576e0da43006101f7003d0d301410036660d300610c91f700380d28061f0363006105c1f6b3a70a0d28061f033b7260dd730101f037260d3020101f2d7d9260d30101f037660d300610762d70d28a406231f037000d301420102d62806101f11033a7
  | 7, 0, 15 => 0xddc2806101f0370d3006201003377660d2806101f2d70d06101f76036f7db290d30061003700290d0620106f60d300610c203377000d4a0620101f60a0d2877061f037d50d301410032d7660d3006101fda70d3006101f0bc17000a0d28061f0b600810d30101f03621660d06101f6f76e660d2806101f7
  | 7, 1, 0 => 0x21660d3006102d7000d0620102d6f6000d280610330366e0d300610760370d06101f036f8570d3006101f03dd73d0d0610032d6f70d28301410032d775260d30231003738290d0610036f70d28300610110b70d3006101f85c87380d4a06101f037000d4a0610032d6260d28101f110374d2806101f033a7
  | 7, 1, 1 => 0x290d300620105c7290d780610033770d300620101f8570d3006105c6b457660d2806231f03700290d061003886c6660d2806101f70d0620105c1f6f70dd706101f03c170d300620101fcd7d13006101f033a73006101f11033a7000d3087101f036260d30105c1f6b7290d06105c036f700290d040610036
  | 7, 1, 2 => 0x3d0d30062010630061f032d643a70d3006101f03da70d2806231f033b70d773068101f037210d06101f036f76e0d2806101f0370d06101fde033b70d300610032d857260d4d28101f0370d300610c91f037660d3006101f9e70d06105c032d6f7000d28101f03356003d0d0610036f60a0d30061f033b7
  | 7, 1, 3 => 0x260dd130101f037290d300c1003377000d2806231f0b6290d5a280610037260d30101f110378c0d3006101f0b7d50d300620102d74d3006101f033a70ddc3006101f0370d06101fe0036f7260d30101f03df7290d783006100370d300620105c2d7300623101f0b3a775260d28101f0370d3014101f030b7
  | 7, 1, 4 => 0xd780610033760d2806101211037290d28070610037660d30061f76647290d0610036f377000d300610330360006101f033b3a60d4a06101f03377660d3006100b2d7210d300610032d73d0d3006105c037000d30101f2c0b60d470623101f0370d30101f032d357290d4a061f036470d287706231f037
  | 7, 1, 5 => 0xd280610c71f037290d30062010377290d28a40610037260d301f032d647660d3006102db87820d06101f033b7290d3006cf100370d2806105c11037290d773006100b7000d3006101f5760d300698101f037c60d2806101f0370d5a280610032d7000d3014032d6460d06cf101f036f70620101f036f3a7
  | 7, 1, 6 => 0xd3006231f033b7ca260a30101f037660d3006101fac76e0d3006101f6b7260d4d30101f0376e660d30066d1f70d3006101f03d87660d3006101fc1738290d4706100370d2806101f03c173d0d28300610037290d30061003d07d50d28061011037660d30061f64857260d3023101f0b70da43014101f037
  | 7, 1, 7 => 0xd2806102b1f037000d2806100309671210d3006101f700260d101f033b600260a101f036f600290d0603646f6660da43006102d7000d4a061f03646660d283006101170d28a40610032d7000d300c10033760d3006cf10032d70d3014101f0395730062010032d3a70d30061003b72d70d773006100b2d7
  | 7, 1, 8 => 0xd30061012110373006107a032d3a7000d06032d646f6290d0730061003700660d30066d1f6660d3006102d957ad0d280610110370d300683100b2d7290d30061003be70a0d28061f032d7290d4a062010037c50d3006101f037260d20101f036f7000d28070610036000d0610036f376290d5a300610037
  | 7, 1, 9 => 0xd3006101f0b5f70a0d301410032d70d30061f0364857260d302010032d7380d300610033770d065c1f03646f70d3006105c11037283006231f033a70d300610032db870d3006101f7a0b70d5a300610032d7290d30066d1f0370d3006101f0359726380a30101f03700260a3010032d6000d30062010376
  | 7, 1, 10 => 0x660d2806231f60d4d280610110370d3006691003377290d300610039578c0d2806101f0370d3014101f0b2d70d3006101f03ac70d3006105c033773006101f0bd03a7660d3014101f0376e0d30066d1f037006e0d300610766000d06101f6f856260a30105c1f037290d30065c036470d300610c71f037
  | 7, 1, 11 => 0xd2830061003377000d0730061003600301410032d3a60d2830061003487d50d3006032d647000d3006102d856290d2806231f037660d280610032d70d3006102b1f037260d30107a032d7000d28101f2c036000d300610030960d30065c032d647290d280610033b7e1260d3010032d7003d0d300603646
  | 7, 1, 12 => 0x290d06101f0b6f70d30061003a02d7ad260a30101f0370d280610032d3b76e290d300610b770d773014101f037020d2806101f0370d5a2806101c0370d3006105c1f857290d28770610037000d3014101f0b6ad0d3006101103700290d2806100b6260d2830231f03700210d06101f6f60d3006101f0b1e7
  | 7, 1, 13 => 0x38210d3006101f70d28770610032d700210d3006102d6000d305d101f036290d30060364377000d2806100b2d60d3006101f0b457000d3068101f036290d3006100bd87c0660d3006101f7660d30066a101f70a0d0610032d6f7550d3006101f0379f290d300620107660d3006101fc87260d30101f0bd07
  | 7, 1, 14 => 0xd4d300610110376e660d3006106b7d7300610032d3a7210d3006105c1f70d3068101f03c17660da430061f647000620101f6f3a6290d3006100b2d771660d2806101f70d7730061f0b6470d28304b101f037000d280610121160d06101f0b2d6f7660d773006102d76e290d3006100b70d283006101f857
  | 7, 1, 15 => 0xd061011033b60a0d28300611037006e0d300610b760d3020101f0335700290d3006104e6660d3006106b2d7660d300683102d70d5a2806105c1f70dd73006101f0b7000d06101f4e6f6000610032d6f3a6290d300610033b7000a30101f033560d300620101f5770d3006101f03e27d50d2806101f0b7
  | 7, 2, 0 => 0xd300610032d3b70d4a0623101f037020d3006101f037660d3006101f7a70d5a06101f033b70d5a3006101c0373d0d3006101f0b70038290d28060360da43006101f457c66e0d3006101f7000d3014231003600300620102d3a60d2830061f035f7790d3006101f2d775260a30101f03706105c1f036f3a7
  | 7, 2, 1 => 0xad210d3006101f700290d4a0620106ca260d3010032d7260dd73010032d7ad0d2806101f0b700260d20101f6f60d28a406105c1f7000d77061011036300620105c1f3a7000d3006102d4e6000d300603643760d2806102b033b7660d3006101f5f7ca260d3020101f76e290da43006107290d062310036f7
  | 7, 2, 2 => 0xda406101f033b7d50d3006101f4e70d3006101fc203738290d4a0610037710d2806101f037000d300610121160d062310032d6f700260d10032d6f681260d30101f037290d300683100373006105c032d3a7660d3014101f2d7380d3006101f0b700290d04061f0360d2806101f110b70d0683101f036f7
  | 7, 2, 3 => 0xd2814101f0360d5a3006105c1f728300610032d3a7000d4b101f033b65a2806101f033a775260d3010036b7000d30061f6485600260d3020102d6290d4a06105c037290d30061003dd7260d105c1f036f700810d3010032d60028061011033a60d3014101f03e3771660d3006101f70d2830061f031e7
  | 7, 2, 4 => 0x773006101f0b3a70d28300623110376e660d06101f6f7290d7806101f03766793006101f8570d2806101f03457000d2801101f036260d30105c032d700264630101f036290d3014101f0370d4d2806101f0b7260d3020105c1f700660d3014101f6660d3006105c767003006105c6b3a6290d300600101f7
  | 7, 2, 5 => 0x660d2806105c1f7290d280610032d70d3006101f110b7660d7730061f64700260d281011036ad0d3006101f0b7660d06101f2d6f73006101f03d03a7210a0d2830061f728a406101f033a76e290d2806100370d3006102b033b70d300600101f2d73006cf101f033a700660d2806102d6660d3006101f457
  | 7, 2, 6 => 0xd301410030b2d7660d06101f033b700061f03646f3a60030061011033a66e660d3006102d70ddc300620101f7660dd73006101f70d3006101f0b37700260d30105c6b6710d3006101f0378c290d3006100b7260d283010032d7260d5a28101f0370d2806101f03e47290d30061f0b647210d0620101f6f7
  | 7, 2, 7 => 0xad0d280610330370d4d3006101f0b7000d7806101f0360000260a281f035260d28a4101f037260d30cf101f037260d7730101f0b7210d300620102d70d3006105c760370d30061f0b2d647000d30101f03a9600293d3006100365a3006101f033a7660de53006101f7290d300c101f037290d4a061003377
  | 7, 2, 8 => 0x6e290d3006106b70a0d2830061f0b70d280610121f037ca260d301f036470d3006101f03457660d2806101f1170d3006101f6b4576e0d06101f036f7e6260d30101f037290d3006cf20107290d30061003d87000a30101f2c036003006032d643a60d06cf20101f6f7380d2830061f037260d30101f03d07
  | 7, 2, 9 => 0xd3006cf20102d79f210d3006101f7260d5a30101f0370d3006101f03e47000d3010032d3566e0d300620101f70da4301410032d700290d4a060364600260d1f03646f600260d301011036c6660d3006102d730065c1f03643a70d7706101f033b7000d3020101f3560d3020101f2c037000d06101f0b3b6
  | 7, 2, 10 => 0xde53006101f037290d5a30062010775260d3010032d70d301410032d9570d28300610330372806101f033b3a70d30105c1f033576e0d300610032d70d3006231003377290d0706101f0373006101f03953a7460d300610032d7000d300c101f036e7260d30101f037000d4a06100337675260d3020101f7
  | 7, 2, 11 => 0xd301410039560d300623101f8576e290d30066d037c60d300620101f70d5a300620102d7290d30061003c17006e0d3006106b6ad0d30061033037260d305c1f03647287706101f033a7002806101f0b3a6a8260d28101f037290d300610035970de83006101f857660d4d2806101f700260d30032d646
  | 7, 2, 12 => 0xd0706101f0363d3006101f03377260d28101f033b70d2806101f034870d3006107a0b2d78c290d280610037c60d300610032d7000d2806102b0360d300620101fc170d300610121f037290d30061003ac7660dd13006101f7290da4300620107660d3006101f1173d0d300610030b70d28d106101f037
  | 7, 2, 13 => 0xa0d28065c1f03700260d28101f0b6660d3006101f96726210a30101f0370da4300620102d70d300669101f037660d301410032d76e660d30061f6473006101f0b2d3a70d283006231f0b7380a0d28061f037000a0d2806032d67b0d300610032d70d305d101f034570d3006101f768570d2806101f03377
  | 7, 2, 14 => 0x660d06101f3b60623101f036f3a7000d2806101c036210d3006101f7673d0da43006100370d30063c101f857660d4d3006101f7003006101f4e3a6290d4a06101f0b70d78300610033776e660d8006101f700290d30066d0363006101f033b3a70d5a28061011037260d2877101f037660d30061f2d647
  | 7, 2, 15 => 0xd301f036435600290d280623036c0660d3006102d70d301420101f0373d0d30061003a07000d3006102b036210d3006101f857290d06101f033b7000d3006105c766660d0620101f6f7260d30101f0b2d7c6660d30061f6473d0d300610039570d28a40610110370d77301410032d7000d3014100b2d6
  | 7, 3, 0 => 0x20d28061003600793006101f8560d280730061003730062310032d3a78c0d300620101f70d06101f033ba176e0d30061f0364700260d30101f4e60a0d28061f110370d3006100b2d457660d0610032d6f70d2830061003097260d30101f033b70d3006101f03487300683101f033a70d30061003b7377
  | 7, 3, 1 => 0x260d23101f036f7d3260d30101f037380d2806231f0376e0d8006101f037000d280623032d60d300610030b3770d5a300610110378c0d300610032d7660d300620102d7000d3020101f2c60d305d105c1f03700290d06100b6f60d06101f032d3b7000d280610121f60de93006101f03775260d301f03647
  | 7, 3, 2 => 0xd3006100337be7d50d2806231f0370d2806101f03d67000d06100b2d6f60d5a300620101c7000d301410036b6000d30148310036290d773006201070d3006101f760b7290d3006105cb770d2806235c1f037000d30102c032d60dd73006100b2d70d307e101f032d7290d4a062310037000d3006107a956
  | 7, 3, 3 => 0xd2806101f03907290d300610c2037260d302310032d70d3006a3101f037c60d30061f03647460d3006105c1f7660d3006107a2d73d0d3006100b2d70a0d30061033037a70d3006101f03738290d3006100b70d3006101fea0370a0d4d28061f037000d3006101c036260d3083101f0370d30105c1f2c037
  | 7, 3, 4 => 0xd068310032d6f7260d30101f03eb70d30061f0364c170a0d3006101f577660d283006231f79f660d3006101f7b50d2806101f0370d77300620102d72806101f032d3a7002630101f031e6660d28061011037290d3006105c0b7260aa430101f0370d30105c631f037290da43006036470d2806101fde037
  | 7, 3, 5 => 0xd06101f7a036f7290d283006100b70d3006105c0b2d7ad0d2806231f0370d30141003e32d7000d300610121f60da43006032d6473d0d7730061003700020d300610036003d0d3006100b60d28061011033b7260d30101f03ec781260d3010032d700790d3006102d6210d3006cf101f70da430061003377
  | 7, 3, 6 => 0xd3006101fe00b7290da43006105c70da43006101f85700660d3014102d6c60d3006105c1f7000d281410032d60d28770610110370000290d0406035290d300610035f7000d280610110b600813d0d3010036d50d3006100b2d7290d3006107a0370d06101f035f6f7660d2806101f7670d06102b1f033b7
  | 7, 3, 7 => 0xd3006101fde0370d3006101f03907660de83006101f70d3006109c1f0370d2830061012117290d301410032d73006cf20101f3a7260d30101fed037660d2806101f8570d3006101f03d67210d5a3006101f70d283006100b2d70d14101f032d6f7820d2806101f037260d28101f032d70026210a30101f6
  | 7, 3, 8 => 0x8c0d30061f0364700290d301410036210da43006101f7000d14101f036f6710d300620101f70d284b101f033b700290d3006001060da43006105c2d7000a0d061f033b60d06101f036f1e7b50d3006101f0370d4d2806231f037660d061f03646f79f0d3006101f037660d30061011037290d3006100b377
  | 7, 3, 9 => 0xd300610032d1e7260d30cf20101f70d06101f03456f7660d3006032d6470d3023101f03357000d301f2c03646000d300600102d6000d301420101f638290d28300603700290d780610036660dd73006102d70d5a3006cf101f75a300620101f3a7db660d3006101f7300610030b2d3a70d30061011033b7
  | 7, 3, 10 => 0x3006101f03c13a7820d3006101f037660d06105c1f6f7260a7730101f037290d77300603647290d0610032d6f70d4a06101f032d700260a30101f0b600290d30060b646000d061f0b646f6290d30061003457000d300610110b66e290d0610036f76e0d4a06101f03700660d06102d6f6290d0620101f6f7
  | 7, 3, 11 => 0xd3006101f03657660d30063c101f7d50d3014101f0370de83006101f037290d0406101f0370d0620101f2d6f70d77300610033770da43006cf101f7a4300620101f3a76e290d300620107000d3006100b3760d3014105c1f037290d2806105c0370d300620101f457210a0d06101f6f70d2806101f03857
  | 7, 3, 12 => 0x660d3006105c2d70d2806105c032d70d304b101f033b7290d06101f03887003d0d2806100360d773006032d647260d5a3020101f7000d30060b2d646a4300610032d3a7260d3010030b2d7290dd73006100372830061011033a7290d300620102d7660d287006101f700290d300c100360d300610032d457
  | 7, 3, 13 => 0x260d30101f03c17210d3006101f5770d773006101f85700660d280610116000d3006106b456d50d30061f0b647db0d3006101f037300610032d953a7000d06231f033b6d50d280610032d70d300610036b3770d3006101f7a457210a0d3006102d7e1260d30101f0b73d0d06101f036f70d283014101f037
  | 7, 3, 14 => 0xd2806101f0b3b7660d283006102d7290d28061011037660d5a2806101f7260da43020101f7380d06101f036f7
  | 8, 0, 0 => 0xd28061011036660d773006101f03800660d3006101f0b700210d3006101f03700d50d300610032d700290d28300610037000d3006105c032d7290d3006101f03b7800003d0d30061003600d50d300620101f7000d300620105c1f700290d3006105c03700000d300620102d6000d3006101f03857000d06105c1f036f7003d0d300610032d7
  | 8, 0, 1 => 0xdd13006105c1f038000d3006101f03d0700660da43006101f7000d28a406101f037000d3006cf101f03700300620101f033a7000d773006101f0b70d3006101f030b2d800290d300610033770d283006105c1f03800000d3006105c6b6000d28300610032d7000d5a2806101f037000d3006101fe0037290d3006101f030b8d50d3006105c1f038
  | 8, 0, 2 => 0x660d2806101f037000d30065c1f0364700e1260d30101f0370d3006101f032d95800000d3006032d64600260d3020101f03700000d300610033760da43006101f032d8000d5a3006101f0370d283006101f110380000260a30101f0360000290d300603646ad0d283006101f03800000d061f03646f600000d30061011036290da43006101f038
  | 8, 0, 3 => 0x6101f036f3a6380a0d3006101f038000a0d300610032d7290d773006101f03800290d3006101f0b700660d773006101f7000d287706101f0370000210d3006101f6660d3006101f032d800000d2806101f0b6000a0d06101f036f76e660d3006101f038000d2806101f033b700d50d30061f0364700000d3006101f8560d4d283006101f038
  | 8, 0, 4 => 0x290d300623100370000290d4a0610036000d0623101f036f70000260d101f036f6003006105c1f033a700ca260d30101f03700000d3006101f4e60000300610032d3a6000d3006101f033b70000300620101f3a60d773006101f032d8290d3006101f036b8000d3006101f0b2d7c6660d3006101f0380a0d3006105c1f03800660d3006101f6b7
  | 8, 0, 5 => 0xd2806101f032d7006e660d3006101f700260d2830101f03700290d2806101f037d50d300623101f0380000660d2806101f60d300623105c1f03800260d30105c1f037380d300623101f038000d30062310032d70000260d3010032d600283006101f033a7000d300683101f0370000260d3020101f60d773006101f03c18ad0a0d3006101f038
  | 8, 0, 6 => 0x260d301f036460075260d30101f03700290d300610030b7006e0d3006101f03700460d3006101f0370d4d300623101f038000d3006cf20101f700000d30101f0335600290d30061003b7700c6660d3006101f7000030061f03643a6290d3006101f032d88c0d773006101f03800210d300620101f76e290d3006101f03800660d3006101f2d7
  | 8, 0, 7 => 0x300623101f033a700660d06101f036f7000d300610032d9578c290d3006101f0380d5a283006101f038000da4300610032d7000d2830061011037000da4300620101f7000d3006101f03c1700000a0d28061f03600290da430061003700c60d3006101f037000d5a300620101f7000d300610030b2d70d77300620101f0380d3006cf105c1f038
  | 8, 0, 8 => 0x660d283006101f03800000d3006100b2d6000d77300620101f70d300620101f032d800260d3023101f03700290d77300610037210a0d3006101f0380000290d3006100b6660d3006105c1f03800000d06101f0b6f600660d300610032d7290d300620101f03800000d30101f2c03600000d2806231f036008c0d3006101f03700660d300620101f7
  | 8, 0, 9 => 0xdd1773006101f038000d3014101f032d7000da43006105c1f7000d3006101f035f7000d3006101f7a037000d283006101f0b7000d300610036b2d7000d30068310032d700d50d3006101f0b70d283006101f033b80d773006105c1f038000d3006105c1f0b7000da430061f03647000d77300610032d700290d300610036b70000790d3006101f6
  | 8, 0, 10 => 0x6e290d3006100370000660d3006102d600290d300620101f700000d280610032d6000d3006101f034570d4d773006101f0380d3006cf23101f03800290d06101f036f700000d3014101f0360000290d2806100360000660d06101f6f6000d3006101f031e70a0da43006101f03800660d30061f0364700000d300600101f6003006101f030b3a7
  | 8, 0, 11 => 0x6e0d3006105c1f03800660d283006101f7000dd73006101f037290d3006105c1f038000d300620101f2d700d50d2806101f03700210a0d3006101f700660d3006105c1f738290d3006101f03800290d300610032d7000d2806105c1f037000d7730061f03647000d06101f032d6f700000d30061f0b64600a43006101f033a700260d30101f030b7
  | 8, 0, 12 => 0x3006101f0b3a6000d4d2806101f037290d3006101f033780a0d773006101f038000a0d3006101f0b7000d3006105c1f6b70d283006101f032d800380d3006101f037000d2806101f1103700ad0d2806101f037d50d3006101f032d80da4300623101f038290d283006101f0380d3006105c1f032d800260da430101f037003d0d3006101f037
  | 8, 0, 13 => 0x260d7730101f037000d300623101f0b7660d3006101f038580000260d30101f0b6000d30061f032d647000d3006101f03377660d3006101f76038003006101f036b3a7008c290d30061003700290d30061f03647000dd13006101f037000d3006101f1103700ad0d3006101f037660d300623101f0380000660d30061f64600773006101f033a7
  | 8, 0, 14 => 0x260d28101f036003006101f032d3a7000d283006231f037000d3006107a032d7d50d300620101f0380a0d3006101f032d800002806101f033a6000d30062010032d700290d3006201003721660d3006101f038000d0620101f036f700000d06101f033b600260d30101f036b7000a0d2830061f037000d4d3006101f0370d77300623101f038
  | 8, 0, 15 => 0xd0610032d6f6000d3006101f760370000290d300620106000dd7300610032d70021660d3006101f700000d0620101f6f60000290d0610036f60d3006105c1f0345800660d3006101f85700260d30101f032d700000d301410032d600660d3006101f767290d300623101f03800290d4a06101f037000d3006101f0bd0700660d300623101f7
  | 8, 1, 0 => 0x38290d300610037
  | 9, 0, 0 => 0xd3006105c1f037000d300610032d6000d300620101f600290d300610036000d06101f036f60d300620101f0370d3006101f032d7290d3006101f03700660d3006101f6000d2806101f0360d3006101f036b70d773006101f037000d3006101f0b6660d3006101f0370da43006101f0370d3006101f030b7
  | 9, 0, 1 => 0xd300623101f03700260d30101f036003006101f033a60a0d3006101f037000d30061f036460d283006101f037d50d3006101f037
  | 10, 0, 0 => 0xd3006101f036
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 68
  | 9 => 60
  | 10 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc807ec3fc03c000fe000ffff000009010800003ff201fb0ccccfcb376e437fffc3ff225ff20000f000000000cccc3f3225ff2
  | 0, 1 => 0xf003768037ffffc00dfe04fffff000009010bfc03c00dfe0053333034c891bcbfffc3f0025fd2fffff0037f813fffffc00dfe04f
  | 0, 2 => 0xccccfffff6fef40000000000000fffff0037f813ffc3fc00dfe007fffff0037f813f3333ffffdbfbd00000ffc807ec000003f0001f90
  | 0, 3 => 0xf0f00ffcbc7fe00003c0ffda02dffffffffffffff03003ff2d1fb833330fc0097f4bc3c3c000f0040ffff000009010bffffc00dfe04f
  | 0, 4 => 0xffff0ffcbd7febffffc000fe042000000000000033333c00dda00df0f00ffcbc7fe3fc03c000fe000fffffff37fff7f3333ffcddbf9d
  | 0, 5 => 0xf3f30cb03d652b3333c00dda00d0f0ff00343801fc3c00000f0040ffff0ffcbfffff3333ffffdbfbdffff0ffcbd7fe80003ffff01fb0
  | 0, 6 => 0xf0034280143c3c3ff20ffb700000fffc07ef733303ff2d1fb8f0f00ffc887fc3c3c03ff2f1ff00000f0337680340003ffff00020
  | 0, 7 => 0xf00340000000003ff201fb0fffff0034b811c00003f3201fb0ffff00003f813c0003ffffdbfbd00000ffc807ec3fffc3ff2f5ffa
  | 0, 8 => 0xffc800083fffc32c0f594a0303000001000bffffc00d24042fffff0003f813fffffc00dfe04ff0f00ffcbc7fe30f0c32c0d590a
  | 0, 9 => 0xfffc07ec0cccc003224062f0f0fffffc7fe0cccc000024042fffff0003f813c00003ff2000200000f34fc29ad40003c00d00000
  | 0, 10 => 0xc800083333032c0d1908ffff0000090108cccc3f0025fd20000fffc807ec3030032c0d1908ffff0ffc897fc8cccc000024042
  | 0, 11 => 0xf0ff00343801ffffc32c0f594aff03f0003f800bf3f3fffffbffd0f0ff34fc39adf3333ffffdbfbd0000f0034280173f3c32c0d590a
  | 0, 12 => 0xf003400003fffff2cdff94f0000f34fc29ad7ffffc0fffe06ffcfcf0003e81000000000000000ff00f0037f8003c3c032c0f1948
  | 0, 13 => 0xffff00003fff7ffffffffffffff00000fc0007e43fc03c00dfe005c0c00cb0346423c3c032c0f19480000ffc342fe57fc3fc000fe007
  | 0, 14 => 0xf0f0fffffc7fe3c3c032c0f1948fffffffcbfffebcfcc3ff2f5ffa0000ffffc28097ff33c00dfe005fffffffffffffc0003f2cd01900
  | 0, 15 => 0xff00f0003f8003fc33c00dfe005ffff00003fff7c3033c00d0a005fffff0034b811f3f3ff2cddf90fffff034c891bc80003ffff0a025
  | 1, 0 => 0xff0ff0037f801ffffc3f00f5fda0000034c801ac000003f0001f900f0fffc343fe5ffffc0000fe04ffffff0037f811c0003ffff00020
  | 1, 1 => 0xff00f0037f8014cccc0000240420000ffffc07ec3fffffffff5ffa0000ffffc280940003ffff0bfb5f0f000003c0103fffc0000f5fda
  | 1, 2 => 0xffff00003d7f6bc3c03ff2f19680c0cf003428017fc3fc00dfe007f0f00ffcbc7fe3fccfc000fe042ffff0ffcbffffc3c3c00000e007
  | 1, 3 => 0xffffffffffffffc3c03fc0f1fd8ff03f0003f800bf3f3ffcdfbfddff00f0003f8017fc3fc000fe0070f0ff0034100080c0c3f0005f92
  | 1, 4 => 0xffff00000b811ffc03c000fe00dfffff0003f810b3333ffffdb92d0f0f0fc003fe5c0003ffff00020f0f000003c01233333c00d0a005
  | 1, 5 => 0xffff00003d012bf3f3c000fa040ffffffffc97fc800000000000000303000c81008bffc3c000fe04800000ffc807ee3ffffffffffff2
  | 1, 6 => 0xcccc0cb0346423fc3fc000fe002fffffffffd7febc3c03ff2fbffd0f0ff34fc39adffc0fc000fe002fffff0037f811fffffc0fffe06f
  | 1, 7 => 0xfffc07ef40003c00d0a005f0f000003c0123c3c03fc0f1fd80f0f00000100080003ffff000200000f0034000003c3fc00d0e007
  | 1, 8 => 0xffffc07ec3ffffffffff96fffff034c891bcb3f3ff2cddf90ffffff0003f811f3333f2cddb90d0f0f000003801ffffff2cdff94f
  | 1, 9 => 0xfcfcfffffefff7c3c3ffff21ff0030300000100080003ffff00025f0f00fc03c7f63fffff2cdff94ff0f00ffcbc7fe000000d32006b0
  | 1, 10 => 0xf0fffffc3809ccccc000024042ffffffffc9018bc3c3fffff1968fffffff37fff7fc3c032c0f1948fcfcfffffefff4c0c00d32206f0
  | 1, 11 => 0x34c801ac3fffff2cdff94f00000000028017f3f3fffffbffdfffffffffffffc0000000000690fffffcb03fe528cccc0d32246f2
  | 1, 12 => 0xfffffffcbfffebffffffffffffff0f0fcb37c652000000000da00dcc0cf0037680140c0c000004002ffffffc03fff4bc3c03f0021fd0
  | 1, 13 => 0xf0f00fc03c7f400000000d000050000003fc000b73f3ff2cddf90f0303ffffc100880003ffff006b0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffaf3e307803fc03d450fea00ffffefff327e13ffffbffcc9f84ccccecb3326413fffebcf8c1e00ffffff3e327801dddd7f377ffff
  | 0, 1 => 0x50c1cf87fc000143073e1ffffff8a2a005003fc03d757feb873333134ccd9befffff3fac49f840f0fd0c3cf87fffffe28a801400
  | 0, 2 => 0xffffefff327e13fc3f975cc8b84ff00f5d5ffaffffc3fd75ffeb8700001000cd81eff3f3befcc9f04f0f02f3c30780155553f0449f84
  | 0, 3 => 0xf0f02f3c3c79e00000c053b607bffffefbf327c13c3c0bcf0c1e0055555fc1dffffffffffcf8f9e00ffffcaeb025613ffff2aac09504
  | 0, 4 => 0xffffaf3e307803fffffcf8ffe00ff00e5d5322e100000000000000f5f56ffd3e7ff3fc3fd75cfeb84ffffeffb327e137777bfccc9f84
  | 0, 5 => 0xf3f33e78f1f20c00010204081040f0fd0c3c3861fc3c0bcf0f1e00f0f02f3c3df9efffffbefcc9f04ffffaf3e3c79e3ffffffffc9f84
  | 0, 6 => 0x50c1c3861fc3c0bcf0c7e03000000c1c007fffffebcf8c1e00f0f02f3c307803c3c0bcf0f1e0000002010200002aaabffff80000
  | 0, 7 => 0xffffdaebc25613ffffbefcc9f04ffffdaebc3d61d55557f177ffff000000000d81ec0001d757febfff5f56ffd327e13ffffbffcf9ffc
  | 0, 8 => 0xaaaaefff200003fffeb8e8c1c0003031040c1820fffff6baf09584ffffff3e3ff9effc03d453fea7bffffefff3e7ff30f0cf1c3c7883
  | 0, 9 => 0xc1c00610888840333607bfffffffffe7ff000004103360fbff00f5143fa9eeaaaabcf880000000041850e0df03c3f430f08184
  | 0, 10 => 0x1004cd81ef3332f1cbc7883ffff9a6ac1d20d5d5d7f077ffffffffff3e3278030300f1c3c7883ffffefff327e10000040033607b
  | 0, 11 => 0xa0a9002c1800ffffef9ebc7c83ff03f554ffaa0ff3f3befcf9f7c0f0fc1870e0df3ffffffffc9f8400001000c1800f3f3ef1cbc7883
  | 0, 12 => 0xff0ff5d7f22e13ffffbaecc9d04000051c5cf8ffeaaaac0fbb607bfcfcef3e3e78003c3f030c08184ff0ff5d7ffae13c3c0f9e3c7c83
  | 0, 13 => 0x555500001fffffffffbefcf9f7c55554f81127c13fc03d654feb04c0c02c30306003d7d5bae4c9d0455555fc1d3fe1ffc17d450feb87
  | 0, 14 => 0xfafafffffc79e3c3c0b8e0c1c00ffffff3e3ff9e3c3c0bcf0f7e7baaaaffffe1800fff33f6dcffb04fffffffff27e13ffffbaecc9d04
  | 0, 15 => 0xff00f554ffaa0ffc33d65cfeb04555500001e7df03c3f430f08184ffffcaab0254133f3ff3cfcf987ffff9b6ecddbeeaaabffff8e187
  | 1, 0 => 0xff0af516ffa80d55553f0479ffc00001144cd8bed55557f074ff875f5fdfc3d3fe1ffffe28a83747bfffffffffffe1eaaabbefc80000
  | 1, 1 => 0xff00f514ffa80c0c0c4103360fbffffefbf327c13fffffffff1e78aaaaffffe20413ffffffffcff87f5f56f3c3e78015554000071e78
  | 1, 2 => 0x555500001e7ff3c3c0bcf0c1c000c0cc083020413fc3fd65cfeb04f0f02f3c307803fc03d450fea7bffffaf3e3df9ec0000000006003
  | 1, 3 => 0xffffefff3e7ff3c3c0bce0c1e00ff01f5143faa0ff3f3beecc9f04ff00f5143fae1ffc03d450fea030f0fd0c3c206115d5d7f074ff87
  | 1, 4 => 0xffff8a2a03d61ffc03d450fea7bffffff7efffa0fbbbbffffc990455554fc113fe1eaaabffff86083000000000c01e33333228c09104
  | 1, 5 => 0xc01e3f7f7bcf8f9e00fffffffff27e10000041030608303031044cd83effc03d450fea78000000000001e3fffffffffff84
  | 1, 6 => 0xccccac32306003fc3fd75cfeb84fffffffffe7ff3c3c0bcf0f7e7b0f0fd1c7cf8ffffc0bd453fea03ffffffbf3ffc12aaaa80f8b0078
  | 1, 7 => 0x810005f00001020408104f00025143c29e3d7d5bfe4c9f840f0fc0c3020612aaabbffc80000000050c1c206103c3f020c08104
  | 1, 8 => 0xfcfcefbf327c13ffffffffc9d04ffff8b2e0c59e33f3fb3ccc9984ffffff3e3ffe1f3333f3cfcf9870505000003861ffffffbefcfd87
  | 1, 9 => 0xfdfdefff3e7ff3ebebffffc1e0002021000c1800eaaabffff8018755554fc11e7ff3fffffefcfff04f0f03f7cfdfbec0000041030278
  | 1, 10 => 0xafafffffe3861c000000003607bffffffffe05003ebebffffc1c00ffffffff3ffe13c3c0bcf0f1e00fefefffffe7df0c0c00c3030678
  | 1, 11 => 0x40c003ef3333b2ccff97f0000000003861ffffffffff9ffcfffffffffe7df000000000362fbffffff3e3ff800cccc0c3030678
  | 1, 12 => 0xffffffff3ffff3fffffefcfff7cfafaeebb307000000000003607bcc0ce4933224100404000006083ffffffff3ffe13c3c03ca041e00
  | 1, 13 => 0xf0f02f3c3c7800000003070018700000000c001ef3737b2cccf987ababffffe1820eaaabffffb62fb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 238 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 238 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 238 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 238 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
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
  | 4 => 37
  | 5 => 425
  | 6 => 3028
  | 7 => 4419
  | 8 => 916
  | 9 => 26
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf01c48c5e777a392dc05ff24d09b8562c55650aac549e6e9c2fc41d9bb355d7abb2136d3b7b35d15b4f11c64aa258f7aa5d0e73ca5839d74a3c58b919cec1c869339ae877c0c410677dc8e9f70b6c0616dfb0d6e6b3a961b688bfa3c64bc58f66492d0de608875a85e11ab5a5610ffc551fb9a9b4b93d053491c29e24114d2563a89d5b22156b3021c78af9e168b26180f4c58e3
  | 5, 0 => 0x2733759326798a91266f255b25f5ddb9254441ad2544385b252cd201245e0cb0241252502409516123e4c979225282fd20aacc231fd497811f4976c21ede97f31dfdc9381d92a0c21cc209ca1c545d901bac69371b8d95c81a7054421a6145171883063717eaa94b164bc2d115b2f6d31575337e14df041514b6768f1383a6ab135882fa1328d0491227f41c121df24610c38b4f10c1eea20eb75bb10e86bdb90e7409990e4b230e0d9b26c50cba0de30c00ec8e0b1c6aa90aa6cd830a13772b099dee1f08d7898e0887a991082e2606082c8ad2081b246c069cc6f6064ead4205abc2af04399f9d038bd6ec032302e802dcb0fb0172f6ec00a76b6d008b5067
  | 5, 1 => 0x4991bfd44957a1044923ed6147fbf44b478c7b92465a2ab0460d47d445d1dc5844d3c56c44259f7f43a6e47b42499ee2417703a040ba5b353fe15f3b3f5e2f9c3ebf913b3e10a65e3dedfd5c3dc4e17f3d484ce13d32c35c3d0aacee3cfb03193cd7c6dc3cd582063cd325a93cc2622d3c4d6a883b049c503aea830e39737f0c383be72f36afd23235a39bab35871839352f3ec834a3df6d3425c633341d6f3d33f4bf9732f9549532bc371831b3c50f31aff88731ab05833154163a3023eda4300d9b392fb678042f8f6f3b2eeae0f42e8a1aa12dba188b2d2a80992d16e5842bbd5c6b2b9096e22b1347772ab74eba2a620c722987b65f280a16a52790c37c
  | 5, 2 => 0x6efdf0066ea9b6e06ddd93376db09c496d86e8d16cdea2ed6cb11a166c3dc1636c24b7eb6bfb1b016ade0f2b6a58f04069a717dc699effc46859b76567fb81a76783586066d181e9650666ea64f41e3463f7966d630e057962ccfc7a6248f92262146a76605b0ae45ffd0ee65efb8fae5e6e7ad05e466e065d840bc45d6c1c055cc14c8e5abb4f845a6275725a3a59b75932fb3a58cf1750579c844d563dfb1755fe0a74553b661b541c5a2a526318d950c7980350ae8b5a509a59c5500aef984e9ea1d74e9669b14e7e1a184e7539844e54ad054e2342f94dd081d64dc09f5c4cf850fd4c8357bf4be0786c4b89c0964af3391f4aed6c8d4a85aad84a68c4ee
  | 5, 3 => 0x927b2a8992156a7b91ec1f129168f47991145802905c8d918fdc269a8fa922118f390e7f8d2eed998cf85fe58cf7f6a38cd5f8d58cd5191e8bded71a8b87b4a48b6e4f108ae54a6d8ad1be3f8a0711c689b2594387634a0884b332008411694083c01f118307abb98307298d82b6fe7781bed87e81ad093781449ab380637bc980588dae8045c80d7f4f9a9e7ed771577d6c6cd67d53bcf37d32657a7ce17b647bdc37fb7bbcba157b4baf647af3034b7a4e1bf579ea4f4b7855091a77ea1e8876f2b90876998b3c76790dc9750b10b374e7d65f7444b297741d212873a0486672de8f5472ada21a725c74d4723578d370915f356fff063b6f86dcf46f1ec261
  | 5, 4 => 0xb8c6085ab79d8172b799428fb644a919b513b5ceb482ee25b41b810db3f01543b3664137b35ad4a1b2fcccd6b2d85948b1099ebfafa7a901af95bdfbaf9218daaeca3336adedebd7ad43f33bad0bc07dacf0f2fcab6f86ebab2b1908ab0641f9aa26d011aa21b289a9ee3d23a978a2b8a94345eaa90a1193a704d599a5d1f9d2a516a938a488e374a3e784eaa387a021a102ba07a0d98da99f67625a9e3777159dcf420e9d7fba059d3f3d7b9d128e3c9d0a291f9ca3dc8e9c8095c79ad11e269aacba869a722b4c9a34913f981cf37b96d9082496c146c296a8cf4c95a7850e950eeffe946fad43940d098f93caaa2b93ba9867937baf3092d8805d92cd9992
  | 5, 5 => 0xe47acd03e39c1ae5e3790b23e361c3e1e2ff21dae246f6dae21e00b3e0e57c24e02f5916df3de15ddef27214ded3ac5dde6fae88de6724f6de222f86ddcd5201dd1a5b1cdcf809f4dcf31b72dc3a8731dab5441edaa4fa5dd98beb52d92541e5d89b7d4cd75b51ecd6be86ded4d27e0dd468a768d301f0ecd25d393ed18866bed15da7b4d05d2d0bd02d7907ce0301d9cb978061cb5465facb043fd9cadd4734c8c0c662c6e9d6f2c638bd73c57ed271c5610abfc55a2128c5091218c4bbaf30c4b5b186c480b88fc429d8bec350e166c2a86979c20d1351c1032d24c0e34ed1c0c6badfc07806e0c028ad75bdffc691bc2f86c3ba47de6eba098ebdb8d96b83
  | 5, 6 => 0xff8974b3ff7e8f34ff520051fe7a7225fe118eacfd61e4f3fbe5b10dfbcbd646fb061ee7fadf2db3f9eed5bcf937152ef91067d9f8bf2ddff75c2ab0f70db91af6021a45f44f707ff3d29296f3c851b2f133909af06a65fdee6b8e82ee661203ed4b160fed010898ecd5c9b6ecbac79cec7a66e8ebdbdfa1ebb1090eeb1e868bea75b6edea2f4620e9cadc3fe8dc7fb5e6cde0d4e6bc1ab7e59bac4be5587de0e4ba9fb8
  | 6, 0 => 0x566de44053fb7e905398d100533c964051254120511eaf8050a70e604fe4e7604fa14ff04eff61804e1dd3d048fe380047c7e3b047c5757047569f10462e135042f92660420edaa03fc59b503ebed4503b3fc1f03a8f63303a799f3037587d2036deceb034b0130033ee24503309d5902f4eecb02e0d384026a6b040263b833022dc36b02288c39021ec21a01e9215301e584c001b419eb01a38ece0180f68701768e50016eec4a015c5d4901546a3501260e410123f185011e95a90105604000faa89900f5c5c600f1659c00eab9c300d132c100ce5e9700c7755a00c2e0db00a797230090f8640083f8c7008244780073bc49005988590030cec1000879de
  | 6, 1 => 0xadd9ce20ad61fe90ac51b6f0ab90b9e0ab1918c0aaece1e0aacf78e0aa1a23b0a93060c0a8ead6c0a8c05550a8a73a20a85fb0a0a32a2b60a23a4a40a14b7c20a01e3bb09f7aaac09f1447809d61b6709cb3fdf09c80e50097270de096db21d09473bf8092fdc4b08f7800008f29ea808ef94d208e602eb08be136e08ab860d08a115d80876a9d8086ad7e808524433084fd763081b246c07d035410799bafd078ca566077cc5770777bd31075b3a910754016207530551072ce7bd0716f6f906e0247006d80dc90682efad0671237806677d330662d3e9063eb569063219a6061df8a505ff187405f53d3d05ed7e2405c786c205c54fb805c3c28905bfe183
  | 6, 2 => 0x106495a11055f4a310545a86101d66f010109a870fbf8a010fb71aff0fa3f14d0fa169010fa026910f9c3ac20f8997e90f83a5ac0f7f57400f7bdc100f66ac310f61842d0f3a89b30f2274480f06c4770f0301270efd143c0ee048c90ed6183b0eccb7400ebd15590eb75bb10eacf0710e982c810e5d5d890e50d3070e4dfd540e33c7b90e00b5b80df6d63f0dc9d3be0da5f9e20d732b450d6df0640d1f77070d18bdd60cdfecbd0cd408630cb37f780c991db30c7fe9a90c6bcd330c5566690c340a220c30a3930c277c5c0c210cbd0c0d12e90be0da490bbb6ff20b9edd970b94e5240b922fd50b7865740b5de3700b502d3b0b1f7fa90b0028470ade1538
  | 6, 3 => 0x16157d221603466915f28d4115e4d0e615d6e8a615bd3a3015b8806c15a97e761596f34f1585a320157aefe9154098ff14c52f8314a9cb1f14a925961483b25f147f67ba1470d5d6146f50a1146473aa14522868141465c313d3e5e513b4fcdb13a4bf1b139869b81353169c13516148133635071323bb01131cf85b1319699412eb6e3d12eab48712ea860312c640f912b5e88e12b4ecaf128f76a8125d9128124b7f291244fcec11f98bd511ba04c011b44c9611abb01b11a9093711a6c77b11a622a11169233711391f001126ae9b111e9a87111e759610f93db710f6233c10e3741510d23e7e10d18aea10ca125210bdf3a210850bf6107a047d106e5c7c
  | 6, 4 => 0x1c1b43aa1c02385c1bf700c81be47e421bbdd2ab1b9c6b311b7e094c1b79505f1b7810bf1b6c19661b412bcc1b075c6b1afba9e41aee321b1aed17821ae554351ad9d24e1acafc521ac2bafa1aaf40d01aa5d52e1a755d051a693b721a612f3d1a5874371a421da41a40f10f1a4086871a4076cd1a35c61f1a3177b31a2b693319fdcf2219e8c26519a4c68719a28bc419929b1d1990690c197a8e8c1957954b1935744318c3054118bc4b5318b3f00b18a79c2518581a551836974e18141f1b17e672f817dfc2d717872a40178091e2177ebd7617529a89174537a61744e88116ff7e0b16f8a2b716d9fb95166fd213166915f116597d23164705971615b491
  | 6, 5 => 0x20ca173020c5d63120c3fe2c20b566dc20a4adb4209552c12090e94c208dbecf20673cda2046b79f2041d0142039fdd7203457ef1fe2f4151fd528dc1fd239441fd173981fcc19e61fbef0df1fb9ae091f9093c11f6db5151f4ce5aa1f376f841f35d2d21f1eb3241ee93eb31ed68d241ed347951ebaa6f51eae7dd01e794b881e5758da1e4da89f1e3b36d81e2f675b1df6601b1df611d51ddec10e1dd32fec1dccc0fc1da213231d92b4921d8aafad1d804d341d4a39ee1d46edd01d196d0d1d08dc071cf56c1e1cf303d21cf2de6a1cedeaad1cb5070a1cabac481caa634f1c832e291c69b91f1c60c7db1c5eb2591c5d1ec61c57c8811c4cec3a1c27f145
  | 6, 6 => 0x26672ec8265828572626a52425f0f71f25ede80a25d8920a25cce09325c01af825a0f43a259d425b2591c76d256a35ed25661185253866ac250c609b24fa12d924f3118224dc4a8924d836c724cc88d424cb68d524c5d3ca24c05e74246fc58a246088b42456e6fa2454340c244bec26242f2f08242acf5e24232f2523cb367e23c9776023b303162384d989238198412342992c233436602303b11a230291fd22f1165f22ee0e7622ead4ab22e8fe1b22e6ea8e22c4f66722c1a5cf2286c96a2283c4bb2268781122627cd6224c09a822189d4621f40ce021bc88db21bc1703219e23d2218b9ee8216a8ddf2122a6be210b9d9620fabc0620f6b70420e84c72
  | 6, 7 => 0x2c7c8b472c4e2d5b2c2eaad22bf1845d2bedc5d12bdaf1612bd36dee2badb5052b7885a82b67372a2b3eaee92b3b64982b363a742b3508842b02aa232affed782ae695562ac7c5412aaf10352aa6533b2aa5db6c2a930d762a5151d72a4634c62a1262652a0aa0cb29fb54b229ec033029ab028129a84542299d24f7298f59452979221b29775cb4294f4f69294ac8cc29260b352923be042916daf828c066c828a9b2a32885505f2868c675284ecc082841a3c92829c0be281cfd212809e82f28052be927f7b75c27e213f727bafc7a27b61d852787c606277941d82764b37e275b92052743762727287f5126fe173226f7b5b526d7bea326c5dee7268ea4a0
  | 6, 8 => 0x31fe9b8531f54e0131c3429f31b4941731b2d6ce31b1d81d3180f8ea31764e6f3148d5ed31274298310dc3ce30e3f48330db9f5230a0087d309887f33062d36930506ab8301d0b453019fe673008d22f2fe816272fcf1f732f8c8d922f77bef82f5223272f49ef212f3679eb2f32ef852f25bd3f2f1a66de2f0b66992ee14f7b2eda82572ec94a9c2ec7c63a2ea681922e9c61b02e9bfc242e9862172e8209cd2e69ebb52e61000b2e53ccfe2e5397222e4790752e2744e72e13297b2dec96902dcaf6f92db3a64a2d8d3b892d8a3db72d46a6382d23d54e2d1f9b672cedfe832cdf074b2cb7bd002ca7cc942ca000a62c9da41b2c8dfb902c8c119c2c85a2af
  | 6, 9 => 0x3814eae737f2c06537f1d00637e83e0b37b0a89237974eda379686c3376c26c2375e3db63759ed07374d73b537484bbf3742977637268f933718e3fe37178ada3706450f37002d3d36d9930836d3fbfa36c77c2b36bbf99736b456ef36ac6e8f3682093a3637795a36338eca35b4ca9635ab1a5b35a3c48f359d321b352d248a352077de351bbc3f350e188c34bd92e334b2729634a59c703490825e346f6f0b345cf4fe34543d1234359a163421273f341b423334110c5b340c0ddf33eb978a33d88edc33d5de7733c675ab33ac7d923378123f332d01633310840732fc7e7c32f664c632dfb30932caf5f4329bd44b32926737328f060b327cfa3c32112f6a
  | 6, 10 => 0x3dd8fe073dc481823dbea6243da7dff33d6150443d5d53f23d29da1d3d0e12e43d0d27993cf811fc3ccff1643cbbb5933cb94d473c9524c83c8e0edd3c59a9753c378e453c307b343c2be1303c286ee23c1b84b63bd5fbc93bcc4b8e3bc2525b3ba3d7873b9412c53b7130873b5e636d3b55117c3b4452c13b3e5a343b2402513b1c10c73b12b3d33aedc0e83ae534d73ad34d3a3a151ed139fc0f9439fb5db839f1b16f39efa32739e52c8039d2607939cae74639bf3cb139bddf0e39bddab539aa8cf63991ecb73987fd42398154ac3979d303395f94e1395e228439143076390fc54e38f6b3ae38b03549387a3980386ebae13859bf823855680138341b7d
  | 6, 11 => 0x425d8f0d424f68b1424d12df424b10224234de8b422876e54227efb0420ae50a4203489241ff211841dee6bb41c41c5b41bcd40a41bcac134195714b418260784181fbe1417a81cf416cf55a4157c7be413be964413a095340d363d540b6a22440b46f824090fe93408c557d4077d6fb407249d640701a35405732c14035556d401d40c7400864044003ad2e3ffffd013fcc90133fc57b103fb57cdc3faef32e3f9a3f523f6fb3563f63671d3f5c5a033f40960c3f17740f3f0009053ec5e3873eb1c2da3ea9d1b13e989d223e8d3a753e83ea443e74c7453e5595a93e461e033e43cda03e3642b93e27daa43e242ad43e0c594d3e0515653ddead223ddae720
  | 6, 12 => 0x47d0ab9d47b9017047b1a7a847b02abb47aa69384788de48477da89a47778a164761c2484742036c470bdb7246f9281446d20c3c46c460a746bbc885469e0818469c21b6469ab0ab469a1eb846909b67468221ad467e6c014672f8d4466769b34608947d458609ae45856dad4583b25d45771038456ed2bf4559780a450ff9a244e7b6b244bb58e044a9aedd4484fe78447edd1c447db8ed44440d2a4409cbe6440871a74404bf804404701143c22cc743b69c1d43aebfc643a8d421439cf8a64394eca1438a029643763ea1436721f1433f33df432a1d6a42c1d36642c01b9342bb7d6e42b5338a42ad9c6542a1e16f4293c920428ec477427914704278aee5
  | 6, 13 => 0x4d5384fe4d4e83d44d4bc0fe4d496ac74d3d4c124d0c7a9a4cde6d654cda2fb34cd1cab54cada06d4c9ca0254c7546d04c42d4bc4c341c544c2ca2424c11abda4c0669834bef001a4bd6da334bcea8244bc5b15b4ba0153e4b9ef0bf4b9cae894b74e6c54b431f064b2d809f4b09e0164aec683f4accdf424aca5ed64ac7744b4ab4655c4aa8834a4a8b66f14a7251614a70c6a14a679d4f4a5956eb4a25e2ad49f8dcd249e161e4496ab95a4969575e4966cfd0494ffda6494abd95494a53184907b61c48fd1f5e48facd0148e063b148d7a10748d5cd9348ca676648bfad1f48a35dff48893a7a4883356648673c39485391d8483cb4e347ffd16e47e7e091
  | 6, 14 => 0x52b407d652a56ba7527d3196526955f5525dd70a52554f805246f98f52450851523a412051fae55a51aa9dc15191a7f0517af6b8516fa5a151611a4d5153823a513c2091510cf56950f122ac50e7660d50e605ae50e4481950d5f23e50cbfa2050af605e50a7aa5350a50dde50974e5250720e545065186d50621ecd505bdad1504acca5501313854ffeec8c4fb16c0a4f8d09444f8270bd4f780cbc4f50a2de4f494b3e4f3530154f2de69b4eff87914ef442cc4ee4194c4edb2cf44ebfd5484e8b826d4e875dd94e744d3a4e59a4a24e4f19194dfab27e4debc70e4dd3574d4dcd36af4dc98a5c4dc1c48f4db17c334d8663c94d79efbf4d7943df4d5e6eff
  | 6, 15 => 0x57fb8b3a57ef6c8557ec28f757e8318c57ccd88f577aa630575e4304575e3bf0574cef4e570c3eed570995d356f543f056e067e756ca996a569b3e8b5688faa6567fb9f7567aed4f5667144b564852af564694f256462d545642765156378be85621bb68560c26405602fb7755f59f4855ecb61955e8458355e5574955d7726d55a88e455585909c556c5e63554cef5b55438dd5553d60db553622fe552f2f06551c916f54fa7fb954bb764b54a2c3135483357b54608e055443092e542a59c55414557354021e1953dfc6f253da5ec753c06ff353c05ce053c01b6353b5488f53afecba539d2024536efaf45340694a533b5aed532064855311d5fc52cfd7d2
  | 6, 16 => 0x5d0d0fe25d09eba85cf40ff45cc106795ca058de5c91cd555c8af0e75c6a7b8a5c6676b25c43c8635c3342db5c2f01c85c2d172b5bf22aa55bf0e2135bd4f6e35bccaf235bc829525bc011675ba3431f5b9d1c5e5b8f66295b8ec40d5b1c66465b1645be5afceb9e5af410015af08fd05ae31dc35ad8fd485a7db39f5a6ed1735a5f660e5a5ca0695a5c2bd95a52a3f45a36e39a59d6a18559b6feb959b1bd40599b4a1259952c8459724a05594d8acf593662965934c168592e55d6590d640858faf3d758f544c058f4a74058bcfd2358a0e6c958901a3158814a3c587f276f5869e121585b0485585ab47658548f2b5848ee22582fcc8b5810769b58036568
  | 6, 17 => 0x6427874e641d2523640c0aae639bf1956397c97c638bb5fa6385d12c6374f84d636f1d96635f66216310ea996306af9e62facecc62ca615962a93bf16286edd26273080c62635d2862441f306229c8da6215b22662106377621007f261fb280061ee22c061d813c061aa100d61a85c2561534a816144211860e1b69060c444f560a4169d609c9f55605b1cef60508a876045fbf3602fe5745fbe902e5fa373865f88662a5f72a2e65f3c4d2a5f3555ee5f31b6b85f2cc7d95f0b08525edb913a5ed207c45ebff5605eb347815e8bc4bf5e84ae5f5e68068e5e48076f5e3142ba5e26d6a45e1292965df00ec85d9861105d78b3585d565acc5d2dd8505d20716c
  | 6, 18 => 0x6962cd4d69259fa7691dc6ae6919355168e5c0e768e03e1168d663c768c2de6868be3e4468a023e9685ea18368593ec868453ba36842d23667fc82b067f46acb67e0ae9467c9724267ae2a06678bbb166781d3ff677fee30675b47a666dbcdfc66d2137966c593e366c379f466c00e9d66b7bb9666b1c4a166ad06a5669831436676161366427f576641ccf66640e480662669f8661290f465ff6a2e65e3089165d105e365d04e5a65c45900659d1548659949186593c22c6587b60265862301657a4b8965594b66654f7ec6653d59ad65333af3652c6e5b64f3a9d964d8976364c51adf64b1cf9a64a71d46649d83be646062e364552292644f85df64319599
  | 6, 19 => 0x6e390abf6df384186de0cc246dd44c8e6d9b8b716d9722a26d7980176d4935986d40f91d6d24a9876d2453c26d01d7756cf279076cf0f5c56cd2c40f6cc8b3706cb5542e6cb1931a6ca7f5946ca2c4f46c920ee06c82eea26c81e2a06c672a336c4325966c4194a36c3971356c31481c6c2fe28e6c2d8e2e6bfc9e7b6bdebf846bb925416bb72b166bb1dcb86bafe65c6baf94756b96e33e6b7665686b5e322b6b5c55076b50d4276b4ebfc86b3ae2d26b2ed6a86b1aa07c6b0d3d626ae3c5906ada58776ad9fc9e6aa95cfc6a94b5346a76ed316a66d3f36a24c3596a18caab69e3d72b69bfdcb16995a67d6993e63769904ec9698d51ba698bd5d0697215d3
  | 6, 20 => 0x743ce4bb741843267400230f73a76e4b737f61d8737ce81873705eb7735f2646732cfdfa73251895730ae2ca72ef5ecd72b0ab217275de027234bb2e72320ea3722d56e67229592772173c16720d430471eb314e71e4559f71c4b57171c24d2571c12ecf71af8a9271aa6fb8718b87b67189aaca71558cb6714b98627149d601713870d07136239f7113cd48710cf3d970c535db70c44dfb70b18aa17096d0c67080be07705fccbc7020915d7011161a6fe5d03f6fe55b666fd004096fc038ea6fa58a1b6f8e38ce6f8d158c6f80a7486f63f00d6f6286ba6f41b30e6f0a1b506efbd3d96ed154836ec9c9166e8ce18d6e5ec42a6e51cbe26e3cbd376e3a32e6
  | 6, 21 => 0x797e23cd797806b5796193877957aa607939a8337921e2777900940778fb0add78e42cbd78b63183787fdfa3787a2df9786e5b11786320d1781b37ca7807c3af77fa7bc277f0b84c77eed26b77d890fc77d658da77c37a0e77bd717e77b5c3d977af35e677a7ff59776e6534775545c07736eea3772ff04377087a6b7704bd4676f3b51676f1123b76aebeee768812517685fa67767365a676600ea2765d414a7639aa82762d20f87625546f76140e5775eed79075ddbd1b759c8b4e7596c77575911230758c1d11753624ff75319faa74fafb6f74f4133b74dcda8c74c4ab7b74c1817c74b13bf6748ef0e27484140c747edaae745813bf744606aa74451937
  | 6, 22 => 0x7e63be9c7e598ebe7e520e347e4c683c7e3088647e2ee54e7e26fc767e1146b97dffcae67dfe12bd7df8b0347dceb9d57dcdeca97daee4557d9630af7d9496c47d7d79807d7c07117d6e94cb7d3bc9597cec75c67cdf2d337cd87bf27cc0f2277c8cf44d7c7631257c5233947c43b83d7c338cda7c2cfebf7c12a6dc7c05e8917bef27297bedf0d47be844127be4edde7be1b65f7bcc42cf7bb7be967b766e6e7b62aada7b2e866e7afaebb17ad36edf7ad2b1d07ab868457ab6d2f37a70c92d7a68a2227a62ff157a59bd797a519b537a4ae74b7a4206d27a41d41d7a0b908079ec39dd79e4056179d5a83a79c61cf479c03afa79bf63cc7995a573799353ac
  | 6, 23 => 0x848abfbc847028248456b0e28442e0cf841690c084167a0984003a0183f1756883e10eb683a3b11b8395ad9a838e5765838af67b838033e7837393668350b772833bb76a82f9a4cb82e094aa82b7f7e9829817e38290aace826f91f18268dd078266ad0e822b43098219926e8207663381e7965681c49a1481ba68ab81b6ddb98184827a815fe856815130c9812d6e42811a807680ca0a4880b48ea88093aeb1808f9ac4808c1c83808a034f8062e6c0804332a38036807d80353507802bc02680221efc8012b9aa7ffaa3a67fc27f327fc0f6127f9d1abc7f5676647f39b5777f1f48967ee39f167ee28e637ee218a37eb41dca7e7cd12c7e73597b7e6f701a
  | 6, 24 => 0x89e954c889d05b238984ee398971999d896a2d598958b5a689521f45894afeda8940369f893cce40892579ee8908ea778907753b8903270988e557b988c25c5288bf396d88ad985188a68786888fa966888d87e3888a3c968888c9e7885c97668846fb1288458670881f883d8802955487e1affc87d687c887846d8787614082875e4f5e873b31a087126ea08700b62786ed4c8a86c9c5f886b5f31286ab02bd86a687ad86a2177186a0114786865812866f35be866d2c5c866463d68662c768863bdf8e861469b685f8135185f1b76385aa296985974f5885781f34856b65828532295e850e93ae84fccbd184d43de584cbf81484c3a2c184abfc7084a78a63
  | 6, 25 => 0x8fa1f62d8f9d83968f964d7e8f93f4a68f75c3348f5b042d8f2f69968f2a3f638f148e868f118a758f114dff8ed966de8ec54f788eb5193a8eae87518e55d18e8e47acb38e36f4868df4944f8dd9aca68dd2791f8d7c7bfa8d46de9a8d0c65468ced2d1b8ce52b278ccbebba8cb8c27c8c83f89b8c7bbc128c4938178c0e8c678c0b847c8b9d2ed88b8e24038b8de4ab8b7e7e938b7d93228b633b3f8b3c23c28b3a1e5a8b1efbec8b1dd2648b19cff08b1929638b1286288b012f288af921d78adfd5c28ab33f3d8aa5366b8a992a2c8a8f290e8a8b14808a87a4d28a7b5e8b8a4d95248a3adc808a3730678a2f22a98a1c45d68a0a020d8a0896d789fd17fc
  | 6, 26 => 0x94f618a894eed9fb94da348394b9eb2294b8ff0b94b2fc1294963b06946b9c2394553a57944904d49446d3929418f220940165b593eeffeb93e10dbf93d0430b93b9bbf493b2eef59397782c93874c60936d6a47935d4c53935045639339d23592da75cf92c9c28892be6b3e92bdbef592b7a133928c4bcd9258566c92537ea89252c18f923c2777922e94de922a352a921d236c921618b4920d2a0391fa6cc891e71ad891d6bfb291c134cf91bd004491a6f9d69188c74d91663b61915d23309110356e910b64ff90e8dc4d90dd6d5890d0378190cb6d42906d29e9904fd7db90357ff890146dc39008310c8fe5b8198fe311388fe1fd268fdb4d1c8fbe3653
  | 6, 27 => 0x99b30d059991b763998b875199881abc996739ad996166bd995f485c994584f49920dd669913554e98e0c23898b3d94c98658be498535c6f9852c3d29839048c982a4ce2981cf37b97e3c06d97e1e8c597de1c4697d95e4a97b95ce097a78488979ca24f9791bf73978d2ca597630879975e908697382fb4972ddc85971bd12196f67ee796e6579696d0fa1c96cb06bb96c965f696c5c8f096c146c296b89dce96ac1a7e968dbf96968bc603968199a59677f9039674031d964df3d8964c1d3c9640051e96350df7962f9fe896053d6d95fb6c7b95c7db8995be7a8b959d340c9591835c958954a2957d2bf295611894955d10ea955626859510f7b294f7c061
  | 6, 28 => 0x9fb4a9b79facb8849f938e699f62151a9f3919e79f2c17d29ef2cd829eb63d339e86e6a79e7c54599e6f20aa9e54de819e4d11b29e4701589e28d93d9e1e9eae9e0265d69dff1bb49debf2a89ddbe50d9dca5ceb9dbaf3e09d7c85009d4743a39d43c2f59d34de409d13f6189d0ff01d9cd74fa19cce687a9cc86a079cc4a53f9cb9a03c9c98a9c49c3b52399c36557d9bc1b4bd9bb7a51a9baf85bf9ba1a5f09b9cd8c29b6ff4759b53c9f79b460d2e9b3d56c99b2feea19b1e27999b01f84e9aed4b0a9ae7a06b9ad6ce1f9ab7f3729aafff8f9aa49e809a95faa19a82365b9a6264ae9a5416a09a04d48999fa6c7299da9f5299cb321b99c9019d99bdad00
  | 6, 29 => 0xa5d43e7ca5c1ad00a5bceba9a5a3c38aa5735832a563f98aa555d1d0a5161f87a4f6b8fea4e6ea3fa4b64bdea4a19551a46aba3ea4647bb4a4138730a40d7cc5a3fce578a3f4817da3e75c7ea3c44bc7a3be279aa3a8387aa3a05d56a379d51fa3785233a365389da34e711ca34bdee5a342a7ffa33abc68a336a424a313108ba2f4856fa2e2fce2a2bf5a7fa2753f31a26c85aaa25ca0daa25c4954a246ffd1a21594fca210b0f9a20463c6a203d315a1f7c6eba1f737bba1d5b1d3a1c6ac1da1c1955da17d272ea17c40dda16b7186a164eb51a13443f6a1232981a116bed3a10d94a7a0e0d674a0a0ba2ba0974b25a07a561fa03970b09fdb43c59fc291f7
  | 6, 30 => 0xab51e751ab4553f4ab3ecb68ab3c12eeab3a28b8ab381bb8ab3478e8ab2c7692ab2b9080ab09383baafe33c0aaf952d0aae60587aac7789daab4106faaa61f37aaa45e5aaa99536daa8deb2caa82a59aaa824ac8aa6ebbfcaa6eaa5daa56ac9faa2d0800aa276282a9f637a7a9cd592ba9af34a9a94f4052a94588b5a9291d35a8fc3611a8be133aa8927121a88c3ee1a88a1d88a87ddab3a85766fea85631f8a8424b0fa831e22ca8057be7a7f65299a7f4d901a7a3f0d2a79e5861a79d7bf2a78998efa773129aa76c1020a764d989a7519aeba73d3c1ca738e3d8a6d32d2fa6ccf23fa685169fa679a082a64ef935a6423e29a62375aca6103c6fa6093231
  | 6, 31 => 0xb0b99383b0b57fb4b0b52a20b0b284fdb0acf5a4b095e76bb088540fb06f6284b05e1bdcb04c36d4b0336d27b027c365afe72911afcccbe5af94399aaf3f0b12af322e1daf00a555aef73108aee4fbf3aed27438aeb2a97dae77a6f0ae6e79b4ae435482ae24fb59adfdff58adef83d2ade8c497ade7927faddba831adaff758ada881b9ad9d733fad990163ad8b9b92ad7899f8ad03e4aeacf69531acf3d7ebace36e59acd2aebbaccfdda5ac94d9acac651ce5ac64aaa3ac648a7bac637b96ac463922ac420587ac2e8ebcac1bad43ac1b137aabf0c899abd8c14babaf9026ab9e0a7eab99d814ab93ab1aab86cde8ab81a0caab6b3a19ab63784dab5668ee
  | 6, 32 => 0xb6786ee8b671fe48b65c4fddb657945cb642d374b62fecf2b5e1a8aeb5cd529ab5c9f581b5ac064db5a42555b5925f07b5831218b57273e1b5437567b52e6eb7b5285203b50f7633b506d035b4fe3c7db4f7286cb4e2477cb4d36239b4a235a7b49e51aeb49266e8b4906b40b477d498b4660c8fb44669c3b3d7092bb3b970abb3b54960b3a75734b382c8d7b3800569b37ddf41b379ef59b363c5ffb3546b40b33051d3b323cedcb314d856b2f9edc5b2f0f1b9b2d8592cb2b5c0deb2ac7dddb28952ccb25ca0d2b252ba23b246a6e5b2435dadb1c8b9ceb1ac84c4b1a2b464b186f8e2b17bd9c6b1319265b12f5771b10a5859b0e8fa6ab0db667fb0cfab1c
  | 6, 33 => 0xbb106c5fbb08bb43bae3eb25badf8103bace9edcbab6ad22baa4cf79ba918230ba8abd1bba4fdb03ba19ba8cba16269eba04a7adb9d31f25b9d2df2bb9cf3440b9b91b9cb9b5b060b9af0165b9a2e2b0b9997f10b96dab94b96172ceb95c3b9cb94b6405b9447adbb92d2c3cb92591d1b92499d8b9209a27b913171bb9120cb4b8d99ec3b8d77279b8be8823b8a6c9fdb8926df8b88645d5b87f79d2b85aa22cb8459233b8404b10b81e6926b7db8f00b7ce6f16b7b1303db7a8e706b79e9757b781fe18b76afc9ab76a8c4fb768b8f5b7571cb3b74d6c78b73ba46fb738d42cb72e1988b725b1deb71c01a3b7078743b6f5e1bcb6f425fab6d748a4b6d65d3f
  | 6, 34 => 0xbfeaf697bfe79dfabfdee9d0bfbf6a52bfa21bebbf7654e6bf68026dbf29f50bbf10a182bf108d71bf0d5617beff635cbefc3187bef8f5adbecdbed5bec36590beb9ffbebe90789cbe9033a7be7e14f9be753749be2e3c0dbe276b8cbe1fb40bbe1f1429be190662be18c65dbdf022b6bdeff8bbbdeed12bbde55756bde08d56bdc0a607bdad7be8bd949982bd7861bebd758fbcbd56b94abd2b16e1bd2416a1bd18a98fbccb9288bcb3438cbca51d30bc914049bc8dfc54bc6cc71cbc6bbfbabc5ea270bbe3b2d8bbe305a8bbc729ecbba5c905bb969098bb8eb943bb5f1617bb5c1549bb5565dcbb53afffbb498727bb477d9cbb415cfcbb397fadbb2a628f
  | 6, 35 => 0xc4e6d6e9c4d00e6bc4acad83c4a3522dc49e5bf2c48dc425c47e5de5c44c8717c44073a9c423f69cc41f12c6c41994e3c4018cc4c3e6a739c3c3d9a2c3827f89c37f98bfc36c7c10c363c9aec32b8212c312285ac30a050ec2feedc9c2f26b83c2dfc54ac2d474bfc2ac7812c28a9bcec2660114c26398c8c2532f0cc250b7cac244f8f5c2113f09c20b02c5c2025227c1ff8cebc1f2a3d0c1db766bc1cdb3bcc1c92eb7c1c565cdc1a53717c1a159ecc19d3052c182d6fcc182280dc1713610c1600604c157dcd5c152b6cdc1444ecec11888b3c0ee9e42c0ec9dc5c0dc168ac0dad41ac0ba04c9c07b27c5c05fca4bc021bcacc01adf2dc005be83c003b241
  | 6, 36 => 0xcaef09fdca920233ca6ee783ca46d7f1ca29a88bca1da3d8c9c7ad83c9c53735c9995479c98ce775c97d1751c9553c10c9213135c91c2e00c91589c7c9139cb6c9124b74c90aea54c8845cafc86d8655c86a04ccc8398fe6c803b5f7c7f75e60c7ec199bc7dbf01bc7b3e6dfc789323cc7714011c75cace6c75463afc6cdeff6c6c50d7ec6bda60dc6aaed69c6a9864dc69b4cabc6685c19c65c1e02c649c4c7c6339920c61c9557c609a241c605d072c604ce9fc6017e42c60066a3c5fd5fd8c5f173f8c5eb0b14c5d8c5e8c5cbdbe4c5c9a184c5c292abc5b2a4d7c591a176c575cbabc57193eec52293c1c506583bc4fc9ab0c4f192cec4f074e4c4eae18d
  | 6, 37 => 0xcfe0a86fcfb76b73cfaba1f1cf994254cf931aa3cf93155acf815831cf74c4a5cf64d69ccf54d149cf2e7c27cef2b04ecec12aa1cebc0a1ace98bdadce93c7a6ce81ec88ce7aaee5ce774d65ce6135e5ce3df065ce349ffcce20b3f2ce099df7cdca90d2cdc448cdcdb5cd47cdb1f210cdaad495cd9b7564cd869532cd7f95e2cd6c37a1cd584417cd29db93cd258c51cd0c1883cd0235f3ccec4eedccdc44a6ccc15d82ccb997b5cca6a720cca14deccc9be3fdcc9b9ee4cc8d96decc6eac28cc6924c4cc5fa869cc129f9ccc09fd48cbf66f41cbec28eccbe2808fcbb23675cb86041dcb6c253ccb4f2c54cb41e915cb3e53c3cb1af5bacb03c38bcaf6822c
  | 6, 38 => 0xd4af4233d47d46b5d4485680d43887f6d42c5604d40cb338d40771bfd3efd2c1d3e57a00d3ddd85ed3ca8f6fd38e7c74d32ec631d32b8efed31c0359d30f4657d2fdd07fd2f69b48d2b1dd71d28e94add2660752d26500ccd257ebeed24a5c85d2443b13d22c0ad0d2236084d2190398d1feabb5d1e2c0bed1c5a1a2d1bf5b4dd198d191d197e575d18f0343d174ab60d171f05fd16fc680d15eeae4d1297da3d11cb2b9d1176638d1045830d0f7bd54d0c85e74d0c51cfbd0c22065d0a6cf6ad0a57b0ad09ac9dad0972c37d0905c3cd08c5eb5d0879333d07a5d06d0642a29d061f1fed059815ed0338f3bd02ec223d029d392d00415ead003a26ccff9b69c
  | 6, 39 => 0xda47bfa7da416baada3d7edcda383ba1da288db6da195eaada13ad93d9f9fb5ad9f17fd4d9e494ded9bf7383d9933580d9827c58d94b064dd92a8ff8d927bc43d911b05ad8fb41e8d8f362c9d8bcea1bd8b666fdd89dbbeed89324ccd8886d67d88243c9d869437ed8623519d831b655d813a176d80a648ad7ff9b01d7bf0dfdd7a2db09d75592a9d7475d58d73d1223d7328f67d6b4a0bdd69ad8a6d67d5bded6708a27d666e2eed626902ed61dddd1d619002ad5f97cd5d5c3a60ad5acfaebd5897aecd5844291d5831a76d581c8ddd565aba5d55e8c19d55bc8abd52d3ebbd522fa96d5003437d4f8f864d4f8ba61d4d1b38dd4cdc55cd4c485f2d4b5b823
  | 6, 40 => 0xe02f5916e00d04e9e0035a1fdfe12f1bdfaf1f15dfa53345df86efdfdf5a7f67df530dcbdf3a5626df35bab6df07ffd6dec55908deb61762de8621b6de80e072de7f7a7cde7df9d0de72d9a2de6748a4de2b0ea0de11bf04de0cbac3dddf4fd7ddd0e026ddbac21cddb51aa0ddadb0e9dd9bba3ddd9663e9dd6f8df5dd3ea53add03c0c0dcf65b86dccb0939dcc6180ddcc3769bdc97cb96dc8627fbdc458a0cdc41ce71dc24baa0dc1a28d1dc110b57dbfb8d12dbe0b274dbe06c38dbd8a66bdbcd1d99dba9ddc7db6fb1eedb36eb21db309b92db1de033db01c66adafc2baadad69880dac5eb87dab69157daa685c5da9ad626da94a5ddda85e48eda838379
  | 6, 41 => 0xe6103f57e60cdf95e5f8406ce5dc9e93e5da30f5e5be8bfee584a5ece579b96fe569b75ee5380501e5074554e4edeb9ce4e004dee4d3aed9e4cca1b0e4af207ce4ac1bcde4666382e41bec44e3c97fb8e3c05bb2e39b4f6ae39955eee37800cce3753b27e3679f19e3324cf0e3202357e301263be2f60929e2de4497e2a5c26de2a4218fe25878a5e2353c68e22f59cfe229bd73e2205acde2091489e1fc3932e19c7626e19af0e8e1989ce6e17ec0f8e176faa4e164f719e1631f03e157ea8fe12f7c51e116d294e0fc9766e0e1083be0cb6048e0b332e1e0b2e73ae095b23ee087f4f1e08348c9e073db1de06d9d0ee050f7b3e050b265e03c666de0345cb0
  | 6, 42 => 0xec4ad3e0ec468c49ec4582deec006459ebd4a065eb9e1ad9eb6f9065eb6741f1eb66fe03eb4d2203eb412c1eeaeecf4eeae67d23eae267caeac2aacbeabbd840ea4bb91aea316137ea16bbdeea052e3ee9e8176ee9d1f54ae9bc24cae9b2652ae9a68fa2e998540ae97dd721e9750443e94788d2e945c1bce9200cc7e9196917e8d1344ce8c9362ce8bedb36e8ba2794e8807f69e870c283e86985d0e8538772e84bd64be837e144e80a176fe7e56627e7bf1e1fe7b5e133e7ab17aae79c877be797b808e796ad9ce780a14ce77a3054e7378986e70a3fa9e6fdcaffe6e88ecce6ac3f5ee657861ae646554fe6416763e63b3ed8e629df3ae6230be1e6125f97
  | 6, 43 => 0xf1224bbaf11d2aa0f0bd55e2f0aa60dff09dcfaef088ba31f067aa6bf05cfd35f04b974cf0467cf5f037bbabf02ec572f025fc4ff0111f74efe56139efca5f5fefb5929befb44acbefa062bcef8f3814ef8c5a3def7db4e8ef486a15ef3b0e1aef35c71eef24f7c7ef1a5ffaef05fc10eee1375feeb51690eea674dbee92993aee6adbcfee61fe75ee4b7661ee495f4fee472f9cee2cd661ee297679ee00a8b4edfd2d35edf9cf70edf709cbedf007ddede6ba07eddfb06dedccc40cedb6154ceda2517ced80315ded663ec5ed611950ed592d92ed587587ed4735e7ed2b0135ed27445becf11e4fece5de54ecb9a034eca583beec97d44eec6cf095ec575226
  | 6, 44 => 0xf524d58ef4fdd98df4e381aaf4d98d2ef49b58e2f4940ed1f48415bdf4741497f46e453df463a6f5f458b015f4589ebdf43e7ffff439b9e0f435fd06f3fc1763f3bc0b75f3b04870f3a88018f38b17a5f382acd3f374ff49f374fc61f36c463cf36996e1f3581106f3497222f32cb55bf310995bf30c2f1df309ab2cf306706bf2dbfcbbf28b2a7bf275fa9cf269123af264630bf2641af9f25acdc1f24a26edf23da4aaf22c50c7f2199926f2026ff0f1f32301f1e9a9f9f1e0b911f1d579def1cbac1cf1c98b8ef1b6d41df1afeb72f1aa1436f1a87e47f18638e0f185a4c2f1790586f177b672f1606526f15e2eeaf15a71c5f14ccd95f129395ff1262c8a
  | 6, 45 => 0xfa87260dfa828643fa651fbefa60339ffa4c2e03fa2278f0fa1d1dbafa1c75d8fa1bbb65fa11c818f9f6a795f9beea5ff9adc51af9a1be23f97d71f3f97145d3f94acfaef93f826df901dbacf8e3059cf8abefe3f8aa2599f8a92a3ef891d0e0f87cb0f5f85db49af84d81faf80adb2cf7f37b49f7c50629f7b78e85f7957ccff78875a7f76b7a50f766bc57f749f4c1f72e3071f71173a4f6d923d2f6d03a18f6c6efd5f6a02d4ff6734b00f64eeb66f649c094f643a553f63f4529f633b868f61f124ef60b2f31f5fa4795f5e33501f5dedc51f5bf59abf5bb619bf5ab66fef58a8ea9f588265df560d3baf55331b6f54aee57f544796ff53b8f0cf52ff3ff
  | 6, 46 => 0xfe609339fe4729e7fe2dabe1fe2296e2fe2153f7fe1721e9fdf9659afdf4a2a0fded9a48fde38bf6fddfb835fdd85165fda8a9defd86bac4fd76befbfd73fa5efd5be672fd4dce25fd3ed448fd2bae06fd233c7efd18b0b5fd04e680fd03f230fd0075edfcfadf1bfcf810d0fcf153c8fcebb45efcd8b4d2fccbb999fcb49063fca54374fc95effafc9152aefc888d79fc86a2c5fc813e75fc7dcc8ffc396202fc1cd521fc1ca93bfc0c9238fc078ccbfc0444bdfc02cecffbe6b32cfbd10ed5fbba43c9fbad7ed4fb89af5dfb768d46fb6c4270fb3b5db1fb322039fb302535fb273df1fb1f0ac0fb1b0d0efafa525cfade86a3fad3ffe0faadb5f8fa8c34fc
  | 6, 47 => 0xfff4a9e8ffdc8cf9ffd98635ffd3da97ffbc9c1dffb5dc01ff9f68d3ff94fd93ff90dde2ff54942cff2e4065ff19ecdefece494bfeb509defe9a2bd7fe92f686fe8ba27dfe884b10fe8511c5fe6cb1f3
  | 7, 0 => 0x4d064d104c05c350499b2c10498d9680489b20b0487cf580474133404625f8904408d8a0437d0d7041f9140040ee78f03e0152903c6df0103be3ec003afd08103a7940c039a82b70336944e0331cac6031a00dd02f93c7b02f2cd0102e42d5302dd53c802d3c23002d2893202c6d81502aaeda302975820028e48480264040f025d3a57025cfb0e0254e4e00249c9fd02463e4702253f1402210919021e7fb001dfe0b301d8801301c41ae1018e690b016238f70146f41c0131f65e0129179e0118105d00fe21ef00f7a9e800eda18f00eb434700d64fc300bdf53300bcc88900bac1cc00412c3d003a9f70002f4827001528ba0010041b000bca1f00008309
  | 7, 1 => 0x84975360835910108147536081369f607fc058607f9458e07ef062507eb419b07e5086e07d5316f07cf29f407cb813407c8d1c207c6446507af114407a1618d07983db6078e9574078855410783da9a076c3ff50766c93f07630b2e074e33b20740f978073325e0071ebcc60716f6f9070b6e2706d1ce7d06d1977a06d133fa0694c235068ecdb5068904b30683e8ed0674bcee063f2c1c063e63f90637c8350634607c0620bd3c05efd9fd05ee68d105dba0bf05b2eac505ab6a7705aa69090581d4ac0566de44055b94ea05545054054d05280533fba6052c633305266da6051978250516df3e0513661c05032bb404fa6d9d04f5e95404e70ca904d7cdfe
  | 7, 2 => 0xb37ae2f0b36b2cc0b2eae750b2e7b6f0b2d9dd90b2837460b2284d00b1f7fa90b1543f80b0c86980b0ab8450af1588d0aeee6e30ae6da5a0ae4f2bc0adb1bc30accc1990acc9fe20acc04800ac2257e0ab126a70a9cd3050a924fb20a75aa570a58eb470a56f05a0a51d1c70a3a77c00a3937ce0a3643350a2df8fe0a200d4a0a1c88f40a0eeb570a05e1bf0a01adfb09f877ff09f7460b09d0162a09ca1cde09bdaa1609acfb6b09a425d0099a7b44098f5d2a098a34cd09646595095a8d79095537f909521c5709500f920931d263092ddc6a090e0f7708f88e9108ea402b08e66cda08c98cc608c04d1d08bd92c00895d519088ec9d50875470008683527
  | 7, 3 => 0xef2837c0ed4fd100ebe310e0eacf0710ea73b9b0e7871670e76aadd0e68f5ce0e6668d60e61f0f40e61175a0e499dbe0e41de8b0ded8fec0de050250dda1f680dd5dfe80dcca99c0dba8a9c0da7ea060d94b5af0d79fdd70d60e47c0d52fdb80d455c090d3a89c00d39aee20d34f95c0d2f75e70d26e7ce0d1a20270d16ec7b0cfdf2310cf96de80cf85eba0ceaf2070ce4df140cd494d50cc42d5e0cb54b320cac17b70ca5dfcd0ca16f910c8bf6790c7bf82d0c6eb1cc0c511b8e0c3025590c2d1daa0c2c31e60c1f09b30c1c766d0c1531220bf5a6cf0bef8a3a0bd38b9f0bd00f4f0b94e0100b87a54f0b70e1e80b6ee8fc0b6c46ab0b66943c0b388be2
  | 7, 4 => 0x1231455e12238fbb1213e25411ea7c1011c9fc5911bfe70711bd924211b319ac119a20571194d57e118b7dd11182c6e91180588911743303114bc14c113c00b61136096011220af911203461111ad975111881831117f300110db5a0110b185b11066f1f10deced510987933108e812e108cbea2107987501069462410663e75105d8aea104dd56b1047a87110368887101cf31010155b680ff9a7000fe704c20fe61c190fd56a830fd1d4910fcf05c80fb89c5c0fb172a50face0c90fac8e100fa809c70f998de60f8285440f6158aa0f5e8c8c0f4df9e70f4d50c40f4449ac0f3a89b30f352a4a0f2f03330f232de10f1d523d0f147ffc0f1120150f05699e
  | 7, 5 => 0x15f907d215eaa8c5159dc5ad159b56a61598facd157fbb2e15710fe9156abd5e15613a26155737d0155279b215465c651503f23a14dd861e14d623d914d22dbd14bee2c514b7c4bd14b5627214a05dee14916fcd146d4a4c145be6f1145613db1441040d14393080141f8fdd1407586c140370d214025c6513f1bd2713eef65413ec0a3313e9376613e34d8013d3a4da13c02fea13bc39b613ab2e5f13a7d65e139aee7913953ee5138b29e3134ffb8f1348089f1347f58c133777a91335d6de13321f3112ed65f812ea5eee12e7b17412e220cf12d6319e12a6ab2412a58d52129e49aa128fa5881288b04612825f29127e177a127da1a7124890371236eff1
  | 7, 6 => 0x1a1673fb1a075c1a1a0397ba19f66a1f19f1274919ed676819dc4f5a19da568f1986d79819729319196926bf195b0937195b02621958781419524f051946ccc419324a891929eff61923b8f5191f0471191c88071909f3b318fa400b18f4e10a18da5da418c0fcbb18b4aa2b18b26e2218af3bbd18a80085189eabce18917f94188c8d0c18828e211852c6e8183b7d301836c62e181b6ec81810e18017e7609317e17fa417e0543f17be0f8e17af592817919cb6178e4e9e178afa521783d36c1769b970176707ad17355bf617340f39172babbb1720d23f171bcf5d16ed55ce16a0d74d1697e19f1682538b165cb2a9163f9b9a1639c5c216295c7e161b6076
  | 7, 7 => 0x1d6c2c081d66496f1d64beba1d55a8d21d52580d1d40395f1d1ff9bc1d1d56711d157a921d134ea11d0839f91ce0e3d91cd264771cc4ca431cbc6c011cb8bbfe1c9476741c8b1e231c54452b1c4e86941c4a024b1c48f1431c3dc4361c3b866a1c217b6b1c20cdd81c0f2cc31c0377111bf318101bdc203c1bd254d41bd07d241bcf85701bbab6d61bb88f921bb8628c1badd8461ba123781ba028781b9b06e31b9356ee1b8f4bc21b8db6ee1b7ca0f41b6b2fbf1b5aa7ce1b58745b1b26502c1b184a401b1115101afdd39f1adb9ef91ad9f8181ad58c451acf13831ab0fd301a9a638c1a978fd21a939d131a76b50e1a6abccf1a67ed6b1a4e16741a370f6f
  | 7, 8 => 0x214d3e85213b8299213473fe2128826c2125b1672112506520fe3bd920f1dcc920d819be20d35b4c20d0a9ef20cb0c8a20ba00dc20b14afe20895c0620814bc420810b41206e1bf2206aa1e3202b40b2202745e320209e95201ac64d20135a991fe205301fcef5c61fce055d1fcadddc1fb265251f96ef4b1f8772dc1f30e9051f1f9a2b1f08344e1efe59901ef51e261ecad99b1ec968611ec8714f1ebc9cbe1ea7e76f1ea3dd9a1e9a33da1e82e74f1e6d8bf11e69adb71e692ea21e5c74251e59abfa1e55f5b71e4df89f1e44dd601e4205ed1e1a4d491e05f2111e03cfad1df5c4f81ddd26ef1dd345401dabb3e41d859dc01d815c911d7fe65b1d755067
  | 7, 9 => 0x255cb14a254920962525c6f92514b2eb24ecb71b24d5ba0324d0b13d24bdf61c24bc32c924a4de902494566b2491e4b62485e17f246fd2e6246a0b8a2443f9d924347816242a74e0241068ab2400cca023e47d0a23da46b823cb2a4223c774a923c6de8523b15ea923949ba323947046238ec6a0237b121b237089de2360e5de2343251b2331768c231b29262304dae022f448cd22f2275b22efbef222dbbe4622b12ef022a78fbf22a4200d229b1a9e225227cd224e8fbb2249b41622471aec2240b602223af35122272e9b222383cc2218e303220e8aa621ddcc2e21c27e8f21c06e8b218ac484218a6456217aae0421790d0021701c6821677a512156469b
  | 7, 10 => 0x2a003bd329fc3d9829bfe79b29b7a5ed29ab02812985c763297cc0d42955d397294b3705293e21502935e74629067f0b28f2496d28ebccf128c249cc289b69732896df982885da4d2882deec287632fc28744d58285a8816284989762841347c283bdc1f283206ce282ec36b282e0aca2815e7ea280ef3e6280d7c8b27e213f727d6774d27c003a927bf8f03277ffe3e277a6647276e8c7427536f49272d69982726dd4726f8f64c26ea4fbb26c65b7f2679ae3f2660d57026604f66265099e3262fa6ea262c3f6f260856bf25fd7cc625f197ff25caf52025c7e8bb25c7bf3b25c5d19325c57f8825ad470c25a5a00525a09b1c257d279f25613c15255eaa50
  | 7, 11 => 0x2e11824d2e0ba1f82df05a092ddbe4da2dc683c02da924992da2fbfc2d8a2b0a2d8013262d4ca52a2d23d54e2d20343a2d1f3c4a2d0b08af2cfd4cb22cf920e02cf45da32cf26a792cd48a3e2cd1c4992cd05e5f2cbfb75d2cb5531d2cb4ce412cb458b02cb153e82caf1be12ca409f32c8560fe2c67e4362c60eef42c56f4bc2c32b39c2c2a7f202c13df762c05dd8b2c0466192be0a9502bcc4a812bb9bea22b85f8632b6692a32b55b7142b53925c2b3290202b2f03cf2b1f21562b08aee72afe6ca92af4c4e42af160712adfe0252ad101ba2abf74ef2ab0e0152aab3c312aa950482aa3544e2a9e670e2a7dc5052a7d9d152a71985b2a260c4a2a20277c
  | 7, 12 => 0x3107d3ae31054de930fab30230fa978930f40e0b30ec4ec230dffb0730da716d30d3ff1530c0b0cb30c01f4030aefd9e3092a0e23092718e308ead5a308d669e307b47f03057c078304644a5303247ff302c87ea3017da482ffb41092ff55e142ff39f242fe1fbe62fcf01fe2fc3f33f2fb4080e2fb224de2faa7f832fa75c792fa0d4092f9ebac62f9284142f71b12c2f6e533c2f6d94972f4a3b542f437cdf2f41cfb22f3d7c162f32ef852f2664432f1c546a2f0569df2efe754c2eee210f2ee6a1a12edd7aa82ec8c57f2eb036902e90eb9c2e838b9a2e80ed852e7d32d32e796cff2e46958b2e2cb24b2e251b222e24da652e1d68462e16e2192e16b3e6
  | 7, 13 => 0x347babe734789aad346c53a4346b68ca346b0676345d49fb345c48993457b942344dea6b343d615f34245379340c055d340587f83403b3df33fd577833e033d933d7db9133bdd48c33ba9fed33b8069c33b2c29e33901720338c9ad23389510b3379d36b33725b2e3352d12a333fecef333c1ff233102a5c32f354ef32e0e3de32caf5f432ac8e8132a74df232a1551e32998b1f32887c6f327951d1327079fb3270438c32681bf43260b7ac32556f43323a37d9322c81a4322c2f1a32284456321767923212c20131ec32ab31ca880231bdbdcc31bc3063319ed4c23194ba8b31889bd631706a34316e3c87315e00dd31551460312bceb2311a968e31173372
  | 7, 14 => 0x371be021371a04a937199a2c37130f673709d18b36fe03a436f8386a36e5af4c36dc8e8d36d1397b36bba0ba36b9fac336936f683668da8b365d0a7f364fca7b362b1d1e3629f56a3622fc1e3620a030361f349f360d776e35fccdd635d968a535c8c22235c6467c35bf514735ac22d835a75d5235a12e46359ae37e3597574d3592f58435907712358f846f3582312935803b4d357bd9933574f68835736564356fcab03564cd083548a1e83545db6c3544324d353ffe89353b91213535fe6c3535d36d3532e67c3522c0de35093937350161a034ea9d8534dd734d34d143a234b7dd4434b3dda734b3846d34aeaf243496861b3492eaa1348ee9a33487b4ef
  | 7, 15 => 0x3a8916763a7a6f103a6445513a6372fa3a5949ef3a5731083a46f6ad3a1fbb533a15bb343a15b8653a1289703a12271c3a046aa139ef9c8939c22cbe39bb472c39a7ba4139a04182398636d1397efc373978b5bd3977cb6c397265ef3944e15a3931440c391f6c3e3914388f3912ba4038f9f1d038f7929f38e99df938c12eb938a6e3763899b8e13897499a389113b2388f0078387cf532385aa208384d62593844dc30381b5edc381516bf380acf453801c6a537f6dad437ebb09537e7191037e1825b37d15cbd37c8097937b5a97237aba67c377c0b1a376a4f693766792337635109374701c6374100aa373bdb31372ed2c1372ddac83722316637221fa7
  | 7, 16 => 0x3e2a98cc3e24e9a83e066e433df9cadc3dcdc7363dc8296e3dbb4b7f3da22b0c3d9813393d967a183d7ea3293d7abac13d71fd593d6f2a1f3d6e723e3d68e4823d58ffe73d5342703d4fed473d38ae153d35d18c3d2a6e283d2a48803d1bf2473cfa499c3cf9b8fc3ceaa2313ce2044b3cd566513cc1d84a3cc0bad23ca5244a3c9d398d3c83af333c7bdb083c771e663c68f93f3c5fea2a3c4ab1e33c46429c3c378e453c30dda73c26db823c104bc03bfbc27a3bd23dc43bc953e53bafe2c23ba992c83ba62e7e3b8347ff3b6fdf4c3b6671ed3b61c9ab3b5500ec3b40c8133b22fa393adc2b563ad77a283ac9fabb3aae5f1c3aa0418d3a9deb413a982f72
  | 7, 17 => 0x42c78bf942c47c1f42b870d042a5c7fd429bb67042856e2f4270b875425cce83425bdec04258c7cf4248031f421019e54200784a41ff453e41f65a4241deef1b41d7fe4d41bbd4fa41b5c93f41aa58dd41a9ee604197cdb1418799c54157c7be4134187f4133cc2040fe89ed40f40ffa40e06b1a40d2c0a340c6133740b9407740b8263e4098e04540811af040557fc2404515f7403aa2ec403843f4401e39ef4015e040400b153240064f0a400633023fda13d13fc6f07c3fbcee743faa646c3f8d84ae3f82dc623f70f8fc3f65fe1a3f36e8fe3efbbcfe3ef2c9303ed70dae3ec4f5c93e8fb1d63e6a270f3e682fc53e51fe3b3e3e0fca3e38de2e3e354ada
  | 7, 18 => 0x46628a354646852c462698db461df00c4615dd324614c37745bd00e645b3e40645b2ffb845b2771045a31e8445a249ec459ded53459604e5458289c1457ce102457390814571c3254566e49145379532453113c34529fd0845256a4c451a90dd4515936d451526ee4514e1d5450f94b9450b6a6244efaef644e3171544e267b544d8eb5a44d2c58c44b0b53e448b58424488eff644837adf4473554144656a0c445bc380444f010b440871a743ff470e43f9671443f8662a43e12dec43d16d4043c4dab343bbfd2d43a70ae5439a4236437f917b4374e7dc43544842434d3af743448ac6432c864e4306b86b430445ae42f9159c42e7690642d94c2d42c9e408
  | 7, 19 => 0x4aac05a34aa74b354a8e4a264a7975864a6f9ff24a336eb44a13c16a4a117e824a07ce474a04c69849f621b149ef6d0649ee266749e9097149cb1fe649cb037349a50a454994dbb9497e8ab7496af25149631dd3495faea749493c13492cd1554920125b4911807a490b118a48c22d9b48a5549248748990486b9cc54860daab4852601f484827024824e4e2480fd2eb4804f0f947f6f31247ef23c547c65c0e47a7bf1847a798f0479405e3476bf33f4747b81b473a6d9247323667472615a1471c9da147078eae47063dd546fd9cea46f9972046f3f1d646e5d29f46cfadf846bf151146b17d4546b0993046ade2ed46a5aa934691e89a4691950d4672b40a
  | 7, 20 => 0x4ebdb7684ea2fe414e9faf814e5a8cf94e58c3804e4c51614e2ff7f04e2f66ed4e2e2e584e1e8e314e0c25b64e082e7c4deb64974ddeee964dc0ef5b4dae62e54dabd0274d5733914d5415874d2efb144d297e064d2885244d20604a4d0cd3384d098e084ce70e7b4ce67cf04cdc74604cd088264cc8d41e4cc3be474cb2d9fd4ca8de6d4ca4bd904ca0b7c64c9d082d4c9b25d84c8b8f134c52f3254c49ee244c2e2dab4c2e206c4c1475e84c1021324c0426bf4bff6d424bf1bf454bb7c0614bafb81c4b7b1c284b6d7f204b550f714b465ccb4b45bfcc4b4480574b36c4a04b2460544b1336884b0cff514ae58e0c4ada370e4acc8af24ac781234ac288bf
  | 7, 21 => 0x526918bb5263997c525c7da45254da11523bf8795237fd6952368d01521c351e521a356c52090bb652084b2c51e1ba9751d04e7c51d00fb151cea8ce51bdf10351bb968e51ae9cdc51ad62e651a88ed95198072c518df11e51726d4d516ca5ba515b0c33513a3aeb512fe88d50fece0850fcb6f250fc017750d50cd45092b15450927dbd5089060c50841c1b5081680750744dd950500dc65047ee3f5047ce89500b6e92500b05b34fff27894ffb3acc4fc4320d4f9537884f8a3cb44f84e4414f7da1224f7371cc4f6674a34f63ac854f5a6fd74f5801954f47ef4c4f2308104f13682c4f0ee3c64f0a1a614ee5a50f4ee29ddf4edfca504edf553f4edab5b2
  | 7, 22 => 0x56036e0a560211a855eaa36555e3586255dcb79c55ca845455c608d755b28f38559c0bb2559679ce5593c9de55825803557784d655689785555df3b95558f8b35548030155440dc2553eb09b552e066a55204f80551057cc550f9dbf550d954955096b6b55073dee54e78c6954c0169154b6e70b54acc0f0548e179a548cc5b55466d4b054572ab854552b86544853f65431b23f540d25dc53c3a0ed539f956e539e2506539723245390ad1953756e9b535d66b75359b3fb534fdb715340037453206485531ec5da530dd69552fe543752fd234e52f219fd52e7ddef52e4699c52c9a4df52c8933f52b7116c52afc25752a9d6ab52996d675298dbaf52857735
  | 7, 23 => 0x59d9b65859d8d2e559d88ff459d2e09259a3bc60598fa5d459889564598123cc597f5d97595c2f3c5946b614594545ac5943b165592ae71e59166efa590cad6c590c42ef590861fb58fc5c9c58d6963f58c5e68058c2ef5958b5a95e58acce97589f243d5897919d588647da58832e415878686d5874c9ef58612ef15844d2dd58430f11584265bd583f965958198bc75815968857fe0e8857f89b7457f84be757f2be0f57bef3ab57b0cc4c578258d057773057576511a95732146157106ce85704e91756ff64a756f51c3656e04e1e56dfe3a156abf8c156951586568b01f55679b526565e118d56590b95565892c85646190356415b8a563a3637562ecd41
  | 7, 24 => 0x5eff89e85ecff8945ebaaa545eab043a5e9121b85e88f3ec5e6b51f15e618d395e3ff4d75e2fe9a25e2767d55e1f89135e1717b35e0f872a5e0129b55e0044cb5dfd97505ddb9e235dda24d95d9c625b5d97f1e35d6984955d4b8dda5d44ea225d24e79d5d017f515cd935075ca778a05c90af7e5c8704475c85ed635c7c04cf5c46243c5c211c895c2041cd5c0880fd5be7e2d45be34c245bc170ea5bbd4f985baf98215b9966485b6d297d5b3abc355b212d615b10def85af70c8c5aef23a75aeb2e685ae897395adffc4a5ad097475a96d7c95a785beb5a757c235a656b815a64b4d15a5f46385a24f22f5a1effc55a0aa1cf59ff29a259e4d22059dc61f4
  | 7, 25 => 0x61c2689561afa1a361a87c956184f8b4617b8c5a6175c9e86173e3f26162aa7e615f6d4f61597ca76158df8f6158d64e615474ba6145d39d6142791d614251e6610981d060f9233c60eab09f60e5b79460d6c19560d24f0f60ce7e4960a4ac59609ba710608f820d608a602b607f4507606b7518605ea918605c2bfe60431aed60299d526013f45560078b9c5ffed7895ffbf6b95ff3e53f5fe54eea5fe3ecfe5fd075295fced2ec5fcd68955fcd3a315faaa4325fa64a485f928da05f8b3a0f5f8750a85f83829a5f7401d15f66e6445f6459b65f62e6985f5fcfdb5f5776295f4bcf2f5f4a5e6d5f39deca5f29e8185f2844725f191d155f16df6a5f037e3e
  | 7, 26 => 0x658fd573657bdd566564da55655c4e5a6555e603655543fd6541f6776539ae46652df3b56526b9a264ef0a7e64e8dd8464e45e4164de24d464d9641d64c8a2d864bfcf3a64a6aa8e64a45650648f7dd66487385b6460ec2f644e15dc643f444f6438425e6423c66164154a806411780063ee85d763d0384663b72ebb63ad6c7e63aa72a8639d7a8163965c286393b88f6382fcd0638246a26354dce76310a53b62f1b6cc62d07d3662bc2e5c62adb27b62a89ff762935a98628d611b628c736e627b547b6245d4796242ae60623f17f662387252623567bb622d0e09621345a4620056ba61f71a1261eeb4f561ee159b61e6730261d95d6861d112ae61c3c403
  | 7, 27 => 0x68ec45e968e6746468e5b1bd68ddca6368bee2ec68a31cda68980686688509b668832f496862c3db684c637268377a74681a00b067f8c41b67f04f8667e6a9b267e358c867d6a2c867d1992867bd3c87679e3ab8679b211f678149ff676ecbc2676ae4a9675ebea5675290e66744b63c6742cff1673f52216730da9b6722ad0067068df56700530566e4cb6d66e04c8866e018ab66d2624066c3e65f66c18c7966c0728d669c50ed668428516678e44966759eef6673126166704cbc66694ace6658320f664bccff664606fd6641a9ce66082a9365f7ba5e65e5a9e965dc5d0165d89d5165d1941465caf14565c9429665c078d865be197f65aeeab365aea5f0
  | 7, 28 => 0x6bee9c076bcc99326bc738476babee2a6ba8875c6ba7ec8d6ba70ca76b7fb35c6b78b4ba6b73a5fb6b58ac7e6b42d3556b3dc66a6b33d05d6b2864856b1dec386b05192b6aefe1a56aed43bc6ae8dddb6ae415186ad97ffd6ad963c86accd4e26ac5f3916ac4079a6ac3948b6ac0491a6a86c4cf6a80edbd6a7bb2e16a4b76f66a35e9676a167a296a161b426a11f04e69da458569cd014369cae70769c6108669c5e6ec69c1909169be6e3d69bc6b2669b9a14269b46fdc69a27c506993e6376991695b69904ec969821e2e697758ec6974934769627b6269548d24693e3acd693c5b7b693978f96934120d69296748691849f1690ef28568ff83c268f045ad
  | 7, 29 => 0x70cd5ae470c7f62770c202eb70be612170ac39d17098f8c1707dcbb8704a6590701734246ffe82386ff9a96e6fec830e6fd9346f6fd5c76f6fc2e2136fbc097b6f9d17036f93af506f81dd546f7dddb36f6cf1286f658ee36f43ea976efcb5566ed9b1a16ed844826eacfb596eabd4e56e9fdaee6e98553f6e8e3d2d6e7d846d6e6656486e573b846e4f9af46e4a98126e3ce54c6e2ca2d66e2c414c6e04cb746df66d616df384186dc77a586da936f06d9bdf9b6d939a626d8dd8eb6d7ff96c6d72199c6d57c1b96d4935986d1832df6d15013e6d0d50876ce7882e6cd7fb416cd1684b6c9b68626c9372ab6c75251a6c6b07056c649cd26c453e1d6c0fc393
  | 7, 30 => 0x740bdf8c740b3c5273ff5c9c73d637ce73c9e2c973c8a1cc73b1119373aad7087389ab15737e297e73745ac473722950736b23c97365dee37357c994734c9f7673372e187336ca98732734957324b6a2731b148272f8eaf072e97f8b72e50f4f72df4d3a72d86db472c6c33e72bc21e472bbb5e372b32e9c72a64171727d88577275c3b8724a2c00722f623072110115720cc2bf71fe46de71ebea7c71e9a12d71e3eefb71cee00e71bccea571bad21671aff3b771afb55271ab3a6771999244717b509b71631f677160043b71541dde713cd90c7135fb6f712532d47123688a71226d2f71196b497113b27e710610ef70edda1170e8ab9670db175f70d5313b
  | 7, 31 => 0x76f85dd676e9cbec76e3013076d220ec76d0c1e376c0ec2276b7686576abcfae76a6eed2769bd9d3768fb0a3768b95547685a3e8767a2845767020b6766edfd8766a83c47668f3307665ae3b765fad72765f42f57658fb267651c5327622c1f87608af647603aaa775f83f6675f001ec75ed3d4f75d3bace75c9b77f75bace9775923e317581b5ae75766dee7573a615756f35d975618b767551f7c37538e542752dd3547526fadc7514318a750f32eb74fd9db974fb6bb774f44fdf74f0902f74e94d0974e4177e74aff63974aef28374acc50a74aa61f1749b279f74898536747d87ae74730a657450093b744606aa74391d8f74381a627419a07b74197fa6
  | 7, 32 => 0x7a451b037a41d02f7a3dd81f7a32935a7a2b3ae87a276b407a2269da7a111e9c7a083cc179d5350479ccdfd679c5731779b25cf879a9e9aa7976ef1679717365796779fb7952a44e794a75b27924bd24791d7bb7791b7b6a791876bb790cff89790b873d78fb876978f859d878ecff3a78e9170478de61bf78d90a2878bfd33b78ba1d8178b6ebe778a5067d789e7b0c788c2ff57862d689785ddb1278574b217843832f78101b43780b1c5278027237780206cc77fc92bc77f91bf477ed3bed77dbdffd77c57d5977afd3f677a4114077817eff777ab6b9776e7993775c21417754354d77478b1177455520772d50a8771e7005771e3820770c397776fb4dcb
  | 7, 33 => 0x7ddea43c7dd49f5e7dcfa4cd7dc7732a7daa94307da992dd7d95a6137d8b2de97d85caff7d7732a37d7048aa7d6e9ad67d6de05e7d5f803b7d5b202e7d5697e87d4d4e7a7d4c0a557d4a419d7d2fa8ca7d15cdf37d0f974d7cf5c12c7cf241347cd87bf27ccff87e7cbd2ffa7ca027e27c9f7e7c7c9e0aef7c85f1297c8289ae7c42fc2b7c1ebfe47c1e32fa7bf8e5d87bf1d2657bd8a2127bac4d1a7ba9e04a7b9a2b5f7b8d37d27b8acdea7b73cc8f7b62a7bf7b5f89e47b5a16757b5164137b228ff77b16567f7b0c18b17afac6a87afa0ced7acc1eb87ac9b8907ac9b1e87ab0a2ab7aade3e47aa4be5f7a88c2e67a810ceb7a7502867a5120837a45e6c3
  | 7, 34 => 0x8232e66482238d99821e180e81f9b0d781f9ab8481d98f1981d0907881bfb4ec819b4b0881957b35818cb966817150838170c2f181414c058128f3f381269611810bc5d88109194980e8b9e880d3e75480bf11f480b8c97c8081de638077f71980746573806d7f94806943d1804c502480458e7c8032d8128015343d7ff529237ff3be1a7fd996ed7fce8be67fcc48427fbe47d97fbe0c177fb49baf7f6c93bd7f5dd4017f5967617f5292427f5150ba7f4b0fa57f4040637f295a5c7f29300d7f1dbf9e7f18940b7f07d7417ee25dbc7edf668a7ec9c7b37eb814087e9f37be7e9642097e9037aa7e7089337e6c32297e4c27237e2035007de5e2f37dded190
  | 7, 35 => 0x864be22e86453eb9863395938631771086148b2b85fefde185f604e385ec6e3685e7ee4185da8f0985cb129a85c3ded685bf743b85b1d8b385a1f14d858d83d5858462f48580cb7b857aead485753428855fd6a9854f32de8535915b851ab282850d081f84e7610984d37d1284b377d684b1beab849ab670848ff2d1846f362c844bb496843f1833843e65c48428a1a984135e95840e2815840950bc83e79ad983c05fee83be51f683b31a7d83ac3348839e5a0f8394a9d483914259838cae8a83796b388369a8098351b4d6833c7e9483324e8f83079e278301a5f682fdb88e82ef84ad82e7ea2982cebde182c9e5be829961da8296f98e828ac9e38236f38f
  | 7, 36 => 0x8a7535398a66bc228a224c288a200a6c8a1656d289f3be1789eaf3ab89de612189d1a14e89cb82e589c7447a8998ffc98997b887898c341e89886a46896a347b8952d7948945ac3a8922029f89148cd3890c9ddd88cd9d7788c3bb4f88b703e688b5cdd9888fc27c888e78d4888b0dc6888486d18869664f885bec338856635b88522a64883ae864883893c98833f5518820bb4987e59f0d87b8204387b698fb87b0c24287a505d887888bea878218f18781f3e887529b2f874f8de987276c6e8715f486870c485c870affb186ebe52486e8139186e6c53d86dc7d5786db6cec86d3631f86cdb6b78697ed108670145a865fd91e865f7def864f2f86864cf5ee
  | 7, 37 => 0x8e3915568e26e5f78e032ec18de4533c8db72a9c8d8425078d792ab98d7869e68d7715518d544de38d53e0eb8d51789f8d4289378d3e72748cf52d948ce6acb38cd297818cbd4dfd8cbb13f68cb5433f8cab76628c9dbddd8c8da8b48c8d4e388c83f89b8c7b7f7b8c5fd6378c4b9b6d8c479ba88c4371148c3f0db68c2d708c8c2425958c1f086f8c11aca98be213b68bd6858c8bd60d088bbb39bc8ba1dbf28ba102998ba0f5dd8b9cfdf28b996d7d8b8379158b6e36028b55b5f88b3b80918b34a47b8b303a9c8b2f2b7f8b226ac38b0dea028afce0bc8ae435ad8adf88748ac1d3288abc8d908aba6f998aa2abe88a9de2f18a943aec8a8e52cd8a7a9db8
  | 7, 38 => 0x92427637920bde0e91f2bc1391ecb7d991d7069f91cb463b91c994b791bd45d291b813ea91b41eab91b18ab191aeb73491950952918e9dca918d6eae9180cfe591710276911b2d6991119e62910a752e910a122a90ef5e1990d212ba90c4738f908e3f9c907817869076eb639061903f903fdd5690269eb79025d6a9900fa65790013bdb8ff3586c8ff0a8ab8f98755c8f8ed6c38f8b65ae8f84fa818f6cde578f63df1e8f57c6da8f533e868f44c6c58f333a9d8f2f8aec8f171ff98f042eb78ee001eb8ed3aa658ed17aac8ecc8e8d8ec7b0ec8ec2fecb8ec048888eb3be838e9ba4088e7ef1ed8e6302838e5c42998e5910f58e40209a8e3ecefd8e3d634f
  | 7, 39 => 0x965c9589964c72dd964b8df0964369b99635998896305e109607d66b9603f29e95f134b595c7433b95c31af895be7a8b95ada8ec95a3f28195780f7095667b229559d7e49553881e954d6df6954c1bfa954a07bc9549664b9543d967952c1b279527d4eb95225003950631c194f20c5594ed445194e8795694c0d29194a5263e949fe68f94945a099492ddb294872291945db6579424117593dc1d7d93ce49b893a98caf93a3cb7a93a2254a939cf211939c8143938b73e29386fda99353153f934ff48a93384e8a93364e809309e29792fb6e8992eeee7292e53e3792df44dd92db058492cfb15a92bb609592953d88927712139276841a926e1ede925aa1b3
  | 7, 40 => 0x997eaf009976ff8e9976cbd49974a13899709f4d9950b968994e82a69946de10993f1922993d9d1e9937be1a9935f4fd990ffb6b990b316898f5fe4c98f2542098f2410d98f04ae198e9942c98e45fa298e0225f98d07cd098c6cc9598c6859298b1f23e987f28a1985d3240984429e7983b3f259839f1099832fbc798196824980f33cf97e6f80697e2ad7a97d861f897d5c50197d2aaca97c0332e97b7e58a97a57ac19797f615977abe1e976f6e70974a5a399747c874973698589736337097348f54972edb40972d70919708b4a696fce5c696f59a3b96dbefa196d72ef996d0132196b563dc96b479c9967edfc8967c8c2e967933609677bd2a966cf294
  | 7, 41 => 0x9d59a4a99d45cbc59d406c059d3f16bb9d3e8f329d1d32c69d17c1ce9d14bd429cee44459cd5fbe69ccd76fd9cc8fe499ca6bdbc9ca0aa3d9c9c72169c8fa1819c663f1e9c5935c29c1dc2e29c1719c19c14133a9c0945a09c029e899beeedbd9be9e71b9bc5abf79bab3d6d9ba312b49b9703f59b8d905f9b837b049b6f9ad19b65def89b62410c9b53b7ad9b52b2589b3429579b2dce579b0132a19af182439ae478519adbbfc79ad9e68b9ac49aaf9ac056629abf7b549abd02799ab8455a9a83c2b49a7793709a67f3379a4707359a40f7369a26f3b59a0819a499f1845d99ed80b299e6df9499dd275b99cb321b99b7a33f9994f8869985cad89984d2e8
  | 7, 42 => 0xa1c22db6a1a59527a1987d1aa16b7186a129dd9da11f1307a1197445a104f34fa1021f14a0fe9350a0e1b3dea0e18795a0cf62bea0c80ef9a0b68990a0a58af5a09e7462a093d74aa0855b69a0832b20a06ff038a06bbb55a040492fa03a73baa0264b92a01eb416a01d9d3a9ff57eba9ff231709fd6c8e39facb8849f9effc39f9d3cf39f79eb649f2debc79f1dec7a9f15113b9ed2f5449e9323839e91afe89e7077289e6a3a109e672afb9e5cb9a39e5912e49e57e0449e56811f9e5445bd9e48f74f9e33d4ec9e30964e9e102b189e0452e69dfa06719df5bdfd9deb9d439de111af9dcf7e389dc5ba499db396e69d9623759d95c7a49d70dda59d5e7247
  | 7, 43 => 0xa57de989a57850dea5592595a54da927a54714f0a508e090a505548da4d35194a4d1a43aa4cab8e3a4bc745ba4b1ae6aa4afdb60a4a32c74a4a067c7a497a2f7a48bb5f1a4626ff5a44718f9a41166f4a3f5b1bfa3f3bc78a3d7b6f4a3d38329a3be3031a3b74bbea3b4a789a3a12717a3a0eb84a39c9fa5a383bf56a375a935a3749775a35dcf08a3451d52a3427329a33be304a329c5bba3285326a317fe4ba3057808a2fbc20ca2f4105ba2ed8674a2d7920ca2ca453da2afbb17a2a93d64a2a37050a29ebe27a28e19baa28636cea2753f31a27497a3a26b9c69a2669696a241a4fda23757caa22151bea2193e41a21667e8a1f2eaa6a1e5d1eba1d1a3ae
  | 7, 44 => 0xa89dd0c9a89dbdb6a89cc5c6a89b90c0a8819eaba87be044a862bd1da8615918a84a90f6a845661fa82659f0a8255610a8157661a80c777ea7ff654da7f0afa5a7e9d052a7e3b322a7de7870a7db6d6fa7cdcf4da7c839a2a7c76049a7c6ddb5a7bd09cda78974f5a78208cba778c454a76b4f4da75d781ea750f76aa734afd7a73369e3a721479da72006eda7153f15a715035ca7070867a6f60f24a6e25e2fa6cd0fefa6ccda13a6c90998a6bee08da6b4befca697cd48a680339fa65571c8a6393c3fa6365dcfa632cacda627c35ca621bb44a620a784a5f97e97a5f1ecc4a5d19164a5ca07faa5b35314a5ae4bb6a5ad29eca591412da5903687a58febe1
  | 7, 45 => 0xac4d5c0dac25c083ac2420feac203c81ac11e4e2ac08012babfe4aababf783c4abea6f0aabc687acabb26caaab9563c4ab818331ab73006dab49c28aab48556bab2a8c67ab08f5d1aaff46a0aaf7e2b6aaf269a2aadb6b4aaacf9ddaaaadf602aaa346bbaa9ed909aa9ad99caa97029caa8ff4faaa8e9293aa82d705aa820f7faa800584aa6baa8baa687f22aa667e4aaa4ad4a5aa2c19bfaa229dbaaa0ec215aa00dfa4a9e37849a9d9cce3a9c34916a9c33428a9b8879aa9925c3da9751019a954b781a9536d8da949b0d7a93773f7a9375109a932694ba9194b6ea90b794ba90837a2a8f44276a8e5f55fa8e4332ca8e171a6a8d2e752a8d0e661a8a72a10
  | 7, 46 => 0xb06180fcb056e0f0b05587b2b041fa42b03e1077b03b1c5fb032ba74affa437caff61f58afe46badafd780a7afd5efccafd1c83bafca72fdafbbda67afad86baaf957413af8b081daf8a98efaf81315daf7e5c2daf6a54ceaf5eac3aaf552038af44da2daf3e8a8faf3327ccaf25680daf22a460af1c30bfaf085051aee08379aedd696eaedbeef0aeacd1bbaea4b1b1ae9b1d1cae955f3bae7a07f8ae530bf7ae49084eae3e4430ae3592bcae211339adfd644fadf473f8ade83b3dadd3fc14adcd7a96adc10b8badb0dd5dadade27fada685f3ad8c8e58ad875b7dad7899f8ad1760b6ad09eef0acf3c570acd3b800accd8003ac8550d0ac64da7bac5f7abb
  | 7, 47 => 0xb3b56609b3842a74b3801771b3686ebfb358107bb34d471eb34bd9ffb320141eb314d856b313de72b30da49db2ed14c8b2ec7e2bb2e7a811b2a50143b2a00218b29c2d66b2935358b292ea5eb28d8de2b2822919b27d87b3b275c1e6b274a0a9b26a3914b26a02deb247c67db23ccd8fb2274a87b2069b61b20383f1b1f47cb3b1df46c2b1d723d4b1be2af7b1b90588b1a60c98b1a461a7b1a2b464b1918fb0b1838f47b177d426b1759e84b171e621b16daea2b1598d50b1514e89b148adb3b12e82a8b1200722b110a559b10b2aa9b0efa561b0e9117db0df3a84b0dcdba1b0c810ccb0b39c0bb0a9b610b09594e4b08e6291b08687b5b07b4d3bb0701990
  | 7, 48 => 0xb7a8f6efb79c1ddcb7794bf6b76b5ca7b749d50ab731e415b7067d66b703982db6e2d1dcb6e02c80b6ddb041b6bf60f4b6bbe3b0b6b24b4fb6af85aab6a18bcdb68ad78fb67e4a96b66d64e5b66a5d36b657f013b650d6b6b645a547b63e8ff7b62da85bb62871f1b5fbe2fdb5fa75deb5e386f9b5e1844eb5d9db1ab5d6d36bb5ca4c10b5b930d7b5aa3aa8b5902909b58be5b2b58b1f69b5771718b57154edb554a760b545ff79b541de5db53cbdd6b53b688ab52b2dd0b5189ebdb5151766b4ddd1dfb4c6bad4b4bef9b9b4743d2ab4728320b46b6fb3b46a8797b45d4cd6b437329ab42d7a8ab4265a72b40d55b6b405644db3d6fdccb3d1d119b3ba5228
  | 7, 49 => 0xbb475f2cbb35131dbb2c7caabb2415dcbb067030baf8579fbaead34fbae78f97bae638f1badb5254bac6d6c8bac02397ba958e8eba6ddb7aba4fdb03ba47a138ba31cd76ba25f768ba1aaad3ba1aa519ba15a3b3ba0740abba036cdbb9fb3ed2b9f5dbe8b9dde73fb9dd9279b9d31f25b9c949d4b9c6a8d1b9a1b450b98db636b985498cb97269d6b96455b7b962521db95bf854b94ea2e4b94491b5b93a9098b933b680b9238bb6b91f90c3b9186e14b91232bfb903b5e1b8e2f0a0b8d24840b8a2641cb893c449b88ec8b7b8862f55b8852f28b862fdd0b8387008b82ebfcdb826e064b8237bb5b80decfdb80a3c48b805c774b8003a7eb7fafb32b7f07a3c
  | 7, 50 => 0xbf0f6d49bf06a14bbefb649ebef7e82dbee3277ebed07255bebf8ebabeb90e1abeb27d62beaad687be937088be83199abe6b7a3abe67867cbe5fa350be4929dbbe443450be440462be1a8f32be16890ebdca9c5bbdb59ca2bdac1226bda75b24bd96a6fabd5c6ceabd569d44bd2416a1bd16353ebd12bed1bcff855dbcfe4169bcf9ed34bcf80b4bbcf03cf9bce0ee17bcd904bbbcbd54e4bcb2ce6fbc916735bc885194bc7fb506bc60d16abc4e049dbc470dc8bc1d1430bc0e880fbbe6e79bbbe295d2bbd53ea7bbd22795bbcd479fbbccaad0bbbb2494bbb8ea9dbbb4f983bbb190d4bbaadf54bba3605bbb742655bb699cc8bb66c8b2bb49c479bb47860f
  | 7, 51 => 0xc3ad4d7bc3a6c390c39e5d8fc38ef54bc38bd864c35cbd48c31c48dac3101f35c2e0e040c2d646a3c2c63dc8c29ddb81c29c6e62c27764a1c27483e6c26d2bcec234cf75c22b236ac20e6d91c1fd94bec1f9607cc1ea6b0cc1ce592cc1bf43c7c1ba9741c1a44739c18fbe0fc18ac36bc158b17ac14db770c1499c9cc1438dfbc1413232c124aa0ac110bd6ec10c93d2c1009540c0f7c5bac0f75b3dc0ccd4c9c0c86889c0c3705dc0a7fd53c0947713c04a8d0ec035b94cc0324461c02871dec00b4860c006457ec0022139bff8de97bfdb0539bfd83e40bfc737d9bfc2fd55bfacd20abf875562bf851e63bf6e86dcbf24a393bf1a8222bf1361a9bf12365a
  | 7, 52 => 0xc7b969a6c7b58e37c779a2c7c75e4d5ec7587c2dc7433378c73fbf98c72f5381c72a8082c722c4afc716f002c7082f39c6d9a3e1c6af14d6c6a8a7a4c69e7be3c691cc83c673f56fc66c1ee5c66271bfc6607e11c6542c90c64be26fc62abf24c6278cbcc61b1e54c615d4b1c5f87b2fc5ee501dc5d82793c5d62d5ec5c7c6c5c5c2adb8c5b6146dc57caec6c576664ec56d87d6c53b428bc532c1fdc527ade6c4f17c22c4dff657c4d7be61c4cf2a05c4c331fbc4ad5f45c4a7fc5bc4a52cf7c49fb74bc49272c0c478c944c46975e9c44cb7a0c4454f72c439bb6ec4147290c406c3f6c3f229dac3f04a81c3e158adc3d8f733c3d53167c3c03851c3b29ae3
  | 7, 53 => 0xcae24f8acac93eebcabe2c2bcaa3d448ca9ce0aaca91b59aca7d110dca618691ca612311ca5b00bfca54dc08ca546425ca50ba44ca13d804ca0d48bdca06b25cc9e8e892c9d7584dc9c53735c9adb614c98b6240c9791836c96b8162c94f352fc93b598ec93615f1c91e2b73c9184316c8f8b2c0c8f6461cc8eb5145c8df3329c8de5b5ec8da031cc8c8794ec8c3eabdc8bbac56c8bad58ec89cbd39c89c9934c894367ec88a5cb4c885d86bc885a4f9c8833829c87d6749c87ceceec87c4895c8742019c86c96d2c862bc51c861da35c86053e8c85bf6e1c85246a6c82b4aa5c824f1b3c81824b5c8144c74c806908cc802f5cdc7f24ea0c7e4a5b2c7e4a317
  | 7, 54 => 0xcdba1e6ccdaffc61cd99be3ecd996f46cd919d12cd77ce1acd6d5593cd52d7cdcd4223a3cd3e5164cd330f57cd1c0604cd18a10accffafb3ccf88034ccf7e195cce6e03ecce52710cccc8a9eccc52a17ccafb531cca33bdfcc9dfe8ecc8d825fcc646e27cc5e9a47cc5ae4b1cc3ce3decc39b2e4cc399fd1cc32a41fcc2a050dcc25c430cc13a582cbf50b6acbf0d0adcbd0e45ccbcbe528cbc9f054cbc58018cbb165cdcb9af471cb916788cb914436cb8e259fcb7d8f0bcb7d4e04cb7c3922cb78ebb5cb737e99cb67b8dccb5012d4cb2b88cdcb29ceebcb27669fcb1fb996cb1ddc02cb113012cb097f00cb00e285cafc3a61caf5ba38caf2fa45caf206f4
  | 7, 55 => 0xd2451f34d242598fd227a095d20a21c3d1f4f67fd1d8792cd1cce4d6d1c97d5ad1c4b600d1bac628d1967357d195e9f8d16ca0bed149f4dfd130e37ad10ff778d10eeb0ed0f86a60d0e32412d0dcc7b2d0db5dfbd0aa9ba2d0a87135d09cd622d094225ed087aa70d0818527d074ce2bd0253acdd01d5aded008a737d00843b7d000bef7cffea0e3cff609b7cfe2396fcfbaf8aacfa45b40cf82d8c4cf73c5f6cf63d030cf51d7becf4f55c6cf39e507cf32d20bcf1da463cee27a34ced1c92ccea83e58ce9afe59ce9aa75cce9708dece6b0b63ce4ad0efce4004d0ce2cc21cce07748ecdfeaeb3cdefb0f9cde9f7c0cde1c0decdd100f8cdc6324ccdc18071
  | 7, 56 => 0xd55f19ced5348835d52c7513d5240cb0d5220327d509cd6ed5080b7bd5068498d5018c0ed4fd8888d4ed8537d4dfb9a3d4da15bed4cf7ac7d4cd4329d4b264a8d4965e36d4902dd5d48ce960d4767f3fd44c56e1d441c802d43a869fd42939e3d40806fed3fcff7dd3df7f59d3d3e2c2d3d218a7d3c3992ad3b44c3bd3ace227d39eec29d39cc05ad395b018d395a937d38cd556d388e184d3809b9dd36dccc9d36d52f2d36c2b26d35e178cd35d4250d3571d07d3488b73d34656f1d340dee4d338bdb8d32ec631d328d626d31e59f0d3162c9fd305e4a5d2dbcc80d2d8a8ffd2d82b2fd2d5e35ad2d4b27bd2d448e3d2a6e32cd29a875cd28c47b6d2818fff
  | 7, 57 => 0xd8c3bfbfd8b7b395d8afa00ad88dcbbed882a03bd87cf77dd874624dd8681368d8513566d8192466d813239dd801a91bd7eadc89d7e602f2d7ce6965d7cd8151d7ad4458d7ac8b44d7a2db09d7899138d78489b0d781ac3ed752da5ad73f0427d734ab98d71e836ad719f753d71460e3d70c4d89d705a2a9d6fdf150d6faf2c0d6e2b88bd6e1497fd6d828a2d6a72bddd6a70273d69eb6ddd6951e9fd68c982fd6827ea1d67e6aedd657f8c2d649cf56d64364a9d640e871d63d492cd61a4d78d61a1439d611a401d5ffa939d5f97cd5d5f4e3d1d5e6dcbdd5cf0959d5c81200d5b41e40d5acfaebd5a5c189d5968aa2d57fac65d57f7a4cd56d5a11d5652269
  | 7, 58 => 0xdc8a2f22dc6418d6dc56894adc564442dc46d9ccdc41ce71dc215cd9dc15be7adc0d573ddbff3966dbf3d042dbaf2eaadbaaaeb5db9b881cdb94eee6db8537eadb7824f2db73afb5db600044db5e2443db3dab48db27b5cbdb24685edb17f248db11496ddaf02c62dae3d806dad3c4a1dacbece6dab1896fdaaf4034daac2617daa0a737da91d7eada8ef517da894ae3da6a6212da61dd2cda3fafebda38631bda1242a2da017639d9e0ee8ed9dbfdc0d9cfab6dd9c9b650d9c9159dd9c677fdd9b89b17d9b07ceed98f9349d978b7bfd9757ed3d95bb36bd95b6233d95402cdd9487087d93d87e6d92afb90d91c77c5d90a0e73d8f1293dd8efac19d8c77043
  | 7, 59 => 0xdffb16f0dfd3ab2bdfd0b776dfd0a4c9dfbfc015dfb96348dfb41a88dfb23614df99d6a4df85cadedf831e66df831af8df76cc13df6ad04adf4f26fbdf36b9c4df1c9f79df138139df10be02df0bc77bdef9a8cddeef912ddee561b0deba2771dea768b3de977dc7de94f8cede859216de6d3adade5eb96ade51811ade510c9cde4dbcd2de49630fde2d6931de2d1585de29c0e1de1706d8de165839ddf86865ddf8560cdda5b14cdd8d2398dd8c0646dd7d567fdd4e071edd4c907edd47265cdd40adfddd3b4b0add338440dd32f182dd28cce4dd266498dd16c6afdd1246badd06e3d7dcee374fdce3cb68dccf3521dcbab869dc9f67b7dc8fc509dc8a999f
  | 7, 60 => 0xe3fb0dd6e3efa859e3dceab3e39ceb44e38f2d78e38406a3e37f5dabe35ee4dde3247725e31de3dee31c1bb0e3106e12e30df211e2fd77ace2d452cfe2c7fed3e2c54410e2c4d993e2b96760e2a94d28e29557f5e2765726e27552aee25821fce2547f24e244b55ee23a18e3e2314fc8e22293eee220fcb9e2159932e2120072e20f9826e1f74cd8e1eb8469e1e80fc0e1b40182e199c4cce19503d1e17cf3aae162ce29e1560784e1360107e127581ae10fd572e0e4ad7be0e275e3e0c595e2e0c368d8e0b0c46fe0addcd6e0a70444e09db100e098fd30e08177dde080e652e0756c61e065c2a8e05f7f71e057fc0ce04d6edde04c5b18e02e78d6e016a831
  | 7, 61 => 0xe7f1941ae7f13eace7deeac6e7db55e2e7d59d89e7d1f441e7bd6f55e7bd0851e7baf5ffe7ab17aae7965932e779e136e77516cae76a35cfe74840b9e72b167be70aea85e6ed781be6d96460e6ce78c0e6c57e21e6b6f618e6a36ebde67edfd6e67ed2fee6717ec0e67125ffe6653cdde657861ae6538932e6334511e626c786e61a8922e60cef6ae5fe02dee5f37bbee5f2c308e5e52102e59d96b3e59b1104e542f83be53ea0c6e5325c74e525fd7ae51c37cde5159907e5116fb3e50cd6afe4b92357e4ae95b3e4ad08b7e4a90531e4a7316be4a63fcce4966ad9e46f7636e4629d61e45fffa1e44e104ce43bc7c0e4386609e42f31a7e42d1ab6e41f2a5b
  | 7, 62 => 0xeb7e1f2aeb5ab24eeb4e489feb406b8feb3306c5eb1daaa6eb17e31beb06b059eb06566deaa78c21eaa5f6f1ea8f881aea78fc31ea78812eea5edef2ea5d0618ea4eddffea2c176dea28cd83ea23b2a9ea18ce6ce9fc7f78e9f807e5e9ea32a0e9e08265e9d791d3e9c5a1ace9bf9601e9a9cac8e9a59219e9840b59e97e79a2e97494e8e964c3aee95e0499e9598926e940a7a9e93d90ece9358f1ce935373ae92c9223e9060583e8f6de26e8f3d50ae8eb87c7e8e13f4fe8d90fade8cf8ba4e8cb42f1e8c88060e8c4691de8bab8e2e8adb9a5e8a202a5e8846ae6e881f5cbe869473ce8688851e85a7ff3e84c21e0e834cda7e834313ee8227d93e818f2fa
  | 7, 63 => 0xeef3d63deedf3b29eed3b2c9eeb49d42eea663e9ee9d7182ee700fd1ee60f2f9ee60f0d1ee599796ee42fa70ee352a56ee21ebdbee12c54dee0db41cee018772edfb11d3edebcf4ceddbee4ded8594b5ed7b3b92ed6d562ced678808ed5fa32aed57df0ded48fcc8ed19c6f9ed115675ed105b43ed100ba2ecf983c7ecf958ccecf6989eecdf00e9ecdb261cecb2cd62ecaefd5deca9c9afeca61c17eca2cb5dec91d1aaec9042d2ec6e31e0ec569da0ec4ffe10ec41d777ec39337dec309f4aec20b13cec180b64ec15bfe8ec089689ec027d90ebf106b5ebd12393ebb7ac4eebaa9873eb9e1ad9eb9e1840eb9cb511eb9a23a6eb897956eb86a882eb84c763
  | 7, 64 => 0xf1ce1097f1a4b920f197d5e2f1970112f1784439f170600af147f2cff144cee6f136cbbdf1204d12f11cb99bf1175549f105a9a5f10495e5f100029ef0f464fbf0f370eaf0e56584f0c49457f0bf50fff0baa43ff0b02351f09af7c6f0974175f08d501ff083cb7ef07522b8f073beb3f0640af3f0604d76f04f03a7f04df3e5f047ce9cf041e202f0335d8bf02ec572f02d76b9f0296f4deffa4072eff618bdeff24528efe3fa0fefe034e8efd8c5f9efcf3ea7efc51ce8efc034feefbef722ef9bda90ef95be8def7db586ef673c94ef66b6a7ef5f9731ef5ebb5def57b8faef520e25ef489e5fef488b4cef3bb4dcef335fc1ef2c4c96ef24f7c7eefd0343
  | 7, 65 => 0xf5b4f1e4f59c783ef5887efdf585ad9ef581bfe3f58012f0f573c6caf517e2e5f4fbad49f4ee3618f4ea1d6ff4cb7685f4b893baf4b303e2f4a72289f4a423e9f49f418ef4938c9ef483fd22f480ef67f4764a9ef469dc77f4349880f4081177f3efb15ff3caa704f3c0de67f3b9f9faf3b4d4c2f3ae568df3a8a818f3a7c95ff381bf2af381ac17f3733036f36f8d69f36cd955f367d1f7f34213f5f334163ef32da28df32a4c71f30ca066f308f56bf2d7cacef2d49e06f2d2cf3cf2c5148df2c266d1f2a8dc51f28246c2f280ddebf27e1026f25261f5f2397debf22a60bcf21bf636f21939acf2155286f1fbf69bf1f149a6f1e0b911f1dd36eef1ce8c09
  | 7, 66 => 0xf9102a64f8ec24adf8e11619f8da7667f8d9e37ef8d86259f8cfeda0f8c4e5c0f8c2d593f873e697f8677c43f8552553f848f742f843ccbef83c1c2af82e5cddf82d5c05f82530ccf821a1bdf81aa65df81404faf7ff041bf7d9adb1f7d4ff49f7cbe76cf7c46fa3f7c02808f7bd89f7f7bb4c96f7b9db9ff7ab9a5ff7a8b911f79cbb55f7813a1af7778d82f75bd154f75b5b94f75585e8f750f02af747f5b3f72e3071f71c89e9f708134df6f4ac3ff6d2d1aff6cfb816f6c5ab2df6a9cb55f6a8283ff67021e0f657570af6551701f6452549f644db99f642186cf635a2a4f62cdb18f62a5c7ff6267893f6076e1cf5ed84a4f5e05daef5dbf51af5c605cb
  | 7, 67 => 0xfc3bbf7bfc27dba3fc021a49fbe8ec30fbce720afbc7ad2efbc25430fbc1bc8dfbbf07a5fbadfa39fba0428cfb945e59fb8133adfb717172fb5bab6cfb44d1fbfb3e6e67fb3e4a8ffb3af9c0fb32252bfb31eed1fb2abd33fb26440dfb208967fb155584faf40275fada0db9fad792e2fad3ffe0facfb439fabea793fab766defaa5b738fa9e9b60fa93988afa9321d7fa882781fa4e962dfa4e432ffa3ddd05fa2fd5f9fa1d55e6fa09d96dfa0187f4f9ff7b2ff9fa5aa8f9f779d9f9f0e2f7f9e090e5f9d8abb5f9cd2f8cf9c44b15f9b38880f9b08f47f9a5f583f995f4e2f98e31daf97762a1f963b424f9611aa0f9554771f92dd199f92563e0f922e49b
  | 7, 68 => 0xffb58b28ffb3f673ff94fd93ff945926ff8bb191ff86fb6aff86098aff6fbe98ff6bb1a7ff57afedff4ad4d5ff46578cff4308e9ff3d1588ff213a97ff04bbedfef2921bfef1b8c2fee319e4fedd3cb7feb74b0afe9bb05efe8c40d3fe7f2f72fe7e7e7afe770e46fe69f639fe541571fe236c5afe1daa88fe19b549fe03d2ecfdf36211fdf0164bfdeaed64fde93906fde91a7ffdb82a02fdb3f8dffd90ee05fd8afa16fd87d69ffd862b7efd6ada13fd676c26fd59b047fd521bd5fd3e78bffd3ce5b2fd253f61fd20b0cdfd1d7c3cfd1304b1fd03f230fcef1659fcecae0dfcc3aa8ffcae170efca7398bfca2a957fc8bca0cfc73cc8dfc60efa6fc457a4b
  | 7, 69 => 0xffff0634ffdb729fffbc9c1d
  | 8, 0 => 0x11c9fc5911b6e00f116ebe31116093e11106cdc710eee49c10bcd6ce10af5719109989db108a8de8106602d20f970d4b0f1faec60f1b3b410ecd7e060e9d356b0e9187990e62c7b30db3a33c0d4c5b2b0d359d660d2c2e290cc838990c5bdf350c4e26000bedd9ed0b8daa5b0b8d2fd30b8bbf6b0b15b6280b0c603f0aeb16150a9f6c030a3f153309efeca509c8d28f09bdaa1609ab8b680907828d08cb2a3508bba70d088c92c207f908f707f0d02407e6419707a3890607852a5a076954520766c93f07540f0806d33f7406940e5505c078cc05a02dba0544cdf604be9b5d0499b2c1042f79cb0402104d03e5727602c7e1c6020fff7e01c0cf2f01737d88
  | 8, 1 => 0x1f2e01ed1f28e87e1f1e75001eb180c41dbf2e791da0f8bb1d43fbd41d291e511d22f2e51c91f0b51c8d2d2f1c3bd1d81c1160c61c02e4e51bbdd2ab1b9b06e31ada2b1e1ad3e37a1a52295d1a507ec01a4426601a3039c419edd2a919e4b47719b15e6819959b0d196926bf194d07b41917953718bc18ae18b98c20189246be180f157b1803566017c02815178028051773f9151742223f17416487172f574316ed244d16c885cc169f5cd9167ebc1d15571efa14f312d414c25be7147be17a147387c8144456111439cce414352eb413ec0a33133606d9131d3b5412fd05a512d88d1712b5374512a036a6126f593f126ac74e122bc8a911f546a611ecc407
  | 8, 2 => 0x3354954532db8bcc32c6a5cf3265f799321505a531b30d7c315f0dca30d6b1693092a0e2307f0a6530797d6f3069bd2d30452eee30161e8c2ff00c9c2f5de1ce2f21b87a2f1583e82ee5f83b2e0528a32df05a092dbb214e2d5cd03e2ceb381e2c8c60822c7046ec2c33b3742bf8d6b72b61f5292b5379482b3ed3972ad2a9b42aa950482a9cb8fe2a5066c52a430c7b2a339e29292e66d9292c0d972900b4f728f2496d28a5bcb427a4a978278193422595651925029ba3249d63ef249231972418c6f523d4986c23937e85236bac932358f6eb22f2b390226d9e5f2232fccd21d460ea212bd53220c3fe2c2085ba6f2039fdd71feab86f1f96edc61f505e56
  | 8, 3 => 0x440fed9243cfd02243cb072843a4cbbe436b49e54307780a42ed440f42a809fe41a234a6417604ab4167ad0c414c634940fa384240f62fdf40d74b5b409f8ab4409e34a43ff1a89f3fd242ec3f643da43f521ef63f1911403eb72f933e8587753e28af7c3e0800243da3a9703da141243d9f9c853d9cd9ed3d7b1e3a3d41059b3d0bb5b13d084ce73ce83b323cc117773c8ae61d3c79d3023c5cd0913b8c25f93b6b92a33aa5adab3a9cdd1a3a4a87f93a1aa6c239143076387f886f386dc6753860df7e382614fb37c16493372ddac836252ae836209e1535db239335d7bc1835a8333935982e953578c84e3544324d34dfdb9934bca48e33c0c9003387c5c4
  | 8, 4 => 0x561e30b355fdc57d55e7a0d6555e780a552f3dc754bb116253fc1e2653d943355370575c533d435d532569085320648552d41b9452c6dafb52b2351452652dd551bfab7251a2f1b5516466395123e01950ba5f8b509f8ca3509cfade504acca55046c4424fed6a864fc5f4ae4f85907a4f4e6d214f1c75a54f01e97c4ed13bb34de98c734d7943df4d2e4be94cfebf194cae6cf64c8d80f44c50a0f34c11abda4be20cd84b51ab274b0d46544a93910d4a258bc54a0c99e049c137dd497b091348bfad1f48be36e948a30f48479295b9477294e64749554c470ecdb246d9577146cd9c5046a9804d45d1eda14541e848452bb7f6443935d2443331984411bffa
  | 8, 5 => 0x6a0e5a806999900369904ec9690b818468f8c50e68d663c768b3dea4689750756874221a685bd80f682054d9679e3ab8679b211f67360e8c6716b47367108e52655e0be1655be55d64bb1a68644d1520643af6726438425e63ff7f4763e020e463d8096f63a0070f630363cc62a89ff76288740161d112ae61b0ce8d619f6a4561696dac6162aa7e6131850560c081b760965ffb60364b426013f4555fecffb25fb6eb3b5ebd6c475e9121b85e4e7aea5dfdbd4f5db7a25f5c5597f65bff01595bf8a09c5b8a9b545b7badac5b1760205a9a33625a910ab55a4482815a24f22f59bf3e13595bb8d458652e3d57f3a3ab57c4634856cff38d56a65876562852a0
  | 8, 6 => 0x7af98ef17ac3e1087ac297f57a98c0657a5ac6337a51c3047a076bf279fc07f67985c0977937382478e4f5a278ba6f2e780e408476e1ad9c76b73a47768bc9317673e45e7663a7c6764d3db5764401fc75b7bbb075a337077596bf2d759045d87584e273752759ff74e1c74f742c1b037414985b73eac0f873be14ec739f2b397357372d7278be207106087970f1504670e422b07082196870227bd67011161a700149d46fef2b266f36b6b86f321f156f1f7e7a6ee55b736ea16f056e3ca8b56d16df326ce0bd3b6cd46e566cb455396bf5ec266bf2d3266be3cd786bbf6b7e6b3d020a6af4746f6aeac5db6ad542766a866f276a75398c6a314b076a20792e
  | 8, 7 => 0x8ca877188c5ba5cf8c53b6888b9a7c8c8b3625d88ac1d32889e954c889941c668969c355895dd9a18911bc2488f2ca4188c8f8608889de68881c49d687ec3b4887abe57287a846248726336286bb2776868841c1861a5c8185cf5b4385b3ccb185a3bc0f859d96c6857f3777851f22be851ab28284d2c175848b98f384135e9584013fe783b6b8fb83b31a7d836a9b7e824f20f6824ebd768201726981c9528381a2fbbd8128f3f38124f5e781127705810644fc80e1781880b18522804dee4d80067e947fdfe9057f2d59fd7f1e4fa97ed5e67c7e67abc27dd7bdf57dc3c7c37da1ea0a7d57e2b57d475c447c1b05047bdc910e7b9abeb87b7c8fb07b436789
  | 8, 8 => 0x9bed4a379bea8a5f9bca85189ba44aeb9b87d20b9b4c7f429b237b579b0132a19a8d182a99f9d8c3999e3acc99661cd89914f27f98fd6fd79839f57d979476b89790a9e0977c745d97181da9964369b9960bbbd995cb9afe95b97c5095a70165958aec45956af0e495546bd09542aab1950b53529504611494ffe11f94dbd1b49492ddb29477c9879452b81d9406f9df93a06ffc93080b4c92e1305c92a93537928a0576923c767591ffdd0791c994b791bd45d2917f8e9791360aec90943691903af60b902d5b0c8fd39d578f9730f68f95124e8f6f46a38f0252678eebbd0c8e349d828e3118c78dcbb1a98dbf9f568d8425078d4f66ca8d29a2818d021491
  | 8, 9 => 0xaf359018af0a244eae6ff2a8ae08364cad7136f2ad70b361ad1f9a1cad052152acd99b96ac94bceeaba7945fab8e1314ab7128a0aa70fe3daa6baa8ba92e1f67a906a98fa8fdcabba8f48ae1a89dd0c9a88b9f08a888922ba84de7dba7de7870a7787976a7420870a70cc526a6ea9da8a660e085a64e8b36a61c3eeda5fb4e81a5ef21d7a5b35314a57263d1a54f6f2aa54e664ba4ef5610a4c9dd97a4c92733a4c8c081a45bcc45a3bebdf8a28ac186a240ba31a203df1fa1ad3066a185d949a156df12a0bdc985a022680c9f57d0349f36c9de9ef0436e9ee8568d9de491ff9ddb52d89dc6e8679d717a869d3b975e9cee05e09c6b500d9c4dfd449c26fc24
  | 8, 10 => 0xc2afbfe3c2157f87c1ad5ec7c18ac36bc169a7a0c1522335c11b76cfc0edcc81c088584ac060a091c026c9e4c02126d4c016ba9bc001045bbfde371dbfd6d0e9bfa320febf75efa6be769f18bd880469bd541193bd15572dba7a062eba427f45ba322c81ba11faf3b9fc0058b9c192a0b9a45e1db981579cb96ac126b9653685b93140c9b8db3bf4b806c79fb800f691b7f96484b7f0e2c8b7acf0edb772dcf2b75d58fdb750509fb6e02c80b6df5327b6b375dab5f481dbb5e0fc76b57d0e0db53fb63ab523cd87b51da5ecb49043bcb41a71fab3ef6d88b1f1f8aeb19e29acb1914e94b1838f47b0fdc4c9b0bd8805b0b06ff8b0316723aff87daeaf8e44b8
  | 8, 11 => 0xd676da41d647465fd60dee68d5be2d13d58f793dd5053b33d48d31c6d45050ead428db12d42445edd4034cd6d3f99519d3f12e28d3ba0645d358ca24d304bc80d2c7c583d271ba71d23eabb7d16613ead118e234d111535ad0bc3a17cf7791e2cef2f817cedaf033ceb7c1d8ce63f497ce16f6e3cde6a237cd9702facd578ecfcca5cfb7cc3ce3decb78c448cb41d630cb151971cad7f953cab0ad57ca965058ca93785dca5896e9ca1e5d15c9d17411c9ad816cc972257ac92fe007c88323f1c77d5d96c753aa54c6dc9e7ac6579413c638f60bc5af49adc58557c3c5742e9cc5547d17c5164b1ec4c41b66c48f09f6c47d69b0c3827a75c33bcbb0c3254894
  | 8, 12 => 0xe9acf2e2e9a9cac8e9877a69e98254f0e8f3ed30e78c552be7311744e6fe5703e6c3db03e6a45857e6918e0be66acd38e6527f1ce62388c3e6044e4be5f93c5de5685c65e5563db7e5116fb3e4ee680be4e004dee45de151e3cc9162e3a3bb46e3412cc1e286305de27df1c3e1f09bdde1edd638e183f5d5e0b0bd65e061e7bde042b81ddf1b03fddefad26fde2570bcddce86eeddb2f137dd659b15dce9ce0ddc497b37dc06615adb9c4d56db7c6105db08c38bdae1e332dadd5957dac958abdabcacbbda288db6da067d68da025fd3d99ad6ebd992242bd963f390d80e38fad80bd091d7cf11d9d7c3a15ed7a6873cd7a32b09d753c3f4d749a837d6dad02a
  | 8, 13 => 0xf8ec2452f8d80eccf80adb2cf8037aa5f7af6be0f7a272fef78cfa2ef779aaaaf75ba0adf6b22f67f6b00b97f64eeb66f63e7977f5bb619bf4da989ff4c886ecf4643038f45693a4f452118af42e45c1f36e4cfcf29f8f19f29bf981f26d989ff24622c7f2084b3af1dccc71f198da04f179c596f0715766f071128bf029aa86efb5a3deef7f27d4ef2e9b0fef073491eeeb9e09eecba126eeca28f2eeb98278ee9b0dd6ee18b783edacebaced6973f8ed070007ed03ec8bece124ddecc677f9ec85e6b5ec663512ec58a0dbec4ae460ec361648ec35abcbec01c0ebebe13684ebc575f6eb7d2b56eb406b8feacf38b1eac36ef1ea3d5493ea36d74ae9e3dfc4
  | 8, 14 => 0xfffdfc59ff89d50dff652815ff257e59ff123350ff0a3806feeb374ffee73185fe7f2f72fe09dc14fcd4c3e5fc4e4806fc3c9b70fc19ae89fabb6945fab21684fa359d84f9ee12aff98cef47f96b12aa
  | 9, 0 => 0xfe971ab2f9554771f61649e1eab44034c708d5a6c68acfd0c43bc065c0a94172b40748eeb158ad0fa4234630a0e187959437159c8ff96af68302b3d677cbd18269904ec94e31041e46d9577144efaef63d084ce73ba453601957081117a485a0167ebc1d0566de44
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1aa2800c6040020549140c0b82ac19282a0000014511093020000020880404000000000002c006a28884981000c55310530100312280046040046544324c013264804032000001a53105301e2312a620a80000001083048180040a88849810018c41402301000000000000e000005032480c008a10a60982a5584424024020000082192407c953016415000000000000002001503048530500302a2212604951610900900b92c620a0320000189511093028ca28a21928011563109311005aac48a0032010000000084104
  | 1 => 0x10a2a2126040053016414c04006c82c82984800000000000ce4b1882804801c1651053250000020a922818163594414c9400000000000420dc965105325000000000005082001815310530100000000000100060454424c08000000007083000d541406309001aa4280c613895254c4150000000000608850018c424c43010030aa48a060485560c9415000004aa12011817255832505400001306a80c61200000000284183cca20a64a00000c9515093000000040a0a41200000000000292a64a0a012000018915109302
  | 2 => 0x8480c40400000020188043cc4a9882a00000000000610e0022a84988602000010500880712a0a9882a0000000000801064aa32648048000006944424c0800002086090576440058414008a9928480c80095610c9009001326482c80a000010551109302000000018a20c00000000084100000298829008010d454843090010a6480c6000016109008c08000d0a88498100085511093024e8040b192800000014031483400c48a0031817254c2050540000132a221260400000002044113264804092002550532402400
  | 3 => 0x30284a1a612000001640480502c4a9882a001058953105400000000000000c00001442448080000212011008004153105301a4ab064a0a800000008142480800ca20262986800000000000062b288299280000000020488073864a0a012007058953105400000000101c4020012454424c092ac2992012000018152450302c4b2882992800000000032440c00c48a04098100109454c430100034a48a0604000014442480b92c620a42a007610532402400c2ab064a0a800004550d210c2400001a8849010018c41406301
  | 4 => 0xa09884020032515214c00000000c011010018953105300000000000000600000510088180000000010850000045406201e2b12a620a800000000000003800c2212051810000050509201000000000001a0051544424c083cac19282a00001415150930020ab064a0a801416510532500000a602c8298060594414c940000182a620a60200000c40088072aca20a64a000008552450302000000000c2080061109008c08000012a03100a158953105400000008a00c4020063105018c00000000064885000c942412300
  | 5 => 0x84a0a40400001010188000003014071800000015109202000008298840200000c901880000c428a80980001944140e300000002a81c40200414c9008c00000020203100801853240630000000000000020060509038c00004080c091800000053109201000008280441200414c5008c00000002c4090100194414c93000020264882600000008101880800ac1928298000101504c93000000c0b2026000003816414c00000000c051010000030509201000008490a4040001816324c000040a98829800000053101201
  | 6 => 0x28aa22026000003816404c000064804031800000040406209001aa8a80c61200000000184080082a88649800000000806209001920b21260000000000184280062804031800000010505201002320301c6000032549414c00000021205101000000590520900000a221a40200254c9008c0000c4a0a011800000035006201001920b2026000000109008808000008207100800850181230000000408a04040031544324c00004082c8298000000204122020000042a0a41200001050388040000212621008018432412300
  | 7 => 0x8280c40000354c9104c0000000140310100101324853000000003014400002054d414c00000008203100800002540220d000000301c40000454c9104c00004081c0918000099510c930000000848924040021544324c00000010209100000d901812309001920302460000000d5028824000002c849010000021406209000000301c4020060544324c00000000000004800000000000f00000a0a0a402002154c414c000000188091008000051481202000000000c2120000148414824000018a031008018142406300
  | 8 => 0x1928280460000504c9424c0000000000708500059058c930000000030244040051016324c00000000001082800005110920100000420044120050540414c00000001407101000002040620000282809926000036416414c00000021a62100801050588130000212a21926000000016424804000020a051048000052450202000000302441200000003044180000108091048004102812300000344081c6000000144304804000301c091800004110012300002320b20a6000050501314c0000ca192031800000001812200
  | 9 => 0x829024120045441100c000000004091010000a0381230000000629884020000144204824000021a0310480000424412020000086908412004140a038c0000c620a0518000000000c510d000000020221a000009100882800a610282980000004040a209000000b19240000000d501880800000000308180000454c420100000010244120001816204c00000001c09100800000280220200000409884040002816414c00000022a4090480000000021030000000102206000014d0188080000000010808000021450202
  | 10 => 0x192848826000042541324c00000010207101001013140630000000a0908412000000201880000629920318000184454c9300000008a90841200000414148240000212091008000602812300000000101441200000810188240064a12011800000043402209000000b1884020000109038804000000c0510480000310062020028a0b1926000032485008c000000202629068018435481300000006a80c4120002816404c00000020a011010000015002202000000b20a4020031505324c0000a0a02429800000042412200
  | 11 => 0x5024404000010901882400c4282829800000053505201001924282460000001454248040000202421048018d4140a30000000050244120000000310404000022a031000000002812200000002a0244040000101038804008aa88649800018532412300000000100c4040000041010808000020a609008018845441300000000b20a40000001150188080000082031048019543406309000002a02440000000060488040080992031800000000000002000000b20241200000c5008834000020a20900800c50080a300
  | 12 => 0x1b2428246000000806048c00000020a849010018141402300001aa4a80c61200000410488080064a0a429800001a324123000019242882600000010d02882400c2a120318000085504c93000000042814412000008110482400001880510100002058c93000000000014206000010d0088040000212869048000010402202000040702460000204d5018c2400000aa051048000014006202002324281c6000000109018804000020a03104800001400a202000006080c4020006941424c0000a682c82980000c900812300
  | 13 => 0x208244020000000424408008280403180000c950485300000006201c4020010402018c00000d28864980001814144030000000428244120061141324c00008098a05180000004100220000000a0a124040000014424808000020a03101000000280e200000008481c4040000002028808000000082880800000004010a0010a64a0a6000000002048800000018a01100800c500812300000b20b2026000010505008c0000000000108680000515012010020a0101c6000000041204808000d10209180000000010910d
  | 14 => 0xb18a41a0041485008c00000012a07100800c5058c93000010a0101c60000464c5008c0000a0a9a84980000004244120100232648046000000000048404004c8040918000000215092020000080a12402000010d214824000010201101000003440620b00232a2902600000001501880800000a8071010019541481300003188a90a6000032509018c0000002020110100000250062090032a8299260000000c541483400caa02629800018432402300000008a19240000000410288240000290209010000004806202
  | 15 => 0x6282441a000010902882400c2a020318000000404c5201000006482440000324c5048c00000010a011010010532441300002320b202600000014442482400001020910480105504c9300002022081c6000000095008808004aa0a0118000145510c93000000405024600000000a0188240042804031800014143509309000002080c40400000000484340064a8282980000004540a20900082a22026000061501038c00000002803100000d90180a30900000a0908404000010921082400000000308080101058c9300
  | 16 => 0x31a82992600000010d104824008a8040318000181314813000020a6a9026000046402018c0000c0a0a4098000000424c520d00000a0a1241200000c104880400a2a0a6098000000424c420200000a4a024120000050008808000021a40904801191040e30000202a21926000041402028c00000100c07180000001041220900000a0a0a4120010501018c0000829920318000041324063000000080988402000014440480400c099203180000004140a20200000208144040005414018c00000019282100000d500806309
  | 17 => 0x1320100c600000000600880400c290203180000410081230000000a6a124000062505038c0000a4a988298000081414c5300001aa8080c6120061501028c0000c6a8284980000004240220900000a0a084020051505204c00008482c649800014405909302001322081c6000040485018c0000000000508100000424c12010000000004204000010d42482400ca99220980000d505006309000b20a00c6000036481018c0000002828490000000000000100023220880600000010142480800c298203180001012140e300
  | 18 => 0x1b220814600000001401880800c6a2a0318480085058c930000000000802040000145424800008c88205180000580590d30900000420144120063105008c00008a99203180000020180a30000000820144000000115018824008a98a03180000002540620000000a000c4040035440018c24000028a849010000010450202000040b20a6000000016204824004098a0318000000100062000000084804400000080a038c00008088205180001010180e300000000101c4040063145404c0000c299201180000003040e201
  | 19 => 0x18a030146000000006038808006482c8298000000510c92000018a0b20a600004040a038c00008298a05180000002050d20900000a6a024020063505008c0000c0a888498000101514c9300000000a81c4020010540414c0000648820918000181324123000000040a0a4040056481414c0000001826210080000214022090032a809926000063149414c00000028a409048008500812300000000010a2120041416324c00002082c6498000141058c9300001b2428046000063115104c00002002c209800000021484209
  | 20 => 0x20a0301c6000010406038c00004098a091800004141481300001028281c6000020441038c00000018a8290080099104123000020a2081c60000650c9104c000000202429048000043406201000000b0824000032416214c000000192849000000000084109003028281c6000060509314c0000a0a98829800000021406200001926280460000404d5214c00006c9020918000000305052010018a0b2026000036441048c00008ca826498000085454c930000000620044040040406028c0000a482c8298000195414c1300
  | 21 => 0x10a0301c600006150d018c00008c992031800018550509300002026498a6000010505100c000040a2a6298000000000000050020a4281c6000063105214c000020a886498000141510c93000020aa29026000046485008c00008a8820318000000140812020030a4081c6000000004048808000002c421048008141406300000008200c4000042545324c0000209020318000000511012090022a8480c6000031416204c00006280c0918000000500062000000040a084000026416404c000000024011010000045481202
  | 22 => 0x22a6a90260000464c5028c00000018a0710080149515013000022a4080c6000010416404c000000102209010000005885200000008681c4020041406028c0000a282c80980000410180a300002026a80c6120020406038c00002082c82980000c50281230000000829084120041441028c000000182809008018c50505300001aa4080c612001040a038c0000a082c8298000000001051090030282814600000010110480400649aa42980000000000610f00000428244040036545204c0000002020310100000058c5200
  | 23 => 0x2320301460000000c510483400002928290480000515012090028a829926000032545404c00006498a429800018520412300002326a90260000001093148040000102809048004153105300000008480c4000045416324c00002080c0918000000014042020022aa29026000065501214c00000010a03101000850590130000102208246000000109038800000018a0910080105514c930000000a400a404001040e048c00000020a03100800c9424c53000010a0b20a60000000812108240000202051010018142441300
  | 24 => 0x1882040000115304800000001c09100000004140e20000000000822040000002038800000000084880800004040e200000004098a40000000c940480000000004088100000001051020000064a0a4000000095008800000000020880800003548120000000a2a0240000000004344240000000808808000041440200000008298a40000000c9214800000022a40900000000008110900000000242040000000434404000000405100000000000e10100000829924000000000244408004281c0918000119514c9300
  | 25 => 0x1822020000000104424000022a629000000040481200000000010a204000000042442400000002808100000514c9200000000000c21600001051048240000202201000000041485200000000018a2020000016434824000018240900000003148120000000628144000000081414800000010a091000000000012109000004281c40000000c9008800000020205100000002040e200000006290a400000010d028800000010a0110000000414c1200000006280c40000000000184000000000020810000041402200
  | 26 => 0x6a90a4000000041008800000021264900000003040a2000000000004212000000004840000000820310000000058812000000000014216000010520480000000a80110000000000c910200000809924000000095008824000000007081800004144120000000a020a4000000115104800000028886904800005310520000000a6a024000000145204800000020220900000003244120000000a0992400000010d0088000000282829000000000101109000006498a40000000000284240000182031000000045402200
  | 27 => 0x208804020000016404800000020a20100800005250520000000a4a0240000000000384340000028031048000015002209000008090240400000004044000000280829008000035406201000000b212400000010d32480000000000708100000414c5201000002080440200000811048000000182209000000031412200000008090a40000000c104880000000008488000000454c9200000000009221200000150188000000082071000000045402201000000000421600001152148000000082201000000045402209
  | 28 => 0xa80c4120000041048800000020201100800001500220100000808044120000000410404000000042081000000000610d000006a88240000000003144080000202409048000050105209000000000a2020000000144408000029262900000005150d209000002081440000000400488000000202609000000000009102000006498240000001413148000000080031048000000104100000008288041200000d5018800000008003100800005350520000000002022040000105028800000018a209000000045440200
  | 29 => 0x42000000000038400000000008881000004244120000000a2212400000004100882400000004088580000404c5200000000a80c4020000014018804000021a0310000000434852000000040a1a4000000000304408000010a2090000000000491020000080804400000010d100824000020a4290480000254412000000084880402000014440480000002928690480000100122090000062804400000010d10480000000800910080000100062020000080982402000004110082400002828690480000424c5200
  | 30 => 0x4010900000000802020000000314400000000060880000000008110000000001922000000000100400000000042880000000010d10000000000822000000095018824000018242900000004044020900000808804020000000014408000021280901000000000a10000000a090a40000000950188080000202209048000000105100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x80b02004040010040c0080f038080000d02c0c0180802c0a018090200701805010030040200400
  | 4, 1 => 0x120440c00001
  | 5, 0 => 0xa4000a02705426094140902303c2203c210801f0780f0740b0241c06c1a0640a060170581505013
  | 5, 1 => 0x104400fc290f81f0f43c0ec070e812048390e037094360d4340cc320c4300bc2e0b42c0ac1f0a800
  | 5, 2 => 0x1044e1144d0a43603c33130300804b0484a024430d8490f4480d04703c16118451103b0b44308042
  | 5, 3 => 0x13c0413c58104570ec1304017158550ec540a42814c521143d0305111c2c1404f0d0160400f0a417
  | 5, 4 => 0xb03618c36188621846017c5d054490ec4f178540005d01040170100a45b03c510e8071681a0bc59
  | 5, 5 => 0x1b0671ac3c16c220e8360ec5d150450a4121a84a1a4141a05219c660e809194560b83001c0f1905b
  | 5, 6 => 0x1ac321c4441c07016c6f0580f1744f0d03d1b8000141907c451a8521106b1b44a014691746411030
  | 5, 7 => 0x16479048531e03d144770a40403c39148761d4740b44103c73050720807003c561b83601c0507c47
  | 5, 8 => 0x2c372004d1887d1c06601c6c03c60014331fc701907e1f4051f07b174340482015833134171e86c
  | 5, 9 => 0x110521f40922c122282c064890b488044870782a0240f21809214700246b2107002c1420c822041e
  | 5, 10 => 0xa867240490502513c140f07d08c7023c6a2383f16c8d080491902a230000e85b218671f41e0fc25
  | 5, 11 => 0xdc2d040920647d038050280f03c290f8210289424c581fc45248910280f08834114412186b1b845
  | 5, 12 => 0x264430e8980a40b1282513c4d0a4320444d0580f0a46c0a87b1a80a03c3325c96028120e89501c6e
  | 5, 13 => 0x860a8480a416248321009a
  | 6, 0 => 0x2c4a92c09b2bcae2b4ac2acaa2689c2a4222a0a7298a52904d28ca22844f2807427c9e03c9d2709b
  | 6, 1 => 0x1d033318c5310c3308c1134c02fcbe0a4662f41a2f0bb2e8b9274b81ec4d2dc0f2d8b52d0b30d4b2
  | 6, 2 => 0x3701b2b4db0cc66368d9360d7358d503c0f350d3348d1340cf1ecce17ccd260cc32cca250c9320c7
  | 6, 3 => 0x17c4d3b4ec3accf3a8e9270791a87b3a03339ce61bce5390e3388e1380df378262781b13cdd0b44f
  | 6, 4 => 0x1d0ff03cfe3f4fc27cfb3e8ed3e4f83dc0f03c4d160f63d4aa3289b3d0333ccf23c4f03bcc017cee
  | 6, 5 => 0x43ca74390d430b342c5f058ea1990a31d090d508000930f507419052dcc44100f134b340d0240500
  | 6, 6 => 0x1f82d135201ed1d47c4d478f84751c2c91b28c764690b465183c80f45d16455142b113449111f910
  | 6, 7 => 0x4a9294a0aa49cbc03d26494a549037278c148c72068121092203d212610e06cd224c6f2c47b2b4b7
  | 6, 8 => 0x35d351c87b4d09b1f933344e04c9314c0fd3749c4bd2e2850c4b52c364870cce91ecc62592b3cc99
  | 6, 9 => 0x4e4ac1853f2cd3e03c4d3d4eb4f4983bd0d4ed3c2ccc04313b03d3a4e4b93a9384a47b088c74dd36
  | 6, 10 => 0x41d0503c9e51d4617c725154439ca350d285089f17c9a214ac504e92049c2b07b500e82cca6498c0
  | 6, 11 => 0x3c8ca1d14e4a14d31535531164cc740ccdf410ed08c1a4410a52d4a1d12e1e5492146613458520a6
  | 6, 12 => 0x574dc3955c56cb70b53f56959134d256157558b106c2217cbc5555420cc454d525449a5414f46899
  | 6, 13 => 0x3d6708c7b598121f932501574c0854a94f59526539640891e58d621340f17c79585601c92e57d5e
  | 6, 14 => 0x5b16b0dd111f96a2bd4e548795a50a0ccac0cc855609c5685f24d0c3b49c3ac9b1352c400a137968
  | 6, 15 => 0x8d0a2b0984f175300ac300855d14a50cd01c973098663289c5c80f0cd715c16f3e56e340262cd6d
  | 6, 16 => 0x3d060cd805fd7e4b0660b57d5f17b40c22160b65e8233c45f518c25e5645e14e5dcbc1609c5d963
  | 6, 17 => 0x3c374b8b513d2f62588199121a92e06d863ed0003c581998728d863b5726158460d824106660479
  | 6, 18 => 0x134664613c1354a1698f5945a0d4a90cc99639511796a6198d51d8c4b95403cb73ad8b5618a03c16
  | 6, 19 => 0x5a99a3e1995619827d4e65d964d49c0f00f4b195651933dc4d069160c588549171ec792959264590
  | 6, 20 => 0x441142150a598376105e5c45a4309b5900f67c666781b4684f2359d1352f45cf567135460e92bd9b
  | 6, 21 => 0x99301609c69d73271a66947b6909a214b302c0f5d9a3689884b9a14149f458fc6800f6800f4f0c0
  | 6, 22 => 0x235b32149f6c86617d806c5b06bc336b8be6b4666b11b2f1ab2e9064acd26a9a93a9a84e94703d1c
  | 6, 23 => 0x328985511b284335a88a42866554d003c166e17f6dd295bcad2283c209b64b8e50dd126d43c499b4
  | 6, 24 => 0xdc863a47b2b19006cc02f8ac03dc12ddc03c5bf6f82d4b4856f5bc2709b6edba26433249b90b422
  | 6, 25 => 0x72dca0cdc90dc3c7210e3f09f1c9bb0cd2c049352a5c7719c528d00388222f164619c4549c37091c
  | 6, 26 => 0x739cd2296a4005f03ced4111b0cc66270ed2f0ac5404d1c9641ed58234747316649d2d5b466134aa
  | 6, 27 => 0x5d0b5755d43944d6844d639d3370b8435d2538f71f87b5b84d5f5d1235d073cc121433108cb4f52e
  | 6, 28 => 0x450222d4992b5dd5909c27ddc6258076dda1353810893705d976183668ea75ceb701d64710d5ac09
  | 6, 29 => 0x689c1e45a5e5e449de36e4aa7893d395e121de039ddf1988a6e1a5634fc088ed6d98563485521de
  | 6, 30 => 0x1d0227b1ab328ef5e5c4531eb470857a91c7a4ac7a0ed5fde71a84f774c00cd847998d619e54b822
  | 6, 31 => 0x28cc10cc667cd0e5dd2e7c8667290a7c5f07bd6e2b00f1d9ee251c7324bc2d5c07b49c2a4b6098cc
  | 6, 32 => 0x2d5fc340f7229fb7e943135a33a8b0470cc2b1f95ad030593c7e1f77d83c6912e001f57d10d17885
  | 6, 33 => 0x1609b0dc9b1350c8107a2d53d27da130603809121e6014bc66800dd7fc7b5f44d12c2d7f8fb7f586
  | 6, 34 => 0x780665bd4851e0e45d244d1f5835a0830ca82e0a8256f199140a47b822075d2068140f75cea438ac
  | 6, 35 => 0x236144709c03c4d84d755d00f84a1106ddd296102b53d2596b261966bd3526c1b83cd8270bc199bf
  | 6, 36 => 0x7c06f34a180ce17858bc4eca903cf34b8b6854ca7c93a2b14d5980f1ec0f3090c721994e09b46922
  | 6, 37 => 0x388eb3a8c668ccc5acea0c4168761c0592e5621b7dc663f44d2cc316e0c25fcc486a1919a070ddf0
  | 6, 38 => 0x88e222b147690997600f4b466198dd886205bd0e6811d2f15787c7b8450c878667f5291d13031d6f
  | 6, 39 => 0x8e27294aa8996e35d3b2d625784ea08d2e1344f270cc0888503ceb891c46e1f2069182b0f03b49f
  | 6, 40 => 0x7c96a69d338b4728b0228acd142cfb8a9860dce403e29026284312f2cd2e338c06ba0d1983577576
  | 6, 41 => 0x16a328c56626a3013d1b03c660cc4d8bddd2684f26a2e4399180d2e0cc333f5433397d2620f270a9
  | 6, 42 => 0x7c9723b4e90257d51e070b45e2de1a8d572338986b88113634198098cd0a3090008c331356b539f1
  | 6, 43 => 0x8f1431340f448263d0cc2f23b1e46a3aa138e8c23cc162b2398e2375bd65875588d8315694721566
  | 6, 44 => 0x1345f5a97913a45710799107690c1a4e64246db63acb70ce4158d33900fd8fe3e4b8ca08a3d5c84e
  | 6, 45 => 0x3c9863ecce3a5343a91b2d5e73a0dc5e8eb1fa0e924c92de482d4b3328221350c2ce472b2467109c
  | 6, 46 => 0x66066940ac90d225ed347c0ad19a4f6b80f7d87493a4d6ae4c92d6f7a874928d413c855bcc00c53f
  | 6, 47 => 0x3e41b43da354a5795a55198317c4662602648a319500f94e17949dd5bd729441603c4f4607e41986
  | 6, 48 => 0x9765c6b65b96a14538bc5c8c217e593184f92dae9600f418bc2cd3b8a85a0f81a62d5603e163384d
  | 6, 49 => 0x40262134ca2b5066107b42a3f13c4f340335ccac93572330bc83d129846111a6097c261999097965
  | 6, 50 => 0x679230692962246710663e2679804d9985e4c4d103e44958339942d27d693292e9900f5212c68263
  | 6, 51 => 0x301180dd648b24a694660ce4b0dc7227de32b04f4b0ac03e693a89f3280f3aa0e9a10d869f53acce
  | 6, 52 => 0xf1dd3d00f7880f429cb4bc169b17b0f66b10cbc614662e0ee2289a3297f198850b4229a8332a564
  | 6, 53 => 0x3d0d3dc4d9c0091eca3435c40257642a6f1347e33d8d5ce6e370be17cbc3e0ba6adcd9b654600b5
  | 6, 54 => 0x9d92d46166120661ee75329af970d09d0335adbb53a171358b4c8769cd646216a21672261aa9c4e9
  | 6, 55 => 0x3b64a1e57278e12438a92cd141613d12e7a2160f400e90694e83e614717f9e4f21989c294e99e277
  | 6, 56 => 0x1a8740402203c7e6110c329d49f5482b05f40d7f50c66404c4568d15346672a7c03cd00ccf79ec5f
  | 6, 57 => 0xa0dd503e8208df67c4a5490e27c84d13a814b88517ca92f18870680228229fcb767a330f0619f822
  | 6, 58 => 0x32a88935003915521563a1ca57d980a1a7d26caa40d86214b395a6b379335ed55a153a3b4b8a116f
  | 6, 59 => 0xa0ceb2140f1d90a62d9a03cca140330ce8984858781c4448ad1347b32c2203ccf6d92903c4d199dd
  | 6, 60 => 0x7bcf53b45860e66338cf838a7975ab4d27a3bd5383df07091c28cf22d4f826a17308ca26a8a16275
  | 6, 61 => 0x3d47088e943c94520ed160612f06653d355c80f9f68f2a68e4050392e8da3101a2c9b2bda255cac
  | 6, 62 => 0x7c84b1346a6ca9481cd07280f7584d26cf867a9308977430ea17e92309d30593d4147e6269163e90
  | 6, 63 => 0xce567547b1c894a620f4c074135c15c8b139d5b21490a5e968668208c1b53ca25394e19a9530866
  | 6, 64 => 0x8104d3accf03c667c80fa70334bdb632e1b9de6187cdaa6c742729a16964a666d4a4ea03dfb19a07
  | 6, 65 => 0xa913e3e2a32e80f6c4e90c6a28d10aa845e216a0a7c1b261864385835c33a78ca1ed293c69d13cce
  | 6, 66 => 0x3eea9300ef09809899f22cd662711c9992f03c76345aaaa0ce1bd0b402a7386a6a94e92d5961e4be
  | 6, 67 => 0x2c04f4a5f51e6ae1994f43d6b1a84d7bc6f40688456ad7520703c1bab0ac4b498aad0eaa81b048f4
  | 6, 68 => 0xac6b0abd0c288665e964268ac6b898136ad801040c54e088ea388b8134790685f6fc16852920dc2d
  | 6, 69 => 0x8e607134374798303d4e471c45910dacd0c2789c43074048e23c945216b2059183e0c43054f0ce07
  | 6, 70 => 0xadcb313eb64e5661c8b3ad5eb3387e13d79532b41ec313a60c88c0f310163a90981cd809a0f75566
  | 6, 71 => 0x3d0c9723d0cc584b89d5c8d7419471345e4c0a3ae05a068cf4a4ce0bd860cd8b429472688536476
  | 6, 72 => 0xaf4ca4ba319bda41f9f2af2bb631d83b67dae8c43d0ac03d03a513e5ca111d00f51ab9a88e7568ca
  | 6, 73 => 0x4c837ae1882f2c24649b51c1212def3a2c180c5e4b80f4f00930056b00efafebe31155ac12f06c5c
  | 6, 74 => 0x6c66b18d62a86603c092d4aa438a30dc851e46650ec59584f878cc1fac4279372d5eb5a82d3a6c3
  | 6, 75 => 0x6a9ba45ae81d54b213151cd85ed1e545c4b1ea21ecb35911c434a33c94f0594e539642f0c16a90c
  | 6, 76 => 0x2d485b2ab50ccca5dc33ad10c50d736cec981d4303d794884d2b416972775bc4d0dc1b331bb03c4d
  | 6, 77 => 0x2cd5b28c965d2d050ca96612e1618ca866643ecf7eece400e7312cd74c8246cb3ac136366cc5becb
  | 6, 78 => 0x4015b7424d7941b954aaaf40f19a534e9725916b0b433271dd13ed256189b45486209a1bd3b6187e
  | 6, 79 => 0x34d25276d85689c3a51d7965c774c24a2d78c6d6b54b81f8853b2d4b4d3b1984e3b50c1686651c23
  | 6, 80 => 0x1991b7753b20433371802ce8319996b652e1796f1bd734ba0f2643c9497b2780f2f0334398539474
  | 6, 81 => 0x68b5199c45d44d184ac858eb4729b4c60350edb2505f6459896d515a9183085e53c855a8b3b690a
  | 6, 82 => 0x108b02fc4d0cdf27d94a4e0823a6dc1e56b168ac2a8be13d432b0bc5fd3e5c8ba5920703c9f1ecad
  | 6, 83 => 0x44ae1426e047d47b7c870ccc1561981d09cb7ad22057b2a8ea4b874598ebb74f81987b01c332cc29
  | 6, 84 => 0x27ee45a9d4026e35685f2e1826943c1686651cedb88b50997f6105e475644b86f954b34b83c2f033
  | 6, 85 => 0x4a42954cbc0c0e3162e61984d5900f2b60f468124a4e5134a4734bc59812700d3b95a11987b3ddfb
  | 6, 86 => 0x2712e6184d0f2ea5f8d09f566ba43c2b0aa28d7aba1018f89b4505f0906f024939300f03ee743837
  | 6, 87 => 0xbb55dbb13767189260098a937435002dc7b6e5bb108b3bac3331936a2535214cc428ac1d0e91e45a
  | 6, 88 => 0x16887bc68d0b4d05a8850257fbc031a8584590ac394ed6248129aef46de4bb986460855994ab349a
  | 6, 89 => 0x2f54e304872e53b2f0ca618b77002d6623e03c0903cb31345f4ddb33a84f848bc2d1852f2f24406a
  | 6, 90 => 0x6085f13ee74a12e098afbd03d068be32ca5858d228d4751cc5534aa2e84d922504496b5ccc0bce92
  | 6, 91 => 0x8cceda6cc4394a137df03a5a43785a6949c2f2f0a852d2742661898bd8aa27cb3299355caf585138
  | 6, 92 => 0xa842277458315533040f03e4a61a0fbe5a53c8af0b67e08809be0ca17ef7998f51612e0f09326c0f
  | 6, 93 => 0x3a6ffbf8fc592570c50551d0fbf6fc9f55728c85ab6fb199014cafa1ecda1816420833214d2bc04f
  | 6, 94 => 0x3a872c081a7dc5f2f0a06e51819a0b4db01a498d4d700b94af
  | 7, 0 => 0x6b57ac2ce37587e24d2138f0a2a8335db091680f3a7040262dc2022a4707c18b313d75c1704c0c79
  | 7, 1 => 0x75b14368bac4f12c45d61ec0f8ae2b0cf10c3dea26de1369e53695a9f0d63730e36a2bc356a7870c
  | 7, 2 => 0x2940fc71d6c15be1ec0fc6f1a1ef0ab60ba5dcbec6474c6093894312fb178ecbac5893c531524e2b
  | 7, 3 => 0xc9529c1f24c8f088b2910cc7bc88da0cf042cd215df21c81fbc5718c7dad5931d784dac131ec7574
  | 7, 4 => 0xc440f485aa68074cad64ca92f1ef291e4b30cf2875ac0a44336b5d61ef278af0fc60b30c72624f0d
  | 7, 5 => 0xcd0edc0f332cf075927cccb043c5ad03e2bcc7302d72f0f32ec39aac35e196d214ae6c2cf2d1ef2c
  | 7, 6 => 0xcf73cc6729cee90c3f193a70d6b719c55d60ccf7cea2a0cf396fb3832b38cdf36c51d6c1cf18af35
  | 7, 7 => 0xb21e103cb3d112fd0f42649a0591ad4033240022cab3ed07406f964cff1b24f0a9f22d569bec233e
  | 7, 8 => 0x65a2b403474a41a6587413f10c44be474e9a4314c5729c64dad1921d156624ec86b4da6fb191ef3a
  | 7, 9 => 0xd334b2f96bc171cd2b442cf426b71a2eb0859169c674996c3cc4f115d90d8ae8c787482ce6745306
  | 7, 10 => 0x96f3b0cf15c65bed43224b84dc2ce963c4f34196d3f06c814e2cf4e2cf4d9f1ad535e503cda784da
  | 7, 11 => 0xd5964caf558aec8d533f8af065d711543197870ed4e5e10b52ca30306dd6d1304c47191ef510c474
  | 7, 12 => 0xd61be9492378757c6118d3b14d162d3687b21f42c14f74874e59b19c19ad99c85cb317c37142bcfb
  | 7, 13 => 0xc342d1bd86cf9aa3fc93cb71c6ab5a9f12fd647bc8c0fc30adc77407ee2b3b4090cf29c817603d5a
  | 7, 14 => 0x6fb0d8ace94bf5f451aac675ed744d16b5c19b0a0b52d32b42ccc85539be99c4f4875b2073a9422b
  | 7, 15 => 0x5af39d18f11ef3a03c3308833d8716ce9ad477077870a8af3dcf36081b291ee7c4872c0887496cd8
  | 7, 16 => 0x2fb1985d339230494093ce44f24f63c5033b212f6b44fbab0dc41ad08a25d887bcd72ec1f2a4ac74
  | 7, 17 => 0x5131ec39769405ec231508b1ac4b44c271a5d4ffc18936f9008b42dc562b1d1aa4c33b6f81ac3745
  | 7, 18 => 0x3a73fc4f66308936b70bc70b3c57292cd2f0cf1816320d95adc80e961b0d8af6429493d2b2ac1c98
  | 7, 19 => 0xbcdd603c93cbc7b8af398b76c36a7c24f6bb61a05936ac1de1da5fb03cda1ec94c6368d4367c904f
  | 7, 20 => 0x895ad092e0cc81495ad48734cbb336fa95dbb6d7ef0dc403cd567c1ec99c11e5c5f07c5694d7921
  | 7, 21 => 0xdc3533fce9b200fdbcbe7587bd667c795be2e8eb78564c8cdac3340c572c08950c1dbe6f87e39d5a
  | 7, 22 => 0xc49218b4749f1be9f0d0d2f3e2cd645d277368c24bf33dcb5e5d35b24f5c8acbe088f14bdaadc705
  | 7, 23 => 0xcd0aca4c4dd71899f7426373b222bc6f2dc1f113a70b784b37ef29d196b36934c1026c4f1542f3f
  | 7, 24 => 0x38f071ef528b5be485642ccdac377803e2b5d9ea3600fc2afcd090a51703198e970b77dda34d31ad
  | 7, 25 => 0x8b39b05646fac84bcb35db2a4cf4424f7bde87b99f072cf1cc1b158b70440312d3717de71b590e1
  | 7, 26 => 0x38f18d34e9c8c9356809310370df6651cbad2b3bb940f16134262c8439ad5db7c4a52f1edbe5d9f5
  | 7, 27 => 0xd72024f2edf70b089b0da27c2e8da0ce93c647bc55e1b60310df293c409d3c932bf685d8afc3b07
  | 7, 28 => 0x6f964dfb057ecc2caf21e00740cd1b2cdaac3547dff6ad1564df8aa784332fb2c48705c34338adbe
  | 7, 29 => 0xc1f15cb939c6dad36b3ccd0b3c470d38dbec20332bd72cbdd6c3b21e0cf7cf976e08e975b6d99f81
  | 7, 30 => 0x6cd215930624d661ef0409a252ce9363cdc5adbee0f1bc3349e1085568da38f623fde1c5dfbb0348
  | 7, 31 => 0x96f86c6dd66fa2d2cd5a06b0845385c8cda6a8bed4da0438aa6fb3ad807b0cce90cf2c3637224d53
  | 7, 32 => 0xdce8c7ee67c0c5ed807ba430328f29cecd89e27cc11bec4b5a3edfb758333af198af15e1f331d340
  | 7, 33 => 0x3696409b33c4ce9b2164c83534b809e0a4889422485be4d0b5d6cf15ad74697186fb2a1ece9451e1
  | 7, 34 => 0x8b728487896fa67dfb19c7164e222b484e908b09a471c4870e8ad75db333db30413cda6a9bec2e5b
  | 7, 35 => 0xdc71c1ef3f2ccb319b68c64e36b4bacbb1ba30b32eb8ad3cda5d72cd247b5d8e90b748c13195d89b
  | 7, 36 => 0xd7f05c178e7876ad141a1fb2e2fb621d1aa6330cc3b2e56b8dba8baa4f0de307be2e7cc772858f19
  | 7, 37 => 0xe4329e3c1bc55643df44d7a7cb1b0e75b28c3704cbd768b49338cf7c873bc6437214b36f8b375943
  | 7, 38 => 0x59372da62d8300f786c8cb514ca625c8a473c4e90b719d272ec90b3d1164d5b61e0b3b2640f3ff48
  | 7, 39 => 0xc2964bcce96b5332ff58401be4522b08a2bcc7868b70d7847b45361dec9b50dd659022c247b3df5b
  | 7, 40 => 0xa4514d0667d496442b0e8b5a0c0cb36fb3c1ec93ccc336970484f9146cb35d40f3735b51c33e0dbe
  | 7, 41 => 0xc68e92f8dad3175c7722ae09b2e89bb844fc4893c23203a47e4bcb30cf924875396f42ce30d26667
  | 7, 42 => 0x9f07bc20e3db719c11e1c0f941ef6c24f19cbf3d2ab52c71476ab930cd64c5771ceac803f1f5d719
  | 7, 43 => 0x3c62bc567c51f285fc666fa2bda0e34cd0a1d2c82e89bda329dc575c6c7ee000f1d0378b422ca65b
  | 7, 44 => 0x36a2d3a40fe0b15c672e8b43c2fb2d758e3d89adc89ad6955a2eb979f3962170a87a7cc512be5521
  | 7, 45 => 0x5db6154c93088dac70bac367ce3833089e19f315c73994030937384484f74bc7b4c30d6f893e60e3
  | 7, 46 => 0x265b6fb28e6b083731b78792e18990dce34ff05b2143cbe2de0b29d8647c296b485182f8b359099
  | 7, 47 => 0xc34fb0cc2236b4c9f32ec3744450a5d87031ecda5af53593047855324f0d6b7282d62bc806f1d33f
  | 7, 48 => 0x8b38c55ade77441fb441ec933dc9b8af9c894f70cf45c70b308b7ec979b3a75b3a70d0cf2e7ec5a
  | 7, 49 => 0x428932cdaac71aa591be46175a4d5a8af19c203328c33c7493099be5433ae0d6b54b0d474fbc735f
  | 7, 50 => 0xc7f1a5939ed93457870ad14b32f964c85146b5fb4cc5e4e0264a73f75b28db0b32ea914532e78711
  | 7, 51 => 0x949e15d71cc8290c13284cc22da37e4bb48e834ce7f296f83338f3842ac8784ebc6c7b4bc3c1bf5d
  | 7, 52 => 0xd09d61eec8c13820cc5f6f87bca1b04027c1e5ad0893de5d219f1663dcf19f2e53fc7b08b49d605a
  | 7, 53 => 0xc53191edb08aca39f1e12cce98ad00e3ac8590b37c83759175d1384a43163df56e0975d15adc222b
  | 7, 54 => 0x69437d97446fb15e0b5b0f269c54e90dd66ba43c03ce3ced6bdf0cad870dc36c8a430496b2e5d96b
  | 7, 55 => 0xc107459304e8b089f0e95af0dd43119f164c439ed90f7d980f7862bc7f1c178daaa319ae3a16b55a
  | 7, 56 => 0x6b54e91f19e6a2b45325895f96b4fbd60d6e8f2cd70741d1e12cf6c5bcff2cf2a9f0fb85cb3c116b
  | 7, 57 => 0x75b5fd849308b2e24c9b38c740cf9ddf80996f6e8af117ec74c600f2cc33c404dc70b375b4c0c7a4
  | 7, 58 => 0x7a92fc6706c2397cb1d66fb597eed86fb845907bd0a905d90e59074619e13a754d3b113ef44d8514
  | 7, 59 => 0xdb30d9f3665bc7b1d342e0f39199e1c13114ad2f08b5d4d00fc65e12972e8b62bdf30dccf3bdf8ff
  | 7, 60 => 0x591d65d130ca1b04a54e9f07b2cde54912bc1893d427cc513ddfb0d61898bdb19680da205aae9761
  | 7, 61 => 0x59303cfc934631f4037b3c70ad5b06593820f32dc63292b52130b19c35ad03c4de985f8ac33d1b21
  | 7, 62 => 0x5ace9a430d6b704df31913c4fd8022c307bc34b34c3a7c1f04c24225c9e1c9c7b26f0e75b8e5db2a
  | 7, 63 => 0x4374ad57483a707e6da524f6b695bed1347dfb2a3a758590da402fdc7f19c1c9b3a73b2172a5db0d
  | 7, 64 => 0xea7194cf2c7856f6c1769f0b3cfc2dd312d36b14e6a7cc192fc10b3ce7036b62bc54b3ea0938aa25
  | 7, 65 => 0xceb157ef2bccf151d150c572103f822ea251ef1c42a2bcecd0ca914680fbda3626180f6b70e7ecc4
  | 7, 66 => 0xca093088335ac74d6cb5cd3ab2cd6b590932cce92bde14873fc54e99f033ce4e39224aea950e5cbe
  | 7, 67 => 0xcc8536b42cb899c37ad96f840cd1d0cd24591ad54037c9721e5f2a7c90a1ef07eb0d85354ec7572
  | 7, 68 => 0x51c932a80f4bb84e30fb1ef7c5922ddf9be0cf3f6c0f7c347be0b1175a2b1ede13c70769719ccf7e
  | 7, 69 => 0xd8f336f92f8ad74ebb15d6f211ed63d8a8c6c3035af156fb043c7616fac83927c486c81ed5ac6e2b
  | 7, 70 => 0x593b1df8e9c17b00cc09df8266c342d61002d51d36b6a453423b37a401e151f44c2baf0dde10cf07
  | 7, 71 => 0x895aed549bed0e36fb6b5920bc3707caa2b4d2c8e0bb336976d4fb221782c105fc73403687b43a2b
  | 7, 72 => 0x3a575787862074cdef3f5af28c47075db4c1d31b4bb8cc66916b744c6d4703cba6fb154862b2cf58
  | 7, 73 => 0x1d38ccef156943326d25eab486abaa03c934cf196c0da08b44cb90e0cc74cc9be08b837ef42edbb5
  | 7, 74 => 0x6b72adf00fc74fbc556fcab721ecdac5782cb03338c9b1ec990cce9e3f143ef04e0921e474cc24f7
  | 7, 75 => 0xdc921d09ad8af1dcfb65088c292250cb362c20e3369beca9758965b4847b8adfbc3423c867c17e25
  | 7, 76 => 0x485d6d87b7758f1429e1368ed24f53c65a5c57a7d422bd5b15ccf82ec114df881df87b3683120707
  | 7, 77 => 0x94093548dad6de1590f1c7799dba2ddff1b6b704ccdd68afb8cf56bc0ce9c365bd0cfbd4d33c10f1
  | 7, 78 => 0xc83074035984f1cea8dac1c9b7d5751ede1eccb35d31aa81473af58401be3b69059353dcf15484e3
  | 7, 79 => 0xed47236964c577ac3b3b3c46fccf049f30edc6c85d9ae24cda6a8e9d4c37c1121da36113daac0fb9
  | 7, 80 => 0xc1325c57a21ef443a0b39f133cddbed9704ca74c7845a5db7b38f2894bafc26c803c33c44ba42cda
  | 7, 81 => 0xc57486b49bdad21d61438ae913a753c10dac746a13de1eaac8c3b58400dcd409bcbbba591ad38d63
  | 7, 82 => 0x3277c24f611d022c75755d8da0cf248b7405d8da785ad2e95ac670a8b733d7f47c34f7eef838af1b
  | 7, 83 => 0x6fa25c55a50c547d332c26c5e5876559308ef30de64be2633f369b075a7cc34bae18dadcf22db831
  | 7, 84 => 0x5af382cde10cf8e13ba25ac7b59b16d649b7861103c72d42c8451640b5aa785ea06b7ecc74ce0b38
  | 7, 85 => 0xca3afe34b34e4dad138bdb879c21648b50a0cfaccfcf15d0853a74175ba75d9e11ed47cf320484b3
  | 7, 86 => 0xd08dac2715cf7568acfb3a4da1d175ecc0fd302d2bc9bd130dc88f98b422cb185d55242cc9bd4d64
  | 7, 87 => 0x56b449f315c99525db04025bee7b680f26f1d0e96f8f7e0f03ef4dad677fc64e3c956f75921088e9
  | 7, 88 => 0x6a9ea26d7ee4b989f10a5f32dc35bec65b048422dc62d24faf13f094bce36f8ffef900ed67c08b38
  | 7, 89 => 0xd6bbfc6d146802636b3b363530b742d935de084fdf82238f2c6b564d4f0e96f201d1b16c3049f05f
  | 7, 90 => 0x1ec935d9be0984fdfbc05ad0a6fa2d4fcbac4023d30f746347df82361b54eed2d1e40fd4f8245009
  | 7, 91 => 0x8e2a28f9843585c67446b56442a258b44d8b62bee1215ac26c65648ace9d85adcbb435d87bc11a5
  | 7, 92 => 0x8b42224c9bc20da3ef193acd0dfb40d10e3c48332656b758da3ed14461bee035fc3b151698e91d0a
  | 7, 93 => 0xcd225e2d14d7b1dc0f0deb0f1ec5745db2a0f22b24fa70df1c8ad52c61d6c134c78738c6d5203c26
  | 7, 94 => 0x75b066f94dd137b5ade15d38f5d755e3837b230d3b707d105ac2b8dee1fbc83716b56b2cec87ec09
  | 7, 95 => 0xc547450d77c2326dfb424bcb3e0f64d76c83a62bc534c73b0e785e13685ec13166fa2d8ac37c3552
  | 7, 96 => 0x66b08c10f76fb66c347b69747a467c1d1756f9ea59133024f147757f07145927c38f6b948e96b72e
  | 7, 97 => 0x8b7656b49840164cd12f24d6494b7c6c05e6a67c58e7c2f9be03de18ace338f158b62bd331d2eb68
  | 7, 98 => 0x59392590311ef1124c749f2ea1690a0cf50c43329422d38ced59319484daae382a432d28dad59291
  | 7, 99 => 0xf08e3cab0659058134e9a433fd98dac61a55af9ee2009cf8f1c8b19b65b796e2bceb5b451d6e9f50
  | 7, 100 => 0xd6304403617af0a1ef1959339ee13d5db262cf5ba476ec1f431fba289714b2033f0c1ac0f33e3f0a
  | 7, 101 => 0xc5322cee173430d0dd725d759e8b08d6f156b7201ed216581a3ee2b1a9e17ef5c265645907b3a47b
  | 7, 102 => 0xd30da2eba738e2bc816de3fafd0b5acccadbcdfbc65be0f00fdaf0d6830dc2a7c1cb03204b324f0d
  | 7, 103 => 0x484852cec8c956fc4d64369337ef26dfa250245ae106fc732ccd5be06fb2c58be0dd7438c99c571d
  | 7, 104 => 0xceda03c761d75538ac2dc43282654dc6dd296dbece691c6604c1cdcc344f78707569769f22beab47
  | 7, 105 => 0xa40f71349b26f144cf0d5d2c8d01aaeb12f4295a19983cf9bec212f03dd6c29a5485ea1d37a6b4b5
  | 7, 106 => 0x21706eed0a7d576b20b375ac8c56520cda5c2964ba81a1ecfb6b75840315ce8b317b0f3a5ad7847b
  | 7, 107 => 0xd13ac09858c1a90cab1ce0b2a1edd624dad03f39786c826f93025adc0a2a434e35af2a434938aa7c
  | 7, 108 => 0x4290d0c753d21635c8c2ee24a8ad0b21704784b3d1d213439ec28330cf4fd0dbe894dacfc1ac7e91
  | 7, 109 => 0x6fac8c81e1c812e3a4fb7ef53ca08599dd65d964695ad08b1ac3b4c6b56bd272bc4fc426c4f0cf1a
  | 7, 110 => 0x24dadccec878433bcf1a0cf396fb3f1d30a5374d2ccb5d5b040dc93343207871b24d342bd72cd022
  | 7, 111 => 0x784b3d84b3089be0df6ad3d4d91f443af357edaa9403c69121c81a026f20c7795c233b6fb553dcfb
  | 7, 112 => 0x1c8b3f14935d8d8e0a78a3250c40dc38c2dc655a568224bf42368223a4b5ea9fcc203cc473f7847b
  | 7, 113 => 0xd334324c4de7ac824f1916368b20b5df92e3c4b38ac3303d4ed01145d1647aac86f95ac207b58cc2
  | 7, 114 => 0x24c93c1c4f6fa2beb16356b04cfc9b4e6c8198e90980f4bf44f19d624fb80896b78707c1b42c7e90
  | 7, 115 => 0xca874c65d6b204fc1cc4c2d643689303dadc370a0cf584035b3a50ad4f07da874694e94d27c7cb40
  | 7, 116 => 0xe7b4426371c375bc4934b21be5d313c56037852ecff153ec096b4b35bceb6f9bf5d7840262b26433
  | 7, 117 => 0xc0f39c6f166a8b385f1a5daead332bb0f8fd6d86c540f99f2446cb31d1d6c54e93a49324c7b3a70d
  | 7, 118 => 0x36b4224f0a38fc3ec30fc8c0f7874dc800ff1a25f1c939f3b80dde1cd16475b07c137ccab431edbe
  | 7, 119 => 0x2cf0d590b3310e319b6b3c7332e8da2a8dada22b7852b8ac7b85c5fcfda042d76ca6c8d6c7b5c879
  | 7, 120 => 0xcf1a1ab7ec27193a4b303c374c3152bf1b3a5d651de1d13c6cd7197ee5bcfbbd940336b82d794be
  | 7, 121 => 0xc35d8c8340c17c8c3720568221ef08bcc7b4bde1368bebb75a46c98c696424f7f400ba1ed2fc6433
  | 7, 122 => 0x163198ac99dcdf5787185d353c387b590b3c131b5907b1636824db047574c54da6947b0cc2296d76
  | 7, 123 => 0x8b64dd6f0fc35f5ef70d2cd47a41adc4b031d1003c5210ccaa6f8d8d4d76e580f1ec7b088317d742
  | 7, 124 => 0x3a7861d1391ec72c1f1ac4d5ac8164c607b8b431b03b39290b24ce9d3d77d2c6675a2dc2c7b0c704
  | 7, 125 => 0xc1033e131a96f0def426c5d0b26f440b4da0f3559f37f50f1232b40e0f5840398543035d8b356b40
  | 7, 126 => 0xcb27c6b77c24cbeca1fbdb347c0f041ed21d27805989b06faa03daab20da758e3ed64ac634ac365b
  | 7, 127 => 0x26e5b2e87b17a910cc7be09255db19f271dcbb20eab32c8ec81c80903f0e4bf0f758bad3ac80cdb0
  | 7, 128 => 0xd09d69e322a43052f82d08ac86b719e352e19b1bc8397e0cbe2e86608b2c1ef512078bcae5b786c8
  | 7, 129 => 0x1ed2f7d89b38f9a590237ab33cf8da13f09df9a026e11c178342a2bcd2785ac0f36bb024f0375930
  | 7, 130 => 0x48c4fc16784e500c6d96438e3c6539e284f1ef7e548be7875b4cf0408b8e3dc1a2e9be50d64c8b08
  | 7, 131 => 0xca3810c72036b11e7874d785fd4cb336b1808ce338d746fb33c416403cfb1e576369ad4538b56b15
  | 7, 132 => 0x5931e38c4f21706d310a1ef563a52161a2bc48e924c7b4b5144e521a333eebd76c2cba56826d8458
  | 7, 133 => 0xc4f3cd4f20df80fc8074c9334f2bb9c12c8c617f1e5a5cb35b198da7ef4fc6704c6708d134b94b0e
  | 7, 134 => 0x1ef0dd10e336b045487ee0c7bc3ac0a467cdfc93c1143c20ca1edadc3a2dc8a67b21e15db2d24dbe
  | 7, 135 => 0xd1f07c11a05933d368bec338636b31e0383d547b8b57526f0dc57376b7aac2319d2a2d24dd636ac8
  | 7, 136 => 0x6b52138dbe9f00924f3e46c1ae69756a80fc833a85b1251c7b96cda0dde1451bec4ac8c122dd3b0d
  | 7, 137 => 0xca4e9c35216b76b5ff03199e12f9eac7ca51eda0593033a4722eb18c1322c755ad05642cf18e6790
  | 7, 138 => 0x32c0cc93
  | 8, 0 => 0xf3f44b20931ece9c3783f0376f3fcff3b76d6bcdd13be3a7cc8ace9effcb369641d3cc3a7cbc8b83
  | 8, 1 => 0x48769f43cbf4b0dc8bd02cc93efce3c23c0f13c0f3f22efbd1efb15b20b3b20b324fd08b7c02cc93
  | 8, 2 => 0x6bd3f2cb324fcbf3f5a1ece9f3bbe6fb3ec89d6efb22cfbc024fcc3a5e1590e9f34e3cccb338fd0
  | 8, 3 => 0xc64b32cfc43a7cf5903cf3d6424f14f43c42ce2bf00e9ccfcec8964088b3487ccefc93f307b758e9
  | 8, 4 => 0x8ac93c189b484b396d6424f5aefc0f08964cecb3f00b3c53193a62b24cb396c741d3691d3d32cf08
  | 8, 5 => 0xcffbff03d1c57c4ef8b324f3b6b7691ed6408964c53c0d0964c37692cfcedd9adf2fcff43c4c64b3
  | 8, 6 => 0xda7c41efbe2cf0824d64f2c93f31641efcf593226b7cd591be591e1d6b0dd6fd03a4b31ef22f3474
  | 8, 7 => 0x48722ddbcdda47bda7c459093b23cff43cd59164ce8da48493c21641edbef01e10cc33f43d13a7cc
  | 8, 8 => 0x593c0f4964f3fbf787be3a564d6b3f1ef3e068b31d32cf31641ecda38f5af2dad2cf04d6b08590b3
  | 8, 9 => 0xf2ce9593c42ccb3efe67c38e3c372208bcef44b3b23442cf068afcb2cfd0f34e92cc93c4521ddb3f
  | 8, 10 => 0xb2308effc4eff0d08bc4f03d1b20e9f3b2208bcfc347be0fd0f3f5b24ce9590e9f4bcceff22f37cd
  | 8, 11 => 0xcfb331d0e9487c0dd8b33a7cbf3de124f3eda4e3c8b334847bc20e3d0bbf2cc7b2cf22f407b3a7d0
  | 8, 12 => 0xf3f691efcbc8bbfddbc41ece9d6bd359322f47cf3a564c549308bd13a4b3f03d32cce924d64f3093
  | 8, 13 => 0x2cc933a75a2cfcdddbbef4b69efcb3c37bf3a744f03bf2cf14cea2b1ecb3f496408b15d6f761ece9
  | 8, 14 => 0xd0bc0c11adefbc42cf69f4742f47d008b0d24cb3dd8b324fce3a7cdcb0b3593765932296dbe3a7d1
  | 8, 15 => 0xddbcbf3b04089e1d683cf4b2278667eff0e590b3c21ad2cfd2f43bf3a7cd3a4e9eff0d6b4b32cc7b
  | 8, 16 => 0x36bcf593692cf76ce9e1ddbcf3a564c54e96f964d11642cc33c187bf39642cfccc6711c1de1f31ad
  | 8, 17 => 0xf48daeffce2cfbf1ef2cefcda3a564c575b08bc0c6f0608964f487bceb113a7bfda493ddbcd59307
  | 8, 18 => 0xeff0ec470ef4776f01be2cfcf3a564ddbcef3fcef2d641d3cff5376c6c74e0fd06fb22cb3d206b5a
  | 8, 19 => 0x1ec744877606822c89643a7082cc33c8b2224f5b1efd099c9bc3bcdf3ce3f03cd0cce9b23c499fd0
  | 8, 20 => 0xcfe2dda776f3f76b2376f3f33593cfdd8b32cd64eff44efce9f00e9590b3dda2df3c74f44e936964
  | 8, 21 => 0xf4376f49d6590b32cc7bd68b3d6b22f4bd1f031bc8bbfef81a38ce9f03d22cd64f032208bd12ccb3
  | 8, 22 => 0x2cf19f4bcdf03bff3b0d593ccf4009ef9d6d6fcbeffd3c575bf03cec8893d1267590b3590e9593cd
  | 8, 23 => 0xcecb35933af33d02cfd41ef1924f333a7cb4841af035af47763a7cec8bc0f34b33a7cfd6fd0f509b
  | 8, 24 => 0x1ecb3593c0cede1593766b474dd874f3f042cfd2593bfeffd0f3fd3590936b5ad2cc22da7d01ed64
  | 8, 25 => 0x590e9f00b35930759376c1bd02cfcf590b32cc9324f443a7111d0b3c8b7659306d11e12cd64c47ce
  | 8, 26 => 0x1d30dc8bd02cc221d0e936b5bf1304f4bd0486c8f43bf2cfd2593c01d0e9c57bfd6cb375b44c2093
  | 8, 27 => 0x8bc03a7be7873f96dbe24e2bf3376f47cff2d2124fcff5369593ce3a4e303dadc8b1bf53cc59022
  | 8, 28 => 0x6b3fda493c8822f4074c8a2b1d35af43c0f3fbe2cfd03a7c0
  | 9, 0 => 0x2cce91d0741d0743a4741d0741d1642ccb31d0741d164590b32cc743a4743a474
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 14 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 9 s ws hint
  | 1 => checkCutEntry dom_59 roots_59 8 s ws hint
  | 2 => checkCutEntry dom_31 roots_31 8 s ws hint
  | 3 => checkCutEntry dom_23 roots_23 6 s ws hint
  | 4 => checkCutEntry dom_7 roots_7 5 s ws hint
  | 5 => checkCutEntry dom_54 roots_54 6 s ws hint
  | 6 => checkCutEntry dom_58 roots_58 6 s ws hint
  | 7 => checkCutEntry dom_49 roots_49 4 s ws hint
  | 8 => checkCutEntry dom_53 roots_53 5 s ws hint
  | 9 => checkCutEntry dom_47 roots_47 8 s ws hint
  | 10 => checkCutEntry dom_46 roots_46 6 s ws hint
  | 11 => checkCutEntry dom_15 roots_15 6 s ws hint
  | 12 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 13 => checkCutEntry dom_62 roots_62 7 s ws hint
  | 14 => checkCutEntry dom_51 roots_51 6 s ws hint
  | 15 => checkCutEntry dom_39 roots_39 7 s ws hint
  | 16 => checkCutEntry dom_38 roots_38 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 39 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 39 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
private theorem z5_224 : ∀ i, 224 ≤ i → i < 225 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 224 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 225 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split (range_split z5_112 z5_128) (range_split z5_144 z5_160)) (range_split (range_split z5_176 z5_192) (range_split z5_208 z5_224))))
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
private theorem z6_832 : ∀ i, 832 ≤ i → i < 837 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 832 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 837 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split z6_256 (range_split z6_272 z6_288))) (range_split (range_split z6_304 (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 z6_400))))) (range_split (range_split (range_split (range_split z6_416 (range_split z6_432 z6_448)) (range_split z6_464 (range_split z6_480 z6_496))) (range_split (range_split z6_512 (range_split z6_528 z6_544)) (range_split (range_split z6_560 z6_576) (range_split z6_592 z6_608)))) (range_split (range_split (range_split z6_624 (range_split z6_640 z6_656)) (range_split (range_split z6_672 z6_688) (range_split z6_704 z6_720))) (range_split (range_split z6_736 (range_split z6_752 z6_768)) (range_split (range_split z6_784 z6_800) (range_split z6_816 z6_832))))))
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
private theorem z7_992 : ∀ i, 992 ≤ i → i < 998 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 992 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 998 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split (range_split z7_240 z7_256) (range_split z7_272 z7_288)) (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352))) (range_split (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416)) (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480))))) (range_split (range_split (range_split (range_split (range_split z7_496 z7_512) (range_split z7_528 z7_544)) (range_split (range_split z7_560 z7_576) (range_split z7_592 z7_608))) (range_split (range_split (range_split z7_624 z7_640) (range_split z7_656 z7_672)) (range_split (range_split z7_688 z7_704) (range_split z7_720 z7_736)))) (range_split (range_split (range_split (range_split z7_752 z7_768) (range_split z7_784 z7_800)) (range_split (range_split z7_816 z7_832) (range_split z7_848 z7_864))) (range_split (range_split (range_split z7_880 z7_896) (range_split z7_912 z7_928)) (range_split (range_split z7_944 z7_960) (range_split z7_976 z7_992))))))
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
private theorem z8_256 : ∀ i, 256 ≤ i → i < 257 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 256 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 257 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 (range_split z8_240 z8_256)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 23 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 7 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 23 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 6 → Bool) : Bool := (18446727516563567925 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [12, 10]⟩, ⟨.or, [5, 11]⟩, ⟨.not, [14]⟩, ⟨.or, [13, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_132789__k11_aux

theorem PEqualNP.Outside.V_meta_132789__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446727516563567925 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446727516563567925 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_132789__k11_aux.upper, PEqualNP.Outside.V_meta_132789__k11_aux.lower⟩
