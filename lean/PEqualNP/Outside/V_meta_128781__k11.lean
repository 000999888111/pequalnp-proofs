import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128781__k11_aux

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

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0x9515951595159515951595159515951595159515951595159515951595159515
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0x3d3d3d3d151515153d3d3d3d151515153d3d3d3d151515153d3d3d3d15151515
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xc0003f3fc0003f3fc0003f3fc0003f3fc0003f3fc0003f3fc0003f3fc0003f3f
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0x3c3c3f3f00003f3f3c3c3f3f00003f3f3c3c3f3f00003f3f3c3c3f3f00003f3f
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xc0009515c0009515c0009515c0009515c0009515c0009515c0009515c0009515
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xbd3dbd3d95159515bd3dbd3d95159515bd3dbd3d95159515bd3dbd3d95159515
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x3c3c3d3d000015153c3c3d3d000015153c3c3d3d000015153c3c3d3d00001515
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xfc3c3f3fc0003f3ffc3c3f3fc0003f3ffc3c3f3fc0003f3ffc3c3f3fc0003f3f
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfc3cbd3dc0009515fc3cbd3dc0009515fc3cbd3dc0009515fc3cbd3dc0009515
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_15
def pairsG : List (Nat × Nat) := [(1, 0), (3, 2), (6, 2), (5, 4), (6, 4), (7, 15), (9, 8), (11, 10), (14, 10), (11, 15), (13, 12), (14, 12), (13, 15), (14, 15)]
def r1sG : List Nat := [1, 3, 6, 5, 6, 7, 9, 11, 14, 11, 13, 14, 13, 14]
def r2sG : List Nat := [0, 2, 2, 4, 4, 15, 8, 10, 10, 15, 12, 12, 15, 15]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [7726763606016]
def xsM : List Nat := roots_15.map (· &&& dom_15)
def goalM : Nat := goal_15 &&& dom_15
def NN : Nat → Nat
  | 3 => 7
  | 4 => 8
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf8a7d843f17a5e96975bfc6f7a9feacd6dea0ce0397947661c68b33c
  | 4, 0 => 0xdb2daeb8d5ebc126cebe47797a9feacd57e3d3b039f01725370a245616bd3049
  | 5, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa003f3fff00c00000ffcc00c0c0aaaa
  | 0, 1 => 0xf0ff000f0f0cccc5555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x5183107350635103140310332103
  | 4, 0, 0 => 0x590c45a984a9074051035a9045a104ab904a9034
  | 5, 0, 0 => 0x5a904
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 16 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x5b016cbff0290000feb80a4d16eb
  | 0, 1 => 0x2c3f403d3caeda914
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc880ddfff83220007f3a0c883220
  | 0, 1 => 0x1c7f883e38ce98ddf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_15 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_15 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_15 == dom_15) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_15 goalM u ys) : RunD dom_15 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_15 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 7 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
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
  scr dom_15 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_15 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_15 roots_15 goal_15 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_15 goal_15 := by
    have h0 : isConstB dom_15 goal_15 = false := by decide +kernel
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

end S_15

theorem low_15 : Lower dom_15 roots_15 goal_15 6 := S_15.noCircuit

namespace S_39
def pairsG : List (Nat × Nat) := [(1, 0), (3, 2), (6, 2), (3, 35), (5, 4), (6, 4), (5, 37), (33, 32), (33, 35), (33, 37), (38, 34), (39, 35), (38, 36), (39, 37)]
def r1sG : List Nat := [1, 3, 6, 3, 5, 6, 5, 33, 33, 33, 38, 39, 38, 39]
def r2sG : List Nat := [0, 2, 2, 35, 4, 4, 37, 32, 35, 37, 34, 35, 36, 37]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [43049111519232]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 3 => 2
  | 4 => 26
  | 5 => 16
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd14601f0251dfc28
  | 4, 0 => 0xe7213d63d014bf7ecb872bd7bb4da4f5b6fd1efda7119739a1a9fbda9b62dff79b5b931995f3f7ba7cde2aef76e5fe7b717e631c6ec2c0b36d592d15630cbc93586896514616133b3e9727f53694e4722ffd691d2ffabb1e2bf217321e5b4ca90f8653f40babb256
  | 5, 0 => 0xc4a547d2ba6e77cea71197399b5b93198ac538fc76e5fe7b717e631c708f5669661cc8035e2627a43e9727f53bfcf2ea385d57c42b6625b42b3eec7d195b4b5b
  | 6, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfa000000aaf0000000f0cc000000ccfc00000000c0000000c0f000000000cc000000c0aa000000aa
  | 0, 1 => 0xff000000aaaa00000000ee000000ee8800000088fa00000000e0000000e055000000ffff00000000
  | 0, 2 => 0xea000000eaf0000000c03300000033fc000000fc5500000055ff00000055ff000000c000000000ff
  | 0, 3 => 0xff000000f00f0000000f00000000aaff000000cccc00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x830188203
  | 4, 0, 0 => 0x918b34418a043140e4302b04450604316704918a04898a04314104798ae4419ac4598a04428a04218a0431409441cc54
  | 4, 0, 1 => 0x402bb43141a441a754c9b00441ae54418154301d54458a04418b34315d34
  | 5, 0, 0 => 0x418a302a286281408302a80418b34418a09a8106281006281c9c418a05418a0aaa0c5039406282088334a05418b802bd062815062820a83140c5
  | 6, 0, 0 => 0x418a04
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff6fc74f0bbc00f093c00f092bdb
  | 0, 1 => 0xff6eb80fffe80afe03c7451fff80
  | 0, 2 => 0xffffc240f47c7e5093fa4fe9007f
  | 0, 3 => 0x3ff40e2c05bfebbc00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xed23270343bf4800032403422b48
  | 0, 1 => 0xff22b48bd38908ed2224052dffc8
  | 0, 2 => 0xad23240cbc7f7e52dffffff20037
  | 0, 3 => 0x3ff8363c000ff38d08
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 29 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 29 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 29 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 29 then wireAt i else 0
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

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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
private theorem z4_16 : ∀ i, 16 ≤ i → i < 26 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 26 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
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

def isoMv_30 : List (Nat × Nat) := [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]
theorem low_30 : Lower dom_30 roots_30 goal_30 6 :=
  lower_iso isoMv_30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15

def isoMv_54 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_54 : Lower dom_54 roots_54 goal_54 7 :=
  lower_iso isoMv_54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39

theorem low_31 : Lower dom_31 roots_31 goal_31 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa, 0, 1)] (by decide +kernel) (by decide +kernel) low_30

namespace S_47
def pairsG : List (Nat × Nat) := [(1, 0), (3, 2), (6, 2), (3, 35), (5, 4), (6, 4), (5, 37), (7, 15), (9, 8), (11, 10), (14, 10), (11, 15), (11, 43), (13, 12), (14, 12), (13, 15), (13, 45), (14, 15), (33, 32), (33, 35), (33, 37), (38, 34), (39, 35), (38, 36), (39, 37), (39, 47), (41, 40), (41, 43), (41, 45), (46, 42), (46, 44), (46, 47)]
def r1sG : List Nat := [1, 3, 6, 3, 5, 6, 5, 7, 9, 11, 14, 11, 11, 13, 14, 13, 13, 14, 33, 33, 33, 38, 39, 38, 39, 39, 41, 41, 41, 46, 46, 46]
def r2sG : List Nat := [0, 2, 2, 35, 4, 4, 37, 15, 8, 10, 10, 15, 43, 12, 12, 15, 45, 15, 32, 35, 37, 34, 35, 36, 37, 47, 40, 43, 45, 42, 44, 47]
def mpG : Nat := 0xffffffff
def pool6G : List Nat := [43049111519232]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 10
  | 5 => 104
  | 6 => 96
  | 7 => 12
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf8ec628cf632498bc1597f7cb4404de7ac520a3b711961055d19dfbc3c73134f25d675151049e681
  | 5, 0 => 0x6e6b327b6a51b0296a35d24a68bae2d4689bc4516813567f6782ea2e66916edf63cb0256639e2a3d638bcb0a638b5636606c85b35f9de47a562cb36750301e9b4e8931f14dcbb85d4c067c424bfc22cd4b791dd448bb0d3047d1c26547b6044a470c4bdf45bf42a244b15d904328939341e1853d41240ba940ad272b4050b6003ecd3b8b3a9251ee371896cc359eac3d2feb7fd12ea01bea2a05c55e2744aa93243386d5230353b721f6eb2a2008ff501f15fa291aa6f51a1a68948719a50bc1181b0db517ee37b116ed0f70163312ce161164ae1510fed20fa8ef620cd226d50715b17206bde076056b85070291f4ec023a23f00215b14e0076f32d0012f3a3
  | 5, 1 => 0xe25383a1e1e7cbd7e1362bb9d9e1654ed98186fad77cff10ce09bedccd3c6ef5caa5aecfca01fcb3c68e8239c444ff07be108a12b9c29e7cb71c3f82af664f3bad675019ac2041c3ab62c82fa1c6fca89845a477968414389442bd8990f5ae6790ebb72c90c6f8258f6cddfe8c433b9f87a5198786d3249185899f5b8450bc058154b56e7fa6dc4d7e82974479f6962377a90f51729a31b7726717d2723a9d63
  | 6, 0 => 0x6c512b576975341160b4f629604338f95d0c34a755d9e04755659c3d532edde4520a4c4050ec74e050d3c3544ff25d8b4c7768a74b8a6aaa4617139e45e89c5643c98ccc3fcfbbf33f84ea353eeadb903d6e2c573b388eb53afda520396f66ea3752c90a374878f837397a4e3602a4dc33ec86d53321440532acd74430e710b82feb7fd12f9f757d2d532f8b2ca0dbd52ba0e59d26e19bf923941d5b207043811ff92f211f7033c91bd883b61bb76bd819fcdcbd19e066be14bc681a115886ef0fa8ef620f49110e0f0fbf240e0202b80d4489240bde243f09dfeacd09bd6021097b227806a6168f0628cfec0514ee4f04b0da3b0352024a02a1645a023c9c4d
  | 6, 1 => 0xffc986c7ff36778be412e5d9e3be9f8ae1ccd6d3d9e1654ed9437609c68e8239bc9aaea5b83c4765b7e37ecfb6522288b56b9880b5317743ac515e29aa0e7879a568b28ba522d89fa3ae23709774e46f958f6af28d9cd6c78cca83998a37eba786a4ad497fa40e6c7cf4cfdc7b86ccb6794e7baa7750c05c6eef96c16ccdcd16
  | 7, 0 => 0xec19ac9cd975ad84d0d157b6cb56f5068151f4be7bde9db26f36f0fe6bca2ef014de6d040bf0396e058fe46505616d1d
  | 8, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c00000c0c0555500005555aaaa0000aaaa3c3c00003c3cffff00000000ff000000ff00f0f00000f0f0999900009999
  | 0, 1 => 0xaa2a0000aa2a3f3f00003f3fc3c30000c3c3cccc0000cccc5a5a00005a5aa8a800000000f8f800000000fcfc00000000
  | 0, 2 => 0x333300003333fcfc0000fcfcff110000ff11ff220000ff22eeee0000eeeeaaaa00000000888800008888fcfc0000c0c0
  | 0, 3 => 0xffff00000505ff440000ff440e0e00000e0effff00005555afaf000000000f0f00000f0fffff0000c0c0f0f00000f3f3
  | 0, 4 => 0xeeee00000000373700003737e0e00000e0e000000000ffffff550000ff55ffff0000cccccccc0000c0c0ff0a0000ff0a
  | 0, 5 => 0xeaea0000eaeaf1f10000f1f1ff330000ff33fafa0000fafac8c80000c8c8a0a00000a0a0cccc0000c8c8fafa00000000
  | 0, 6 => 0xff000000ff55aa0a0000aa0a00000000fcfcf3f30000f3f330300000303000000000aaaaff0f0000ff0ff0f00000c0c0
  | 0, 7 => 0x333300003f3fdddd0000dddd444400004444ff030000ff0300000000eeeeff000000ff33050500000505cc440000cc44
  | 0, 8 => 0xf0300000f030aaaa00008080ff500000ff50ecec0000ececff0c0000ff0ceaea0000c0c0030300000303ff3f0000ff3f
  | 0, 9 => 0xff300000ff30ffff00008080a8a80000a8a85f5f00005f5fcc0c0000cc0cff5f0000ff5fffff000050500f0f00000c0c
  | 0, 10 => 0xcccc00008888ffff0000eeeefefe0000fefe000000003f3fbbbb0000bbbb222200002222ffff00000303aa220000aa22
  | 0, 11 => 0xa0a00000a0a0c0c00000c0cf5f50000f5f5ffff0000fcfcaaaa00008888000000005555000000003333f8f80000f8f8
  | 0, 12 => 0x808000008080111100001111ffff00000f0fffff0000f0f0afaf0000afafffff0000a0a0ffff0000aaaaffff00003333
  | 0, 13 => 0xcfcf0000cfcf
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x4403854060460f4042028e406086854060860b4041c28a404243854042038640608284406080804
  | 5, 0, 0 => 0x388c08c0aa88101421541a01814d29f04046055067808c0aa0c10c0a754e0202302a82186c29a532080852ea641160e15418230302a821004297504584070aa0ca811815419402302a82024c9115
  | 5, 0, 1 => 0x623029a48a0c1300a5d410c0c6922821030385506080ab0aa0c1015e4541825c302a835a043175060962b54a0c10152154128023032824e94605506080854ca0c12518194e020218ba822c1c2a45
  | 5, 0, 2 => 0x68c0862ea0d8810a5d412c503152830431539504053852ea0c08c70194c8202842a836e04605506046056ca0c1160e1941011815aa820a48b9a546046120cac408c0a49418268159a820214bb25
  | 5, 0, 3 => 0x71408c0ca0809322914182881c2a83863029a5040610c0aa0c1070b0541c002302a8304942915040558524a0c1010afd418202f9ea8378046055040460576a0c113226941ba02302a9c04042975
  | 5, 0, 4 => 0x5a042922ea64101181941825832628210046065063258534a0c101421941ca02302a8346042975920808c0ca0c10c0b21418118e02a8202483175460460524a0c0c7181541011816328004203854
  | 5, 0, 5 => 0x608b051ca0808c0cc94c8202302a8304069d25a20808c0aa0c085a05d648202302a822c1c29250414b9a48a8c08c0c915881181522839e04605504a00852eb38101181541820e166a8304942975
  | 5, 0, 6 => 0x388c08c0ca8c08c0a9141b10a5cd29c04046065060831734a0d881181941015615228202302d45
  | 6, 0, 0 => 0x70101181540030414b9a5040460524a9800346046065000d881181541822c042976060ac0118158182023033d6060808c0c5d910304046066060808cae15ab0304046056040460524198182aa046056000860524694182021c2916
  | 6, 0, 1 => 0xc1015615400304b062a5b80c10118158182021c2976060960c0a69818202302db6060808c0b6981ad0230297604046070a49810126302a4606080852ecd81820215517600080852e91418202302d96060898c0a69818202143176
  | 6, 0, 2 => 0xd18118154101181491a6060808c0af581822c303856060808c0b498182023028e6060808c0b3180020230906506086630a69b1030404605606080b01815b08304046066c00c1010a5d81821814d5f6060808c0b798182ba046056
  | 6, 0, 3 => 0x320c1011815811602302a46c8881011815818203a06056000d6810a5d418202302e760608085225d818202302e66045840118158101269c6056060808ca615b2830404605606080852e698182024c6066000c1010c5d720304042976
  | 6, 0, 4 => 0x60808c54198e0202302866000808c0c914182024c29160608b011819818202946056060960156158101181c2a46c80c10142158e0304046066440c1010a5d800304583855040460554918c820230385604046050c918182580462a6
  | 6, 0, 5 => 0x808c0ac9411602302926060808c0b35818202bc60560609a010a5d801c04046065068c08c0a19801904046055000c1014215418202f86066060808c0b05818202303866380c1011815810126302926c20c1010a5d81011814d246
  | 7, 0, 0 => 0x60808c0e15800202302a45060808c0a1981822c04605606080931815800304042975000808c0a49708304046056060808c0a458182023029a6000c1011819720304046056
  | 8, 0, 0 => 0x304046055
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe3e244a4e0a244241f5dbbdb0001ba5afffc0000fc03ff00e3e3e4f403401a8a
  | 0, 1 => 0x1c1dbb5b1c1dbb5bfffe45a5e3e25eaefcbe5f2f03400000e3e00000e3e00000
  | 0, 2 => 0x1c1da151e3e3fefefc03ff00fc1fff51ffffffff1f5c000003401a8ae3e244a4
  | 0, 3 => 0xfffc0000fca3ff241c1c1b0bfffe44241f5c00001c1c1b0bfffe44a4e3e3e5f5
  | 0, 4 => 0xfffc00001c1da151e3e3e4f40003fffffca3ff24fffe5eaee3e244a4fc1fff0b
  | 0, 5 => 0xffffffffe3e3e4f4fc1fff51ffffffffe3e25eae0341a0d0e3e25eaefffc0000
  | 0, 6 => 0xfc03ff241c1dbb0b0003fefeffffe5f50001a0500001bbdbfc1fff0be3e244a4
  | 0, 7 => 0x1c1dbb5be3e25eaee0a24424fc1fff010003fffffc03ff5100000000e0a25e24
  | 0, 8 => 0xe003e4501f5c0080fca3ff24e3e3fefefc03ff0afffe44a41c1c0101fc1fff5b
  | 0, 9 => 0xfc03ff50fffc00800341badafcbe5f2fe0025e0afcbfff2ffffe44241c1c1a0a
  | 0, 10 => 0xe3e01a8affffffffffffffff0001bb5b1f5dbbdb1c1da151fffc01011c1dbb51
  | 0, 11 => 0x1c1c1b0b00001a0ae3e3e4f4fffffefe1f5c1a8a000244240001a151e3e3fefe
  | 0, 12 => 0x340008000000000fffc1b0bffffe4f41f5dbbdbfffda0d0fffdbbdbfffda151
  | 0, 13 => 0xfffe5faf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x8202888064a467379b5b98c879f9767efffd1048fe03ff80d393e8f0cecef9b9
  | 0, 1 => 0x9b5b98c87dfd777f86068981aa6a9e8e48c870389b591048dbd91048fbf91048
  | 0, 2 => 0x55956171fbfbfefefe87ffb1ff13ffc0bb7b9ece9b5910488a4a9888fbfb98c8
  | 0, 3 => 0xfffd174ffe23ff862868160efffd777fbf7d10482c6c170fffff98c8d393e9f1
  | 0, 4 => 0xbb79104875b56777931388c00002efb7fea7ffb7ffff9eceaa6a9888fe4bff88
  | 0, 5 => 0x9b5b98c8d797e9f1ff97fff1dbdbf8f88a4a9888931388c0aa6a9888dbd91048
  | 0, 6 => 0xfe03ffb79a4b98880002eeb6d797e9f15191607000028880fe6fff8fd39388c0
  | 0, 7 => 0x55956777eeeeffbf20200606fe07ff8100028e86fe03ffb124240707aa229e86
  | 0, 8 => 0xd393e8f09b5b98c8fe83ffb0bb7b9ecefe6bff8e9b5b98c804040101ffffffff
  | 0, 9 => 0xff93fff0ffff98c89b5b98c86cec773faa6a9e8efeefffbffffd70782c6c160e
  | 0, 10 => 0xaa6a9888ffff9ecefbfbfefe00006737dfdff9f911110040fffd11499b1398c0
  | 0, 11 => 0x84810082868160ef7b7eff7fffffefe9b5b98c80000673700006131dbdbf8f8
  | 0, 12 => 0x8202888044846131fffd174ffffff8f8bf7f9fcfffff98c8ffff98c8fffd7179
  | 0, 13 => 0xae6e9f8f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 105 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 105 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 105 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 105 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
  | 4 => 9
  | 5 => 152
  | 6 => 142
  | 7 => 14
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd915b52cd5eccc7dd58bb9c394f193a272aa8b1f71bc994e4f578e641b447e2b14e091c9
  | 5, 0 => 0x465417d645e3c13843c98ccc41ff28fd4050c54d3f70b8463cdf32003bc75c353ba04c273b7452c73b576e7939df54a6396f66ea35a2d593359cf99e3517535a33df003830a93f8c30a1b3ac305b6d8d2f4da7ab2deaa53a2c53f5632bf6e8582b389eb12a1e13e32907e1b928e5dd7c2800360324e87e7a2490ad7e2334049f214b93ca1f65f6131ea601331e2cc11c1e09a7b41c25ddd21a6cca791901124e18745f7a1840d1c617fd4681168c57eb165fe77314ef6d5d14d6339410752dd71018dd1e0fb8feca0f8615460f38c2880f0d3eba0e0202b80d4489240d0870d20cbc667e07e7754f0633712f058fe4650576dc480230b04c00ef120600397483
  | 5, 1 => 0xb24ee3c8b1ef0574ae99c52daa3fc014a93d90cba75cf192a41e112ca3ab733aa26f7b2d9fbc9ef99c8067df99b79fa69889a3b3948a2d31911479378f2822fb8df5825c8cdb11388c322c8f86c3e72485d467c083500292827f8e4c8212059280cb14717c8759b47bf6ba727bde9db27a6f9a687967b37978cd2b8d75547240713bdcdb7128e2e5707bc6d46f9863016f36f0fe6ed965846c6f6cd26c6afc2e6934769f66363952630dec1a62a6091061d2c303610028c55f40a30b5d0c34a75ab8edb058a3bdb755cbafb45513f46f54070b675264149d522a80b350de6cea4f0665304d0443c94cb2f4ac4c7db2ca49fd11e149b63bc448dd25c24687015a
  | 5, 2 => 0xffc986c7f8cf2f94f59a1d3aecc5e063ec66020feb8409b6e2acd566e2743826e261e47fe0c3a440dce677c8dc155b50db2016c6d975ad84d61208c7d4da759dd2917437ce512dc7cd334a29c0e98955bc9aaea5ba40534eb6fe564fb5cbd4ef
  | 6, 0 => 0x5929e4ca58fb8eb35580c95552521c025014fdb04c53e1ff4970cc8e48e71ff1463cb7eb460f770545dc8d8143aa6ef03fb29a483e8c3cb13cdd8e5f3b576e793b28c1d23aad94143967ca513940efa23645a90035ad773a32320ccf315a125c2ece6e812d1da0a42be83d992ac37c4c29ce8d8626cd203e23f7e924237793bd2343e7cb22bc7a4a2261619321c36011214b93ca213471ea1e8492181dc9851b1c5f9d8d198a91a41614cd96154e5ac0140214ae137fdc2e12a2c9fe1255020711dce564117b9b0a112d08c50ffda3820e7023560d8a78630c60272a0bf0396e0af1ee9b0aea335409e86dfb0641460f05ffd22105d15ad905427a1e053fdb7b
  | 6, 1 => 0xc9369d9dc4efad0fc20ac5b3bdcaf761b98a0a69b84d2da0b6929e85b37fd439b0b497b9ae962dd4ae94b5a1ae223ad8adee48b7ac6dc0fda892be35a873e607a835d8cba8076183a7a8cba9a3a686d7a37fac28a23286429ffac4cb9fa9b1759db35b619b011ef598a65ffd9812195e96ac916195238d649001bed48ebfa1028eb098a68d09674f8bf6bb2a89bd03a7855cdd6b82168d2981c1e27a80538a1c7f3856a27e7bab967dd631057c1ba1ea7b34c34d7a2ae7427855a13876af786273774c1c71f6c4626fe852a86fa6deba6dfce96c6d13ab906c3a1cac6bf371d96b4aab8567cd6ed16750fd1966e558d1631ce8a560e5074d5e6ee5bf5ac8c95f
  | 6, 2 => 0xfaedbf6de4de95fbe4614f41e2acd566df321008de5a4849db9dd0fbd7c2ee4fd70574bbd4683e24d0d157b6cf73437fcef53eedce512dc7
  | 7, 0 => 0xe9475e4de2354b11ddfd62dfa7be4e76a2db35a47f3856a267219c703c08d0233bc75c353b576e792c66de4118745f7a14f99a1c058847cc
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1200620100008062010000000000001044020100214842010000002100000180e201003448420100210c02010030002201000000610000304022010034402201000180a201000280e20100410c92010000002101000000a101001408120100204802010020406201000080e201001040620100300062010000000001000400e201002148420000000841000021002200d4124483010004884200d421484301
  | 1 => 0x40484201003004020100214c02010004406201003140a201000280620100210022010034041201001040220100304062010032402201002100e201001244820100100022010021402201001040e2010000006101003000a2010024041201003240a201001440a201001000e20100420c5201002000a201001000a201002140e201000080a2010014402201002140a201000000a10000000481000034085201
  | 2 => 0x8110100000801010000084101000008510100000c5101000004010100000c010100000c1101000004110100000c9101000000e10100104c0201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0xa101820200000
  | 5, 0 => 0x3a3ce1b341cc980e5c2960e543942648890203c70d181058a1220386
  | 5, 1 => 0x14a07a74c708074a9039634691870e7438d3a849a21e850a03a7cd9e
  | 5, 2 => 0xebc2185c70cb130858072a1c82f086ce2e2a203ad58ad529221ca9e
  | 5, 3 => 0x26e9c873a605180c683903ce06b70e20d366a1da0c144d999427592f
  | 5, 4 => 0x3b01f9374687be361c3160e65e9d1abde1d08349bb
  | 6, 0 => 0x1ebc38f3a397c85f1e2c62a7511d8b04e87883c70e3b0ce8f1f08ec1
  | 6, 1 => 0x3abcaca1d14d440ebe09d5f263871c1e29d1d2240f3a7609d5ebe1c7
  | 6, 2 => 0xe74ecb0f261c183165415e743c41e3e2c5903e2072a763228a6a1c1
  | 6, 3 => 0x921ce9d892a08f3a383871e3c7c81f097c13a1d09d35165af3b26549
  | 6, 4 => 0xec20e3cd078a3c71d1e3a0af
  | 7, 0 => 0x3870e1c39d0e1c3873a1ce87
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_15 roots_15 6 s ws hint
  | 1 => checkCutEntry dom_39 roots_39 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_47 == dom_47) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 104 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 104 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96)))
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
private theorem z6 : ∀ i, 0 ≤ i → i < 96 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 12 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 0 = true)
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 9 := by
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

theorem low_47 : Lower dom_47 roots_47 goal_47 9 := S_47.noCircuit

theorem low_55 : Lower dom_55 roots_55 goal_55 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa, 0, 1)] (by decide +kernel) (by decide +kernel) low_54

def isoMv_62 : List (Nat × Nat) := [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]
theorem low_62 : Lower dom_62 roots_62 goal_62 9 :=
  lower_iso isoMv_62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47

namespace S_63
def pairsG : List (Nat × Nat) := [(1, 0), (16, 0), (3, 2), (6, 2), (18, 2), (3, 35), (5, 4), (6, 4), (20, 4), (5, 37), (7, 15), (9, 8), (24, 8), (11, 10), (14, 10), (26, 10), (11, 15), (11, 43), (13, 12), (14, 12), (28, 12), (13, 15), (13, 45), (14, 15), (14, 30), (18, 50), (19, 51), (20, 52), (21, 53), (22, 30), (23, 31), (26, 30), (26, 58), (27, 31), (27, 59), (28, 30), (28, 60), (29, 31), (29, 61), (33, 32), (48, 32), (33, 35), (33, 37), (38, 34), (39, 35), (38, 36), (39, 37), (39, 47), (41, 40), (56, 40), (41, 43), (41, 45), (46, 42), (46, 44), (46, 47), (46, 62), (48, 50), (48, 52), (49, 51), (49, 53), (54, 50), (55, 51), (54, 52), (55, 53), (54, 62), (55, 63), (56, 58), (56, 60), (57, 59), (57, 61)]
def r1sG : List Nat := [1, 16, 3, 6, 18, 3, 5, 6, 20, 5, 7, 9, 24, 11, 14, 26, 11, 11, 13, 14, 28, 13, 13, 14, 14, 18, 19, 20, 21, 22, 23, 26, 26, 27, 27, 28, 28, 29, 29, 33, 48, 33, 33, 38, 39, 38, 39, 39, 41, 56, 41, 41, 46, 46, 46, 46, 48, 48, 49, 49, 54, 55, 54, 55, 54, 55, 56, 56, 57, 57]
def r2sG : List Nat := [0, 0, 2, 2, 2, 35, 4, 4, 4, 37, 15, 8, 8, 10, 10, 10, 15, 43, 12, 12, 12, 15, 45, 15, 30, 50, 51, 52, 53, 30, 31, 30, 58, 31, 59, 30, 60, 31, 61, 32, 32, 35, 37, 34, 35, 36, 37, 47, 40, 40, 43, 45, 42, 44, 47, 62, 50, 52, 51, 53, 50, 51, 52, 53, 62, 63, 58, 60, 59, 61]
def mpG : Nat := 0x3fffffffffffffffff
def pool6G : List Nat := [62788614432035]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 7
  | 4 => 251
  | 5 => 2190
  | 6 => 2697
  | 7 => 985
  | 8 => 159
  | 9 => 13
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xdaf288d477aa4ed16b638e696563c28c5e0d58e13c756822079b5863
  | 4, 0 => 0x302204a62fc032a02e8ff1572e52645c2dc9e7112db4741c2b8805e82b1c8f8b2900027d2549008a253b012d246cf50623eb814722a2890622810c1e22800ba921b9a32e2182b5e92149e64f20d170431ed165ac1db9b2a21d3b1ce21c56583f1c1268a31bc241d21b8b14a71b47250b1adb26061abf6a691abcefe7194661bb193ee7a318a3ea9d185fe3a415ea6cca15180cda141f954b1413941512a65f1312a0336212690ecb1223f9c711c63b7e1158b62f108b39bf0f9c53f80f13a81f0cf819a80c7367290beaf4b30b84ce2b0b6e0c140ae2afe00a658a370839a791061b3594052c33480510a25703d1682f038793f901b83d32013bad9c0115e663
  | 4, 1 => 0x60e0450160c2d6d96071fec15ff793415ea86e205e36c5655db46a905d1a6dba5c32c3115a907063594b09dc588c13e557ee59bf56305b7f53697b7e52cc46d6526413f9522a325351cd3d1b50821a8f4fdb21964fda8aae4d9b74964d1b91ad4bd3de5c4b7f248e4b3fdc004b15a19e47602c034742db3c467797a445e9691544cadc034418e71b43f87afa42e696dd427ca8b841e00cd74176951940f4487840b422184068896b3dc427773d6b7ce43d05087f3b6609a13b30bae73a742a9f37c69bed379e45d036dfb3f8367c0910365a8f11364c47253581038d357e32e6349ed16f345ddbf23400d6b333df2b2b3289ba12319fbe7c309a7ab230907d66
  | 4, 2 => 0x9efc48179e30f3949d8eccad9a8c70a497f11aec97e70b72977c1efc96cd7e6b96323dbe9625125c94c3eb379415b8eb9276b5129254e27690d670c6900b2d2e8e3e384a8c42cbcf8a9ae56486f8d630863ab3b685e313b385c7035f7fee249b7fad9e997d0387517c0e3c2a7be908c77bca45467b42f89279e422d979c8b60079308af2787c258777ec83b07478c47d7081769c6f2b38516f1b55346ed86ac56e5ff4b96d7f16d16d6c503f6d6606f56c79b0e36c6318166bda446f6b1a00e0690b647868633f256787bfec66ec027b66370eb66552c08f6537065264d664f36378f140634527e962bf30fc6269b02a6260e0ed6250f62b61e8b2ee616683a0
  | 4, 3 => 0xfeb8cb7bfc793198f8fefe4af8e9132ef75df2eef7201997f361ce69eecc9fd2ede73f6fed5368a0ec9e0cf4e90f3d62e8393ebee820feece7d9c9dfe7699ef4e7563b7ee6e3fa5ee6cab7d9e4421b96e4113a06dffea3f9dff3b5cbdf3142caddce7fa7dd4d2494dc8042b2dbccbcc0d9325ca5d60e942dd4f18733d31ac61ccfab5219cf85fbe5cdfc9031cd5faa84cb2fd55ec952a5f6c5f90b9dc5ed413fc56502e2c3ca31b9c300c212c132b64cc0f43356be8e8eabbd0e4bcfbad378f1ba083559b59d3ed0b487588db4121fcba9eb2cc6a7a0906ca6cd5f87a46532b8a3705b0ba1778f0f9fae8c7b
  | 5, 0 => 0x305b2320300638e02f7857102ee80ab02ea09db02e934b902db17bf02d10dd702c94b1d02bd361a02b46e6702a9aaf202a46c84029928f30293dcff028ae7710289771d0266c79f025cadce024d13180242d48b023d22be023c5c2a02345468021ec64302132bc5020fd4270203f80e01fe2ff801cd1e8801b83d3201b2f5160199731a0166544501659b79015fed16015d6608014ccf6c014c287d0115e66300f948c400f5dc5700eeeee200e5bdd300dc78fb00c8f42100c3aae800aee21400a4c50400a20acf009cebcf00972890008e9b4c008e3eeb0089582b008211220080e4e50078d04700765021006d25b1006c09ed005bb988005013a1003862d7
  | 5, 1 => 0x853d325084d8ae10840f2fb081c722807fb1d9907e563bf07e1f1da07c5351a07bacc9607aeace607ad205c0746f17f074264730716d51f0713ad9106cb4eec06b4e2b806b18bde06aec6c606ad262f0685d19d0683992d067875d6067581050668e92c0667c16706660877064869f90624497206206a21061973d906189e1605db907405d7ea7a05d1984d05c6e5f105b5669c05a5caf50578a8ef055880510552a6c6051c983204ffe43104fba25904ee11c304d9c97504bc4d6e04925675046b57cf043d9ca70414f6ab04102a5903f86e9503e890f303cb9adb03c770e403c59ba8038eab2b03867028037e1a99035afdcc0352b3770314aa3f031233bc
  | 5, 2 => 0xd196f720cf187a60cd9be220cb1ba3b0ca3b5de0ca317630c97a8350c87a58a0c6631d10c2b95260c295d430c1db6eb0be7f7240bc733450ba81b6e0b9fb2ed0b9bcda00b8c95ab0b7d70f70b7100cb0b607ea80b266ef50b19f8180b0eb43b0b0ae97a0aee2e7e0ae14b600ad3eac10ab28c780a9ab2280a8c39130a6a97d30a39acde0a26dd8f0a10144b09fc3f4c09cac89309aec5a609a50a7209a08126099ef7f20983351e097bb3c2095f0b75094f8f25093176e00925dedd09160db80915491808ee4d7408e8053c08e62c5a08d4016b08c5a54908ac69a908ab437f08a72e160896f68c088754a0088665b00880907a0877357a0876352a085f7c5e
  | 5, 3 => 0x12391772122faad11226b98d122565051219df801212b36b11ff8dad11f500e711e9bd5611d6ae2411a21054119368ee11935150119221a7117d5bfe1169aab7114d6beb113a808b111d3ae410ccb29a10b62fdc10b3c75e10ade96a10a99530107f973d1077180c10597e2710561a44102d77a1102aa8de0fed80320fda80f40fd220200fac56f10faa5ee50f9457680f87eaae0f80c89b0f7574620f6d3bba0f6903be0edcf9bb0ebd3fc40eb793630eb585030eadbdb50e9306f40e79ffad0e23f7600e1178af0df4418c0ddf8db30dbcd9110db9785b0db5e1ce0d94ac550d7af6520d73a1ea0d7168aa0d67b3df0d5a4cfa0d533be90d3656980d327f7a
  | 5, 4 => 0x16b614d3167eb4d416733ea71669609a1644cce6162c88ca15fb759615eca2d715d6660015cf0e9015cd56e715bd18b315a35fee158563f015809683154ea620152346771518461c1515eb5014eee35f14e2809f14de923814dd5a0614d8cc4514d8100b14cbaf1814be88191482398f1480e2e5146cad24145eecfc145c83a6145093351443db8e1405424413f72b7713f3070d13edae0e13e571f713da907413b758ae13a6a9d713a0876d139fd2cb13858e9d138560a213781afd1361d7fc135530481344f5f4132c6d0b130f397113036dfa12ec75af12d543d512ba4b0512b6110c12b55a1b12b393c712ae758312a998a312a1fc2d12693823124ee93e
  | 5, 5 => 0x1b1da7971b11139f1b0e92fd1b0a0d3b1afb10be1afad8791aeba5561aead1c11ad65b161acd56a81abdfc811ab29e1f1aa8ed2e1a91ebbc1a8f2d0e1a66d9fa1a5bfeaa1a50499f1a4e46551a37f0121a33f8361a332f651a0d711819fe23ab19b4095319afece1198fac9d198661c41964a40619635f20195d5497195a485b194d927419336d2918e8819518e352a318dd7398188ce9b318820b43186b5af91857e7471855259718474176183d08cc17fb6dde17e0322c17d9ea2a17d68f4517c1e30317a156f2179bdc1e1797d79617852821178373e8177eac001774f74c17715b6f1750b2411723f1db170b60f91701643f16f3793a16d6625116d493d7
  | 5, 6 => 0x1f7e0c041f2ae5741f2505fd1f17493f1f04834c1ed6f8381ecbebe51ec473e81eb43ea81eb05e371e9a0a381e8b07de1e61a8041e3cc1271e276bb41e0599181e0357001de67eb91ddfe5801dd5c6de1dbe84d31db8e7251d9389011d90ed431d7c95011d7a03291d68c2451d4f15f91d3d9b041d1ad8de1d14a1e81d0a83461cecef571ce03e481cde6b0e1cd5f5461cc3f1641cbc9af21ca4c0071ca1725b1c9d7ead1c99364e1c80fb211c7acb891c7619d71c72576c1c723dcb1c7167a11c6b106f1c53e4851c34ec7c1be08c651bd47d571bd13e231bba84771bb7f45e1bb195e11ba390e91b9d85aa1b87066a1b7c5f541b6f02a11b6af5ae1b36e492
  | 5, 7 => 0x243cff4b243b4d0d2411eb8c2402ea4523dfe8eb23df95d023d96b1723cdb3cf23cc774c23c111e223bc9c4623af953f23ad180923aa3fc323a7eba1238eb858238847752366726d235b73cc230e277f23047fc422c8c65822a0e6e3222df3dc2206a56f21e3949821e2114a21e1224421db89c821d978dc21ce231a21acbd3e21912b9b2180781f217d2f97216aaeed2168f60d21342f4f2124b90a2113a5c7210e71ac21066fc620f6176c20ef49e620ee2ff420deaa8220c4376020a1ddca20a1da14208d2166207d8bfa206dee812066d0632060b24b205b3c541ffedb331ffdc7621fdfeefc1fb7fb861fb2ed761fa9d6fb1f97e8e11f8a54c41f814675
  | 5, 8 => 0x296e3381295ab3bf2956e366294818c429467e3e293e1ef92921c4bd28e09cd828d1876028d0c1d228cec70d28b5386928b0116a2897df73286edc852838313a28126db827ef8cee27ef1b2f27e9b06a27e833cd27d955b227ccc4b427ad5b8f27a387b5279f2e8c2796b46a27895833276f07bb27211894271e6cd226ec1f4226eb6bde26de798e26bcc33026a178ae26909f142689f8e9268029f02661d1b4265cbbd8262099a8261690722605faad25dda37c25990d212597dfab2582140d257bf662256e5c56255f9a6225586083254a64232547ed9c253f4cf2250d46ee250bff3224ecaafa24db4da624ce2d4324ca43ed248a42052481c1352445ef7f
  | 5, 9 => 0x2e96c6c72e8b0ca22e89ac942e89896d2e7f484f2e6132972e5a5c4c2e575c9c2e55a0202e515c5f2e4b0edf2e3719ad2e1a60ad2e0842162e02098f2de5f21c2dd6852e2dbcadf72db469462da10d8c2d76ff682d5470422d3a16aa2d12f0102cfcbe812cf088d62c9faa5c2c86b4312c63c5d22c5341d92c4712932c33ea6b2c2eff712c20d8302c1172152c01bc5a2bebfcde2bdeae952bc5c70b2bc1fc042ba4e4d62b6a3da22b5ef8602b52b4162b4aa01a2b3120c82b25d4e32b21d2862b136afd2af74c512add92bd2ad9a13e2aa629a22a98e5c92a850f662a72e3a02a66d9622a20210b29eb0b7129dcfd1b29d90a2f298ea6672984b1562983c3c8
  | 5, 10 => 0x353267b4350eadb634d723ea34cfe56a34c33c9f34b336ac34a10575349ec9c8349881ff347f59ec34655349344bb4783433e4f93427aa5b341beb86341ad8503416b8df3405b2973404a1d233f7f90733ae62b633ab45123386e25e3314298032df4cbb32bd3aaf32a7e018328138ba3280ccea3258d738324fc2d231e58b6731dc8ec331c42eeb31bd7df231b6443631a38a62317c65573169608b314c41d13141dea0313df3c53134ad9b3128f0ef3112af2630d0c5b030acd28530abcef130a83afd30859ec5307aa20830644ca03046abcf30278e242fefcbbd2fc6bfde2fa89ff72f9355412f8c70872f7e39ec2f6552262f0e450f2ef0df682eda67d9
  | 5, 11 => 0x3a0591053a02bd7939fc66ae39e0ff9139c0532a39ae414339a9312139a8f88f39965c31399223f03989e7e3397d1a343977358739478c933941a263393b41b5392d917e38fab9e338dd8b6538d7958838c0db1938c00fa538bec7e438ba47ef38a5cb77387ff6303874e428385a781638042a7837d6f12e37c2390737c1ce8a37b51e9237a5998a379ec9503798dbf5378c7e273785a1c637703c63376de88637450803374436a1372dde7b372574fe36fdeff236d26d6a36cad93736b2556a36a30210368063de3679c46b36476f2b36427a0636351472360c22c135f2f49e35bc6886359b151d35841814356a0d6035549e023550f9dd35466fe7354662a0
  | 5, 12 => 0x40911b21400b0e9b3fec38fb3fde395b3fce5ad93fc05d023fab3e7a3faa40183f5ab3c23f55c2623f49d43b3f1e60853f0f1fdc3f0a37f13edffae23ed4462d3ecece4f3ec726893ea31bd83e7a85353e6a0cb43e22315c3e19a34c3dc98e983dbd11843dafa44c3da83e063d98599d3d7d25943d7a3ae63d65175d3d62c9ac3d576a743d3d14f43d2742753cf902c83cdf7e503cbe85f93cae6f823c9ee8da3c9b62a73c81cc5b3c66ab283c57c6f93c510e5b3c4740073c369b9e3c1723793c13b6143b9e77423b89498e3b3201a53b1c55273b0aa9a43af7bcec3aaf8cc33a9791183a7a105d3a7474b93a4c9c3d3a4a30bf3a37de483a17cb703a08dea4
  | 5, 13 => 0x462301cd45e4743a45b2016745afbfff4594307045889108457eefe0457e00b5454f30d64531772044fe4b6344f710b644e87b2844cfd26244c70f0c44bbdb9b44b825bb44b05cad448eaab24487069c4450ecf3444de66d444b224e443a2032442b93624414e67d43fe97c943d47b8243ba4712437f05dd4344d785433044a9430aad294300225a42fb1cab42f603b842c3c4b042a5d1e1429b15ac4288ff1f4277f94d4264bde3425dd7de42491218423b15b8420cb9dc4201341241d995ba417695194155295641458828414122d2413657444132a57d412d2326411105e64110e9844106d8994100c93f40d6523340c7a68e40c3aa8c40b8d71a40a5fe28
  | 5, 14 => 0x4a3336394a25e7374a141d254a0de8bf4a01b16149ed1dba49d9bdb349d67c5449d4e7f249d0245649bcbe77498e003c49645f084948d98d493e39f6493228664923f970491194614907b02148e14ebc48cdae9748c8f41d48c17c1348c0acf648bc1a2d48b4721a48a8c42748a3b1a1489fc81b4893ffcb4887a158486ca1cf486b8c1b486b4fe8485b11ea48551df24848289948464c41484599db4840348f48377e88483734f047f3587747da483d47cd91bc47b26d4547ab0c7947747b90476a75c44768b009474e30b647431f0d4727ba87470eb18446f3992146e9705846e8329146e1506746c86e3c46a2f2c3469d6c71468fd134468343c04632998d
  | 5, 15 => 0x4f5e114e4f55fd1a4f4965144f186c534f0a7f5a4ef6b3dd4ef41fef4ee6ec644edbbe9f4ed98ba64eab48254ea4ee304e81a1784e403a5d4e2b70454e23f3264dbeeb614d8c9ad74d6347ed4d4e11a64d45447b4d37a8e94d2f0b9f4d1d36334d1ae9ce4d1aac5a4d189ce94ce9762e4cd75e004cd3da6b4ccafeb64cb9adc84cb6f1444cb35e0f4ca90d1d4c9086444c8d43f14c7cd5954c653fa04c5feaf84c4f68c24c25a50d4c227c7e4c0b63d04c0569fb4c04902b4bf885854bd6a95c4bbe78ba4bb191fd4b949f5b4b5ef22f4b32a6a84af12acf4aa870024aa5014b4a97972d4a8582b04a75e07d4a5b3e074a52760f4a5250634a4fdccd4a4edb97
  | 5, 16 => 0x54ce951854cd33d254bd325c54b6f33254a89ec5548f72da5470a19a546e68f95449efc554226f6d5414561354044af354009f9353ff9d4e53779976536a629e53575687533987b352e5cadf52bbd3e652685f7952671a18525b418c524d39bb523e7c0b5227bcc651f0778951ebaa0f51da8b6451c88db0519411f351905f99517f21e9517b8e625171acc9513c03a1512d7a325123132b5121f934510c39b850fe349250c521b0509c9c99505cc5e25057cf9350515da2504a5bb5503ccc655035dbf65032f0fa502802c65027ad69502379e64ff5e26b4fdf39c34fddccd14fdd4b854fd159014fbf63874fa54c404f9cfbd44f980b634f7acd464f6b37b0
  | 5, 17 => 0x5a9a5db15a833b0b5a7330065a4fe6f15a42009f5a1004ee59f9046559f0224459ec9def59ae8c1759929836597f12f65949f53b5942ba06593b9549590cadf258e896d658c9ab4258c80303589ad1a1586da9b7583ccfea58311a2658133bea57fd1f9257fc6fe257f4460457e063d057d2f7af57aa493757aa1c0e57a344ba57a109c45798bcfc578b3eee57791412577545cc57645962572fdb775705832356ea70f856bffb5656a4fb4d569ca2315680ebc9566bf444565d852e56469e105632ec0056241ef65619029f55e5f0be55e0398255c2f87355a0c1cd558b51495589a6685586b1d4557e87d7555169a55549510c5547312254df99ab54dccd0f
  | 5, 18 => 0x6298efb66277a74e620f7d846200c0e861f8090461af68ff61a322ee617594be614273e0613e9802610dba4160d9d86460d12c3e60a98668609df6ee6064c9696023a4026017f9c6600bd5f46008ac595fe01a9e5fca1f475fb97e9c5f9bb0ae5f7f18025f2fce265f2e61345f2b4e315f013c6b5ef7e27b5ec935695e940d4e5e79beca5e67934f5e41b6485e1d4a325de3be165dbbfc175daa4ac85d7a4b5a5d66535b5d47af635d3f2ce05d26b4065d120e785d0a72d15cd8b3c35ccf36585cb8190d5c94eac65c8196145c6544dd5c4d74595c17de665c1354665bfa90fd5bb7b58a5b8e629e5b6c83ff5b477b965b0a54e15adff0df5aa8d92e5aa454ee
  | 5, 19 => 0x68dc251668cfa75968b7dd906866a3eb686537c56819124b67c6f75967983627675ed721675d225f6745cceb673eb7fd6713d8bb6702daae66f3287c66dfaf6466d4e08a66b457f666a46dac66933998668fb021666e56ee665560ca663b055b6631265e6624e13a65f68f0d65f1e4f565e96f8265e5375065cd621365caba3565c00f756578f6866569846a652ae1b0650fef9264e0323964dc385764cb7b5464b17f0564a5eb7064a10e1e647f884d64518e2e643ccd62640dc6bf63ea6e2e63d9bbc563bd6e3963b33f75638a498e63734af36356b6dc634823b2632592986325618c630aa2576307697662f1b6f062d833c562bae36162b4ed2162ac5dc2
  | 5, 20 => 0x70c4269c70c2d5ec701cac50701a3ea56ffdd6bf6ffbad026fcfdf8d6fc53e256faad5586f91389b6f6b3eda6f30af016f27c0196f0d5a946eb321426eb135b76eaf9dad6e849be26e2a411f6e14c2956ddc6ae76dd934836d9d83c56d8b8cc26d5729fc6d3452796d33aef36d0116016cd668786cac5c336ca4212e6c9412946c6318166c3f58c66c1c93b96c1a4f326c0f602a6c00ac7b6bc679e26ba3809a6b996bc16b8984c26b5d5fca6b27edc36b1fb6b06b12ef416ae7d1036abfe39c6abc399e6a6cef846a5d21db6a51b3fa6a2b06316a03f67969ffec1769c09a23699295026985eac1696f10db695fc299695dae6e6935e59568f0ab0168dfc304
  | 5, 21 => 0x75c112c575aade1b7598665475946eb67587db4275633a38753be0057514cfa975123d5f74a6355a749b0a20748d4d38747639f47475677e7461e54a7443b5fd7439b031742cccba7425eb9874140acb73ed13cd73e6300773c45d6b73bef11373a1b5aa738bf4f27375f47a736a4ad0732a50287315e0d77308709d73020ca972f9c0a172eefc8872d6721272c4c6a272a74b3f7291ad2e72917362727fe6e172693ba87258c8637245e8657243b2d8723f2276723ae93471ff3d2871fcf22571e8806671cadc5571c10cf571bde56771ae6098719d126f719acf2171947162717f8df671489d67713cdb4d711d3cce711690c470d2771f70ce814870caaa2a
  | 5, 22 => 0x7ea40e2f7ea2f9797e50e5b17e49777e7e1e95197e166c017e03b5a57e0032107db081a27d6b31147d4f90b17d4c34037cfb89d07ce7458b7cca58e87c3c597d7b8ea0c27b6dcf647b51b4bb7b42c8467b34d17e7b2c49ba7ae1a7dc7ada6e187ab593117a96541d7a71a67f7a704b137a496cf97a29011979d287e779b8c06e79afb7bf797f4d4c79607c657950a85c7923b52a78ed7cd678ce2ebe78b36dbf78526c0a7836c529782eadc177fccf8d77de808377d1859377c7fb8f777cb226776b8191774a95c3773cd35776fcb7f776ea6e0876e8ca8a76db0f3676d89cff76cb479476b09c73769f5ec37673f23c766df5837651a77c761e716c75e451c6
  | 5, 23 => 0x86b4402486b2fdbe86b086d68686c07a867a4a88865f51b8862e6a69860499e085f2a40385eeddac85e8fc8c85e8c2b585e313b385cff8f285a5104f8595dd2c8542c49c8527606b851dba0b84f216ac84b7a8ee84a85b81848351078475ed3183e5440383e1c06e83d994ed83baebf2839283f48387ae428381803b8361f3228339d3c383100a2682e400d3825c44dd8254262d81a1d2ee818d5d5c816df18e814fd18b8141613181381b40811d767d80df644780dabbda80b3af0c80a2adf6804b2bc5803656d180230b82801e2f4980100c447fbfa0757fa9b5597fa2c70a7f6b13397f44c8ac7f16077e7f03205e7f00406d7efc528f7ede7b5c7edb3963
  | 5, 24 => 0x8ea09f048e57b19c8e26f1e78e1f85a98e00517f8dc568718db47bd08d9246d28d79ea3f8d50b5a68d31c7b68d1f80e58d01b8438cfa771d8ce938388cd7e6c68ca74a768c8dcc6e8c83b0b28c656fe98c45f88a8c2af3f58bf648378be721318bd59c2d8bbc91ba8bb1eaa48b9977de8b37593c8b05742a8af14e228ae6fe818abe63c78a8dcee98a0b64488a01abae89f5ba0789c6cdda89ab327c8971cb08897176228961f74c89508ade893a6eb189300a5b890bdfda88d89f5d88a78cda888e6c8d888281fb88764bb18865a54c88431c4588243aff881ec3218819ebe587d6e24287d529fb87315fe9870b9eaa870a1f2786ff5fa386e2eb6786bd0c53
  | 5, 25 => 0x96b32e3296a1f0a796819b98965cf62396323617962224c995fdffba95d6ad0f95cd6afb95a7f16695391fa89522364a94c3eb379493325f9456f2b2944b752b93f9bd2593f0b61493da9f0993901058930c852b92f9715d929aa440927ebd3692586f049253ebcd9245ea72923391fc92302d3d922eae3f922404a09201443291e8d76f91d4934c91989484916475379163f1769132cb53912a61c691262c6290f4ddba90bb8ac790b9a89b90af89f9909ff2259099319f908fb4ad90299a22900ac8c590067dc38ff49bf98fdea6708fd34dc78fb82e298f91160f8f3479db8f24a1b18f0eca358f0295ae8efa49bc8ef73cad8ef35b6d8eefdd858ec25742
  | 5, 26 => 0x9fc9f9b99fb690f79f8f75089f73a2479f6984e79f3d88ed9f2085cf9f08c28c9eb85e8c9eaf010a9ea398e39e8fe79c9e7ea7f19e51dd7c9e3901d19e12eba59db4a4bc9d6dbe399d50e5c39d01ab419ce838699ce5b59a9c25c5689c1f1d529c0c21c79c0aaae29b802b6a9b5bf2539b4497229b37b5949b2760779ae037769aa86ef09a8a99a79a70f7b499c5e25d99c4ea11999901579974c5509937f2a8993544789929b0f69910e2d5990d858b9902381098cef9b098c20a8598c12b1e98ac31cc98a65eba987680099868a5be984e6fd49836f4789828ad779822498397e5037c97d3165e97b275f89789aa97974bdbea96fd79af96cb100696c644e1
  | 5, 27 => 0xaa507b55aa4ecee3aa47eb3eaa445b61a9e97281a9d7e5c8a9c8985ba967ee98a924bd0ba91f4604a8db28cca89bc8ada8913293a8837eeba87a4559a85ddb2fa81f8e13a8073716a801a24aa7f28039a7d08515a7a6edc7a7a33a9ea79cffbaa7957378a792126ea77c81b7a76790f2a70b8919a701cd90a68e2e68a672e7c8a6564283a58891b9a55693aba539ad8da509b20aa4f4a9b9a4ea50eaa4d373a7a4c303e4a3fbbf0da3e5798ba3d5b0c3a3bf3a77a2f14b7aa2d0be7ca2c559c6a299ea0da28c1ec2a26c70dda24db43aa1f1ebfda15b145ca1311fb7a105bca4a0d78c86a0c832bfa07aa9aea017bdb9a011fce99fff89ce9ffed5d89fd5cfeb
  | 5, 28 => 0xb33e37a1b3360065b2f2606fb2d4b8aab2b8ff62b270a108b26abccdb2551495b236bf62b1ff3fa0b1b07eeab199382fb168403bb14b30cfb1468be4b1075e0bb0fea3ffb0e53b52b0dcce94b0d07ca8b056e8afb0565107b051d112b00e7f27af8ea8eaaf868d7aaf70b90baeb85f4caea16ce8ae91b2fcae39e2acae0f821fadbb3b41adaea967ad96888bad85e226ad6e9f14ad684f06ad1e6943acf71f1caccdd9c6ac77a68dac3d8624ac3bdc51ac2a5c01ac09a2b5abefbffeabc4f829abbf9384abba4295ab808a09ab72428cab17471bab02a074aaff3d71aab61a06aaafeb77aaac2372aaa53523aa9f9cf2aa7fbc0faa719f4eaa5c606caa5c16dc
  | 5, 29 => 0xbde27c55bde2475fbdd2843dbdcaedeabd8eca45bd51ba7fbd24a2fabd1b313cbd1442edbd0965bbbcf4f6b6bcede040bcecfcc3bcdb747cbcd2b2d2bcc21dacbcb2ad6cbc998acfbc63bd4bbc526349bc3e2223bc2e3a82bbe681bbbbb44babbba3bf2abb92bac4bb8c70b4bb69e99abb5315f8baf2e368baeda7d5ba9fcd56ba427324ba08a6d2b9bbfc75b96db436b95f2c07b92ddfd4b90c9557b8d93cf1b8ae3b26b89cc1ccb7d9aa8cb7c2d4bfb79efa10b753ced6b743149cb6f4d026b6e2a6d1b6ceaf4ab6bda0b6b680d4cbb668b090b6151a94b5f6ada0b5f1fe35b526ba9db4f2cee0b4eb4885b436d55cb4139847b3c13943b3c0dbdeb3ac780b
  | 5, 30 => 0xcb22137ecad6e2adcab2e42fca9478f5ca80e6d3c96016d7c93d4ae3c8fc53dac8ee8981c8ea17b5c8df7751c8c9db0bc8a0af02c83a32cec8373744c829d154c8248330c774c443c72bcdeac72275edc70b75a3c6ea8d94c6e1b971c6bd8c3cc604abc7c580b4fbc54e8cc4c546bf5fc532ed4cc52bc68fc4ed94eec4d75383c4994b28c48c8f69c42c1f0fc3d89b66c3d167c9c3c3d5bdc39828fdc311789cc2ffa300c2f15f36c271229dc242f4d2c23b7906c2116835c1f15d12c1baac6cc13bda91c1227deec111d8d0c0f52212c079c0dcc057f26ec00e9294bfc8abcabfbe6f48bfad7ee0bfaad681bf5612f0bf5565d6bf4df7a3bec5e15cbe60fb95
  | 5, 31 => 0xd7fa0ffad7bdedb0d790dde2d6ff6668d6eb523fd6dc4a09d6d0bbc4d6a828f4d69b2cd9d666c8bed6407593d6110671d57fa309d5606d00d4fcd136d4d1495ed49753c2d47c5af2d3eeab21d3ac279ad37aa90ed3642fdcd358d672d33f4203d2948087d27076b9d25ede7bd23fc6b9d1fe7545d1715f33d15dc2fed125e927d11417e9d0a0c6e3d097add2d075d02fd053f139d015cb1ecfc571fdcf9ff8e9cf7bfed0cf70b82fcf0efa37cec774e0ce874e51ce603e99ce20ce2ece0b5fb2cdddb6b2cdbc0587cd5c4d4bcd3310b8cd314b80cd29aa0ccd1fd226cd14a7d5cced7415cc8c639ccc574c65cc423f64cc33d325cc220a6acc082abdcb43e61a
  | 5, 32 => 0xe5df0954e599fdb6e51bde55e5154afce4d0376ce4c2e73ae4abe725e475a2b0e4750cbbe392bb90e35b6e71e33f3f84e320b621e2af071fe28e700ce27bbd69e2347fc7e229a295e20d399de1d2ea46e1c89b35e19c1e40e197b82fe1930260e1663ff6e148ac52e0e7bb61e0b2f79edff3b5cbdf8d56fddf4cb610deb0e768de773887de5f8e9ade32769dde11f637ddce7fa7ddbcfea6dd94318ddd4b1cc8dd46b29fdd2dbc9ddd1c1f50dd188656dd04c94cdce5210adcddb994dcace1aedc50dbb8dc1d6fd2dc09cc24dbb51256db4bcd13dab2d7bcda5de950d9ca3b7fd975a5a7d917e2f0d8b6c470d88ddf46d8666491d8563d3fd8263bf5d81ce6fa
  | 5, 33 => 0xfab730a0fa95a45ffa7d66e1f9ca60c7f9ba4f79f947c966f9408913f93ea0dcf92029fef90ee7fbf86d27fff83bd458f7c1f536f6919c0df68fe74ff660d9b5f616e7e6f464f4e2f43fb8fcf3c7e93ef35ceee2f33a530ef323ba41f31ccbf2f2e8c119f2779abcf251885af2400f00f1daa30bf1d38d14f1149b32f0492d78f0160d2befcc06a3ef23e150eef781deeec3dea8eea6515bee94411aee78d9eeedaca4a6ed850004ed5a6fa8ecdfbb81ecdf50d3ecb4b53eec9bb12bec8bcd91ec85da5eec4c0ac4eb56db32eb406e1ce9a6ffe8e9a1889ee8eb3ff5e81fdfdae7fc74abe728c1bee71fd8f2e7104552e65d7e26e61e8522e61b94d3e5f4851b
  | 5, 34 => 0xffa14909ff612619fef1193afed48f75feba7247fe95e281fe8f5865fd530c91fc9762c1fc009ae6fbd5da92fbcdf31afbc865cefbba5517
  | 6, 0 => 0x35ba3ab0352b377033233110331e46b031c385d030afb9703023e9f02fcfba802edc42f02e215c902c7b07c02c0414902b271ad02a41b1602850a0f026e2728026803b70267b7d3024de6670246ec57023c5c2a0235f664023263c7022e91b2022292290202d62001c7e46101aca85901a9e3db01a24a07018fb8cc017483980165a99a015eef17015ee61201584eab013fdac3012f8ce00122c2ba01227c2c011865e801164f92010f0fd300f948c400f5f6d000f00fcb00eaf76c00cefd4300bf18a700bca64900a601ac0079b7ae00776b8b006f3cf0006d69bc006d02b8006afb0b0061f6630049d2460043e393004313db003da20f0039050a0008bc19
  | 6, 1 => 0x6b4e2b806b40b800698761a0694e2e1069069840682dd320668e92c064384c10624c84b05f4a11405f12aad05e9152705dd9ef005d7dcd605c99f4905c3c28905c0cd3405bdb14005bd4aa705bcf4ba05baea9f05b5feb105b5ac3105a2b042059f1d87058aa61b055994a4054eed3105495b4e0547e93d052c449e0525184405247d6d051bdbee050785ba04f2070f04ef910f04d76caa04d6835104bded0f04ad93d704ad838c04a1bb4b049b0f220493a2d604530b5e04421e1303f9994303e23ff403de79af03de198503d0493d03cb9adb03b907c703b614af03b21bab03b0fb2603ac8c3d03977561038afb1303822c080369fe840361a9fd035dba4b
  | 6, 2 => 0xa5f0bae0a5a9dcf0a3abfc30a3409e30a26dd8f0a001d7109d9a6ee09cdf02f09c722a309a360b809a2f3b5099eac130992898409824a87095b0d2309546d960934d9d90932b641092af53a091d85fc090e635608febb4a08fba64908f0481d08e98a9c08cbdab008bd4ed508babbb908b04d1a08a986400894c38c0875337708627519085f7c5e0853d325083e5d5e081dd11708183b5908161621081073b6080ee65a080a17ad0809723208053f0f0802035c07fe954707f6409f07eeb0f907e7742e07e73b8c07d32e2507c5064d07c40fca07a6a64007890ec607802f330715f1720714161c0713ad91070be0a4070bcdf006f1cb1c06ded17406d65816
  | 6, 3 => 0xe5e118d0e2459f30e03f4870df202140decd5ec0dc001ce0dacb0f10da3493e0d8e2aaf0d8457800d75d5200d4b6dd10d4762a50d43624c0d41604b0d3ff5130d34b8230d1f77070d17fc840d02119b0cdd0ed10cda2a6b0cd3e63e0cb913e80ca964e00ca609070ca3b5de0ca267c90ca0c7f00c781eb40c6fc85d0c48fe980c3c61730c1d35db0c08a2a60be8930c0bde5c360bdc8b810bd584580bc6051c0bc1f8050bb2b8d70bae39540b9b4ace0b986cf10b8dbacc0b81d40c0b6d83180b43f3320b41294d0b3a37250b368f5c0b2d9e2f0b263a540b02e0320aff4d7b0af37c800aed696c0aecedca0acd29590ac4a4e50abc78860aa6a6480a8349a9
  | 6, 4 => 0x12a1e88d12965ea3125d141d12547cec1252d302124896581236bc221230930d122fa8b61213f5f1121322e311fff85b11f7fb6711f7030d11e7797f11b2c8ee11ab75d011a7a0ac119b3351119709191183f578117b8de51174cd4a1165853c115b2ae1115559fa11511858114e7114112b4a6111236e4711087dbc10e9743c10d11bc4108fe76910752020106f5d4d1066e3f510658c34102a464110229977101c4e21101b929f1018fbca100fad0a1004eba40ffb10dc0ff3fa090ff0ac860fcc97700f9671c10f5bf4b00f4b44350f2c68130f25cd8e0f1c3f640f0f1f650f0da69b0f03be700eda8e100ecf05060e93ee180e863d970e8208ed0e7d47de
  | 6, 5 => 0x17605be5175f7944175274d41744698f1714bee917024b8716ed3e9116e9d9a216e9070e16e4810716cb3eca16bc98a516ba8a0e169f489b169ccdf31678d054166eee131665d0401652178f1648725315f51c0615f13b6815c337d915b9c4b215a9e46615940dbf15841cb61583d7441582f96d157ce86c157c3015157ba63d1545357714e7941214e448ad14dea0ce14d661ca14d0ee8914ccee3414c77cbc14860a9c147fc18c147aca2c146dd6781456bae0143b60e91432eac0142663911420247414194460141157d11408f3c713bb194813b47df413a6fbf11396ebd41383e04e134452dd131a389a1317227b1309054812f7011412e39ff912a5ac10
  | 6, 6 => 0x1b2384021b128c681b0c17561aff948a1af901051af021f51aeb1b4f1abe177b1a989c001a93166a1a8d0e1f1a8b3fe01a50b2831a4b54d01a38bae31a0d71181a0607e719f15a7819eafe1319c7d2d219c288f519b4ec6919afa01119a7f90519a478be1995b4d719853d64198531bc197ff4a019623c73195e11eb195b466b19530405191e849219148df819109d1d19068c9d18f0cf6818ea42c118c5e1c118c1e65d1896d946188f0ee9186b5af918691817186129df1845de44183d08cc18394f141834616017fa1aa317f36d7e17f2937b17eb03f117ad8ea817a83b9a17a688d017a12e9a179932f31795def41787dc3d178652cf17733db417715b6f
  | 6, 7 => 0x1e308c581e27b3661e0664e01e03d3b51e02c0b21df737701de9fa591de4827b1ddd21931ddba9011dbe481b1dba0a7c1dad68fa1d99b4211d9146751d7981861d73d05d1d4838e21d47c44a1d423dc31d331a4d1d2bf3d81d1f8d3f1cea35a31cdebf121cd0aa841cc602dd1cbea1e51cbe5c741c9c02341c7ef8e41c7d6d301c7c80b21c76b69a1c73551d1c6a84881c5f07571c59abb81c575c201c4665d61c1fd0cf1c1442061c13d0191bff5c5c1bf2fc2c1be286bb1bcad8221bc67aa51bb49d061b9a70681b9167dd1b8e68201b887bac1b7c5f541b6c85211b55c5bd1b4ee8f31b416a781b3e049c1b3b71871b3724c01b26c3d51b24c4731b240912
  | 6, 8 => 0x220bb7e421fe29b021fccc9e21eb19a321e042a421d978dc21d48a8a21b870fd21ab03e121a21af2217d3c59217746ce2171f8c821704b74216654b1215ff0c62156111921527a2d213199df211ba46021083ac720f6176c20f41ac620f1683d20b4d3cd20a6b53020a1acbb209fa5d92090b07a2066e6cd205b3c542059a3822051c51a203e6b4e2038a1262033a1d5202b61002004ff3f1ff5f2c61fdd765a1fb5e1391faa0d641f9da3bb1f912e6f1f8f9bdb1f87a00e1f8681821f75bba41f6b20301f54ea921f3722341f2aaf2e1f16802b1f09c3bf1f04834c1efd56f21ee8c5db1ee2ebae1ee2e0dc1eda8c531e8f95e91e898bb31e85d2851e65352d
  | 6, 9 => 0x266c655726666f432652310c263485db262a27122617ee672614177a260e3791260bdf7625f7dda425f5b6ce25ec532c25ea22c125c964b725b9dcc725a2abf225a0feaf259ef79f25999f7325990d212594cb09258c1f26258b37e525893534257bf662255941e4254c146c2548d3e225013dd024faecf724eb7cd124dc0f9e24d38dd024ab81e9249f4222248162f32459081e24480668243a4f892435fa3824115614240d9f2423fa636723c610d923c24d6c23a8da9423791f922376a81d2349d99c2340657023137fa122e6679322dd278b22cb4d0d22c8103622c1e4b122c04d7022ba62c922afacab227d9092227430f0225ad61922479577220c8d83
  | 6, 10 => 0x2a6e04be2a6826172a583d8f2a52f5ec2a37f1572a2900cd2a1f8f982a0c23fe29f5989f29f01fbf29ea059129d3d67029cdc06629befafc29a0ded1296eb828295ed50e29467e3e293b9276292d1308292997d8291b97b12910b5bd290e566528fb383c28de486c28d40ee128ae128a2875561828735a9a28694d71284e48dc282923d5280a46b527fb549927f855ba27f1c1e227ef1b2f27e9b06a27d15ef727b965cd27a9b3f72788d4ea277e7384277d388727672931276172222725340f2724a2e12721ccd6271e6cd226f7b5b526f03b3226e6e67e26e5e3c826c6f05326b00da7269bc0a0268a9be426833b19268029f026788b8526780191267065c1
  | 6, 11 => 0x2da090572d40df8a2d39dc832d1c918b2d191b5d2d16e4ae2d141abe2d112eee2cfdfd5d2cf36aff2cf0a07b2cd2dee02cce54432ccabb3b2cb512ec2c919c052c8723562c6c1fe02c5341d92c533c472c4712932c33ea6b2c2e97792c2e7f762c2704f32c257d122c2481dd2c2258c42c1ab1222c1207f62be4a2f92bd3dee32bcbfe9a2bca54352bc403dd2bc3bc362bbce5882bbb7a252bb51fbb2bb1f83c2baaf3152ba58f602b94480c2b87fe412b843a502b7f04c92b76ef2c2b53cc932b4f6d8a2b27943d2b22e9372af684e22aeb04cb2adebd6b2ad7f6ec2ad0ed852ac17ab52ab7c2f42a9912172a9652ee2a914c7c2a8dac8c2a7a82972a6e952a
  | 6, 12 => 0x31c3429f31bfdf9c3192f4db3192a24d318ee0e131892edc3176bc31316e1da2316a69b9315c813d31499a1d3135d8493109056031088d693104fd8c30f7aa1230d3299b30cc932930bf0f1130b8a9cb30ad53f230a149b4309887f33061662730473a9d3046abcf303a369e30298883300de2f72ffbf6052fdfe82f2fdcb5602fd1ff0c2f974de82f88d8b12f7e15792f7d453e2f76c13c2f7380582f5ee1b82f4e4a382f3c8ab82f2e0abd2f1e7d5a2f1d20d42f0647762efaa1c72ef3bfc62ee0303e2edbcdb62ed82b142eb322642e7f484f2e7d94492e7610682e63dcc92e5da1e52e39931a2e282eee2e1e56e22e108a1e2dcea5572dc1cd592db250b1
  | 6, 13 => 0x36c00bef36b8846736b7d0f036ab19bb369c9e3b36952a533690e240365737923633e64936315b36362f9ace361fdd443610cefa36088cfb35fa2fa735cef79535c6de2635b73a0835a316d03579017735628504352e4267352727a13525287e350a712a34e55f6c34dc302534d7d33834cdcbee34bf890634a10575348a3ae13486bd01348532f43430ac343428f1313410f99133aca8df33ab8358338e7bf133427b33333655433335537b331569ed330232c632fc7e7c32eccca632ebf8c132df8bbb32cc899e32c7717632c4e99032bce5ac327ae4c0326baaab326031ed3254727432535b4c3250b3c53242f31f3225f99e321e1cf2320dba1b31d7e946
  | 6, 14 => 0x3c02712e3bf4934d3be4cc313bc222783bacd3b53b938ad93b76290c3b758bb43b50e3f83b4212873b41f1dc3b2ab8db3b0aee9f3b07c79d3b028c9f3af777873af053bb3aaa481c3a9564fe3a6d1a363a3ced213a2b89463a241dfa3a21a18639e9a67a39e3274f39ac285039955ad539952b0c397a56ea3971a236396bedae390bff3a3900d65238fab9e338a5cb77387d024c385fa9673845ff20383d73db382f764b382198ad38165f953808cb0637ee0b2b37d4257637c2390737bad9ad37b5c90137b1beb4379a01c837894d953783c7ff37741fea377128e83748ea1d37178ada3709fa303706925236eb20dc36dbafa836d305c836cf07e736c4661e
  | 6, 15 => 0x40b8d71a40b46f8240989e2b4096188c407b1dcc40679c5640601937405e4176405791374040f86f402e5661402adb81401fce32400c4f9a4003ad2e4000eb013fe41e243fcfaf3c3fcb34d83fb228963f90fa7d3f84fa7c3f3c58c53f1e60853f0a16e63effcd7a3ef428f23ed4462d3ebe7fca3e9a4cb73e6413d23e6371243e5979943e4454293e41a2a03e3fd4343e32101e3e2bce9e3e12113f3e03b6c73da69b643d9ea80b3d93c6173d7e42e13d576a743d46b9003d3ce73a3d2aac353d2a787b3d2952bb3d2647493d22b5773cfe8dda3cf9de273cf66af43cbacb083cb74fcb3c9ee8da3c9bd1dd3c91bf083c4329ee3c3d5c133c27e5ce3c147e25
  | 6, 16 => 0x449ca37b4468b9c244686d604466c474444de66d4425e28743e5452543db06ab43bc05e643ae826b439cd681437e2b72436783f9433a956f432e3d6f432846674300225a42f603b842f0dacd42dd455342d192e942c7556742ba2ed142b23bd4428902194288ff1f427ecdc9427cd0bb4274edd6426801244267882d42646155426192a2425dd7de425bff87424d12df424ac44f42410cd6423b15b8422a8bc54213b8234207d72341fea7e841eeeb3941e307f741d5388541cdef8241bc3f0e41b3256541a1380a4191a47b416c130a414a049941365744412ee9bc412403874104385c4103154f40ff67bc40e41afd40e0171340d6523340cd283d40c948fd
  | 6, 17 => 0x498d8184497235e94961e8d7491523384905f34548d4aa0048ca1ecb48c2369948bbaacb48b9abc048b79d3048b547e0486b20ea48673c39486110c44860a24a48468e6c484644d2482c6ce9481110eb47ec2eb047e9fad347e7a2b847db811f47cd91bc47bf5c6247b5c43d479dcd6c47983db047964582477cc1f14778cf054768b009473cdd0846fdad3346de4bb846c2b57646b72bef469d6c71468d944646862b64465b5ed446546c29464824b34647d7584631f2f7462c440b46277e0246223e724610a05245cd8b1e459ad249458723a7457ff7f1457a8313457201f44563d200454f2dda454583134509536644e4af3b44cd837444b42e3644a92c33
  | 6, 18 => 0x4dfe1f244de318184dd4282b4dcc17ce4dc3db304db04c6f4d9d95e34d964efb4d6e85b64d59cfae4cf72fc74cf45ce64ceee8af4cdc1e2f4cc54df24cacb0c74cab88fb4c9f6b8f4c93a10d4c8489b64c7f36e74c7b40984c6af6e34c4badff4c4209b04c3b2f7d4c25bd8a4c0f2eef4c0ea6ec4c0dd2694c058ea64c0030ee4bf38f774bf22eb04be35e164bcf7b794ba05b154b87d0634b6512884b4d31944b4001ae4b3454544b1ed9a64b1966184b181a7e4afed89d4af2960d4ab80c3a4aac5c004a993d914a93ba2c4a92863f4a9209f44a8592a04a70c6a14a5e43ba4a4e48e34a4b07464a4673a84a37c8354a30c0984a1e79c649f4b76449d1f58b
  | 6, 19 => 0x52de6eec52d8be2552d5ebf452d32c8f52b8185c52891734527ed1d2525ccef6524c9c0f51fba45451ec744551d57a1f51b806e051ab48fa51a7603051a2f59f5197fff0517de92b51618c43515c06ad51551b20514f3c4b514959c95146a0e6514188fe513aedfc51322e1250feeb6f50e238de50d5ac1450c521b050b55e9850b3ee56509739225090c3155074149d506d6901505aafee5027022e4ff89c0e4fe9f0c94fe2f77f4fa790624f918cd24f8ed2044f8e41984f83f1dc4f7c53994f7017a04f5ce3fd4f582e314f53c4474f495d074ed472714ec5a3e44eaf7d114ea4d4084ea3c4f74e71eeda4e5ecf374e5aab494e59d8e84e57ce574e3bd48b
  | 6, 20 => 0x57ed902457d4ba1457d12b0a57ce824557bef1b857bbb54d57925698575c74a55755b60e574d0e105746cf87573a8f365738371b572ae9765714936456cd565456c3c73c56a310dd569431ab568834af566253cb565fac87565c28cd561bfb5a561349d9560e92f655ead21e55dff02a55cf9c6255c1868e55ab3d3f55aad32e5576b60455731b305570ba6b555e70c65554e36855429507553e725b553b33255519d10c5515f9ee551591c554e631e3549e58dd54866994547ca7b2544e692254166b1353ea4c3753dc018d53b9ba095383258a5377997653761e36536f327253697bf153442c5c53204c635317ee90530873725302e18f52f4755052eee231
  | 6, 21 => 0x5cc635ce5caee4b25ca404d95c92c7c45c6544dd5c550f695c4d4fe65c4045345c22728e5c1909145c0b5db65c09df265bff8f245bfd452a5bf8c5355bf4d8375bf180895bf07f0f5be7f2bd5b7976b85b47b0f05b456ffd5b3d3b3e5b310bd45b2a6b685b2432275b1caf255b02ee4e5afc2fd75af0ef785ad9f2475ad8fd485ad791c55aa454ee5a8a4a3a5a8794095a30ec3f5a299b1f5a24d20759ffe42e59f62ddf59f0224459eff8d959e42eec59e3797959c74b2659b4e2f9599edd46598c4ab95960d6af595f8b41595cf0b0593e8c50591f80a658fc078e58ee28a758c6454d58b8d3bc5899a6ba5860603058547bcb5843d4865827b83d581e7e9f
  | 6, 22 => 0x624696a1624064c461e8d68661ded38861d9ab9761d560d0619783c7618518a66178cddf61260e8260d00456609d9f18609d70f16095c88e6090c66a6055fbde6017f9c6600afdb8600482b95ffa1d6b5ff7e6895fef42155fda3fb55fbdad035fb9dc645faf016c5faae0665f94b1935f56fba85f2f7b505f2f02bc5f29ece05f28a0025f1b25cb5f16df6a5efa79085edf9cce5edd89255edcf4885ed8a2835ecce7fc5ebab2255eb9246b5e7e8fdb5e68b1615e3ab62e5dd2a7445daed40b5dabf46a5da5c1ad5d9d43ab5d9d3f265d9264eb5d915def5d6d532d5d5f2f785d4ef23d5d45d2d55d3420945d1c1d945d19c5795d0117be5cfff10f5cdf53cf
  | 6, 23 => 0x67ae2a06679ffef5679d0d956798362767798289677365c3676cbf2f6727b374671211d066e960f666e2eafb66ce143966bec15e66be18ed66bbd4df66b457f666b356656688ba68666e3e94665c4dc8664888fd662b972b65f87d3465f68f0d65e76d9d65e6111765ce607665c63b0265b9415265b2e82e659184ac6580561165600f11655153df65333af3652030c565112e01650f90bc650e42f764edfdba64cb7b5464ae765a64abdf9d64a35fe3649a1e976475cc64645893fd644588b2643ce27463ee5ec863e09c0563b7f1a863b50c31637be9d16351c63d634356f56312f00762de11fd62bee4e562b402f16277a74e626434666261cfa9625d2414
  | 6, 24 => 0x6d7b5a1f6d6bfad06d6393a56d6071ea6d4517226d3c1af06d3891da6d36bf876d2a16bc6d0e7f036ccda9ea6cc31fea6ca844236c9c71ef6c9961236c88ece36c82b2096c653ba96c5679766c5073016c1ea0286bff33316be169586baefc026ba3809a6b9f53b76b94768c6b90d9976b5023876b3bed706b3037766b2fd94b6b1fb6b06afb5ab26af40a1c6adb7e706ac68a7f6aafbddf6a9845536a8393806a7b60906a5e8be26a2cac5a6a0c84ff69b4808d699d5ead69408d3c693c5f9469047abd68cddbc868b01fa468893d606860f47e6853a48b6844c6216826e22168254786680a38c467f6105e67f3c00f67e81a7267db761767bf8e2867bb39f5
  | 6, 25 => 0x723ae934722d2763722539d072140e69720f258971f9e9ab71d1609771a4c690719d126f719471627189e8e671691e23715a97777143c3a37131ed1d7131b1e5712ee3c6711796af71039af07102565c70f98c1f70f13732709c4ffb709ab969708c244c7084d34e7079d3b1707902fa7052d2ce703a92797012390b6fcf7c816fc53e256f82a9006f8176416f7f40316f4fdf7a6f46f5736f30cd0f6f21ee3b6f06ab756ef85d186ee6ac826edbc8776eb69ca66e91ae026e849be26e7d846d6e4dd0e86e3e271b6e373e686e1215366e03d5726df3dd1c6de07b1d6dde3fd46dd934836dd754a66dd013ed6dc70f446dc45a186db2ee336d92596a6d885acd
  | 6, 26 => 0x769f5ec3769c4ae27692cae276521dc876435005762c0be2761e716c76132ddb75f4156475f36a4975f2662875c8bdbd75c5a1e375c340cd759ac684758bb7017586da30758480d3757f238875717c26756e872f7562bc2e755ee2e3755aa3947557a3307547ea43753b017a7537d8f57518d8e87516c4e0750cf7fa7500478f74fd5a2774e31f2774dfa06174c8ebfa74c6a47e74694d4274491c0a742702ef742152b17416f0b773fdb6e473a9286073961d1573922bb4737a15c2737557697364c2207363ab8c7353dc9073512ea6734c6fbc7348613d73234f7f730cacef7308860b730802a873066a4072f4a3d772db4ed672a07875726e4e807264b0fc
  | 6, 27 => 0x7cd7e8387cca58e87cb428087cb36a097cab7bc87c9fb3017c8753ea7c82443c7c7e66197c7aab1f7bb30d487b9582577b6846b47b67d07e7b47b9167b34d17e7b315da37b26442e7b0b0ef87aefe81a7acdc6e07ac46f9c7a71a67f7a704b137a28d82479e5942e79aa718a798ab6be7977ab73796ea5fc7967948c793e017b793641bc78ea1469789841c8788d8e0a787c735d786435df786050367847989678468eee7812f4dc7812189778030a2777f54c3577cadbff77b2523177a9a60077a11e7777a0dc8577944ff47762ca2f77539cb6772e0f1277283e69770b2c2c7706ae8976ee0d8476e8ca8a76e6994976deffae76db5a1f76aa37e876a8504b
  | 6, 28 => 0x8295b6668289ef7f827af74282790f478268e248825c44dd825c397d822be339820d106281e2777281a1d2ee81962525819411788186a3a881754c43815d330f814eff5f81414c05813945ee81241a48810e87c981082f9780a174e3807d50ad804aa842803f21b7802ea6a87ffa2f217fe0cc297fcf8a267fce92327fa2c70a7f8b26dc7f7cc8e07f7a8b0b7f77260a7f735dae7f7023cb7f6497fa7f32f77b7f3042727f2dca2a7f29928d7f1afe947ef9540e7ea4ef987e884ca57e878afa7e72300c7e5464c77e520e347e4c20e87e05674d7dc513917dc441be7db385cb7db120b97d92029f7d8e50ad7d4d87d47d38ae087d1d8efe7d1d5c6c7ceebf1f
  | 6, 29 => 0x892769ca88fcfe5588f4c7a688f0aaee8883a78188567f49883868b88834922f882683c688263da4881e08338816961c880d71978802ff8c87db345a87d9468d87cb719787a6e6bf87a14221879abf578788fb9387728b928762acfa875d8dfa874ee1168742b34d872d17218709f06a86c7f19c86be79dc86817ed28662ba59863ea1e7861312da85fb79d585f3db8485ee600a859531a0856cb53a8546e173853577b68519d3fd84fe9bf784edb90c84b03fbd849635ef846a341e845b261084555100844e90658440217b843a4b69842f7ca0841738e18416f88b83d9dd9e8375a10a83639dda835162e18330cff7832e4de4831fa71782c13d1182ba4ec2
  | 6, 30 => 0x8f8d2c5e8f8064768f76f1858f6c71858f47f6cb8f3a2b9f8f2028f18f201e898ef35b6d8eb321c68e9f22b08e61a22e8e5066b38e49bcaa8e3418d78e1f85a98e14cf258e1117788df33d508dcf7ce58dabc7b38d95146b8d9246d28d8bf1178d84678f8d7584e38d6c01208d63def48d443b588d34781e8d2603708d164d388ce4eb9d8cda16048cb3c2618ca8e06d8c989b5c8c666d208c3c2ec18c324eaa8c2030458c108c878c0b854a8c06b8bb8bea60388bde55c78b8474438b05742a8ad97e2c8ab930ab8ab8db178a6e46338a1e2caa8a102c4189f8c73f89e7229389d54c6a89d2d5e789a3029b898023d58978d0d78971cb0889520777893ed25f
  | 6, 31 => 0x967dab84967bce82965f57919643c2e195f9a56095f2b3f995d689ff95b34ebc95a5e4cb95a1d351957de1ef95787f49956f85b495548b13953275e5950b466794e6385a947d7b3c94670ae393dfd4dd93b4e9139332751b9316402992f9715d92d3411092cfb5e192c6356d92b9cef792a2cae19253ebcd9244e34b924218d392051e7691ede6c491d9defa91cb8ba591c14c0791aae3c39173d2c7916c5d9b91634ece9110930d90f6086f90d80cfd90d7380b90d0b67690a365909088cb2b90872c15906b09909065ac9d9060a82a905f9a1d905a182e90586ff690465d15904637ae9043d7499041e03b90044a908ffbbb4a8ff2190b8feb6c898f939e75
  | 6, 32 => 0x9cd28f0b9c9e5aee9c8fb0bb9c5f39e29c4138ae9c14a18f9c0aaae29bea78d89bcbe8b79bc306089bbc95dc9b6e4c3a9b6c50269b2760779b0678d59b047db99ac53a0c9aa86ef09a95a4709a650f3c9a58f1d09a58369f9a3b353d9a1cda4699fce968999ce4579974d9cb996a3ace992edf8b99223cce990a3bb198cc9cb498c9653a98c1f28498a810f198a29bda989beb6d9897504f9878baba986e8e249852c3d2984a5f6c984448d598224983981f9e7598171145981609739807cf2497f14e7697eef11d97dccd5997b275f897a6fe93979ad851978d54c59776d2079765e2d4976174bc973522cd96cc909a96c4e8f896b8c66996ae225d96a1c1d0
  | 6, 33 => 0xa520db0ea4c303e4a4c22295a4c01a17a4bc1bd9a472078ea3f0d841a3ab0e28a39a3cb9a3969771a3656232a342b860a31486b0a2f22813a2d0be7ca27b26a2a26c70dda2643314a2030598a1f27b6ba1de6aa1a1b590d1a1afbe8da1aee227a174f2b1a1698f59a1575764a14fcf39a13f843da1277c25a0fb7826a0bf5c13a07d0913a064d6dfa02f422da0179baaa012fdf39ff40f549fd7c0789f8f75089f6a13ef9f63fe959f42ad6e9f2bfd249f0db6649f0494fe9eebb4539ee6a21e9eaaf3989ea0d4579e9a931b9e887e6b9e4272cc9e2d8fae9df758a99da9695f9da0fb169d97047c9d62fe539d5702039d4f9ccb9ce838699ce558d49cd88e71
  | 6, 34 => 0xaad16e67aab61a06aa7d7d87aa7d3e71aa6e22ebaa5d8b1aaa595732aa2f3252aa2d2622aa15ce6fa9e5bd60a9d7e5c8a9c8985ba9a8cb02a9a3d625a98e139aa98bb3d4a9823634a981fa63a96dbc16a961890ea92d7c66a8db11cda8b7a026a89c2bf3a84b836aa849c0e7a8440b97a82b5118a81127a8a8043dada7da8b9ca7cf13d7a7bf2287a77e7d4fa77c81b7a76692b0a7586387a74dc391a74af752a74811e7a73f8580a719b93aa7113af8a6ee0fb7a6c4d3b7a6be698da6a51db9a68e2e68a68c02ffa67d92b3a64a6684a60a5880a5fda5d1a5f9bd52a5ee08e8a5ec1ea6a5decea1a5b94ed6a5ab6db6a58a8dc4a5851613a55693aba543485c
  | 6, 35 => 0xb363e396b350dc5eb347565cb2d4b8aab2b55145b2841bceb25e1e9bb211b9b6b20b4245b1ebf206b1e71873b1d3ff3bb1bc5307b1a93ab4b16e9272b146761eb1106ea4b1075e0bb10379b4b0dcce94b0bb68efb0a4b11db0865f9bb037963fb02ed5acb003f59baf8f2850af8a5960af4577d1af057543aebaa852ae91b2fcae8a392dae3213d2ae286348adfd41e6adb6f209ada0b0e5ad954c3aad877d29ad7d655bad621ad9ad5dd572ad40cc1bad39f1e5ad2113dead1fae5facfde115acf9fdc2acf71f1cace13bd3ac8d3fcdac77773dac5813b1ac2a5c01ac242068ac032841abd47cfeabad4d25ab56c567ab4ae430ab308713ab24d6baab08dc00
  | 6, 36 => 0xbc7d0ab1bc1db689bc0704cbbbf143febbdd3b2ebbd844c6bbbe25c0bb9ddd18bb652c42bb528868bb4261a3baf48724baeda7d5badc8db1baa0cbffba7c5326ba427324b9fb4c30b9f91bc5b9e19d4eb9688243b92dd82db918fceeb91064fdb8f8059db8be5079b8b322b8b8ae3b26b8a62d92b87e201db876e661b83b1ad3b79efa10b785a121b74640f0b6ffe708b6bee06ab6be00feb6876209b684b211b681bb6db676999cb6719b3cb6694222b632cee7b61f9b23b61cc1b9b6151a94b614ac9cb5fa4bc6b5f1fe35b5de8c2ab5dc9762b53b204fb526ba9db51afe77b4db2227b49c36b0b461afb7b41ee5c3b4139847b40e5e20b40c20adb392e37b
  | 6, 37 => 0xc69fc6a7c694ca10c649f363c6433f0cc625f97ec61b55edc60ff8f9c60a7666c5fc5f16c570a073c54f7f07c53f3af9c532a0f1c4a2cd35c4779a92c4467f3ec434215ac42c5929c3e648d4c3d89b66c3cc87e1c3c3d5bdc370fc3dc3593eabc2b3507bc271229dc263e6bbc25f196dc2503fa4c2317eaac22f2854c1f745e6c1dcf752c150f5fec0e71cedc0c63330c071f3cdc06ee36ec057f26ec02cb8a9c026b5afbfc8abcabf9e2d90bf7f6a0fbf7aea1abf5a82edbf40985bbf1a5ffdbebd2131be960c34be9516a5be7a1e30be599f45be2274eabde2475fbdc84dcbbdc69b94bd920d78bd6c99cabd4dd649bd410609bd3ea4e3bcd2b2d2bc861fae
  | 6, 38 => 0xd1fe7545d1d34594d1cf6918d19c2ab8d18efcf1d1715f33d169122dd15dc2fed1042580d07d60a2d065d49ad02fc3a5cf9ff8e9cf7cbc58cf377e67cf1bb415cf19e7a3cef7d71bceb7e160ce7c2c1fcdffe3aacdcab293cdbc0587cdb16f6dcda8d4bccd891067cd6d3d94cd69fdc1cd644871cd6394eecd580282cd3843c9cd314b80ccf0bbf9ccd99029ccd8657bccc6e345cc8f3946cc684ec1cc54d29bcc12e406cbb7b2e1cb3328d7cb0c5b80cb017b58cb012b74caaaca9eca1de8e1c9fca4d6c9c20ec2c9872c5ec949a14ac8f6cb2ac8ad02b5c84776fcc8373744c7e8805fc7c77ac4c7bba1e3c7aa28e5c78848b9c7501c58c74d04f5c6f4a454
  | 6, 39 => 0xde0875c3ddf979cbdd9edbaddd571168dcffb692dcd9a4cadcaa2ec1dc8c6b7fdc823f19dc7d2b48dc69428edc3eb23ddbdeeb29db3143c5db22d701db1ae542db123b0fdac4ed1eda383ba1da284564d9fb5f01d9db04e5d9d2edacd97c7611d927bc43d8ffafffd8ff1e36d8e85ef1d869592ed8563d3fd836b5efd790dde2d7789a96d753c0add71f0e84d710bdacd6e8a4f1d6e41c11d6e08bedd6d0bbc4d6b68496d69fdbeed69dedb0d65772d6d5768de1d5720decd56bea50d54243a3d4e59947d4d81e08d4bc8267d46e4828d3fa4615d3f13ecfd3bd50f6d3b8fabdd3ac40f1d37aa90ed36e67a2d34de61cd336dd37d325e1cbd2c56facd23feb39
  | 6, 40 => 0xebc00381eb9cda82eb37edd5eaa0f1d5ea175907e929fff1e923820fe91f021ae8fd9b19e8f369efe8d01fafe8b8ab2fe853be82e803160be7d642afe7b9ed91e75e9919e7144973e661520fe639cadbe5f07051e5ebf05ce5aa64dae561e666e52d6c3de3cc6e79e3c94dc2e3c6d158e3bedc8be3a2b4b2e39955eee33dda7fe3151c46e313646fe2fe0a2ae2ebfc26e2bb3328e229a295e20d399de1fd8e55e1d2ea46e1a0930ae1267b5de1110183e102a2cae0ecbf1be0d794cae0b9a690e08205a8e0621de8e023cc3be004abd1dfcd501ddfc108d9df88a52edf8564d2df805808df5718dddf396839deb2999fde99bb98de8812cade35e7f7de32769d
  | 6, 41 => 0xfd0c2f4ffca7b326fc6b8046fc5709f4fc266fb3fbcd62f2fbabde08fb9750a0fb8bc65cfb09690efafd03e8fab020c6fa39ec80fa316427f967ed6af90ee7fbf81dc092f8093f92f7d03b46f7931264f6ef0723f6e8349ef6919c0df66b7783f651dac6f62eac19f5e86244f5b42869f5861174f5430e73f49d0d12f487bc2bf47c3ea2f470f032f3c1b82cf39c68f9f394dffaf323ba41f31ccbf2f319123af2a9c04ef2871c0df251885af23ae53ef22c5d0ff20819d5f1286797f11dc406f0813c4ef053372df021684eef74609eeee24b9ceed9b476ee544995edb8798deda0518fed50524cecaa11adec4c0ac4ec03316dec02c7adebf6a754ebeb83db
  | 6, 42 => 0xffe0c320ffaeea79ff70b641ff612619fe95e281fe80d45cfd8be9bffd899608fd2e97ae
  | 7, 0 => 0x94a91aa0931d26308e98a9c08a606f008627519085c326a08314bdd082669e90816162107f9c36c07f9164607e718ab07cf29f40795faf907917b0407890ec60773fb57074e33b2071ebcc606ffc3e206b4747606a471e5067d842d064bc9070637c8350630c5f605dba0bf05b0d5000590274805495b4e0532d2370524e8ab0517e20304ea83da04cf90f30484e3e90471c2e40461c898045c739f0423d2b6040130fd039a82b703988a63038afb130374ca33036c1df30342cbb5033407fe0328b29d02d37a3b028e4848022b3d7c021787e801d94fd201ca6b9b018e690b018511c700f5f6d000ea3eb600bea4e10085ffa000354fbc002f48270012918d
  | 7, 1 => 0x12e4438b12e418d712e220cf12e0d27012d12eb212ae333912541c361225979d11f57b2b116d726e11514c7711236e4710deced510d0ce6c10b9696a107eac710ffc9cf20fb14d190f8770120f4449ac0ee725f10e9bd6850e93c9a50e61e44c0e5b61820e499dbe0e43bee90dd23b870d8893c70d7862cc0d7789570d5061c40d31a8270d235c840d1f77070cff44120cccb91c0c511b8e0c2ff16d0c2d57650be8930c0bae5b370b92635e0b8dbacc0b81d40c0b70e1e80b68f6050b56d81a0b2d9dd90afaed940af970610ad7db0c0ad79ab60a9db26d0a91a4800a75aa570a5a9dcf0a5667000a3643350a2440050a0eeb5709e04942096cb8e109565891
  | 7, 2 => 0x1cf1c0e41ccf4c5e1cb356241c73f0e71c6686f61c62757c1c473e2c1c152d3e1c1442061bb49d061ba6da851b6db4001b0adce71ace357e1aa077081a8b3fe01a758b3e1a5b00211a3109281a0607e719e4b47719d6e25419bffc4819bfab7f19ab192a1990580c198e96601986d79819148df8190492ac189a81251854c9db183d08cc1813ab011798af281789bd0c176fb065176407bb17496d561747ce40172babbb1702826616e9d9a216c4ecbb16808083161b607615653d68155fc4db15499a75150a5ed514f4bb0214d1b9a314ccee3414b3df7b1489e882146dd6781420255613bd58fd13ad080213a7d65e139aee79133936981332ca0113237ad8
  | 7, 3 => 0x285c6823283594dc277ffe3e2752c04226f8f64c26f7b5b5269862a32634faf425e941ca25ce8def25c5372925999f732549209624fc8f4624f7579d24e6f23424cff8b524cd70e924b2ec1a24b08675248162f3246a0b8a2429da5324103ef623fa636723a8da9423a111362399309c2347d4af22d543ba22d1ba1222cb4d0d22bf7cb9228c8ae2224a0743220bb7e421c7f000218a6456218638ff2185dc37217746ce2156469b2125b1672118d8ca210d10c320b7d74b20a373b7208cb32420814bc4201006e31fcadddc1fb4d60b1f8294af1f2f304f1ee2ebae1ed7b3701ec8714f1eb1f0a11df5c4f81de9fa591d4838e21d47c44a1d1ff9bc1cf48562
  | 7, 4 => 0x34481f54342a56d833fa941033e11ac433be834033ba9fed334de1f83318b5dc32c3ca6c32aa1efb32224e75321767923212c20131f4231831f1293e31e578e531a0f94e3176bc31312ec516310d147d30efd47d30d6709a30b8a9cb309887f330696d2d302f8f99300372b92ff888b42ff39f242f3d7c162f205a4b2efd31502ec4dfd82eb196fc2e7fc4b22e1905b22d5e9a382d5188b72d4ca52a2d0b08af2cc994be2cba5f7d2c79f1012c11e1632c03ea872bc5a8372bb51fbb2b528ae32b3e626b2b32a9b92a9ac7da2a6bb0532a45cddd2a035a8b29fe1aad29cdc066294b05cf2937db83292d130828cd630528b11dc8289f0ccc287632fc286f8452
  | 7, 5 => 0x3f2dadf23efbbcfe3ed3612f3ec4b5983e686bb03e30d9f73dc089333d90978b3d7ea3293d71fd593d323d673cd54ec73cc314d03ca819173c9d398d3c70c7283c64a6693bfbc27a3b8c54ab3b7148763b5f98d03aca21403aaab1e53aa5bf973aa3bb013a987e5d3a91810a3a8927f03a76391a3a6372fa3a1ccf353a11e4033a0064ae399ffe6639955ad53946a06b38c3cde8387cf532382d8f773803dcd337e2065137dfeac337d110cf37c41bdf377c0b1a376b9c2737604dbc374701c6374100aa373432cb3729f27336f8386a36c497c636950a243688a4d2364fca7b364afb8b35b6e279354adb58354550b73503913f34bde41134824e4b34615310
  | 7, 6 => 0x4a74d1b44a70c6a14a356adc4a319e684a217aaa4a19e0d64a07ce47497e8ab74971e1ec4910e1cf48f220d548efca7f48df894f48ca8c1e48b7e81148540728481bdd5b47e84d1047a7bf18477e23da47610a6f46e757da46dcf22d4691950d4665445a463f6b2245e52d8c45a270e1457201f445162fa04514e1d544e31715448b5d0a4488eff64452afa3442d3bf5440e787443ff470e43fb4dfe43afd2c343a9c88d4366279842fc4e1d42cda5d442b1834f427ec7eb42774b7a426801244266f78e4231e64841fa23cf418491fc4179e8924166a2b0413ca6b141166cf34103154f40eb14fc408d53e23fc572b63fb353443f7853e03f73c4e33f52fe36
  | 7, 7 => 0x58543af7584a720b57ffc895578a7e975774af4e5764ce9156d3c25555f8209255929e83558bd2ed55676c7a55440dc254d197f4547ca7b25431b23f542ddfbf53fc0a9053f8e5f453b9ba0953a8f60853878570534fdb715335d8b452b6bbfb52b63bad52a35165525e1569521e3a3751eaf81551750ba651737eb3513aedfc509cfade5074096d5047ce894fb638164f47ef4c4f0819274ed59d1f4e4c51614e30f2974e10be834e03072a4dcc8f9b4d5fb2384d4cf2944ceee8af4ce69ba94c9eb05e4c9d75614c81aefc4c73236b4c6c5cb04c2e2dab4c1021324be35e164bc193f94b3dd80c4b3454544b2460544b0721694ab507e34a993d914a8ac294
  | 7, 8 => 0x6661719b664606fd661fa49665de5ff665c078d8657bce9e655e8e426548b4f5646bf914645c959f6417b39363a5592a638246a26342e14462c6d83e62b7c7fd6261cfa96248e7cc6246842361db876d61d2dd3a616b7c26609d1116609ba7106095c88e5fc0522a5f445ad45f16df6a5f00935f5ef7581a5e4644e35e393cc15e1af6bd5d9d3f265d915def5d6817ed5d6152e65d1815015d0bef375d0780915cb715065ca404d95c37300c5c32b0175c0b5db65bef44c15bb5672d5b8f15b95b2eea535b04eb6c5ad8fd485ac353aa5a9b5d1a5a799ce85a1ac1b15a059c465985ff3f594545ac5943a200590ac3ca58984a595893e7bf5869f0c6585ccce3
  | 7, 9 => 0x763502c976010ff075b775fc758da5db7489853674391d8f73d81fa773921489730cacef720f2589720681287162bd457152b6dd7108289171039af070eec9b570e3dc6970c1f59770c097ef700e5ff36fec830e6fbe3d446fac034d6f43ea976ed23e3b6eacfb596e8225b16e7d846d6e55236e6e1721966e09f0ed6cc833996c9139b16c88ece36c6b07056c39e43b6bee0e686bbac6636baaaafb6b8cbb396ad97ffd6ad8fe906abc0d4f6abb4c916a8d10a46a8773836a7f7eb66a6356dd69d5be7169acb9506963d50068e057d568cddbc868bd135b68832f496801850267ee91be67da6bab67ad61466742a7d36722c01366f87fdc66e46e6666c0728d
  | 7, 10 => 0x87b0b1f68773b640868518948651125b864345b386355d738631586c8615ff2a8611fb408535915b85079a6384cb1d4084b1beab848eec4d84775ed3840950bc839cc6b9831e588782e711de8285a5d8826c8033820e3f9181f3a52c81e672a881e2544081bda61381974fd38170c2f181414c0581082f9780fa8eab80c572b980a8b227803470cc801c6cb180112c528009fcb17fcf8a267e7fc81b7d47f5177d3b9cc07c74ca947b43b31d7b3759e07b36f6787b31925d7b2108ee7b002d047a2080c579c53e6079b48614796ea5fc78fb876978ecff3a78dfefdd78c8bc007889b8cb77f8faff77e909c277d59424776fca41773a9c7c76933c36767c4387
  | 7, 11 => 0x99c9a7739933e1af990ecff19909388398438c599811ba8397e4107297c3ef529791bdef95e66fb995dce18f95ce48c6953275e5951eb3b894ad781794701c5493d89eaf93b1eadc93ab4dc99390b36493577b429324124c9309a0c393063c5392ddd80692a9353792a897a7926cbefc925becf99242763791e6dc7f91a70ae991276de29101a632905c2a4a903ff38a8ff3586c8f5565b78f201e898de37bfb8ddbc7918dd05c7e8d96fa418d7584e38d437f5d8cb5433f8c76a0dc8c3c637a8be51f988b7e8f3a8b6e36028ad97e2c8a9f1bda8a58178c8a2276df8a224c2889f2d53c89dcda8889cc1c7789cb9dc289bcef828945ac3a88fcfe5587f02f0b
  | 7, 12 => 0xb0a4b11db06180fcafbbda67af5ffbeaaeb8f7e5ae7a07f8adb6f209adb0dd5dad43dd44ad40cc1bacf52806ac49d75fabe4ca8dab19aa49aad1f83faa55b490aa3a10d7a93a9b91a8cd2faea8becbdba862bd1da837e8f9a77575f8a7624ee6a750f316a6d1560fa6768364a66aaf8fa65e45e6a5e5af93a59b2e7ea54674b0a4aa9c84a48741b3a3f3bc78a33758c5a2e072faa26dc4aea22d274ca1e76600a14db04aa0c6aa12a0c0f117a0aedf349f9087ed9f6991079f2bfd249e672afb9ddcc1c49dc2edb29da9a9399da523329d12b9ba9c44bee19c05d7a29be5d0a79b9190b49b7815739b725aa29b336ab59af8786c9a7ae06e9a4482799a2d34d4
  | 7, 13 => 0xcc774bb9cc5fc25acc0e4c91cb69ce5ecb0c5b80ca65ebfec9fb379ac949a14ac90b667ac8bf4a13c85246a6c6eb7dacc6c18d2cc6459ca7c6031c1cc5b0ec7ec54f7f07c524134fc3eb1aa6c300b2f0c2cb71f4c2c09000c0562c9bc026b5afbf99fd04bf1a5ffdbf06a14bbe4f1c65be31cb13be098c48bdca9c5bbdc84dcbbd78731bbd0f2df7bce42993bcc92f26bb9cd250bb8e6e19baf14e5fb9f6f76eb9d60c18b82b0be4b80a3c48b7b29af5b7794bf6b657f013b6497adcb5bb43f2b5b461f1b578acd0b50ba963b4826f84b40181b5b3fa7eaeb3bafd57b38ef66eb2e7a71eb2841bceb275c1e6b1c91d47b1918fb0b16572d0b0b63acab0b0c1ea
  | 7, 14 => 0xf1fa73d3f1f8a255f07522b8eee24b9ceeb4623aed2ee0bfecdbdebdecb91f5fec1e0d66ebd032e7e90685aee89f75b3e7e6b0ade529538ce4f1da93e4f15170e448eac9e2ca8151e2c0314fe2b96760e1c39079e18a373fe05f7f71e0561248dfd0cd6adf19589fde99bb98de7f93e3ddce7800dd846967dd1f91ccdb1bb34edb1a88a0db123b0fda383ba1da36c061da2fd49dd9c9159dd8961c4ad80fde76d809fbf4d7a2db09d731f690d39eb8c3d39cc05ad36d52f2d36c2b26d24150b8d1545c57d10eeb0ed10ba971d0f86a60d09297b6cf79940ccf783f5bcf42d5abcf073097ced1b316ce56e7adcd9cf7c6cd69fdc1cd5c8322cd592d30ccd99029
  | 7, 15 => 0xff58e3f3ff3d1588ff24d80aff083ac1fef32a86fe61c0a2fd536d0dfcecae0dfcd6a6fbfccc0c5ffba0428cfa244db7fa05d621f9dcbf41f8571a11f84a8b11f80465cef6efa5f2f6aee71ff5a74eadf3d81e3af3498f0ef3278f16f31ccbf2f2bfd55c
  | 8, 0 => 0x4c1021324b43cfa049d837ae4716cec646e757da449d41de4488eff643cfd02243a4cbbe4299a56e3fab7cba3e22f7d83cb817103c394efb3bcc4b8e3a0064ae3889bf72386dc6753860df7e382614fb36209e1533dbc03533ac4949308932df307f0a6530797d6f3069bd2d2d7c3bfb2d6782ad2d46a6c329ac8396292e66d927819342276f815f249d63ef2238b79e2232fccd21f40ce02142aef31d3ebfa81d291e511a6beff41a51558f1a20e56a19e4b477196939d21867ad1417c2485d14755aa714352eb412fd05a511b6e00f11795352108cbea20d7862cc0d31a8270cd29d6b0b8bbf6b076954520499b2c10460bdd003b9f87201c0cf2f002f4827
  | 8, 1 => 0xb275c1e6ab8e1314a888922ba837e8f9a4aa9c84a0c6aa1299f9d8c397e4107295546bd0950461149492ddb292a9353792427637902d5b0c8f66a91b8ac1d32889e954c889941c668899f1fd87aae0e1877f470c85b3ccb18397492681c95283809d616c7fbb0c1d7ea63c197db0481d7c40e7c27a98c065784995db759045d8745985b37278be20726d2f6e7128b49770e422b06f55a7b66f36b6b86f014b916a75398c69415288684ad96a679e3ab8675223226716b47363f39e0963e033f761d2dd3a5fecffb25f3220dd5db7a25f5c808a965a0f56b15901f2e356cff38d563a36375619d07f555e780a5514da2a53ebb6ee532b31af53206485509cfade
  | 8, 2 => 0xfc781827f3498f0ee604fcffe43a9cd7e2afe6ece0c63e71dec06ac0de2570bcdabcacbbd963f390d676da41d48d31c6d35f5289d175aa0ecea8ef3bcca5cfb7cbf192e9cbd6d1cbc98e47ffc972257ac3254894c18ac36bc1645d2cc060a091c018b546be2f0ccbbdaf6fc4bce42c2cb7794bf6b647aabcb5bdd37b
  | 9, 0 => 0xf92dd199f61649e1ee12c54de2cfac9eb749d50ab40748eea0e1879577cbd1825d017f5146d9577144efaef63d084ce70566de44
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000333333333f3f3f3fffffffff00000000ff3faa2aff3faa2a3c3c3c3c3c3c3c3cff00aa00ff00aa00fcfcfdfd00005555c0c0c0c0c0c0c0c0
  | 0, 1 => 0xff00ff00ff00ff00cccccccc000000000f0f0f0f3f3f3f3f3f3f3f3f3f3f3f3ffcfcfcfc00000000ccccccccc0c0c0c003030202ffffaaaaff33aa22ff3faa2a
  | 0, 2 => 0xff0fff5aff0fff5acccccccccccccccc0f0f5a5a0f0f5a5af0f0f0f0f0f0f0f0cccc9999cccc9999fcfca8a800000000fc00fc00fc00fc00ffffaaaaffffaaaa
  | 0, 3 => 0xcc00cc00cc00cc0003030303ffffffffffffaaaa000000003333666633336666ff00fa00ff00ea00f0f0f0f0c0c0c0c0f000a000f000a000fcfcfca800000000
  | 0, 4 => 0xf0f0f0f00f0f0f0f3333333333333333ff00ff55ff00ff55ff0faa0aff0faa0a0f0f1f1f0f0f1f1f00cc00cc00cc00ccc3c3c3c3c3c3c3c300000000ffffffff
  | 0, 5 => 0xff00ff00ff00ffffffaaaa00005555ff00ff00ff00ff55cccccccccfcfcfcfffffffffc0c0c0c0c000c000c000c0000000555500005555fcfcececc0c0c0c0
  | 0, 6 => 0xff0fff0fff3fff3ffcfcfcfcc0c0c0c0ff3cff3cff3cff3cf0f0f0f0c0c08080ff00ff00ff00ee00f0f0f0f000005050ff00ff00cc00cc00cccccccc33333333
  | 0, 7 => 0xf0f0f0f0c0c0d0d0cccccccc00004444ff00aa00f000a0003c3c3c3c0000000000ff00aa00ff00aafcfcecec00000000fcfcf8f800000000fffffafa00000000
  | 0, 8 => 0xfc00ec00fc00ec00ff00ff00fc00fc00ff33aa22ff33aa22cc00cc44cc00cc44f000f000f000f000ff00ea00ff00ea00ff00ff00ff0fff0ff0f0e0e0f0f0e0e0
  | 0, 9 => 0xcccccccc30303030fcfcfcfcfcfcfcfc00f000f000f000f0ccccc8c800000000ff33ee66ff33ee663333777733337777ff00ee00ff00ee00ff00ff00c000c000
  | 0, 10 => 0x3f3f3f3f0000000000c000c000c000c0ff3fff3fff3fff3fff0fff5fff0fff5fc300c300c300c300f0f0a5a5f0f0a5a5f000a500f000a500f000f000c000c000
  | 0, 11 => 0xfcfcfdfd00000000ffffffff0000555500f055f500f055f500ff00ff00f000f00f0f0f0f0f0f0f0fff0fff0fff0fff0fff00fa00ff00fa00fcfcfcf800000000
  | 0, 12 => 0xff00ff00f000f000ff33ff33ff33ff3300000000ffffaaaaff00ff00ff00aa00ff03ff03ff03ff03cc008800cc008800fffffafaffffeaeaf0f0a0a0c0c08080
  | 0, 13 => 0xfc00fc00c000c000f030f030f030f030cc0ccc0ccc0ccc0c03035757ffffffffffffffff00000505cccc8888cccc8888cc009911cc009911f0f0f1f1f0f0f1f1
  | 0, 14 => 0xfc3cfc3cfc3cfc3cff00fe00ff00fe00ff3fff3fc000c000ffffeeee00000000ffffffff03030303ff33ff33ff3fff3fcc00cc00c000c000ffffeaeaffffeaea
  | 0, 15 => 0xf000f000c000c0ff3fff3f00000000c000c000ff3fff3fccccccccc0c0c4c4fcfcfcfc00005454030303033f3f3f3f00c055d500c055d5ff00fe00ff00aa00
  | 1, 0 => 0xfcfca8a8c0c08080fcfce8e800000000c0c08080c0c08080c3c3c3c3c0c0c0c0ffffffffc3c3c3c303030707fffffffffffffefeffffaaaac303c303c303c303
  | 1, 1 => 0xcccccccccccccdcdff3faa2a00000000c3c3c2c2c3c3c2c200fc00fc00fc00fcff00ff11ff00ff11fc00a800fc00a800fcfce8e8c0c0c0c0fcfcfcfcc0c08080
  | 1, 2 => 0xffff0000ffff0000aaaaaaaaaaaaaaaaffffafaf0000000000000000fffffafaffffffff0f0f0f0f00ff00fa00ff00faff00ff55ff00ff003333373733333737
  | 1, 3 => 0x3333333300000000ff00ff00ff33ff33ccccc8c8ccccc8c8ffffffffffffaaaaffffeeeec0c0c0c0ffffffffcccccccccc00dd00cc00dd00000000003f3f3f3f
  | 1, 4 => 0xff00ff00ff33ff7700000000fcfcfcfcffffffff00005050ff30ff30ff30ff30ccccc8c8c0c0c0c0ff33bb33ff33bb33ff33ff77ff33ff77ffffffff33333333
  | 1, 5 => 0xf0f0f5f5f0f0f5f50000505000005050fffffffff0f0f0f0000000003333333300ff00ff00ff00aaff00ff40ff00ff400000111100001111cc00dd55cc00dd55
  | 1, 6 => 0x333337373f3f3f3fffffaaaac0c08080f300f300f300f300ccccccccccccc8c8cc00dc50cc00dc5000ff00ff00ff00faffffeeeeffffeeeeff00ff44ff00ff44
  | 1, 7 => 0xf030f030f000f00000000000ffffbbbbccccddddccccddddff00ff05ff00ff55ff00ff00ff00fa00ff0fff0ff000f00000005050ffffffffffffffaa00000000
  | 1, 8 => 0x50500000505ffffffffffffeaeaffffffff00004444cf0fcf0fcf0fcf0ff0f0f0f0ffffffffffffffaaffffffaaff00ff55ff0fff5f0000444400004444
  | 1, 9 => 0xffffeaeac0c0c0c03333333333333737ffffeaeaffffaaaaffffffafffffffafff0cff0cff0cff0c000055550000000000f000a000f000a00f0f5f5f0f0f5f5f
  | 1, 10 => 0xfffffffa000000000f0f0f0f0c0c0c0cffffffffc0c08080fc00fc54fc00fc54f0f0f0f0f0c0f0c0ff00ff05ff00ff05fff0fff0fff0fff0f000f050f000f050
  | 1, 11 => 0xffffaaeaffffaaea0fcf0fcf0fcf0fcffffffafafffffafaff00ff05ff0fff0ffc00fc00f000f000fcfcfcfcccccccccf0f0a0a0f0f0a0a0f0f0f0e0f0f0f0e0
  | 1, 12 => 0xffffafafffffafaf0f0f0a0a0f0f0a0affffffffccccddddffffffff00cc00cc00cc00cc000000003333333330303030ccccccc8ccccccc8fff0fff000000000
  | 1, 13 => 0x555500005555ffffffffc0c0c0c0ffffffffffcfffcfffcfffcfff33ff33ff30ff30cccccdcdcccccdcdcc0ccc08cc0ccc08f000f500f000f500
  | 1, 14 => 0xff00ff00cc00880000f300f300f300f300000000ffffeeeeffffffaa00005500ffffbbbbffffbbbbffffbbbb000000003333222233332222f0f0e0e0c0c0c0c0
  | 1, 15 => 0xf0f0f0f0f3f0f3fffccffccffc0ffc0fcfcfcfcf0f0f0f0f0f0f0f0f0f0e0e0fffcfffc0000000000fc00a800fc00a8fcfca8a8fcfca8a8ff00ff50ff00ff50
  | 2, 0 => 0xff00fa00f000f000ff00ff00ff3fff3ff0f0f0f0f3f3f3f3f0f0f0f0f000f050f000f555f000f555f000f040f000f040ff0fff0aff0fff0aff30ff70ff30ff70
  | 2, 1 => 0xffffeaea00000000ff00ff00ff00ff11cf0fdf5fcf0fdf5f0f0f0f0f00000000f0f0f0f0fffffafa030303030f0f0f0fcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c
  | 2, 2 => 0xff33ff22ff33ff22f000f000ff0fff0fff33ff33ff33ff77fcfcfdfdfcfcfdfd00f000f500f000f5ff33ff33f030f030f0f0f1f1f3f3f3f3ffffffff00000044
  | 2, 3 => 0x4444ffffeeeef000f000fc00fc00ffffbaba00000000cf0f8a0acf0f8a0aff00ae00ff00ae000f0f0f0f0f0f0e0efc00f800fc00f80000000000f0f0f0f0
  | 2, 4 => 0xff00ff5500000000f0f0f0f0f000f000cc0c8c0ccc0c8c0ccccccccccccc8888ccccccccccffccee00001111ffffffffff3fff7fff3fff7ff000e000f000e000
  | 2, 5 => 0xccccdddd00005555fff0aaa0fff0aaa0ccffcceeccffccee00cc008800cc0088ffffffff0000404000ff00ee00ff00ee00ff00bb00ff00bbffffffffff00ff55
  | 2, 6 => 0xcc00cc00cc0ccc0cf300f200f300f200ff0faf0fff0faf0ffcfcececfcfcecec0fff0faf0fff0fafffffffffccc0ccc000000000ffffffeef000e000c000c000
  | 2, 7 => 0xcf00cf00cf00cf00fffffefe0000000000ff00ff00c000c0ff00af00ff00af00ff00ff50ff00ff00ff00bb00ff00bb00ff0cae0cff0cae0cff0fff0fff00ff00
  | 2, 8 => 0xcccccccccc00cc00ff00ff00f000e000ff00bb11ff00bb11ff00fa00ff00aa00ff33ff32ff33ff323333323233333232f333f333f333f3333333333233333332
  | 2, 9 => 0xffffaaaacccc8888ffccffccf0c0f0c0cc00cc00cf00cf00cc0ccc4ccc0ccc4cffffaafaffffaafaff33ff33ff00ff00ffffffee0000000000000000fcfcf8f8
  | 2, 10 => 0xfffffefefffffefef3f3f3f3f0f0f0f03030303030303030ccccccccccc0ccc0ffffffffff33ff33ff33ff3300000000cccccccccccfcccfccccccc8ccc0ccc0
  | 2, 11 => 0xcf008f00cf008f0000ff00ff00cc00cc00cc00cc00c000c0c0008000c000800000cc55dd00cc55dd0f0f0e0e0f0f0e0effffffff00000005c000c444c000c444
  | 2, 12 => 0xff00ff00cc00dd00ffffbabaffffbabafffffafaffffaaaaffffaaaaf0f0a0a00000151500001515f3f3f3f3f3f3f3f30f0f0f0f0f000f0000000055ffffffff
  | 2, 13 => 0xcc00cc40cc00cc40ff00ee00cc00cc00ffffeeeeffffaaaaff3fbf3fff3fbf3fffffffff00001010ffffffff00001111f000f000f000f050cc0c8808cc0c8808
  | 2, 14 => 0xffffffaac0c0c080ff03ff07ff03ff07ccfcccfcccfcccfcffccffccffccffccff33ff37ff33ff37ffffffaf00000000ff00ea00c000c000ffffaaaaffffeeee
  | 2, 15 => 0xffffffff03030202cc00cd05cc00cd05cc00c800cc00c800ff00ff00f000a000ffffffffc0c0d0d0f000f000f333f333ffffaafa00000000c000c040c000c040
  | 3, 0 => 0x5454fcfcfcfcffffaaaa0303020200c0008000c0008000ff00aa00ff00fffcfcfcfcfcfca8a8ff33fb33ff33fb33ff0fff1fff0fff1fcccccccccfcfcece
  | 3, 1 => 0xccccccccffffeeee0303030303030303ff00ff55cc00dd55000000000f0f0f0fffffffff00ff00aa00ff00aa00000000ff00ff55ff00ff44fffcfffcff00ff00
  | 3, 2 => 0xffffffff00005544f000f400f000f4000303575703035757ff30ba30ff30ba30ff00ee44ff00ee44ccc0ccc0ccc0ccc0f333a222f333a222fcfcececcccccccc
  | 3, 3 => 0xfffffafaccccc8c80f0f0e0e0c0c0c0c00cc00c800cc00c800fc00f800fc00f8f0f0f0f0f0f0a0a0ffffffff00c000c0ffffffff00000055ffffeeeaffffeeea
  | 3, 4 => 0xff00aa00c0008000ff33ff33f333f33300ff00aa00cc0088ffccffddffccffddff03ff03ff33ff33ff00ff00c00080000303070703030707fc30fc30fc30fc30
  | 3, 5 => 0xfcfcfcfcfcccfccc3f3f2a2a3f3f2a2acccc8888c0c0808000000000ffffffaaff0cff08ff0cff08fcfcfcfcfc00fc00ff00ff00ff00ff44ff33ff33ff33ff22
  | 3, 6 => 0xc000d500c000d500ffffaaaaff00aa00cf0fce0acf0fce0aff0fff0fff0fff0aff33fa32ff33fa3200cf00cf00cf00cfffffffffff0fff0fff0fff0f00000000
  | 3, 7 => 0xff30ff30ff00ff0000ff00af00ff00afffffffffcccc88883333332233333322ffffffff0c0c0c0c0000000030303030fffffffff3f3f3f3fc00fc00cc00cc00
  | 3, 8 => 0xff00ee00cc00ccffffffffffffeeeeff00ff00ff00af00fcfcfcecfcfcfceccc00cc00ff00ee000000555500005500ff00ff55cc00cc44ff0faf0fff00aa00
  | 3, 9 => 0xff33aa22ff00aa00c0c0c0c000000000ff00ee00ff00aa0000000505ffffffffff00ff00ff0fff0af030a020f030a020ff0fef0fff0fef0ffcfcf8f8fcfcf8f8
  | 3, 10 => 0xffffeeeeccccccccff0ffa0aff0ffa0affffffbb00000000ff30aa20ff30aa20ff0fff0fff0faf0ffcfca8a8cccc8888ff03ff02ff03ff02f0f0f0a0f0f0f0a0
  | 3, 11 => 0xcf00cf00cc00cc00cc00cc00cc0088000000555000005550ff00fb00ff00fb00ccccccccccccccc80f0f1f1f3f3f3f3fffffffff03035757ffffffffcfcfcfcf
  | 3, 12 => 0xffffffff03031313cf0fcf0fcc00cc0000000000fcfca8a8c000d000c000d000000000003f3f7f7fff00ff00f300f300ff00fe00fc00fc00fc0cfc0cfc0cfc0c
  | 3, 13 => 0xff33ff33ff33bb33ff00ff15ff00ff15c0c0d5d5c0c0d5d5f0f0f0f1f0f0f0f1ff0fff0fff0cff0cccccccccfcfcfcfc00000000ccccccccff0fff0fcc0ccc0c
  | 3, 14 => 0xfffffffffcfcfcfc00ff00ff00cc0088ccccc8c8ccc0c8c0ffffffffccccc8c8f0f0f0f00c0c0c0cff0fff0fff0faa0affffafaf00000505ff33ff33cc00cc00
  | 3, 15 => 0xfcfcfca8fcfcfca800000000ffffeaeaff00ff00ff30ff30cc00cc04cc00cc04c000d555c000d55533f333f333f333f300000000fffffefeff00aa00ff0faa0a
  | 4, 0 => 0xffffffffc0c0d5d5f000f555f000f000cccccc88cccccc88cc00cc00cc00c800ffffffeac0c0c0c03333333333303330fffffffff0f0f5f5ff00aa00ff00fa00
  | 4, 1 => 0xff00fa00ff00aaff00aa00ff0faf0fffffeeeeffffeaea0000111100005555ff00ff00f000f500ff00aa00cc008800fffffffffffffafaffffffff00005454
  | 4, 2 => 0xff00ff54ff00ff54ff00ee00ff00ea00ffffffffffccffccffffaafaffffaaaa3333333733333337fffffffff0f0a0a0f0f0a0a000000000cc00dd11cc00dd11
  | 4, 3 => 0x5500ffffffaaff30ff20ff30ff20f000f444f000f444ffffeeee00004444ffffffff00000101ff03aa02ff03aa0200ff00ff00fc00fcff33bb33ff00aa00
  | 4, 4 => 0xcc00cc00cc00dd55ffffffffff00ff0000f000e000f000e0ff00ff11ff33ff33ff00ff00ff03ff03000055553f3f7f7ff000f500f000f00000000000cccc8888
  | 4, 5 => 0xfc00fc00cc00ccf000f050f000f000ff33ee22ff33ee22ff00ff10ff00ff10ffffffff000300030000555500005050ff00bb00ff00aa0000cc00cc00cc0088
  | 4, 6 => 0x15153f3f3f3ffffcfffcfffcfffcf303f303f303f303000000003f3f2a2aff03ab03ff03ab03ff03ff57ff03ff57fc00fd55fc00fd55fcfcfcfcfcfcf8f8
  | 4, 7 => 0xf3f3f2f2f3f3f2f2ffffabab03030303cc00cd00cc00cd00ffffefef00000000ff00aa00ff00ff550303020203030202ff00ff55ff00aa00ffffffff00001515
  | 4, 8 => 0xff33ff33ff33aa22ff00ff00ff00ea0000cc00cc00ff00ff00ff00ea00ff00eaf333f333f000f0003330333033303330fcfcececf0f0a0a0ffffbabaffffaaaa
  | 4, 9 => 0x303030300000000ffffffffc0c0c080ff00ff01ff00ff0100ff00fe00ff00feffffaaff00000055ff0fff0fcf0fcf0ffc00fd00fc00fd0000000000fffcfffc
  | 4, 10 => 0xffccffcc00000000ffffffeeffccffcccfcfcececfcfcecefffffffffcfcf8f8fcfce8e8fcfce8e8ff3fff2aff3fff2ac0c0c0c0ffffeaeaffc0ffc0ffc0ffc0
  | 4, 11 => 0xff00ff00cf00cf00fffffbfbfffffbfbfff3fff3fff3fff3ff00ff00ffffffaaffffffffffffffaafffcfff8fffcfff8000005050f0f0f0fffccffc8ffccffc8
  | 4, 12 => 0xf0f0f0f0fcfcfcfcffffffeeffffffeefffffefefcfcfcfcfffffffffff0fff00000010100000101fff0fff0ffc0ffc0f0f0f5f5000055550000005500000055
  | 4, 13 => 0x33007700330077ffffaeaeffffaeaefffffefefffffafa00000000c0c0c0c0fffffafaf0f0f0f0cfcf8f8fcfcf8f8fcccc8888000000000303030333333333
  | 4, 14 => 0xf3f3f3f333333333ffffbbbb33333333ffccffccff00ff00ffffafafffffaaaafff0ffa0fff0ffa0c0c0c0c0c0c08080fffcfffcfff0fff00000000000000055
  | 4, 15 => 0xfcfcfcfcfcf0fcf0fffffffafffffffaffffaaaaffffbbbbaaeaaaeaaaeaaaeaf0c0f0c0f0c0f0c0ffffafaf0f0f0f0ff000f000f000a000fffffffff0f0e0e0
  | 5, 0 => 0xffffffaaff00ff003f3f7f7f3f3f7f7ff0f0f0f5f0f0f0f50f0f0f5f0f0f0f5f0033002200330022fff0fff5fff0fff50000000000000505ffccaa88ffccaa88
  | 5, 1 => 0xf0f0f0f0f0fff0ff000000000f0f0a0affffffffffccff880033003300ff00fffffffffffffffffaf0c0f080f0c0f080000f000f000f000fffffeeeefcfcecec
  | 5, 2 => 0xffffffeeffffffaacfcf8a8acfcf8a8affffaaafffffaaaffff0fff0fff0ffa0f0fcf0fcf0fcf0fc3333333333332222ffffaaaaffffaafffcfcfcfcfcfcecec
  | 5, 3 => 0xffffaaaa33332222fffffafaff00fa00f3f3f3f300000000ff00ff00fff0fff0fffffffafff0fff0ffffababffffababffc0aa80ffc0aa800c0c08080c0c0808
  | 5, 4 => 0x30003000300030000f555f000f555fc0c0c4c4c0c0c4c40000111133333333ffffffbbffffffbb0000555533337777003f003f003f003ff0c0a080f0c0a080
  | 5, 5 => 0xf0f0b0b0f0f0b0b0fffffffffffffefeffffefefffffefefcc00cc00fc00fc00cccccccccccccc880033003300330033ffccff88ffccff8800000000f0f0a0a0
  | 5, 6 => 0x40400000404f0f0f0f030303030ccccdcdcccccdcdc0f0f0f0a0f0f0f0affffffff00330033ffffeeeeffcceeccffffaaaaffccaa883333333333003300
  | 5, 7 => 0xffffffff0f0f0a0a00005050000000000000005500ff00fffffcffa8fffcffa8aafaaafaaaaaaaaa00000000fff0fff0ffffffffffffbbbb3333333333337777
  | 5, 8 => 0xfffcaaa8fffcaaa8cccfcccfcccfcccfcfcfcfcf0f0f0f0fffffffaacccccc88cccccc88cc00cc0033333333333f333fffffffff00f000f00f3f0f3f0f3f0f3f
  | 5, 9 => 0xf300f300f000f000ff03ff03ff0fff0fffffbfbfffffbfbffffffffff0c0f0c0ffffffffffc0ffc0fff0fff0ccc0ccc00000000000ff00fff3f3b3b3f3f3b3b3
  | 5, 10 => 0xfff0ffe0fff0ffe00f0f0f0f0fff0ffff0f0e0e0f0f0a0a000f000f000000000ffffffff30303030f0c0f0c0f000f000ffffffff0f0f5f5fcccc8c8ccccc8c8c
  | 5, 11 => 0xf0f0f5f500000000ffffaaeeffffaaee0000004400000044f3f3a2a2f3f3a2a20000000500000005fffffafafffffaaaffccffccffccaa880000000000ff00aa
  | 5, 12 => 0xffffaaaafcfca8a80c0c0c0c00000000f0f0f5f5f0f0f0f0fffffffffffcfffccccc8888cc008800f0f0f0f0f0f0f5f50c0c4c4c0c0c4c4cffffffaaffccff88
  | 5, 13 => 0x404000004040fffffffff0f0f0a0ffffffffffccaa880000000033337777ffffffff3f3f3f3fccccccccc0c08080ffccfac8ffccfac80000555500ff55ff
  | 5, 14 => 0xc0c0c0c0c000c00000000000000044440000545400005454cfcfcfcfccccccccffc0ff80ffc0ff8000000000000f000f0003000300030003fffffffffcfca8a8
  | 5, 15 => 0xfffffffefffffffeffffffeaffffffeafffceeecfffceeecfff0aaa0ff00aa000000000003030303c0c0c080c0c0c080cfcfdfdfcfcfdfdf0000000000cc00cc
  | 6, 0 => 0xf0f3f0f3f0f3f0f3333f333f333f333f000f000f00ff00ffccc0ccc0cc00cc000f0c0f0c0f0c0f0c000000000c0c0c0cccccccccccffccfffff0fff0ff00ff00
  | 6, 1 => 0x3333333333ff33ffcfcfcfcf00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x402c0c30100b000c0801c0a300800024c0801c0630140400cc02004003
  | 4, 0, 0 => 0x400f0a00040400f09c2640402502c0040142405823401410044034040070282240400f0842040401f0001e40740f0501c40401b0680e4014190581540400f060004014170581540140f050134040120440040400f0380d4
  | 4, 0, 1 => 0x400f0d80c409407028294014100d403401c0a0bc2940400f0d00a40400f02c034040330680e403c3202829404031050304014100842f403c120002940b82d050164040020480040400f09c2c40ac1003c21402c000a8294
  | 4, 0, 2 => 0x141007c21402c11000294014160542f40401a0282f4040070640a40403d01c0a40400f00c3c40140f00c29403c3a0002940400b0003b401410008034040020e80040400f0e40c40e00f058154040370680e403c16054204
  | 4, 0, 3 => 0x401a0281f40404802c0040403a11c0040404601c0a401445050444040070182f40140405026401c430282940404202c0040404101c0a401c0a07c2940140f1001c4040000a81e40740f0501340400f0fc3e40b802050164
  | 4, 0, 4 => 0x400f0c80a40401a1400a40400f0504f401443058154040110001e403c140c0294040020503040404109c164014041380040400b0004d40400f0684c40403102c0040144b0504a40080b0002940141607c1540404902c004
  | 4, 0, 5 => 0x400f160004040390002f4010140585740400710c064040360002f40400b0005640141003c0340140f10013401410154034008010501640402501c0a4014100842a40400707c064014540581540141008453401452144164
  | 4, 0, 6 => 0x17824050164178140585d40403607c004040070285c40140f0705b401410044214040070283b40405a02c0040401a0282a4040310680a4040270582f401459058154040480680a403c00078294040020001e40400f000094
  | 4, 0, 7 => 0x40660680e40140f0842940402710c16401410008214090140586540b8640501640406302c0040140f14826401424100164040270581f40403910c0040400f02c214040391880041840f1800e40403907c00403c5f000294
  | 4, 0, 8 => 0x40480d8004014101b86d40ac040501640141018c214040070284d40400f0006c41ac0f1481640405901c0a400807028294014141a8694184020680e40404901c0a40401d03c034010140582040140f1a013419c07028294
  | 4, 0, 9 => 0x406701c0640401101c0a40400f17c00401c0a1c42940144b0506a403c1a028294040390002a401402058154040020680a4040360002a40400f0683040400f0280d40400b0302f40400f0001e41c00202c0040400b1bc004
  | 4, 0, 10 => 0x141404c2f4040071c4064014080500640407505016403c1404c2040141003c2140400f0003c404036044004014520641641d00f05013403c070182940405502c0040400b07c0c40400201c0641cc1003c2140407201c064
  | 4, 0, 11 => 0x1414058794008140580940141404c1f40400f0480c4014080500a4014041380c40400b0a80c40407802c004014040985b40b80f0502640140f058154014101dc0040406402c0040407602c00403c36000294040020d8004
  | 4, 0, 12 => 0x401a0387f41f804050164040140587d4178240585b403c0b0302940400202c0c40144905013403c321f029403c7b0002940400b0440c40400f15c0340401d03c214040361bc0040141410c1340400f0007a401408050164
  | 4, 0, 13 => 0x14020501340400f1ec0040141003c8440b8140582f40401207c0040400f0301e420c1003c2140141000c2f40400f0008240ac1003c0340901616c6540400f00c2042040202c00401410200004040120002f403c01000294
  | 4, 0, 14 => 0x400f0303c4040122280040400f0040040400f2240040406601c0a40400f2200040400f21c0040940b0002940b8140581f402c000bc2940400f2180040400f02c0c40405502c0c4014040501640141007c0341c00f02c854
  | 4, 0, 15 => 0x74040501640404602c004014100a8034040000782f4014101dc0c40108e05016402c1f000294040120002a40141003c8d40400b0008c40148b050134
  | 5, 0, 0 => 0x1cc9703c2125942b040140281f5268100385b0bd45e04014058995014101201616d41003c1409898525c7201c96019410050160a8575254100081616d40f050160a494524c1003c1402943804014058925014102441409940519c1616c2950401d03c142414050400f0508f5
  | 5, 0, 1 => 0x1410288141a9405040a10585b5280100509f0bd405278140582950400f15c2616d410050430282052540f0585b0a54000400f0380d401410168140994100506e05820501410124142754050584416c2952701d1641405949b0400f0500a50400f0d81a059405040141104a5
  | 5, 0, 2 => 0x14140586d0a541005007028715014162a05b0a5405040a7050165268100500a0bd49c074140584d50400f050162994a50400f0502650400202c1600149c074140582a5000100081a03900529014098295014020509d0a545e0401407c2650000503c1404d0100740f28c5b5
  | 5, 0, 3 => 0x402e03c1405941d03caf058ae50401d1541405949c0740f0985b503c0b058000a54ad0406701c0a50000f0680e0a501028814058205040140382f2b141007414058ab5014102a8140594971540b00096501410050a30bd4050985b0bc2950140f1006a2a549702c1f2580c5
  | 5, 0, 4 => 0x14bb050160a5405040310509d5014102e81616d40f050160a4b952e01003c1a0594100740f050b75014101641616d4102d80f138005014b5050160a540504064050b4501410050162cd40504014058b252c41d008141a9405040b00501652b4101680705941003c4e030575
  | 5, 0, 5 => 0x141030414059410068160bc2050140f2f45b3014ad03c0702829525c5a01c0a259405040142fc26503c14058292f941007449050265014250985b0a545e03c1a058295014142f4440a54ad0400201c0a50ac7003c141a9405040bc050165014100509d135405040142742a5
  | 5, 0, 6 => 0x141032c1616d45e03c14098ca525c3604400259410050163242050403a050160bd42b0401410c0a50140f058c831d4c62d80f050165040140583b08141d0081409829501414058a83014c50400205016504014310160814970680a1c49650ac1003cc305940530824050165
  | 5, 0, 7 => 0x141003c163594d5040140582a5014103501405941003cd3058205014d20585b0a5405040d13401650e010050160ed41007459050265014700506a0bd45e0401410c26533c1003c4e0014050400f050ce5014cd00814059405330240501653140f050160a541003c14058305
  | 5, 0, 8 => 0x14100504409940537c1405856517864050160a54d70400f0585b501410364d0059405040163785b5014dd198d9099410074dc0501650401d0c414099405040db0585b501410368000a949b0400f0501650147003cd92754100740f36016535c1003c1427542b040140581f5
  | 5, 0, 9 => 0x14e80585b0a540539c0f058e65014101684e00141003c1401c0650401d0509d07d4e50400f0503e50400f138002614052c40f1004a5390100501638d4050400f3885b52541003c1409940503c14384295040140585c0814000400b0002f40401d050261354103800f0500a5
  | 5, 0, 10 => 0x14101001f09942d050160a42052b41003cf005941d00814058ef52c41003c070294140581f3b829525c1a0389608942b0401a0582f5040140581f3b5405040ec0506d5040660585b081405040eb0502650400f050ea0814050406406816501410050a809940504014058e95
  | 5, 0, 11 => 0x14b103cd81a94050408b100165074f8050160a5405040f70585b50149703c21259405040670502c5014100585b3d949703c002583c50400f050263d54380400f050ea504414058290814f403c14058295040120501607d42b3740f3641653ccf203c143c542b040140583b5
  | 5, 0, 12 => 0x14100cc400594100501f09865504054050160814971c807028965040fe03c070294971d41405896525c0f068960194050400f3f40c50401d0585b0ed405040fc0581f53ec0f050160a540504014058fa5014103e48a00142b0400f34c1650401d3101616d4dd0740f3649d5
  | 5, 0, 13 => 0x3cc1d03c143c54100741410c9d5015030585b0a540504014408165041010585b08140503c140b0295014104001405945e0401616c2f50141011c400594052c46a07c5b50141003c360014050400f058ff501410008140b14100740f050b45014703641905942b0400f0509f5
  | 5, 0, 14 => 0x14dd094d90594051c0021001653081003c1a03941041814058985280100501f27d4050589916c2952b41003c1a0294050409e4141651781003c140294050400f4101650141003c390014053e0af058ae52c4740506a0bd405040d2050265268100381f16d41003c1616c1e5
  | 5, 0, 15 => 0x141003c0042941003d09420205178100941616d41003c0b000295040140381f2b14100744e0002a50400f1ec140594050401428c1f50141f0985b0a541002c140582250141019c4e00149a040140281f50401d41c1616d40504063050265014101004309941005026088205
  | 5, 1, 0 => 0x14103f0430594dd074d90641650141003d110594740081405829525c071c4960195100400f05016543c100081405946b0400205016501410050ea0bd4050410e050165014100510d0594050401616c56524c100581f43145a050160a420501410050e80994050410b10c165
  | 5, 1, 1 => 0x401d03cd9275405040144581650141045414059405040660500a50401410c26195405040f90002a52701d0b41405940503c141a81c50140f450000a54101081405820543c0f050160a545e2c0140582951ac0f050160a54050401616d13501410448140994052c46a1885b5
  | 5, 1, 2 => 0x178100503e07d405041200582350400f0501647d4100511e0582050143210c160a551d0400f050265014100511c0594050411b0585b50141003c1646940504119050265014b110c6a16d49c074110501650400f42c16461474040590501650411705016081497038960342f5
  | 5, 1, 3 => 0x141003d262754740400f0985b501410050164954052c4020512450141003c1448d4050405a0285b52b41001c0a1c54b103c390506a50403a0501607d49a040430385b51d0100501613541003c1616d2251d010050160a9405041210501650141003c4e08547404031050165
  | 5, 1, 4 => 0x400f058000794102d80f0585b5014100512d4b152b0400f0501652e0b103c141a945e03caf058ae507466050160a549a0401410c0a5014100441616d4050401616d2a501410050264a54051c0141a81f5014100441427552849c14058295040161b45b0814050402d0585b5
  | 5, 1, 5 => 0x141041c1428d5320400f0500e50400f050164c5405040142642650ac1010814059405040f04c01650001002c1f0010ad0400f068165014020512f0594054b8250501651ac103481405945e0400f0501650401410c0e2b142b040480500a501410051030994050401410ca35
  | 5, 1, 6 => 0x14b103c1a1a9405041360502650141003c400294050400f0fc16519c1405829081405041094202f501414058220a54054d4140582950745a0585b0a5405374d90589250140f050132a54050506a1102952c4141a82f081410074760501650141003d34031405050164cc295
  | 5, 1, 7 => 0x14f34e8143c5405041390585b504066050263b9410068430582050141001c4327549c0745a05016501538050160a545e00814098295014971dc0025940537402058c8505016110290814050400f4142650141018c4e0014b803c1409829501410050164dd41012014058205
  | 5, 1, 8 => 0x141003c1450142b040140282a5050162a0290814a5050160bc295014104253f42153e040140582f50ac10050164f54100e81410c1650401616c2f1954050400f0980d501410050710994cf0400f0585b5014104f01616d4050408b0502650401d044140994054ec14058295
  | 5, 1, 9 => 0x1470050431a94050414610016502c140582f0a54050400f0000350400f0500a195405041450501650401a1401608140504033050265014100081a099405041440502650141050c140994050400f364a35014040501603140504002051425014105041616d4140982f0a4205
  | 5, 1, 10 => 0x141003c1a51d405040470502650140f1a0160a541d03c400582950141019c0a16d4ad0400705871501461008140594ad0400f01c06525c6709c162594050405a0509d50140f068260a54100501a0382f50140f051420a54050901616c295014100086805941007402100165
  | 5, 1, 11 => 0x2c4740506a07d425050260a42052941003c1616d4050400f098235040140584d08154903c140582950400f0501652141003c360500050140f2bc9d0a5405050d940c16529425050160a540503c52364165270050901405949702c2a2580c5014b1190141a94052c4760506a5
  | 5, 1, 12 => 0x2c54f03c1403941032c140582050e0100501613542b040490501650414e03c0705941003c39050005014104041405943804031050165014100502c535405040140594c5014700081409941003c0b0509d503c142f4c008142502c140582950154b050163254050414a0985b5
  | 5, 1, 13 => 0x147003cd91a9553041520502650ac02050160a541003c4e030205014dd3641632540519014098295014dd364160ed41003c1a0382650141003c145454100488a050165040140582f3b94050400f0515050400f00414059410074450501651780f410160a54740400f1006a5
  | 5, 1, 14 => 0x140f1a06a2a540555c0f3649d50400f050e2081410008140585750146103c6005947003cd90582050141003d565554050500e11029501410050ea07d4100745a050265014023641631d405040d11b81650ac10068500594050400f051545014102ec140294052c4021006a5
  | 5, 1, 15 => 0x401d2c01405942b040140584d5050e8058290814b11d0141a86250141003c265695590400f05016503c14058570a541003c2c16c2050ac1003c14491405050165602950ac100c41405941009414058ee525c0e07c96035405040491002650400f3680b0014100741428c2f5
  | 5, 2, 0 => 0x141019c1616d4053740f364ea52c474050431a941005019098205014100901409942b040070582f5014100500a57545e0740f0502650141019c1427542b0400f0985b53541005016571405040140595b52701d050260bd4730400f0502650401d13811001410074590509d5
  | 5, 2, 1 => 0x14b11246a16d4050415f0585b504014058ed0a942b0400f1380c525c1a038965794103dc14058205014102781405940504134064005014103e41100141002c140588c50401d0585b135405040161105b525c9e0503025941003c140589450401d0c41616d405040493f0165
  | 5, 2, 2 => 0x1d0100441405947043c0205016525c0f01c9601940503c1427429501410050433a940503c141a9635014f3198143c5405050bd0bcc050400f02d62059410074cb0585b5314b0050160a54051c0420506a5014d23641631d4050405a059615014100081427540f050160a5605
  | 5, 2, 3 => 0x14101380c0bd4050413f0985b50400f0585b3d541003cda0500a52c41d03c141a94100740f058d650156603c143c54050400f3f12450401d050164b1405040313f0165014700084e0014b10506a07c205014dd150d9059405594020502651796403c1405949703c002587a5
  | 5, 2, 4 => 0x1410008da00156a03c141a8a952e010198140594d504002050165014100516905941003c14058be51780f0fc160a5405040250985b501425050bd301405040142f4445014100596816d474040400582f50400f1006a08149710c0e2580d517967050160a54050410907d085
  | 5, 2, 5 => 0x2c140581f0a540509014364165014810081405945e19814058295014b0050260a540503cda0002953c8104e81405941407c260a42053540f050160a54050416c05016501410050e20bd56b0400f050165268100c40e16d4a50501607c29525c361bc0025953e040140581f5
  | 5, 2, 6 => 0x33c105c41405957003c14058655014101981a0594730400f138005040310500e2b1405050165bc2952c4141a8620814b80405a0585b5014100501657549a040310500a5040140680e07d410050161582050156e050160a541d03c140982950156d008140594c50400f050165
  | 5, 2, 7 => 0x2c41410c6a0814740405a05016525c460680e25953e3740f3641650141003c1438549703c9615c0350401616c22081405050162302950141050c1450941003c0b059085041350585b08145e1681616c2955c8101681616d45e040640501650140f1a85b2a54050408b1a0165
  | 5, 2, 8 => 0xb80f050163bd4100c41a058205014105d814059405040145d4565040140581f3b94dd0400f02c0050401d4e814059405040550502650417403c070294051840206816501410050262ad4dd074d90582f50141010d0942141003c0b3e40052681003c0e359405041730509d5
  | 5, 2, 9 => 0x14101006a0bd579040140584d50ac1005016159410050160782f50504309829081405050165e02955dc1003c140594053cc450502650141003c160854f40400f0501652e01003c40059410050164a82052941410c160a54050400a1c45b50402d0501608149702c112580c5
  | 5, 2, 10 => 0x401d03d1105942b0400f3f40050141000962555410008070580a53740f364163b94100757c050165040140583b3b9410100160bc2050401d050a307d4051c0141a82a52801003c1a0994100501a10c0e55ec0f050160a545e03c40058295014100517a05941019c070580a5
  | 5, 2, 11 => 0x14f303c142f54052c40f1285b5014101b82616d40503d6255429503c070580a0a556403c140586550141003c140b1410074021380050ac1001c1607d405040bb050b450401d051300594050409d5f45b50001002c000a90cf0400f0506a5040140685003949c0741407c265
  | 5, 2, 12 => 0x2701d0cc1405942b0401105016501410008f90014050400f0518055fc1003c1405942b0400f4981650144505016129405374493641650ac100c41a0594050400f3c0265014140595e0a541d03c4e0002950413c05016081405040140597e50141003cd80994101180b050165
  | 5, 2, 13 => 0x14101d840059405050166102950153a050260a5410050160bd2252c474124141a94050400f60c005014100500a089405041820501650140f3e4000a54000400f048004014106041608d41003c1a3640e5014142f41f301405040fd0002f501410154141b5405040a20985b5
  | 5, 2, 14 => 0x1d0101001607d47403c14058295014101544e0014050400f4500050401d0504328d45e040b0050165014101381f0314050400f02c0c51ac1003c140594050409e0681653c81019814059474040140982f50418603c14059405040641001650405a0501608140504014059855
  | 5, 2, 15 => 0x14103102616d4050403210c1652701d0504309940562414058295014dd364161354106200f02c005040020500a0814053e014098295014dd364160a9405040330585b5014105101616d4102d8140582f50401d3c13005941003c14059875014dd0c4d90594380405a050165
  | 5, 3, 0 => 0x4a01049c140594050400f0318e50158d050160a541003c070998c52b41003c27059400040070282f407414058220a54050401407ce250400f4d00008142b0400710c16503c140282908141019014058655014100985b0ed41007507050a3562c100501662941004811050165
  | 5, 3, 1 => 0x1414340160a54051c00f0504a5014101981464942b0405a0501650141410cbd3014050406e0002650141064414099410074660501650141003d9000140504059050ea50401d4f01616d405041621b826525c6602c002594100518f07c2050400f2745b0814101980b050265
  | 5, 3, 2 => 0x3741d3641607d41003c140389851d00f0506a2a54050401405933501593050160a541003c4e01c0a50400f0e41409945e2c40f0506a525c0f09c0a2594380400f2745b52e01003c143854ad0400f01cb4501446050160a54d73740f3641650401d03cd928d4cf040140582f5
  | 5, 3, 3 => 0x14100504338945e0400205026501414658160a5410050161102050ac1003d340014050400f0019550ac0f0500a0a541003c1a0580a5040140582f261405041940501650400f01c2c631405041350501651d010100430594970c40e2580d50ac10008140294100745a0585b5
  | 5, 3, 4 => 0x50400f00d010050162a02050401d404140594052c4660506a56641003c140594000400f0e8004014101006a07d4056600f0506a565c0f050160a54100501607c1e529410050160bd45e03c1409829501410418140594b1124141a8205014dd03c1632140510120058295
  | 5, 3, 5 => 0xe010050260bd4050400f1a01650141003d9b0294100740f1001650401d03c1455159a040140584d5014104d0000bd4050400f068265014140282f0a54101001607c2050141003c145094100641616c205014100901616d4052c40f0501c5014100585b1754100740f051505
  | 5, 3, 6 => 0x402502c140594dd074d910c1650141003c1667949a0405a0385b5014100509d6754051981409829504025050260814050409d16c2f533c1003c1428d405040a40585b50400f01c0a0a54050400f2bc9d52941009414059405040140599c51841003c1a03953e04049050165
  | 5, 3, 7 => 0x14103f41f00145e0400f410165014101006a1894b11d00f0504a50400f13836001405594020585b50141003c0068545e050160bcca525c140587d25940509414028295014106801409949a0400f3f4005014101981451d41003c0702806567c1003c1403940504135058e65
  | 5, 3, 8 => 0x401d2781405942b03c14058295014100500e1114930405a0590c507464050163bd4050404010c6a5040d2050160814100501607d2250141032d094214d5041a20501650ac10050260bd4000400b0440040ac1000814059405374450502650145a0985b0a540504076050265
  | 5, 3, 9 => 0x2e03c1405900569014110295040630501608141012414058ee525410050160bd410100430582050141068c14059405041170985b517825050163294101541405857525c1a038961fd40f0506a2a42050140f3641631d40539d01058e651d0100501f09941007414480165
  | 5, 3, 10 => 0x14106a0140994102d9a70501653541003c1402940504014059585040b60501607d4b80400f1380050400f02c140314101041616c20501410698140995490400f3601652681003c400394100742616c2f50141060414059410074140586d50141005016695438040d2050165
  | 5, 3, 11 => 0x1d0100cc140594100081205016503c14058ed0a54b103c141a865503c14058296b145e03c4e000295014100084009949c0b80f050165014106ac1616d410074b50501650141003daa00149c07414058ab500814058ee0a541000814058ed5014106a414059410050e8058205
  | 5, 3, 12 => 0x1410050166c9405040023f01650411905016081405040140640a5040140582f3d540f048140582950404e0002f08140503c400982956c4106c0140594050400f100f150401d2ec14059400040070281f40141003daf00140500814059ae51783210c160a541003c07029ad5
  | 5, 3, 13 => 0x314102c0140594cf040140581f51d01003c1608d41003c160350c50400f01c1601940503cfc0582950400f30c162614700400f02c005040020502619540525c80000965040140584d3b9405041b3050165014dd044d9059405040fd10c005040140582a3b942b0404801c165
  | 5, 3, 14 => 0x2681019c140294740401410c265015b8050160a541d5b8140582950400f4d03a001405050166dc295015b60941405949a0409e0500e5014b10086a16d40f050260a465501410051b5059405041b405016525c0f0c09616d41003c2616cee50401410c1648949703c9600c205
  | 5, 3, 15 => 0x141003c16055405050166f8295014101d84e001405040490985b56f41003c1402949a03c0e16c295280100081427d4b103c1412820501410198146f15bb0400f0590c5040140581f26145e041670501650400f0500e6e95b90400f01c165268100080e16d4100509d5f4205
  | 5, 4, 0 => 0x14107001616d40504002050a3566810050161594050082616c2950400f02c0016d41003c14098a650ac10138000bd4050506a0bca95040e003c1455149a040020500a52800f0509f0a545e0400f0fc1650e0100509d5f5405041bf05026517814058220a540504064138005
  | 5, 4, 1 => 0x14b5050260a541003d050582051d01003c1656947404049100165014100681608940f0500e0a4ac51781019814059405040b00502650140f050a30a54d50400f0501652680f0500a0a541003c3a364005040020500e2b14a5040140581f50ac1001c160a94000400710c0a4
  | 5, 4, 2 => 0x178101681616d4050400f710005014100985b1354050402a0985b504014059c3195405040310985b50e0100501f0994050406e0580c50400f0500608141003c0b4245b50ac9703c9600d4050413407c00517802050bd0594050500a07c295014250501670940570414058295
  | 5, 4, 3 => 0x178140581f3294c503c1409829501497258030bd4dd03c0b3641650141003c6a08d41002c140583b5014101382a031405040cb0985b53740f36426081410050260ec205040020e8140594103ec0f0519250410b10c16195405041c50585b501410050162314100cc14058205
  | 5, 4, 4 => 0x2941005043059405374d90595c50ac100501f099405041c807c0050400f058230814dd0e00f36426501410050264b14100740f0502c5014100501671d5c653c0f0500e52701d03c142d14050501624829501470008141a94053740f3e400503c3a050160a540503c143c4c05
  | 5, 4, 5 => 0x5ec1003c14059495040140581f50000f02c000a505e0400f1001650ac1003c14019405041cb05016501410051ca059405041c90585b5014b10504a0bd4000400202c0040400f0680e1a9405040140597851c0020501608149703c960301e51d01003c1402948325c0f084965
  | 5, 4, 6 => 0x1410169d0059405041cf0502650ac1003c4e7394101982616c2050141003cb416d4380401410c2652b4b103c071a941003c1616dcc51901405829081405734140582950401d07c2616d40539c0f098e650140f0507c0a5405040141b40050141410c0a0a541003c14275cc5
  | 5, 4, 7 => 0x400f0e4142754100501607cf55040491001608140b0441405829501410050060bd405374673641650404e07c000814050400f5895550141003dd2001405040144246d50141074414059405041050582f53741d164d905953e0401105016501410124401a941003c4e000a65
  | 5, 4, 8 => 0x141075014059405374d90649d501414310160a54050400f3e4005014dd364260bd4b809414058295040240501608142b0401410c2650ac7000814059405040543401650001003c140c1005041d30585b50400f0e41616d405040460500a50400f0595a081405040140595e5
  | 5, 4, 9 => 0x140f34c160a541004414058ee507414340160a54050405a42508501410058230bd4b11d0020506a55c81003c1616d4950401410c16504066050161955d70400f050a352c41d03c14491405041d60585b57541019814059405050163242950400f0018e08140525c0f210965
  | 5, 4, 10 => 0x413f0585b08141007414058225040b612014059410075350501650401a0580e0bd49702c002582251d010124140994101681616c6557601003c0e16d42b0404e07c005014141a81f2a542b0400f02c005014106241405941012414059225014103e0140994052c40f050135
  | 5, 4, 11 => 0x140f058c8055405040143401650ac1003c006394dd0400f01c0a50141002c000bd405374d23641653741d03c163215d90400f0501650141003c210014051981616c2950e01003c140295650e002050165268100500a1c54050418d0501650141003d5542141005043058f55
  | 5, 4, 12 => 0x1781d050160bd41003c40058655014141a8622a5405041930501650401d03c1a099473040140582f50401d03c1450942b0400f0385b50401d0901616d405041dc0502650141003c1476d41003c390580051d01003cd80594050400f059da52c01405829081405040165682f5
  | 5, 4, 13 => 0x1410780140594100740f0599e5014103f4db001405040110985b50141410c6a2a541016814058ee5014100018e0bd42b0400f0500a50141077c1616d4050401477826501425050167754102d8140582a501454050160a5410104070598c50149707c9600d4100740f1a0165
  | 5, 4, 14 => 0x416403c1a05949703c0b2580c50401d7841405945e0742505016504055050160814970680e2584d504014058ab0814052c41407c4a565c1003c140594ad0400f0682651781003c140994971540b2580c504048050162614054041616c2953081003c0b00149a04014038225
  | 5, 4, 15 => 0x1414059e40a5405041050581f50740f3641631d49a0400f05006533c10050160a9405041741b45b501414098220a5405040140282f50141003c401294100e84705016555c1003c0b001410074640502650400f0501678d405041e20502652c4020506a0814050404e0440c5
  | 5, 5, 0 => 0x1517050160a540202c14058295040140582a261405040250500a54f80f050160a54051081405829500814098290814050401607c0d5014100501f01941003c14059e5529402050160a553e040020501650404902c140594050413c0985b50404905026081405374d92757d5
  | 5, 5, 1 => 0x1003c000790100c414098205014b10504312941003c147a9e950400f360160814055d0141102950ac10154140594050405a0985b50140f1a0260a54ad0406601c1650405905026081405041e8050165074140582f0a55e70400f05016501410051e60594052c4141884a5
  | 5, 5, 2 => 0x40140982f3b941000814058ee525c6601c0a259405041010502650400f02c2616d41d09414058295014104d0000a9405041a40504450ac10120140994050401607c235014161b45b0a541002c140582a50e010164140994100c40b05016501410068165794100502a098205
  | 5, 5, 3 => 0x1448050160a5405308240585b52681003c0b001405041eb050165014103649d5f556a2c40f0506a525c0f2580c0f14050400f1002650400f0680a00141003c4e02c0c5014dd11cd9059410068160381f5040110501607945e0400f13800525c140c0960bd4050410510c165
  | 5, 5, 4 => 0x740f050a30a542b040140a8265014cc0901616d4c503c1616c2952b41003c075514050400f3f01650ac1003cf0059405124140582950147003cf90014050400b07c005014101401603541007402050a35015650501905949a0500e0bc295040c40585b0814dd03cd9274205
  | 5, 5, 5 => 0x14107bc140594100743d0501650ac100080705945e050d00582951cc100501607d41012414058f55014100585b4b1405041ee05016501402050167b549c074020502650400f050b40814dd0e00f3649d50141003dec05941003c140986550400b050000bd4050401607d5a5
  | 5, 5, 6 => 0x1410278140994050401f0018e52541003c2616d49702c002588c5014107c014059474040640501651d0101d8140594380400f050b450ac0f01c160a549a094140382950400f068164314f303c143c42051781d0501607d405040430582355a80f050260a540506850058295
  | 5, 5, 7 => 0x1410050167d9410138000a8205014103b06d16d4050400f051f557d01003c14039405040141b426501402050bd301405040163a45b50401a10c1603949703df30589651781005016089405041f205016501410050166f95f10400f0501650401d0501623140504014480265
  | 5, 5, 8 => 0x1d0100084005941003c14059f95014490506a2a5405040021380c5014cb050160a5405040140281f50141019c14389405041f80501650ac1003c1a029405041c1050165014102d41409941007414059c750ac101204e0014d52c40f0506a50141003c1428d5f70400f0680e5
  | 5, 5, 9 => 0x14104e81616d4f20413a0502652b4102ec070594105900f01c0a5014103ac1438940504002050e25014dd3649d0bd4970441a0389650400f050262f947403c400582950140f0505205950f0400f1001650141010c1656940504014059fa50140f1380c0a542b0400f050b45
  | 5, 5, 10 => 0x401d050165794053cc143c42f50400f13800195405040660514250147003c141a940504014059fc50ac10138000a94100740f58955501414059fb0a540509504058295014100501624941d0501607c29501410050b40bd405040140283b5014b10901405940503c14388295
  | 5, 5, 11 => 0x14dd03cd924140500814059635014b1284141294052c4490504a5014971dc9603149c0400f02c00525c140c01f2594100501f098ee5074140583b0a54050417c0585b50401d03cf900145a0585b0a420504076050160814053dc140582950141005043029405040630985b5
  | 5, 5, 12 => 0x40fb03c1409940503c401a8295268140381f0a54050400f03003503c140581e0a540525c2a25803525c002581e0bd45e050160bc29501410008401a9410008140581e50740f050263bd41004414098205270740081405941003c14029185014107f41405940515024050165
  | 5, 5, 13 => 0x25c4602c002594050400f7fc00501414058560a545e094140582950ac1019014059405040143101657d01003c1413140f100160a42050400b0501f00149a040140395e52e01009414059405040164945b5040140582219541003c14059fe50401d5c41405941000840058205
  | 5, 5, 14 => 0x14101241608d41000814059225014100c4160354050400f0520250141616c220a54054d41616c295014106e01a0594ad0400f01c2c525c1410c3025941005043098ee58040f0c8160a54050501644c295042000501608141007446050165014142f49930141007414340165
  | 5, 5, 15 => 0x1d00f050260a5405040142d20450401d101200594000406701c0a443c1003c1409946b0400f0502653c8101981409949a0504303829503c1405829489405040660509d51d010008140994101680b050165000050400f0852030400f0501652701d1681616d4054e01616c295
  | 5, 6, 0 => 0x8200f050160a5410074140282f581c0f050160a5405052060582950400f0680e2b14050405a2745b5014dd3649d07d410138110002052d80f050160a54102c0140582050400b050430014102d8020501650142d050160a54050400f58909501431068160a54050400f362055
  | 5, 6, 1 => 0x14f30501f3c54100c41a0580e501410124165694058340f0506a5014020501683149c0740f1001655a81003c4005940504054050165014400582f0a54103ec0f1380050160b050160a549a040460500e5040310585b08149c014240585b526810828140396090e00f364165
  | 5, 6, 2 => 0x3740f364167314100745a0985b50141003d5416d40555c0f3e40050141003c402754050944005829501410838140594140582f0a46550400f02cd90014cf03c140582950153c050160a540f17c14058295040cb0585b081405041010585b533c10008140594103440f02c005
  | 5, 6, 3 => 0x9414058291954382c40f0506a5014101201402940516814058295014dd364432754050413805026503c140582926140524414058295848dd03e1105942b0404e04400501410050168414050401405a0f5014dd03cd92d14050400b0002a5040020501626140504135050265
  | 5, 6, 4 => 0x141003c1200140500814028295014100902616d405040000a98e50400f0509d25141002c140982f543c1003c4e0014730400f0985b501614050161354050400f0521352b41001c1608949707c002581e5014101241402945e0501607c2956641003c14099410050160bca65
  | 5, 6, 5 => 0x14108601405940585c14058295014108581402943803c1409829501410164140296150400f0680e5014102781616d49703c212582050140f4d0000a54100e4140586250141003c680994100740f100265014f3050433c5438040020502650140f05016071405040024d0005
  | 5, 6, 6 => 0x1410868140594b10740f1a85b50400f0585b2e5405040b50585b5178020501632941007425050165014100500a0a941d124140582950141010019059405040161b45b5014100c41402945e050160ec295014100501686540525c112580357181d03c14491405040140593d5
  | 5, 6, 7 => 0x400f0505709949503c140582950406302c1405942b25c0f0849650401d0082616d41d050160a829501410138000894950400205016507431050160a54052c40f3649d504014059c308142b03c140982950000503c1605505e2c4020501650ac10008140994000400f0680a4
  | 5, 6, 8 => 0x26810094140394050641616c2950ac1003c360014050400405016501455010140594100084e0002055a81003c140994050401a14016517810050d0059410074140281f501414058a80a5410074b505026525c0f09c2c25941d03c2616c295014243641616d4ad03c32058295
  | 5, 6, 9 => 0x1425050260a561c03c14058295014101542616d41003c14099605014106cc14099400040070287140147003c4e2154ad0400f0d01651d0101681616d40525c212582f50140403c1405961b0400f05016503c4e000290814101380b0002f5014400581f0a541000814058f55
  | 5, 6, 10 => 0x401d0504302942b04002138005014d2050160a541002c140002a50141003c4e03141003c1405a1f5014101544e0314700740f0506a50141087814059405040cb050165268310500e0a54100741405892501414874160a54140581f0a46550140f050bd30149703c0b258035
  | 5, 6, 11 => 0x400f1380015d40504025410165014143a0160a5405052210582950141002c110014050416e050265014970d49600d41002c1407c26501463050160a541003c1463e2050144010c160a5414058220a42053541003c14099405041c84640050ac0f138000a54100501607ca65
  | 5, 6, 12 => 0x14dd164d9275410074143101650405a0585b081405040110018e501519050160a549c0740f1380050141005026231405138000bc2952c40205016195473040110501650400f0501688940537c140582250400f0481400149703c362580c50413c0585b08140504014059fb5
  | 5, 6, 13 => 0x14101c8140194050401405a2550141003c401a94102d80f0500a5014100441402953e040760501650400b050430994050422405016517810050160bd49703c9600c3c50e0101681616d4050422305016501425138000a54ad040070641650401d050160ed41003c0b000855
  | 5, 6, 14 => 0x404e02c1f0014380400f100165014d00585b0a549a0401a0382f501410008140194050401405a2750ac101681616d41003c070282653541003c4e0014970680a2582f5178100941405962649c14058295014b103dc821545e124140582950400f100160814810400f02c005
  | 5, 6, 15 => 0x17831050160a54050422905026501410138002314050400f05003501410050168a14050401616c225014104d41616d40504014274225014100593316d4105d00f0680e5014100501644d40503c1401829507411050160a549a040140383b50149707c21259405040140995e5
  | 5, 7, 0 => 0x14108b01405962b0400f0501651780f0985b0a5405040020582350400f0500a261410278140582050400f02c00639405041380585b51780f050168a94970002a2581e5178140582a0a556a0400f1a0165014140983b0a5405041d40502652e01003c2616d41007454050165
  | 5, 7, 1 => 0x400f02c140296080400f05016581c1003c140594050401481816504002068160394102d414058205014148b8160a54102d80f0501650141003cd351d4050422d0501650140f058230a54100985b0bc205014100b414059497104070289650401d4041616d42b0400f100165
  | 5, 7, 2 => 0x14101902616d4730400205016533c1003c140594051244005829501410118140994051381f0002950140f02c000a5410074420501650141003e300014050400202c0050400b044140014050401405a2f55241003c1616d405040400582f503c1a0580e0a549c07464050265
  | 5, 7, 3 => 0x401d0586d16d40503c00638295254100585b0bd41003c140589850400f050168d140509014058295014100080063940504233050165014140585d0a54053757c3641651cc0f050160a5405042320501651781d008140594050402510016501631050160a5410050160bc655
  | 5, 7, 4 => 0x25c1a0281f2594100744805016501410504145554971200b000965014100585b6c94050400f4d00050001003c3600100503c1402829501410008140294050400f66c9d51d01003c4e0014050400f0858e5178100501607d4a503caf058ae50402505016195405040720500a5
  | 5, 7, 5 => 0xac1003c14099405042350501657181003c1a039405040461380050141018c00639405010140580050401d0685005941d050260bc29507402050160a541d050162a02951cc1018c14059405041b50585b50401d1241405945e040140583b5268100680e07d40504217050165
  | 5, 7, 6 => 0x1414058ab0a541003c1405a3750400f052110294050400f05013504002050263b94050416e0585b52b41003c3205941003c140c0ac50423603c0b00141d094140982950401f0985b081405040720501650400f02c00031405374663641650401d0c4140594970c40b000965
  | 5, 7, 7 => 0x74140582f3bd405040400581f50401d03c4e03141003c1205026501639050160a549a040490500e52681006843039497044002581e517811050160a540f050263b82950401d32c1405941003c143b426501455050160a541003c14099ac501410050162a16380400f050165
  | 5, 7, 8 => 0x141003c40815405040400583b5354100501905949a040140382a5074143a0160a54100501607c655014b10506a1354050402505026526810164140394050400f3e40c58701003c140594050423b050165014a1050260a5405124140982950141003c008e949a00814038295
  | 5, 7, 9 => 0x1410050ea8f54930400f0990c5014970842a259405040630501650404e02c000a94050404010c165040140583b19563c0400f0585b517891050160a54050502a09829501410348140594950401607c5b575c1003c140294702d80f050165014970845325940516414098295
  | 5, 7, 10 => 0x2541010c1616d40525c55258035014c40585b0a56260400f02c0050400f068260814050400f8fd5550400f138120014100901616c2050400f138ed001474050160bc295014100585b57950f040140582f5040551f81405946b040140582f58f81003c140594dd03cd9058945
  | 5, 7, 11 => 0x407602c14059410190140982050401d4d41616d5f70400f02c0050ac10418140594052c4020509d525c36000960bd4053cc02050f150401d050161594059000f050265014100944e001405374bb36416525c0b00096159474094140582950149703c9600d41d0501f098295
  | 5, 7, 12 => 0x1410198149094050400f050065178140982f0a541d0501607cef517802050160a541002c1105026517814058a80a54100742d0501650401d0c41a0594050400f9040051cc1003c0063942b0400f068265040110501629945e040490501650144e0002a0a54101900b050165
  | 5, 7, 13 => 0x141003c4e00d45e0400f0985b50141005016911599040250501650141090c1409945e0941409829517810050160a9405040140983b50401d100160bd45e0403105016501410068260bd405041430501654f81003c400594050404210016525c480680a25941d05043098295
  | 5, 7, 14 => 0x43c100501607d46b040140581f50ac140582f0a541003c40058ee501464050160a549a040110500e501476050160a541003c1a0598c525c1a0282a25942b0424605016501410050269154970c41a0289650147000814059425050160a42050141003c1608d47043c0f0506a5
  | 5, 7, 15 => 0x40140588c08140504066050e2501410090140594100740f4d00050400f02c1464941d03c140282951cc1003c1405942b094140582950149704421259405042310501650404e02c11001410074020500a504014058570bd40504414098295178143a0160a54740501607c295
  | 5, 8, 0 => 0x40020501629941003c1405a485040140582a1954100c41405865501491050260a5474050430582951ac100504305949c0742505016500814058291954380401406416501410138000ed4970d81f00096504049050161954050400f0018e50141091c1409962604152050265
  | 5, 8, 1 => 0x144e044000a54050401a07c265014b0050160a540f02c14098295000050101405901007414058a85014aa050160a54d5040140582f50400202c14099405041b80585b503c14058292994100756e0585b54f81003c1409941003c2616c655014101081409945e0501f098295
  | 5, 8, 2 => 0x178100441405941003c14098ee5014101541405940504014058ab501410504140014053740f365425178100b4140594050400a07c5b50400f0d80b0014140583b0a42050400f3e400081410074250502650001003c0b0310050c41616c29525c0f02c21259410074190585b5
  | 5, 8, 3 => 0x147003c6a16d410074143a0165014100585b24950f04042050165040140581f15d41007463050165014100509d249405040a105026525c6302c002594053cc450501650401d3481405942b0501607c295014d4050160a5405042390501651781410c260a5405040167e85b5
  | 5, 8, 4 => 0x1649050160a5405040c40585b50140f410160a541003c4e000ee50400f3e41200149c074140583b5014103e4000bd45e040910501650401d4641405940f1380b00029504046050160814100744e0002f5040021380b00142b0400f3e40054f81003c4e00140504042138005
  | 5, 8, 5 => 0x92c1003c1405949712036000965014971b86d25946b040590501650400f0d8140594100740f05006501402138000a5410044140586550149718c21259405040491380051d010094140594741241405829503c7b050160a540504048138005354100501607d4050424a050165
  | 5, 8, 6 => 0x124140582908141d1901405829525c360002a25949c2d80f050165179b603c1405949702c960302f525c0f0009607945e03c140582951c01d0081405952b03c14058295178100081405945e04014058a8525c0b1bc002594050424d050165014100501693150f040140582a5
  | 5, 8, 7 => 0x742d050163bd40f0985b0a42050ac48050160a54100082616c205050160a829081405042520501650401d03c0063941003c1405a5150425003c0b00142b040140582f50141003c0093d405040f907c0051780f05016709410094140582059381003c140594100744e07c005
  | 5, 8, 8 => 0x6d80f0501619540f050160a46550ac140582a0a54050404e0005652040202c140594100081405865509414058ee0a54050400f94c00504012050160bd41003c4e0001e5050160bcee0a540f004140582950ac1009414059410050163b42f5
  | 6, 0, 0 => 0x25c07058960bd8c6014109600f0509d60400f0586a16c2061781003c14058ef60165703c140582962e01003c14740166958100740f0501660400f72039050166014dd09414058296014103641607c0060141003c14954166950050400f0501661780504025050166014700400f0502660142549c140582960400f05016196206
  | 6, 0, 1 => 0x394050400f050166178c20400f05016600005040490585b5178d103c140582960141003c1466c2662b405040140585c62e01003c14364166014109680f0501660141003c140c816671805040140582f60401d03c1405a596000050405a050265014dd0400f0585b6014100501a14016601410050431a82660149710c002598e6
  | 6, 0, 2 => 0x141053c310501660141003cd9058c762c4100741410c1661780f050d90582960001003c14058a6596c9c0740f050166014b10400f1006a6014971981a2582660401410c160982060ac1003c140582960401d03c14099556014100944e050166014100500e0002a60ac97138000a89660ac1003c1401c166014b103c141a8266
  | 6, 0, 3 => 0x5040590509d500005040b00501650001003c0b050265014dd5d00f3641662b41003c14059186014103440f06816604014364160bc2060149718c960985b601410008160005b60400f0501608094601497050162587f639c950400f0585b624c050401410c16625c0f0680e2580d62681003c14038266000050081616c295
  | 6, 0, 4 => 0x14e7040020585b601410588b50501660401d03c1616c296014970500a2585c600005040590585b50140f0580016c29625c0f3f40b000966014109700f050166014100500e07c2660149716926058966000050404e04400501497050430289660141003c140004a62c41003c400582067dc1003c0b050166718050400f3f0166
  | 6, 0, 5 => 0x1cc1003c140598e60141003c1451c2660165e0400f05016601410009090585b6374100740f050266014100081616c206014c204066050166014105d00f34c16600005040310585b5014e703c1616c29600038040140581f5014740400f050266270100501607c206014f30400f0506a6014979746e0589660141003c1a364166
  | 6, 0, 6 => 0x149797c162585b6014102d80f0501660140f4241616c29625c0f0500a2591860401410c160811860141003c4e0500c60141003c160015560140f0585b0a4206014977f4140589663cc1003c140582060141003e410501660141003d620595560ac9703c1a05896603c14058292b8206000050401616c4d596c050400f0585b6
  | 6, 0, 7 => 0x5040cb0585b50141003c1405a636014dd040140641662800503c14058296000dd03cd9058205014109880f06816600010050160ec20501410364430580061d01003c1410016628005040140982f60141003e610501660401d03c4e05800601410094140584462e01003c1405a606280050400205016625c1105096098206
  | 6, 0, 8 => 0x401d03c14058c0600005040140592c50140f050bd00029601410190143641660141003cf9058006014f3040660502660141009414058296014102c014058c06014100941401c1660147003c14364166000c503c14058295014c20405a0585b625cfb03c142582664a005094140582960149703c96030036990050400f0500a6
  | 6, 0, 9 => 0x1497050c40589660002b040140581f5000050400f058d650140f05016814296014104e8140582660400f051ea05820601497068162582f625c0b0501f00096625c0f99c16259186014cc0405a0585b6000dd0e00f364165016660400f052056268970500e2595e6994100740f0501660141003c140990c62c41003c14059226
  | 6, 0, 10 => 0x14100081616d0860400f0585b0818c6268100740f068166015650400f050266014100081405a6960400f0518f058656015660400f050266014101140f0502660141003c14058856000100740f3c016525c0f01c0a2585b67dc05040670501662c4740400f050266014100586a16c2f60141003c1405a6861c10f0400f050166
  | 6, 0, 11 => 0x14100502627c2f60149703cd3058966000100741607c5b501410008140589f60000539c0f058e650140f0585b4202960140f050169a429601410050160bc656270052c40f0506a6014cf0400f050166014b1040110501660141003c2616ce660141005043038266014b1040140592a60149790c14058966014700400f138006
  | 6, 0, 12 => 0x14976e01a0589663140f050160a4c060405a0501616c2062b49703c070b0966014c20400f10016601410050167382a60141003c149a81660140f0501627c2960400f05016028206014970c5050589660141003c16320ae67dc050400205016625d41050960982060140f050160a62a6000ad0406701c165000380401410c165
  | 6, 0, 13 => 0x25c5a050960982060400f050160826c627005040020502660141003c14000266014970c4162580d62b49a0400f0681660166b040020501663741d03c143641660ac970500e2582f60149703c1425a0262685e0400f0501660141003c140589867dc0503c1405829601497050162585c60141003d62050266014b1040400582f6
  | 6, 0, 14 => 0x166e0400f05016601497198162585b60141003c4e0005b6014dd0501607c296014e70400f05026617805040140581f62700503c14098296000ad0400201c16525c5a02c14058966015570400f1001660000525c0f0849652b410074140582f60166b03c140582960401d008140586a60166d0400f0501660001003c4e02c005
  | 6, 0, 15 => 0x14109c40f0501660141003c141006a62b41003c0705800625c0b050430009660141003c144242660149703d624249660141003c1405a7063081003c14058656014f3040140582f6000ad03c070582950141003c1405a6f6014140582f0a4ae60009719c070289650740f050161a8296294050400f0501661780f050bd058296
  | 6, 1, 0 => 0x401d03d340501660140f050260a4c060400f05040058206014380400f050266824050400f0500a626805040660501660141003c4e4245b60141003c14099bc60404e02c1105016625c0f0680e258ac625c4e04400258206016740400f0585b600005374d90582f5014109cc0f0502660141003c1405a7262689703c1a028966
  | 6, 1, 1 => 0x14109d40f0502660141003c1616cae60140f3641616ce6625c162585b13420671805040140581f601410074490501660ac1003c140580a625cfb03c4e00096600010074430585b5014b10405a050166014610400f06816625c070581f2598c601425050160a4ae626897118140389660156503c1436416625c310589616c206
  | 6, 1, 2 => 0x14dd03c4e36416625cd103c0b0009660159f0400f050166374740400f05016601410138140583b6014c203c1616c2960141d008140582961780f05032058296268050405a0585b61781003c14058266014100580e16c2f625c31068160389660400f05016195e960141003c140598e60ac97120162585b6016760400f050266
  | 6, 1, 3 => 0x14dd2c402050166014104d4140585b60141016414058c762c41003c0b050166040143641607c2060141003c140298c60141003e770502660401d03c147401660141003c140990862b40519c1405829625c0f02c162580c6000740404905016525ccb0589616c206268100c4140582062c41003c140982063945e03c14058296
  | 6, 1, 4 => 0x43c1003c14058006268a00400f0502660ac971381100096601410074140582a60149702c000a896600005040021380059e0050400f10016625c0f05896358206014104e0140585b60149703d542585b60141003cfd0500062b405040490501660ac050400f05026601410050160282f6014dd05043058296014100501616c226
  | 6, 1, 5 => 0x280050401407c2660149712014028966014100740f0985b6040020501616c206014101040f050166014100c414068166014101981405826601497068162587f6014974e0142582660000503c4e0002952c410074490501660149703d09259086014100519b9e416625c6702c1405896601410074140584d62b40500814058296
  | 6, 1, 6 => 0x141003c141a95562b4050403105016601410368140582f6718050401410c1661cc9703c960985b625c0710c162598c62b49701c16258226000100740f06816503c140585b0a42060417403c14058ee60400f0527b0582062b4050405905016625c14058960bca66268050400f1001660ac970582a2585b69e8100740f0585b6
  | 6, 1, 7 => 0x1410050160ec29601410050400582f60001003c1401c0a50144e04414058296014dd03c0736416601410168160985b601410050070583b6824050400f0501660141003c4e0002062b405040140584d60167d0400f050166014dd040023641662b405040140582a6014970002a2598e601497050169f022625c0b050960982f6
  | 6, 1, 8 => 0x141000814058ca60401436443058206014100586a07c5b68549703c1a0389662681003c1405865601497278162585b6014b104067050166268103440f0500e60400f05016554206014c20400f050e160401d03c1405a6062b4050400f0985b6014dd03cd9058296014b103c143646a60141003c14058f5600005040110585b5
  | 6, 1, 9 => 0x401d03c140589d6014100501607c656014970586d2585b60167e03c14058296014970c414028966014970501625a1969add70400f0501660141003c14098ef601497050162593d62681003c143640e601497290960985b6000ad0400f068165014b103dc80506a61781003c1616c296014105900f0585b60005e0400f050165
  | 6, 1, 10 => 0x141003c140598c6268050409e050166014b1040140982f6014100081436426601410198140995560400f3e414058206014100501f0989f62705e0400f050166014d103c140982960149719962259556014970500a2584d6000100746405016501410369b80501660149703e7f00096624c050400f0985b6014970500a0a8966
  | 6, 1, 11 => 0x15570400f0502660ac970500e07c9660009703c1a02896526805040020585b6014100501613456627010074640501660141003c1405a816014b1040400581f601410a000f0502660140f050d90982960141005016000226014b103c14058296014972d4162585b60141003c166485b66f4050400f0585b60000505016088295
  | 6, 1, 12 => 0x50406605016501497058963582f60401d03c14058a9601410008141a80062c41003c14058f56000050413c0585b50009a0400f0680e50141003c14059ba60141003c163205b62701d03c1466c166015a403c140582962b4050400f050e260001012414058205280050401410c26601410a08250501660141003c40058266
  | 6, 1, 13 => 0x1410008af05016601410050160882068981003c1616c2061781003c14058c06014977ac16258d660140f0506a000296014105d00f0985b600002050160a42050ac050400f138006848050400f05016601410364160002a60141003c1405a8462b410074140581f60141003c1405a8362680503c1616c2962b4c20400f01c166
  | 6, 1, 14 => 0x25c0f0509615c26601497068430589660140f2bc1405829625c6302c140589660141003c14099e960141000814058ac62700504066050166014dd04066050266014f3040140581f6014105903d05016604002050160002060149713800258226014700400f0509d6014140581f0a4ae6014100586a1885b60ac9703c1451c966
  | 6, 1, 15 => 0x141003d9b0585b60141003c1405a86601410168161b45b60147003c140588562701d03c140585b60140f050160a4ac6000050405a0585b500005374d90581f50401d03c142f41660141010c161a85b675c10074020501660141003c14340166014140585b0bc2960400f0501609865603c14058000a42060141003e85050166
  | 6, 2, 0 => 0xa1c1d03c14058296270050405a0585b60ac9703c36000966040021380b0501660141003c140395560400f0e4140586a6000100501613420596c1003c140582064f81003c4e05016601497068500589660141003d3405000600010050160a82050152e03c1405829675c1d03c14058296000100c414058205014b103c161a85b6
  | 6, 2, 1 => 0x140f050164902962801003c140589f60149705096099b26014b103c141a8a96014972e8140589660acdd0400f05016603c4e02c140582960401d138140582f60001003c2616c20501410050165542f60002b0404805016501410050430989f625c4e02c002582f601410050160892c601410008140592462681003c160385b6
  | 6, 2, 2 => 0x141003c14a281660141003c163c45b601497154960985b62681003c140580a60141003c1409a89600010050160bcee50ac97050430389660141005019058c8601410154140580c601410008160985b6014100580e07c5b6014b10404010c166016880400f050166014250501616c29600005041010501650009701c0a1c4965
  | 6, 2, 3 => 0x50400f100165014102d4140582660ac1000814058006014105f014364166374100740f0585b6000050400f0515452b4100741410c166014103e4140582f60141016814058e660400f05016038ac60141003c14058a360141003c140580c60140f0582616c296374100740f0509d601410169b0050166a2c050400f050166
  | 6, 2, 4 => 0x14b13cc0f0501660140f050260a4a9625c0f3f41a058966014971544e2580c60141003dc80500060149732c140589660ac0f05016000296014c20400f138006014f30401410c1666e49703c07258266014dd39c0f0585b60141410c160a4ae60400f3e4120501667180553c0f05016601410050160281f60141003c1651c5b6
  | 6, 2, 5 => 0x25c140581f258a661781003c140583e60009c074020501650001003c140586550400f05016000576014102bc143a0166015570400f13800601410008140380060002b040140582a50400f13814058ee6268050400f05026600005374d910c16525c0b050000a89660149703c4e2580c60141003c1a0586a6270050400f100166
  | 6, 2, 6 => 0x2c4740400f0585b6014b803c140582960149703c14258e260001003c1405894501414058000bc2960140f050bd098296014dd04025050166898050400f0500a600005040670585b501410095270501660401d03c14098f160141053c020501660140f0500e0002960141003c1405a8c60401d03c140985b60149705016258de6
  | 6, 2, 7 => 0x950400f0585b5a34050400f050166014101244e05016601410168140584d60149702c110009660141003d9b0580060154f03c14058296015650400f0585b60149703c2c2585b6178050081405829625c0f414960982062701003c140586562701d03c1405800625c0b0501f2582660401d050160bc29601410368140581f6
  | 6, 2, 8 => 0x141003e900501660140f364160a4ae600005040020509d525c66050162582060400f138140002068540503c14058296014101680f0985b601497588b525955601410050400581f60141003e8f05016625c0f138002585760141010c160385b6000050409e050165178103440f05016601410074110501660141003c1405a8e6
  | 6, 2, 9 => 0x1410050430580a60001003c0b058005000000400f0680e42b410050070582f601497050960988c60009703c072580650000503c14274295015d70400f3c0166000050402616c2f500005040140586d51cc9704414058966014140582f0a4206014dd164140582961781003c1436416601402138140582968040503c14058296
  | 6, 2, 10 => 0x16910400f050166000b10740f0506a5014b10401407c26625c5a0589616c2062b405040110501660742503c140582968981d03c1405829601497044002598e67dc050400f0500a62b4050400f498166308b80400f0502660149705016258f6671805040490501660401d094140582960141003c142740060142505016000296
  | 6, 2, 11 => 0x1780f050160382960400f050162b8206664c20400f0501660141003c1427420601425050160a42060141003c1616d61601410138140584d601497a4c1625856601410138140582a601410344660501660400f050163b82960401d03c14058856014e70400f0585b60414f03c140580e6014100c44e0501660141003c1405a926
  | 6, 2, 12 => 0x141000814058e665c01003c140582060141003c1418016627005040bb050166014970581f258d6601410198143641660141003c14059ae60141003c4e0985b6016950400f0501660140f050161a8f1625c1401c0a2582f60149788c14058966014b10408b05016633c100740f05016601410a500f05016603c1405829080ef6
  | 6, 2, 13 => 0x14380400f0509d601497044140289667180504031050166014b1040330501662b41003c07058266014101241401c166280050400f0501662b497068162582f625c0b050432582660141003c14a581666c4050405a0585b60001007402050265014103681410c1660149703d26028966014109cc0f0585b63080f050160a4206
  | 6, 2, 14 => 0x140f0585b0a4c060401d03d620502660001d03c14098295760050400f0585b6000055b402050165000c50400f05016501410124140582960ac97198140589660ac1003c4e050006014103445a0585b63541003c140580060141003c1405a9860140f050163982964a00504025050166016970400f050166718050400f051246
  | 6, 2, 15 => 0x14b10400f1a85b60141003d05058ac60141003c1409918625c0f05154258206524c20400f050166014971c81425806601410168d90585b6268050400f138006014140581f16c2960141003c142f4006014100745a0501660401d03c140002660141003c160010c601402050070582968240504064050166014100504010c166
  | 6, 3, 0 => 0x25c4e02c1f00096603c1405829081e962c41003c1616c206268970680e2582f6000050400f050e150140f05016738296014b103c141a88560ac97168162585b625c0f01c0a258266014b10400f058236014101641401c1660141003d341001660400205016081e960140f050167b4296014109d40f0585b60141000814059ce6
  | 6, 3, 1 => 0x1410050160a82961cc050400f05016601410050070584d6990100740f050166014100c4140582962b405040670500a60156503c140586a601410050070582a662c05040140583b601410a640f0501660401d138140581f601497050960995e6014b10401410c2662c47403c140586a6014100501607d55601410138140002f6
  | 6, 3, 2 => 0x141003cfd0502660149710c16258d6625c670589616c2067dc050400f0501660141003c2616c2960140f050bd0a4c06014970589616c2263141003c14058c06014103440f100166000100501607cee50141003c070985b62b497104070589660169a0400f050166014100501613429625d7403c1a0389660141003c1405a2a6
  | 6, 3, 3 => 0x25c9e0501625820625c0f02c002598e61d01003c140585b60169b0400f0501660141003c143a81662b405040020500a6014974e0162585b62b41003c1409820624c050405a0501660001d03c14058ef500010044140582050141003c40364166014103e4140581f601497138002588c60149703c142580362689703cd3038966
  | 6, 3, 4 => 0x141410c1616c296014b1040491001662701d03c14058ef60141003d09058006040d103c140586568ac9703c1405896601410050160bcae61781003c142f41662b40503c140282960ac9703c145509660ac9712014038966014971681402896601497104140b09660416403c140582060401d03c140598e625c0f0500a258986
  | 6, 3, 5 => 0x141003e9d05026628097198142589f601410a700f05016625cb5050162582066f41003c14058206270c20740f0501660400f050d90586560149703cd351c96601497068162584d62801003c14058ac625c0f0580e2580d60141003c16431086014b10400f0595a625c960985b0bc20625c140586d2582060141003c141a9926
  | 6, 3, 6 => 0x141003d050501660401d198140582662680f050160a4206014970501625a2f6014dd040140583b63081003c140596060400f050163202060141009414058ae60401d0501607c296014140581f000296014100504305955626810008140582060400f138140581e601410a7c0f050166000050400f0502c50169e0400f050166
  | 6, 3, 7 => 0x1410074140982f601410008d90585b60141003c140580d60141003c14a801660417403c0b050166014d103c1616c29601410050161a92c6040140586a1882060401d03c1449816625c0b044140009660417403c140982060141000814058c76014c2094140582968541095c0f050166268050400f068266014700400f0506a6
  | 6, 3, 8 => 0x141003c141b81660141000814068166014cc0400f0585b601410a000f0585b60140f3641616c296014b103cf90501660141003c1405aa162b410050070581f60149711814258266000050401f0985b51c01003c140582060140f050160a4c76014b10401616c2f63945e0400f050166014140581f0a42060ac970500e0a8966
  | 6, 3, 9 => 0x141003d090590866ec050400f0501660007403c140582950006b0400f0501650140f0501a058296000053745936416501410050160982262c40f050161a820600074040020501650141003c070002662681003c140386a60400f0519b058206014b10400f0500a6824100740f05016600010168140582050141003d6201c266
  | 6, 3, 10 => 0x401d03c140598c62c41007402050166308100740f050266014971c81402896617810050160bc2960141003c140582360165003c1405829601410590140582f625c1401c0a07c9660141003c40058a96014dd0400f050ea625c0f050162589860141003c1405aa261d01003c140580062b405040140982f6014f30400f0985b6
  | 6, 3, 11 => 0x6c4976c0162585b6014dd0400f7401660400f0501651c2060141003c1405aa460141034814058c760141003c140399260141003c140994262c41d03c1405829625c0b058002582f6016a30400f050166000970680e2582f50400f050163c4206270050400f1380060149703cda2580c62b4970681607c9660149703c212598e6
  | 6, 3, 12 => 0x2b4100500710c166014970589616db2601414364190582960141003c1a180166848100740f050166014100512d0583b61781009414058296014103440f050e160009703c3600096500010074660501650141003d34050266014dd4b80f0501660e01003c140585b60ac700400f0501660400f0501a0580e66f405040140582f6
  | 6, 3, 13 => 0x25c0f1381a038966014101381407c0062c4740400f0506a60141003c0b0500060740f2bc140582960141003c161285b60141003c1405aa66268970680e07c96626805050160bc2961782503c140582968985e03c14058296014975041425955600005050d00582950141019814098f160140f05016a9429601410050163202f6
  | 6, 3, 14 => 0x25c0f0502c25820601410050160ed8a625c1401c43028966000b80400f050265014970507125806624c1003c140580e6016a903c14058296000050413505016501470040140582f60141003c147402660141003c140595a6000100745a0585b501410124141001661cc9718c140589660400f05016082a860141003c1405aa76
  | 6, 3, 15 => 0x53740f058c8525c9e0500e258ac627005040140582260141003dc8050266268050400f0509d60400f0585b3982062680509414058296014106900f0501660141003c1405a426014b1050161a82f6014971184e0009660ac1003c140280060149718c002598e6014100519b0582f62b497198072582660ac1003c140585b6
  | 6, 4, 0 => 0x14970506d2580c6014101980f0585b600010050260bc20525c1405aac258206014b104049050266001990400f05016525c0f02c142595560141003c140018e60141003c1405aab60ac9703c142582660140f05016aa82962b497068430589662b4103440f01c1660005e03c14098295040fb3440f050166014978d414058966
  | 6, 4, 1 => 0x401d03c140580c6000050400f0514257d0050400f05016625c1f2582616c2060400f58814058206014100441405829600005040240585b5014971c81405896625c0f02c002580c6014103f80f0501660001002c140582f50141000814038266014103b05a0501660141019845050266014100441401c166014100501607cae6
  | 6, 4, 2 => 0x50400f1a0165000100740f100165016ad0400f0585b6014101684e05016627010008140582064f8dd0400f0501660140f0500e0982960401d8d80f0501662b40504014028716000050400f0682652b497068500589660140f2f41616c29625c0f05030258ac60141003caf0501660401d03c14058a3625e3603c0b000966
  | 6, 4, 3 => 0xab8050400f050166014b10400f3601660141003c1409a60601410199620502660000519814098295014101381410c0062689706843038966014973ac1405896637410074140582f625c0f050ed2582662700f050160a42060141003c144246a601474040140582f6014108d80f05192601410050163c42f60141003c144258e6
  | 6, 4, 4 => 0x141003c14274266014100741407c26601410ac40f0501660401d1980f05026601410094140585b626897068500389660009703c270589650141003c140592460425c03c140586560427303c140582060141003c1405ab060141003c14abc266268100740f0502660141019814000266014101500f0501660400f13814098206
  | 6, 4, 5 => 0x2b03c14058295308740400f050166014976e014258266016b20400f05016601410050164302f601410198140982060002b0400205016526805040140641660140f050bd058c062b5d70400f0501660000504064050265014970c416258d66014104040f0585b60141003e67050166014b10401607c5b6014103e48a050166
  | 6, 4, 6 => 0x14101681401c166268105900f0501660141024414058296acc050400f0501663741003c14058ee601565040140582f6014970502c2582f6014103440f1380060000503cd9058c752700504064050266268970500e0a89660141005043058ae6000052c40f1006a52b49a0400f0502662c474040140582f62c41003c141a8206
  | 6, 4, 7 => 0x178100501607c29601410590140581f60145a03c14058296014971b4002585b625c0f050960189f60149103c140582960141003c4e3640062b4050401407c26675c100740f3c016601410168140582960141003c1a0580d655c740400f050166014100585b3982f6014977c0142582660141003c1405ab460141003c14098a96
  | 6, 4, 8 => 0x141003c142f42660149718c140589660400f050163b4006000970680e07c96525c4e02c000a89660400f050260a420625c140589608820601410198140586a601410588140582f624c1003c1616d0c62b405040140587160141003c14058e26014dd040490501662b4050400f0500662941003c140582960ac1003c14058206
  | 6, 4, 9 => 0x25c551f814058966014100741410c2661780503c140582960400f0518f05820627005050160bc2960141003c265545b66f405040140581f624c9703c960990c6014dd008140582960141053c0f0501660141045c0f050166014974246d2585b6178050400205016601497104162585b60400f02c1405829639c100740f0585b6
  | 6, 4, 10 => 0x14109740f050166280100740f05016601410168161a85b60140f450140582960149744814058966014100501607cc860400f05016081ac601497050967e82660141003cd9058ae625c6701c162598c60141003c144240e6014970589616d5e60140f052b5058296014b1040430585b6848050417c050166014971681a058966
  | 6, 4, 11 => 0x14dd040140584d68989703c0b000966014dd040140582a625c0f068960982060141003cfd0585b60141003c070580c6990050400f0515460141003c161b45b601410094140580069f8b80400f050166268050501607c296014105380f05016600005094140582950141003c14ad816625c0f138ed00096601410138140982f6
  | 6, 4, 12 => 0x7180503c14058296014100519b0581f60141009414058206014105901410c1660141003c1405ab862e0b10400f0501660141003c1405ab76014dd0400f0985b671805040020501662b4050401410c2661780f050160a4ca62b41003c1616c20601470040140581f6270050941405829601410050d90582260401d0940f050166
  | 6, 4, 13 => 0x2c410050160bc20601414058000a829604002050d905820600097068430389653440f050160a42060141003c1436016624c1003c1616c206178b103c140582966f40504014058626014dd03cd9058c860ac9705016258226014b1050161a81f60400f05016080ef61781003c140580e60400f05026080656014b1040141a82f6
  | 6, 4, 14 => 0x1410588b50502660140f050161102960428003c1405820603c14364160a42067dc9703c0b0009660001002c140581f50400f05016082ba66f4050401410c1660ac97418140589660141003c14058e66ae4050400f050166000050400f368005000100501f0982050141005016110296000d50400f0501650141003c400586a6
  | 6, 4, 15 => 0x270100740f05026626805050430582960141003caf058c76898052c40f0506a601474040140581f601410050260bc296014100501607cf160141005043058c8601410050162a0296014979746e25826655c1003c140582060ac05040140582f635cdd0400f050166014b10400f0681660141003c1616cc067dc100740f050166
  | 6, 5, 0 => 0x14b1050161a862625c0b044142582660149705016aec4d60149703d05058966280050400205026600005040140588c50141018c4e0501660141003c00099556015b603c140582963cc1003c140982060417403c1616c2061cc9703c002598e60141003d620995560ac9703c1a25826625c1105016258a660141003c14059ed6
  | 6, 5, 1 => 0x14b104064050166014b1050430586a601410af00f050166014100501616c3b6014b1040760501660141009414098296014100519b10c16601410168160385b601410050c40585b6014dd03c143649d66641003c1405a606014971546e058966014971981425a426014b103c141aa6960149703c142580662800503c14098296
  | 6, 5, 2 => 0x10050430982050141003c142142660147003c141a80060149703c0025a6862b4050401616c2f62b4970c41a05896625c0f0500a2589f601497050c4258266014100501607d0c626805040460501660142503c140982968980503c1409829601497068960982f60141003c142f4c060141003cfd0580060acc20400f050166
  | 6, 5, 3 => 0x1410008140989f60149703c4e2580360400f05016a242060140f050160a5c260141003c14031086014100581f16ce6601410050160bcef601410008140586567dc9a0400f0500e60141032c0f0501660141015014058c8601565040140581f6014970502c07c96601497780162585b60149790c142582662c474040140581f6
  | 6, 5, 4 => 0x14971981425ab06268970c41a03896601414364160bc2960141003c400580e60141003c1405abd6014970509609a456014b104002100166374100741410c1662701d3440f0501660140f0502627c296014740401410c1660141005043058f168481003c1401c1663081003c14059ac60140f050160a46562b41007467050166
  | 6, 5, 5 => 0x141003c68058a9600005040140595e5000100740f13800554c97548140589662b4100740205016601410050e8058296268970441403896625c0f068162598c601410138140002a6000050400f58955501557040140582f60140f050160a6be60001003c070580a5014b103c400582962701d03c1436416601410588140581f6
  | 6, 5, 6 => 0x25c0f050002581e60141003dd00585b6014f303c140582960406603c14058206014f3040140982f6014103440f0509d60141019014059246014c204025050166014d1094140582966c4050400f0585b6014f3040020501660141003c14058a662b41d03c14058296270050501607c29601402050160a4ae601497198960985b6
  | 6, 5, 7 => 0x5050160ec2952c4740401410c1660141003cd90585b6014977a0162585b6000050400f3e400503c142f4160a4206990050400f05026625c140589615c2f6000053740236416501425050d90582960141003c14058c7601410051090581f601410050160bde96014101381407c2660141003c0b05026601410050430590c6
  | 6, 5, 8 => 0x25c0f02c1464896682405040bb0501660141010c1616ce660141003c14068166374100740f3641661cc9703c14058966014dd03cd90580060141003c148140060401d1381105016601410050160003b60141053c0f068166015650401410c16601497050430b096625c4e02c11000966afc050400f0501662680504066050266
  | 6, 5, 9 => 0x141003c140596369f8100740f0501660149703c002598e60141003c149a400601410008160385b689897548142582660141003c140998e60147004042050166014b1040141a81f625c1405896230206b0405040140584d60149719814258e26990ad0400f01c166014b1040490585b60141003c1405ac060405a03c1616c206
  | 6, 5, 10 => 0x1007414058225014dd9cc0f3641662c4100501607c2062682b0400f050166014dd0400f4981663541003c143641663140503c140582960757403c140582960141003c4e0008560401d3440f0502660140f0580e16c2960001003c14028205014dd03cd905820601410050160ec206014104d014064166014103e411050166
  | 6, 5, 11 => 0x5a81003c14058a9601410050160ed2c60ac9703c162590c6014101381410c266014100501f098296268100740f0585b60145a0501616c296014977ac162585b60ac9703cda0009660ac05040140581f6014dd0e00f3641660401d03c1436426626897168140389662c4100740f050166270052c4020501660009c07464050165
  | 6, 5, 12 => 0x14dd0400710c166014976e0162585b601410008da0501660401d0501616c2f60141045c14058f160149703c1425ac26014b1040141a862601410168240501660141003c162745b625c0f0501625a486178100940f0501668985e0400f05016600005040143401650401d03c141a8006014974fc162585b60141003c1405aa56
  | 6, 5, 13 => 0x400f050265542060141003c1616ca9625c0f58896554206014970681f2582660141003c1405ac360141003c4e02c006268050400f3f016601410008141001660002b0400f0500a5014b10401410c6a60140f36814058296824050400f0502660401d4b80f0501660140f05016320e66014142f4160bc29601497368002582f6
  | 6, 5, 14 => 0x2b41003c14058ac6016c40400f0501661cc1003c4e0501660401d03c14059246268b10400f0500e68980504066050166014104e00f0585b60005e0400f05026525c14058965782062c4100504305820625c0f01c1625898600005040404801650140f050400582962b4050401607c5b625e5703c1a0589662680504025050166
  | 6, 5, 15 => 0x25c0f0389616cac6014b1124140586a60141003cbd0585b600005040140282f5014b10400205026601497369b8000966014100b40f0501662689703c0a2585b601425050bd0582960141003c14b14166014100501607cef6014971b4960985b6824ad0400f01c1660140f050260a4ca6014dd0405a0501660009703c0b2580c5
  | 6, 6, 0 => 0x1410198140589f60149715414058966014143641607c2960149750414000966898050405a0585b6014970281f2585b6014b103c1409829625c0f0d80b000966014b10400f050f16014972d4960985b6014dd03caf0582960141003c4e0018e60400f0501616cee60400f02cf90501660141003c140998c60141005043098296
  | 6, 6, 1 => 0x1d050160bc2950141003c14b181660141003e550585b60140f050160a5dd601474040490501660141003c4e0500a6014f30401407c26601410108140580060141003c1405a0c6014971201425826601410124140585b601470040140582a62681003c14038ac60141003d3405085601557040140581f601497058967e85b6
  | 6, 6, 2 => 0x898050400f10016601410138110500061d0103440f050166898050400f0515460414f0740f050166268100c4140580e60140f0527b0582962809703c1a058966000050405a0985b50401d050160002f62b405040430585b625c140581f258576014100501607de96014020501616c296014dd0400f2745b6014c23740f364166
  | 6, 6, 3 => 0x14100c4140585b60401d0084e05016601410050265542f60141003ec80502661d01003c143641660ac9703c07258266014100081405955601497588965542f625c070580a2582f601410b1c0f0501661781d03c140582962681003c1a058206015573740f364166014970685025826601410164140585b60002b0400f050165
  | 6, 6, 4 => 0x14dd0406705016625c0f02c144249660740f1381405829666897050162582260140f050165542962702b0400f05016625c4605016258206014971b8162585b60001d0941405829501410050161a822601410050160a85b625c0f0d81402896625eca03c140389660141003c071a8006016660400f3601660140f050160a6c96
  | 6, 6, 5 => 0x50400f1002650141032c140585b6014108d80f0502662b45e03c140582960000f050163b829501410008f90501660141003c140302660001003c14059ac50141001c1616c2f68981003c14058656b2c2b0400f0501662c474040490501660140f050161a8a9601414364430582960001000814058ee5014970c414258266
  | 6, 6, 6 => 0x141003c14ad41662b49701c162584d6178050400f0501660140f050bd0586a60152703c140582960141003c4e038006b30050400f05016601410198141b81660141003c140282960149732c14258266014f30401410c266015d70400f0502660141003d830501662b410050160bc2060140f3e4140582960400f05016000ee6
  | 6, 6, 7 => 0x1003c140986550141003d340506a60401d03c14058e66014101241405800600005040250501652682b0400f0681662681053c0f0500e60141003d14050166000050400f3f01650000512414058295042363ec0f050166016cd0400f050166016870400f05026601410120140580062b4050400f0681660141005043059e96
  | 6, 6, 8 => 0x400f4d0140582060400f05016461e9601497b3c142582660141095c0f05026601497928140589660401d00814058296014020501600029601497310162585b60401d0501607c5b6270050400f3f0166000052c40f1a85b5014e703c14058e6625c14028960bc2060141003c2616d0c6000100756e05016501497b3814058966
  | 6, 6, 9 => 0x2b40504064050166000050c414058295000a00400f0509f50141003c14b48166268050401a0582f6b44050400f0501660141003c1405ad06016a3040660501660ac1003c070580060009a0400f0385b50141012414058206014142f41607c296014973681f0009661781003c14058ca62700504025050166014971204e000966
  | 6, 6, 10 => 0x2b4100081401c16625c0f0d814058966268053740f3641660149703c140849662b49703c07258e26014100c414058006014975886e05896696c0503c1405829626805040140583b600005040020985b5854050400f05147600005050160a8295178b10400f0501660400f1380b05000601402050160a420601410050162757d6
  | 6, 6, 11 => 0x5040b505026526805040140586260141003c000985b62b40f050070582960001003c14038ac50141003d620985b6000050400f050a350000503c2616c295b4c9703c142589f6014105d00f0681661d01003c14058a960400f051d0058206014971b816000966014b103c140584a696c056d80f050166014100506e058266
  | 6, 6, 12 => 0x1410050160a82060141003c14b54166014970c44e0009660141003c4e05155625c5a02c162585b62b49719c1a0589660141003c1409a926268050400f34c1660e0103440f0501660141001c160002f600005040140281f525c5a2582616c2063541003c14058856014b1040490506a654c050400f0501660141005016136d46
  | 6, 6, 13 => 0x1410050190588560401d050430585b6014108d80f1380060141003c140599560141003c2616c2060ac0504048050166015980400f0501660141003c4e0000c62b49703c162580d62c410124140582060ac970500a2582f601410b5c0f0501660e01003c143641660141003c1405ad664a00503c140582960141034466050266
  | 6, 6, 14 => 0x400f05016980206014dd03cd9058266014100940f0502660401d0501607c0066e4050400f0501660ac103440f05016600005040140589250001d0501607c2950401d03c1405abd655d3e0400f05016625c0f050960981e60141410cbd0582960149736843000966280050400f0502660141003c40058236990050400f0585b6
  | 6, 6, 15 => 0xac05040140582a6000050401410c0a5014100501f0995560141003c149a4266000000400f02c0040401d3440f0585b6014975881f259556014100084e050006014970509609856625c070580a07c9660ac1003c143641667609703c14038966014104d0140582f60141003c1405ad862689703c0e2580d6000051c00f0506a5
  | 6, 7, 0 => 0x7dc050400f050266016da0400f050166014972582616c2260141003c14059a160149768014058966014e703c14058c762681003cfd050166014103480f0501660141032c140590863081003c14058ee60401d03cd90585b60140f1381400029601410b640f050166014dd040142757d600010190140582050141003c14059c26
  | 6, 7, 1 => 0x2b4100501607c20625c9e050960982060166b0400f05026601410198160985b601497050169f05660001002c110501650149716a7b058966014950400f0585b6014974e0960985b60149703c0025a4f60400f050162a42060141018c0f0501660141003c1405adb68249c0740f05016627010190140582060401d03c14068166
  | 6, 7, 2 => 0x15570404905016601497044142582660141009414364166824050400f0509d60141019814098226014f30400f0501663182b0400f050166014970c41a258266014103442505016601410044140585b60401d9400f0501660141000814058ae625e5003c0b0009660ac97050162582f62b49703c0b0009660005e050160bc295
  | 6, 7, 3 => 0x1410050430995560141003daa05016625c14058ed2582f601410a7c0f05026601497588432595560005e0941405829525c0710c1602896625c140281f258206014b10740f0506a625cb50509609820600005040143101652e01003c4e050166824050400f0585b6014140580e0bc2960400f050bd0582062c41003c14058656
  | 6, 7, 4 => 0x14c20400f0985b6014100740205026601425050160382962681003c140680e6014975d0141b4966268050401a0581f6898050400f13800625c0f0501a0289660404e050160bc206014100501600056627005040140583b60401d050d90641667dc9703c070289660141003daf05016625c0f138002581e61780f13814058296
  | 6, 7, 5 => 0x141001c1607c0060141003c1405add60401d03c1405ac360141003edc050266014100941405a60601497138002585662b410050430582060401daa40f050166014b103c1616c2960141d03c14098296014b10400f0504a62b405040670502660141003c1616d8c62b4930400f050166014b1040020585b60141003c140389d6
  | 6, 7, 6 => 0x178100081405829600005044140582950400f050160305760141003c1405a6c67dc050400f1380062e01003c140582960ac970500a07c966268970389616c2f625c0f0509609898625c140582a25857601410050160bca960401d03c1405aaa60141027814058ac6848050400f0585b6374380400f0509d62b49a040140582f6
  | 6, 7, 7 => 0x25c1401c0a1c496625c0f05016258a660141045c140582660400f02c140585b60400f0502616c206040b603c14058006014101904e0501660425c03c140582060141004414058006280970509627c2f625c0f258570985b6014101d84e05016625c1410c0a258206016de040140582260141003d2605800601425050d0058296
  | 6, 7, 8 => 0x141003c141001660141000814058c86014104d0140581f66f40503c1405829601410138110502660141004414058206268050401a10c1660167a0400f0501662b4971680705896625c0f138960305766f40504002050166014b15d00f0506a601410050bd0582f60000504054050165040140582f0a4206014b103c14058c06
  | 6, 7, 9 => 0x25c14310162582060ac9703cc30589660940f050160a42068980f050160a4206014700400205016601497050bf25826633c1003c1405800601410094142f41660141001c4305800601410169b00585b604025050160a42060141003dc40501660167e0400f0502660141003c14098ca60140f0501632029600005041010585b5
  | 6, 7, 10 => 0x1410190140582960141003c1409a42626805040140584d6014b1008140586a60140fb7c140582961780f050160a4656000052441405829525c0f050160c0966268050400f0512460149732c162585b60400f050162142060147003c140582960ac97050430289660141005211064166014e70413c050166014dd0400f2bc166
  | 6, 7, 11 => 0x100080b0501652b4b10400f01c1660ac102d80f0501660401d1680f05016601497368000a89662541003c140585b600010008140982050ac970501607c9660005e0501607c29501410720140581f60141016814058006016662c40f0506a6040140582f0806560141019c140585b60400f050160009860000516814058295
  | 6, 7, 12 => 0x14100502616c2f60400f0500009820625c0f138002589860141003c142744c63909705016258e360141003ee20501660000f02c140582950141003c1405ae16016e00400f0501660149703c963885b60141095c0f0585b60400f588140982060141003c14059dd60009702c002582f50000f050260a4205014e70405a050166
  | 6, 7, 13 => 0x2700553c0f050166178100740f0501660400f13814058a6625c140581f3b49660147403c1405829627010074140582f6015d70416e0501661ac050400f05016675c100740f05026601410050d90583b601474040020501660400f02c14058006014140580e07c296014971684e00096601410168144241660141016814058206
  | 6, 7, 14 => 0x14101681405908625cfe03c07028966014100b414058ef60141003c4e0519262b41003c1401c0a60141003c1405ae369901003c140582060001007425050165014100900f0501660400f1380b0502660404e0501607c2060141003dd20501660ac1003c1405885600005040161b45b5a1c100740f0502660140f0501651c296
  | 6, 7, 15 => 0x14100501607ca96014b10400f138006280050400f0585b60156503c14058296014100081616ce660009a040140382f52c47403c140582962b49a040140581f60400f050166382060ac1003c140002660149703c36000966015650400205016601410050162142f60ac1003c140589860141003cf90501662c47404002050166
  | 6, 8, 0 => 0x141003c14098e2600005050260bc295014100096205016600005050162a0295014dd03cd90589d6014100745a0585b625d0605016258986280970501f2589f689805094140582960155704011050166b90050400f0501660141003c1616e9860140f0585b3982960141410c16038296268970381f2585b60401d050160002a6
  | 6, 8, 1 => 0x1410050bd0581f60002b0400f01c1650140f58814058296040140581f0a4206014101501436416625c0b05016258226014b80400f05026601410050000982f60149718c1425826601666a000f0501660009c0740f050265000050401a14016527005040490501662b4050406605016639c950400f05016601410588140982f6
  | 6, 8, 2 => 0x141002c140582f600005094140982950141003c14ad8266014109740f050266280100740f05026601410050260bc206014100084e050266718052c40f0506a6664050400f0501661780503c14098296014b003c1405829624c970581f2590c627005008140582960141003c14058b462681003c4e0500e6014102c014058296
  | 6, 8, 3 => 0x4a0050400f050166270050400f0985b62689710c0e2585b60141005043058a960149703c4e08496624c050405a0585b600005040cb050165898100740f0502660141003cda06816627005040140582a6014100740f10016627005040310501668241003c140582060000503c142f4c050140f138140982960149705116058966
  | 6, 8, 4 => 0x1410050432f41660ac97120140289663081003c0b0501660400f050160818c62c410008140582063081003c140982060167503c1405829601410050166382f6040140581f08065625c161b49616c206014b103c1401c6a6000740400f100165014101540f050166000050400f1380c5824380400f050166014105d066050166
  | 6, 8, 5 => 0x140fb94140582969ac100740f0502660ac0503c14058296014100081409829655c1003c0b0501664c89703c14038966014100501f0985b600005050e80582950401d050d90582f60ac05040020501660009702c1f0009652b49703c1a0589662c40f050160a4206014101981405aaa6ae4050400f0502662681003c14038296
  | 6, 8, 6 => 0x101681616c2050149703c960980d60141003c1616ee663cc100740f0501662b405040670585b60400f05026081e960740f050160a4ae6014105480f0502662b41003c140989f60149718c4e0009660141003c1473826601497050164dc966014dd0400f050b4625c480501625820627010074140581f60141019814038266
  | 6, 8, 7 => 0x141000814058ef60005e040140582f50141003c141a80c6014100501607c8562b40503c1616c2960141003c4e0510962b405040020585b66ec050400f0585b60400f050d9058ee60149703c0025803625c1a1401625820601410a4c140582260ac970500a0a89666f41003c1405a69600010074140583b50ac97050162593d6
  | 6, 8, 8 => 0x1003c4005820501410050160bd8c6014dd5900f0501660423603c14058206015d70400f0506a60141003c1405ae860400f050160302062b405040bb0501660140f050160a4ef6014101241436416601410050430985b601410b9c0f050166014140582f0a4ca625c0f0d814000966000050400f1006a50009a040140381f5
  | 6, 8, 9 => 0x149703c14544966014100501f00026601557040020501660005e04025050165270b10740f050166014105881407c26625ccb050162582065a8b10400f05016601425050160ec296000050501f0982950156d041cd050166014b1050160bc29601402050d905829601410ba40f050166014970502c534966015700400f050166
  | 6, 8, 10 => 0x354050400f05016601410050d90582a6014f30400f050f1601410052110582f60149703d56259556014100c4143641660167e0400f0585b6000052c4141a86250ac970685005896601410164143641660155703c1405829601425050160a4ca625c0f13896030206016660400f10016600005040140585651781003c4e050166
  | 6, 8, 11 => 0x9e8100740f05016600005041380585b5015a4094140582960ac970c4140589660141003c4e001ce60141003cd90985b60140f050160a5e9624c1003c160385b60141003c1405aea60141002c140581f6014b10400f0509d6000050401616c22500005041350585b5014100501f09820696cb80400f0501660141000814059e96
  | 6, 8, 12 => 0x14100501607d8e6000102d80f05016525c0b050162588c6014103b05a0585b635c103440f0501660141016814058266000050402d0501650141003c6a0005b60000504031068165000740400f0502650ac9703c960985b60141003c140682661cc9703c142582660ac1003c140580c60009a0401410c0e501410090140585b6
  | 6, 8, 13 => 0x141003c140285b627005040110501660141003d091a85b601410050160302f61781003c140582960141005043000266270050402d050166014101684e0585b625c14058ed0a89660ac9703c4e2580c601470008140580060149727814058966014105881410c26600005050430982954a05e03c14058296014109400f050266
  | 6, 8, 14 => 0x2b49a0403105016600010050160bc6552b4050400f0502c6000cf0400f050165014101981401c1660141003c14058c867dc05040460501662801003c1405820601497138960302f6bac050400f05016654c05040660501660141005043098206015d7040140582f6014f8050160a4ae60401d050d90581f600005040400582f5
  | 6, 8, 15 => 0x14101681616c296014100740f13800625c14058961582060001003c140589851781003c14058656014700400f05016675c100756e0501660740f0501616c296268970c40e2585b60401d03c149ec16601402050bd0582960402503c140582060400f050260811860141003c4e1001660141045c14098f160401d008140585b6
  | 6, 9, 0 => 0x14109400f138006308b803c140582960000503c140282950141053c0f0585b6014100501607d8c67dc1003c1405820600005040020500a525c162585b088206014140581f0a4ca60401d050d910c1661cc9703c4e0009660400f138140586560005e040140581f50401d03c140595560145a03c1616c2960401d03c1405ac96
  | 6, 9, 1 => 0x10074490501650141003c4005829625c31068162582068982b0400f0501668489a0400f05016601410198140989f60149715414258266000380400f050265bb4050400f0501662701003c140982060141003c1402800625d7403c070289661780f050160a4ae60141003c1405aec60401d03cf9050166000050400f4d0005
  | 6, 9, 2 => 0x2b0400f0502650400f050160a46560740f050160002960141003c1405aa862809703c1a2582660401d00814058006bb8050400f050166014970517a0589660005e03c14058ca501410052110581f60429c03c140582060001d0081405829525c6701c160289660ac970501625856625c14058960782f628005040140582f6
  | 6, 9, 3 => 0xac970c41a058966000100740f0985b525c4602c1405896601410044143641660141003dff050166014dd2c40f0506a601410050430598c60141003c143c555696c100740f050166848053740f36416600010074140582a50009702c000a8965000100743105016525c14068500389660140f050160a6ef60141005016038626
  | 6, 9, 4 => 0x178050400f050266015d7040140581f6014102c00f05016627005040140982f6bc0050400f0501660001003c4e00020500005040400581f50141003d6205016600005040190585b50ac050400f0500a60141015414058006014100501607c0c60ac97044140589667dc05040140582f60000504014058a858980504025050166
  | 6, 9, 5 => 0x2b49703c270589660160d0400f0501660404e0441405820601497310960985b601410050162142a625d8803c0b000966000100501607c655014142f4162642960141003c4e0502660000504025050265014971544e000966014971381f2580c60149703c0b2580c6270056d80f050166014972781a0589662700503c14058296
  | 6, 9, 6 => 0x14c20400f0500a69f8380400f0501660141d050160bc29600005040630501650141003c16000e66000050404010c16501410050000a82660002b0400f1380059f81003c1405820600005040d205016501410bcc0f0501660149703c960318e60141003c1405af260141003c1405af16040fb03c4e0501660141032c0f0585b6
  | 6, 9, 7 => 0x141d094140582961780f0501616c296014b104066050266014106d80f050266000050404e0002f525c14058960bc98601410050d90595c625c0f01c2c2598c60400f0506a0002062e01003c140585b60ac050400f0501660141003d343640060155703cf90501660400f02c14364166015d70401410c1660141003ef40585b6
  | 6, 9, 8 => 0x999490400f0501660140f4d0140582960141003c2616d8e60149703c1a2582660141000934050166014100c4140586a60141003c1a0585b60000525c0f2580350141003c14059ac625c140581f2581e63081d03c14058296afc050400f0585b60149741814058966040140585b0bc2060141003c1463c16675c100740f0506a6
  | 6, 9, 9 => 0x5e0081405829501410364190585b60140f050d9058296000b803c140582950141003c1405aba67dc05040140581f601410094140583b625c0f1383600096601410190140585b62689703cfd0009660ac1003c141a80060141003c14058ef60141003c140986560140f050160a6f5601410050160bcca60140f050160f8296
  | 6, 9, 10 => 0x141003c4e00029625c5505016258576000140582f0a42051780f05016000296014100506a0002f6270050401407c266000050400f05006500010074110501650149732d092590860ac97050960982f6280050401410c166015570400f0501660141009414058ca60009702c110009652e01003c140580060141003c14059546
  | 6, 9, 11 => 0x51c00205016501410050160384d603c4e050160a42060404e02c140582f60401d03c14058c8600025050160a420525c4e000960bc206000050400f05823504002138140582060149703daa0009661780f050160a420675c10074140582f600005040140983b5014976981425826604014058000bc20625c6305016258206
  | 6, 9, 12 => 0x270051901405829601410364190580062b49a03c140582960ac10050160002f601410190140580062b49a040020501660140f0512f0582960141003c1405af76270050401410c26600005190140582951c0100740f05016625c0f01c162580660141d0501607c29625c0f30c162589860141003c1405af664a05e0400f050166
  | 6, 9, 13 => 0x1410290140995560005e0740f05016501410721190501660009c074140582f5668970501625856625c0f02c002585b604002050160a4206000730400f05016525c0f05096098a660ac97138002582f625ce003c145509660141003c1405af86000050404e07c005000050400f02c00525c140581f25898625c0f0500e259ba6
  | 6, 9, 14 => 0x50400f0500a525cfb03c1464896601497050162588c62701d03c4e050166014100501607cca60141003c0c0985b60144e050160bc296014970a8960985b6014970c4960985b601410050160a80c625c0f0509601820625c0f02d092585b617805050160bc296000050400f0018e50141002c110501660000504024050165
  | 6, 9, 15 => 0x140581f0a420500010074140982f5014e703c1616ce660ac1003c14059ce601410050162155c60ac970501f25826603c140582908065601425138140582960401410c1616c206270050400f0500a60141003c14be4166178c203c140582960400205016080656014971382a2580c6178050941405829601410044140598e6
  | 6, 10, 0 => 0x40140582f081e960141003c1409ac9601410050167382f62701d03c1405829625c0f13800258a660141003c1405aef60ac9703c4e7389660400f05016080a6675c10074140581f60141011c1436416627010074020501660401d03d620501660001d03c14058295040140581f0002060ac9703c14258066000052c014058295
  | 6, 10, 1 => 0x1410138140588c6015570407605016601410008140588560141003cf90502660ac97050432582660001003c14098ee500005040550501650141003c1405afa60000504014058ab501497118140289660400f3641616c2060401d03c4e05026601497050960182f60404e02c140581f60141019014058ef625c4e07c00258206
  | 6, 10, 2 => 0x149703c96555086016650400f0501660009c074140581f50ac100740f0501660ac971381f0009660ac9703c0b000966898050400f0985b675c100741410c166b2c050400f0501660400f02c140598e60140f050162142960425003c140582060ac100501607c0060141003c1405afb625c0f000966382062700504014058ab6
  | 6, 10, 3 => 0x14100742505016601497000966382f601410008140598e600074040140582f51cc97050162582f6014103641616c2f60144e0501607c2960140f02c140582960ac109400f05016601410bf00f0501660ac9703c002598e60149702c002582f6014100080b0501660149703c210009660141003cd91a8006178050501607c296
  | 6, 10, 4 => 0x14970581f2580d6014970501f2580660141003c1405af56014100501607dce60141003d34050166014975d06d2585b655c100740f0501661d01003c4e05016601497138112580c625c550501625820625c480501625898600005040c40585b50140f050166382960141003c4e3e40060401d03c14058ef601497044960985b6
  | 6, 10, 5 => 0x1410bf40f0501660423603c0b05016625c0b050160a89661781003c140580061d01003c140582960009703c002581e50005e03c1405829501402050160a4ca6014dd040140582260ac97154140589660005e04002050165014101184e0501660141018c140598e60141019c140598c6000050404e0002a525c140582a258986
  | 6, 10, 6 => 0x16fe0400f0501660149702c1f000966014e70413c0585b60141003c1405a3a6014b10400f051246318050400f050166000100941405820525c0f0680a00096625c0f1380b2580c60140f058c816c29625c11050162581e60401410c16081e961781003c1405820627010050160bc20625c0f02c960985b62705e03c14058296
  | 6, 10, 7 => 0x41b603c140582060163603c1405829625c4e0002a2582060140f050160302960ac1003c4e050166268052c40f0506a60141003e7b0585b601410074140583b601410008140580c6014100506a07c2660ac10120140580067dc050401105016604014058000a8206016ff0400f0501661cc970501607c9660002b040140582f5
  | 6, 10, 8 => 0x400f050160006560400f138120501660ac10050160002a60000f050160a465500010008140586550168703c140582960ac9703c1a02896617805040140582f60ac971204e000966
  | 7, 0, 0 => 0x40140581f0814ad0141003c140580a70149703c162585b639c050400f050161a84a7014970501607c96461e260141003c140594770001003c14058201959b90149703c140589670ac973440f05016259c00014dd0400f0585b6000ad0141005043059a260141003c140585b7000053741003c14275805040d103c143641672800525c0f05096099c0025c0f06816258206
  | 7, 0, 1 => 0x149701c1607c9616dc9a0141003c140586a700005040140582f0a589a25c0f3f4140589670149732c1405896421c000141003c14098f16000050401401c160bd80001410c000f050166000050400f0502616d80525c0f2582616d0870ac0525c140582a259c000149705043028966014970501f25826555c000009703c0b000965014c20400f05016039c00014970506e058966
  | 7, 0, 2 => 0x141003c4e05007059df72b49703c07058967000ad25c0f01c9609980525c11050162585b70149703d260589616dc0525c0f05301058967178050400f050160a5cad25c140581f25820701497198162582616dc0025c0b044140589660149718c0f05016259c0525cfd0501607c96701497138430589616dc000ac9703c1a0589667dc0525c0f05096099c00270100740f050166
  | 7, 0, 3 => 0x149703daa05016259c0525c0f0501625b027000050400f05016215a260141003c140580070000525c1431016259800000052c40f0506a5000050940f050160a58008980503c140582960000525c1a058960bd8ad25c0f0501a058967014970504305896461c050400f13814058297014971981425826089c0525c4e0581f0009670149703c0b05800259c000141009414058296
  | 7, 0, 4 => 0x149703c4e06816259c9a25c0f0501a0389670149701c430589616dc9a014970681607c9678980525c0f13800259c0000005040020502650141003c140586a099c0525c0f058002598e70000525c0f34c1625980525c0f051ea05896725c4e050162582f081c0525c14058002585670149703d6205896639c0525c0f6bc14058967000002681003c1403940525c1410c96099557
  | 7, 0, 5 => 0x149703c140580a259cad26897050162582f70000525c660589616d80525c070581f000967000055b41003c1405980525e5d198140589670149703c141b896099cad25c1410c16258207000050400f050000998ad0149719c14258267014973f41410c16259c0001497050162585c6000050400f5881409980525c0f0589616d8c7000000140f050260a54ad24c9703c14058967
  | 7, 0, 6 => 0x14dd0401d03c14059c9703c0b050162585b7014dd0400f0501631dc9703c142582616c207014970441405800259c0525c0f49816000967002640141003c1405989703c14058960305770149703c14058969b1df70149703c4e000967000050404e0501607d8000141003c140982060149727814058962b1c0525c5a050162585b7014971384305800259c050400f05007058297
  | 7, 0, 7 => 0x270050400f050161a9c000401d03c143641660149703c162580c16dc0525c0710c1600096701497169b00589616dcad014dd0400f0501672680525c1a14016259c050417403c149ec16700010074d103c1405980525c5a050162590c7268975d00f0500e259c000141003c140598e6014971381105096099c0525c11050162582072680525c1a10c16259c0525c0f0501625b037
  | 7, 0, 8 => 0x50400f0512605980525c67050162585b725c0f0501600096261c0525c0f0509609a42700005040660501609989a01497050162584d72680525c140582a259c000149703d0925908600005040140581f0a58052c4740400f050167000050401401c1607d8000149705096098226014971995205016259c050400f05016038267014978d80f0589616dc052c41003c140585b7
  | 7, 0, 9 => 0x1781003c140594050400f050d905885725c0f02c1405800259c0025c0f0501a038966014dd0417403c14059c0525c5a05109058967014971681405896081c0525c142582616c2f725c0f0500025826081c0525e5703c162585b7002090141003c1405989703d6205096098207014c20400f05016815c0525c6603c960985b72680525c0f2582616dc0525c5a05016000967
  | 7, 0, 10 => 0x2b49703c1401c0a259c0525c14058960984d701497050160a896099c000141003c140598c60149703c1405896555e6425c0f05016258207000052c4100081405980525c0f0509609ab07000053081003c1409989703c4e02c14258267000050401401c43059897138140581f2582070000525c161b49616d8000140f050160a4ca625c0f1381405896299e09270050400f050167
  | 7, 0, 11 => 0x149719c1405800259e64014103440f0501670009a25c14038960bd8ad268970501607c96725c0f050162598e081c2b25c0f05000258267000dd0e01003c1405982b25c0f05016258987002120141003c140598000000504066050165014971681405896421c0525ca403c14058967014b10400f05016001c003741003c140582060149703c4e05192259c00014b103c14058296
  | 7, 0, 12 => 0x8540525c0f05096099c9719814058960982072689703c4e0500e259c05040d103c140586a70002b25c0f01c1625980525c14000960982f70000525c1a140162598ad01497198140589670149758814258260bdc0525c0f05096098e27b900525c0f05016259c00000050405a0585b50000525c1a10c162598000140f2bc140582962800525c0f0589616dc052c41003c14058207
  | 7, 0, 13 => 0x575c1003c1405980525c0f3681a0589670149703c1405b04259c00000050400f100165000050423603c1405980525c0f0589627c5b70141003dc8050161a9c0525c0b050162582f7000050400f0501603180525c0f052b6258267014979740f05096099c0525c14258260bc2072b40525c5a0589616de26268050400f0501670141003c14364161a9c9703c1449816258207
  | 7, 0, 14 => 0x141003c4e3e414059ca00141003c140582670141003c140585b399c00014101980f050266000000400f0501619540525c14058966382f77dc9a0141003c14059c0525c5503c140589670009a0141003c140998000149703c4e2580c600005a1c1003c1405980525d741981405896701497138160002a259c9301497168162585b70000537410050160bd8000149732c14058966
  | 7, 0, 15 => 0x14103440f05016039cad25c0f050960989f7014971981403896099c059f8c20400f0501672680525c1105016259c0025c6605016258206014970501f2582616dc9a014970c41a058967014dd0400f13814059c0525d74168162585b7014971981405896aa9c000149703c14258e2625c0f0501625820631cad0149703c14550967014973f4db05016259c000141003c1616d0c6
  | 7, 1, 0 => 0x848050400f050d9059c0525c0f138144249670ac9703c140580e259dbb0149703c162585b7015572c41003c14059c0525e93050162582272b4050416403c14059c00014e70400f0585b60141003c1436416039c050400f050160989f700097168162585b081805308b10400f0501670149701c160002a259cad0149719c162585b725c0f05096098207a5c0525d5203c14258267
  | 7, 1, 1 => 0x525c140589615989c898050400f050167014970501f00096099c0525d620501f258267000050400f05016815800014100940f05016601497050162582f631c978d80f05016258207b4c0525c0f05016259c9703c140589603020701497050432582616dc050400f050d98441670009a25c140381f2598053741003c14058297000a00141003c140598053741003c1401c167
  | 7, 1, 2 => 0x14975041405896099c00014974e0162585b60149703c4e001ce259c000149703cfd00096624c9703c160389616dc0525c0b0501607c967001f70141003c14059800014970589616c226014970501f25826081c0525cd103c960985b7014108d8d103c14059c050401d03c140585b725c6603c1425826081c9a25c0f05096098207000050400f0585b4218050400f05016001ce7
  | 7, 1, 3 => 0x14971684e0589616dc0525c0f0500e2580c7014975881410c96099c05308b80400f050167014979400f05096099c0525c140581f2598e7014973b05a0589616dc0525c5a050162582670000525c31068162598ad0141003c140585b700005374100501607d80525c0f0501a258267014971984e05016259c00270050400f0502660ac9703c1405896031c002689705043038966
  | 7, 1, 4 => 0x2680525c14258260bdc002b405040670501660149703c1405896c15ca025c0f05016258207bac0525c0f05016259c000141007402050166268050400f050162b1d530149719814058967014970504325826081c0525c4e044160009670149703c140289616dc000009703c070289652680525c6705016259c0525c14058960302f70149703c162585b2b1c0525c1410c00258267
  | 7, 1, 5 => 0x525c5a05016259800000050400f1380050009703c14058962618002b40504002050166014b10400f05016099c9703c1425826081187014970589616d0c0bdc00014dd0401410c1660149703c1405896c19c050401d03c140580072b49a25c3105016259cad0149703c140b0967014971981401c16259c050417403c140585b7000050740f050160a59f70149711814058967
  | 7, 1, 6 => 0x50404e044140599f725c0f050162582070149703c0e0009616dc9a25c0f050162598c70141003c14058292b9c000400f0501616c2060149719c1405896099e260149719814258267014109400f05016001c0525eca03c140589672b4050400f05016001cad25d7403c0705896725cfb5d00f05016259c9703c162585b42020701497168140586d259c002b40503c14058296
  | 7, 1, 7 => 0x1410050160894a001497050162582f7000055d00f050160a5800014103440f05026625c0f1380b05800259c000167e0400f0501668982b25c0f05016259c0525c0f4240e2585b701497198142582627de150149703c162585b70149703c1402800259c0525e5003c4e0009672b40525c0f13800259c00014dd0400f364166014970501607c96631e260141003c14364167
  | 7, 1, 8 => 0x14970589616d080bdc000000f050160a4205014101680f0501616dc0525d7403c4e000967000050400f0506a0018000001000814058205014105d00f05016081c9c014b10400f0501670002b25c0f05096099800268050400f0585b60149703cda05000259c0525d094fc162585b7000050400f050d9099a15268050400f05016725e9c03c1405896081c050417403c14058007
  | 7, 1, 9 => 0x2870401d03c1405980525c0f588140589670ac0525c0f0500a259c0525c5505016000967014970501607c96031df701497050162582f70149703c079ec16259c00014104b80f050166001d70401d03c1405980525c140589627c2f7014971680f05096099c00014100501616c2f60001003c140580008180525c1410c162598c72b49719c1405896081c000141003caf050166
  | 7, 1, 10 => 0x2680525c0f05896035c000ac1003c1405800625c4e0441405896081c0525c1607c9616d0c70009a25c310500e25980525c0f13814258267270050400f05016491c9a014970501f258267014970501625822159c0525c0f050162596170141003c4e0501616dc05308100740f050167000050400f050164918000400f1380b05016601497198141b896099c0025c0f13800258206
  | 7, 1, 11 => 0x25cd103c0b05016259c0025c140589608820600000014140582f0a540525c140002a258267000050400f0500e0018000ac9703c4e00096625cd103c1425826081c0525c0f5881425955725c0f050070580a259c0525c0f0501625af270149703c1405896bc5c973ec0f138140589672b40525c0f0289616dc050400f050160386a70149732c0f0589616dcad014c20400f050167
  | 7, 1, 12 => 0x5040140582f081800014dd0405905016600005040021381405989a01497050432582670167e040d103c14059c9a25c0f0589616c2070ac0525c0f05016259c001780503c140582960141003c140585b0a5c0525c0f9dc14058967000050414f03c140599530149703c142582670149703ef40589616dc0001410050160002f60000525c63050162598000009c0740f050165
  | 7, 1, 13 => 0x2b40525c0f0589616dc003081003c140582060149703c960985b639c050400f138140582076e40525c0f05096099c0525c0f068162585b7014b10400f050d9059ca0014970501607c967002260401d03c14059897050162585b0bc207014105d28003c14059c050400f138140580070149710c162585b431c000140f138140582960000001425050160a540001497138002582f6
  | 7, 1, 14 => 0x1003c14058207a580525c0f050165509670000525c0f414162598050400f050160002970149703c1405896ae9df7014970501607c9670141003c1401c16001c0525c140581f2589f70000503c1401c160a58ad268050400f0501670000504002050160a5800014100501607c5b600005040020500705989703e6705016258207000000401d03c140994000141003c14058e66
  | 7, 1, 15 => 0x149703ec50589616dcad0141003c14058267000050401410c1616d80525c0f0589616eaa7000ad0141003c1402989a014105d00f0501670149703f0705016259c9705016000960bc2070141003c1405829081c0525c4e050162582270149703c4e01c00259c9a0149703c140289678980525c0f34c16259c000149703c142580662680525c162585b0bdca00149705043058967
  | 7, 2, 0 => 0xac9705016000960bdc0525ce003c162585b70000525c662582616d8002681003c140582060ac9703c1403800259c0525c0f05016bdc9670009703c1a0580e259800014100501607c00600000014140581f0a540525c0f038960985b7014972901405896099e64898050400f05016701497050430589627dc0525c140580e2584d701497050160382a259c971380b050162582f7
  | 7, 2, 1 => 0x1d01003c140594000141003c140681660007325c0f0501625980525c14038002582f725c140581f2585b081c0525c0f0501625af87014105d00f05016099c0555c1003c4e0501672b40525c4105016259c000141003cd90585b60000525c4e07c002598000149703c0b000966000050400f0501631d800014100501607c20600005040d103c1616d8053081003c4e050167
  | 7, 2, 2 => 0x525d3f0589616d8e4014970501625822700005040143641905980525c11050162598e70000525c0f0500a2598053081003c14058297270ad0141003c14059c0525c0f2580c0985b7000b10401d03c1405980525c140582a2580c7000050425003c140598000149703c002598e69900525c0f49816259c0525c0b044140589670149703cda05096099c0525ca405096099557
  | 7, 2, 3 => 0x24c9703c1405896431c9703c1405896080a67000050400f05016aa989a0141003c4e0501672b40525c4605016259c0525c0f0527b258267270050417403c14059c970501607c0025820701497050162582238dc0001410aa40f0501660ac9703c14059ce259c9a25c0f0500e2585b72680525c1607c9616dc97050430589616c2070009a01410050160bd8ad25c0f0500a258207
  | 7, 2, 4 => 0x14971381405896231c0525c0f050161b49672680525c430589616dc9703c14068162582070000525c55050162598002701003c14058206014972780f05016259dc6268050400f0501672b42b25c0f0500a259c000141003c1403826625c4e02c140581f259c97050162582f081e970149703c1425826b25c973440f0589616c2070149705016738960bdc0525c0f0502c058967
  | 7, 2, 5 => 0x2b40525c6605096099c000002b0400f0501658980525c0f2582616dc0025c0f02c14000966b2c0525c0f05016259c9a0141003c14058297014100740f050d9059c9a25c0f0500e0009672800525c0f2582616dc0525c110501603896701410074d103c14059cad014970500a2582f725c0f02c1405896639c979400f050162582070ac970501607c00259c0525c0f0501625afb7
  | 7, 2, 6 => 0x14970501a058960bdc0525c0f588070589670009c01410050160bd80525cd103c140289672b49703c1401c96099c2b25e5003c140589672b42b25c0f05016259c0525c0f2582627c5b70000525c140a8960999f7014970c414058967000050405a03c14059800014970c414258266014b10400f050161a9c2b25c0f0501a05896726897050162582f081d320149703c14058967
  | 7, 2, 7 => 0x14970501607dce259cad24c9703c162585b70000504014058000a9800040d103c140582060149703d6205000259c0025c0f01c162598c6270050400f13814059e150149703cd30589670000525cc40589616d80000005040250501650149703c4e05896421c9703c1405896aa8207014975d06605096099c0525c0fc20162585b70005e0141003c140598050400f05007058267
  | 7, 2, 8 => 0x14f30400f05016099c971680f05016258207270050400f050160a5c00280050400f050266014971184e05016259c0525c63050162598e72b49a25c0f0500a259c0525c67050162598c700005041b603c14059800268050401410c1660000525c4e0002a259805040d13800f0501670149703c0705896421db10149703c1405896725c140581f258207a5c000400f050d9058206
  | 7, 2, 9 => 0x14103440f13814059c0525c140681607c967000ad0401d03c1405980027005040140581f601497168160009616dc000ac97050162582f60000504014364160bd8000141003c140586560149703c1442496421c970504305896081e97014979880f05016259c0525c0f050002590870149703cda0589616dc978d80f02c14058967014970500e258260bdc00898050400f050266
  | 7, 2, 10 => 0x96c053081003c14059c0525c0f368160009670ac9703c4e05016259c9a0149703c16258d670149703e7b0589616dc0525c5a424162585b701497168162585b081c0000005040140583b501497050161b49616dc2b25c48050160009670141003c4e050d9059df701497044140589670000525c1105096099800014f30400f05016625c14058000a896081c000140f050160a4ae6
  | 7, 2, 11 => 0x14970501a14016259c050400f050d9058297014103440f050160a5c0525c5a0589616d0878989703c1425826081c9a0149703c1451c9670ac97050160002a259c0525c1406843058967014103440f05007059c0525c66050072582670149703c1405896c25c000141003c160385b62809703c1425826081c0525c0f058965545b78980525c5a05016259d530149719814258267
  | 7, 2, 12 => 0x1cc9703c1405896639c0525d7403cd30589670000525c310589616d8000141003c1410016601497588b505016259c000149713811000966898052c41003c14059df725c0f02c140589670009703c0b050960998ad25c0f05016259187000050400f3681405980525cd103c1a058967268053741003c14059c9a25c0f0500e2582670009703c14058962998ad01497050162585c7
  | 7, 2, 13 => 0x503c140585b0a58000141003c149ec16600005040020501616d80000010074140582f525c0f0589616c20631c0525c0f0501625a6870002b25c140581f2598051c01003c140580072b4050400f050161a9c0001410050d90581f69900525c0f0500a259c000149732c162585b6014979880f06816259ca001497050960982f70149703c4e05096031c050400f05016099557
  | 7, 2, 14 => 0x149703c4e0009616dc0001410050d910c1660141003c144241616dc050400f0501616c207000100740f138140598000141003c140595560009703c4e02c00259805042a903c140586a725c0f05016258209b1c0525c0f05000258267000050400f05016b258050400f050bd0582970149703c1405896261c0525c0f5881425826701497050167382a259c050400f050160005b7
  | 7, 2, 15 => 0xac0525c0f05096099c000401d03c140582960000503c14058000a580525c0f0500a2598c700005040020501600180525c160389616c2f70149703c1405896639c000000500814058295014979d40f05096099c9a01497198140589670149703c4e4249616dc971380b04414058967000050400f3e41405980525e7103c140589670149703c1442496099c000001003c14058ee5
  | 7, 3, 0 => 0x141003c4e02c14059c0525c5a058960985b70149703c4e00096081cad01497050162584d70149736814058960bdc9703c149ec162582072800525c1407c96099e5b270050400f050167014970c41406816259c050400f05016000207000ad0400f05007059800000050400f0985b50000503c140582908180096c050400f050166014974e0140589616dc000141000814058206
  | 7, 3, 1 => 0x525c5a0589616d805374103440f0501670149703c14258267a5c0525c14058960882070ac0525c0f13800259c000141003c4e0500060009a25c0f0680e2598a00149705043258267014970501600096089c0525c0f050162598c70141003c4e05016639c2b0141003c14058007000000401d0501607d4053081003c140585b7000ad25c0f0681625989703c1405896554207
  | 7, 3, 2 => 0x50401d03c140998053081003c140582070149703c1651c9616dc0525cb50501625826725c0f05016038962b1c0525c0f050162580c7014971541405896031c0525c160381f2585b7014c20400f05016001c00014c203c140582960009703c960985b08180525c14058965542f70002b25c48050162598000141003c14058ae600097050160a89608180025c3105016258206
  | 7, 3, 3 => 0x50400f0501632180525c31138140589677dc0525c0f0500a259c050400f050160985b72b49705007058960bdc00014972582616c2f60005e0400f050160a589703c4e050002582070149710c160389616dc000149727814058966014971681405896135e260149703c14028967014dd0400f05016275c9703c14058002585770002b25c140582a259800014b10400f0585b6
  | 7, 3, 4 => 0x149713814000960bdc000001003c0b050165000000400f0502608140525e7503c162585b70149703d05058962b1c0525c0f05096099187000052c40f050161a980525c0f058002590c70ac9703c4e05000259c00014700400f0501662800525c0f05016259c008981003c140582060149703c4e2582616dc050423603c4e05016701497138140582a259c0525cd119814058967
  | 7, 3, 5 => 0x149703c1405896035c0000005040140982f5898050400f13814059e1525e5703c14058967014970504305896555c9703c4e050162581e701497a700f05016259ca025c0f05016258ac70149703c162590c421c93014971681405896700097044140589608189c0141003c140585b77dc0525c0f05016259c730149703c14058967014970500705896135c0525c140581f259557
  | 7, 3, 6 => 0x2b0141003c1405980525c0f0501625aa772b4970500710c16259e26014106d80f050167014100940f050160a5e260141003c140582977dc050400f13814059c000141003c4e050266270050400f05016001c002700503c14058296014970501625826089c0027005040020501660149703c1405896a85cad25c1401c1607c9670000525c1f2582616d8000141003d62050166
  | 7, 3, 7 => 0x270050400f050163bdc00000050401407c2650000504002050d905989703c4e05096098207000050400f050163bda09014dd0400f050167014978d80f05192259c000149703c1a25826625c0f5881405896081c0025c0b050162582f600097050960982f08182b25c0f0500a0009670ac9703c140589616dc9325c0f05016038967000050400f050260a5805998b10400f050167
  | 7, 3, 8 => 0x25c0f050163b400259c0525d62050162582f724c9703c162585b431c0525c0f05016258e270ac9703c1405896081c000141003c14059e960149703c1a05896035c050400f050d9058207014971681401c16259eb30149703c140589672b49a25c0f05096099c053741003c140580e70000555c1003c1405989c014c20400f0501670141003c1436416001c000140f050d9058296
  | 7, 3, 9 => 0xc22e01003c14059800000050400f0500a50000525c140589623180525c63138140589670149703c0025826555c0525c0f588960995570ac0525c14058960bdc0025c0b0501607c96625c0f0501625820ae9c0025c1407c96098206000100740f0501616d8050400f050160a4ca70149703c14ad816259c0525c4e050960982f7014979740f05016259c00000050401410c265
  | 7, 3, 10 => 0x141003c1405800215c0525c144241607c96701497050162582f7a5c0525c0f02c142582670149703c1405896299c05040d103c1405a89701497588140581f259cad014105d00f050167014c20400f05016981c000401d03c14058006000000740f050160a540525c0f05096031087000000401d0081405940025c1410c96098206898050400f05016b25c053081003c14364167
  | 7, 3, 11 => 0x14100740f050160a5c00000b80400f0501652689703c14038962b1c000141003d340501660149703c4e00096639c7325c0f13814058967000c20401d03c1405980525d3803c162585b7014100740f13814059c0525c0f1380b000967000050401d050160bd80525c4e050432582670ac0525c140581f259e642b49703c0705896796e260141003c14059c050400f050161a85b7
  | 7, 3, 12 => 0x1003c14058290818002809703c142589f625c0f05016259187a5c002700504064050166000ad2681003c1405980001410074140581f625e363ec0f05016259c0525c48050160009670001003c4e050160818000141003c1405a606b2c2b25c0f05016259c0000010050160bc2050002b25c0f05016259805374b10400f050167000001780f050160a549a25c3105016038967
  | 7, 3, 13 => 0x525e3603c4e0009670149703c960985b081c2b01497120140589670149703c4e00096031c0001410138140582f601497050160a896081c0525c0f000960985b70149703d622582616dc050400f050160000c7
  | 8, 0, 0 => 0x149703c140589616d0c80009a014970c4140589670149703c1405896099558990ad0149703c14058968000000141003c140586a60000525c0f368140589670000525c5a050162585b70000525c0f05016028967014973440f050070589680000525c0f0580e2585b7014973440f138140589680000525c0f050960989f70000525c1410c1625826700000000100740f050165002260149703c14258267000a00149703c14258267
  | 8, 0, 1 => 0x149703c4e050162598e80ac0525c0f050160009680149703c4e02c140589680149703c1405800258208000ad25c0f05007058967000000149703c960985b60000001497050162584d6856260149703c140589682b40525c0f050162598c80149703c14424162585b80149703c140589616c208000000141003c140580e60000525c0f050162595570000525c0f0501625ac970149703c14058002585b80000525c0f0527b058967
  | 8, 0, 2 => 0x22625c0f050162582070000525d7403c142582672680525c0f05016000968014978d80f138140589680149703c14058960985b87dcad0149703c14058968000ad0149703c1425826700000000050400f0502650149703c4e050160389682680525c0f050162585b8898ad0149703c14058968014975d25703c140589680000525c140580e2582f700000898050400f050166014978d97403c140589680000525c0f13814000967
  | 8, 0, 3 => 0x2b0149703c14058967014973440f050162585b80000525e7503c140589677dc0525c0f138140589680000525c0f13814258267014973440f050166489680000525c0f588140589670000001497050960982f68980525c0f138140589680000525c1410c1603896700000014b10400f0501660000525c0f0501651c9670000525c140580e07c9670000025c0f02c140589660000025c0f05096098206000000149716814058966
  | 8, 0, 4 => 0x149703c140289660000525c5a03c162585b7000002b4050400f0501660000525c6603c1405896700000014100740f0501660000525c0f0501625a897000000149705043258266014971980f050162582680000525c0f05016259e972680525c0f050162582680000525d7403c162585b7014973440f050162582088540525d7403c14058968014973440f0501600096800000014970501f258266000ad0149703c162585b7
  | 8, 0, 5 => 0x149703c140580e2585b8000ad01497050162582f7000000141003c4e0501660000525c0f01c16000967014973440f050162582680000000005040140582f5000975d00f050162582070009a0149703c1a058967000ad25c0f050162582070000525c0f01c162585b7014973440f0501625a8980000525c0f05096099557000000001003c140582052b40525d7403c1405896800000014105d00f0501668980525c0f0501625ac98
  | 8, 0, 6 => 0x25c140581f2582062b40525c0f050160289688980525c0f0501651c968000ad01497050430589678980525c0f050162585b80000525c4e050162582f70149703c14058002580c8000ad014970501607c967000ad2689703c14058967014975d00f050070589680000000005040140581f50009703c4e050162582070149703c140580e0009680000025c14058960bc206000000141003c140582962b40525c0f13814058968
  | 8, 0, 7 => 0xa00149703c140589672800525c0f050162582680000525e3603c140589670000525c0f050162580c70000001497168162585b60000525c0f050162598c70149703c140580e2582680000525c0f050162598e7002640149703c140589670000525c4e0501607c9670000525c0f050960982070000525c0f050002582670000525c0f58814258267000002689703c140389668980525c0f050160009680000525c0f050960985b7
  | 8, 0, 8 => 0x149703c4e050162585b800000014c20400f0501660009703c4e02c140589670000525c140589616c2f70009703c14058002582070000525c4e044140589670009703c140589616c207014979400f05016000968000000149703c4e000966000000141003c14058206000000141003c14058006000000000503c14058295000000000504002050165001f70149703c14058967000000141003c140585b60149703c1405800738968
  | 8, 0, 9 => 0x525c14058000a8967000000ac9703c140589660000525e5003c1405896700000270050400f0501660000525c140581f2582070000525c140581f0009670000525c1410c162585b72680525d7403c140589680009703c1405896081e972b49a0149703c140589680149703c4e050162582080149703c4e050160009680000525c14058960bc2070000525c14058002582f70002b25c0f05016000967
  | 9, 0, 0 => 0x525c0f138140589670000525c14058960bd80025c0f05016258206000000141003c140594000149703c142582668980525c0f05016259c0525c0f05016038967014973440f05016259c9a0149703c140589670149703c1405896081c0525c0f050160009670149703c140589616dc00014970501607c966
  | 10, 0, 0 => 0x149703c14058966
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 34
  | 4 => 44
  | 5 => 54
  | 6 => 64
  | 7 => 74
  | 8 => 84
  | 9 => 74
  | 10 => 64
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc3c3e00000000003c0f0f07ff9e77bb77fffffffe0000000003c0f0f07ff9e77bb7700000001fe79de8dd3c000f007f8077b8000fc3c3e000062102203f0f0f80061884488
  | 0, 1 => 0xf003fc01fe07ffe0003f0f0f80000000000f03c3c1ffe79deeddfc0f0f07ff9e77bb770fc3c3e000000000003f0f0f80061884488f03c3c1ffff9defddfc0f0f07ff9e77bb77
  | 0, 2 => 0xf03ffcbffe1fffe2fc3f0f0f807e78be4bcf03ffcbe1e1e2fe2fc3f0f0f87879fc47c80fc003401f980e90d03f000d000000000000003c001fe07ff8003fff0fd7fffe77bf77
  | 0, 3 => 0x3c0001e062f8003c0f0f07fffffffffffffc3f5e0000000003c0fff2ff819fc5bcbf003fc01fe07ffe0003f0f0f8006188448800000001e001d000003f0f0d00000000000
  | 0, 4 => 0xfc3c3e01e180ee0dfc0f0f07f818741b43f003fca1fe07ffe223c0f0f07ff8677b837f03c3c1e1e180ee0dc3f000f800660004bcfffffffe018621722c00000007fffffffff
  | 0, 5 => 0xffc03fe01f8001ffffff0fd78001884088f003fc01fe07ffe2203f0f0f807e78bfcbffffffffe0186211220000f00000018840000003c0a000062102203f0f0f80061884488
  | 0, 6 => 0xf03ffc1ffe7fffeddc3f0f0f80061884488f003fc01fe7fffedd03f0f0f80060000400f003fc01fe07ffe0003f0f0f80001884088f003fc001e062f80003f0f0f87818741b43
  | 0, 7 => 0xfc3c3e001862112203f0f0f80001884088f0003c01e001d00000000000000000000000ffc035e01f8001ddc3f0f0f800000000000fc3c3e00000000003fffffff8000000000
  | 0, 8 => 0x3c001fe07ff8003c00ff007f81ffe000f03c3c1ffe61deed0c000f02807818be0880003c001e007f10003c00ff007f81fff800f003fc01fe1fffe0dc3f0f0f87879fc47c8
  | 0, 9 => 0xfc3c3e1e061d00d003f0f0f87fffffe7fc0fc003e001e0001f203f0f0f80000000000f03ffcbffe67ffef2fc0fff2ff819fc5bcbf003fc01fe07ffe003c00ff000001884000
  | 0, 10 => 0xf03c3c1e00000000003f000f80060000488f03ffc1ffe7fffeddfc0fff2fff87fff8bff003fc0000062160003f000d0787874074000000001e001d00000000f0000001884000
  | 0, 11 => 0xfc3c3e00000000003fffffff80018840880fc3c3e001e6211f203ff00ff80780007c8f03c3c1e1e180ee0dfc0fff07ff87fff837f003fc01fe07ffe0003f0f0f80000000000
  | 0, 12 => 0xf003fc01e007f10003c0fff07ff99fffb4300000001fff9defddfc00ff007f8077b800f03ffc1ffe07ffe00c0000000078003a000fffffffffffffffffc3f000d00060000400
  | 0, 13 => 0x3c0000006210000000f0007819fc43400003c0001e1e2f80d3c0fff2ffffffffffffffffffe00000000003f000d007e603a434000000001e000e80003f0f0f87879fc47c8
  | 0, 14 => 0x3c001fe7fff8dd3c00ff007f81fff800f03ffc1e0006210003fffffff8000000000fffffffe000000600fc0fff07ff9ffffb770003c0000006210003fffffffffffffffff
  | 0, 15 => 0xfc003e00180001223c0fff0780000000000003c001fe7fffeddc3f0f0f800618844880fc3c3e00006210223c0f0f07ff9e77bb770fc3c3e00186211223c00ff007f8077b800
  | 1, 0 => 0xfc0034001800010003f0f0f800000000000fc003400180001003fffffff8061884488fffffffe018621722fc0f0f07fffffffffffffffffffff9defddfc0fff078001885803
  | 1, 1 => 0xfc3c3e01f9e2f92f3c0f0f078000000000fffffffe018621722c3f000f8007e0007fcf003fc01fe07ffe00000000007f8077a0000fc3c3e001862112203f0f0f80060000400
  | 1, 2 => 0xfffc0805fff842444b2ac0dd6e654672e65fffc3f5e000000000000000007ffffffffffffffffe1e180ee0dc3ff00ff807e0007fff003fca1fe07ffe003c0f0f07f818741b43
  | 1, 3 => 0xf03c3c1e0000000003c00ff007f99fffb430fc3c3e01f9e2f92f3ffffffffffe77bf77fffffffe0186211223fffffff87e78be4bc0003c0001e062f800000000007f9e77bb77
  | 1, 4 => 0xf003fc01fe67ffef2c00000007fffffe7fcfffffffe0006210223c00ff007f99fffb400fc3c3e00186211223c0f0f07ff9877bb43f03ffcbffe67ffef2fffffffff818741b43
  | 1, 5 => 0xfc3c3e1e1e7f11f20000f0280001884088ffffffffe1e7f11f2000000007818741b430ffc03fe01f8001ddfc00ff287f81fff888000000000000000000000f02807818be088
  | 1, 6 => 0xf03c3c1ffe79deeddffff0fd78060000400f003fc01e007f160003f0f0f807e78be4bc0003c0a01e062f82203ff00ff807e0007ffffffffffffffffffffc00ff287f81fff888
  | 1, 7 => 0x3c001e007f1000000000007ffe77bf770fc3c3e01f9e2f92f3c00ff007f81fff888f003fc01fe07ffe003c0fff07f801fc40000003c0a1fffffffffffffffd78000000000
  | 1, 8 => 0x3ffffffffffffffffffffffffe0006210223c0fff0787878bf8370fc3c3e1fffffffffffffffd7ffffffff77f003fca1fe1fffe2fc000f0280001884088
  | 1, 9 => 0xfffffffe0186211223c0f0f07f818741b43fffffffffff9defddffffffd7ffffffff77f003fc01fe1fffe0d0000f02800000000000fc0034001e0001d03c0fff2f87878bf8bf
  | 1, 10 => 0xfffffffe0000000003c0f0f07878603a034fffffffe0180001000000f0287f81ffe0880fc3c3e1e187f11223c00ff007f81fff800ffc3ffe1ffe7ffff20000f0287801fc4088
  | 1, 11 => 0xfffc3ffffff9defffffff0fff87e603bcbfffffffffffffffffffc00ff007f87fff8370003c001e007f100003f0f0f807e78be4bc0fc00341e1e1d01d003f0f0f87879fc47c8
  | 1, 12 => 0xfffc3f5ffff9defddfc0f0f07878603b837fffffffe1f9e2f92f3fffffff80660004bc0fc003e00000000003c0f0f07f8187403400fc3c3e01f9e2f92f3ff0fff80000000000
  | 1, 13 => 0x6210220000f0287fffffffff0fc3c3e1fffffffffffffffffffe7fffcbff03ffc1ffe67ffed003f0f0f807e78be4bc0003c0001e1e2f80d0000f0007801fc4000
  | 1, 14 => 0xf003fc001e000e80003ff00ff80780007cb00000001fffffffffffffffd78001884000fffc3f5ffff9defddffff0fd78000000000f03c3c1fe061d06d0c3f0f0f80061884488
  | 1, 15 => 0xf03c3c1e1e780eeddfff0fff87fe1fffc880fc3c3e1e1e7f11f203f0f0f87879fc47c8ffc3ffe000000000003f000d0007e0007740fc00341fff9de9dd3c00ff287f81fff888
  | 2, 0 => 0xf003fc01e007f10003c00ff007f9ffffb770fc3c3e1e1e7f17f2c3f0f0f87801fc40880003c0a1e007f10220000f0287801fc4088f03ffc1ffe1fffe0dfc00ff287f99fffbc8
  | 2, 1 => 0xfffffffe0000000003c00ff007f81fff800f03ffcbe1e1e2fe2ffc0f0f0780000000000fc3c3e1ffffffffffc0f0f07878603b837fffffffe1f9e2ff2fc0000000078603a034
  | 2, 2 => 0xf03ffc1ffe67ffed0c000f0007f87fff837f03ffc1ffe67ffef2c3f0f0f87fffffe7fc0fc003e001e0001f23c0fff07f819fc43400fc3c3e1e1e7f17f2ffffffff8000000088
  | 2, 3 => 0x3c0a1fffffffffc000f0007f81ffe000fffc3f5e0000000003c0f0f07878603b837f0003c01fe01dee003c0f0f07878603b8370003c001fe07ff800000000007879fc47c8
  | 2, 4 => 0xf003fca000000000003f0f0f87801fc4000000000001e180e80d03f0f0f807e603a4340fc3c3e01ffe2f9ffc00000007ffffffffff03ffcbffe7fffeffc000f0007801fc4000
  | 2, 5 => 0xfc3c3e00006210223ff00fd07ff877bf400fffc3fe1ffe2f9ffc3f000d00066000434fffffffe00062102203ff00ff807e0007ff0ffc035e01f8001ddffffffffff81fff888
  | 2, 6 => 0x3c0001e1e2f80d3c00ff007801fc5800f03c3c1ffe19dee0dc3f0f0f87fffffe7fcfffc3f5e1ff80efddffffffff87e18be48800000001fffffffffc000f0000001884000
  | 2, 7 => 0xf003fc001e062fe003fffffff80000000000ffc03fe0180001223c000f007f8077b800f003fca1fe07ffe003c000f007f8077b800f0003c01fe19dee0d3c0fff07ff81fff800
  | 2, 8 => 0xfc3c3e01e062f8003c00ff007801fc4000f0003c01fe01dee003c00ff007f8077b800f03ffc1ffe67ffed0fc0f0f07f818741b43f03ffc1fe067f16d0fc0f0f07f818741b43
  | 2, 9 => 0xfffc3f5e1f980e90d3ff0fff87861fc44880003c0001e062fe000000f02807878be0bcfffc3ffffff9deffffc0fff07ff81fff800fffffffe000000000000000007fffffe7fc
  | 2, 10 => 0xffffffffffffffffffffffffff879fc47c800000001e061d00d003f0f0f807e18be488fffffffffe67ffed0fc0fff0780000000000fc3c3e01f9e2f92fc3f0f0f807e18be488
  | 2, 11 => 0xf0003c001e000ee0003ff00ff80660004bc0fc003e00180001220000000000000000000fc3c3e0019e2112f3c0f0f07878603b837fffffffe0000000000000f0280001884088
  | 2, 12 => 0xf003fc001e062f8003fff0fd7fffe77bf77fffffffffff9defddffff0fd7f878740740000000000000000003ffffffff879fc5fcbf03c3c1e1e000ee00000000287fffffffff
  | 2, 13 => 0x3c0a01e062f8223c00ff0007818be000fffffffffff9defddfc0f0f07ff9e77bb77fffffffe0000000003fffffff80000000000003c001e007f102200000000078603a034
  | 2, 14 => 0xffffff5e0186211003c0fff07ff81fff8030fc3c3e01ffe2f9ff3ff0fff87fe7fffcbcf03ffc1ffe67ffed0ffffffd78000000000f003fc000006210003fff0fd7ffffffffff
  | 2, 15 => 0xfffffffe000000600c000f00007818be0000003c0001e062f8003c00ff007800740000fffffffe0186211220000f0007819fc5b43fffc3ffe0000000000000f0280001884088
  | 3, 0 => 0x3c0a1ffffff9ff3fff0fd780000018030fc0034001800010003ff00d7807e0007ff0fc3c3e1fff9de9dd3c0fff07ff99fffb43f03ffc1ffe1fffe0dc3f0f0f807e78bfcbf
  | 3, 1 => 0xfc3c3e1ffffffffffc0f0f078000001803f003fca01e062f82200000000078603b837fffffffe01f8001ddc3ff00d78000000000f003fca1fe07ffe223ff0fff87f81fff800
  | 3, 2 => 0xfffffffe0006210220000f0007801fc4000f03ffcbe000621622fc000f007f9877bb40f003fca1fe07ffe2203f0f0f807e18be488f03c3c1fe061d06d0c3f0f0f807e78be4bc
  | 3, 3 => 0xfffffffe1f9e2f92f3c0f0f07878603a0340fc003e001980012f03f000f8007e0007fc0fc3c3e1e1e1d01d03fffffff8060000488fffffffe0000000223fffffffffffffffff
  | 3, 4 => 0xf0003c000000000003c0fff07f819fc5b430ffc035e01980010d3ff0fff87fe7fffcbcf03ffc1ffe67ffed0fc00ff000000000000f03c3c1e000000600c000f0007f99ffe340
  | 3, 5 => 0xfc3c3e1ff9fff92f3c0f0f07ff9e77bb770fc00340018000100000000007fffffff77f003fc01fe1fffe0d03f0f0f87f81ffe000f003fc01fe07ffe223c0fff07ff99fffb43
  | 3, 6 => 0x3c0000006210003fff0fd7ff8077b800f03ffc1e1e1e2fe0dfc0fff07ff87fff837f03ffc1ffe67ffed0c3ff00ff80660004bffffffffffe1fffe0dfc0fff078000000000
  | 3, 7 => 0xf003fc01fe07ffe0003ff00d7807e000777fffffffe1f980e90d3c0f0f07f818741b43fffffffe1e180e80d000000007818740340ffffffffe1e7f17f2c000f00007818be000
  | 3, 8 => 0xffc03fe01980012f3ffffffffffffffffff003fc01fe01dee0003f0f0f87fffffe7fc0003c001fe07ffe000000f0280001884000f003fca01e062f8223c0f0f07ff8077b800
  | 3, 9 => 0xf03c3c1ffe01dee0003f0f0f80000000000f003fc01fe01dee00000000007ffffffffff003fc01fe1fffe0dc00000007818740340f03ffc1ffe1fffe0dc3f0f0f87fffffe7fc
  | 3, 10 => 0xfffffffe1f9e2f92f3c0fff07ff87fff837ffffff5e0000000003c000f007f9877bb40f03ffc1ffe19dee0dc3f000d007e603a434f03ffc1ffe07ffe00c3f0f0d07879fc4740
  | 3, 11 => 0xf003fc001e062f8000000f000078003a0000003c0a00006210223c00ff007f81fff8000fc3c3e01f9e2f92f3c0f0f07ff9e77bb77fffffffe000621622ffffffff87e78bfcbf
  | 3, 12 => 0xfffffffe000000600fc0fff0787818be00000000001fff9de9dd0000f000000188400000000001fe7fffefffc00ff007801fc5800f003fc01fe07ff8000000f0007f87ffe034
  | 3, 13 => 0xf03ffc1ffe61deed0fc00ff007f81fff8000fc3c3e001862112203f0f0f87879fc47c8f03ffc1ffe1fffe0d03f0f0f87fffffe7fc000000001f9e2f92f3c0fff0787878be034
  | 3, 14 => 0xffffffffffffff9ff03ff00ff80660004340fc3c3e01f862f9223fffffff87e78be4bc0fc3c3e01e180e80d3c0fff07ff8677b837fffc3f5e0000000003c0fff0787818be000
  | 3, 15 => 0xfc3c341ffffff9dd000000007ffffffffff003fc01fe67ffed00000f00007818be0000003c0a00006210223fff0ffff878741fcb00000001ffffffffffc000f007f8677b837
  | 4, 0 => 0xfffffffe0186211220000f0287801fc40000fc3c3401f9e2f90d0000f00007818be000fffffffe0186211223c0f0f07f818741b40ffffffffe1e7f11f23c000f007f81fff800
  | 4, 1 => 0xffc03fe01f8001ddfc000f007f8677b837fffffffffffffffffc00000000001884088f003fc01e007f10003c000f00078003a000fffffffffffffffffffffffff8001884088
  | 4, 2 => 0xf003fca1fe07ffe223c00ff007f81fff800ffffffffff9ffff2f3fff0ffffffe77bf77f03c3c1fe061d06d0fffffffff8787407400fc003400000000000000f00007818be000
  | 4, 3 => 0x3c001fffffffddfc00ff007f99fffb400003c0a1e007f10223fffffff8001884088fffffffe0000000003c0f0f07ff8077b8030ffc03fe01f8001ff3c0f0f07ff8077b800
  | 4, 4 => 0x3c0001e062f8223fffffffff81fff8000fc003e001e0001f23c00ff007f99fffb43f003fc01fe07ffe00c000f0287f9ffffbff0003c001e007f10000000000007e603a434
  | 4, 5 => 0xfc003e001980012f0000f0287801fc4000f03ffc1ffe67ffed0fc00ff007f81fff800fffffffe000000000c000f0280001884088f0003c01fe01dee0003f000f80066000434
  | 4, 6 => 0x1fe79deeddfff0fff87ffffffffcf03ffc1fe007f1600c00000007f9e77bb77f03c3c1ffe01dee00fc0fff2fff81fff88b0003c0a1fe07ff82203f0f0f87fffffe7fc
  | 4, 7 => 0xffffffffe1e7f17f2ffff0fd780000018030003c0001e062f8003fffffff8000000000f0003c01fe07ffe223c0f0f078000001803f003fca1fe01dee003fffffff8000000000
  | 4, 8 => 0xf03ffc1ffe61deed0fc00ff007f81fff8000fc003e001f8001ffc3ff00ff807e0007fff03ffc1fe007f10003c000f007818741b400fc3c3e1e1e1d01d03fff0fd7fffe77bf77
  | 4, 9 => 0xf03c3c1e0000000003fffffff8061884400f003fc01fe07ffe0003ff00ff807e0007fffffc3ffe0000000223c0fff0787878bf8370003c001fe07ff800000000007ffffffffc
  | 4, 10 => 0xffc3ffe00000000003fffffffffe7fffcbcfffffffe1f9e2ff2fffffffffffffffe7fc0fc3c3e1ffffff9ff3c0fff07ff9ffffb770fc3c3e1ffffffffffff0fff87fe1fffc88
  | 4, 11 => 0xf003fc001e062fe003fffffffffffffffffffffffffffe7ffff2fc00ff007fffffff77fffffffffffffffddfff0fff87ffffffffc000000001e180ee0dfff0fff87fe7fffcbc
  | 4, 12 => 0xfc3c3e1ffffff9ff3fffffffffffffffffffffffffffffff9ff3ffffffffff9ffffc8000000000000000003ff0fff87fe1fffc880fc3c3e0000621022000000280000000088
  | 4, 13 => 0x3c00be0060000f2ffff0fd7fffe77bf77fffffffffffffffffc00000000061884488ffffffffe1e7f11f23fff0fd787e603bc370fc003400000000003c0f0f07f818741b43
  | 4, 14 => 0xffffffffe061d06d0ffff0fd7f818741b43ffc3ffe1fe07ffe003fff0fd7fffe77bf77ffc3ff41ffe7fffd003f0f0f80060000400ffc3ffe1ffe7ffff2000000000000000088
  | 4, 15 => 0xfc3c3e1ffe7ff9f23ffffffffffffffffffffc3f5ffff9defddf3fc0dfee674672eed0fc3c3e1e187f11223fff0fd7878603b8370003c001e001d00003ffffffff879fc47c8
  | 5, 0 => 0xffffff5ffe07ffe003c0fff2fff9ffffbff0fc3c3e1e1e7f11f23c0f0f2f878603b8bf003c001e0060000d0fff0fff87ff9ffffc8000000000000000003ff00fd07fe677bc34
  | 5, 1 => 0xfc3c3e1e1fff11ffc0000000078603b837ffffffffff9ffff0d000f0007807e0007fffffffffffffffffffc3f0f0d07861fc4400003c001e00180000dffffffffffffffe7fc
  | 5, 2 => 0xfffffffffffffffddffff0fd787e603bc37fffc3f5ffff9defddfff0fff87ff9ffff400fc3c3e1e1fff11ff3c0f0f07f818741b43fffc3f5ffff9defffc3f0f0f87fffffe7fc
  | 5, 3 => 0xfffc3f5fe061d06d0ffffffffff81fff800fffffffe0000000003c00ff007ff9ffffc8ffffffffffe7ffff23fff0fd7fffe77bf77ffc03f41ff81def0000000000078603a034
  | 5, 4 => 0x60000d0000ff02f80078840bf0fc3c3e0018621122000000007818741b43ffffff5ffffffffddc000f0287819fc5bcb003c001e0078000ddc3f000d07860740400
  | 5, 5 => 0xfc00341e1e1d01d03ffffffffffffffffffffffffffffffffffc000f0007f81ffe0000fc3c3e01f9e2f90d000f00078018000343ffc3ff41ff9ffff0d000000007878740740
  | 5, 6 => 0x3f0f0f878187403400fc3c3e01f9e2f92f3c0f0f07878603b837fffffffe0060000d0ffffffffffe7fffcbcfffc3f5fff99def0d3c0f0f07f800741800
  | 5, 7 => 0xfffffffe1e180ee0dc000f0280000000000000000a001f8001fffff0ffd07fffffff74cff037fb99519cb99400000007ff9ffffc8fffffffffff9defddfc0f0f07f819fc5bcb
  | 5, 8 => 0xffc03f41fff9defdd03fff0ff87e78be4bffffffffe1e180ee0dffffffd787e78be4340fc3c3401e062f8003c0f0f07f81e741b77fffffffe01e0001f23c0f0f07879e03bb77
  | 5, 9 => 0xf003fc01e007f10003c0fff07ff87fff837fffc3f5ffff9defddfffffffff861fc4488ffffffffff87fff223ff0fff807e18be4880000000001f8001ffffff0fd7f878741f43
  | 5, 10 => 0xffc3ffe1ffe7ffff23c0f0f0787fe03bfff0fc3c3e1e1e1d01d003f000f80000000000ffffffffe061d00d003f0f0f87801fc4000fffffffe1e1e2fe2fc3f000d007e603a434
  | 5, 11 => 0xfc3c3e00000000003fff0ffffffe77bfff000000a00000000223fff0fd7f878741f43000000000000000003fffffffffffffff77ffc3ffe1ff99def0d00000000007e000777
  | 5, 12 => 0xfffc3f5ffff9de9dd0000000000000000000fc3c3e1e1e7f11f23ffffffffffffffffc0fc003401e000e80003f0f0f87879fc47c80003c0a01e1e2f82f3fffffd7ffe7fffc34
  | 5, 13 => 0x3c0a00006210223ffffffff879fc4740ffffffffff99def0d000000007819fc5bcbfffffffffe79deeddc3f0f0f80060000400ffc3ffe1ff9ffff2f0000f028007f8847ff
  | 5, 14 => 0xfc3c3e00006210000000000000018840880003c0a00006210223fffffff87e78be4bcffc3ff41ff87fff00000000000006000037003c001e000000000fffffffffffe77a774
  | 5, 15 => 0xfffffffffffffffffffffffffffffffffffffc3ffe1fffffffff3ff00fd07f8077b80000000000000000600c3f0f0d00061884400fffffffe1f9e2ff2fc000000000660004bc
  | 6, 0 => 0xfffc3ffe1e7f11f2fc0f0f07f81e741b77003c001e01f8001ffc3f0f0f807818be000f0003c001e180ee0d00000000078603a0340fc3c3e01ffe2f9fffff0fff87f81fff800
  | 6, 1 => 0xf03c3c1fe1f9d07ffffffffff8000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaf2ba39140610008028ca2b65d0185cfbdfffffffff5479080883fffccd67fffe30620f3fcf1f954797b8ff3f00cc807fe1e30400ffffffff54797beffc300c0802ae1a10400
  | 0, 1 => 0xfc03fe01ff87fff001735d49a050602002050d45c6e14187be7ffcff3f7fd51e5efbfffffff3f95479080881735d49a2fe7a3042000000000ab86841003fcaccc47ff9e30600
  | 0, 2 => 0xfcd7fec9ff9ffff781735d49a2fe7a3e43c50d490c81418780782bcae8e47af9fd07c05cd79ecebf9efc778ffffccd6551e420220fc03f201ff87ff9003fffccd67fffe30620
  | 0, 3 => 0x5c035200bf868f90000000301aae1bdfddfffff335954790808828ca184c501840e21cfc03b201ff878c1002bcae8e47af9e10600ac032201eb87841003ffffcd6551e420220
  | 0, 4 => 0xaf2ba391406103e87e8ca2b65d0185c1bc3fc03fea7ff87fff77ff35cc927fe7e3042050d4dcee14187be7fc035001a000600003c0c030e06ab8684700c00000002ae1bdfddf
  | 0, 5 => 0x3fc01fe0078000ffffffccd6551e5efbfffc03fe01ff87fff77d735d49a2fe7a3fc3fffffffffffff8c1880300c0802ae1a104000000cca6000073e77ffffdcde7fffe30620
  | 0, 6 => 0xfcd7fe6fff9ffff7ffffffcfe7fffe30620fffffff9fffffffff2bcae8e47af9e10600fc03fe01ff878f9002bcae8e450185c03c0fc03fe01ff878f9001735d49a05061e19e3
  | 0, 7 => 0xaf2ba391ebe7f41f01735d49a050602e03cfc033201ff878c1003cff3c7e551e42022003fc01580078000883fffdcde551e420220ffffb3d95479080883fffecf6551e420220
  | 0, 8 => 0xfc037201ff878f9003f00ff807fe1ffe400ff2b3311ffe78c1801700d4882fe1a3e41cac03a201eb87f41003f00cc807fe1e30400fc03fe01ff87fff07ebcac8c47af9e10600
  | 0, 9 => 0x5cd752681418780783ffffcfe7fffffe7fc032801900060000f01735c4920506020020ff2b7331ffe78f98728ca3b6dd0185cfbdffc037201ff878f9003f00ff807fe1e30400
  | 0, 10 => 0xf3fcfdff547908088000000000000000000fffffffffffffffffff35ffbbffe7fffdff0c030e00ab86847002bcadbcdfaf9e1fe1fac036e01eb8787f002b00e8807ae1e10400
  | 0, 11 => 0xffffffff5479080883fffffffd51e5efbff0328cdb6006073ef7c0ff007f801e0003e050d45c6e14180be0fff35ff9bffe7fffc3ffc03b201ff87fc1003ffffcf6551e420220
  | 0, 12 => 0xfc03fe01ff87fc1003fcaffe5fff9ffffc300000000ab86841003f00ff807fe1e30400fc03fe07ff87fff00d700c4802fe1a30400ffffb3d9ffff8c1882bcac8c47af9e10600
  | 0, 13 => 0xfc03f201ff878c1002bcae8e47af9fd07c05cd75268bf9e8f90f00003329aae1bdfddfffffffff54790be8fd735c4922fe7a304205c039e86bf86fc770ebcaebe5faf9fd1fc3
  | 0, 14 => 0xfffff3f9ffffff9ff3f00fc807fe1ffe400ffffffffffff8c1883fffdcde551e420220ffffffff547908688ffcaffe5fff9ffffdf5c035200bf868c1003fffccd67fffe30620
  | 0, 15 => 0x32801900060000803fffffffd51e4202200c030200ab86f7f77d735d49a2fe7a3e43cfffff3f954797b8ff0000030180001cf9df0000cca6000073e77ff00fc807fe1e30400
  | 1, 0 => 0xffff3359ffff8c1883fffccd6551e4202200c030200ab86841000300c381aae1a10400ffffffffffff8c788c0001309aae1bdfddffffff3f9ffff8c1880300c381aae1a11c03
  | 1, 1 => 0x5cd75268bf9e8ff0fffffccd6551e4202200c030200ab868410000ff007e001e0003fcfc03fe87ff87fff70ff00cc807fe1e30400ffff3359ffff8c1883ffffcfe7fffe30620
  | 1, 2 => 0xfffe0001fffc0000032ac4cd66654e30620ffff7f7f547908088000000002ae1bd05c0ffffffff54790be8fc0ff0076001e0003e0fc03fea7ff87fff0028ca3b6dd0185cfbdf
  | 1, 3 => 0xa328ad974061000803f00ff807fe1fffdc35cd71248bf9e8c1083fffffffffffe30620ffff7379ffff8c1883fffffffffffe3e63c5c03de00bf86fff000000000000001cf9df
  | 1, 4 => 0xfc03fe01ff87fff77c00000002ae1bde5dcffffffff5479780f83fcaffe47ff9ffffc05cd71248bf9e8c1083fcaefe5fff9ff1fc3ff2bffb7ffe7ffff7ffffffffd51e5e1be3
  | 1, 5 => 0xaf2befb7ebe7f7ff7c000202000001c01c0fffffffffffffc1f80000000000001c19c303fc01fe0078000883f00ff807fe1fffc0000008c86000070670d700f7a9afe1bffddf
  | 1, 6 => 0xa328edb7406173ef7ffffccd67fffe30620ac03ae01eb87f47001735d49a2fe7a304205c03d280bf86ff97000ff007f801e0003e0ffff7379ffff8f98f3f00ff887fe1fffc1c
  | 1, 7 => 0xaf2ba391ebe7f4180000000002ae1bd1dc35cd7deeebf9efff7fff00ff89ffe1fffddffc03fe01ff87fc1003f35ff9bffe7ff042000008080ab86f7f77ffffffd6551e420220
  | 1, 8 => 0x4c26000003e07ffffffffffffe30620ffffffff54790b88f1735d79bafe7a3fc3faf2ba391ebe7f7ff7ffffffd67ffffffe20fc03fea7ff87fff77c0001008000000e01c
  | 1, 9 => 0xffff3359ffff8c18828ca2b65d0185cfbdfffff3359ffff8c1883fffffdffffffffe3ffcd7fe69ff9ffff0f000033298000000000032801100060000801435373b85061ef9ff
  | 1, 10 => 0xffffffd95479080881435171b850602e03cffffffffffff8c1883f00fca87fe1ffe5dcaf2ba391ebe7f41803f00ff89ffe1fffc1fff2bff91ffe7ffff02b00e8a07ae1fd05c0
  | 1, 11 => 0xffff3359ffff8c1881435171b850602f83fffffb3d9fffffc1f83f00ff89ffe1fffc1ffc03f201ff87fc1003ffffcfe7fffe3e63caf2b2311ebe7841802bcae8c47af9fd0600
  | 1, 12 => 0xffff7f7fffff8ff8fd43504120506020020fffffffffffffffffffffffffd51e42023c00d4006800180000828ca2b65d0185c03c05cd75248bf9e8f9083fcaffe45518420200
  | 1, 13 => 0x73e77c0003329aae1bdfddf0c030200ab86f7f77ff35ff9bffe7fffc3fff2bff97ffe7ffff01735d79bafe7a3fc3f5cd75248bf9e8f9082b00fb807ae1fdfc00
  | 1, 14 => 0xfc03fe01ff878c10000ca006580180003c300000000ab86879073fffffd6551e5efa20ffffbfdffffffc7f8ffffeff7d51e420220a32821114061000802bcac8c47af9e10600
  | 1, 15 => 0x50d45c6e14180be7fff35ff9a7fe7fffc20fffff3f9fffffc1f82bcae8e47af9e10600fffffff954790808800ff0056001e000220ffff3359ffff8c1883f00ffa07fe1fffdc0
  | 2, 0 => 0xfc03b201ff87fc1003f00ff807fe1fffddfaf2ba391ebe7f47f0ebcae8e47af9fd07c0ac03eea7eb87f7f77eb00e8807ae1fd0400fcd7fe49ff9ffff083fcaffe47ff9ffffc0
  | 2, 1 => 0xffff33595479080883f00ff807fe1fffdc35cd7deeebf9efff7fd435171b8506020020af2ba391ebe7f41f000000301800000f81f5cd75e6ebf9e8ff0fd435141a050602e03c
  | 2, 2 => 0xff2bff11ffe7fff802b00e8807ae1fdfc1fff2bff97ffe7ffff7ffffffffffffffffff032801b60060000f7ffcaffe5fff9ff07c0af2baf97ebe7f47f0ffffffffd51e42023c
  | 2, 3 => 0x4020ab86879072b00e8807ae1fde400ffffb3d95479080881735c4922fe7a30420fc037201ff878f9001435171b850602e03cfc03b201ff87fc100000000002ae1bd05c0
  | 2, 4 => 0xfc03fea75401080002bcae8e47af9fd06005cd75268bf9e8f90f1735d49a2fe7a304205cd75268bf9e8f90f00002321aae1bdfddffffffffffffffffffeb00c8807ae1e10400
  | 2, 5 => 0x5cd7deee14187be7fffcaccc47ff9e306005fff5378bffe8f98f003500120006000020ffffffff54790808800ff005e001e00023c03fc01de0078000f8ffffffffffffffffff
  | 2, 6 => 0x5c035200bf868f9072b00e8807ae1fd0400fcd77e6fff9f8ff0fffffdcde7fffe3e63c53fc5d7e14780be8fffffffffffffe3e62000000000ab86f7f072b00c8807ae1e10400
  | 2, 7 => 0x5c035e00bf868ff003ffffcfe551e42022003fc01fe0078000883f00df807fe1e3fc00fc03fe81ff87fff003f00ef807fe1ff1c00fcd77269ff9f8f90f3f35ff9bffe7fffc20
  | 2, 8 => 0x5cd75268bf9e8f9083f00ff807fe1e30400fc03be87ff87fc770ff00ec807fe1e30400ff2bff91ffe7ffff028ca286450185c03c0af2baf97ebe7f47f0e8ca2b6450185c1bc0
  | 2, 9 => 0xffff3359ffff8c1883f35ff9a7fe7ff04205c035200bf868ff001735d49a2fe7a3e43cffff33d9ffff8c1f83fcaffe5fff9fffe00ffffff79547908088000000002ae1bd05c0
  | 2, 10 => 0xfffff3f9ffffff9ff2bcaebe5faf9fd07c0a328a1914061700f01735d49a2fe7a3e420ffffffffffffffff8ffcaffe5d5184202005cd75268bf9e8f90fd735d4922fe7a3e420
  | 2, 11 => 0x5c035e00bf868ff0000ff007f801e00023c00d400680018000080300c0802ae1a1040000d4ccee001873e7fd435141a050602e03cffffffff54790808fc300d0882ae1a1e41c
  | 2, 12 => 0xfc03fe01ff87fff003fffecf67fffff07e0ffffb3d9ffff8c1883fffccd67fffe306200000cca6000073e77ebcaebe5faf9fd1fc350d45c6e14180be0800000029aae1bdfddf
  | 2, 13 => 0x5c035200bf868f9003f00dc807fe1e3e400ffff7379ffff8c1883fffffffffffffffffffffffff5479780f83fffffffd51e5e1be3ac03a201eb87f41701735c4922fe7a30420
  | 2, 14 => 0xffffff59ffff8c1883f00ff89ffe1fffc1f5fff53f8bffe8f9ff3f35ff9a7fe7fffc3cff2bffb7ffe7ffff7ffffffdfd51e420220fc033201ff878c1003fffccd67fffe3e63c
  | 2, 15 => 0xffffffff5479080881700d789afe1a3fc1f5c031200bf868c1003f00ff807fe1e30400fffffffffffffc1f82b00e8807ae1fd1dc3ffff33d95479080880300c0802ae1a10400
  | 3, 0 => 0xc0a0ab86f79773fffccd6551e4202200000000000000000000ff0056001e0003fffffff3f9ffff8c1883fcaefe5fff9ff1fc3fcd7feefff9ffff7fd735d49a2fe7a3e43c
  | 3, 1 => 0x5cd75268bf9e8f90f000003018000001803fc03fea7ff87fff77c0000000000000f81fffffffff54790808800ff0056001e000220fc03fea7ff87fff073ffffffe7ffffffe20
  | 3, 2 => 0xffffffff54797be8f2b00f8807ae1fde4000000cca6000073e77ffcaece47ff9ff07c0fc037221ff878f9071700d4802fe1a3e400af2b2311ebe7841803fffdcde7fffe3e63c
  | 3, 3 => 0xffffb3d9ffff8c1881435141a050602e03c00d4004800180000800ff0076001e0003e0af2ba391ebe7841803fffffffd51e420220ffffffff5479080ffffffdcd67fffe3e620
  | 3, 4 => 0xfc033201ff878c1003fcaffe5fff9ff1fc303fc01580078000883f35ffbbffe7fffdfffc03fe07ff87fff70ff00ff807fe1e3040000004c26000003e07ffcafce47ff9ffe7c0
  | 3, 5 => 0xfffff3f9ffffff98f3cff0c56551e4202205cd71248bf9e8c108000000002ae1bdfc00fcd7fe49ff9ffff083ffffcfe7fffffe620fc03fe01ff87fff073fcaffe5fff9fffe00
  | 3, 6 => 0xc03ce00ab86f7f003fffccd67fffe306205cd75248bf9e8f9083f35ff9bffe7fffc20ff2bb391ffe7fc1f00035001b800600003ffffffffffffffff8fff35ff9bd506420020
  | 3, 7 => 0xff2bff91ffe7fff8000ff005f801e00023fffffffffffff8c18828ca2b4450185c1a00ffffffff54790b88f0000000000001c01c0fffffffffffffc7f8ff00fc807fe1e3e400
  | 3, 8 => 0x3fc017800780008f3fffffffffffe3e63cfc03fe01ff878ff003ffffcde7fffffe63c5c035200bf868f9000000332980001cf800fc03fea7ff878f9073f35df9bffe7e30420
  | 3, 9 => 0xff2b3311ffe78c1800300c0800000000000fc037201ff878c10000001309aae1bdfddffc03fe01ff87fff002bcac8c47af9e10600fcd77e6fff9f8ff0fffffecf67fffff07e0
  | 3, 10 => 0xffff7379ffff8f98f3f35ec927fe7ff0420ffffffdf5479080883fcaccc47ff9e30600fcd7fe6fff9f8ff0fffffccd67fffe30620fc03fe01ff87fff002bcae8c47af9fd0600
  | 3, 11 => 0x5c035e00bf868f9001700d4802fe1a304000000cc80000073e703f00ef807fe1ff1c005cd75268bf9e8f9081435373b85061ef9ffffffffff54797beffffffffffffffe3fe3f
  | 3, 12 => 0xffffffff5479786f8d735d79bafe7a3e42000000000ab86841000300e0802ae1bd040000000000000073e77ff00ff807fe1ff1c00fc03f201ff87ff9003f35fc9a7fe7ffe43c
  | 3, 13 => 0xff2bff97ffe7fc7f0ff00ffa9ffe1fffddf0c03cea6ab86f7f77ebcae8e5faf9fd07c3fcd7fe6fff9ffff0f1735d49a2fe7bfe5fc00000000ab86879073f35ff9bffe7e3e43c
  | 3, 14 => 0xffffffffffffff9ff00ff007f801e0002205cd71248bf9e8c1083fffffffffffe30620af2ba3914061038873f35ff9bffe7e30420ffff7f7f54790be8fffcaffe5fff9e3e600
  | 3, 15 => 0xfffff359ffffff988000000002ae1a10400fc03fe01ff87fff701700d4882fe1a3e41c0c03cea6ab86f7f77e8ca2b65d0185c1bc300000000ab86f79773f00cc807fe1e30400
  | 4, 0 => 0xfffffffffffffffffeb00fba9fae1fd04005cd75248bf9e8f9081700d4802fe1a30400ffffff59ffff8c18828ca2b65d0185c1bc0fffffffffffffffffff00cc807fe1ff0400
  | 4, 1 => 0x3fc01d80078000883f00cc807fe1e3fc1fffff7379ffff8c1880000232180001cf9dffc03fe01ff87fff003f00cc807fe1e30400fffffffffffffc1f83fffffffd51e5ee3fc
  | 4, 2 => 0xfc03fea1ff87fff773f00dc807fe1e30400fffffffffffffff8f3fffccf67fffe30620a328adb74061706f7ffffffffffffe30620af2b23114061000801700f7a1afe1bffdc3
  | 4, 3 => 0xcc00ab86f7f003fcaffc47ff9fffe00ac03e221eb87f79073fffdcde551e42e23cffffffff547908688ff00cc807fe1e3040003fc01fe0078000ff3fcaefe5fff9e30600
  | 4, 4 => 0x5c035200bf86fff77fffffffffffffffe20032801100060000803f00ffa1ffe1fffdc3fc03fe01ff87fff00c000332980001cf9dfac03ee01eb87f4100000000002ae1a10400
  | 4, 5 => 0x3fc01f800780008f2b00e8a07ae1fd0400ff2b7311ffe78f9803f00ffa07fe1fffdc0ffffffff547908088c000332980001c01c0fc03be01ff878c1000035001a0006000020
  | 4, 6 => 0xcca6000073e77fffffffe7ffffffffcac03ae07eb87f4700c00000000000000000fc033e07ff878c700ff00ffa9ffe1fffddffc03fea7ff87fff77fffffcfe7fffff07e0
  | 4, 7 => 0xaf2ba391ebe7f41f03fffcfd7d51e421a235c035e00bf868ff003fffdfdfd51e420220fc033201ff87fff77c00000000000000000fc03fea7ff878c1003fffffffd51e5efbff
  | 4, 8 => 0xff2bff97ffe78c1803f00ff807fe1e3040000d4006800180007fc0ff0056001e000220af2baf97ebe7f418028ca2b6450185c1bc0ffff7379ffff8c1883fffecf67fffe30620
  | 4, 9 => 0xc060000000003fffffffffffe30620fc03fe07ff87fff00c0ff007e001e0003fcffff33ff5479080ffff35ff9bffe7e3fc3ffc03fe01ff87fff00000000002ae1bdfddc
  | 4, 10 => 0xfcd7fe695419080083fffffde7ffffffe3c5cd75268bf9e8f90f3fffffffffffff07e0ffff3359ffff8c1883fffffd67ffffffe200c030200ab86841003f00ff807fe1fffc00
  | 4, 11 => 0xfc03fe01ff878ff003fffeff7ffffff1fe3ff2bff97ffe7ffff0ff00ff807fe1fffc00fffffffffffffff883ffffff67fffffffe000004c26000003e07ff35ff927fe7fffc20
  | 4, 12 => 0xaf2ba391ebe7f79f73fffffde7ffffffe3cfffff3f9ffffff9ff3fffffffffffffffe000000c06000000600ffcaffe47ff9fffe00af2befb7406173ef7c000002980000001df
  | 4, 13 => 0x32801b60060000f7ffffdcde7fffe3e63cfffff3f9fffffc1f8000000002ae1a10400ffffb3d9fffffc1f81735d79bafe7a3fc3f5cd712481418080080000030180001c19c3
  | 4, 14 => 0xaf2baf974061706f0ffffeff7d51e5e1be3fcd7fe69ff9ffff083fffdfdfffffe30620ff2bff11ffe7fff800300c0802ae1a10400fffffff9ffffffff80000000000000001df
  | 4, 15 => 0xfffff3f9ffffff9f83ffffff67fffffffe0ffff3359fffffc7f8f2ac4cd66654e30620ac03a201eb87f41003fffdfdfd51e42fa3fac03a201eb87841003fffffffffffe30620
  | 5, 0 => 0xffffff59fffffff883cff3f7fd51e5efbffaf2ba3b7ebe7f41f7d435173b850602f9ff032801100060000803fcaffedfff9ffffdf00000000000003e07ff35cc927fe7e30420
  | 5, 1 => 0xaf2ba391ebe7f41f7c00000000000000000fffffffffffffff8800ca006580180003dfffffffffffffffff82b00e8807ae1fd040000d4006e00180000fffffdcde7fffe3e63c
  | 5, 2 => 0xffffff79fffffff881735c4922fe7a30420ffff337fffff8c18fffcaffe47ff9fffe00afffa3f9ebfff41ff28ca2b65d018400200ffff3359ffff8c1fffffffcfe7fffe3e63c
  | 5, 3 => 0xffff33595479080883fffecf67fffff0620af2baf974061000803f00ff807fe1fffdc0ffffffd9ffffffff83fffcfd7ffffe31e23fc033201ff878c100143504120506020020
  | 5, 4 => 0x32801900060000f00035333b80061cf9ff0c034220ab86879070000232180001c19c3ffffffdfffffffff8c000332980001cf9df03fc01fe0078000ffeb00c8807ae1e10400
  | 5, 5 => 0xaf2ba391ebe7f41f03fffffffffffffe7fcffff7f7fffff8ff8fd700d4802fe1bfe4005cd75268bf9e8f90800ca006580180003c3fcd7fe49ff9ffff08000000002ae1a10400
  | 5, 6 => 0x40200000038072bcae8e450185c03c05cd7d2e8bf9eff97f14351712050602f820ffffffff5479080f8ffffdcde7fffe3e63cffff3359ffff8c18828ca2b65d0185c1a00
  | 5, 7 => 0xffffffff547908088000020200000000000000000a6000000077ffffffd67ffffffe20cbb933d999738c188000000002ae1bdfdc0fffffffffffffc7f8e8ca2b65d0185cfbdf
  | 5, 8 => 0xffff3359ffff8c1881735d49bafe7a3e43f5cd75e6e14180be0fffffffd67fffe3e6205cd75248bf9e8f90828ca2b65d0185c1bdfffffffff5479080f814ff177f851e02fbff
  | 5, 9 => 0xac03ae01eb87f41003f00ff81ffe1fffc1ffffffffffffffffffffffffffffffff0620fffffffffffffff883fcaffe47ff9e3e60000000000000000077ebcaebe5faf9fd1fc3
  | 5, 10 => 0xff2bff11ffe7fff801435171b850602f9ffaf2b2311ebe78418000ca00640018000200ffffffff5479780f82b00e8807ae1fd0400ffffffff54797beffd735d49a2fe7a3e43c
  | 5, 11 => 0xaf2befb74061000803fffccde7fffe3063c000000200000000072bcac8c47af9e1060000000026000000007ffffecf67fffff0620fcd7fe69ff9f8c108000000000000000000
  | 5, 12 => 0xffff3359ffff8c1881435141a0506020020af2befb7ebe7f41f03ffffffffffffffffc5cd71248bf9e8c1082bcae8e47af9fdffdf50d4506814180b80f3fffffd67ffffffe20
  | 5, 13 => 0x3fffffffffffff0620ffffffffffff8c1880000000000001cf9dfffffffff54797beffd735d49a2fe7a30420fcd7b249ff9ffc1080000332980001cf9df
  | 5, 14 => 0xc030200ab868410000000000000000e01c0000c0a00000738771735d79bafe7a3e43cfc03fe01ff87fff0000000000000000001f00000006000000000ffffffffffffe30620
  | 5, 15 => 0xfffffff9fffffffff3fffffd67ffffffe20ffff7379ffff8f98f3fcaccc47ff9e3060000000000000000600c300c0802ae1a104005cd7deeebf9efff7fc0000000000000001c
  | 6, 0 => 0xaf2ba397ebe7f41f0e8ff2b7fd01e5c1bff00d4006e00180007fd700d4802fe1a3e40050d45c6814180be0f00000000000000e01c5cd75268bf9e8f97fffcaffe47ff9fffe00
  | 6, 1 => 0xa328ad974061706f7d735d79b8506020020
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 70 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 70 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 778 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 778 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 778 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 778 then wireAt i else 0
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
  | 4 => 88
  | 5 => 860
  | 6 => 1643
  | 7 => 1124
  | 8 => 288
  | 9 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x7b28287878a407de76027a497172ba8e6df986c269a1c0a4686d9d5e6772e88b6680d77e660d17bd65b85def619965645e1329d55b82011358d69a2f578eccff578b3eee56bffb56552fd27e50e23d6f50c1a7be503ccc655016f9d74f1d0c134ee01c484dfca7414bb8c56e4b6571f84a5b3e07420065494132a57d3dc68de33b0aa9a4374436a134f531f634a7a4ba3433e4f93097945b2fe668f52f57ab882da083e52d3629ac2b8da70c27fb549926fd676b2470a80f23a564772269c18621ae05fd1d06e9841b0d6a9719554aee18820b4317ba982211d909c410de94f10fd5a9d00c5f53f10ac62c1b09fae883093176e002db17bf02887561020fd427
  | 4, 1 => 0xd9c04fb6d7bcde7ad5493302d04cd523c3bbeb77bcc58870b6e3fa12b5f6ada0a996262fa79365afa6717c8a9999015795e6bf1c944b752b932c500291d14e68905a4b398a78bcdb89c1c0a58547bb8a84089e847cb5c0897cab7bc87c22b28a
  | 5, 0 => 0x926998c091a062b08fbe7e408d0ff4608cbdab008ca147808a362280893c7dd08761965086ce260085c326a08433d7e0809723207e73b8c07d1106307ad90de077218c2074b40b0069ae64d069905db0645982a060bd24d059da13505760d6605337847052c449e0506163605024da504bcd37404a1bb4b049f5ed5048dc68d04459d1803b9f87203ad912f03977561038806e2037662b4036c1df3035e3d5a035ab4c6035407c1033233110328b29d03247262030effbd02e354b502d11ba80286eb86026e2728022dc4df01e555f101dfb48b01be71f7019f54ba018b33dc0169f2e20149049c00fc1f2200d5a65700d439ce00d0df2d008079d40068dc9b
  | 5, 1 => 0x15723afb15511c161548f49314e07c4814d4fcb21455f333140e628413af44af137b077513531227133f72ba12c0f93e1214bd561208f8a312025e8411b247b111a6173811a40ec51178ff3d1150c91f1132484810b6a9241062f8451040dd1d1024ce31101ff6bc101c4e21100f921b0fdbbd880fd29d400fb2d0970f8845410f4b0d7d0f444e830f057fe90ef36e540ee204da0ebf9e040e6d646a0e5823090db62a5c0dae8bb70d69def70d47e1d50d46a3240d31e0e30ce45a9f0c7c74ab0c5a6ea10c48fe980c390c170bfa4cd80be8dab50b8021d50b7f2f930b68f6050af87db60aa4f3c70a9db26d0a8349a90a7b270209f87573096fa7a5096cb8e1
  | 5, 2 => 0x23c610d922e4de1d227a0496226960bc22381559220bb7e421ba1b4721b4257821af82bf2138e1d220d9488e20c754c22059a382204947051fa490b01f9da3bb1f708b1f1f52d3111f4e4c141f37f22b1eda8c531e7fd6221e78bbf71de9fa591da83c261d6131961d4258301d094e431c9876381c8dbd9d1c4665d61c3a4d5e1c161a6a1bb49d061baaf6711b4ad6d21b3aff411b0d6a971b0c17561afce4491ad0cb861ac443b21a3c32851a3169db19ecf22d19ddaf6f19c6a8241937920219354bcd18b61beb18a414b218472b3f17c6adc817981a0917808754175274d416ec652f16dad88616963f75162940961621d22816171faf15f47eb015b9c4b2
  | 5, 3 => 0x3151a1153109178f30cb1b9a308932df3056c85a2fffd8022fe668f52f8992172f6fc8692f38908a2f19f6652f081b4f2ecee8d62e34ddf82dfc26e42d725d662d6d68832d2357eb2d1da2b52ce473da2ce09b622c5fdea32beef3c62b9039b42b0784152ab340ee2aa7f7a62a7a55ca2a1583d229f586e829d65e1629d1af73298b94a9296644d22930673328fa6cb728e5d8822892fed928454b55280a46b527fb549927f1588227bee12227a9b3f72772f4e1271462c926d076db268a2fbc26805189266c655725c563f025bf95e2258919752572668b2552364d2552197d24fd80a6249f4222248515d5248162f3242d1e102414b7622411561423f2610b
  | 5, 4 => 0x4231e64841fea7e841c923a84166a2b0409f18d9400be2303fe4808c3fb228963f7b90f13f2dadf23ec207f73e6fceed3d93858c3d6c21743d61f61e3d60907f3ccf3c733cb74fcb3c9e99373b963ec23b83cdb83b7607683b684f183b41f1dc3b1558203acdab073ab155993a42a63c3a0a1bf239ce87d7399ffe6638e3115b38c0c447388e373f385fa967382f764b37f5962037d6b10337d08b52371b881137138c6a3709fa3036cabbd636c7afe0367105f93666ae763628fa5b354550b7352fcef5352c627a33b41e31339b66aa33785fe3330d8a7b330b55c43291a584326cec85321a41363218fc9831ff3b463191c4fc3186c1eb31772c4a315c813d
  | 5, 5 => 0x5204b0b451f8611751f3636351a83ad1518402ac5183b57b51737eb3514f3c4b50feeb6f50e238de5092932b5074149d50472c72503f04fd4f820cb44ee672b84e62be444d73e1c64d315e674ceee8af4ccbe22e4cabd05b4c9374d44c6c45464c16b5884c0c5c1c4ba3cbb74b5efc704a92863f4a8ac2944a7c8da24a473f254a356adc49d2970649b1828749366dc948f9a7f148e44cd348dba45648b73674484e6858480cf1f047f065e747983db0477a409a470d7c4446828072463755894616b51045ba21d845a419f84585565845782c234572a3ba4544b9c2452c84f944d8d6604407f89443f7351243db9148439810f1431211ef42cd5105423c3e28
  | 5, 6 => 0x60fa3c3760cecc606080f1e15fca98735fc963385f9884525f94b1935f62e3165f60cfb65f5d95065f2db38d5e7d80a55e1af6bd5dae7b325cfe844a5cc635ce5ca32f4d5c9838005c6eb4145c22728e5c09d52d5ba1a9e35b6eecc45afd3ab25ad6664b5a77d9425a0fbe755a00c91f59f4847059f2925859eaede359e3797959dc78875990d1ef5985ff3f595e609359289f9f58a87ff358966291586740c6584434b057bcae2357a3e7da576ff3a8575b51cd570d774e569fec525609493a54db648554db2f3f54a89bde548daaeb540ea0725406e6d853c0acd153b86175534e8374532f93a7531c63be52efc6fd52ecfe8852a35643528ed04f5262a652
  | 5, 7 => 0x721546d5720f258971fc7e7371e93743705336c270530c0d701e15ec701167a97006b65f6fc3b2df6f75169e6f6dabb96f629daf6f4fdf7a6f3459ff6f21ee3b6ef8c6bf6eedfe336ea477e16e6335406e03d1556db62e026d90a0236d74d5c26d508cf36d07d2556ccb0e656c88ece36c6405606ba73d3d6af6aa206ad261416ac456d26abf616a68ff532668aef4f668530b586836acd76809e48f68015b6767c6e18e66b7367f669bb1cd666db4ed66445ff565c63b02651c2ffe650c75d56509c0da64b3c87d63e2c6d763698312632cd8fb62c51d0962b3c8f762a724b1629d626e629a02896245597561fbd47e61d0ad9c61b6e4ec611f066c61024069
  | 5, 8 => 0x86fa2a3186be08b286227d43856426b284dba1b184a45c92842a8c3a83db30df83637921833cbb6082e95536824c406882393e5c81e672a881969d05813dfd08810f931680dc282a7fa3cb257f6eaa4f7eea21e37ec5ab017ec29dd07ea77b257ea63c197ea2efba7df9cc6c7d980d0b7d6bd9317d1cacbc7cfe0d7c7ced08c17cab7bc87bb5ad257b6225167acfe21a79ffd68579b9700179b77fce794f6519793568a27934076777be2dfd771775f17643500576027a4975ab98b6757b66047537d8f575252ca574ee965474dfa06174a2c205748feb3c7464f6f7744e3eb674258bc37412e4be7406af9274045ce073d3fcbb728384c772724ebe7257e5c3
  | 5, 9 => 0x9a5815cf9a035c0199e38eb79956061398c42d8598c1f28498b42f3d9899abef989958fd97daa9ad97d2aa6c97c3ef52979f371c97722d91973c984596b4d25496b4ae3c9695e48a95e4637694ce1a1394701c5493c4b4bb93a76ddd931ff61c930e6401923db5a0922f35c8920ffb0791c59bba91b9735f91b09cde916bd9fd9134679290bb829b90a0966590586ff6903ff38a8ff2190b8fe535708f8d2c5e8f4b430b8f2433538eaec7878e94d7ab8dfc61f08dcf31d08d4157c18d3334208d2198418cccafc38cb2aac58c5e5d4e8c0d619a8a29fdb4896ad71d8957c0928949178c8945077f88eba73b88dadcab8889bfec87e559e38794cb778764439f
  | 5, 10 => 0xb0f51499b0b9b4b8aff5195baff1061aaecea548ae8b13f7ae7c92a6ae3a2090ae0be415acd0462cacc72399abd47cfeab1bc547ab18f4e4ab12e0ddab0ca640aa3b559eaa19e93fa9ecb586a9810b86a9434d0ca8b7a026a862994fa8492748a8315f83a8043dada76c7d42a73f8580a70cc917a6ece509a6eb9620a5dda3f3a5ae501ea543485ca540d107a530491ea3e08ce7a3cfaa77a3c32c94a2ae1ddba23be15aa1f5df14a1d579dba1254760a10a07c2a0d5e9ff9fbe36f59f9087ed9f4f81b59f42ad6e9e7b3a4d9e6733f89dcebe3e9d6eb7959d0c5c169ce6306d9cd90d7c9c7517399b71eb449b6edbb39b336ab59acbd5909aabb71a9a85686f
  | 5, 11 => 0xc5f5604dc53c5fc4c529aa3ac4d76209c4afb1e2c473da0ec466f710c44a75b5c3651ef7c3593eabc28ef46fc21c6a13c212a51fc207c4f7c1b5ca0dc12d9473c121e3bcc0ac569bc0aa96e2bf0a580fbe14ec92bde1bb38bdc69b94bdb0885bbdaf6fc4bdac9a62bda7e925bd56a464bd0f2df7bce42c2cbc3441b8bc20da8fbbf01950bbc22d81bbb62164bb6846e5bb4261a3baf48724baf37c7dbad779b4baca2902b96a7da2b8f8059db7b12ef8b6f7ec58b6e5d894b68c16d7b684b211b5f24394b5bae1a8b592eb0bb58b8e13b578acd0b5556604b50ba963b4af008fb3bea484b3aec72db32b369cb2f235f3b2b283acb27e9d68b25eab31b24e4937
  | 5, 12 => 0xeaa0f1d5ea950683e6422096e516d63ae3f1ea09e3ae7ad1e3981ad4e2cfac9ee17e3afce16ecacfe16a466fe044c464defa4fc6de99bb98de4f6f2addce7800dd0ce6bfdc7d8be5dbf074a9dbdbe248db88b811db40e676db123b0fdafd43e3dadf85b9dadb1e82da2402a5d99a0802d8ebdb55d7d02468d79dcaded788e183d753c0add6e7ecced6872738d5e6f846d5768de1d5720decd56e8ea8d51c5758d40f3ebad4081b7dd3c46e71d2510551d24150b8d2261423d14e58b2d1065e70d03931beced34e96cdbc525ccd868a16ccd8657bcc87cdcccc5fc25acc5da387cc3823aecc0021adcbf9810acba065dac99dc0d1c91e2f9cc856c916c71228d7
  | 5, 13 => 0xfe7c3c97fd5ed677fc891c7ffba7e953fb2a0e3afa7bb491fa5ecaa2f89ae5e8f879134cf873b14df7e59e4ff7a86db5f77b69daf771422bf65c59c0f4dcae37f3d81e3af1f8a255f1286797f10c1fc0f0f8ef80ef764827ef6d375cee6121c9ed79a04ded12074fec83d1ebeb6bec60
  | 6, 0 => 0x548b8b105337847052da8c8051c9d0605156add050fb3e305024da504d54a0e04cf90f304b8035b04ababdd047569f10461c898044f0bc50423d2b60403ef2e040130fd03fe9a9503eb68de03bb130403b9f87203868f4a036c1df3036afc31033ad2bb0334b6e2033407fe032bd8270323c0b603216f3903127d1d02fec5dc02e58f2b02d2a97e02d08e5102c0dc7b029d5c2b025b871a024e4aa0023b5d6c0226ec56021d100f0213a0f3020c753601faa81601f6341101dfcf9f01ca6b9b019752740196cf570176eeb2014a236100fc78ad00ea3eb600c599f900931ee60085ffa0007821f9006aa2160034250e0033251a001790190012918d00100744
  | 6, 1 => 0xa58b52c0a54fcf20a07002909fd5d8b09e028f309b6af9d09a9f76109a0ee1409840c80097cd8e009676860095d924e094d93c4090f051c090682bb08e4592908e0581708b0109b087e012c08314bdd080e455c0803af920802af1607fe9f3307f2884f07e774f307d7c26f07d0354107ad90de079cca5507986a7f0786281c078579de078288e8077319c607660845075b26510759554e074b40b0073e8f9006e7ae3a06d668a106d2ea0c06d2763906a72857067ab3480653bb1e06386ba3062235ea0614b37805fe4b4f05d4e96d05cec3ef05c00fe505abbbe205938a4b0586ffdb0577ce0a05760d6605699d6f0566de44055a37650554e715055419d9
  | 6, 2 => 0x10405a30103a438a101b85860ff46ee00fb82df90f76a6b90f6a17a90f52a8fb0f057fe90efd143c0ede462d0ec286fc0ec214200eaa30fd0e93c9a50e8b79cf0e570a470e556da20e4e92fb0e47dd6b0e43bee90e3f3ef40e24e5ca0e20fa4c0dfecb3d0dfb8c8e0deef4960dec27270ddc8eb70dd350ad0dd23b870d512a970d4a57920d4713e20d3bfa7d0ce31f6e0cd85ea20cccb91c0cc665da0cbfa4d10c919f790c8ff1df0c70447b0c60c2a10c5638340c45a6550c390c170c30218b0c249c0c0bb9cdd10bb95be30bb677cb0b86e81a0b7882bc0b688e390b66e4130b525e400b38e7770aeb2e650ad7a91a0abf34e00a8d3a3b0a6a60f80a63eb52
  | 6, 3 => 0x1745c3b41733e818172f4030172e49cf172d0f06172b0e2b16ec652f16d6bc7f16ccc40516abb99f1663fc98163ee1681629409615eaf46415d5905d15c4c4c115ba3c70156f69b215499a75151fb0cc151f47511511ff5914e8280314a779451488bfa5147cb38814604846145ea8f8142025561401f9ec13fcdf0413eba57b13e9ed5213a7d65e13a7cabb13a57a0f1376baf21312870612e34e5812c89d2a12c0f93e12843040126373db125f7b30125b544c1246c7ff122122b412062a6a11d9cc5211be97c111a40ec51179535211687678116435561163e4f51158876410f9b9c410d2909310b8496010b04a4d10a4b0e410901210108df62a10456654
  | 6, 4 => 0x1c5450871c473e2c1c22b9e11baaf6711b985f0c1b7c073a1b43e0b91b274d6c1af3a6dd1ac11c9b1abfdc7a1ab264321aace10f1aa99f2a1a91ddf31a8ec3fb1a748ed01a6b5d941a569d211a5600211a4554701a20e56a1a1593141a11b66a19efcec719cf062c19c4b93e19bffc4819a4c68719836241197e5ef61966fa68195c3283194d40ae1918586819145368190492ac18fe57cb18e7e0bd18d9352618d09d3218d084f118b1cff818b0a26b18a503971881fd16185cb43c18575568184b81da184559851831e643180de494180ba5b3180b71b2180898fc1801695817f1219617e68c6017d89fa717c523201789bd0c177c24c61768572f1764d5bc
  | 6, 5 => 0x2362378b230dd81622da995522bf7cb922bd252c229b817e22843be0227537142228642a220dcf4a21f40ce021dbee4021c7f00021b4257821ad45e221a8df7721a84b1b218c77bb2142aef3213209552118b7fa2109a9b021089e3020e3093720c3fe2c20b47958208612e2204a4b141fd91b941f8a1b491f8294af1f5aed031f59dd1f1f4e4c141f3276131f2e92bf1eeda98b1edb90481ebaac0c1e9fdc981e934c971e4da89f1ddfc59c1dc452511da027a31d93ee271d87a14a1d812dd31d75747f1d73642a1d66b7701d3650b31d15d06c1d05db291ce7c0fe1ce749821cde83001cbf1b111cba1e001cb84add1cb738551ca8ccff1ca505a11c725e16
  | 6, 6 => 0x2a324aaa2a1c3b2429f3c43429e2725629d53a2029c6ff1029c6208829b12088299cde69299b488c298b94a92984180e29724e18296734d8295b8a402949db21293e5724291b977728e5d88228da452128b6813f285305ef28457225280fc4af2808ec12280072b527f1588227a4749d275b9205274ee93a2700db8626ff6e5d26ee0f2026e9906b26e4080226dfb03126b61e0a26ab70b6269607b6269461dc2690db6c268f2357268a2fbc266219de26266784261ba2e62615c4e225e5113a25af3db12597a865256e2f302546bf732527d6232510bac2250e1e8a24fcf21224e6f23424e339e424b0867524ad60e1246614a8242f36fd23f59eb623a11136
  | 6, 7 => 0x30258255301f8a55301a52d13003f14f3003ef372ffe52b32fd8088c2fd74fd02fd2a1792fc400b42f9aacba2f4912c02f298ac82f205a4b2f09c9732ef1a8312ee864cd2edc71232ec4dfd82ebc875b2e8ec1fa2e7f27222e7bc3eb2e616c1e2e452d262e2d1f6d2dfc26e42deb15042dc5e7f52db704f02db0b1ae2d6332da2d5e9a382d5188b72d46a6c32d3ee44a2d2344572d0021542cd835ad2cd6d4902cc388492c9df5fb2c6ef2492c6a2d982c69993c2c6664cf2c5718362c3958d62c20b1aa2c1cf3232c03ea872bf961622bf0eb492bb374cb2b7c2b642b6077212b30c6122b2957062b1ba2422b00ec7e2aa12f122a8888fb2a69c8122a695860
  | 6, 8 => 0x3762f21937604dbc3758cdc237237f1b36d9930836ca2afa36a72cb636948cac366f62a336516fe936395d10362cccbb35fad9fa35c9e6bb35bb7d7235b2ae41358f4773354550b7352fcef53520161f35074ac83503a5e834faa1fd34ed004434debb56349ec4d434995b49349753d6347bdd6c34145540340d79d033ffa54533d88edc3390e8573387c5c433802bb1335751273334713132f1705732e7801d32ca06ed32b9c40b3291a584327407c832530d613236eb15323126c7322b2db831e1c1f131db210f31daefc03140e255313a5907310d147d30f8df7e30f45f8930da8b6a308a4d71308932df307a3c2330759ebd30708bd230656c663045becd
  | 6, 9 => 0x3e7acbb83e71152d3e4f185f3e331f623e30d9f73e24cf863e081d973dff155a3dfbf31c3df8ec5c3df6f2243dd20cd23d8f8b3a3d4cb9023d28d5d63d145b823d130e2b3c80a6b73c7984103c5eacf83c4f7d0a3c47ca933c3e4a093c394efb3c161ba73c1242753bf5aff73bcc4b8e3bba2d9f3bb7110f3bb5adaa3b63ff653af034b93ae52a383aca21403abd56bf3ab286f93aabda173a79eb693a78e2343a6f69583a6407df3a5bfadb3a06c3193a0064ae39f45ca439eede8039e89f4739c1009b39b2d81e399dbf44398db8413958da6239470010392572a1391fa74d38c0c447388ac1ec385fbf9a385f0fea380cbc163803dcd337d08b5237956e92
  | 6, 10 => 0x454c183145162fa0450c1d1744ee44d944cd347944903386448b5d0a44854bcb4479d69244712a864470aa8244543a4b43f7351243e850c543cfd02243c4efee43afd2c343aebfc643a9c88d439d15ce4393edad4364fd6d4362c6d1433f33df432849344311e00d4307ce4042e949ed42e17cba42d5c2cf42cda5d442af5eab42a7e58a424b1022423c8aa84239e17041e4cd3c41b41ea8418260784164e071415f7eed4155dacd40fb93ad40c8f13b409daa9d4090947e4083a3194069de57405f25ef405b79c740342424402b1fcd3fe6763f3fe2a3d83fab7cba3fa021c53f2dadf23f2a8eb93f27e4333f1f7b173ebf30e23ebb78923e99dcfd3e80ef6c
  | 6, 11 => 0x4d52b26e4cf4a2e44cdb938c4ccbe22e4cb602784caab9344c9eb05e4c98e8224c7d62a74c3cbb504c34b4ec4c0c5c1c4bea4c654bb118464b8256b84b74261d4b48e15d4b347c394b27993b4b0b17e04adfd2bc4acf8f8c4abf34794a7f78b94a6696814a6425264a628c1f4a5238e04a35c8a94a35be9b4a2e366c4a19e0d64a16eb8949ded59449c490f54972eb684926af2f491194fe48f9a7f14896a53f48766c384865409f4850d95b4847bc7c48299761482983fe4824b8134802432547e84d1047dc931f47ce5c6147a01567479a0c07476b390d46cd19b94682a3224681f439463f0d8846078a8445d13e0845a7367045976e5d457fdcd8456b3530
  | 6, 12 => 0x53fdac5f53fc0a9053f8ba7253e3b30653ca449d53bb6c70539dd123536cc205536542235364acb1535b743b5338e5285331544b53206485531d7e50531c63be5306528052ba2335529e3859528faa82525e1569521e3a375215987b5204b0b451fff30e519812545195fb74518c2745518402ac51775510515a78895141ece6513d2ffd513517275126c6a45111751a5109d62951056b6550f63ecc50d401f7509552cf505e62fc502490b04ff6c8e54fdfabbd4fd831b24faf99d24fa225694f9d909b4f7129324f2e193b4f0717e94ed461f54eb7b5c44e8d0d3d4e553bce4e3147724e30f2974e29301e4df05b884d9facc24d8ff50f4d83b3c54d57eea6
  | 6, 13 => 0x5d49e5935cb6424d5cb5ab6c5c808a965c751ca95c63b73e5c42041e5c3c5c585c37300c5c32b0175c184d2d5bef44c15bdcf9835bda808d5bd29bbf5baa64185b6e4bc45b40679c5b29cfff5b23d0f75ad1d8365acfe0e55a9ca5af5a874c4f5a85109c5a77d9425a52a3f45a1ac1b159f4db285998795c596510d7591a73865901f2e3589f2d9c5870ed955861869857ffc89557f881d957e1816c57c7009b57c2a44c57bf93c1578e97675774af4e576c07555765e7e7569976cf5602fb7755f8e35a55d3378555c46ff655b9a3ef55acc3a25596f00b5514ac9254f1c46e54ed10b654c36bf854c3190754913998548753f754752630547122d954472c41
  | 6, 14 => 0x67458b6f670326e1666739e8665ad8c466163a7d660df4c965d4b94765b2589f6590e2bc6556b371654db932651cca5864cfb35c647cd0f7645c959f63fa035463f39e0963e1cdfb63d624c263984b5f637cfb4c62aee070629d626e6281e8ae6246842362373455620894f161d5cf5e61d2dd3a61c4746461bde60e6175fd606146bfb460e4a4d060c4499860b249946099965f6085ab8a602fe574602b049d600567125feb5f255fd4af9e5fd2cd675f85e6f65f7525135f5287b95f445ad45f3220dd5f19c6fe5f0f1b5a5ef2696b5eee24fe5ee13df85ebefa805eb484ae5eb124285e5e6d095e1af6bd5e178f8f5e14a55d5dfa0a6b5dbeadc75da88ef9
  | 6, 15 => 0x701167a96fee62e46fcecbca6f55fb756f55a7b66f45fdfc6f3459ff6eea88f06ed23e3b6ea31c1c6e9733986e8225b16e5b16946e5740ba6e43d3ae6e0557d86dbe1d086da310566d88fc326d4d4e426d10a2c16cf5bcfe6cbd17356c9b56d36c49c1396c39e43b6c3523166c148aac6bd778656ba9804d6b3a1d8d6b1625c06af133956ac456d26aa1473f6a74655a6a6aa0e96a53a82a6a2768d669db151f69d4162a69d1d8e169ba609a69904ec96975d2cf69561cdb68edca4a68e17ce268b5a53a6880f86e687ffbe86863770c682f6cfa68280b1a68115a3b68015b6767fe5cb767da6bab67ce609f67cb503567c8226467c181f867a083b867522322
  | 6, 16 => 0x79bca99079831f147961d9d5794bd26c7924aa8d792035a67908fec278b7db7c7889b8cb785cc98378519125784995db7843608a78393ae27831eff078268f5a782128877814de3877e909c277b991ab77af0d29778d57447783973676f1181b76efde2b76eed6be7684c4d1765a804b7636ea5276300b03762b35bd75f37efc75b775fc75b58fa975ab98b67502ed02748f5ffc74881cf7744e3eb6743a427874391d8f743317457421e2c87406af9273f09e5473d2a97a7388842d7382d5ee72e15d3e728c9e56728384c7727b724b726d2f6e723792f772283bc272277bd171fbc0ee71b924fc71b3f4f470691dcb7055f3b8704d1b697032013e70305985
  | 6, 17 => 0x8384b0c3837ad5088379fc1a835f29458349beaa833bb76a8334e2378325424c8306ec1282f225d882548c0581f9e9d081e672a881c60a72819c956881685cac8104895780e5d59d80c572b980b5ad53809c2cf5805bca9c801c6cb17ff215107fe5dab47fe4c4dc7fd694877fd50b877fcca8e87fbc4adc7fb221bd7fb1fb047f9d4e907f93a7b17f843ec17f24bd207f0638eb7f046bc67ea63c197e7e9d6d7dcc42517d65d4467d47f5177d3bad847d1cacbc7d0eb16b7d0daefd7cd990957c48cd1b7c19adc17bf653c87be6a5ae7be2cb727b9a559c7b6281367b3832d67b1ff5587b096f307ae47b607a98c0657a7ab79c7a5cddf07a3add6679ffd685
  | 6, 18 => 0x8ebd0c3c8e8c887a8dcf31d08d459ebc8d40d8738d35f3868d3359758d2e54298d277c2b8d2198418d1cd6b48d063a558ccbebba8c85259a8c7960ea8bdd9cd58bbc9b638b8b93138b5c272c8b5837a88b063f438af6a7eb8a7a92af8a5834378a58178c8a54f5d28a2a4f488a23136189fa448e89f2d53c89e954c889d3db7c89cc1c7789857cba896dd6cf8918115c890d3df388f3d29b88b26e3888a5f81c8873aeae88446a1e87f90a6c87a2258887813c60874f851186e617b586e4b13e86c2c4ec8661b46f8634700586227d4385f980f785e1437985e058b385d2866e857ae7078556b441851e2c1184f599a884a2d6f484a279c88478bcb98461e2a5
  | 6, 19 => 0x9a90e4e29a7ae06e9a5815cf9a2d34d499774ab39974049f996a9e87994ad8f1993bdcf99933e1af990b72619828a05a97c3ef52975a8c6097335e5e9718854396c72af996b6b921969c5fb39620bc60961fa5c29619c8f995ebbaa395e909e495e4637695db0c8d956c2f899501bcb994b746f594ac650194701c54944eb00b944e0e6d93f2830e93c4b4bb9360d6239324124c9309a0c392fe651292f9ae4292e13d7092c1b5789285769a925320da924538c19187566b9176d53b91669d13916595f29137520291331cb0912b441d91276de29101a63290b8f10f905c2a4a902d5b0c902502c18fdaa8568fb447328f9657708f4b430b8f2433538ec5175d
  | 6, 20 => 0xa65e45e6a6311442a62e23b8a60eee3fa6066dd5a5e5af93a5e35503a5b56914a59b2e7ea5395e22a531ae97a530491ea4aa9c84a48e9414a41aa570a407db58a3fcf964a3b10943a3a664e0a386758ea353ff3ea321fe19a3172030a2ff4570a27a5555a26cb334a21d4c74a20e64e8a1c03a15a1a3b53da16a3782a0d5e9ffa0bfd8c1a09e519aa05c4eaea05439d4a01c649c9ff566fe9fb097ab9faa6d259ed876a59ec39b9d9e6761c19e3240eb9e0ac6d89e03df319d9db5dd9d935de39d8709309d2c15119d21fdb29cdf2ac09cdb5e9d9cbdc7369c4bb8a69c36c5c99c0483129b80f9ff9b3ff7bc9b19c4bd9b16955e9af8786c9acbd5909aa6f564
  | 6, 21 => 0xb4ff7872b45a46a2b4514b29b432ff91b42e0aaeb3fbe3f7b3bb767ab3968eddb340dd15b332d73bb2cc048db2af95f1b2aa0b9db2724681b14732b3b0b62913b092519eb05a8b47b04be77eb04619b8b0270c4eb016e4c5afc9b9adafa67aadaf1a8168af0c50cdaf05ed80aef41856aeec0590ae77fd6cae6dffbaae6bcfd5ae4deb18ae48970cae0be415ae0a6a14ae068e92addf3b81ad93eb88ad63acbead40f3b4ac6acac5ab45b800ab12e0ddaad1f83faa6f31adaa6a5920aa676f8caa5c8d98aa1a1ee9a9f789c7a9f5f5f5a9dbc776a8f8b784a891f0e2a88c715ca82387baa76c7d42a741f33da71178ffa709e930a6faf181a6bcd242a6762e4f
  | 6, 22 => 0xc02adf00c018b546c017ad3cbfeff705bfa3b386bf77a0b1bf6f7025bee3ea7ebed9d88fbec1faafbe9fded7be4f1c65be43c390be2f0ccbbe06440abdca9c5bbdaf6fc4bd9e7f7bbd31a824bce42c2cbc17e516bc0e1dfabbf07120bbe767d3bbe5689dbbe2c440bbc22d81bbb62164bb633703bb4ca17ebb3fe29cbb1780a8bb1577c4ba854cc3ba0b2e10b9d845afb9d783cfb99309b8b95247afb9404b61b91c8e02b8df09c3b89a935eb8839c88b85b43b7b7629aa0b749d50ab6e5d894b6e39d09b6e188e1b68ca31bb68c16d7b647aabcb5f932b5b5e1915bb5da9890b5d74545b5c30d08b581a8a5b578acd0b5453f9bb533e966b52f082eb513a48b
  | 6, 23 => 0xd2a619bdd22ec85dd18eaa45d16ba3c4d1115822d1013099d0cf7a3cd0c366add09fdb74cfba4a1ccfa4eefecf9f86e1cf87ac66cf79940ccf41aafdcef6e122cda63285cd425b89ccdd82dbcccd41b6cc5fc25acc50cb9ecc0d21e3cbf192e9cbed2724cb1d2f09cab6d50fcaad0276ca5807eaca51eb71ca0173c0c9d2b41ac9281832c91d363ec90d7e8bc90be1c1c8fc4d16c8d7f9cdc8bf4a13c8b4f508c81b3963c816719ec7faec23c7989b62c74b2e06c71228d7c6f05e4bc6cc845bc6cb4c8dc6a522b7c6468520c63c331cc60e88c9c6031c1cc5d734e5c4afb1e2c46fbe8fc3a1df8cc35309a0c2a7460ac23a04c5c1f94a56c1164452c060a091
  | 6, 24 => 0xeb3c3745ea991cc2ea078212e9c245a1e95e0499e93ba684e900bd72e8e769bae84d7575e83579dae811d52fe75b9370e534c018e4cf0ff4e43a9cd7e3cd3baae3981ad4e2fbc8fbe2e71a47e29433d6e245cb6be23ae977e20f0bc0e1edd3e4e1bccc33e19dab1ee12ba861e0b5269be061ec85dfe1a550df8a2aabdf53b942df4018d0df04d6dbdee71679dcfa0485dc420a45dc387a9adc182932db40e676db1a88a0dae006e9dadb1e82dab6edafda1cef81d9f035d2d9c835b3d9a89c4dd96de85cd923487dd8483e57d82047a7d80fde76d7cbd4b5d7a2db09d788c904d731f690d67987eed54180ecd4e9f687d4c794ead45fec6fd38c0cafd36c7286
  | 6, 25 => 0xffefa6f5ff4b26e1fdde737efdb590c4fd583e23fd410b16fd0f7563fccc0c5ffc3c082ffbdc6f8efba0428cfa94e217f8abf192f88c3ae7f879134cf73e1dbef6f6f5f0f5f4fc2af5163816f3ff7ac0f38bb090f371d979f363928ef3498f0ef24c5d5ef237aeaaf1f8a255f1b74c4bf1710878f089d2b5eff1c27fefcc9bf3ed36ae78ecdbdebdecd6dc99ecaa819eec8bfd4bec4a98e8ec077addec0703c7ebca55ecebbf66fbeb890efd
  | 7, 0 => 0x75b2651071c6cc7070b6e2706d133fa06cc483f06993a6b0694c235068d4b130672c3e8065df0bb05ff9a5405f76b1105f4b00505f0603705e8d63605e3644805da15a005b8ad5a05b79d2005b4989705b2eac505abbbe205ab6a7705a7c7630577ce0a0566de4404fa6d9d04dbe27c04b6e492049fa28c0499b2c10460bdd0041cbc310405c08203f06d2503dc30aa0331cac603096f4602e71dcd02a36d9d0295af85028ca67a02427e040229321f022323610212a70a01b5fa6001a51d8b018aeb4001770a73012d94cb0129179e0122554d01189fc600fb7f9100c5ac8600a44afd00544ff60048bc1c001611440010041b000ed1d9000747d8000698c3
  | 7, 1 => 0xe4d53920e41de8b0e3f3ef40e20fa4c0e0b84730de050250dbbbcde0dba8a9c0daeef0b0da6b9e00da078970d9215f20d6a41550d609d650d4b6ee40d2f75e70d2d5b430d22569a0cfdf2310cea80400ce31f6e0cbbf41b0c991db30c8fcf4b0c3025590c26e5a30c1469450bcfd24f0b5513b10b395ee40b236e970b2284d00b0d46330ae4e73e0a8faf6b0a6e571a0a5db90d0a3782cf0a1c88f409d0162a09c78e3d09a12a7f0971ca1b09646595095537f908e3c9f108c8ac2b08b1646c08a0b5810883b66b086df8bb08359101082993330828fed70821c8800819b14407e1138c07dfd88f07cb813407c52b8207c4122a0798ef0d07983db6078288e8
  | 7, 2 => 0x14b726ea1410a82113fda56313f695b113f3fba013eef65413e81e5613c0319913b9f12f13a260fd139c18fa1357233a1345c7c513422bc3133bd655132f46dc1320c0f313181fe312ed65f812e4a74a12825f2912819f61127d3d8e124b5b4f1218d9d3119bc962119996821179c682115bde601158bc8d112ec5f51127b7b71117f30010fafe6d10eed49110c9a5761096e6f2108dfb00108cbea210873aff1082e40b107e292e104dd56b10461ee510391595101cf3100ffd599a0fe714110fe704c20fd8b3870fcf05c80fb172a50fadc5c50f9f8c4e0f687f0b0f66eb650f62df150f5e139a0ed4fd100ec214200ec14a8e0e62c7b30e5ec6ec0e4dee2b
  | 7, 3 => 0x1b4c6fab1b27f6a11b0c122d1b01564c1af0de741a70570a1a6adc261a35d2ba1a2448241a1196c91a0a201f19dbde1c19b2ab3b19ae4d70199885b219836241198257a319729319194a9f681944a5f319324a891929eff618b26e2218917f941881fd16187b15841863ed87185cb43c182077a4180cbd0517f0c40817e17fa417c2485d17be0f8e178cea6b177bceed1779933a176a6ff9175b54e0173458741731a7ef16c7550716a5a28c1697e19f1674e95d16688d0e165fb78c1656f99b164203861629dc5715e4bcb815e149c415c20c21159e41e51585b98815822a4d155737d01553bcd11547ff74150a696e14fda84314fb6e2714c8626d14b7c4bd
  | 7, 4 => 0x22ff759422a39c5a22804cc522787afd2249b416221ca301220099e721da66e821a95e26218c77bb21677a512142aef3212bd5322118b7fa2112506520d1d0a420a950f02099c1b9202d5824202b40b21ff874121ff253b41f90ec081f8fdbce1f89a9f81f25c4b81f1f9a2b1ef020b11ee942851ed593121ecad99b1eb4212a1ea11a031e99e7201e8931f11e2e9cce1e1b2e8b1e093b6c1e0058df1df400891de4ce581dd9276e1dc8abd31daf8ff81da5f56b1da432d71d9a85901d913c231d88e7511d1a31a91ce7c0fe1ca505a11c8673321c6d03511c4e86941c3b14a31c02e4e51bf4b44a1bbc4c8e1ba9074c1ba793a81b8bd5a31b5aa7ce1b4f4921
  | 7, 5 => 0x2adb479b2acb0ae02ac1bcd92ab9c2332a9ff2af2a980ae42a89da492a71ab6e2a5f79ad2a14a16929f586e829e3d32f29bfe79b296a19c62961a883295b3541295ab482293af78029365248292d555f28c3a7c3289037b82882deec2880dc40282ec36b2817f98f27e213f727b5d8e227872db927710c072726dd47271e4bdc26e154de26c65b7f26bb045c26b7a5be26b60929268adf4e266a556d2660246025f87f7325ebd67325cc306725b75869259918d02597a865256b385625651281255eaa502538a32e2501288924e01f0f24d1af0f24c4815c24be376824b52e1b24ad60e1240bed8923eaeaeb23b05c12239fcceb2352cdb5230a85922304dae0
  | 7, 6 => 0x32dfc4cc32c69f3432a36218328bd7d2328aacd032887c6f327951d13260b7ac32556f43323a37d931f89b7c31e82b68312afb4b30f9d92a30dac11430d9b1f430b5147d309c69a1303247ff302c87ea302a0ae3301ff871301f8a552ff0c8502faa7f832f543ab32f1333142eff80e52ed106232e65c3952e646d4a2e46958b2e2d1f6d2e28a2bd2e1f778a2e1b6dfe2e11824d2ddc86752dd212e02dc3a2552dba570b2d59cfcf2d36d07a2d3562bb2d1a98902d189d522d15dbf32ceec5e32ce31b062cc710002cafca952c9c92ba2c6ac60c2c60eef42c02fb1d2bf0eb492bd39e862ba2a1b62b931ec52b3e9fc02b32914e2b1ceac42b08aee72afbe5a9
  | 7, 7 => 0x3bcbf6793bc01a9d3bbb8b303b82297c3b6671ed3b62a3043b538f803b2aa2343b11ed543b0b313e3a99cd023a8916763a5b83583a5731083a3f842b3a12271c39feb41439f45ca439c9933e39c7b61f39c22b4939b00e1039925444396aadc83929bb1a38d38d9d38b467aa3884f0763865c14c3836fda137f723b837e0cc1b374bf4fe373557a1370c89a937066d4536d9930836d7c21c36948cac3622fc1e36083a2135db239335da7c2e35ccf2f835bd33ca354913d63545db6c35389f973532e67c351cc4ca350e8d433509393734c730bd34aeaf2433fcfc5c33f8bf9833e6e1d133b9640333b8069c33b2c29e337e68a2333b5e2d332b6cf03316f119
  | 7, 8 => 0x45d6547545d63c98459a7aba4573908145646ac0451526ee44efaef644cb9f1544854bcb44837adf44637b7c445f21a6441df1e8432efcf84328f2a34322e5bd42f9159c42f1942f42cec02542bb8ad942a809fe41c3487d41b323b44155dacd40fd5c8940e617e140cbd03b40811af04053abe33fa021c53f9fabee3f82dc623f7a2ae83f6ffd453f5b35893f1be5e23e9bf4f73e4191e33e40604f3e2a98cc3e24cf863e22f7d83e081d973dde00c23dd20cd23dc25a793d4d45463d4cb9023d3a9ff23d1bc8603d084ce73cdef75a3ccde6b33cc98e253ca233863c83af333c8345b73c7bdb083c7b29853c6977bf3c5fea2a3c4f7d0a3c394efb3c05e1c6
  | 7, 9 => 0x50897608502599394ffb3acc4ff1bb1e4fddd8694fcde3704fcc83ec4fbcef414f961a4d4f7253e04f63ac854f5a6fd74f0c5b964ef44e0a4ee29ddf4edbdb8e4ebb8e4e4eb9b44b4e83b6344e40162e4e3c11704e05b05e4df500aa4d2e95254d2946794d1584544ccf2af44c9039a14c7de44c4c74d9df4c36b62c4bba0c224bb118464b9e8d784b8256b84b551edf4b4480574b3060ba4b0c1f934ada370e4ac781234abf34794a6281b74a0a944549d837ae495d70bd495d4318492a2f2d4912bfac48fdf2d748b6efb7489636af486b9cc5485d290d4824220047ef23c547abcb2047a01567472f49f7470f0f2846d9577146bc259e46b099304697f60b
  | 7, 10 => 0x5deb7acf5db7a25f5d7c89285d3345b05d0f65485d017f515cb5ab6c5c8704475c8048ac5c7c04cf5b874a8f5b7034a45b1b4a615ad2eb1b5a90fdbf5a757c235a1bbdf85a10c59a59cb464e59378d3d58f0391a58ddb08758778e01578e790157607d9f56611f2f563a36375617558855fd98a955e88a6e55ca845455abb40855a73dd5559a78fd556f980255649359555f10de5545bf2f551f812f54920a805478803b547155cc5466d4b054233062539e2506539dd1235385ef8753272c7c53206485531c63be53102383530652805271f78f520b52db51f7116a51ba13d7519b9a80519909d8513f899f513d2ffd51004d2d50f2957050ce9e8050c215eb
  | 7, 11 => 0x6b47a90f6b3af8516ae8dddb6a7bb2e16a3a5f1d69f621f769f45ddb69ee49db69dda07569c6108669bc6b2669b0706069a7bc7269904ec9698f8f77696c525b6954d60169548d2469415288689eda766899046b685e4d4968280b1a680986c767d1992867c82264679e3ab8676ae4a9675a1e4a673d759c670425a966e78c70664b1c9466145b6d654f43636536ca44652d5d8d6497df8f6302ac7062d8cb5d62415fa362334b0561e943b061cee92561a87c9561a5907461a0a914615be73e614875a561327f4f60dd91ac60b249946088d7de6061a65e60205eff601407685ffb7b935fecffb25f7b67c25f4bcf2f5f44c29b5ee0e9d25eab043a5e7bfcba
  | 7, 12 => 0x7afac6a879d94eb879917f93796641d979227995790cff8978f850d578de9bf3788cfedf7860e63978519125784995db784926d37831aaa377cbd18277996c4777670e05771b667176b6384e768d3e1e7611e1207579e848755e1631750f050974875ea77480d247738a87c7736b23c9734c9f76732cb951731d845a72dcbd71728af81772800926727f3775727d876d722f20c271d3a0287139d81370db175f70878d2e707543f17032d0ab702759d96f45fdfc6f1299926f0e17a06f014b916efc04706ecf3bf56eb17b956e9b3b756e74d7686df0fec26dbfc02b6d567dbe6d4f0de56d3256e26ca5bfe46bee9c076bcc99326b97bfe26b8fb21f6b4e82d3
  | 7, 13 => 0x8e46ca478e01b9bc8dff31bb8d83b3e68d2198418d145d498c542c768c47a2068c3afb688c1589408aef09ef8ac1d3288abf3cc08abf2da08aac0b0989bf680788d4431e88b6d63c882f3056880b8fbe87bae68c87aae0e187a225888773db008750afbf86f60c3886b049208662121385d2866e857ae70784ca7cab849f15a9845f996c8453f5e7842e27318401ad4183e19bc583c636ee8394a9d481db8c7a81cfcbd881c8c2f4816d22cc8130b34b80887634806c43f77ff3be1a7f6c93bd7e4c98d37e3cdf0e7dfebfe97d912a6f7d87996f7d6b8e997d4a419d7d3d964e7cf9986b7cf70da37c9f7e7c7c8624c17bde17317bd8a2127bd6da417b6ea85d
  | 7, 14 => 0xa0279c939f0c24059ea35bee9e7b41be9df48a439debb0569d975eaa9d8d66309d5977bc9d51ef2e9d2403979ca6e41b9ca5fdc19c705ab19ba8ca2e9acbd5909a5815cf9a035c0199ed80b29944d26b992a9e9f9913be869910db2e98c6cc959897bb259778eb8b96fae5b596e4c09796c46f6396b4ae3c96989ef69677bd2a96134b26959ee85895546bd0950f35269504611494ffe11f94acc95294abd64a9493f2d89492ddb2941f45fe940baf2d93d1c362939c8143935241a492f9ae4292e53e3792c34d30928e48439279fe0e9274a528923924e79229306491ecb7d9918b8cb49119575790a0cb1e9061903f900e35ef8f533e868ec351418e98649a
  | 7, 15 => 0xb647aabcb5784485b548394fb5453f9bb53fc94db505cf51b4868a20b40748eeb3dd4916b3c24a54b3ad647fb3997d3fb398d7d8b3842a74b2e153d5b165918ab129fa8bb107a79bb086c2b3b044ba39b016e4c5aff0b358afa67aadaf27b153af1a8168ade3b525adcbd621adaa3296ad76c035ad74bff1ad4fc582ad09eef0acc72399acc29cb4ac584a90ab97cbb0a9ce7a41a9c2b6a2a99b3b80a89c906ba888922ba7e84f88a70aed3fa6f784bba6ae4f8ea61a7f4aa60eee3fa6061277a5ef34eaa4a067c7a477aa6aa4549052a448e8dca4484375a3f6f2dea3e10a0ca378ed08a35154b8a3104856a29f09e9a20482e4a116a24ca0e18795a037fc62
  | 7, 16 => 0xd8d63aa6d7e768cfd7b6e0f7d5c21cb8d54daf68d5443201d4604eedd35f5289d33e04d2d271ba71d0eed897d0b92cb0cfe5b64bcfba4a1ccf7cca72cf628884cee55a3ecee27a34cea8ef3bcd43454dcc67d89bcc407f03cbd6d1cbcbccbf42cb3a78bdca51eb71ca259f98c9aed0eec98e47ffc9862217c91d363ec72ea1c2c72a8082c5eb30e4c5e0159bc50fba8ac4caa9ffc29d897fc18ac36bc183a57fc1732924c124bfecc124aa0ac0a94172c018b546c011f421bf4b6417becd5e41be6b15cbbc7e4ed6bbf07120bbe767d3bb9f5d81bb5f66ffba358db4b9f91173b9cca1dbb97a6636b95247afb8ebcfe3b7fafb32b749d50ab6e188e1b6d56f72
  | 7, 17 => 0xfd1b2276fca905defc781827f93c1476f92dd199f89ae5e8f7a70997f6d37512f61649e1f5f4fc2af1d76d52f1710878f03d6be3ee12c54dee062d9aed36ae78eb6bec60ea8b3a97e95e0499e927bc4fe6d3c175e604fcffe494c664e3245969e2cfac9ee2afe6ece13821f0e103011ae009c113dec06ac0de8035ecdc93d9b0dc8e32f7dabcacbbda7c0e9bda5e734e
  | 8, 0 => 0x1a4426601a28899f19b15e681983ef5b194eea6e18ed5c0818097fbf18035660179ba5681703b38d161ad83314c25be7147be17a14445611141f8fdd140ddc3213ec0a3313a260fd12d88d1712cc21d112a036a6126f593f126ac74e122bc8a911f546a611c9fc5911afac1a117fcfcb10eee49c10bcd6ce10af57190f970d4b0f1c517e0ecd7e060eb2ba8a0e62c7b30de1f81f0db6ae630cf6d6570cc838990c5bdf350c11c00d0bedd9ed0ba05b630b5d6d290b203b970b15b6280a4a180909efeca509d69a710907828d085dcf47080127790790ca2a07852a5a075d3abb06940e5504be9b5d0451cc9a0426a5410346c6ec01737d880122554d00a44afd
  | 8, 1 => 0x3a49496139e89f47392a1219380b1a5e36aa157735e8537e35db23933578c84e352b3a5934bd92e333c0c9003387c5c433833edf327c9e7a3265f79931b188cf315f0dca31438387308358cd2dbb214e2c9d909e2bcffa712b7a0cc62b61f5292b384c952a980ae42990644b2900b4f728f2496d28a5bcb427928aca265c55042639e6112563fe192547379b250036df24ba3ed6249231972472ac89241a19e7235a193a225227cd220a9a9b21d460ea218c77bb212bd5322118b7fa20c3fe2c2085ba6f1feb40ca1feab86f1f96edc61f28e87e1d43fbd41d42c60e1c91f0b51c8b4a7a1c7f660e1c3bd1d81c1160c61c02e4e51b9b06e31ae554351a52295d
  | 8, 2 => 0x59428c4e57f3a3ab56a65876563d6c9d55b00d5b53d9433552eda10b5123e01950c1bb7d50a840dd509f8ca35046c4424fddd8694f4e6d214def43ed4dcff4e94d8457f24c2b379c4c11abda4bba97004b8b4c2a4a6cd03a4937a4af490e14d748be36e948a30f48482cc71147e5621747aec13b479295b9470ecdb246d95771465f78f845d1eda1455fb1d04541e848452bb7f644ea48904433319843cc4196436b49e542ed440f42a809fe42694ba641e4c45341cd32dd40fd5c8940f62fdf409f8ab4409e34a4408d44064048337b3fd89f2f3f0ac68d3da3a9703d41059b3d0bb5b13d084ce73cc117773c05e1c63b6b92a33a9cdd1a3a97ffb83a4a87f9
  | 8, 3 => 0xa5dd0329a451de4ea304b735a26835d3a184c90da12b7e519f9b20929df24a1a9dd97e959cf9c3bc9c08a19f9b0132a19a80d3c49a02cdee97b3be8394ffe11f94213f9091505196909436918f9730f68ea1b5b78e5c135a8cb80d3c88c8f860861b4d858513d73f84d0ab2d7e86f8c27e67abc27e2a903d7af98ef17a7938dc793738247831aaa378268f5a76abcfae75b7bbb07596bf2d75910ad3735a86ea71e3fb216ea16f056bf88c416bee9c0769904ec96952e2d967108e52664a2e4d6608c413655e0be16438425e63ff7f4763ce0236621b7fc560f5b6426091d258604bbc7e60124fe05f938c875e6214035c0fa18f5b919bb95b7badac59bd649d
  | 8, 4 => 0xff89d50dfd76da79fbcfa734f8efc2edf3c7c4c5f1de1c4aeeca28f2ec58a0dbe95ac8b5e50d18f3dd21c15adc5b1b28dc06615ada5e734ed271ba71c7b80108c088584ac001045bbfb0bb14b8b93da7b7ba7b55b52d978cb3c7f7b0b2554b98b158ad0fb14a7c74b0b62913b0b06ff8ac584a90a8f48ae1a8aceb64a61c3eed
  | 9, 0 => 0xc708d5a6c43bc065c0a94172b158ad0f69904ec949134c5c448b58423ef2c9303e51fe3b3ba45360358f846f242a74e01957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x60a08a420a8000006884404c08008082c241813054442109400001b0242026040040485210c09828428884a00001844044830260a3024890800c162105411000002428880981000004044820200202260906050061101039004004202c809810014c2110130200000422024040036084404c09828c10a422000018840448302002026a09060400404c4210c0800808906418100101120c430260b0884a10800c1460492110000080988241810014c12101302002024201c6040012016404c080080890071810018c40448302
  | 1 => 0x22a8a1826000002816304c00000000000002001883040a30000000262024051c214d4211014008a02c6098000145058c1300000006080c4000030508424c00000001c80901000c11540a30000000000000060046016304c0000640908098100048404c4302000908081c6050426140415004000d09080981000004048420200118422026040021101320c080062108809810004c12101302000000b2024051c10440039004000020205101000844040e302000908080c60400404c8210c080080898421810010153084302
  | 2 => 0x1828a10a60000460c1018c0000ac18282980001845050c3010022a60908601c442508039014008c28a60980000c13001230100230629886020000144304800006090a42180001843041230084034a221280a003040a018c000060a9082980000002510120200308a498260000000c1028800000d2286098000000404c4202000906080c60000654c1028c0000c622a07180800981044030100288842126011c1044002900400a4a9060980000004040620200100070246020030514018c0000000000000100006058c1300
  | 3 => 0x20a60a086000040449120c0baa8c0822020080085058c130000034608246000052514304c00000018880901000c14544830000000461084040042144424c023820928202008018835402301ec10a0b10880a00460c1028c0000ca1820518000105058c130000212a2982600000014c404808000020246101000c1454843000023020880602000008c404808008a82c60980000c10180a300000040702460200650c1048c000060a0a09180000c80081230100000809904040042514304c00008002c8098080118524c1300
  | 4 => 0x1c6a02460200000d42108080060a888498000184304123018c1302088080200001484048080060a1284180001884544030100182050246000030484048c00004c80c09180f1109420c8405ec0820b080803d546085211014004c8040918080119058c130000000242024040000000210408004202c60980765040590540100034a418260000614c1028c00006090a0918061108424c44050032a609086000046544304c00000002c60900701054100a401000b00b1826011836085211014008c10a421800011930509300
  | 5 => 0x2126081460000620c5310c04000010805101000004040e202001828480c6000030416214c00008c182421800019530508300001820b20a60000614c1048c0000002026490100184404843026e31082a0880a0000006404808000d22a60980000c035002301003100b1826000042416304c00008a1820518000188514c1300000000b108405c841504311014006080c091800009815402301003004a80c6029c6110140100400c2a9060980000c141504300001828a0926018041105201007b28402c84a0280114454c1300
  | 6 => 0x18284814601d921016215014004c1880318080194424c13000020aa29826000043002038c0400001902410100099038123010028aa218260000654c1410c000000188421010010c0590d301002024201460400610c1300c043c8c08220200c708505884405c631082a0880a000014d4048080042982421800000a0381230100190070246020026514018c04006082c42180000180281230100000620904040026016304c0000c2212841804704105840401000004201c40588611014010043c8c10a422028004110012301
  | 7 => 0x8e10a6210880a00464c1018c0000c22286098000099058c13000022aa29826000062105410c000060a08829804704120040401001828290a6000046085120c00002a18205180470852100e405e0232a22028020030509048c00000d22a20180800c14508430000000a220240400654c1120c0000ca9820318000114520c130000000a6108405c446548415017b22002c20a008000021484202002306081c603000694440500400c498205180000000290120200232609086000030449120c00008c182429800010452105300
  | 8 => 0x20a6080c6000006945304c00004c08209180800c12144830000000608904000041514304c00008a28a609800018830406300002184001c6020000048320808008c9824298000189450c130000232608246000001802048c04004c080091808018840412301000002418840400454c1214c0000c418209180800c142505300003286090a600004300a038c0400002024290100149514c130000000051824000045144304c00008c18209180000001200e20200000460904040030449018c00006c01409180801193040a300
  | 9 => 0x60a124000040500200c0400c420a0318080000500c5201000008a10a400000000040440800002286090000000000481020000042908400006210d048c0400c620242181001183240e301001282088060200000000000040086190071808018041412301001822a01460000424c1048c0000809a8421810008400812301001000102460200624c1124c00004c0aa071808011510440301001882a01c602000080a048c04008c1aa031808011812448300000006a09040400650c1210c00008c082071808008540484302
  | 10 => 0xc2040052144404c04000022a609000010040484301001b20302460a00000c121480000c020a82180801854004030100000000000000001814028c0400c420a82182800d902812305003288480c60a000000a038804000028a60900000c402806305000006a00440200000c1420800000000c01100800004300e201000302a01460200000c141480000c212a0118080085058843050030880a006020001802028c04006c8a805182800991500230100000608244000016416424c1400001a8091008009905901301
  | 11 => 0x1000300460200000c0048804008220a64182800d94500a305003128210860a000000a04880000050a8071828018841406305000320b20a6020000148414800008c10a071828000603812305001320b10a6020016094038c14000002c8610080000520c1200002304290860a00000c121080000001828210000000008122010032a4200460200560c1424c0000c2a28609800018c424123050020a8218860a0000049018800000000c0910000000424c120000000a22124000000095038804000020a0310000000524c1200
  | 12 => 0xb0050246020065085038c14008c890031828009905841301000828a8806020046085310c14006200c09182800c14548530000308808046020000048018808008c08205180800004500a200000008a18a4020062101400c04000028a80901001054100a30100310828246020030494048c00000020007100800d9058c93050000080898404000000602880000a202c609800001a454843050032a6400c60a0000000028408008c808011808000012006200000004001c40200000000184000000108051000014c52105305
  | 13 => 0xb2124020061109048c14000020262901000000000a100001b0a221260a0021484038c14008c08240180800553040a3000000082a084000000109420800006c82c42982800580381230500000421884040046049120c140042a2a42182801180140430100034a020a6020065105038c14004a92803182800d9059093050031882a0860a00001494048080060a1003180001094200e3050030884a1060a0000105028800000012a011008008521012305001900302460a00000c1124800004c28082980800411000a301
  | 14 => 0x8a01c4020046416214c14004298842182800990584030100000030244020000115120800006c80c051828010452105305001300a80c60200654c4018c1400caa0020180801944040a301000aa2a0046020061109038c14000d288849828004005841301000000001c2040000104414800008c82c209808011951109305001824a80c6000010480100c0400c41aa03182800004500220100000641084040026402018c04000002803100800002144820000200a2202602000000012040000ca08205180800c115508300
  | 15 => 0x5024402000010c028804000010809100000004044920200190a221260a0036416210c1400000140310000000454402010032a4000c6020000114104804000012a03100000005250c2010032a400046020061109310c14008202c82982800005050c20100130020046020062101008c040082a888498280000000c41020018284014600000000602880400c020a051808011545006305001b02a81460a00000850488000082a0805182801954108430500232a020a60200000c1048804000020a091000008405885305
  | 16 => 0x230028046020061115204c0400ca0820918080000000c810200000400244020041140414c04008a12820980800061500e305000004200c4020021140414c040000280829008008535084305002080b1826000026005008c04000020a60900001191000a3010022a800806020000014048804006a81403182801953100a305000006401c402000008001880400c020a4018080188454c530500202a020a6020000115210800008aa2801180800c14540a300002028000c6020036048018c14008a1a8429828004125040301
  | 17 => 0x22a6a10860a0046545304c00000500c091828018c45484305001b04202460a0000114124800004ca8860980000001500e2010022a4a080602000004912080000000040510080145450c1300000002082440200454c4210c1400c620a05182800d821484305002302480c60a0065085048c14000000046081000020500a30100000070244020000081048804008a900201808019440406301001320a00c6020000054028800004a80c01180800d812406305003108080c6020046484038c14000002c829008011541084305
  | 18 => 0x80908402000010002880400002888490280000000c1100000000500c40a0000094038814000000082880000001540a2050000084a1040a00000c401881400001880510280000414c8205000000b21a402000011432480400002180310080184454c1300000006482440200000020388040060a0a0518000000100122010022a8080460200124c1018c0000ca98242980000c141406300003126080c60000614c1018c000000190091008000015002201003106082460000000060388040000190031008011530406300
  | 19 => 0x10820000001151048040000290829028000050085201000000b20a40a000000e048814000020a821008000035085205000002a8044020000049120814000020a01100800004508520500000a219240a0000085210814000022a011008000045006200000004a80c4020000015018804000019003102800001500a201000008480c40200000c80288140000192031028000002812205000002a01440a00001050488140000190091028000053109205000004200440200001040288140000080031008000000012100
  | 20 => 0x8682440a00000c5018814000022a409008000052101201000008210840a00000941048040000000840800000040084201000000a01440200000d50188140000192091028000053105205000008a90840a0000109018814000028084900800000010410000000a420a40200001002008040000082201008000040500201000004202440a000000000001400001aa0510280000410062050000040004402000000a038814000000c09102800004241220100000408044020000105038814000020807102800001500e205
  | 21 => 0x4a0244000000016204804000020a031008000040040201000004a80c40a00000c90288140000208641028000000085100000000021220000000540488140000208011008000041504205000000aa0840200000954008040000128031028000005901201000002480c40a000014443481400000aa051000000005840201000008298840a0000104310814000000a0110080000000491000000042804402000011512081400001880910280000454c5205000008a8084020000006038814000002c20900800002100e205
  | 22 => 0x821004020000114018814000012a82102800004200a205000004a02440a000010d018814000000c051028000000806201000006a10840a0000100008804000022803100800001550020100000808144020000104028804000012a201008000001002201000000b19240a0000101048804000010020100800004240a205000000b10a402000011501881400001aa4210280000420062050000000014202000011502881400001aa821028000021012201000006210840a0000115018804000028880900800001000a201
  | 23 => 0x1022020000000048404000000003080800000004c102000008290840200000d5214814000002c42102800004140a201000004a88240200001050488040000000070808000021412201000000b10a40a0000104028800000010a621028000010480201000008a80c4000000101008804000021282902800000590d205000004281c40a000004102880400002888490080000424022010000082a0240200000850488140000208421008000041006200000004a08040200000c5048814000020240100800005210d205
  | 24 => 0x200202000000041041400000004288280000000c8105000000010820200000002004040000000628828000000108105000000018820a0000000124414000000002880800000000e105000000010820a00000000484140000000208808000000040101000000001420a00000002144040000000848828000000104101000000020a20200000004144140000000030828000000002101000000019220a00000004044040000000868828000000109101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0xc1801c1702c16054140341301c12034110400f0380d0300b0280902007018050080400c0200400
  | 4, 1 => 0x901608c0007c2205c1f01c0b0842007c1e01c0d0080001c02034070001d0701606c1a0281903000
  | 4, 2 => 0x341a0340d034310c02c0342f0682e0b42c0342b0a8290a00d09c1c09825
  | 5, 0 => 0x110490cc480cc471183d05045110430ec42104400fc3e0f40d0f03b0e8390e0370c8360d4340cc32
  | 5, 1 => 0x1805f1785d1703f16c4f168591601415c561545414c2c130521444d01c4e1404e13c4e1344c12c4a
  | 5, 2 => 0x1d46e1d04c1cc721c4701546f1b8010fc6d1b0631106b1386a1a4680646719865190630506217861
  | 5, 3 => 0xf4330d08318c33208810cc330b08009c7f0347e0cc7b1f47c110331ec7a1e4511c8271e07717876
  | 5, 4 => 0x240911489013c8f2382c1448d2308b2042c178332287211089220871442c2185b0fc852105911414
  | 5, 5 => 0x1149e024452749c26c9a264332406011c51178981442c25c6e2586909495250450dc85014931ec92
  | 5, 6 => 0xcc140f4442a0330502c0503703ca70505f298a52902528c390c8a20e451284a01e09f0f40b1b04e
  | 5, 7 => 0x2c8b109cb02046e23c140dc25148510b03d2bc2c14472198ae2144525c512b46e2b0ab2a84e164a9
  | 5, 8 => 0xb0bf2f86e04c3f2f44f0e4522f0bb2e8a40cc840944f2e4b82dcb609cb52d03d148332ccb210027
  | 5, 9 => 0x330bc01ccb1b0ca3245e1b0c8134c703c9d25cc60b08e0f43d314c4258c32145130890114c130099
  | 5, 10 => 0x3309034c660f4a4178331783f0e4d2344330b0d00b03309c52144cf1444c1b8333380725cbc0b0cd
  | 5, 11 => 0x370140fc2c36c3d3684c050a9290d90cc4535c391b86a1b8d82144c1644d35c3d0ecd6354d42049d
  | 5, 12 => 0x744f10c392b0e40cc3d18ce33880f384810cce001c6e134601d833094df37852374ac1104d1004c
  | 5, 13 => 0x3a4b92045f0ccd70b0901b8a909ce839c510f485214e60b045204021148f00085178e5068680cc14
  | 5, 14 => 0x3bc5e2743903cee09c852f0590f45f278ac14433214461009023c900683d0cced3b0333acea0cc70
  | 5, 15 => 0x3d8d8094140d4f50d4ef0cc163d0443cc270f466274b21f0332c8393c8a30cca9258f123c663c03d
  | 5, 16 => 0x50400e43d268f917c550cc371984c110140f81a2345b1d84434c9017827050ac3b0f823cf705033
  | 5, 17 => 0x13d031449d0f03d4088f2b0a91103e241014000d1101d1e47916cff3f83f3f4fc1803d35cfb3e8fa
  | 5, 18 => 0x228971b827429042406e4250841c450cd061543d2144f0b025414850e07b410ac0e427240901b03d
  | 5, 19 => 0x445100cc332801423d0f17887068cb3150e13c55434394306609d0b2b0c7274550cc4e234bc28027
  | 5, 20 => 0x138a41643d01c521c44d21c2c164b8131182ed17100d5458142e090135150e5142b1134484e1ec40
  | 5, 21 => 0x4803d47c600b11e09cbc0e4bc474442e0900f4b61b801388b9274d71a91c1011b138404683918d19
  | 5, 22 => 0x385251c9242e5232243f1780a09c331ed220b0442b040165134846e19ce1290780f4550f47b03cc5
  | 5, 23 => 0xf427068664a40d25844101282402709cb22f045240851303f17c6e0f04e49c6e2a44f498710cc4c
  | 5, 24 => 0x124634b866154140952d09466034904b0e81ec4c24066240550e43d4acac1788717c251b03f1c92a
  | 5, 25 => 0x2f0552406c3349d09d324086d178451ec27205312406631432178274c12f0fc40034400ccb929027
  | 5, 26 => 0xcc8d17c6609c3d1b9360cc110e5350fc900683f331344cc6e0680d1340f0682c1ec85
  | 6, 0 => 0x4dd3a518a746c44515441113a50d42214371b141500fe4e13a46d3f4f93d4f13b4e9391584e4e137
  | 6, 1 => 0x4fd3a551531493913885548565455053c565393a5344c18c725314b2382552939525481586b51c44
  | 6, 2 => 0x57938158854e5590b1432f15d111395715b568ca4e456564e05615546c37131521388555d5646d55
  | 6, 3 => 0x1387b5656518d3a57c525905651d390945e0f53a1995458d622144e2d481585600dd5f50cab50c37
  | 6, 4 => 0x5ad6a319572143d5a56817c374e51d4e44e138852a53a4e8fa59d4318d510513a5993a199514ec37
  | 6, 5 => 0x5644e5e5785dd765d53a0cd740dc375cc444fc443c5574e9725693a105715c0255bd6e5456d5b0fa
  | 6, 6 => 0x6058220c374e13a5815a0cca90b1814e5805fca90dc2750d7e5f5434e44e5f13a1384e4e17b50d7a
  | 6, 7 => 0x50d3f09d3f55d43574375b8851b986214270f585215575386e214852a4270f5394e58460d3747885
  | 6, 8 => 0x629896213a09d372143755cce09d39214565b55d0dd605382561c37214ed2f06e5448e4e17a0dc45
  | 6, 9 => 0x5b9936484e0fd6e5b94a6444e4e43d6404f30c851398f5b58e5818d1595550d6325d513018c57d8b
  | 6, 10 => 0x4e943321432a59b669393a1996617065c2c46d964dcef5283765539269571ad5a544372c52655d94
  | 6, 11 => 0x568372743d5b4851393953938449436893a139a16815767cfa444372b19e441396753a0f5384e19c
  | 6, 12 => 0x5e94a6ad3a529394e44e1ed43544396a94a4e9a95256d6a0bc4e1a74e93f095a669557691a34e939
  | 6, 13 => 0x581b56d1b36c84d425966c55d0cd435c1b05c0ce6bd5a0cc3d239394e5ae4e8990dd436b5a7575ac
  | 6, 14 => 0x158856fd3918dbe46c382e9bd6f1bb6e9b9241b80503e6dd2b105570955d50cbc6a9b63154355da2
  | 6, 15 => 0x1c1c809c3758d3a644bc539c7718ec425c5710444e9c3708447054346d5d50dbc2155a7013a5a53f
  | 6, 16 => 0x741cf475ce215650dc444e51b0f55d735cc1c49d72c3d4b0270f48e7286b30c525b08d1b9c950c85
  | 6, 17 => 0x50c270f5d77586e581d546d5d5c0371584e750392388e4e96374dd25654450c3750c4c239381add1
  | 6, 18 => 0x1109076ce817d3013063768447655d255cc09c564e537760605b9390dd700f49d44cd62756023827
  | 6, 19 => 0x1585650c37581df1596f4e84e1789a77041215de09d634c93a1106e5c19555c394fd26775dc5bd91
  | 6, 20 => 0x215e81b88579de6794510f5e46c1b6581430f4970dc630dcd54e9e3789bc0cc371304e095e1781d8
  | 6, 21 => 0x215f60dc4e7d4277d1f32f1bc58df20f56d4986e5c1f17c03d7bc4e4e5ee7b55d09c7c7b1eb7a9e9
  | 6, 22 => 0x5bdc92d4910f5390f44e73c9a7e9510ddce2d5f97e14a7dde34e9ec580376f4255382550c370ddb7
  | 6, 23 => 0x5c04e80485106007fc270b16e0dc3d3a1437f9395b4817f55f4e45f4e5fc21d432a5637ec9013928
  | 6, 24 => 0x138a41b139112080f6072420635e0581025159435b53980d0b50d593260250d394e4f550c660dcbc
  | 6, 25 => 0x83e0e4e93a8343d050850dc514e56d1012b139702153b4e60c82e0a5b9648246b2143d0cc901842c
  | 6, 26 => 0x4b0562153985c3f859ec1ac14582158521323a125bc371393f8453a0dd3a55c850b2105745613937
  | 6, 27 => 0x2193909d4c0f4444e03d4dc8e4621b48c444e9558461a4e44e3f18658619204858608e5696d1596d
  | 6, 28 => 0x5b48189085138a488d392413a139700f4d78891b8844809d395b45e8821f879b74e86b2153a8761c
  | 6, 29 => 0x14425291430dc7735c4e4e0d75b5395b560158d78aa298a06e0dc4e0cc405c22758c854c09089a25
  | 6, 30 => 0x8c53a1104e50d4852a302b16f50d328bd47568401596e8b8408b44458c858b0445906b158854e62b
  | 6, 31 => 0xf54355c907fd8a0f414612321584e0f4b71395d2f0852f08e4e54350d3a1988e1384a819393bd1b
  | 6, 32 => 0x5b8902144e5742c4e8e861814139390e48e4e5768d16f0cc3d8cd70488724e4272f09d138850dc37
  | 6, 33 => 0x2f0274e5392b09e0f06e4e6368d62b0dc8511085575434cce80dda635d39139472e42c2051a46d43
  | 6, 34 => 0xf6372b1912b03d86d395c06e505390cc4c3144c50c415d98a29066139122615a139264e9114e83d
  | 6, 35 => 0x545bc5ba3a4ed4621611139658e4660cc560e455130858e0ab58d4e0f4fc2382c5446b1088e0dd5d
  | 6, 36 => 0xf4375393a130e14e481241390dc371113918c900f42c1ad4a8f63c5c085609608ec274e88513844
  | 6, 37 => 0x1a55d4e45621c3d096405b4855c176474b50f5435b4444e83d57c854e8271223f8f8271ed5f4ac85
  | 6, 38 => 0x33a2d0cc329106b5c1bc90d092143f5b83d5b456785a72b15d9091b15641184274ed434fc3d0cd3a
  | 6, 39 => 0x1355d5ba454e5392a47b1794c5b82c215435b4550f939768b82403d3395a0cd3a6453a214850f547
  | 6, 40 => 0x1008e4e5396a96d9187b638a44e93a0f5431117009d6d51d431c43d5c15d215095693f55e2b138bc
  | 6, 41 => 0x260375b97a52a38164257f5862143d2548511085215434e42712d43576484fd4a91c7b0f43f26837
  | 6, 42 => 0x569094e43d50c8b240256dc557683d818444fc85215bd131702f1630f45e4e84e4e9395d9430e44e
  | 6, 43 => 0x538851b08e5d8ce924251396f0f57a0b160545575956f4fd5d4e570214a87fd434e0851794317840
  | 6, 44 => 0x1643d17c66215a21043d1b9434bd390b0ac92c330f53a5693a76d86111f94e64a0dd3a50c594e437
  | 6, 45 => 0x5c22b2164d6d9392144e1554318d5d4e64c1adf98ad5a55e4509d431044e50c270f5390dc6e2406e
  | 6, 46 => 0x2156d1983d4e83d73d43110270b1391b8334e4415b9570de0656a4e4e4330dc6c21427581394e8c0
  | 6, 47 => 0x21650214854e5390dc85424416dc3d2160e3385511059095390dc854e64f7b039581392f1391b1cf
  | 6, 48 => 0xf61c4e9430504d50d3a9486c0dd39259f91944c4e5ec4e42c7b1915947b944b64e8850fd3a101ec
  | 6, 49 => 0x4e5394e50955cbc09c275386e0f5641ed6e94d3a4e8522f04e214854e5395742c544e84e43f18c6c
  | 6, 50 => 0x4e452130335693a105435b5fd1643d3c4521313955d6e0b0855b8274e55d1108950c392156e5684d
  | 6, 51 => 0x3d2156e4e48517d438ace85695f
  | 7, 0 => 0x98841984418d660959b79821597e5e6f25d95dbc9725b6d94d105bc1065a55e594ca5895e5695654
  | 7, 1 => 0x971579ca689c44153670608419bd6e9ba6d9aa6c76e6b9aa559a65c9a2672161b99a619966457e63
  | 7, 2 => 0x9827b4e88e9e9c59e6786f1a560a7776d869b676982689d66858d379d25c50d605b1ec56a739a138
  | 7, 3 => 0x7d95f0f53a4c96c9e687a1a1c2153aa144ea128353938a0a8155df8a00419a67f9be7e9f5bc9f041
  | 7, 4 => 0xa35f69815f4e16c106869edb6a3182a1a8b95e5d55c418d68a971cf4e841a26175366f975825c288
  | 7, 5 => 0xa367996c4161957a404e9715798ddb1044ea4a929fdbc9ca91a1e74a428f106749768ea01eaa1539
  | 7, 6 => 0x70a9ca6e9a4de99a61f650d6ca5e9655e5c6d957a25a59cddba2a951069495e935ba609666f215c8
  | 7, 7 => 0x21485a356c981324ea74aa1829eaa7a9aa54ea89106a49dea3a8aa19ae359728098e5ca829fa7a9d
  | 7, 8 => 0x9beb2ac6b09814aa26907a937932afabaadab1435c1ff0f557a0215aaeaa7a9bc9d2a95b93a7aa85
  | 7, 9 => 0x7e2ba4ca5ca5ab9ae2b753557ad95755d57ad5f882a977d965716b4a126595441a1dec23ab38d64c
  | 7, 10 => 0x9be72a66c055e17abe93a06c1b018aafc3d9aabeaf6bc98e5d871571044e55ebb7e037982a297235
  | 7, 11 => 0x57e15a5a6755ec7972609e984971b75865cb1ac5a96b7b125961a99958419995fa1dff9eac3b0a9d
  | 7, 12 => 0x6f2579a287b2a93856636194a6f20aa66b7a2957a2957b269986e8557441b2160a4e62966899f60e
  | 7, 13 => 0x9bea295a15a113269677a1e96972c6add6e10582b15cfa0acc61acc0f6991055783957b2ec69b68a
  | 7, 14 => 0xada5dade1ba5aa585686b35ffb3a60adaaaa22607fecdae0419826f98e8a8554a76ea98294a4de17
  | 7, 15 => 0x971577aa5c53441576b98193a60a8cb4586972d04ea934e93a5c2a5b3c8e7e25cb066da7a6360a99
  | 7, 16 => 0xa02898988eb52b4a655f0f690972d34ea9955c41a5ab476e8a8568d57d66106954ead29113a10660
  | 7, 17 => 0xa4dbc4de5595275930416961b966b84ea8ca36d7a56d655e966f1575765db55a54ee8daa1bc55eab
  | 7, 18 => 0x50c4e4e66ab7982829a5a303d81a96a428ab76575c2dc52adbb6ad9972d8969f86f2607fe74699ff
  | 7, 19 => 0xa5a729e93a55d571044173d70a59ffa6570b615f106e2972de6f25c7e2e160a5cae2e06f2a79eadf
  | 7, 20 => 0x9816e50c8eb9d4a4e841b9a8957e896183d5b84160a5c97c858cd82546e3b96896f04eb927db8e06
  | 7, 21 => 0x4e982b96e6696b04ea5b5eaeba9582619394eaea9e9825b2e972290972b71053a83ae84ca1b57df6
  | 7, 22 => 0x4ea06a4eeb9953a4e260a313a5b66fbbeee81982971397f48578441bb6ec9be6f6f2a59bc4186d82
  | 7, 23 => 0x4e95755e3355ec16093955ef07e53a73d329eaa555d6c61a5b9808e4e95a6965c912d0971829dd3a
  | 7, 24 => 0x9feb8baa8a971825b64c55c41a667260a90a66c16f28ab19c29caf26feb79c94ea8441bc54a55dbc
  | 7, 25 => 0xa36b7575829c9f97b2c0971bc0def54e157bd16dbcd6d9727f7e1cf1065cbc65b1044179a8a57e80
  | 7, 26 => 0x970416f13bbe2895967fbc1bc6fd57a5e67a59f96f18255e5c9fd57bdc41ab1cf5356dbd957981cf
  | 7, 27 => 0x6083798037972b8609ec9f9c24e94d7b25c8715f98182b36fabe6b70dd515c25c1065c215827b27f
  | 7, 28 => 0x10582adc41ae04155e6fa416ca2ac94e94d4edbc5965c4e841a3660872859bdbc871f96193210582
  | 7, 29 => 0xbf1824ea35ade6060a7f9713a5468a5453a5965c0cc339e1654eafb4e5657fdbc6f1f6544334e96c
  | 7, 30 => 0xcd3aa428960a5c58e60aa21b1053a970419825c9815750d384e5c260ae36093aa4e749fd5797a93
  | 7, 31 => 0xbf6355753a9826055dbf5763598d39709574e2dbaa25a105579729a55d3a50df8a1e599656c982fa
  | 7, 32 => 0x5e9820de6050e5c76d3a4ee5c57d57bf88558d6350e151044e9815756939971c2105631056c0f617
  | 7, 33 => 0x9fd571048555dff981ff106606f27a56841970851065b7e182981827d9821065c6f25c7a95a97143
  | 7, 34 => 0x8cc33569f67fc414e65c4e5ff5d93a971ff55e749f9c286d5f4ca1b4e93aa95bc4e1825360e10441
  | 7, 35 => 0x4e1439fc41
  | 8, 0 => 0xbf70bc0182c1557c2b06c2532c1f04c2157c1b07c1b05bf700c1303bfb02c070055eff55efe10557
  | 8, 1 => 0x60afdc3157106fec22fdc0b0ca2982c3982c36fe4c957bf957c3705c2c41c12fd10557c3305bff05
  | 8, 2 => 0x10441c5714c0f08c3d57c4f0fc12fe55d5755d57c2441c3312c4441c1132c2f10c3ac76f2fec2f0f
  | 8, 3 => 0xc1e5cc5305c1c419828a55f0ec655710557c2b18c571755eb7c2713bfb169825cc33024cb0ec0f0e
  | 8, 4 => 0xa670bbff1498308c3b01adeb76f2fec2557106b8c3b0755e5cc66ffc1315adefdc4041bff01a4041
  | 8, 5 => 0xc2313ae157a670dc2314b1f1abfeb855f0855f1ac3717c4f19982c710441bfb1055d5755c41c16fe
  | 8, 6 => 0xadd5797304c270dc3314c130055c414cb0ac1532b1f05c170bc0701c0701bfb16c670ca6699c6f16
  | 8, 7 => 0xc4260c427fbf841c3260c3b0e9ff0e6f1bcbf4416f041bfb04983149ff00c03016f157ae04110715
  | 8, 8 => 0xc315755d57c3b0f55d32bfb101055755c419830c10716c39579ff13c3713b1d5755ec710719bfb19
  | 9, 0 => 0x1574c95755d32a2932a29324c9324ca8aa2a8a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 8 s ws hint
  | 1 => checkCutEntry dom_62 roots_62 9 s ws hint
  | 2 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 3 => checkCutEntry dom_54 roots_54 7 s ws hint
  | 4 => checkCutEntry dom_30 roots_30 6 s ws hint
  | 5 => checkCutEntry dom_47 roots_47 9 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 7 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 7 0 = true)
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
private theorem z4_64 : ∀ i, 64 ≤ i → i < 80 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_80 : ∀ i, 80 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 112 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_112 : ∀ i, 112 ≤ i → i < 128 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_128 : ∀ i, 128 ≤ i → i < 144 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_144 : ∀ i, 144 ≤ i → i < 160 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_160 : ∀ i, 160 ≤ i → i < 176 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_176 : ∀ i, 176 ≤ i → i < 192 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_192 : ∀ i, 192 ≤ i → i < 208 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_208 : ∀ i, 208 ≤ i → i < 224 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_224 : ∀ i, 224 ≤ i → i < 240 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_240 : ∀ i, 240 ≤ i → i < 251 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 240 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 251 → Z 4 i = true := (range_split (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48)) (range_split (range_split z4_64 z4_80) (range_split z4_96 z4_112))) (range_split (range_split (range_split z4_128 z4_144) (range_split z4_160 z4_176)) (range_split (range_split z4_192 z4_208) (range_split z4_224 z4_240))))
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
private theorem z5_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1840 : ∀ i, 1840 ≤ i → i < 1856 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1872 : ∀ i, 1872 ≤ i → i < 1888 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1872 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1888 : ∀ i, 1888 ≤ i → i < 1904 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1904 : ∀ i, 1904 ≤ i → i < 1920 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1904 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1920 : ∀ i, 1920 ≤ i → i < 1936 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1920 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1936 : ∀ i, 1936 ≤ i → i < 1952 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1952 : ∀ i, 1952 ≤ i → i < 1968 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1952 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1968 : ∀ i, 1968 ≤ i → i < 1984 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1968 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1984 : ∀ i, 1984 ≤ i → i < 2000 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_2000 : ∀ i, 2000 ≤ i → i < 2016 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 2000 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_2016 : ∀ i, 2016 ≤ i → i < 2032 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 2016 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_2032 : ∀ i, 2032 ≤ i → i < 2048 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 2032 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_2048 : ∀ i, 2048 ≤ i → i < 2064 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 2048 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_2064 : ∀ i, 2064 ≤ i → i < 2080 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 2064 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_2080 : ∀ i, 2080 ≤ i → i < 2096 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 2080 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_2096 : ∀ i, 2096 ≤ i → i < 2112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 2096 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_2112 : ∀ i, 2112 ≤ i → i < 2128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 2112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_2128 : ∀ i, 2128 ≤ i → i < 2144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 2128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_2144 : ∀ i, 2144 ≤ i → i < 2160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 2144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_2160 : ∀ i, 2160 ≤ i → i < 2176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 2160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_2176 : ∀ i, 2176 ≤ i → i < 2190 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 2176 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 2190 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112))) (range_split (range_split (range_split z5_128 z5_144) (range_split z5_160 z5_176)) (range_split (range_split z5_192 z5_208) (range_split z5_224 (range_split z5_240 z5_256))))) (range_split (range_split (range_split (range_split z5_272 z5_288) (range_split z5_304 z5_320)) (range_split (range_split z5_336 z5_352) (range_split z5_368 z5_384))) (range_split (range_split (range_split z5_400 z5_416) (range_split z5_432 z5_448)) (range_split (range_split z5_464 z5_480) (range_split z5_496 (range_split z5_512 z5_528)))))) (range_split (range_split (range_split (range_split (range_split z5_544 z5_560) (range_split z5_576 z5_592)) (range_split (range_split z5_608 z5_624) (range_split z5_640 z5_656))) (range_split (range_split (range_split z5_672 z5_688) (range_split z5_704 z5_720)) (range_split (range_split z5_736 z5_752) (range_split z5_768 (range_split z5_784 z5_800))))) (range_split (range_split (range_split (range_split z5_816 z5_832) (range_split z5_848 z5_864)) (range_split (range_split z5_880 z5_896) (range_split z5_912 z5_928))) (range_split (range_split (range_split z5_944 z5_960) (range_split z5_976 z5_992)) (range_split (range_split z5_1008 z5_1024) (range_split z5_1040 (range_split z5_1056 z5_1072))))))) (range_split (range_split (range_split (range_split (range_split (range_split z5_1088 z5_1104) (range_split z5_1120 z5_1136)) (range_split (range_split z5_1152 z5_1168) (range_split z5_1184 z5_1200))) (range_split (range_split (range_split z5_1216 z5_1232) (range_split z5_1248 z5_1264)) (range_split (range_split z5_1280 z5_1296) (range_split z5_1312 (range_split z5_1328 z5_1344))))) (range_split (range_split (range_split (range_split z5_1360 z5_1376) (range_split z5_1392 z5_1408)) (range_split (range_split z5_1424 z5_1440) (range_split z5_1456 z5_1472))) (range_split (range_split (range_split z5_1488 z5_1504) (range_split z5_1520 z5_1536)) (range_split (range_split z5_1552 z5_1568) (range_split z5_1584 (range_split z5_1600 z5_1616)))))) (range_split (range_split (range_split (range_split (range_split z5_1632 z5_1648) (range_split z5_1664 z5_1680)) (range_split (range_split z5_1696 z5_1712) (range_split z5_1728 z5_1744))) (range_split (range_split (range_split z5_1760 z5_1776) (range_split z5_1792 z5_1808)) (range_split (range_split z5_1824 z5_1840) (range_split z5_1856 (range_split z5_1872 z5_1888))))) (range_split (range_split (range_split (range_split z5_1904 z5_1920) (range_split z5_1936 z5_1952)) (range_split (range_split z5_1968 z5_1984) (range_split z5_2000 (range_split z5_2016 z5_2032)))) (range_split (range_split (range_split z5_2048 z5_2064) (range_split z5_2080 z5_2096)) (range_split (range_split z5_2112 z5_2128) (range_split z5_2144 (range_split z5_2160 z5_2176))))))))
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
private theorem z6_2112 : ∀ i, 2112 ≤ i → i < 2128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2128 : ∀ i, 2128 ≤ i → i < 2144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2144 : ∀ i, 2144 ≤ i → i < 2160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2160 : ∀ i, 2160 ≤ i → i < 2176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2176 : ∀ i, 2176 ≤ i → i < 2192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2192 : ∀ i, 2192 ≤ i → i < 2208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2208 : ∀ i, 2208 ≤ i → i < 2224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2224 : ∀ i, 2224 ≤ i → i < 2240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2240 : ∀ i, 2240 ≤ i → i < 2256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2256 : ∀ i, 2256 ≤ i → i < 2272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2272 : ∀ i, 2272 ≤ i → i < 2288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2288 : ∀ i, 2288 ≤ i → i < 2304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2304 : ∀ i, 2304 ≤ i → i < 2320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2320 : ∀ i, 2320 ≤ i → i < 2336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2336 : ∀ i, 2336 ≤ i → i < 2352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2352 : ∀ i, 2352 ≤ i → i < 2368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2368 : ∀ i, 2368 ≤ i → i < 2384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2384 : ∀ i, 2384 ≤ i → i < 2400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2400 : ∀ i, 2400 ≤ i → i < 2416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2416 : ∀ i, 2416 ≤ i → i < 2432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2432 : ∀ i, 2432 ≤ i → i < 2448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2448 : ∀ i, 2448 ≤ i → i < 2464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2464 : ∀ i, 2464 ≤ i → i < 2480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2480 : ∀ i, 2480 ≤ i → i < 2496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2496 : ∀ i, 2496 ≤ i → i < 2512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2512 : ∀ i, 2512 ≤ i → i < 2528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2528 : ∀ i, 2528 ≤ i → i < 2544 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2544 : ∀ i, 2544 ≤ i → i < 2560 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2560 : ∀ i, 2560 ≤ i → i < 2576 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2576 : ∀ i, 2576 ≤ i → i < 2592 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2592 : ∀ i, 2592 ≤ i → i < 2608 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2608 : ∀ i, 2608 ≤ i → i < 2624 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2624 : ∀ i, 2624 ≤ i → i < 2640 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2640 : ∀ i, 2640 ≤ i → i < 2656 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2656 : ∀ i, 2656 ≤ i → i < 2672 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2672 : ∀ i, 2672 ≤ i → i < 2688 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2688 : ∀ i, 2688 ≤ i → i < 2697 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 2688 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 2697 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split z6_288 (range_split z6_304 z6_320))))) (range_split (range_split (range_split (range_split z6_336 z6_352) (range_split z6_368 (range_split z6_384 z6_400))) (range_split (range_split z6_416 z6_432) (range_split z6_448 (range_split z6_464 z6_480)))) (range_split (range_split (range_split z6_496 z6_512) (range_split z6_528 (range_split z6_544 z6_560))) (range_split (range_split z6_576 (range_split z6_592 z6_608)) (range_split z6_624 (range_split z6_640 z6_656)))))) (range_split (range_split (range_split (range_split (range_split z6_672 z6_688) (range_split z6_704 (range_split z6_720 z6_736))) (range_split (range_split z6_752 z6_768) (range_split z6_784 (range_split z6_800 z6_816)))) (range_split (range_split (range_split z6_832 z6_848) (range_split z6_864 (range_split z6_880 z6_896))) (range_split (range_split z6_912 (range_split z6_928 z6_944)) (range_split z6_960 (range_split z6_976 z6_992))))) (range_split (range_split (range_split (range_split z6_1008 z6_1024) (range_split z6_1040 (range_split z6_1056 z6_1072))) (range_split (range_split z6_1088 z6_1104) (range_split z6_1120 (range_split z6_1136 z6_1152)))) (range_split (range_split (range_split z6_1168 z6_1184) (range_split z6_1200 (range_split z6_1216 z6_1232))) (range_split (range_split z6_1248 (range_split z6_1264 z6_1280)) (range_split z6_1296 (range_split z6_1312 z6_1328))))))) (range_split (range_split (range_split (range_split (range_split (range_split z6_1344 z6_1360) (range_split z6_1376 (range_split z6_1392 z6_1408))) (range_split (range_split z6_1424 z6_1440) (range_split z6_1456 (range_split z6_1472 z6_1488)))) (range_split (range_split (range_split z6_1504 z6_1520) (range_split z6_1536 (range_split z6_1552 z6_1568))) (range_split (range_split z6_1584 (range_split z6_1600 z6_1616)) (range_split z6_1632 (range_split z6_1648 z6_1664))))) (range_split (range_split (range_split (range_split z6_1680 z6_1696) (range_split z6_1712 (range_split z6_1728 z6_1744))) (range_split (range_split z6_1760 z6_1776) (range_split z6_1792 (range_split z6_1808 z6_1824)))) (range_split (range_split (range_split z6_1840 z6_1856) (range_split z6_1872 (range_split z6_1888 z6_1904))) (range_split (range_split z6_1920 (range_split z6_1936 z6_1952)) (range_split z6_1968 (range_split z6_1984 z6_2000)))))) (range_split (range_split (range_split (range_split (range_split z6_2016 z6_2032) (range_split z6_2048 (range_split z6_2064 z6_2080))) (range_split (range_split z6_2096 z6_2112) (range_split z6_2128 (range_split z6_2144 z6_2160)))) (range_split (range_split (range_split z6_2176 z6_2192) (range_split z6_2208 (range_split z6_2224 z6_2240))) (range_split (range_split z6_2256 (range_split z6_2272 z6_2288)) (range_split z6_2304 (range_split z6_2320 z6_2336))))) (range_split (range_split (range_split (range_split z6_2352 z6_2368) (range_split z6_2384 (range_split z6_2400 z6_2416))) (range_split (range_split z6_2432 (range_split z6_2448 z6_2464)) (range_split z6_2480 (range_split z6_2496 z6_2512)))) (range_split (range_split (range_split z6_2528 z6_2544) (range_split z6_2560 (range_split z6_2576 z6_2592))) (range_split (range_split z6_2608 (range_split z6_2624 z6_2640)) (range_split z6_2656 (range_split z6_2672 z6_2688))))))))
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
private theorem z7_976 : ∀ i, 976 ≤ i → i < 985 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 976 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 985 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split (range_split z7_240 z7_256) (range_split z7_272 z7_288)) (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352))) (range_split (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416)) (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480))))) (range_split (range_split (range_split (range_split z7_496 (range_split z7_512 z7_528)) (range_split (range_split z7_544 z7_560) (range_split z7_576 z7_592))) (range_split (range_split (range_split z7_608 z7_624) (range_split z7_640 z7_656)) (range_split (range_split z7_672 z7_688) (range_split z7_704 z7_720)))) (range_split (range_split (range_split (range_split z7_736 z7_752) (range_split z7_768 z7_784)) (range_split (range_split z7_800 z7_816) (range_split z7_832 z7_848))) (range_split (range_split (range_split z7_864 z7_880) (range_split z7_896 z7_912)) (range_split (range_split z7_928 z7_944) (range_split z7_960 z7_976))))))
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
private theorem z8_144 : ∀ i, 144 ≤ i → i < 159 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 15 144 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 159 → Z 8 i = true := (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 13 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 13 0 = true)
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

def target (x : Fin 6 → Bool) : Bool := (18175610269072397589 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.or, [4, 0]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [7]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [2, 1]⟩, ⟨.not, [12]⟩, ⟨.or, [13, 9]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_128781__k11_aux

theorem PEqualNP.Outside.V_meta_128781__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18175610269072397589 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18175610269072397589 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128781__k11_aux.upper, PEqualNP.Outside.V_meta_128781__k11_aux.lower⟩
